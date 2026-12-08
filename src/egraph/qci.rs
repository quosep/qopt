//! QCI circuit encoding and proof-gated equality saturation.

use std::collections::{HashMap, HashSet, VecDeque};

use quosep_qci::{
    Circuit, Control, Gate, GateOperation, Operation, Parameter, ParameterType, ParameterValue,
};

use super::{
    extract, saturate, EGraph, EGraphError, ENode, ExtractError, ExtractedExpr, Extraction,
    SaturationLimits, SaturationReport,
};
use crate::{generate_candidates, ProofCatalog, ProofStatus};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CircuitCostModel {
    /// Minimize the total number of gate operations.
    GateCount,
    /// Minimize two-qubit gates, treating all other operations as zero-cost.
    TwoQubitGateCount,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AppliedRewrite {
    pub rule_id: String,
    pub fingerprint: [u8; 32],
    /// Original input operation indices consumed by this rewrite.
    pub source_operation_indices: Vec<usize>,
    pub replacement_operation_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OperationProvenance {
    pub output_index: usize,
    /// Original input operations contributing to this output operation.
    pub source_operation_indices: Vec<usize>,
    /// Present when this operation was introduced by a verified rewrite.
    pub rule_id: Option<String>,
    pub candidate_fingerprint: Option<[u8; 32]>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct QciEGraphResult {
    pub circuit: Circuit,
    pub cost: f64,
    pub extraction: Extraction,
    pub saturation: SaturationReport,
    /// Number of distinct, proof-connected whole-circuit representatives.
    pub equivalent_circuits: usize,
    /// Number of unique verified rewrites added to the graph.
    pub accepted_rewrites: usize,
    /// Verified rewrite applications encountered during saturation.
    pub applied_rewrites: Vec<AppliedRewrite>,
    /// Per-output-operation provenance back to the original input circuit.
    pub operation_provenance: Vec<OperationProvenance>,
}

#[derive(Debug, Clone)]
struct RewriteState {
    circuit: Circuit,
    operation_origins: Vec<OperationOrigin>,
}

#[derive(Debug, Clone)]
struct OperationOrigin {
    source_operation_indices: Vec<usize>,
    rule_id: Option<String>,
    candidate_fingerprint: Option<[u8; 32]>,
}

#[derive(Debug)]
pub enum QciEGraphError {
    InvalidCircuit(String),
    Graph(EGraphError),
    Extraction(ExtractError),
    InvalidEncoding(String),
}

impl std::fmt::Display for QciEGraphError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidCircuit(message) => write!(f, "invalid QCI circuit: {message}"),
            Self::Graph(error) => write!(f, "e-graph error: {error}"),
            Self::Extraction(error) => write!(f, "extraction error: {error:?}"),
            Self::InvalidEncoding(message) => write!(f, "invalid QCI e-graph encoding: {message}"),
        }
    }
}

impl std::error::Error for QciEGraphError {}

impl From<EGraphError> for QciEGraphError {
    fn from(value: EGraphError) -> Self {
        Self::Graph(value)
    }
}

impl From<ExtractError> for QciEGraphError {
    fn from(value: ExtractError) -> Self {
        Self::Extraction(value)
    }
}

/// Encodes a QCI circuit, explores only rewrites whose local and whole-circuit
/// proof statuses are both verified by the pinned QProof catalog, and extracts
/// the lowest-cost representative.
///
/// Operation IDs are treated as observable metadata: a rewrite touching either
/// identified operation is skipped rather than silently discarding identifiers.
/// The input circuit is never mutated.
pub fn optimize_qci_circuit(
    circuit: &Circuit,
    limits: SaturationLimits,
    cost_model: CircuitCostModel,
) -> Result<QciEGraphResult, QciEGraphError> {
    circuit
        .validate()
        .map_err(|error| QciEGraphError::InvalidCircuit(error.to_string()))?;

    if !circuit.blocks.is_empty() {
        return Err(QciEGraphError::InvalidCircuit(
            "QOpt does not yet optimize dynamic classical-control blocks".into(),
        ));
    }

    if circuit
        .required_features
        .iter()
        .any(|feature| feature == "parameters.symbolic")
    {
        return Err(QciEGraphError::InvalidCircuit(
            "QOpt does not yet optimize symbolic parameter expressions; bind them first".into(),
        ));
    }

    let catalog = ProofCatalog::qproof();
    let mut graph = EGraph::with_limits(limits);
    let root = add_circuit(&mut graph, circuit)?;
    let initial_origins = (0..circuit.operations.len())
        .map(|index| OperationOrigin {
            source_operation_indices: vec![index],
            rule_id: None,
            candidate_fingerprint: None,
        })
        .collect::<Vec<_>>();
    let initial_state = RewriteState {
        circuit: circuit.clone(),
        operation_origins: initial_origins.clone(),
    };
    let initial_key = encode_circuit(circuit);
    let mut queue = VecDeque::from([initial_state]);
    let mut seen = HashSet::from([initial_key.clone()]);
    let mut provenance_by_circuit = HashMap::from([(initial_key, initial_origins)]);
    let mut accepted_rewrites = 0usize;
    let mut applied_rewrites = Vec::new();

    let saturation = saturate(&mut graph, limits, |graph| {
        let Some(current) = queue.pop_front() else {
            return false;
        };

        let Ok(proposals) = generate_candidates(&current.circuit, &catalog) else {
            return true;
        };

        for proposal in proposals.candidates {
            if proposal.local_proof_status != ProofStatus::Verified
                || proposal.circuit_context_proof_status != ProofStatus::Verified
            {
                continue;
            }

            // Operation IDs are not part of the unitary theorem. Preserve their
            // meaning by refusing to collapse identified source operations.
            if proposal.source_operation_ids.iter().any(Option::is_some) {
                continue;
            }

            let start = proposal.source_indices[0];
            let end = proposal.source_indices[1] + 1;
            let mut source_operation_indices = current.operation_origins[start..end]
                .iter()
                .flat_map(|origin| origin.source_operation_indices.iter().copied())
                .collect::<Vec<_>>();
            source_operation_indices.sort_unstable();
            source_operation_indices.dedup();

            let rule_id = proposal.rule_id.stable_name().to_owned();
            let fingerprint = proposal.fingerprint;
            let replacement = proposal.replacement;
            let replacement_count = replacement.len();
            let mut rewritten = current.clone();
            rewritten
                .circuit
                .operations
                .splice(start..end, replacement.iter().cloned().map(Operation::Gate));
            rewritten.operation_origins.splice(
                start..end,
                (0..replacement_count).map(|_| OperationOrigin {
                    source_operation_indices: source_operation_indices.clone(),
                    rule_id: Some(rule_id.clone()),
                    candidate_fingerprint: Some(fingerprint),
                }),
            );
            if rewritten.circuit.validate().is_err() {
                continue;
            }

            let key = encode_circuit(&rewritten.circuit);
            if seen.contains(&key) {
                continue;
            }

            match add_circuit(graph, &rewritten.circuit) {
                Ok(rewritten_root) => {
                    seen.insert(key.clone());
                    provenance_by_circuit.insert(key, rewritten.operation_origins.clone());
                    let _ = graph.union(root, rewritten_root);
                    queue.push_back(rewritten);
                    applied_rewrites.push(AppliedRewrite {
                        rule_id,
                        fingerprint,
                        source_operation_indices,
                        replacement_operation_count: replacement_count,
                    });
                    accepted_rewrites += 1;
                }
                Err(EGraphError::ResourceLimit) => break,
                Err(_) => break,
            }
        }

        true
    })?;

    let extraction = extract(&mut graph, root, |op, children| {
        if op.starts_with("circuit|") {
            return children.iter().sum();
        }
        operation_cost(op, cost_model).unwrap_or(f64::INFINITY)
    })?;
    let extracted = decode_circuit_expr(&extraction.expression)?;
    extracted
        .validate()
        .map_err(|error| QciEGraphError::InvalidCircuit(error.to_string()))?;
    let extracted_key = encode_circuit(&extracted);
    let origins = provenance_by_circuit.get(&extracted_key).ok_or_else(|| {
        QciEGraphError::InvalidEncoding(
            "extracted representative has no recorded source provenance".into(),
        )
    })?;
    if origins.len() != extracted.operations.len() {
        return Err(QciEGraphError::InvalidEncoding(
            "operation provenance length does not match extracted circuit".into(),
        ));
    }
    let operation_provenance = origins
        .iter()
        .enumerate()
        .map(|(output_index, origin)| OperationProvenance {
            output_index,
            source_operation_indices: origin.source_operation_indices.clone(),
            rule_id: origin.rule_id.clone(),
            candidate_fingerprint: origin.candidate_fingerprint,
        })
        .collect();

    Ok(QciEGraphResult {
        circuit: extracted,
        cost: extraction.cost,
        extraction,
        saturation,
        equivalent_circuits: seen.len(),
        accepted_rewrites,
        applied_rewrites,
        operation_provenance,
    })
}

fn add_circuit(graph: &mut EGraph, circuit: &Circuit) -> Result<super::Id, EGraphError> {
    let operations = circuit
        .operations
        .iter()
        .map(|operation| graph.add(ENode::leaf(encode_operation(operation))))
        .collect::<Result<Vec<_>, _>>()?;
    graph.add_expr(encode_circuit_header(circuit), &operations)
}

fn encode_circuit(circuit: &Circuit) -> String {
    let mut encoded = encode_circuit_header(circuit);
    for operation in &circuit.operations {
        encoded.push('|');
        encoded.push_str(&encode_operation(operation));
    }
    encoded
}

fn encode_circuit_header(circuit: &Circuit) -> String {
    format!(
        "circuit|{}|{}|{}|{}|{}",
        hex(circuit.qci_version.as_bytes()),
        circuit.num_qubits,
        circuit.num_clbits,
        encode_strings(&circuit.required_features),
        encode_strings(&circuit.optional_features),
    )
}

fn encode_strings(values: &[String]) -> String {
    format!(
        "{};{}",
        values.len(),
        values
            .iter()
            .map(|value| hex(value.as_bytes()))
            .collect::<Vec<_>>()
            .join(",")
    )
}

fn encode_operation(operation: &Operation) -> String {
    match operation {
        Operation::Gate(gate) => {
            let parameters = if gate.parameter_values.is_empty() {
                gate.params
                    .iter()
                    .map(|parameter| parameter.value)
                    .collect::<Vec<_>>()
            } else {
                gate.parameter_values
                    .iter()
                    .map(|value| match value {
                        ParameterValue::Numeric(parameter) => parameter.value,
                        ParameterValue::Expression(_) => {
                            unreachable!("symbolic parameters are rejected before QOpt encoding")
                        }
                    })
                    .collect::<Vec<_>>()
            };
            format!(
                "gate|{}|{}|{}|{}|{}",
                gate_tag(gate.gate),
                encode_u32s(&gate.targets),
                parameters
                    .iter()
                    .map(|value| format!("{:016x}", value.to_bits()))
                    .collect::<Vec<_>>()
                    .join(","),
                gate.controls
                    .iter()
                    .map(|control| format!("{}={}", control.qubit, u8::from(control.value)))
                    .collect::<Vec<_>>()
                    .join(","),
                encode_optional_string(gate.op_id.as_deref()),
            )
        }
        Operation::Measure {
            qubit,
            target,
            op_id,
        } => format!(
            "measure|{qubit}|{target}|{}",
            encode_optional_string(op_id.as_deref()),
        ),
        Operation::Reset { qubit, op_id } => {
            format!("reset|{qubit}|{}", encode_optional_string(op_id.as_deref()),)
        }
        Operation::Barrier { qubits, op_id } => format!(
            "barrier|{}|{}",
            encode_u32s(qubits),
            encode_optional_string(op_id.as_deref()),
        ),
        Operation::IfElse {
            condition,
            then_block,
            else_block,
            op_id,
        } => format!(
            "ifelse|{:?}|{}|{:?}|{}",
            condition,
            then_block,
            else_block,
            encode_optional_string(op_id.as_deref()),
        ),
    }
}

fn encode_u32s(values: &[u32]) -> String {
    values
        .iter()
        .map(u32::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

fn encode_optional_string(value: Option<&str>) -> String {
    value.map_or_else(
        || "-".to_owned(),
        |value| format!("+{}", hex(value.as_bytes())),
    )
}

fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut output = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        output.push(DIGITS[(byte >> 4) as usize] as char);
        output.push(DIGITS[(byte & 0x0f) as usize] as char);
    }
    output
}

fn unhex(value: &str) -> Result<Vec<u8>, QciEGraphError> {
    if !value.len().is_multiple_of(2) {
        return Err(QciEGraphError::InvalidEncoding(
            "odd-length hex field".into(),
        ));
    }
    value
        .as_bytes()
        .chunks(2)
        .map(|pair| {
            let digit = |byte: u8| match byte {
                b'0'..=b'9' => Ok(byte - b'0'),
                b'a'..=b'f' => Ok(byte - b'a' + 10),
                _ => Err(QciEGraphError::InvalidEncoding("invalid hex digit".into())),
            };
            Ok((digit(pair[0])? << 4) | digit(pair[1])?)
        })
        .collect()
}

fn decode_strings(value: &str) -> Result<Vec<String>, QciEGraphError> {
    let (count, encoded) = value
        .split_once(';')
        .ok_or_else(|| QciEGraphError::InvalidEncoding("missing string-list count".into()))?;
    let count = parse_u32(count)? as usize;
    if count == 0 {
        if !encoded.is_empty() {
            return Err(QciEGraphError::InvalidEncoding(
                "non-empty payload for empty string list".into(),
            ));
        }
        return Ok(Vec::new());
    }
    let values = encoded
        .split(',')
        .map(|part| {
            String::from_utf8(unhex(part)?)
                .map_err(|error| QciEGraphError::InvalidEncoding(error.to_string()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    if values.len() != count {
        return Err(QciEGraphError::InvalidEncoding(
            "string-list count does not match payload".into(),
        ));
    }
    Ok(values)
}

fn decode_optional_string(value: &str) -> Result<Option<String>, QciEGraphError> {
    if value == "-" {
        return Ok(None);
    }
    let encoded = value
        .strip_prefix('+')
        .ok_or_else(|| QciEGraphError::InvalidEncoding("invalid optional string".into()))?;
    String::from_utf8(unhex(encoded)?)
        .map(Some)
        .map_err(|error| QciEGraphError::InvalidEncoding(error.to_string()))
}

fn parse_u32(value: &str) -> Result<u32, QciEGraphError> {
    value.parse().map_err(|error: std::num::ParseIntError| {
        QciEGraphError::InvalidEncoding(error.to_string())
    })
}

fn parse_u32s(value: &str) -> Result<Vec<u32>, QciEGraphError> {
    if value.is_empty() {
        return Ok(Vec::new());
    }
    value.split(',').map(parse_u32).collect()
}

fn decode_circuit_expr(expression: &ExtractedExpr) -> Result<Circuit, QciEGraphError> {
    let mut fields = expression.op.split('|');
    if fields.next() != Some("circuit") {
        return Err(QciEGraphError::InvalidEncoding(
            "root is not a circuit".into(),
        ));
    }
    let qci_version =
        String::from_utf8(unhex(fields.next().ok_or_else(|| {
            QciEGraphError::InvalidEncoding("missing IR version".into())
        })?)?)
        .map_err(|error| QciEGraphError::InvalidEncoding(error.to_string()))?;
    let num_qubits = parse_u32(
        fields
            .next()
            .ok_or_else(|| QciEGraphError::InvalidEncoding("missing qubit count".into()))?,
    )?;
    let num_clbits = parse_u32(
        fields
            .next()
            .ok_or_else(|| QciEGraphError::InvalidEncoding("missing clbit count".into()))?,
    )?;
    let required_features = decode_strings(
        fields
            .next()
            .ok_or_else(|| QciEGraphError::InvalidEncoding("missing required features".into()))?,
    )?;
    let optional_features = decode_strings(
        fields
            .next()
            .ok_or_else(|| QciEGraphError::InvalidEncoding("missing optional features".into()))?,
    )?;
    if fields.next().is_some() {
        return Err(QciEGraphError::InvalidEncoding(
            "unexpected circuit header field".into(),
        ));
    }

    let operations = expression
        .children
        .iter()
        .map(decode_operation)
        .collect::<Result<_, _>>()?;
    Ok(Circuit {
        qci_version,
        num_qubits,
        num_clbits,
        required_features,
        optional_features,
        operations,
        blocks: Vec::new(),
    })
}

fn decode_operation(expression: &ExtractedExpr) -> Result<Operation, QciEGraphError> {
    if !expression.children.is_empty() {
        return Err(QciEGraphError::InvalidEncoding(
            "operation node must be a leaf".into(),
        ));
    }
    let fields: Vec<_> = expression.op.split('|').collect();
    match fields.as_slice() {
        ["gate", gate, targets, params, controls, op_id] => {
            let gate = decode_gate(parse_u32(gate)?)?;
            let targets = parse_u32s(targets)?;
            let params = if params.is_empty() {
                Vec::new()
            } else {
                params
                    .split(',')
                    .map(|value| {
                        let bits = u64::from_str_radix(value, 16)
                            .map_err(|error| QciEGraphError::InvalidEncoding(error.to_string()))?;
                        Ok(Parameter {
                            parameter_type: ParameterType::AngleF64Rad,
                            value: f64::from_bits(bits),
                        })
                    })
                    .collect::<Result<Vec<_>, QciEGraphError>>()?
            };
            let controls = if controls.is_empty() {
                Vec::new()
            } else {
                controls
                    .split(',')
                    .map(|value| {
                        let (qubit, polarity) = value.split_once('=').ok_or_else(|| {
                            QciEGraphError::InvalidEncoding("invalid control".into())
                        })?;
                        let value = match polarity {
                            "0" => false,
                            "1" => true,
                            _ => {
                                return Err(QciEGraphError::InvalidEncoding(
                                    "invalid control polarity".into(),
                                ))
                            }
                        };
                        Ok(Control {
                            qubit: parse_u32(qubit)?,
                            value,
                        })
                    })
                    .collect::<Result<Vec<_>, QciEGraphError>>()?
            };
            let mut operation = GateOperation::new(gate, targets);
            operation.params = params;
            operation.controls = controls;
            operation.op_id = decode_optional_string(op_id)?;
            Ok(Operation::Gate(operation))
        }
        ["measure", qubit, target, op_id] => Ok(Operation::Measure {
            qubit: parse_u32(qubit)?,
            target: parse_u32(target)?,
            op_id: decode_optional_string(op_id)?,
        }),
        ["reset", qubit, op_id] => Ok(Operation::Reset {
            qubit: parse_u32(qubit)?,
            op_id: decode_optional_string(op_id)?,
        }),
        ["barrier", qubits, op_id] => Ok(Operation::Barrier {
            qubits: parse_u32s(qubits)?,
            op_id: decode_optional_string(op_id)?,
        }),
        _ => Err(QciEGraphError::InvalidEncoding(
            "unknown operation node".into(),
        )),
    }
}

fn gate_tag(gate: Gate) -> u32 {
    match gate {
        Gate::I => 0,
        Gate::X => 1,
        Gate::Y => 2,
        Gate::Z => 3,
        Gate::H => 4,
        Gate::S => 5,
        Gate::Sdg => 6,
        Gate::T => 7,
        Gate::Tdg => 8,
        Gate::Rx => 9,
        Gate::Ry => 10,
        Gate::Rz => 11,
        Gate::Cz => 12,
        Gate::Swap => 13,
    }
}

fn decode_gate(tag: u32) -> Result<Gate, QciEGraphError> {
    Ok(match tag {
        0 => Gate::I,
        1 => Gate::X,
        2 => Gate::Y,
        3 => Gate::Z,
        4 => Gate::H,
        5 => Gate::S,
        6 => Gate::Sdg,
        7 => Gate::T,
        8 => Gate::Tdg,
        9 => Gate::Rx,
        10 => Gate::Ry,
        11 => Gate::Rz,
        12 => Gate::Cz,
        13 => Gate::Swap,
        _ => return Err(QciEGraphError::InvalidEncoding("unknown gate tag".into())),
    })
}

fn operation_cost(encoded: &str, model: CircuitCostModel) -> Option<f64> {
    let mut fields = encoded.split('|');
    match (fields.next()?, model) {
        ("gate", CircuitCostModel::GateCount) => Some(1.0),
        ("gate", CircuitCostModel::TwoQubitGateCount) => {
            let tag = fields.next()?.parse::<u32>().ok()?;
            Some(if matches!(tag, 12 | 13) { 1.0 } else { 0.0 })
        }
        ("measure" | "reset" | "barrier", _) => Some(0.0),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::egraph::SaturationStopReason;
    use quosep_qci::{ExpressionType, Gate, GateOperation, ParameterExpression, ParameterValue};

    fn gate(gate: Gate, qubit: u32) -> Operation {
        Operation::Gate(GateOperation::new(gate, vec![qubit]))
    }

    #[test]
    fn round_trips_every_qci_operation_and_metadata() {
        let mut circuit = Circuit::new(3);
        circuit.num_clbits = 2;
        circuit.required_features.push("feature|required".into());
        circuit.required_features.push(String::new());
        circuit.optional_features.push("optional;feature".into());
        circuit.optional_features.push(String::new());
        let mut rotation = GateOperation::new(Gate::Rz, vec![2]);
        rotation
            .params
            .push(Parameter::angle_radians(-0.7312345678901234));
        rotation.controls.push(Control {
            qubit: 0,
            value: false,
        });
        rotation.op_id = Some("rotation|one".into());
        circuit.operations = vec![
            Operation::Gate(rotation),
            Operation::Barrier {
                qubits: vec![2, 0],
                op_id: Some("barrier".into()),
            },
            Operation::Measure {
                qubit: 2,
                target: 1,
                op_id: None,
            },
            Operation::Reset {
                qubit: 1,
                op_id: Some("reset".into()),
            },
        ];
        let expression = ExtractedExpr {
            op: encode_circuit_header(&circuit),
            children: circuit
                .operations
                .iter()
                .map(|operation| ExtractedExpr {
                    op: encode_operation(operation),
                    children: Vec::new(),
                })
                .collect(),
        };
        assert_eq!(decode_circuit_expr(&expression).unwrap(), circuit);
        assert!(expression.op.starts_with("circuit|"));
    }

    #[test]
    fn egraph_saturation_only_adds_qproof_verified_rewrites() {
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![gate(Gate::X, 0), gate(Gate::X, 0), gate(Gate::H, 0)];
        let original = circuit.clone();
        let result = optimize_qci_circuit(
            &circuit,
            SaturationLimits {
                iterations: 32,
                e_nodes: 100,
                e_classes: 100,
            },
            CircuitCostModel::GateCount,
        )
        .unwrap();
        assert_eq!(circuit, original);
        assert_eq!(
            result.circuit.operations,
            vec![gate(Gate::I, 0), gate(Gate::H, 0)]
        );
        assert_eq!(result.cost, 2.0);
        assert!(result.accepted_rewrites >= 1);
        assert_eq!(result.applied_rewrites.len(), result.accepted_rewrites);
        assert_eq!(result.applied_rewrites[0].rule_id, "pauli.x.involution");
        assert_eq!(
            result.applied_rewrites[0].source_operation_indices,
            vec![0, 1]
        );
        assert_eq!(
            result.operation_provenance.len(),
            result.circuit.operations.len()
        );
        assert_eq!(
            result.operation_provenance[0].source_operation_indices,
            vec![0, 1]
        );
        assert_eq!(
            result.operation_provenance[0].rule_id.as_deref(),
            Some("pauli.x.involution")
        );
        assert_eq!(
            result.saturation.stop_reason,
            SaturationStopReason::Saturated
        );
    }

    #[test]
    fn egraph_applies_verified_controlled_swap_cancellation() {
        let mut circuit = Circuit::new(3);
        let mut swap = GateOperation::new(Gate::Swap, vec![0, 1]);
        swap.controls.push(Control {
            qubit: 2,
            value: false,
        });
        circuit.operations = vec![Operation::Gate(swap.clone()), Operation::Gate(swap)];
        let result = optimize_qci_circuit(
            &circuit,
            SaturationLimits::default(),
            CircuitCostModel::GateCount,
        )
        .unwrap();

        assert!(result.circuit.operations.is_empty());
        assert_eq!(result.accepted_rewrites, 1);
        assert_eq!(
            result.applied_rewrites[0].rule_id,
            "controlled-swap.involution"
        );
        assert_eq!(
            result.applied_rewrites[0].source_operation_indices,
            vec![0, 1]
        );
        assert!(result.operation_provenance.is_empty());
        assert_eq!(result.cost, 0.0);
    }

    #[test]
    fn egraph_applies_verified_cz_and_swap_involution_rules() {
        for (gate_kind, expected_rule) in
            [(Gate::Cz, "cz.involution"), (Gate::Swap, "swap.involution")]
        {
            let mut circuit = Circuit::new(3);
            circuit.operations = vec![
                Operation::Gate(GateOperation::new(gate_kind, vec![0, 2])),
                Operation::Gate(GateOperation::new(gate_kind, vec![0, 2])),
                gate(Gate::H, 1),
            ];
            let original = circuit.clone();
            let result = optimize_qci_circuit(
                &circuit,
                SaturationLimits::default(),
                CircuitCostModel::GateCount,
            )
            .unwrap();

            assert_eq!(circuit, original);
            assert_eq!(result.circuit.operations, vec![gate(Gate::H, 1)]);
            assert_eq!(result.accepted_rewrites, 1);
            assert_eq!(result.applied_rewrites[0].rule_id, expected_rule);
            assert_eq!(
                result.applied_rewrites[0].source_operation_indices,
                vec![0, 1]
            );
            assert_eq!(
                result.operation_provenance[0].source_operation_indices,
                vec![2]
            );
            assert_eq!(result.operation_provenance[0].rule_id, None);
            assert_eq!(result.cost, 1.0);
        }
    }

    #[test]
    fn operation_ids_are_not_dropped_by_proof_rewrites() {
        let mut first = GateOperation::new(Gate::X, vec![0]);
        first.op_id = Some("x-1".into());
        let mut second = GateOperation::new(Gate::X, vec![0]);
        second.op_id = Some("x-2".into());
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![Operation::Gate(first), Operation::Gate(second)];
        let result = optimize_qci_circuit(
            &circuit,
            SaturationLimits::default(),
            CircuitCostModel::GateCount,
        )
        .unwrap();
        assert_eq!(result.circuit, circuit);
        assert_eq!(result.accepted_rewrites, 0);
    }

    #[test]
    fn optimizer_preserves_canonical_numeric_parameters() {
        let mut circuit = Circuit::new(1);
        let mut rotation = GateOperation::new(Gate::Rz, vec![0]);
        rotation
            .parameter_values
            .push(ParameterValue::Numeric(Parameter::angle_radians(0.731)));
        circuit.operations.push(Operation::Gate(rotation));

        let result = optimize_qci_circuit(
            &circuit,
            SaturationLimits::default(),
            CircuitCostModel::GateCount,
        )
        .unwrap();
        let Operation::Gate(output) = &result.circuit.operations[0] else {
            panic!("gate expected");
        };
        let parameters = output.resolve_parameters(&HashMap::new()).unwrap();
        assert_eq!(parameters[0].value.to_bits(), 0.731_f64.to_bits());
    }

    #[test]
    fn symbolic_parameter_circuits_are_rejected_before_encoding() {
        let mut circuit = Circuit::new(1);
        circuit.required_features.push("parameters.symbolic".into());
        let mut rotation = GateOperation::new(Gate::Rz, vec![0]);
        rotation
            .parameter_values
            .push(ParameterValue::Expression(ParameterExpression::variable(
                "theta",
                ExpressionType::AngleF64Rad,
            )));
        circuit.operations.push(Operation::Gate(rotation));
        assert!(matches!(
            optimize_qci_circuit(
                &circuit,
                SaturationLimits::default(),
                CircuitCostModel::GateCount,
            ),
            Err(QciEGraphError::InvalidCircuit(message))
                if message.contains("does not yet optimize symbolic")
        ));
    }

    #[test]
    fn unsupported_context_is_not_merged_into_an_equivalence_class() {
        let mut circuit = Circuit::new(1);
        circuit.num_clbits = 1;
        circuit.operations = vec![
            gate(Gate::X, 0),
            gate(Gate::X, 0),
            Operation::Measure {
                qubit: 0,
                target: 0,
                op_id: None,
            },
        ];
        let result = optimize_qci_circuit(
            &circuit,
            SaturationLimits::default(),
            CircuitCostModel::GateCount,
        )
        .unwrap();
        assert_eq!(result.circuit, circuit);
        assert_eq!(result.accepted_rewrites, 0);
    }

    #[test]
    fn extracts_using_two_qubit_gate_cost() {
        let mut circuit = Circuit::new(2);
        circuit.operations = vec![
            gate(Gate::X, 0),
            gate(Gate::X, 0),
            Operation::Gate(GateOperation::new(Gate::Cz, vec![0, 1])),
        ];
        let result = optimize_qci_circuit(
            &circuit,
            SaturationLimits::default(),
            CircuitCostModel::TwoQubitGateCount,
        )
        .unwrap();
        assert_eq!(result.cost, 1.0);
        assert_eq!(result.circuit.operations, circuit.operations);
    }
}
