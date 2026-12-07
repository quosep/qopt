pub mod egraph;

use std::collections::HashSet;

use quosep_qci::{Circuit, Control, Gate, GateOperation, Operation, Parameter, ParameterType};
use quosep_qproof_catalog::{
    match_pattern, ControlledRuleDescriptor, GateSymbol, MultiQubitRuleDescriptor,
    ParameterizedRuleDescriptor, CONTROLLED_SWAP_RULE_V1, CZ_INVOLUTION_RULE_V1,
    ROTATION_Z_COMPOSITION_RULE_V1, RULES_V1, SWAP_INVOLUTION_RULE_V1,
};
pub use quosep_qproof_catalog::{EquivalenceKind, RuleDescriptor, RuleId};
use sha2::{Digest, Sha256};
use thiserror::Error;

/// The immutable QProof revision whose catalog is embedded by this QOpt build.
pub const QPROOF_CATALOG_REVISION: &str = "78ebf015c9f294999e2d465988ba8fba45a97f7f";

/// An immutable snapshot of the proof catalog used for candidate generation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofCatalog {
    revision: &'static str,
    rules: Vec<RuleDescriptor>,
    controlled_swap_rule: Option<ControlledRuleDescriptor>,
    multi_qubit_rules: Vec<MultiQubitRuleDescriptor>,
    rotation_z_composition_rule: Option<ParameterizedRuleDescriptor>,
    trusted: bool,
}

impl ProofCatalog {
    /// Returns the canonical QProof v1 catalog from the pinned shared crate.
    pub fn qproof_v1() -> Self {
        Self {
            revision: QPROOF_CATALOG_REVISION,
            rules: RULES_V1.to_vec(),
            controlled_swap_rule: Some(CONTROLLED_SWAP_RULE_V1),
            multi_qubit_rules: vec![CZ_INVOLUTION_RULE_V1, SWAP_INVOLUTION_RULE_V1],
            rotation_z_composition_rule: Some(ROTATION_Z_COMPOSITION_RULE_V1),
            trusted: true,
        }
    }

    /// Creates a catalog that is not trusted as proof evidence.
    ///
    /// Matching rule names and theorem-reference strings are insufficient to
    /// establish that a catalog was kernel-checked. Only the built-in pinned
    /// QProof catalog is marked trusted by this crate.
    pub fn from_untrusted(revision: &'static str, rules: Vec<RuleDescriptor>) -> Self {
        Self::from_untrusted_with_controlled_swap_rule(revision, rules, None)
    }

    /// Creates an untrusted catalog with an optional controlled-SWAP descriptor.
    /// Even a descriptor copied from the built-in catalog remains unverified.
    pub fn from_untrusted_with_controlled_swap_rule(
        revision: &'static str,
        rules: Vec<RuleDescriptor>,
        controlled_swap_rule: Option<ControlledRuleDescriptor>,
    ) -> Self {
        Self::from_untrusted_with_rules(revision, rules, controlled_swap_rule, Vec::new())
    }

    /// Creates an untrusted catalog containing the complete descriptor families.
    /// Even descriptors copied from the built-in catalog remain unverified.
    pub fn from_untrusted_with_rules(
        revision: &'static str,
        rules: Vec<RuleDescriptor>,
        controlled_swap_rule: Option<ControlledRuleDescriptor>,
        multi_qubit_rules: Vec<MultiQubitRuleDescriptor>,
    ) -> Self {
        Self::from_untrusted_with_all_rules(
            revision,
            rules,
            controlled_swap_rule,
            multi_qubit_rules,
            None,
        )
    }

    pub fn from_untrusted_with_all_rules(
        revision: &'static str,
        rules: Vec<RuleDescriptor>,
        controlled_swap_rule: Option<ControlledRuleDescriptor>,
        multi_qubit_rules: Vec<MultiQubitRuleDescriptor>,
        rotation_z_composition_rule: Option<ParameterizedRuleDescriptor>,
    ) -> Self {
        Self {
            revision,
            rules,
            controlled_swap_rule,
            multi_qubit_rules,
            rotation_z_composition_rule,
            trusted: false,
        }
    }

    pub fn revision(&self) -> &'static str {
        self.revision
    }

    pub fn rules(&self) -> &[RuleDescriptor] {
        &self.rules
    }

    fn find(&self, id: RuleId) -> Option<&RuleDescriptor> {
        self.rules.iter().find(|rule| rule.id == id)
    }

    fn controlled_swap_rule(&self) -> Option<&ControlledRuleDescriptor> {
        self.controlled_swap_rule.as_ref()
    }

    fn multi_qubit_rule(&self, id: RuleId) -> Option<&MultiQubitRuleDescriptor> {
        self.multi_qubit_rules.iter().find(|rule| rule.id == id)
    }

    fn rotation_z_composition_rule(&self) -> Option<&ParameterizedRuleDescriptor> {
        self.rotation_z_composition_rule.as_ref()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofStatus {
    Verified,
    Unverified,
    Unavailable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructuralDelta {
    pub operations_before: usize,
    pub operations_after: usize,
    pub operations_removed: usize,
}

/// A proposal only. QOpt v1 never applies this replacement to the input circuit.
#[derive(Debug, Clone, PartialEq)]
pub struct RewriteCandidate {
    pub fingerprint_version: u32,
    pub fingerprint: [u8; 32],
    pub rule_id: RuleId,
    pub rule_version: u32,
    pub theorem_ref: &'static str,
    pub circuit_context_theorem_ref: Option<&'static str>,
    pub proof_catalog_revision: &'static str,
    pub source_indices: [usize; 2],
    pub source_operation_ids: [Option<String>; 2],
    pub replacement: Vec<GateOperation>,
    pub local_proof_status: ProofStatus,
    pub circuit_context_proof_status: ProofStatus,
    pub structural_delta: StructuralDelta,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RejectionReason {
    MissingRule,
    RuleVersionMismatch { expected: u32, actual: u32 },
    MissingTheoremReference,
    NonExactEquivalence,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RejectedCandidate {
    pub source_indices: [usize; 2],
    pub rule_id: RuleId,
    pub reason: RejectionReason,
}

#[derive(Debug, Clone, PartialEq)]
pub struct OptimizationResult {
    pub proof_catalog_revision: &'static str,
    pub candidates: Vec<RewriteCandidate>,
    pub rejected: Vec<RejectedCandidate>,
}

#[derive(Debug, Error)]
pub enum OptimizationError {
    #[error("invalid QCI circuit: {0}")]
    InvalidCircuit(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedRewrite {
    pub rule_id: String,
    pub fingerprint: [u8; 32],
    pub source_operation_indices: [usize; 2],
    pub replacement_operation_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedOperationProvenance {
    pub output_index: usize,
    pub source_operation_indices: Vec<usize>,
    pub rule_id: Option<String>,
    pub candidate_fingerprint: Option<[u8; 32]>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct SelectedOptimizationResult {
    pub circuit: Circuit,
    pub applied_rewrites: Vec<SelectedRewrite>,
    pub operation_provenance: Vec<SelectedOperationProvenance>,
}

#[derive(Debug, Error)]
pub enum ApplyCandidatesError {
    #[error("invalid QCI circuit: {0}")]
    InvalidCircuit(String),
    #[error("no candidate matches fingerprint {0}")]
    UnknownFingerprint(String),
    #[error("candidate fingerprint was selected more than once: {0}")]
    DuplicateFingerprint(String),
    #[error("candidate {0} is not verified in both local and circuit context")]
    UnverifiedCandidate(String),
    #[error("candidate {0} touches an operation with an op_id; applying it would discard observable metadata")]
    IdentifiedOperation(String),
    #[error("selected candidates overlap at source operation index {0}")]
    OverlappingCandidates(usize),
}

/// Applies exactly the candidates selected by their full 32-byte fingerprints.
///
/// Fingerprints are resolved against a fresh deterministic generation pass on
/// the exact input circuit and pinned QProof catalog. Unknown, duplicate,
/// unverified, metadata-destructive, or overlapping selections are rejected.
/// An empty selection returns an unchanged clone. The input is never mutated.
pub fn apply_selected_candidates(
    circuit: &Circuit,
    fingerprints: &[[u8; 32]],
) -> Result<SelectedOptimizationResult, ApplyCandidatesError> {
    circuit
        .validate()
        .map_err(|error| ApplyCandidatesError::InvalidCircuit(error.to_string()))?;

    let generated = generate_candidates(circuit, &ProofCatalog::qproof_v1())
        .map_err(|error| ApplyCandidatesError::InvalidCircuit(error.to_string()))?;
    let mut selected = Vec::with_capacity(fingerprints.len());
    let mut requested = HashSet::new();

    for fingerprint in fingerprints {
        let fingerprint_text = encode_fingerprint(fingerprint);
        if !requested.insert(*fingerprint) {
            return Err(ApplyCandidatesError::DuplicateFingerprint(fingerprint_text));
        }
        let candidate = generated
            .candidates
            .iter()
            .find(|candidate| candidate.fingerprint == *fingerprint)
            .ok_or_else(|| ApplyCandidatesError::UnknownFingerprint(fingerprint_text.clone()))?;
        if candidate.local_proof_status != ProofStatus::Verified
            || candidate.circuit_context_proof_status != ProofStatus::Verified
        {
            return Err(ApplyCandidatesError::UnverifiedCandidate(fingerprint_text));
        }
        if candidate.source_operation_ids.iter().any(Option::is_some) {
            return Err(ApplyCandidatesError::IdentifiedOperation(fingerprint_text));
        }
        selected.push(candidate.clone());
    }

    selected.sort_by_key(|candidate| candidate.source_indices);
    let mut occupied = HashSet::new();
    for candidate in &selected {
        for index in candidate.source_indices {
            if !occupied.insert(index) {
                return Err(ApplyCandidatesError::OverlappingCandidates(index));
            }
        }
    }

    let mut circuit_out = circuit.clone();
    circuit_out.operations.clear();
    let mut applied_rewrites = Vec::with_capacity(selected.len());
    let mut operation_provenance = Vec::new();
    let mut selected_by_start = selected
        .into_iter()
        .map(|candidate| (candidate.source_indices[0], candidate))
        .collect::<std::collections::BTreeMap<_, _>>();

    let mut index = 0;
    while index < circuit.operations.len() {
        if let Some(candidate) = selected_by_start.remove(&index) {
            let replacement_count = candidate.replacement.len();
            let rule_id = candidate.rule_id.stable_name().to_owned();
            for replacement in candidate.replacement {
                let output_index = circuit_out.operations.len();
                circuit_out.operations.push(Operation::Gate(replacement));
                operation_provenance.push(SelectedOperationProvenance {
                    output_index,
                    source_operation_indices: candidate.source_indices.to_vec(),
                    rule_id: Some(rule_id.clone()),
                    candidate_fingerprint: Some(candidate.fingerprint),
                });
            }
            applied_rewrites.push(SelectedRewrite {
                rule_id,
                fingerprint: candidate.fingerprint,
                source_operation_indices: candidate.source_indices,
                replacement_operation_count: replacement_count,
            });
            index += 2;
        } else {
            let output_index = circuit_out.operations.len();
            circuit_out
                .operations
                .push(circuit.operations[index].clone());
            operation_provenance.push(SelectedOperationProvenance {
                output_index,
                source_operation_indices: vec![index],
                rule_id: None,
                candidate_fingerprint: None,
            });
            index += 1;
        }
    }

    circuit_out
        .validate()
        .map_err(|error| ApplyCandidatesError::InvalidCircuit(error.to_string()))?;
    Ok(SelectedOptimizationResult {
        circuit: circuit_out,
        applied_rewrites,
        operation_provenance,
    })
}

fn encode_fingerprint(fingerprint: &[u8; 32]) -> String {
    fingerprint
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

/// Scans adjacent QCI operations and returns proof-gated rewrite proposals.
///
/// The input circuit is validated and never mutated. Candidate generation is
/// deterministic and limited to the QProof v1 catalog, including multi-qubit rules.
pub fn generate_candidates(
    circuit: &Circuit,
    catalog: &ProofCatalog,
) -> Result<OptimizationResult, OptimizationError> {
    circuit
        .validate()
        .map_err(|error| OptimizationError::InvalidCircuit(error.to_string()))?;

    let mut result = OptimizationResult {
        proof_catalog_revision: catalog.revision,
        candidates: Vec::new(),
        rejected: Vec::new(),
    };

    for index in 0..circuit.operations.len().saturating_sub(1) {
        if let (Operation::Gate(left), Operation::Gate(right)) =
            (&circuit.operations[index], &circuit.operations[index + 1])
        {
            if let Some(rule_id) = recognize_multi_qubit_pair(left, right) {
                let Some(descriptor) = catalog.multi_qubit_rule(rule_id) else {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id,
                        reason: RejectionReason::MissingRule,
                    });
                    continue;
                };
                if descriptor.version != 1 {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id,
                        reason: RejectionReason::RuleVersionMismatch {
                            expected: 1,
                            actual: descriptor.version,
                        },
                    });
                    continue;
                }
                if descriptor.equivalence != EquivalenceKind::ExactOperator {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id,
                        reason: RejectionReason::NonExactEquivalence,
                    });
                    continue;
                }
                if descriptor.theorem_ref.is_empty()
                    || descriptor.circuit_context_theorem_ref.is_empty()
                {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id,
                        reason: RejectionReason::MissingTheoremReference,
                    });
                    continue;
                }

                let source_operation_ids = [
                    circuit.operations[index].op_id().map(str::to_owned),
                    circuit.operations[index + 1].op_id().map(str::to_owned),
                ];
                let fingerprint = multi_qubit_candidate_fingerprint(
                    circuit,
                    catalog.revision,
                    descriptor,
                    [index, index + 1],
                );
                let context_available = supports_unitary_gate_context(circuit);
                result.candidates.push(RewriteCandidate {
                    fingerprint_version: 5,
                    fingerprint,
                    rule_id,
                    rule_version: descriptor.version,
                    theorem_ref: descriptor.theorem_ref,
                    circuit_context_theorem_ref: Some(descriptor.circuit_context_theorem_ref),
                    proof_catalog_revision: catalog.revision,
                    source_indices: [index, index + 1],
                    source_operation_ids,
                    replacement: Vec::new(),
                    local_proof_status: if catalog.trusted {
                        ProofStatus::Verified
                    } else {
                        ProofStatus::Unverified
                    },
                    circuit_context_proof_status: if !context_available {
                        ProofStatus::Unavailable
                    } else if catalog.trusted {
                        ProofStatus::Verified
                    } else {
                        ProofStatus::Unverified
                    },
                    structural_delta: StructuralDelta {
                        operations_before: 2,
                        operations_after: 0,
                        operations_removed: 2,
                    },
                });
                continue;
            }

            if matches_controlled_swap_pair(left, right) {
                let rule_id = RuleId::ControlledSwapInvolution;
                let Some(descriptor) = catalog.controlled_swap_rule() else {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id,
                        reason: RejectionReason::MissingRule,
                    });
                    continue;
                };
                if descriptor.version != 1 {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id,
                        reason: RejectionReason::RuleVersionMismatch {
                            expected: 1,
                            actual: descriptor.version,
                        },
                    });
                    continue;
                }
                if descriptor.equivalence != EquivalenceKind::ExactOperator {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id,
                        reason: RejectionReason::NonExactEquivalence,
                    });
                    continue;
                }
                if descriptor.theorem_ref.is_empty()
                    || descriptor.circuit_context_theorem_ref.is_empty()
                {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id,
                        reason: RejectionReason::MissingTheoremReference,
                    });
                    continue;
                }

                let source_operation_ids = [
                    circuit.operations[index].op_id().map(str::to_owned),
                    circuit.operations[index + 1].op_id().map(str::to_owned),
                ];
                let fingerprint = controlled_swap_candidate_fingerprint(
                    circuit,
                    catalog.revision,
                    descriptor,
                    [index, index + 1],
                );
                let context_available = supports_controlled_swap_context(circuit);
                result.candidates.push(RewriteCandidate {
                    fingerprint_version: 4,
                    fingerprint,
                    rule_id,
                    rule_version: descriptor.version,
                    theorem_ref: descriptor.theorem_ref,
                    circuit_context_theorem_ref: Some(descriptor.circuit_context_theorem_ref),
                    proof_catalog_revision: catalog.revision,
                    source_indices: [index, index + 1],
                    source_operation_ids,
                    replacement: Vec::new(),
                    local_proof_status: if catalog.trusted {
                        ProofStatus::Verified
                    } else {
                        ProofStatus::Unverified
                    },
                    circuit_context_proof_status: if !context_available {
                        ProofStatus::Unavailable
                    } else if catalog.trusted {
                        ProofStatus::Verified
                    } else {
                        ProofStatus::Unverified
                    },
                    structural_delta: StructuralDelta {
                        operations_before: 2,
                        operations_after: 0,
                        operations_removed: 2,
                    },
                });
                continue;
            }
        }

        if let (Operation::Gate(left), Operation::Gate(right)) =
            (&circuit.operations[index], &circuit.operations[index + 1])
        {
            if left.gate == Gate::Rz
                && right.gate == Gate::Rz
                && left.targets.len() == 1
                && right.targets == left.targets
                && right.controls == left.controls
                && left.params.len() == 1
                && right.params.len() == 1
                && left.params[0].parameter_type == ParameterType::AngleF64Rad
                && right.params[0].parameter_type == ParameterType::AngleF64Rad
                && left.params[0].value.is_finite()
                && right.params[0].value.is_finite()
            {
                let Some(descriptor) = catalog.rotation_z_composition_rule() else {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id: RuleId::RotationZCompose,
                        reason: RejectionReason::MissingRule,
                    });
                    continue;
                };
                if descriptor.version != 1 {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id: descriptor.id,
                        reason: RejectionReason::RuleVersionMismatch {
                            expected: 1,
                            actual: descriptor.version,
                        },
                    });
                    continue;
                }
                if descriptor.equivalence != EquivalenceKind::ExactOperator {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id: descriptor.id,
                        reason: RejectionReason::NonExactEquivalence,
                    });
                    continue;
                }
                if descriptor.theorem_ref.is_empty()
                    || descriptor.circuit_context_theorem_ref.is_empty()
                {
                    result.rejected.push(RejectedCandidate {
                        source_indices: [index, index + 1],
                        rule_id: descriptor.id,
                        reason: RejectionReason::MissingTheoremReference,
                    });
                    continue;
                }
                let (sum, residual) = two_sum(left.params[0].value, right.params[0].value);
                if !sum.is_finite() || residual != 0.0 {
                    continue;
                }
                let mut replacement_gate = GateOperation::new(Gate::Rz, left.targets.clone());
                replacement_gate.params.push(Parameter::angle_radians(sum));
                replacement_gate.controls = left.controls.clone();
                let source_operation_ids = [
                    circuit.operations[index].op_id().map(str::to_owned),
                    circuit.operations[index + 1].op_id().map(str::to_owned),
                ];
                let context_available = supports_unitary_gate_context(circuit);
                let fingerprint = parameterized_candidate_fingerprint(
                    circuit,
                    catalog.revision,
                    descriptor,
                    [index, index + 1],
                );
                result.candidates.push(RewriteCandidate {
                    fingerprint_version: 6,
                    fingerprint,
                    rule_id: descriptor.id,
                    rule_version: descriptor.version,
                    theorem_ref: descriptor.theorem_ref,
                    circuit_context_theorem_ref: Some(descriptor.circuit_context_theorem_ref),
                    proof_catalog_revision: catalog.revision,
                    source_indices: [index, index + 1],
                    source_operation_ids,
                    replacement: vec![replacement_gate],
                    local_proof_status: if catalog.trusted {
                        ProofStatus::Verified
                    } else {
                        ProofStatus::Unverified
                    },
                    circuit_context_proof_status: if !context_available {
                        ProofStatus::Unavailable
                    } else if catalog.trusted {
                        ProofStatus::Verified
                    } else {
                        ProofStatus::Unverified
                    },
                    structural_delta: StructuralDelta {
                        operations_before: 2,
                        operations_after: 1,
                        operations_removed: 1,
                    },
                });
                continue;
            }
        }

        let Some((rule_id, target, replacement_gate, controls)) =
            recognize_pair(&circuit.operations[index], &circuit.operations[index + 1])
        else {
            continue;
        };

        let Some(descriptor) = catalog.find(rule_id) else {
            result.rejected.push(RejectedCandidate {
                source_indices: [index, index + 1],
                rule_id,
                reason: RejectionReason::MissingRule,
            });
            continue;
        };

        if descriptor.version != 1 {
            result.rejected.push(RejectedCandidate {
                source_indices: [index, index + 1],
                rule_id,
                reason: RejectionReason::RuleVersionMismatch {
                    expected: 1,
                    actual: descriptor.version,
                },
            });
            continue;
        }
        if descriptor.theorem_ref.is_empty() {
            result.rejected.push(RejectedCandidate {
                source_indices: [index, index + 1],
                rule_id,
                reason: RejectionReason::MissingTheoremReference,
            });
            continue;
        }
        if descriptor.equivalence != EquivalenceKind::ExactOperator {
            result.rejected.push(RejectedCandidate {
                source_indices: [index, index + 1],
                rule_id,
                reason: RejectionReason::NonExactEquivalence,
            });
            continue;
        }

        let source_operation_ids = [
            circuit.operations[index].op_id().map(str::to_owned),
            circuit.operations[index + 1].op_id().map(str::to_owned),
        ];
        let mut replacement_gate_operation = GateOperation::new(replacement_gate, vec![target]);
        replacement_gate_operation.controls = controls.clone();
        let replacement = vec![replacement_gate_operation];
        let use_controlled_context = circuit.operations.iter().any(
            |operation| matches!(operation, Operation::Gate(gate) if !gate.controls.is_empty()),
        );
        let context_theorem_ref = if use_controlled_context {
            descriptor.controlled_circuit_context_theorem_ref
        } else {
            descriptor.circuit_context_theorem_ref
        };
        let fingerprint =
            candidate_fingerprint(circuit, catalog.revision, descriptor, [index, index + 1]);

        result.candidates.push(RewriteCandidate {
            fingerprint_version: 3,
            fingerprint,
            rule_id,
            rule_version: descriptor.version,
            theorem_ref: descriptor.theorem_ref,
            circuit_context_theorem_ref: if context_theorem_ref.is_empty() {
                None
            } else {
                Some(context_theorem_ref)
            },
            proof_catalog_revision: catalog.revision,
            source_indices: [index, index + 1],
            source_operation_ids,
            replacement,
            local_proof_status: if catalog.trusted {
                ProofStatus::Verified
            } else {
                ProofStatus::Unverified
            },
            circuit_context_proof_status: if !supports_qci_controlled_embedded_context(circuit)
                || context_theorem_ref.is_empty()
            {
                ProofStatus::Unavailable
            } else if catalog.trusted {
                ProofStatus::Verified
            } else {
                ProofStatus::Unverified
            },
            structural_delta: StructuralDelta {
                operations_before: 2,
                operations_after: 1,
                operations_removed: 1,
            },
        });
    }

    Ok(result)
}

/// Recognizes the exact ordered-target CZ/SWAP involution patterns.
fn recognize_multi_qubit_pair(left: &GateOperation, right: &GateOperation) -> Option<RuleId> {
    if left.gate != right.gate
        || !matches!(left.gate, Gate::Cz | Gate::Swap)
        || left.targets.len() != 2
        || right.targets.len() != 2
        || left.targets != right.targets
        || left.targets[0] == left.targets[1]
        || !left.params.is_empty()
        || !right.params.is_empty()
        || !left.controls.is_empty()
        || !right.controls.is_empty()
    {
        return None;
    }

    Some(match left.gate {
        Gate::Cz => RuleId::CzInvolution,
        Gate::Swap => RuleId::SwapInvolution,
        _ => return None,
    })
}

/// Checks whether two QCI gate operations satisfy the controlled-SWAP
/// cancellation pattern. The enclosing circuit is validated separately.
fn matches_controlled_swap_pair(left: &GateOperation, right: &GateOperation) -> bool {
    if left.gate != Gate::Swap
        || right.gate != Gate::Swap
        || !left.params.is_empty()
        || !right.params.is_empty()
        || left.targets.len() != 2
        || right.targets.len() != 2
        || left.targets != right.targets
        || left.controls != right.controls
    {
        return false;
    }

    let target_left = left.targets[0];
    let target_right = left.targets[1];
    if target_left == target_right {
        return false;
    }

    let mut seen_controls = HashSet::new();
    left.controls.iter().all(|control| {
        control.qubit != target_left
            && control.qubit != target_right
            && seen_controls.insert(control.qubit)
    })
}

/// QProof's generic context theorems quantify over arbitrary state
/// transformations. A validated, gate-only QCI circuit composes such
/// transformations, including multi-qubit and parameterized unitary gates.
fn supports_unitary_gate_context(circuit: &Circuit) -> bool {
    circuit.num_qubits > 0
        && circuit.num_clbits == 0
        && circuit.required_features.is_empty()
        && circuit.optional_features.is_empty()
        && circuit
            .operations
            .iter()
            .all(|operation| matches!(operation, Operation::Gate(_)))
}

/// Checks whether the complete QCI circuit is a composable unitary context.
fn supports_controlled_swap_context(circuit: &Circuit) -> bool {
    supports_unitary_gate_context(circuit)
}

/// Checks whether the complete QCI circuit is a composable unitary context.
fn supports_qci_controlled_embedded_context(circuit: &Circuit) -> bool {
    supports_unitary_gate_context(circuit)
}

fn recognize_pair(
    left: &Operation,
    right: &Operation,
) -> Option<(RuleId, u32, Gate, Vec<Control>)> {
    let (Operation::Gate(left), Operation::Gate(right)) = (left, right) else {
        return None;
    };
    if left.targets.len() != 1
        || right.targets.len() != 1
        || left.targets[0] != right.targets[0]
        || left.controls != right.controls
    {
        return None;
    }

    let is_rotation = matches!(left.gate, Gate::Rx | Gate::Ry | Gate::Rz);
    if is_rotation {
        if left.gate != right.gate
            || left.params.len() != 1
            || right.params.len() != 1
            || left.params[0].parameter_type != ParameterType::AngleF64Rad
            || right.params[0].parameter_type != ParameterType::AngleF64Rad
            || !left.params[0].value.is_finite()
            || !right.params[0].value.is_finite()
            || right.params[0].value != -left.params[0].value
        {
            return None;
        }
    } else if !left.params.is_empty() || !right.params.is_empty() {
        return None;
    }

    let left_symbol = gate_symbol(left.gate)?;
    let right_symbol = gate_symbol(right.gate)?;
    let (descriptor, replacement) = match_pattern(left_symbol, right_symbol)?;
    Some((
        descriptor.id,
        left.targets[0],
        qci_gate(replacement)?,
        left.controls.clone(),
    ))
}

fn gate_symbol(gate: Gate) -> Option<GateSymbol> {
    Some(match gate {
        Gate::I => GateSymbol::I,
        Gate::X => GateSymbol::X,
        Gate::Y => GateSymbol::Y,
        Gate::Z => GateSymbol::Z,
        Gate::H => GateSymbol::H,
        Gate::S => GateSymbol::S,
        Gate::Sdg => GateSymbol::Sdg,
        Gate::T => GateSymbol::T,
        Gate::Tdg => GateSymbol::Tdg,
        Gate::Rx => GateSymbol::Rx,
        Gate::Ry => GateSymbol::Ry,
        Gate::Rz => GateSymbol::Rz,
        _ => return None,
    })
}

fn qci_gate(gate: GateSymbol) -> Option<Gate> {
    Some(match gate {
        GateSymbol::I => Gate::I,
        GateSymbol::X => Gate::X,
        GateSymbol::Y => Gate::Y,
        GateSymbol::Z => Gate::Z,
        GateSymbol::H => Gate::H,
        GateSymbol::S => Gate::S,
        GateSymbol::Sdg => Gate::Sdg,
        GateSymbol::T => Gate::T,
        GateSymbol::Tdg => Gate::Tdg,
        GateSymbol::Rx => Gate::Rx,
        GateSymbol::Ry => Gate::Ry,
        GateSymbol::Rz => Gate::Rz,
    })
}

fn two_sum(left: f64, right: f64) -> (f64, f64) {
    let sum = left + right;
    let right_virtual = sum - left;
    let residual = (left - (sum - right_virtual)) + (right - right_virtual);
    (sum, residual)
}

fn parameterized_candidate_fingerprint(
    circuit: &Circuit,
    catalog_revision: &str,
    descriptor: &ParameterizedRuleDescriptor,
    source_indices: [usize; 2],
) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(b"QUOSEP-QOPT-CANDIDATE-V6-PARAMETERIZED\0");
    hash_string(&mut hash, &circuit.ir_version);
    hash.update(circuit.num_qubits.to_le_bytes());
    hash.update(circuit.num_clbits.to_le_bytes());
    hash_strings(&mut hash, &circuit.required_features);
    hash_strings(&mut hash, &circuit.optional_features);
    hash.update((circuit.operations.len() as u64).to_le_bytes());
    for operation in &circuit.operations {
        hash_operation(&mut hash, operation);
    }
    hash_string(&mut hash, catalog_revision);
    hash_string(&mut hash, descriptor.id.stable_name());
    hash.update(descriptor.version.to_le_bytes());
    hash_string(&mut hash, descriptor.theorem_ref);
    hash_string(&mut hash, descriptor.circuit_context_theorem_ref);
    hash_string(&mut hash, descriptor.precondition);
    hash.update([match descriptor.equivalence {
        EquivalenceKind::ExactOperator => 0,
        EquivalenceKind::UpToGlobalPhase => 1,
    }]);
    hash.update((source_indices[0] as u64).to_le_bytes());
    hash.update((source_indices[1] as u64).to_le_bytes());
    hash.finalize().into()
}

fn controlled_swap_candidate_fingerprint(
    circuit: &Circuit,
    catalog_revision: &str,
    descriptor: &ControlledRuleDescriptor,
    source_indices: [usize; 2],
) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(b"QUOSEP-QOPT-CANDIDATE-V4-CONTROLLED-SWAP\0");
    hash_string(&mut hash, &circuit.ir_version);
    hash.update(circuit.num_qubits.to_le_bytes());
    hash.update(circuit.num_clbits.to_le_bytes());
    hash_strings(&mut hash, &circuit.required_features);
    hash_strings(&mut hash, &circuit.optional_features);
    hash.update((circuit.operations.len() as u64).to_le_bytes());
    for operation in &circuit.operations {
        hash_operation(&mut hash, operation);
    }
    hash_string(&mut hash, catalog_revision);
    hash_string(&mut hash, descriptor.id.stable_name());
    hash.update(descriptor.version.to_le_bytes());
    hash_string(&mut hash, descriptor.theorem_ref);
    hash_string(&mut hash, descriptor.circuit_context_theorem_ref);
    hash_string(&mut hash, descriptor.precondition);
    hash.update([match descriptor.equivalence {
        EquivalenceKind::ExactOperator => 0,
        EquivalenceKind::UpToGlobalPhase => 1,
    }]);
    hash.update((source_indices[0] as u64).to_le_bytes());
    hash.update((source_indices[1] as u64).to_le_bytes());
    hash.finalize().into()
}

fn multi_qubit_candidate_fingerprint(
    circuit: &Circuit,
    catalog_revision: &str,
    descriptor: &MultiQubitRuleDescriptor,
    source_indices: [usize; 2],
) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(b"QUOSEP-QOPT-CANDIDATE-V5-MULTI-QUBIT\0");
    hash_string(&mut hash, &circuit.ir_version);
    hash.update(circuit.num_qubits.to_le_bytes());
    hash.update(circuit.num_clbits.to_le_bytes());
    hash_strings(&mut hash, &circuit.required_features);
    hash_strings(&mut hash, &circuit.optional_features);
    hash.update((circuit.operations.len() as u64).to_le_bytes());
    for operation in &circuit.operations {
        hash_operation(&mut hash, operation);
    }
    hash_string(&mut hash, catalog_revision);
    hash_string(&mut hash, descriptor.id.stable_name());
    hash.update(descriptor.version.to_le_bytes());
    hash_string(&mut hash, descriptor.theorem_ref);
    hash_string(&mut hash, descriptor.circuit_context_theorem_ref);
    hash_string(&mut hash, descriptor.precondition);
    hash.update([match descriptor.equivalence {
        EquivalenceKind::ExactOperator => 0,
        EquivalenceKind::UpToGlobalPhase => 1,
    }]);
    hash.update((source_indices[0] as u64).to_le_bytes());
    hash.update((source_indices[1] as u64).to_le_bytes());
    hash.finalize().into()
}

fn candidate_fingerprint(
    circuit: &Circuit,
    catalog_revision: &str,
    descriptor: &RuleDescriptor,
    source_indices: [usize; 2],
) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(b"QUOSEP-QOPT-CANDIDATE-V3\0");
    hash_string(&mut hash, &circuit.ir_version);
    hash.update(circuit.num_qubits.to_le_bytes());
    hash.update(circuit.num_clbits.to_le_bytes());
    hash_strings(&mut hash, &circuit.required_features);
    hash_strings(&mut hash, &circuit.optional_features);
    hash.update((circuit.operations.len() as u64).to_le_bytes());
    for operation in &circuit.operations {
        hash_operation(&mut hash, operation);
    }
    hash_string(&mut hash, catalog_revision);
    hash_string(&mut hash, descriptor.id.stable_name());
    hash.update(descriptor.version.to_le_bytes());
    hash_string(&mut hash, descriptor.theorem_ref);
    hash_string(&mut hash, descriptor.circuit_context_theorem_ref);
    hash_string(&mut hash, descriptor.controlled_circuit_context_theorem_ref);
    hash_string(&mut hash, descriptor.precondition);
    hash.update([match descriptor.equivalence {
        EquivalenceKind::ExactOperator => 0,
        EquivalenceKind::UpToGlobalPhase => 1,
    }]);
    hash.update((source_indices[0] as u64).to_le_bytes());
    hash.update((source_indices[1] as u64).to_le_bytes());
    hash.finalize().into()
}

fn hash_string(hash: &mut Sha256, value: &str) {
    hash.update((value.len() as u64).to_le_bytes());
    hash.update(value.as_bytes());
}

fn hash_strings(hash: &mut Sha256, values: &[String]) {
    hash.update((values.len() as u64).to_le_bytes());
    for value in values {
        hash_string(hash, value);
    }
}

fn hash_optional_string(hash: &mut Sha256, value: Option<&str>) {
    match value {
        Some(value) => {
            hash.update([1]);
            hash_string(hash, value);
        }
        None => {
            hash.update([0]);
        }
    }
}

fn hash_operation(hash: &mut Sha256, operation: &Operation) {
    match operation {
        Operation::Gate(gate) => {
            hash.update([0]);
            hash.update([gate_tag(gate.gate)]);
            hash.update((gate.targets.len() as u64).to_le_bytes());
            for target in &gate.targets {
                hash.update(target.to_le_bytes());
            }
            hash.update((gate.params.len() as u64).to_le_bytes());
            for parameter in &gate.params {
                match parameter.parameter_type {
                    ParameterType::AngleF64Rad => hash.update([0]),
                };
                hash.update(parameter.value.to_bits().to_le_bytes());
            }
            hash.update((gate.controls.len() as u64).to_le_bytes());
            for control in &gate.controls {
                hash.update(control.qubit.to_le_bytes());
                hash.update([u8::from(control.value)]);
            }
            hash_optional_string(hash, gate.op_id.as_deref());
        }
        Operation::Measure {
            qubit,
            target,
            op_id,
        } => {
            hash.update([1]);
            hash.update(qubit.to_le_bytes());
            hash.update(target.to_le_bytes());
            hash_optional_string(hash, op_id.as_deref());
        }
        Operation::Reset { qubit, op_id } => {
            hash.update([2]);
            hash.update(qubit.to_le_bytes());
            hash_optional_string(hash, op_id.as_deref());
        }
        Operation::Barrier { qubits, op_id } => {
            hash.update([3]);
            hash.update((qubits.len() as u64).to_le_bytes());
            for qubit in qubits {
                hash.update(qubit.to_le_bytes());
            }
            hash_optional_string(hash, op_id.as_deref());
        }
    }
}

const fn gate_tag(gate: Gate) -> u8 {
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

#[cfg(test)]
mod tests {
    use super::*;
    use quosep_qci::{Control, Parameter};

    fn gate(gate: Gate, qubit: u32, op_id: &str) -> Operation {
        let mut operation = GateOperation::new(gate, vec![qubit]);
        operation.op_id = Some(op_id.to_owned());
        Operation::Gate(operation)
    }

    #[test]
    fn generates_all_qproof_v1_adjacent_candidates_in_order() {
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![
            gate(Gate::X, 0, "x-1"),
            gate(Gate::X, 0, "x-2"),
            gate(Gate::Y, 0, "y-1"),
            gate(Gate::Y, 0, "y-2"),
            gate(Gate::Z, 0, "z-1"),
            gate(Gate::Z, 0, "z-2"),
            gate(Gate::S, 0, "s-1"),
            gate(Gate::Sdg, 0, "sdg-1"),
            gate(Gate::Sdg, 0, "sdg-2"),
            gate(Gate::S, 0, "s-2"),
            gate(Gate::S, 0, "s-3"),
            gate(Gate::H, 0, "h-1"),
            gate(Gate::H, 0, "h-2"),
        ];
        let original = circuit.clone();
        let result = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();

        assert_eq!(circuit, original);
        assert_eq!(result.candidates.len(), 7);
        assert_eq!(
            result
                .candidates
                .iter()
                .map(|candidate| candidate.rule_id)
                .collect::<Vec<_>>(),
            vec![
                RuleId::PauliXInvolution,
                RuleId::PauliYInvolution,
                RuleId::PauliZInvolution,
                RuleId::PhaseSAdjointInverse,
                RuleId::PhaseSAdjointInverse,
                RuleId::PhaseSSquareZ,
                RuleId::HadamardInvolution,
            ]
        );
        assert_eq!(
            result.candidates[0].source_operation_ids[0].as_deref(),
            Some("x-1")
        );
        assert_eq!(result.candidates[5].replacement[0].gate, Gate::Z);
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Verified
        );
        assert_eq!(
            result.candidates[0].circuit_context_theorem_ref,
            Some("Quosep.QProof.pauliXRule_qci_embedded_context")
        );
        assert_eq!(result.candidates[0].fingerprint_version, 3);

        let untrusted =
            ProofCatalog::from_untrusted("copied-but-unverified", ProofCatalog::qproof_v1().rules);
        let unverified = generate_candidates(&circuit, &untrusted).unwrap();
        assert_eq!(
            unverified.candidates[0].local_proof_status,
            ProofStatus::Unverified
        );
        assert_eq!(
            unverified.candidates[0].circuit_context_proof_status,
            ProofStatus::Unverified
        );
    }

    #[test]
    fn generates_controlled_candidates_with_identical_positive_and_negative_controls() {
        let mut circuit = Circuit::new(3);
        let mut left = GateOperation::new(Gate::X, vec![2]);
        left.controls = vec![
            Control {
                qubit: 0,
                value: true,
            },
            Control {
                qubit: 1,
                value: false,
            },
        ];
        let mut right = GateOperation::new(Gate::X, vec![2]);
        right.controls = left.controls.clone();
        circuit.operations = vec![Operation::Gate(left), Operation::Gate(right)];

        let result = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
        assert_eq!(result.candidates.len(), 1);
        let candidate = &result.candidates[0];
        assert_eq!(candidate.rule_id, RuleId::PauliXInvolution);
        assert_eq!(
            candidate.circuit_context_proof_status,
            ProofStatus::Verified
        );
        assert_eq!(
            candidate.circuit_context_theorem_ref,
            Some("Quosep.QProof.pauliXRule_qci_controlled_embedded_context")
        );
        assert_eq!(candidate.replacement[0].gate, Gate::I);
        assert_eq!(
            candidate.replacement[0].controls,
            vec![
                Control {
                    qubit: 0,
                    value: true
                },
                Control {
                    qubit: 1,
                    value: false
                },
            ]
        );
        assert_eq!(candidate.fingerprint_version, 3);
    }

    #[test]
    fn controlled_phase_inverse_supports_both_orders_and_untrusted_catalogs() {
        let catalog = ProofCatalog::qproof_v1();
        for (first, second) in [(Gate::S, Gate::Sdg), (Gate::Sdg, Gate::S)] {
            let mut left = GateOperation::new(first, vec![1]);
            left.controls.push(Control {
                qubit: 0,
                value: false,
            });
            let mut right = GateOperation::new(second, vec![1]);
            right.controls = left.controls.clone();
            let mut circuit = Circuit::new(2);
            circuit.operations = vec![Operation::Gate(left), Operation::Gate(right)];

            let result = generate_candidates(&circuit, &catalog).unwrap();
            assert_eq!(result.candidates.len(), 1);
            let candidate = &result.candidates[0];
            assert_eq!(candidate.rule_id, RuleId::PhaseSAdjointInverse);
            assert_eq!(
                candidate.circuit_context_theorem_ref,
                Some(
                    "Quosep.QProof.phaseSAdjointInverseRule_qci_controlled_embedded_context_both_orders"
                )
            );
            assert_eq!(
                candidate.circuit_context_proof_status,
                ProofStatus::Verified
            );
            assert_eq!(candidate.replacement[0].gate, Gate::I);
            assert_eq!(
                candidate.replacement[0].controls,
                vec![Control {
                    qubit: 0,
                    value: false,
                }]
            );
        }

        let mut left = GateOperation::new(Gate::X, vec![1]);
        left.controls.push(Control {
            qubit: 0,
            value: true,
        });
        let mut right = GateOperation::new(Gate::X, vec![1]);
        right.controls = left.controls.clone();
        let mut circuit = Circuit::new(2);
        circuit.operations = vec![Operation::Gate(left), Operation::Gate(right)];
        let untrusted =
            ProofCatalog::from_untrusted("copied-controlled-catalog", catalog.rules.clone());
        let result = generate_candidates(&circuit, &untrusted).unwrap();
        assert_eq!(
            result.candidates[0].local_proof_status,
            ProofStatus::Unverified
        );
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Unverified
        );
    }

    #[test]
    fn generates_controlled_swap_cancellation_only_with_matching_targets_and_controls() {
        let mut circuit = Circuit::new(4);
        let mut before = GateOperation::new(Gate::Swap, vec![0, 1]);
        before.controls = vec![Control {
            qubit: 3,
            value: true,
        }];
        let mut left = GateOperation::new(Gate::Swap, vec![1, 2]);
        left.controls = vec![Control {
            qubit: 0,
            value: false,
        }];
        let right = left.clone();
        let mut after = GateOperation::new(Gate::Swap, vec![2, 3]);
        after.controls = vec![Control {
            qubit: 1,
            value: true,
        }];
        circuit.operations = vec![
            Operation::Gate(before),
            Operation::Gate(left.clone()),
            Operation::Gate(right),
            Operation::Gate(after),
        ];

        let result = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
        assert_eq!(result.candidates.len(), 1);
        let candidate = &result.candidates[0];
        assert_eq!(candidate.rule_id, RuleId::ControlledSwapInvolution);
        assert_eq!(candidate.source_indices, [1, 2]);
        assert!(candidate.replacement.is_empty());
        assert_eq!(candidate.fingerprint_version, 4);
        assert_eq!(candidate.local_proof_status, ProofStatus::Verified);
        assert_eq!(
            candidate.circuit_context_proof_status,
            ProofStatus::Verified
        );
        assert_eq!(
            candidate.circuit_context_theorem_ref,
            Some("Quosep.QProof.controlledSwapInvolutionRule_qci_context")
        );
        assert_eq!(candidate.structural_delta.operations_before, 2);
        assert_eq!(candidate.structural_delta.operations_after, 0);
        assert_eq!(candidate.structural_delta.operations_removed, 2);

        let mut changed_controls = left.clone();
        changed_controls.controls[0].value = true;
        circuit.operations[2] = Operation::Gate(changed_controls);
        assert!(generate_candidates(&circuit, &ProofCatalog::qproof_v1())
            .unwrap()
            .candidates
            .is_empty());

        let mut reversed_targets = left.clone();
        reversed_targets.targets = vec![2, 1];
        circuit.operations = vec![Operation::Gate(left), Operation::Gate(reversed_targets)];
        assert!(generate_candidates(&circuit, &ProofCatalog::qproof_v1())
            .unwrap()
            .candidates
            .is_empty());
    }

    #[test]
    fn controlled_swap_context_proof_covers_mixed_unitary_gate_circuits() {
        let mut circuit = Circuit::new(3);
        let mut swap = GateOperation::new(Gate::Swap, vec![0, 1]);
        swap.controls.push(Control {
            qubit: 2,
            value: false,
        });
        circuit.operations = vec![
            Operation::Gate(swap.clone()),
            Operation::Gate(swap),
            Operation::Gate(GateOperation::new(Gate::X, vec![0])),
        ];

        let result = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
        assert_eq!(result.candidates.len(), 1);
        assert_eq!(
            result.candidates[0].local_proof_status,
            ProofStatus::Verified
        );
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Verified
        );
    }

    #[test]
    fn controlled_swap_candidate_application_removes_exactly_the_selected_pair() {
        let mut circuit = Circuit::new(3);
        let mut swap = GateOperation::new(Gate::Swap, vec![0, 1]);
        swap.controls.push(Control {
            qubit: 2,
            value: true,
        });
        circuit.operations = vec![Operation::Gate(swap.clone()), Operation::Gate(swap)];

        let proposals = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
        assert_eq!(proposals.candidates.len(), 1);
        let selected =
            apply_selected_candidates(&circuit, &[proposals.candidates[0].fingerprint]).unwrap();
        assert!(selected.circuit.operations.is_empty());
        assert_eq!(selected.applied_rewrites.len(), 1);
        assert_eq!(
            selected.applied_rewrites[0].rule_id,
            "controlled-swap.involution"
        );
        assert_eq!(selected.applied_rewrites[0].replacement_operation_count, 0);
        assert!(selected.operation_provenance.is_empty());
    }

    #[test]
    fn controlled_swap_candidates_from_untrusted_catalogs_are_not_verified() {
        let mut circuit = Circuit::new(3);
        let mut swap = GateOperation::new(Gate::Swap, vec![0, 1]);
        swap.controls.push(Control {
            qubit: 2,
            value: true,
        });
        circuit.operations = vec![Operation::Gate(swap.clone()), Operation::Gate(swap)];
        let catalog = ProofCatalog::from_untrusted_with_controlled_swap_rule(
            "copied-controlled-swap-catalog",
            ProofCatalog::qproof_v1().rules,
            Some(CONTROLLED_SWAP_RULE_V1),
        );
        let result = generate_candidates(&circuit, &catalog).unwrap();
        assert_eq!(result.candidates.len(), 1);
        assert_eq!(
            result.candidates[0].local_proof_status,
            ProofStatus::Unverified
        );
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Unverified
        );
    }

    #[test]
    fn t_tdg_inverse_candidates_support_both_orders_and_controls() {
        for (first, second) in [(Gate::T, Gate::Tdg), (Gate::Tdg, Gate::T)] {
            let mut left = GateOperation::new(first, vec![1]);
            left.controls.push(Control {
                qubit: 0,
                value: false,
            });
            let mut right = GateOperation::new(second, vec![1]);
            right.controls = left.controls.clone();
            let mut circuit = Circuit::new(2);
            circuit.operations = vec![Operation::Gate(left), Operation::Gate(right)];

            let result = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
            assert_eq!(result.candidates.len(), 1);
            let candidate = &result.candidates[0];
            assert_eq!(candidate.rule_id, RuleId::PhaseTAdjointInverse);
            assert_eq!(
                candidate.circuit_context_theorem_ref,
                Some(
                    "Quosep.QProof.phaseTAdjointInverseRule_qci_controlled_embedded_context_both_orders"
                )
            );
            assert_eq!(
                candidate.circuit_context_proof_status,
                ProofStatus::Verified
            );
            assert_eq!(candidate.replacement[0].gate, Gate::I);
            assert_eq!(
                candidate.replacement[0].controls,
                vec![Control {
                    qubit: 0,
                    value: false,
                }]
            );
        }
    }

    #[test]
    fn rotation_inverse_candidates_require_exact_finite_opposite_angles() {
        for (gate, id) in [
            (Gate::Rx, RuleId::RotationXInverse),
            (Gate::Ry, RuleId::RotationYInverse),
            (Gate::Rz, RuleId::RotationZInverse),
        ] {
            for (left_angle, right_angle) in [(0.75, -0.75), (-0.75, 0.75)] {
                let mut left = GateOperation::new(gate, vec![1]);
                left.controls.push(Control {
                    qubit: 0,
                    value: false,
                });
                left.params.push(quosep_qci::Parameter {
                    parameter_type: ParameterType::AngleF64Rad,
                    value: left_angle,
                });
                let mut right = GateOperation::new(gate, vec![1]);
                right.controls = left.controls.clone();
                right.params.push(quosep_qci::Parameter {
                    parameter_type: ParameterType::AngleF64Rad,
                    value: right_angle,
                });
                let mut circuit = Circuit::new(2);
                circuit.operations = vec![Operation::Gate(left), Operation::Gate(right)];

                let result = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
                assert_eq!(result.candidates.len(), 1);
                assert_eq!(result.candidates[0].rule_id, id);
                assert_eq!(result.candidates[0].replacement[0].gate, Gate::I);
                assert_eq!(
                    result.candidates[0].replacement[0].controls,
                    vec![Control {
                        qubit: 0,
                        value: false,
                    }]
                );
                assert_eq!(
                    result.candidates[0].circuit_context_proof_status,
                    ProofStatus::Verified
                );
            }

            let mut left = GateOperation::new(gate, vec![0]);
            left.params.push(quosep_qci::Parameter {
                parameter_type: ParameterType::AngleF64Rad,
                value: 0.75,
            });
            let mut right = GateOperation::new(gate, vec![0]);
            right.params.push(quosep_qci::Parameter {
                parameter_type: ParameterType::AngleF64Rad,
                value: -0.5,
            });
            let mut circuit = Circuit::new(1);
            circuit.operations = vec![Operation::Gate(left), Operation::Gate(right)];
            assert!(generate_candidates(&circuit, &ProofCatalog::qproof_v1())
                .unwrap()
                .candidates
                .is_empty());
        }
    }

    #[test]
    fn circuit_context_proofs_cover_mixed_unitary_gate_circuits() {
        let catalog = ProofCatalog::qproof_v1();

        let mut two_qubits = Circuit::new(2);
        two_qubits.operations = vec![
            gate(Gate::H, 1, "context-before"),
            gate(Gate::X, 0, "x-1"),
            gate(Gate::X, 0, "x-2"),
            gate(Gate::Z, 1, "context-after"),
        ];
        let result = generate_candidates(&two_qubits, &catalog).unwrap();
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Verified
        );
        assert_eq!(
            result.candidates[0].circuit_context_theorem_ref,
            Some("Quosep.QProof.pauliXRule_qci_embedded_context")
        );

        let mut controlled = Circuit::new(2);
        let mut controlled_gate = GateOperation::new(Gate::X, vec![1]);
        controlled_gate.controls.push(Control {
            qubit: 0,
            value: true,
        });
        controlled.operations = vec![
            gate(Gate::X, 0, "x-1"),
            gate(Gate::X, 0, "x-2"),
            Operation::Gate(controlled_gate),
        ];
        let result = generate_candidates(&controlled, &catalog).unwrap();
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Verified
        );
        assert_eq!(
            result.candidates[0].circuit_context_theorem_ref,
            Some("Quosep.QProof.pauliXRule_qci_controlled_embedded_context")
        );

        for multi_qubit_gate in [Gate::Cz, Gate::Swap] {
            let mut circuit = Circuit::new(2);
            circuit.operations = vec![
                gate(Gate::X, 0, "x-1"),
                gate(Gate::X, 0, "x-2"),
                Operation::Gate(GateOperation::new(multi_qubit_gate, vec![0, 1])),
            ];
            let result = generate_candidates(&circuit, &catalog).unwrap();
            assert_eq!(
                result.candidates[0].circuit_context_proof_status,
                ProofStatus::Verified
            );
        }

        let mut parameterized = Circuit::new(1);
        let mut rotation = GateOperation::new(Gate::Rx, vec![0]);
        rotation.params.push(Parameter::angle_radians(0.25));
        parameterized.operations = vec![
            gate(Gate::X, 0, "x-1"),
            gate(Gate::X, 0, "x-2"),
            Operation::Gate(rotation),
        ];
        let result = generate_candidates(&parameterized, &catalog).unwrap();
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Verified
        );

        let mut t_gate = Circuit::new(1);
        t_gate.operations = vec![
            gate(Gate::X, 0, "x-1"),
            gate(Gate::X, 0, "x-2"),
            gate(Gate::T, 0, "t"),
        ];
        let result = generate_candidates(&t_gate, &catalog).unwrap();
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Verified
        );

        let mut classical = Circuit::new(1);
        classical.num_clbits = 1;
        classical.operations = vec![gate(Gate::X, 0, "x-1"), gate(Gate::X, 0, "x-2")];
        let result = generate_candidates(&classical, &catalog).unwrap();
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Unavailable
        );

        let mut feature = Circuit::new(1);
        feature
            .required_features
            .push("future.dynamic-control".to_owned());
        feature.operations = vec![gate(Gate::X, 0, "x-1"), gate(Gate::X, 0, "x-2")];
        let result = generate_candidates(&feature, &catalog).unwrap();
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Unavailable
        );

        for trailing in [
            Operation::Measure {
                qubit: 0,
                target: 0,
                op_id: None,
            },
            Operation::Reset {
                qubit: 0,
                op_id: None,
            },
            Operation::Barrier {
                qubits: vec![0],
                op_id: None,
            },
        ] {
            let mut circuit = Circuit::new(1);
            if matches!(&trailing, Operation::Measure { .. }) {
                circuit.num_clbits = 1;
            }
            circuit.operations = vec![gate(Gate::X, 0, "x-1"), gate(Gate::X, 0, "x-2"), trailing];
            let result = generate_candidates(&circuit, &catalog).unwrap();
            assert_eq!(
                result.candidates[0].circuit_context_proof_status,
                ProofStatus::Unavailable
            );
        }
    }

    #[test]
    fn rejects_non_adjacent_mismatched_controls_and_non_inverse_angles() {
        let mut circuit = Circuit::new(2);
        circuit.operations = vec![
            gate(Gate::X, 0, "x-1"),
            gate(Gate::H, 1, "h"),
            gate(Gate::X, 0, "x-2"),
        ];
        let result = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
        assert!(result.candidates.is_empty());

        let mut controlled_left = GateOperation::new(Gate::X, vec![1]);
        controlled_left.controls.push(Control {
            qubit: 0,
            value: true,
        });
        let mut controlled_right = GateOperation::new(Gate::X, vec![1]);
        controlled_right.controls.push(Control {
            qubit: 0,
            value: false,
        });
        circuit.operations = vec![
            Operation::Gate(controlled_left),
            Operation::Gate(controlled_right),
        ];
        assert!(generate_candidates(&circuit, &ProofCatalog::qproof_v1())
            .unwrap()
            .candidates
            .is_empty());

        let mut rotation = GateOperation::new(Gate::Rx, vec![0]);
        rotation.params.push(Parameter::angle_radians(0.25));
        circuit.operations = vec![Operation::Gate(rotation.clone()), Operation::Gate(rotation)];
        assert!(generate_candidates(&circuit, &ProofCatalog::qproof_v1())
            .unwrap()
            .candidates
            .is_empty());
    }

    #[test]
    fn barriers_and_measurements_break_adjacency() {
        let mut circuit = Circuit::new(1);
        circuit.num_clbits = 1;
        circuit.operations = vec![
            gate(Gate::X, 0, "x-1"),
            Operation::Barrier {
                qubits: vec![0],
                op_id: None,
            },
            gate(Gate::X, 0, "x-2"),
            Operation::Measure {
                qubit: 0,
                target: 0,
                op_id: None,
            },
        ];
        assert!(generate_candidates(&circuit, &ProofCatalog::qproof_v1())
            .unwrap()
            .candidates
            .is_empty());
    }

    #[test]
    fn rejects_missing_or_incompatible_proof_catalog_entries() {
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![gate(Gate::X, 0, "x-1"), gate(Gate::X, 0, "x-2")];

        let empty = ProofCatalog::from_untrusted("test-revision", Vec::new());
        let result = generate_candidates(&circuit, &empty).unwrap();
        assert_eq!(result.rejected[0].reason, RejectionReason::MissingRule);

        let mut rules = ProofCatalog::qproof_v1().rules;
        rules[0].version = 2;
        let catalog = ProofCatalog::from_untrusted("test-version-mismatch", rules);
        let result = generate_candidates(&circuit, &catalog).unwrap();
        assert_eq!(
            result.rejected[0].reason,
            RejectionReason::RuleVersionMismatch {
                expected: 1,
                actual: 2
            }
        );

        let mut rules = ProofCatalog::qproof_v1().rules;
        rules[0].theorem_ref = "";
        let catalog = ProofCatalog::from_untrusted("test-missing-theorem", rules);
        let result = generate_candidates(&circuit, &catalog).unwrap();
        assert_eq!(
            result.rejected[0].reason,
            RejectionReason::MissingTheoremReference
        );

        let mut rules = ProofCatalog::qproof_v1().rules;
        rules[0].equivalence = EquivalenceKind::UpToGlobalPhase;
        let catalog = ProofCatalog::from_untrusted("test-phase-only", rules);
        let result = generate_candidates(&circuit, &catalog).unwrap();
        assert_eq!(
            result.rejected[0].reason,
            RejectionReason::NonExactEquivalence
        );
    }

    #[test]
    fn fingerprints_are_deterministic_and_sensitive_to_circuit_changes() {
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![gate(Gate::X, 0, "x-1"), gate(Gate::X, 0, "x-2")];
        let catalog = ProofCatalog::qproof_v1();
        let first = generate_candidates(&circuit, &catalog).unwrap();
        let second = generate_candidates(&circuit, &catalog).unwrap();
        assert_eq!(
            first.candidates[0].fingerprint,
            second.candidates[0].fingerprint
        );

        circuit.operations[0] = gate(Gate::X, 0, "changed-id");
        let changed = generate_candidates(&circuit, &catalog).unwrap();
        assert_ne!(
            first.candidates[0].fingerprint,
            changed.candidates[0].fingerprint
        );

        let mut changed_catalog = catalog.clone();
        changed_catalog.rules[0].theorem_ref = "Quosep.QProof.changedTheorem";
        let changed_proof = generate_candidates(&circuit, &changed_catalog).unwrap();
        assert_ne!(
            changed.candidates[0].fingerprint,
            changed_proof.candidates[0].fingerprint
        );

        let mut changed_context_catalog = catalog.clone();
        changed_context_catalog.rules[0].circuit_context_theorem_ref =
            "Quosep.QProof.changedContextTheorem";
        let changed_context = generate_candidates(&circuit, &changed_context_catalog).unwrap();
        assert_ne!(
            changed.candidates[0].fingerprint,
            changed_context.candidates[0].fingerprint
        );

        let mut changed_controlled_context_catalog = catalog.clone();
        changed_controlled_context_catalog.rules[0].controlled_circuit_context_theorem_ref =
            "Quosep.QProof.changedControlledContextTheorem";
        let changed_controlled_context =
            generate_candidates(&circuit, &changed_controlled_context_catalog).unwrap();
        assert_ne!(
            changed.candidates[0].fingerprint,
            changed_controlled_context.candidates[0].fingerprint
        );
    }

    #[test]
    fn selected_candidate_application_applies_only_requested_fingerprints() {
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![
            Operation::Gate(GateOperation::new(Gate::X, vec![0])),
            Operation::Gate(GateOperation::new(Gate::X, vec![0])),
            Operation::Gate(GateOperation::new(Gate::H, vec![0])),
            Operation::Gate(GateOperation::new(Gate::H, vec![0])),
        ];
        let original = circuit.clone();
        let proposals = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
        assert_eq!(proposals.candidates.len(), 2);

        let selected =
            apply_selected_candidates(&circuit, &[proposals.candidates[1].fingerprint]).unwrap();
        assert_eq!(circuit, original);
        assert_eq!(selected.applied_rewrites.len(), 1);
        assert_eq!(
            selected.applied_rewrites[0].source_operation_indices,
            [2, 3]
        );
        assert_eq!(selected.circuit.operations[0], original.operations[0]);
        assert_eq!(selected.circuit.operations[1], original.operations[1]);
        assert_eq!(
            selected.circuit.operations[2],
            Operation::Gate(GateOperation::new(Gate::I, vec![0]))
        );
    }

    #[test]
    fn selected_candidate_application_rejects_unknown_duplicate_and_overlapping_choices() {
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![
            Operation::Gate(GateOperation::new(Gate::X, vec![0])),
            Operation::Gate(GateOperation::new(Gate::X, vec![0])),
            Operation::Gate(GateOperation::new(Gate::X, vec![0])),
        ];
        let proposals = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
        assert!(matches!(
            apply_selected_candidates(&circuit, &[[0; 32]]),
            Err(ApplyCandidatesError::UnknownFingerprint(_))
        ));
        assert!(matches!(
            apply_selected_candidates(
                &circuit,
                &[
                    proposals.candidates[0].fingerprint,
                    proposals.candidates[0].fingerprint
                ]
            ),
            Err(ApplyCandidatesError::DuplicateFingerprint(_))
        ));
        assert!(matches!(
            apply_selected_candidates(
                &circuit,
                &[
                    proposals.candidates[0].fingerprint,
                    proposals.candidates[1].fingerprint
                ]
            ),
            Err(ApplyCandidatesError::OverlappingCandidates(1))
        ));
    }

    #[test]
    fn selected_candidate_application_refuses_to_discard_operation_ids() {
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![gate(Gate::X, 0, "first"), gate(Gate::X, 0, "second")];
        let proposal = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
        assert!(matches!(
            apply_selected_candidates(&circuit, &[proposal.candidates[0].fingerprint]),
            Err(ApplyCandidatesError::IdentifiedOperation(_))
        ));
    }

    #[test]
    fn empty_candidate_selection_returns_an_unchanged_circuit() {
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![Operation::Gate(GateOperation::new(Gate::H, vec![0]))];
        let result = apply_selected_candidates(&circuit, &[]).unwrap();
        assert_eq!(result.circuit, circuit);
        assert!(result.applied_rewrites.is_empty());
    }

    #[test]
    fn multi_qubit_involution_candidates_cover_cz_and_swap() {
        for (gate_kind, rule_id) in [
            (Gate::Cz, RuleId::CzInvolution),
            (Gate::Swap, RuleId::SwapInvolution),
        ] {
            let mut circuit = Circuit::new(3);
            circuit.operations = vec![
                Operation::Gate(GateOperation::new(gate_kind, vec![0, 2])),
                Operation::Gate(GateOperation::new(gate_kind, vec![0, 2])),
                Operation::Gate(GateOperation::new(Gate::H, vec![1])),
            ];
            let result = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
            assert_eq!(result.candidates.len(), 1);
            let candidate = &result.candidates[0];
            assert_eq!(candidate.rule_id, rule_id);
            assert_eq!(candidate.fingerprint_version, 5);
            assert_eq!(candidate.replacement.len(), 0);
            assert!(candidate.theorem_ref.ends_with("_sound"));
            assert_eq!(
                candidate.circuit_context_proof_status,
                ProofStatus::Verified
            );
            assert!(candidate
                .circuit_context_theorem_ref
                .unwrap()
                .contains("_qci_context"));
            assert_eq!(candidate.structural_delta.operations_removed, 2);

            let applied = apply_selected_candidates(&circuit, &[candidate.fingerprint]).unwrap();
            assert_eq!(applied.circuit.operations.len(), 1);
            assert_eq!(
                applied.circuit.operations[0],
                Operation::Gate(GateOperation::new(Gate::H, vec![1]))
            );
            assert_eq!(applied.operation_provenance.len(), 1);
            assert_eq!(
                applied.operation_provenance[0].source_operation_indices,
                vec![2]
            );
            assert_eq!(applied.applied_rewrites[0].source_operation_indices, [0, 1]);
            assert_eq!(applied.applied_rewrites[0].replacement_operation_count, 0);
        }
    }

    #[test]
    fn multi_qubit_involution_rejects_nonmatching_pairs() {
        let valid = |gate_kind, targets| Operation::Gate(GateOperation::new(gate_kind, targets));
        let invalid_pairs = [
            (valid(Gate::Cz, vec![0, 1]), valid(Gate::Cz, vec![1, 0])),
            (valid(Gate::Swap, vec![0, 1]), valid(Gate::Swap, vec![0, 2])),
            (valid(Gate::Cz, vec![0, 1]), valid(Gate::Swap, vec![0, 1])),
        ];

        for (left, right) in invalid_pairs {
            let mut circuit = Circuit::new(3);
            circuit.operations = vec![left, right];
            assert!(generate_candidates(&circuit, &ProofCatalog::qproof_v1())
                .unwrap()
                .candidates
                .is_empty());
        }

        let mut controlled = GateOperation::new(Gate::Cz, vec![0, 1]);
        controlled.controls.push(Control {
            qubit: 2,
            value: true,
        });
        let mut circuit = Circuit::new(3);
        circuit.operations = vec![
            Operation::Gate(controlled.clone()),
            Operation::Gate(controlled),
        ];
        assert!(generate_candidates(&circuit, &ProofCatalog::qproof_v1())
            .unwrap()
            .candidates
            .is_empty());

        circuit.operations = vec![
            valid(Gate::Cz, vec![0, 1]),
            valid(Gate::H, vec![2]),
            valid(Gate::Cz, vec![0, 1]),
        ];
        assert!(generate_candidates(&circuit, &ProofCatalog::qproof_v1())
            .unwrap()
            .candidates
            .is_empty());
    }

    #[test]
    fn copied_multi_qubit_descriptors_remain_unverified() {
        let mut circuit = Circuit::new(2);
        circuit.operations = vec![
            Operation::Gate(GateOperation::new(Gate::Cz, vec![0, 1])),
            Operation::Gate(GateOperation::new(Gate::Cz, vec![0, 1])),
        ];
        let canonical = ProofCatalog::qproof_v1();
        let untrusted = ProofCatalog::from_untrusted_with_rules(
            "copied-multi-qubit-catalog",
            canonical.rules,
            canonical.controlled_swap_rule,
            canonical.multi_qubit_rules,
        );
        let result = generate_candidates(&circuit, &untrusted).unwrap();
        assert_eq!(result.candidates.len(), 1);
        assert_eq!(
            result.candidates[0].local_proof_status,
            ProofStatus::Unverified
        );
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Unverified
        );
    }

    #[test]
    fn rz_composition_generates_and_applies_a_proof_gated_candidate() {
        let mut left = GateOperation::new(Gate::Rz, vec![1]);
        left.params.push(Parameter::angle_radians(0.25));
        left.controls.push(Control {
            qubit: 0,
            value: false,
        });
        let mut right = GateOperation::new(Gate::Rz, vec![1]);
        right.params.push(Parameter::angle_radians(0.5));
        right.controls = left.controls.clone();
        let mut circuit = Circuit::new(2);
        circuit.operations = vec![Operation::Gate(left), Operation::Gate(right)];
        let proposals = generate_candidates(&circuit, &ProofCatalog::qproof_v1()).unwrap();
        assert_eq!(proposals.candidates.len(), 1);
        let candidate = &proposals.candidates[0];
        assert_eq!(candidate.rule_id, RuleId::RotationZCompose);
        assert_eq!(candidate.fingerprint_version, 6);
        assert_eq!(
            candidate.theorem_ref,
            "Quosep.QProof.rotationZComposeRule_sound"
        );
        assert_eq!(
            candidate.circuit_context_theorem_ref,
            Some("Quosep.QProof.rotationZComposeRule_qci_context")
        );
        assert_eq!(candidate.local_proof_status, ProofStatus::Verified);
        assert_eq!(
            candidate.circuit_context_proof_status,
            ProofStatus::Verified
        );
        assert_eq!(candidate.replacement[0].params[0].value, 0.75);
        let applied = apply_selected_candidates(&circuit, &[candidate.fingerprint]).unwrap();
        assert_eq!(applied.circuit.operations.len(), 1);
        let Operation::Gate(output) = &applied.circuit.operations[0] else {
            panic!("expected Rz");
        };
        assert_eq!(output.gate, Gate::Rz);
        assert_eq!(output.params[0].value, 0.75);
        assert_eq!(
            applied.operation_provenance[0].source_operation_indices,
            vec![0, 1]
        );
    }

    #[test]
    fn rz_composition_rejects_inexact_f64_sums_and_mismatched_controls() {
        let mut left = GateOperation::new(Gate::Rz, vec![0]);
        left.params.push(Parameter::angle_radians(1.0e16));
        let mut right = GateOperation::new(Gate::Rz, vec![0]);
        right.params.push(Parameter::angle_radians(1.0));
        let mut circuit = Circuit::new(2);
        circuit.operations = vec![
            Operation::Gate(left.clone()),
            Operation::Gate(right.clone()),
        ];
        assert!(generate_candidates(&circuit, &ProofCatalog::qproof_v1())
            .unwrap()
            .candidates
            .is_empty());
        right.params[0].value = 0.5;
        right.controls.push(Control {
            qubit: 1,
            value: true,
        });
        circuit.operations = vec![Operation::Gate(left), Operation::Gate(right)];
        assert!(generate_candidates(&circuit, &ProofCatalog::qproof_v1())
            .unwrap()
            .candidates
            .is_empty());
    }

    #[test]
    fn copied_parameterized_descriptor_remains_unverified() {
        let mut left = GateOperation::new(Gate::Rz, vec![0]);
        left.params.push(Parameter::angle_radians(0.25));
        let mut right = GateOperation::new(Gate::Rz, vec![0]);
        right.params.push(Parameter::angle_radians(0.5));
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![Operation::Gate(left), Operation::Gate(right)];
        let canonical = ProofCatalog::qproof_v1();
        let untrusted = ProofCatalog::from_untrusted_with_all_rules(
            "copied-parameterized",
            canonical.rules,
            canonical.controlled_swap_rule,
            canonical.multi_qubit_rules,
            canonical.rotation_z_composition_rule,
        );
        let result = generate_candidates(&circuit, &untrusted).unwrap();
        assert_eq!(result.candidates.len(), 1);
        assert_eq!(
            result.candidates[0].local_proof_status,
            ProofStatus::Unverified
        );
        assert_eq!(
            result.candidates[0].circuit_context_proof_status,
            ProofStatus::Unverified
        );
    }

    #[test]
    fn invalid_qci_is_rejected_before_candidate_generation() {
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![gate(Gate::X, 1, "out-of-range")];
        assert!(matches!(
            generate_candidates(&circuit, &ProofCatalog::qproof_v1()),
            Err(OptimizationError::InvalidCircuit(_))
        ));
    }
}
