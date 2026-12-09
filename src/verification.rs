//! Optional post-optimization equivalence checking through QCEC.
//!
//! QCEC is an independent checker and deliberately supports a narrower
//! operation subset than QOpt. An inconclusive result is therefore a normal
//! outcome for circuits containing gates outside QCEC's reversible-permutation
//! semantics; it is never treated as proof of equivalence.

use quosep_qcec::{check_equivalence_sat, CheckError, EquivalenceResult};
use quosep_qci::Circuit;
use thiserror::Error;

use crate::egraph::qci::{optimize_qci_circuit, CircuitCostModel, QciEGraphError, QciEGraphResult};
use crate::egraph::SaturationLimits;

/// Optimization output together with an independent QCEC equivalence result.
///
/// The result is not necessarily verified: inspect `equivalence.status`.
/// QCEC may return `Inconclusive` when either circuit uses unsupported gates
/// or operations. A `NotEquivalent` result includes a concrete counterexample.
#[derive(Debug, Clone, PartialEq)]
pub struct QciOptimizationCheck {
    pub optimization: QciEGraphResult,
    pub equivalence: EquivalenceResult,
}

/// Errors that prevent optimization or starting the equivalence check.
#[derive(Debug, Error)]
pub enum QciOptimizationCheckError {
    #[error("QOpt optimization failed: {0}")]
    Optimization(#[from] QciEGraphError),
    #[error("QCEC could not start the equivalence check: {0}")]
    Equivalence(#[from] CheckError),
}

/// Runs QOpt's proof-gated equality-saturation optimizer and independently
/// checks the extracted circuit against the original using QCEC's SAT backend.
///
/// QOpt and QCEC remain separate components: QOpt does not use QCEC to justify
/// rewrites, and QCEC does not depend on QOpt. This function is an optional
/// orchestration layer for callers who want an additional semantic check.
///
/// QCEC currently decides only reversible computational-basis permutations
/// built from identity, X (including controls), SWAP (including controls), and
/// barriers. Other QOpt-supported gates produce an explicit inconclusive result.
pub fn optimize_qci_circuit_checked(
    circuit: &Circuit,
    limits: SaturationLimits,
    cost_model: CircuitCostModel,
) -> Result<QciOptimizationCheck, QciOptimizationCheckError> {
    let optimization = optimize_qci_circuit(circuit, limits, cost_model)?;
    let equivalence = check_equivalence_sat(circuit, &optimization.circuit)?;

    Ok(QciOptimizationCheck {
        optimization,
        equivalence,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use quosep_qcec::EquivalenceStatus;
    use quosep_qci::{Gate, GateOperation, Operation};

    fn limits() -> SaturationLimits {
        SaturationLimits {
            iterations: 16,
            e_nodes: 256,
            e_classes: 128,
        }
    }

    #[test]
    fn independently_checks_reversible_optimization() {
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![
            Operation::Gate(GateOperation::new(Gate::X, vec![0])),
            Operation::Gate(GateOperation::new(Gate::X, vec![0])),
        ];

        let checked =
            optimize_qci_circuit_checked(&circuit, limits(), CircuitCostModel::GateCount).unwrap();

        assert!(matches!(
            checked.optimization.circuit.operations.as_slice(),
            [Operation::Gate(gate)] if gate.gate == Gate::I
        ));
        assert_eq!(checked.equivalence.status, EquivalenceStatus::Equivalent);
    }

    #[test]
    fn reports_inconclusive_for_gates_outside_qcec_scope() {
        let mut circuit = Circuit::new(1);
        circuit.operations = vec![
            Operation::Gate(GateOperation::new(Gate::H, vec![0])),
            Operation::Gate(GateOperation::new(Gate::H, vec![0])),
        ];

        let checked =
            optimize_qci_circuit_checked(&circuit, limits(), CircuitCostModel::GateCount).unwrap();

        assert!(matches!(
            checked.equivalence.status,
            EquivalenceStatus::Inconclusive { .. }
        ));
    }
}
