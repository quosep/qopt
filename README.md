# Quosep QOpt

QOpt is the proof-aware circuit optimization component of Quosep.

**Status:** Deterministic proof-gated candidate generation, explicit candidate selection/application, and bounded equality saturation are implemented. QOpt validates QCI SemVer 0.4.0 input, preserves canonical numeric parameter values, and emits deterministic candidates from the pinned QProof catalog. It supports adjacent single-qubit rewrite pairs and controlled-SWAP cancellation. The input circuit is never mutated; application returns a separate circuit. QOpt currently rejects symbolic parameter expressions rather than risk losing their semantics during e-graph encoding; callers can bind them with QCI's Circuit::bind_parameters first.

QOpt consumes the shared `quosep-qproof-catalog` Rust crate from QProof source revision `ab57a6214adc27a521a86d876da8633cdd6f3dc3`. The crate is the canonical source for stable rule IDs, ordered gate patterns, replacements, theorem references, and preconditions; QOpt does not maintain a duplicate rule table. The arbitrary-context single-qubit and controlled-SWAP Lean declarations, build, and axiom audit passed in [QProof CI](https://github.com/quosep/qproof/actions/runs/47779319946); QOpt formatting, Clippy, and tests against that revision passed in [QOpt CI](https://github.com/quosep/qopt/actions/runs/47779330776). The accepted Lean axiom set is `propext`, `Classical.choice`, and `Quot.sound`.

Candidates report local proof status as `Verified` for the built-in catalog. Circuit-context proof status is `Verified` when the entire circuit has a positive number of qubits, no classical bits or feature declarations, and consists only of validated QCI gate operations. This includes mixed one-/multi-qubit and parameterized unitary gates. QProof's context theorems quantify over arbitrary preceding/following state transformations; QOpt restricts the QCI bridge to gate-only unitary circuits. If a candidate is controlled, QOpt uses the corresponding controlled-context theorem reference; otherwise it uses the uncontrolled embedded-context theorem.

For a controlled single-qubit candidate, the adjacent gates must have the same target and exactly identical ordered control predicates, including positive and negative controls. The replacement preserves that control list. QProof's theorem requires every control to be disjoint from its target; QCI validation checks this structural precondition before QOpt scans the circuit. For controlled-SWAP cancellation, both operations must have the same ordered target pair and identical ordered control predicates; the controls must be disjoint from both targets. The controlled-SWAP context theorem also covers arbitrary preceding/following state transformations, so the same gate-only circuit restriction applies rather than a SWAP-only restriction. QCI validation checks target/control bounds. Measurement, reset, barriers, classical bits, and feature declarations remain outside these verified contexts. Unsupported contexts are `Unavailable`; copied theorem strings in caller-supplied catalogs remain `Unverified`.

The controlled single-qubit, T/Tdg, and controlled-SWAP integration and equality-saturation adapter passed QOpt CI in [run](https://github.com/quosep/qopt/actions/runs/47614205814). Explicit application is available through `apply_selected_candidates`: callers provide one or more complete 32-byte candidate fingerprints generated for the exact input circuit. The API re-generates the pinned catalog candidates, requires both proof statuses to be Verified, rejects unknown/duplicate/overlapping selections, and refuses to discard source operation IDs. An empty selection returns an unchanged circuit. The result includes applied rewrite records and per-output-operation provenance.

## Scope

- QCI SemVer 0.3.0 validation before scanning; canonical numeric parameters are supported, while `parameters.symbolic` circuits are explicitly rejected until symbolic rewrites are implemented (bind with Circuit::bind_parameters first).
- Pauli involutions, S/Sdg inverse in both orders, T/Tdg inverse in both orders, $S^2=Z$, and $H^2=I$.
- Controlled-SWAP cancellation for adjacent operations with identical ordered targets and identical positive/negative controls. The circuit context may contain any valid QCI gate operations; measurement, reset, barriers, classical bits, and feature-declared circuits remain outside the unitary state-vector context contract.
- Strict adjacency and parameter-free gates; single-qubit pairs share one target, while controlled-SWAP pairs share the same ordered two-target list and control predicates.
- Shared QProof catalog supplies stable IDs, ordered patterns, replacements, and local/uncontrolled/controlled theorem references, including the separate `controlled-swap.involution` descriptor.
- Deterministic SHA-256 candidate fingerprints over the full ordered QCI circuit, QOpt SemVer, QProof SemVer, stable rule identity, and theorem metadata. The result reports QOpt SemVer and the pinned QProof source revision; there is no separate fingerprint-version field.
- Source operation indices and optional IDs preserved.
- Separate local proof and circuit-context proof status.
- Structured rejections for missing/stale/incompatible proof metadata.
- Only the built-in pinned QProof catalog is trusted; caller-supplied catalogs remain Unverified even when their names and theorem-reference strings match.

Parameterized Rz composition is also proof-gated through QProof's `rotation.rz.compose` descriptor. Adjacent Rz gates on the same target with identical ordered controls are proposed as one Rz gate with the summed angle. Because the Lean theorem is stated over real angles while QCI stores `f64`, QOpt only marks the candidate verified when an error-free floating-point addition confirms that the stored result equals the exact sum of the two represented inputs; non-finite or inexact sums are not proposed. The candidate fingerprint includes the complete source circuit and the parameterized theorem metadata. Explicit application retains the same source-ID safeguards and provenance as other rewrites.

## Explicit candidate selection

`apply_selected_candidates(circuit, fingerprints)` applies exactly the requested candidate fingerprints and no others. Fingerprints are resolved against a fresh generation pass for the exact input circuit and the pinned QProof catalog, so a fingerprint from a different circuit/catalog snapshot is rejected. Multiple fingerprints may be supplied in one call.

The API rejects duplicate and unknown fingerprints, candidates without both local and circuit-context `Verified` proof statuses, candidates whose application would discard source operation IDs, and overlapping source ranges. It does not silently choose a subset when selections conflict. An empty fingerprint list returns an unchanged circuit. The returned result contains the new QCI circuit, ordered applied-rewrite records, and per-output-operation source provenance.

## Equality-saturation foundation

QOpt now includes an independent, generic e-graph core in `quosep_qopt::egraph`:

- Hash-consed e-nodes and union-find e-classes.
- Congruence restoration through `EGraph::rebuild`.
- Iterative saturation with hard allocation ceilings for e-node/e-class slots, enforced on every insertion (including initial QCI graph construction), plus an iteration budget.
- `EGraph::with_limits` applies storage ceilings before the initial graph is built; `saturate` preserves those ceilings during rewrite passes. A rejected insertion stops further candidate expansion and is reported as the corresponding budget stop reason.
- Minimum-cost acyclic extraction through a caller-supplied cost function.
- Explicit stop reasons; exhausting a budget is not reported as saturation.

This is an infrastructure layer, not yet a quantum rewrite engine. It intentionally defines no quantum rewrite rules and does not change the existing proof-gated candidate generator. Callers must only add equalities justified by QProof; the graph itself is not a proof checker. The QCI adapter is available as `quosep_qopt::egraph::qci::optimize_qci_circuit`. It uses the pinned, trusted QProof catalog and admits a whole-circuit equality only when both the local and circuit-context proof statuses are verified. It currently supports gate-count and two-qubit-gate-count extraction costs. Operation IDs are preserved by refusing rewrites that would collapse identified operations; measurement/reset/barrier and feature-declared circuits remain outside the state-vector context proof; arbitrary validated gate-only unitary operations may surround a local rewrite. Applied rewrites expose stable rule IDs, candidate fingerprints, original source operation indices, and replacement counts. Every extracted output operation carries provenance back to its original input operation indices and the rule/fingerprint that introduced it. The input QCI circuit is never mutated; the adapter returns a separate extracted circuit. Circuit depth and hardware-aware costs are not implemented yet.

The existing adjacent-pair generator remains unchanged. No commutation, gate reordering, barriers/measurement/reset crossing, global-phase rewrite, runtime prediction, or circuit mutation is introduced by this foundation.

See the platform specification:
https://github.com/quosep/docs/blob/main/specifications/qopt.md

Accepted architecture decision:
https://github.com/quosep/docs/blob/main/decisions/0005-qopt-proof-gating.md


QOpt currently rejects circuits containing QCI operation blocks (`dynamic.classical_if`). The e-graph optimizer remains limited to straight-line unitary circuits; it will not flatten mutually exclusive branches or claim equivalence across control flow.


## Independent equivalence verification

QOpt exposes an optional orchestration API in `quosep_qopt::verification`:

- `optimize_qci_circuit_checked` runs the proof-gated e-graph optimizer and then checks the original and extracted circuits with QCEC's SAT backend.
- `QciOptimizationCheck` returns both the optimization details and the independent `EquivalenceResult`.
- Callers must inspect the equivalence status. `Equivalent` is a completed QCEC proof, `NotEquivalent` includes a counterexample, and `Inconclusive` means the circuit is outside QCEC's current reversible-permutation subset or the checker cannot decide it.

QCEC currently supports identity, X (including controls), SWAP (including controls), and barriers. QOpt supports a wider gate set, so an inconclusive QCEC result is expected for many otherwise valid QOpt optimizations. QCEC is not used to justify QOpt rewrites: QProof remains the source of rewrite proofs, and QCEC is an independent post-optimization check. Both dependencies use the same pinned QCI source revision so their `Circuit` types are interoperable.
