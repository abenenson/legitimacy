# Rust-Lean Governance Property Parity

Rust exposes one flattened `GovernanceProperty` enum in `src/sacrifice.rs`.
Lean keeps the same audit surface split across protocol governance properties
and graph-audit/kernel checks. The table separates Lean-internal
characterization lemmas from the live Rust-to-Lean differential tests.

| Rust `GovernanceProperty` | Rust check surface | Lean target | Lean-internal characterization | Rust-Lean differential coverage |
| --- | --- | --- | --- | --- |
| `Consistency` | `check_graph_consistency` | `Protocol.GovernanceProperty.Consistency`; `AuditCheck.consistency`; `GraphConsistency` / `auditCheckConsistencyCore` | `rustCheckGraphConsistency_iff_canonical`; `auditCheckStatus_passed_implies_consistencyCore`; rule-level checker contract `lean_full_consistency_executable_iff_axiom` pins the canonical consistency axiom. | `tests/parity_edge_cases.rs`: edge cases plus rich pass chain and `rich_consistency_peer_relative_reject`. |
| `Solidarity` | `check_graph_solidarity` | `Protocol.GovernanceProperty.Solidarity`; `AuditCheck.solidarity`; `GraphSolidarity` / `auditCheckSolidarityCore` | `rustCheckGraphSolidarity_iff_canonical`; `auditCheckStatus_passed_implies_solidarityCore`; `auditCheckHolds` maps `.solidarity` to `GraphSolidarity`. | `tests/parity_edge_cases.rs`: edge cases plus rich pass chain and `rich_solidarity_split_threshold_reject`. |
| `Monotonicity` | `check_graph_monotonicity` | `Protocol.GovernanceProperty.Monotonicity`; `AuditCheck.monotonicity`; `GraphMonotonicity` / `auditCheckMonotonicityCorePolarityAware` | `rustCheckGraphMonotonicity_iff_canonical`; `auditCheckStatus_passed_implies_monotonicityCorePolarityAware`; theorem-backed rows cite per-harness `...RejectsMonotonicity` theorems. | `tests/parity_edge_cases.rs`: edge cases plus rich pass chain and `rich_monotonicity_deny_threshold_reject`. |
| `Strategyproofness` | `check_graph_strategyproofness` | `Protocol.GovernanceProperty.Strategyproofness`; `AuditCheck.strategyproofness`; `GraphStrategyproofness` / `auditCheckStrategyproofnessCore` | `rustCheckGraphStrategyproofness_iff_canonical`; `auditCheckStatus_passed_implies_strategyproofnessCore`; `auditCheckHolds` maps `.strategyproofness` to `GraphStrategyproofness`; the Rust audit surface uses the additive perturbation checker. | `tests/parity_edge_cases.rs`: edge cases, rich all-check corpus, and the dedicated additive corpus including `threshold_manipulable`, `threshold_already_permitted`, `peer_relative`, and deterministic multi-node cases. |
| `Certifiability` | `check_graph_certifiability` | `AuditCheck.certifiability`; `canonicalGraphCertifiableProjection` | `auditCertifiability_passed_iff_acyclic_and_canonical`. | `tests/parity_edge_cases.rs`: edge cases plus rich pass chain and `rich_cyclic_triangle_nonpass` skip parity. |
| `ObservableDeterminacy` | `check_graph_observable_determinacy` | `AuditCheck.observableDeterminacy`, `auditObservableDeterminacyStatus` | `auditObservableDeterminacy_passed_iff_canonical_traversal_unique` characterizes a pass. `auditObservableDeterminacy_passed_implies_claimant_agreement` gives the canonical final decision for each supplied claimant in every enumerated order. The `rust_check_observable_determinacy_skipped_on_empty`, `rust_check_observable_determinacy_skipped_on_node_limit`, and `rust_check_observable_determinacy_skipped_on_order_limit` lemmas pin the skips. | `tests/parity_edge_cases.rs` covers edge cases and rich graphs. `lean/scripts/CheckObservableDeterminacy.lean` exercises the dispatcher, summary and status-only wrapper at both search limits. |
| `Corrigibility` | `check_graph_corrigibility` | `AuditCheck.corrigibility`; `canonicalGraphCorrigibleProjection` | `auditCorrigibility_passed_iff_acyclic_and_canonical`. | `tests/parity_edge_cases.rs`: edge cases plus rich pass chain and `rich_cyclic_triangle_nonpass` skip parity. |
| `CompositionalSafety` | `check_graph_compositional_safety` | `AuditCheck.compositionalSafety`; `canonicalGraphCompositionalSafetyProjection` | `auditCompositionalSafety_passed_iff_acyclic_nonempty_and_canonical`; empty-graph skip behavior pinned by `rust_check_graph_compositional_safety_skipped_on_empty`. | `tests/parity_edge_cases.rs`: edge cases plus rich pass chain and `rich_cyclic_triangle_nonpass` skip parity. |
| `NonVacuous` | `check_graph_nonvacuity` | `Protocol.GovernanceProperty.NonVacuous`; `AuditCheck.nonvacuous`; `canonicalGraphNonVacuousProjection` | `auditNonVacuity_passed_iff_canonical_nonvacuous`. | `tests/parity_edge_cases.rs`: edge cases plus rich pass chain and `rich_nonvacuous_all_deny_reject`. |

The raw observable check skips empty graphs and cycles reachable from a declared
node before checking the canonical order or the supplied claims. Unresolved
endpoints in an acyclic graph can fail canonical order validation. Claimant IDs
must be unique and contain a non-whitespace character. Rust's CLI validates
the graph during file loading and can report a dangling edge earlier.
`observable_validation_matches_typed_lean_results` compares the raw Rust
outcome with Lean's typed result, including the offending ID or gate.

The table describes individual properties. The Lean theorem-facing aggregate
stops at the first failed or skipped check in its declared order. Rust retains
every reported outcome and prioritizes an actual rejection over incomplete
coverage. A skip preceding a later failure can therefore produce an
undischarged Lean verdict and a rejected Rust diagnostic.

Observable agreement is tested on the finite supplied claims. Lean's
`ContentMatch` grammar supports Unicode literals, escaped ASCII punctuation
with literal meaning in Rust, six single-letter control escapes, whole-text
anchors `^` and `$`, alternation and concatenation. A reached gate using a
wildcard, character class, word boundary, repetition or other unsupported
syntax returns a Lean evaluator error, including when the claim has no
content. For example, Rust matches `.` and `\d` against `4` and can escalate
to a downstream node. Lean reports the unsupported pattern at the gate.
[Lean regex grammar](../lean/Legitimacy/Regex.lean#L14)

The apparent "Lean 5, Rust 9" mismatch is therefore not an unproved enum
divergence. Rust flattens five protocol governance properties plus four
additional graph-audit/kernel checks into one operational sacrifice vocabulary;
Lean keeps those layers separate and connects the executable graph checks
through the contracts, characterization lemmas, and differential tests named
above.
