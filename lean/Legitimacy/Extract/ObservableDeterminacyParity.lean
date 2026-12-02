/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam Benenson
-/

import Legitimacy.Results.GovernanceAdmissibilityAudit

set_option autoImplicit false

/-!
# Legitimacy.Extract.ObservableDeterminacyParity

The parity wrapper runs the same status-producing check as the Lean audit
on the supplied claims. Within the runtime search limits a pass requires
successful agreement on every claimant in every legal topological order.
The canonical dispatcher preserves traversal errors. The status-only wrapper
maps an error to a failed check.
-/

namespace Legitimacy

/-- Compatibility name for the runtime search budget. -/
abbrev rustObservableDeterminacyOrderLimit := observableDeterminacyOrderLimit

/-- Status-only view of the observable check with the standard graph evaluator. -/
def rustCheckObservableDeterminacy
    (graph : AuditGovernanceGraph)
    (claims : List AuditGovernanceClaim) : AuditCheckStatus :=
  match auditObservableDeterminacyStatus ⟨graph, auditEvaluateNode⟩ claims with
  | .ok status => status
  | .error _ => .failed

/-- A pass requires an eligible graph, a successful canonical traversal and
agreement with that traversal on every input claimant across all legal orders. -/
lemma auditObservableDeterminacy_passed_iff_canonical_traversal_unique
    (graph : AuditGovernanceGraph) (claims : List AuditGovernanceClaim) :
    rustCheckObservableDeterminacy graph claims = .passed ↔
      auditObservableGraphEligible graph = .ok true ∧
      ¬ graph.nodes.length > 10 ∧
      ¬ countTopologicalOrdersUpTo graph (rustObservableDeterminacyOrderLimit + 1) >
        rustObservableDeterminacyOrderLimit ∧
      ∃ reference, auditObservableCanonicalTraversal ⟨graph, auditEvaluateNode⟩ claims = .ok reference ∧
        auditObservableOrdersAgree ⟨graph, auditEvaluateNode⟩ claims reference = .ok true := by
  cases hgraph : auditObservableGraphEligible graph with
  | error err => simp [rustCheckObservableDeterminacy, auditObservableDeterminacyStatus,
      hgraph, bind, Except.bind]
  | ok eligible =>
    cases eligible <;>
      simp [rustCheckObservableDeterminacy, auditObservableDeterminacyStatus,
        hgraph, pure, Except.pure, bind, Except.bind, rustObservableDeterminacyOrderLimit]
    cases href : auditObservableCanonicalTraversal ⟨graph, auditEvaluateNode⟩ claims with
    | error err => simp
    | ok reference =>
      by_cases hnodes : graph.nodes.length > 10
      · simp [hnodes, Nat.not_le_of_lt hnodes]
      · by_cases horders : countTopologicalOrdersUpTo graph (observableDeterminacyOrderLimit + 1) >
            observableDeterminacyOrderLimit
        · simp [hnodes, horders, Nat.not_le_of_lt horders]
        · cases hagree : auditObservableOrdersAgree ⟨graph, auditEvaluateNode⟩ claims reference with
          | error err => simp [hnodes, horders, hagree]
          | ok b => cases b <;> simp [hnodes, horders, hagree, Nat.le_of_not_gt hnodes,
              Nat.le_of_not_gt horders]

/-- An empty graph has no order-dependent decision surface. -/
lemma rust_check_observable_determinacy_skipped_on_empty
    (claims : List AuditGovernanceClaim) :
    rustCheckObservableDeterminacy
      ({ nodes := [], edges := [] } : AuditGovernanceGraph) claims = .skipped := by
  rfl

/-- A valid canonical traversal still leaves an over-size graph unchecked. -/
lemma rust_check_observable_determinacy_skipped_on_node_limit
    (graph : AuditGovernanceGraph) (claims : List AuditGovernanceClaim)
    (hgraph : auditObservableGraphEligible graph = .ok true)
    (hlimit : graph.nodes.length > 10) {reference : AuditTraversalResult}
    (href : auditObservableCanonicalTraversal ⟨graph, auditEvaluateNode⟩ claims = .ok reference) :
    rustCheckObservableDeterminacy graph claims = .skipped := by
  simp [rustCheckObservableDeterminacy, auditObservableDeterminacyStatus,
    hgraph, href, hlimit, bind, Except.bind, pure, Except.pure]

/-- The order-count limit also applies to graphs within the node budget. -/
lemma rust_check_observable_determinacy_skipped_on_order_limit
    (graph : AuditGovernanceGraph) (claims : List AuditGovernanceClaim)
    (hgraph : auditObservableGraphEligible graph = .ok true)
    (hnodeLimit : ¬ graph.nodes.length > 10)
    (horderLimit : countTopologicalOrdersUpTo graph (rustObservableDeterminacyOrderLimit + 1) >
      rustObservableDeterminacyOrderLimit) {reference : AuditTraversalResult}
    (href : auditObservableCanonicalTraversal ⟨graph, auditEvaluateNode⟩ claims = .ok reference) :
    rustCheckObservableDeterminacy graph claims = .skipped := by
  simp [rustCheckObservableDeterminacy, auditObservableDeterminacyStatus,
    hgraph, href, hnodeLimit, horderLimit, bind, Except.bind, pure, Except.pure]

private lemma ok_true_of_allM_of_mem {α ε : Type} {p : α → Except ε Bool}
    {xs : List α} {x : α} (h : xs.allM p = .ok true) (hx : x ∈ xs) :
    p x = .ok true := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    cases ha : p a with
    | error _ => simp [ha, bind, Except.bind] at h
    | ok b =>
      cases b with
      | false => simp [ha, bind, Except.bind, pure, Except.pure] at h
      | true =>
        have htail : xs.allM p = .ok true := by
          simpa [List.allM_cons, ha, bind, Except.bind] using h
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact ha
        · exact ih htail hrest

/-- When the observable check passes, each order in the Lean enumeration
traverses successfully and returns the canonical final observation for each
supplied claimant. A missing final decision is observed as escalation. -/
theorem auditObservableDeterminacy_passed_implies_claimant_agreement
    (graph : AuditGovernanceGraph) (claims : List AuditGovernanceClaim)
    (hpass : rustCheckObservableDeterminacy graph claims = .passed) :
    ∃ reference, auditObservableCanonicalTraversal ⟨graph, auditEvaluateNode⟩ claims = .ok reference ∧
      ∀ order ∈ allTopologicalOrders graph, ∃ candidate,
        traverseAcyclicWithOrder auditEvaluateNode graph claims order = .ok candidate ∧
        ∀ claim ∈ claims, (candidate.finalDecisions.lookup claim.claimantId).getD .escalate =
          (reference.finalDecisions.lookup claim.claimantId).getD .escalate := by
  obtain ⟨_, _, _, reference, href, hagree⟩ :=
    (auditObservableDeterminacy_passed_iff_canonical_traversal_unique graph claims).mp hpass
  refine ⟨reference, href, ?_⟩
  intro order horder
  unfold auditObservableOrdersAgree at hagree
  have hcheck := ok_true_of_allM_of_mem hagree horder
  cases hc : traverseAcyclicWithOrder auditEvaluateNode graph claims order with
  | error _ => simp [hc, bind, Except.bind] at hcheck
  | ok candidate =>
    refine ⟨candidate, rfl, ?_⟩
    simpa [hc, bind, Except.bind, pure, Except.pure] using hcheck

end Legitimacy
