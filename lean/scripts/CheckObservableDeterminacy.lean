/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam Benenson
-/

import Legitimacy.Extract.ObservableDeterminacyParity

open Legitimacy

private def independentGraph (count : Nat) : AuditGovernanceGraph where
  nodes := (List.range count).map fun i =>
    .binary (toString i) (toString i) [] .permit .firstMatch
  edges := []

private def checkStatus (graph : AuditGovernanceGraph) (expected : AuditCheckStatus) : IO Unit := do
  let subject : AuditSubject := ⟨graph, auditEvaluateNode⟩
  let claims := auditGraphClaims subject
  match auditCheckStatus subject .observableDeterminacy with
  | .ok status =>
    unless status == expected do
      throw <| IO.userError s!"{graph.nodes.length} nodes: dispatcher returned {repr status}"
  | .error err => throw <| IO.userError s!"unexpected traversal error {repr err}"
  unless rustCheckObservableDeterminacy graph claims == expected do
    throw <| IO.userError s!"{graph.nodes.length} nodes: parity wrapper disagrees"

private def checkInputs (graph : AuditGovernanceGraph) (claims : List AuditGovernanceClaim)
    (expected : Except AuditError AuditCheckStatus) : IO Unit := do
  let actual := auditObservableDeterminacyStatus ⟨graph, auditEvaluateNode⟩ claims
  unless actual == expected do
    throw <| IO.userError s!"expected {repr expected}, observed {repr actual}"
  unless rustCheckObservableDeterminacy graph claims == expected.toOption.getD .failed do
    throw <| IO.userError s!"status-only wrapper disagrees with {repr expected}"

private def checkObservableInputs : IO Unit := do
  let one := independentGraph 1
  let claim : AuditGovernanceClaim := ⟨"x", 1, none, none, some "hit", none, []⟩
  for id in ["", " \t", "\u00a0", "\u2003"] do
    checkInputs one [{claim with claimantId := id, strength := 0}] (.error (.invalidClaimantId id))
  checkInputs one [{claim with claimantId := "a b"}, {claim with claimantId := " a b "}] (.ok .passed)
  checkInputs one [claim, claim] (.error (.duplicateClaimantId "x"))
  checkInputs one [claim, {claim with strength := 0}] (.error (.invalidGovernanceStrength "x" 0))
  checkInputs one [claim, {claim with priorityClass := some "\u2003"}]
    (.error (.invalidInput "claim 'x' priority_class must be non-empty when provided"))
  checkInputs (independentGraph 11) [claim, claim] (.error (.duplicateClaimantId "x"))
  let edge := fun src dst => AuditGovernanceEdge.mk src dst .passThrough
  let blank := [{claim with claimantId := ""}]
  let invalidOrder := AuditError.invalidInput "topological order must include every node exactly once"
  for edges in [[edge "0" "x"], [edge "x" "0"]] do
    checkInputs {one with edges} blank (.error invalidOrder)
  checkInputs {one with edges := [edge "x" "y"]} blank (.error (.invalidEdgeReference "x"))
  checkInputs {one with edges := [edge "x" "x"]} blank (.error (.invalidEdgeReference "x"))
  checkInputs {independentGraph 2 with edges := [edge "0" "x", edge "z" "1"]} blank
    (.error (.invalidEdgeReference "x"))
  checkInputs ⟨[], [edge "x" "y"]⟩ blank (.ok .skipped)
  for edges in [[edge "0" "0", edge "0" "x"], [edge "0" "x", edge "x" "x"],
      [edge "0" "x", edge "x" "0"]] do
    checkInputs {one with edges} blank (.ok .skipped)
  let first := AuditGovernanceNode.binary "a" "a" [.exactMatch "hit" .escalate] .deny .allMustPass
  let terminal : AuditGovernanceGraph := ⟨[first], []⟩
  match auditObservableCanonicalTraversal ⟨terminal, auditEvaluateNode⟩ [claim] with
  | .ok result =>
    unless result.finalDecisions.lookup "x" == some .escalate do
      throw <| IO.userError s!"all-matching escalation lost: {repr result.finalDecisions}"
  | .error err => throw <| IO.userError s!"unexpected gate error {repr err}"
  let next := AuditGovernanceNode.threshold "b" "b" 1 "missingScore"
  let missing := fun field => AuditError.invalidGate field s!"claim 'x' does not provide metric '{field}'"
  checkInputs ⟨[first, next], [edge "a" "b"]⟩ [claim] (.error (missing "missingScore"))
  let gates := [AuditGate.thresholdGate "first" 1 .permit, .thresholdGate "second" 1 .permit]
  checkInputs ⟨[.binary "a" "a" gates .deny .anyMustPass], []⟩ [claim] (.error (missing "first"))

/-- Check observable traversal, validation and both runtime search limits. -/
def main : IO Unit := do
  checkObservableInputs
  checkStatus (independentGraph 1) .passed
  -- Eight independent nodes have 40,320 orders, inside the runtime budget.
  checkStatus (independentGraph 8) .passed
  -- Nine independent nodes exceed the order budget while staying inside the node budget.
  checkStatus (independentGraph 9) .skipped
  let oversize : AuditSubject := ⟨independentGraph 11, auditEvaluateNode⟩
  checkStatus oversize.graph .skipped
  match governanceAdmissibilitySummary? oversize with
  | .ok summary =>
    if summary.traversalDeterministic then
      throw <| IO.userError "skipped search reported as determinate in the audit summary"
  | .error err => throw <| IO.userError s!"unexpected summary error {repr err}"
  unless governanceAdmissibilityVerdict oversize == .undischarged .observableDeterminacy do
    throw <| IO.userError "the unchecked graph's observable obligation was discharged"
  -- The old shortcut passed this acyclic 40,320-order graph even though the
  -- supplied production evaluator cannot run its proportional node.
  let invalid : AuditGovernanceGraph :=
    { nodes := .proportional "bad" "bad" "" [] :: (independentGraph 7).nodes, edges := [] }
  let subject : AuditSubject := ⟨invalid, auditEvaluateNode⟩
  match auditCheckStatus subject .observableDeterminacy with
  | .error (.unsupportedNodeType "bad" "Proportional") => pure ()
  | result => throw <| IO.userError s!"dispatcher lost the evaluator error: {repr result}"
  unless rustCheckObservableDeterminacy invalid (auditGraphClaims subject) == .failed do
    throw <| IO.userError "status-only wrapper passed an evaluator error"
