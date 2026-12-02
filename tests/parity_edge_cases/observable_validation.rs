use super::*;

fn with_edges(mut graph: GovernanceGraph, pairs: &[(&str, &str)]) -> GovernanceGraph {
    for &(from, to) in pairs {
        graph.edges.push(
            legitimacy::GovernanceEdge::new(
                NodeId::new(from).unwrap(),
                NodeId::new(to).unwrap(),
                EdgeTransform::PassThrough,
            )
            .unwrap(),
        );
    }
    graph
}

#[test]
fn overlapping_feeds_change_shared_decision_when_one_feed_stops() {
    use Decision::{Deny, Escalate, Permit};
    use legitimacy::{axioms::kernel::KernelAxiom, traverse};

    // Mirrors checkFanIn in lean/scripts/CheckRepairedCodexOrders.lean.
    let claims = [("left", 1.0), ("right", 3.0), ("shared", 2.0)].map(|(id, strength)| {
        legitimacy::GovernanceClaim {
            action: Some(id.into()),
            ..claim(id, strength)
        }
    });
    let forward = |actions: &[&str]| {
        actions
            .iter()
            .map(|&value| Gate::ExactMatch {
                value: value.into(),
                decision: Escalate,
            })
            .collect::<Vec<_>>()
    };
    let decisions = |left, right, shared| {
        BTreeMap::from([
            ("left".to_owned(), left),
            ("right".to_owned(), right),
            ("shared".to_owned(), shared),
        ])
    };
    for left_active in [true, false] {
        let left_gates = if left_active {
            forward(&["left", "shared"])
        } else {
            vec![]
        };
        let join_gate = Gate::PeerRelative {
            field: "strength".into(),
            percentile: 2.0 / 3.0,
            decision: Permit,
        };
        let mut graph = empty_graph();
        for (name, gates, default) in [
            ("left", left_gates, Permit),
            ("right", forward(&["right", "shared"]), Permit),
            ("join", vec![join_gate], Deny),
        ] {
            let id = NodeId::new(name).unwrap();
            graph.nodes.insert(
                id.clone(),
                GovernanceNode::Binary {
                    id,
                    name: name.into(),
                    gates,
                    default,
                    combination: GateLogic::FirstMatch,
                },
            );
        }
        let graph = with_edges(graph, &[("left", "join"), ("right", "join")]);

        assert_eq!(
            check_graph_observable_determinacy(&graph, &claims).unwrap(),
            AxiomVerdict::pass(KernelAxiom::Observable, 2)
        );
        let output = traverse(&graph, &claims).unwrap();
        let keyed_rows = |node: &str| {
            let rows = &output.node_decisions[&NodeId::new(node).unwrap()];
            let keyed: BTreeMap<_, _> = rows
                .iter()
                .map(|row| (row.claimant_id.clone(), row.decision.clone()))
                .collect();
            assert_eq!(keyed.len(), rows.len(), "duplicate claimant at {node}");
            keyed
        };
        let left_decisions = if left_active {
            decisions(Escalate, Permit, Escalate)
        } else {
            decisions(Permit, Permit, Permit)
        };
        assert_eq!(keyed_rows("left"), left_decisions);
        assert_eq!(keyed_rows("right"), decisions(Permit, Escalate, Escalate));
        let expected_final = if left_active {
            decisions(Deny, Permit, Permit)
        } else {
            decisions(Permit, Permit, Deny)
        };
        let mut expected_join = expected_final.clone();
        if !left_active {
            // Both roots permit the left claimant without forwarding it.
            expected_join.remove("left");
        }
        assert_eq!(keyed_rows("join"), expected_join);
        assert_eq!(output.final_decisions, expected_final);
    }
}

#[test]
fn observable_validation_matches_typed_lean_results() {
    use legitimacy::LegitimacyError;

    let x = claim("x", 1.0);
    let blank = claim("\u{a0}", 1.0);
    let mut cases = vec![
        (singleton_graph(), vec![x.clone(), x.clone()]),
        (singleton_graph(), vec![x.clone(), claim("x", 0.0)]),
        (singleton_graph(), vec![blank.clone()]),
        (singleton_graph(), vec![claim("a b", 1.0)]),
        (cyclic_graph(), vec![blank.clone()]),
        (
            with_edges(empty_graph(), &[("x", "y")]),
            vec![blank.clone()],
        ),
    ];
    for edges in [
        vec![("entry", "missing")],
        vec![("missing", "entry")],
        vec![("x", "y")],
        vec![("x", "x")],
        vec![("entry", "x"), ("x", "x")],
        vec![("entry", "x"), ("x", "entry")],
    ] {
        cases.push((with_edges(singleton_graph(), &edges), vec![blank.clone()]));
    }
    let entry = NodeId::new("entry").unwrap();
    let mut gate_graph = empty_graph();
    let threshold = NodeId::new("threshold").unwrap();
    gate_graph.nodes.insert(
        threshold.clone(),
        GovernanceNode::Threshold {
            id: threshold,
            name: "threshold".into(),
            field: "missingScore".into(),
            threshold: 1.0,
        },
    );
    gate_graph.nodes.insert(
        entry.clone(),
        GovernanceNode::Binary {
            id: entry,
            name: "entry".into(),
            gates: vec![Gate::ExactMatch {
                value: "hit".into(),
                decision: Decision::Escalate,
            }],
            default: Decision::Deny,
            combination: GateLogic::AllMustPass,
        },
    );
    let mut hit = x;
    hit.action = Some("hit".into());
    cases.push((
        with_edges(gate_graph, &[("entry", "threshold")]),
        vec![hit.clone()],
    ));
    let entry = NodeId::new("entry").unwrap();
    let mut any_graph = empty_graph();
    any_graph.nodes.insert(
        entry.clone(),
        GovernanceNode::Binary {
            id: entry,
            name: "entry".into(),
            gates: ["first", "second"]
                .map(|field| Gate::ThresholdGate {
                    field: field.into(),
                    min: 1.0,
                    decision: Decision::Permit,
                })
                .into(),
            default: Decision::Deny,
            combination: GateLogic::AnyMustPass,
        },
    );
    cases.push((any_graph, vec![hit]));

    let mut script =
        String::from("import Legitimacy.Extract.ObservableDeterminacyParity\nopen Legitimacy\n");
    for (graph, claims) in cases {
        let expected = match check_graph_observable_determinacy(&graph, &claims) {
            Ok(AxiomVerdict::Pass { .. }) => ".ok .passed".to_string(),
            Ok(AxiomVerdict::Skipped { .. }) => ".ok .skipped".to_string(),
            Err(LegitimacyError::DuplicateClaimantId { claimant_id }) => format!(
                ".error (.duplicateClaimantId {})",
                lean_string(&claimant_id)
            ),
            Err(LegitimacyError::InvalidClaimantId { claimant_id }) => {
                format!(".error (.invalidClaimantId {})", lean_string(&claimant_id))
            }
            Err(LegitimacyError::InvalidGovernanceStrength {
                claimant_id,
                strength,
            }) => format!(
                ".error (.invalidGovernanceStrength {} {})",
                lean_string(&claimant_id),
                lean_rat(strength)
            ),
            Err(LegitimacyError::InvalidEdgeReference { node_id }) => {
                format!(".error (.invalidEdgeReference {})", lean_string(&node_id))
            }
            Err(LegitimacyError::InvalidInput { message }) => {
                format!(".error (.invalidInput {})", lean_string(&message))
            }
            Err(LegitimacyError::InvalidGate { gate, message }) => format!(
                ".error (.invalidGate {} {})",
                lean_string(&gate),
                lean_string(&message)
            ),
            other => panic!("unexpected Rust observable result {other:?}"),
        };
        script.push_str(&format!(
            "#guard auditObservableDeterminacyStatus {} {} == {expected}\n",
            lean_subject(&graph),
            lean_claims(&claims),
        ));
    }

    let path = unique_path("observable-input-parity", "lean");
    std::fs::write(&path, script).unwrap();
    let output = Command::new("lake")
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("lean"))
        .args(["env", "lean"])
        .arg(&path)
        .output()
        .expect("failed to run Lean observable input parity check");
    let _ = std::fs::remove_file(&path);
    assert!(
        output.status.success(),
        "Rust/Lean observable results disagree\n{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}
