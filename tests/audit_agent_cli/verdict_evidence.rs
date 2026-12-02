use super::{assert_committed_fixture_theorems_apply, audit_agent_bundle};
use legitimacy::{
    ClaimCorpusProvenance, GovernanceGraph, GovernanceProperty, Verdict, audit_governance_graph,
    extract::synthetic_claims,
};
use serde_json::Value;
use std::{fs, path::Path, process::Command};

#[test]
fn codex_repair_evidence_proves_the_reported_statuses_on_the_repaired_subject() {
    let bundle = audit_agent_bundle("codex-cli", "examples/codex-cli-fixture");
    assert_committed_fixture_theorems_apply(&bundle);
    let repair = &bundle["repair_evidence"];
    let monotonicity = repair["monotonicity_pass_theorem"].as_str().unwrap();
    let aggregate = repair["aggregate_verdict_theorem"].as_str().unwrap();
    let check = format!(
        "import Legitimacy.CaseStudies.CodexHarness\n\
         open Legitimacy\n\
         example : auditCheckStatus codexHarnessRepairedSubject .monotonicity = .ok .passed := Legitimacy.{monotonicity}\n\
         example : governanceAdmissibilityVerdict codexHarnessRepairedSubject = .undischarged .observableDeterminacy := Legitimacy.{aggregate}\n"
    );
    let path =
        std::env::temp_dir().join(format!("legitimacy-repair-{}.lean", uuid::Uuid::new_v4()));
    fs::write(&path, check).unwrap();
    let result = Command::new("lake")
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("lean"))
        .args(["env", "lean"])
        .arg(&path)
        .output();
    fs::remove_file(path).unwrap();
    let output = result.expect("run the pinned Lean toolchain to check the repair citations");
    assert!(
        output.status.success(),
        "repair citation type check failed: {output:?}"
    );
}

#[test]
fn audit_agent_reports_an_inconclusive_verdict_for_skipped_observable_determinacy() {
    let events = [
        "PreCompact",
        "PostCompact",
        "PreToolUse",
        "PostToolUse",
        "SessionStart",
        "PermissionRequest",
    ];
    let mut hooks = format!(
        "enum HookResult {{ Allow, Deny, Ask, Block }}\nenum HookEvent {{ {} }}\n",
        events.join(", ")
    );
    for event in events {
        hooks.push_str(&format!(
            "fn on_{event}(input: HookInput) -> HookResult {{ HookResult::Allow }}\n\
             register_hook!(\"{event}\", on_{event});\n"
        ));
    }
    let source = std::env::temp_dir().join(format!(
        "legitimacy-audit-coverage-{}",
        uuid::Uuid::new_v4()
    ));
    fs::create_dir(&source).unwrap();
    fs::write(source.join("hooks.rs"), hooks).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_legitimacy-audit-agent"))
        .args(["--target", "codex-cli"])
        .arg(&source)
        .output()
        .unwrap();
    fs::remove_dir_all(source).unwrap();

    assert_eq!(output.status.code(), Some(3));
    let bundle: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(bundle["verdict"]["kind"], "inconclusive");
    let skipped = bundle["verdict"]["skipped_checks"].as_array().unwrap();
    assert_eq!(skipped.len(), 1);
    assert_eq!(skipped[0]["axiom"], "graph observable determinacy");
    assert!(
        skipped[0]["skipped_reason"]
            .as_str()
            .unwrap()
            .contains("12 nodes")
    );
    let diagnostics = &bundle["diagnostics"];
    assert_eq!(diagnostics["corpus_provenance"], "SyntheticStructuralProbe");
    let checks = diagnostics["checks"].as_array().unwrap();
    assert_eq!(checks.len(), 9);
    let observable = checks
        .iter()
        .find(|c| c["property"] == "observable_determinacy")
        .unwrap();
    assert_eq!(observable["status"], "skipped");
    assert_eq!(observable["reason"], skipped[0]["skipped_reason"]);
    assert!(bundle.get("repair_evidence").is_none());
}

#[test]
fn replays_retain_every_runtime_result_and_its_synthetic_corpus_provenance() {
    let claude_failures = ["monotonicity", "non_vacuous"];
    for (target, path, failures) in [
        (
            "codex-cli",
            "examples/graphs/codex-graph.json",
            &["monotonicity"][..],
        ),
        (
            "claude-agent-sdk",
            "examples/graphs/claude-agent-sdk-graph.json",
            &claude_failures,
        ),
        (
            "claude-code",
            "examples/graphs/claude-code-graph.json",
            &claude_failures,
        ),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_legitimacy-audit-agent"))
            .args(["--target", target, "--mode", "replay-committed"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{target}");
        let bundle: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_committed_fixture_theorems_apply(&bundle);
        assert_eq!(bundle["verdict"]["kind"], "rejected");
        assert_eq!(
            bundle["verdict"]["reason"]["diagnostic"],
            "graph monotonicity"
        );

        let graph: GovernanceGraph = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        let report = audit_governance_graph(
            &graph,
            synthetic_claims(&graph),
            ClaimCorpusProvenance::SyntheticStructuralProbe,
            Default::default(),
        )
        .unwrap();
        let diagnostics = &bundle["diagnostics"];
        assert_eq!(diagnostics["corpus_provenance"], "SyntheticStructuralProbe");
        assert!(diagnostics.get("missing_checks").is_none());
        assert!(diagnostics.get("duplicate_checks").is_none());
        let checks = diagnostics["checks"].as_array().unwrap();
        assert_eq!(checks.len(), 9, "{target}");
        assert_eq!(checks.len(), report.axiom_results.len());
        for (check, result) in checks.iter().zip(report.axiom_results) {
            let property = GovernanceProperty::from_graph_axiom(&result.axiom).unwrap();
            assert_eq!(check["property"], serde_json::to_value(property).unwrap());
            match result.verdict {
                Some(Verdict::Admissible {
                    perturbations_tested,
                    ..
                }) => {
                    assert_eq!(check["status"], "passed");
                    assert_eq!(check["perturbations_tested"], perturbations_tested);
                }
                Some(Verdict::Rejected { counterexample, .. }) => {
                    assert_eq!(check["status"], "failed");
                    assert_eq!(
                        check["counterexample"],
                        serde_json::to_value(counterexample).unwrap()
                    );
                }
                None => {
                    assert_eq!(check["status"], "skipped");
                    assert_eq!(check["reason"], result.skipped_reason.unwrap());
                }
            }
        }
        let properties_with = |status: &str| {
            checks
                .iter()
                .filter(|check| check["status"] == status)
                .map(|check| check["property"].as_str().unwrap())
                .collect::<Vec<_>>()
        };
        assert_eq!(properties_with("failed"), failures);
        assert_eq!(properties_with("skipped"), ["observable_determinacy"]);
    }
}
