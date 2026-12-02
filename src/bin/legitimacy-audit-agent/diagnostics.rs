use super::{AuditRefusal, AuditVerdict, RejectionReason};
use legitimacy::{
    ClaimCorpusProvenance, Counterexample, GovernanceProperty, Verdict as CheckVerdict,
    extract::ExtractionAxiomResult,
};
use serde::Serialize;

#[derive(Debug, Serialize)]
pub(super) struct DiagnosticEvidence {
    corpus_provenance: ClaimCorpusProvenance,
    checks: Vec<DiagnosticCheck>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    missing_checks: Vec<GovernanceProperty>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    duplicate_checks: Vec<GovernanceProperty>,
}

#[derive(Debug, Serialize)]
struct DiagnosticCheck {
    property: GovernanceProperty,
    #[serde(flatten)]
    outcome: CheckOutcome,
}

#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
enum CheckOutcome {
    Passed { perturbations_tested: usize },
    Failed { counterexample: Box<Counterexample> },
    Skipped { reason: String },
}

impl TryFrom<ExtractionAxiomResult> for DiagnosticCheck {
    type Error = AuditRefusal;

    fn try_from(result: ExtractionAxiomResult) -> Result<Self, Self::Error> {
        let property =
            GovernanceProperty::from_graph_axiom(&result.axiom).ok_or_else(|| AuditRefusal {
                reason_code: "audit_evaluation_failed",
                message: format!("unknown graph axiom in audit results: {}", result.axiom),
            })?;
        let outcome = match (result.verdict, result.skipped_reason) {
            (
                Some(CheckVerdict::Admissible {
                    axiom,
                    perturbations_tested,
                }),
                None,
            ) if axiom == result.axiom => CheckOutcome::Passed {
                perturbations_tested,
            },
            (
                Some(CheckVerdict::Rejected {
                    axiom,
                    counterexample,
                }),
                None,
            ) if axiom == result.axiom => CheckOutcome::Failed {
                counterexample: Box::new(counterexample),
            },
            (None, Some(reason)) => CheckOutcome::Skipped { reason },
            _ => {
                return Err(AuditRefusal {
                    reason_code: "audit_evaluation_failed",
                    message: format!("inconsistent verdict or skip reason for {}", result.axiom),
                });
            }
        };
        Ok(Self { property, outcome })
    }
}

impl DiagnosticEvidence {
    pub(super) fn from_results(
        corpus_provenance: ClaimCorpusProvenance,
        results: Vec<ExtractionAxiomResult>,
    ) -> Result<Self, AuditRefusal> {
        let checks: Vec<DiagnosticCheck> = results
            .into_iter()
            .map(DiagnosticCheck::try_from)
            .collect::<Result<_, _>>()?;
        let mut missing_checks = Vec::new();
        let mut duplicate_checks = Vec::new();
        for property in GovernanceProperty::GRAPH_CHECKS {
            match checks
                .iter()
                .filter(|check| check.property == property)
                .count()
            {
                0 => missing_checks.push(property),
                1 => {}
                _ => duplicate_checks.push(property),
            }
        }
        Ok(Self {
            corpus_provenance,
            checks,
            missing_checks,
            duplicate_checks,
        })
    }

    pub(super) fn verdict(&self, rejection_code: &str, named_feature: String) -> AuditVerdict {
        let mut skipped_checks = Vec::new();
        for check in &self.checks {
            match &check.outcome {
                CheckOutcome::Failed { .. } => {
                    return AuditVerdict::Rejected {
                        reason: RejectionReason {
                            code: rejection_code.to_owned(),
                            diagnostic: check.property.graph_axiom_name().to_owned(),
                            named_feature,
                        },
                    };
                }
                CheckOutcome::Skipped { reason } => skipped_checks.push(ExtractionAxiomResult {
                    axiom: check.property.graph_axiom_name().to_owned(),
                    verdict: None,
                    skipped_reason: Some(reason.clone()),
                }),
                CheckOutcome::Passed { .. } => {}
            }
        }
        if skipped_checks.is_empty()
            && self.missing_checks.is_empty()
            && self.duplicate_checks.is_empty()
        {
            AuditVerdict::Admissible
        } else {
            AuditVerdict::Inconclusive { skipped_checks }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn passed(property: GovernanceProperty) -> ExtractionAxiomResult {
        let axiom = property.graph_axiom_name().to_owned();
        ExtractionAxiomResult {
            axiom: axiom.clone(),
            verdict: Some(CheckVerdict::Admissible {
                axiom,
                perturbations_tested: 1,
            }),
            skipped_reason: None,
        }
    }

    fn diagnostics(
        results: Vec<ExtractionAxiomResult>,
    ) -> Result<DiagnosticEvidence, AuditRefusal> {
        DiagnosticEvidence::from_results(ClaimCorpusProvenance::Fixture, results)
    }

    #[test]
    fn admissible_requires_the_nine_distinct_graph_checks() {
        let passed_checks: Vec<_> = GovernanceProperty::GRAPH_CHECKS
            .into_iter()
            .rev()
            .map(passed)
            .collect();
        let evidence = diagnostics(passed_checks.clone()).unwrap();
        assert_eq!(evidence.corpus_provenance, ClaimCorpusProvenance::Fixture);
        assert!(matches!(
            evidence.verdict("unused", String::new()),
            AuditVerdict::Admissible
        ));

        let mut missing = passed_checks.clone();
        let removed = missing.pop().unwrap();
        let mut substituted = missing.clone();
        substituted.push(passed(GovernanceProperty::NonVacuous));
        let mut extra = passed_checks;
        extra.push(removed);
        for (results, missing_checks, duplicate_checks) in [
            (missing, vec![GovernanceProperty::Consistency], vec![]),
            (
                substituted,
                vec![GovernanceProperty::Consistency],
                vec![GovernanceProperty::NonVacuous],
            ),
            (extra, vec![], vec![GovernanceProperty::Consistency]),
            (vec![], GovernanceProperty::GRAPH_CHECKS.to_vec(), vec![]),
        ] {
            let evidence = diagnostics(results).unwrap();
            assert_eq!(evidence.missing_checks, missing_checks);
            assert_eq!(evidence.duplicate_checks, duplicate_checks);
            assert!(matches!(evidence.verdict("unused", String::new()),
                AuditVerdict::Inconclusive { skipped_checks } if skipped_checks.is_empty()));
        }
    }

    #[test]
    fn failure_after_a_skip_outranks_incomplete_coverage() {
        use legitimacy::{GovernanceGraph, audit_governance_graph, extract::synthetic_claims};

        let graph: GovernanceGraph =
            serde_json::from_slice(crate::Target::CodexCli.graph_fixture_bytes()).unwrap();
        let report = audit_governance_graph(
            &graph,
            synthetic_claims(&graph),
            ClaimCorpusProvenance::SyntheticStructuralProbe,
            Default::default(),
        )
        .unwrap();
        let results = report
            .axiom_results
            .into_iter()
            .rev()
            .filter(|row| {
                matches!(
                    GovernanceProperty::from_graph_axiom(&row.axiom),
                    Some(
                        GovernanceProperty::ObservableDeterminacy
                            | GovernanceProperty::Monotonicity
                    )
                )
            })
            .collect();
        let evidence = diagnostics(results).unwrap();
        assert!(matches!(
            evidence.checks[0].outcome,
            CheckOutcome::Skipped { .. }
        ));
        assert!(matches!(
            evidence.checks[1].outcome,
            CheckOutcome::Failed { .. }
        ));
        assert_eq!(evidence.missing_checks.len(), 7);
        assert!(
            matches!(evidence.verdict("test", String::new()), AuditVerdict::Rejected { reason }
            if reason.diagnostic == "graph monotonicity")
        );
    }

    #[test]
    fn malformed_checker_records_cannot_certify_a_pass() {
        let mut unknown = passed(GovernanceProperty::Consistency);
        unknown.axiom = "other check".to_string();
        let mut mismatched = passed(GovernanceProperty::Monotonicity);
        mismatched.axiom = GovernanceProperty::Consistency
            .graph_axiom_name()
            .to_string();
        let mut contradictory = passed(GovernanceProperty::Consistency);
        contradictory.skipped_reason = Some("did not run".to_string());
        let mut absent = passed(GovernanceProperty::Consistency);
        absent.verdict = None;
        for result in [unknown, mismatched, contradictory, absent] {
            assert_eq!(
                diagnostics(vec![result]).unwrap_err().reason_code,
                "audit_evaluation_failed"
            );
        }
    }
}
