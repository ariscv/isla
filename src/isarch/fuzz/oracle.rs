//! 将统一差分观测转换为可汇总的发现。
use super::{
    platform::{
        observation::{MismatchCategory, RunStatus},
        DifftestObservation,
    },
    Oracle,
};
use serde_json::{json, Value};

pub struct ThreeWayOracle;

impl Oracle for ThreeWayOracle {
    fn compare(&self, observed: &DifftestObservation) -> Option<Value> {
        if observed.agree {
            assert_eq!(observed.status, RunStatus::Completed);
            return None;
        }
        let verdict = &observed.mismatch;
        let policy = &verdict.details.get("policy");
        assert_eq!(
            verdict.filtered,
            matches!(verdict.category, MismatchCategory::AllowedMismatch)
                || matches!(verdict.category, MismatchCategory::KnownBug)
                    && policy.is_some_and(|policy| policy == "filter"),
            "差分分类与过滤标记不一致"
        );
        let phase = &observed.evidence["phase"];
        let status_field = match observed.status {
            RunStatus::Completed => None,
            RunStatus::InfraError(_) => Some("infrastructure"),
            RunStatus::Unreplayable(_) if observed.bucket == "outside-common-ram" => Some("outside-common-ram"),
            RunStatus::Unreplayable(_) => Some("unreplayable"),
            RunStatus::Cancelled => Some("cancelled"),
        };
        let classification = match verdict.category {
            MismatchCategory::AllowedMismatch => {
                verdict.details.get("classification").and_then(Value::as_str).unwrap_or("allowed-mismatch")
            }
            MismatchCategory::KnownBug => "suspected-known",
            MismatchCategory::Unknown => status_field.unwrap_or("disagreement"),
        };
        let mut fields = Vec::new();
        if let Some(field) = status_field {
            fields.push(field);
        } else if observed.isla_cause.is_some()
            && (observed.dut_cause != observed.isla_cause || observed.ref_cause != observed.isla_cause)
            || observed.dut_cause != observed.ref_cause
        {
            fields.push("cause");
        } else {
            fields.extend(observed.dut.failed_check.as_deref());
            if observed.reference.failed_check != observed.dut.failed_check {
                fields.extend(observed.reference.failed_check.as_deref());
            }
            if fields.is_empty() {
                fields.push(observed.evidence.get("reason").and_then(Value::as_str).unwrap_or("state"));
            }
        }
        let mut finding = json!({
            "fields":fields,"phase":phase,"rule_id":verdict.rule_id,"filtered":verdict.filtered,
            "infrastructure":matches!(observed.status, RunStatus::InfraError(_)),
            "classification":classification,"mismatch_category":verdict.category,"isla_cause":observed.isla_cause,
            "dut_name":observed.dut.name,"dut_cause":observed.dut_cause,"ref_name":observed.reference.name,"ref_cause":observed.ref_cause,
            "observation":observed
        });
        if matches!(verdict.category, MismatchCategory::KnownBug) {
            finding["known_bug_policy"] = verdict.details["policy"].clone();
        }
        Some(finding)
    }
}
