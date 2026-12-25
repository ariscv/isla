//! 两侧执行结果及差分规则的判定。
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

use crate::isarch::isa::{ExpectedOutcome, Privilege};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SideStatus {
    Dut,
    Ref,
    Both,
    Neither,
    #[default]
    Unobserved,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ObservedSideOutcome {
    Retired,
    SyncTrap { cause: u64, tval: Option<u64>, trap_priv: Option<Privilege>, source_priv: Option<Privilege> },
    Interrupt { cause: u64 },
    Hang,
    AssertionCrash { reason: String },
    Unobserved { phase: String, reason: String },
    AmbiguousLegacyZero,
}

impl ObservedSideOutcome {
    fn cause(&self) -> Option<u64> {
        match self {
            Self::SyncTrap { cause, .. } | Self::Interrupt { cause } => Some(*cause),
            _ => None,
        }
    }

    pub(crate) fn observed(&self) -> bool {
        !matches!(self, Self::Unobserved { .. } | Self::AmbiguousLegacyZero)
    }
}

#[derive(Debug, Deserialize, Serialize)]
pub struct SideObservation {
    pub name: String,
    pub outcome: ObservedSideOutcome,
    pub failed_check: Option<String>,
    #[serde(flatten)]
    pub evidence: Map<String, Value>,
}

impl SideObservation {
    pub fn new(name: &str, outcome: ObservedSideOutcome) -> Self {
        Self { name: name.into(), outcome, failed_check: None, evidence: Map::new() }
    }

    pub fn unobserved(name: &str, phase: &str, reason: &str) -> Self {
        Self::new(name, ObservedSideOutcome::Unobserved { phase: phase.into(), reason: reason.into() })
    }

    #[cfg(test)]
    fn retired(name: &str) -> Self {
        Self::new(name, ObservedSideOutcome::Retired)
    }

    fn matches(&self, expected: &ExpectedOutcome) -> bool {
        self.failed_check.is_none()
            && match (expected, &self.outcome) {
                (ExpectedOutcome::Retired { .. }, ObservedSideOutcome::Retired) => true,
                (
                    ExpectedOutcome::SyncTrap { cause, tval, .. },
                    ObservedSideOutcome::SyncTrap { cause: actual, tval: actual_tval, .. },
                ) => cause == actual && tval.is_none_or(|v| *actual_tval == Some(v)),
                _ => false,
            }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ComparisonScope {
    ThreeWay,
    HardwareOnlyDiff,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(tag = "kind", content = "reason", rename_all = "snake_case")]
pub enum RunStatus {
    Completed,
    Unreplayable(String),
    Cancelled,
    InfraError(String),
}

pub fn compare(
    expected: &ExpectedOutcome,
    dut: &SideObservation,
    reference: &SideObservation,
) -> (ComparisonScope, SideStatus, bool) {
    if matches!(expected, ExpectedOutcome::UnmodeledSailException { .. }) {
        let observed = dut.outcome.observed() && reference.outcome.observed();
        let agree = dut.failed_check.is_none()
            && reference.failed_check.is_none()
            && match (&dut.outcome, &reference.outcome) {
                (ObservedSideOutcome::SyncTrap { tval: Some(_), .. }, ObservedSideOutcome::SyncTrap { .. }) => {
                    dut.outcome == reference.outcome
                }
                (ObservedSideOutcome::Retired, ObservedSideOutcome::Retired) => {
                    let poststate = dut.evidence.get("retired_poststate");
                    poststate.and_then(Value::as_array).is_some_and(|words| !words.is_empty())
                        && poststate == reference.evidence.get("retired_poststate")
                }
                _ => false,
            };
        return (
            ComparisonScope::HardwareOnlyDiff,
            if observed { SideStatus::Neither } else { SideStatus::Unobserved },
            agree,
        );
    }
    // 两侧各自匹配原因和 mtval 后，来源特权级仍须一致。
    let side = match (dut.matches(expected), reference.matches(expected)) {
        (true, true)
            if matches!((&dut.outcome, &reference.outcome),
                (ObservedSideOutcome::SyncTrap { source_priv: a, .. }, ObservedSideOutcome::SyncTrap { source_priv: b, .. }) if a != b
            ) =>
        {
            SideStatus::Neither
        }
        (true, true) => SideStatus::Both,
        (true, false) => SideStatus::Dut,
        (false, true) => SideStatus::Ref,
        (false, false) if dut.outcome.observed() && reference.outcome.observed() => SideStatus::Neither,
        (false, false) => SideStatus::Unobserved,
    };
    (ComparisonScope::ThreeWay, side, side == SideStatus::Both)
}

#[derive(Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MismatchCategory {
    #[default]
    Unknown,
    AllowedMismatch,
    KnownBug,
}

#[derive(Debug, Default, Deserialize, Serialize)]
#[serde(default)]
pub struct MismatchVerdict {
    pub category: MismatchCategory,
    pub filtered: bool,
    pub known_rule: Option<String>,
    pub rule_id: Option<String>,
    pub group_key: Value,
    #[serde(flatten)]
    pub details: Map<String, Value>,
}

#[derive(Debug, Deserialize, Serialize)]
pub struct DifftestObservation {
    pub sample_id: u64,
    #[serde(default)]
    pub agree: bool,
    pub bucket: String,
    pub expected: Option<ExpectedOutcome>,
    pub scope: ComparisonScope,
    pub status: RunStatus,
    pub isla_cause: Option<u64>,
    pub dut_cause: Option<u64>,
    pub ref_cause: Option<u64>,
    pub dut: SideObservation,
    pub reference: SideObservation,
    pub isla_consistent_side: SideStatus,
    #[serde(default)]
    pub mismatch: MismatchVerdict,
    #[serde(flatten)]
    pub evidence: Map<String, Value>,
}

impl DifftestObservation {
    pub(super) fn synchronous_causes_only(&self) -> bool {
        [&self.dut, &self.reference].into_iter().all(|side| {
            matches!(side.outcome, ObservedSideOutcome::SyncTrap { .. })
                && side.failed_check.as_deref().is_none_or(|check| check == "cause")
        })
    }

    pub fn from_sides(
        sample_id: u64,
        bucket: String,
        expected: Option<&ExpectedOutcome>,
        dut: SideObservation,
        reference: SideObservation,
        status: RunStatus,
    ) -> Self {
        let (scope, side, agree) = expected
            .map_or((ComparisonScope::ThreeWay, SideStatus::Unobserved, false), |expected| {
                compare(expected, &dut, &reference)
            });
        let group_key = serde_json::json!({
            "direction": side,
            "isla": expected.map(|e| match e {
                ExpectedOutcome::Retired { .. } => serde_json::json!("retired"),
                ExpectedOutcome::SyncTrap { cause, .. } => serde_json::json!({"trap":cause}),
                ExpectedOutcome::WaitForEvent => serde_json::json!("wait"),
                ExpectedOutcome::UnmodeledSailException { .. } => serde_json::json!("sail_exception"),
            }),
            "dut": dut.outcome,
            "ref": reference.outcome,
            "dut_check": dut.failed_check,
            "ref_check": reference.failed_check,
        });
        Self {
            sample_id,
            bucket,
            scope,
            agree: status == RunStatus::Completed && agree,
            status,
            expected: expected.cloned(),
            isla_cause: expected.and_then(ExpectedOutcome::trap_cause),
            dut_cause: dut.outcome.cause(),
            ref_cause: reference.outcome.cause(),
            dut,
            reference,
            isla_consistent_side: side,
            mismatch: MismatchVerdict { group_key, ..MismatchVerdict::default() },
            evidence: Map::new(),
        }
    }
}

#[cfg(test)]
mod outcome_tests {
    use super::*;
    use crate::isarch::isa::{ExpectedOutcome, Privilege};

    #[test]
    fn retirement_requires_observation_and_poststate_agreement() {
        let expected = ExpectedOutcome::Retired {
            next_pc: 0x80001002,
            post_privilege: Privilege::Machine,
            checks: Default::default(),
        };
        let mut dut = SideObservation::retired("DUT");
        let reference = SideObservation::retired("REF");
        assert_eq!(compare(&expected, &dut, &reference), (ComparisonScope::ThreeWay, SideStatus::Both, true));
        dut.outcome = ObservedSideOutcome::SyncTrap { cause: 0, tval: None, trap_priv: None, source_priv: None };
        assert_eq!(compare(&expected, &dut, &reference), (ComparisonScope::ThreeWay, SideStatus::Ref, false));
        dut.outcome = ObservedSideOutcome::Retired;
        dut.failed_check = Some("rd".into());
        assert_eq!(compare(&expected, &dut, &reference), (ComparisonScope::ThreeWay, SideStatus::Ref, false));
        dut.outcome = ObservedSideOutcome::Unobserved { phase: "init".into(), reason: "trap".into() };
        assert_eq!(compare(&expected, &dut, &reference), (ComparisonScope::ThreeWay, SideStatus::Ref, false));
    }

    #[test]
    fn equal_cause_and_tval_with_different_source_privileges_disagree() {
        let expected = ExpectedOutcome::SyncTrap {
            cause: 5,
            tval: Some(0x81000000),
            source_privilege: Privilege::User,
            partial_checks: Default::default(),
        };
        let trap = |source| {
            SideObservation::new(
                "测试",
                ObservedSideOutcome::SyncTrap {
                    cause: 5,
                    tval: Some(0x81000000),
                    trap_priv: Some(Privilege::Machine),
                    source_priv: Some(source),
                },
            )
        };
        let result = DifftestObservation::from_sides(
            1,
            String::new(),
            Some(&expected),
            trap(Privilege::User),
            trap(Privilege::Machine),
            RunStatus::Completed,
        );
        assert!(!result.agree);
    }

    #[test]
    fn unmodeled_sail_exception_compares_hardware_only() {
        let expected = ExpectedOutcome::UnmodeledSailException { location: "sail:4".into() };
        let retired = |name, value| {
            let mut side = SideObservation::retired(name);
            side.evidence.insert("retired_poststate".into(), serde_json::json!([value]));
            side
        };
        let trap = |name, tval| {
            SideObservation::new(
                name,
                ObservedSideOutcome::SyncTrap {
                    cause: 2,
                    tval,
                    trap_priv: Some(Privilege::Machine),
                    source_priv: Some(Privilege::Machine),
                },
            )
        };
        for (dut, reference, agree) in [
            (retired("DUT", 1), retired("REF", 1), true),
            (retired("DUT", 1), retired("REF", 2), false),
            (retired("DUT", 1), SideObservation::retired("REF"), false),
            (trap("DUT", Some(1)), trap("REF", Some(1)), true),
            (trap("DUT", Some(1)), trap("REF", Some(2)), false),
            (trap("DUT", Some(1)), trap("REF", None), false),
            (trap("DUT", None), trap("REF", None), false),
        ] {
            assert_eq!(
                compare(&expected, &dut, &reference),
                (ComparisonScope::HardwareOnlyDiff, SideStatus::Neither, agree)
            );
        }
    }

    #[test]
    fn asymmetric_dut_hang_and_assertion_crash_disagree_when_ref_matches() {
        let expected = ExpectedOutcome::Retired {
            next_pc: 0x80001004,
            post_privilege: Privilege::Machine,
            checks: Default::default(),
        };
        let reference = SideObservation::retired("REF");
        for outcome in [
            ObservedSideOutcome::Hang,
            ObservedSideOutcome::AssertionCrash { reason: "simd_alu.sv:444 unique case".into() },
        ] {
            let dut = SideObservation::new("DUT", outcome);
            assert!(dut.outcome.observed());
            assert_eq!(compare(&expected, &dut, &reference), (ComparisonScope::ThreeWay, SideStatus::Ref, false));
            let obs = DifftestObservation::from_sides(
                7,
                "dut!=ref".into(),
                Some(&expected),
                dut,
                SideObservation::retired("REF"),
                RunStatus::Completed,
            );
            assert!(!obs.agree);
            assert_eq!(obs.isla_consistent_side, SideStatus::Ref);
        }
    }
}
