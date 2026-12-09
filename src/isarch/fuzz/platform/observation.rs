//! 两侧执行结果及差分规则的判定。
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

use crate::isarch::isa::{ExpectedOutcome, Privilege};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SideStatus {
    Dut,
    Ref,
    Both,
    Neither,
    Unobserved,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ObservedSideOutcome {
    Retired,
    SyncTrap { cause: u64, tval: Option<u64>, trap_priv: Option<Privilege>, source_priv: Option<Privilege> },
    Interrupt { cause: u64 },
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
        let agree = observed
            && dut.outcome == reference.outcome
            && dut.failed_check.is_none()
            && reference.failed_check.is_none();
        return (
            ComparisonScope::HardwareOnlyDiff,
            if observed { SideStatus::Neither } else { SideStatus::Unobserved },
            agree,
        );
    }
    let side = match (dut.matches(expected), reference.matches(expected)) {
        (true, true) => SideStatus::Both,
        (true, false) => SideStatus::Dut,
        (false, true) => SideStatus::Ref,
        (false, false) if dut.outcome.observed() && reference.outcome.observed() => SideStatus::Neither,
        (false, false) => SideStatus::Unobserved,
    };
    (ComparisonScope::ThreeWay, side, side == SideStatus::Both)
}

#[derive(Debug, Default, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MismatchCategory {
    #[default]
    Unknown,
    AllowedMismatch,
    KnownBug,
}

#[derive(Debug, Default, Deserialize, Serialize)]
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
    pub mismatch: MismatchVerdict,
    #[serde(flatten)]
    pub evidence: Map<String, Value>,
}

impl DifftestObservation {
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
    fn unmodeled_sail_exception_compares_hardware_only() {
        let expected = ExpectedOutcome::UnmodeledSailException { location: "sail:4".into() };
        let dut = SideObservation::retired("DUT");
        let mut reference = SideObservation::retired("REF");
        assert_eq!(
            compare(&expected, &dut, &reference),
            (ComparisonScope::HardwareOnlyDiff, SideStatus::Neither, true)
        );
        let observation = DifftestObservation::from_sides(
            7,
            "agree".into(),
            Some(&expected),
            SideObservation::retired("DUT"),
            SideObservation::retired("REF"),
            RunStatus::Completed,
        );
        use crate::isarch::fuzz::Oracle;
        assert!(crate::isarch::fuzz::oracle::ThreeWayOracle.compare(&observation).is_none());
        reference.outcome =
            ObservedSideOutcome::SyncTrap { cause: 0, tval: Some(0), trap_priv: None, source_priv: None };
        assert_eq!(
            compare(&expected, &dut, &reference),
            (ComparisonScope::HardwareOnlyDiff, SideStatus::Neither, false)
        );
        reference = SideObservation::unobserved("REF", "init", "trap");
        assert_eq!(
            compare(&expected, &dut, &reference),
            (ComparisonScope::HardwareOnlyDiff, SideStatus::Unobserved, false)
        );
    }
}
