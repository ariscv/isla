//! 两侧执行结果及差分规则的判定。
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

#[derive(Debug, Default, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SideStatus {
    Dut,
    Ref,
    Both,
    Neither,
    #[default]
    Unobserved,
}

#[derive(Debug, Default, Deserialize, Serialize)]
pub struct SideObservation {
    pub name: String,
    pub cause: Option<u64>,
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
    pub isla_cause: Option<u64>,
    #[serde(default)]
    pub dut_name: String,
    pub dut_cause: Option<u64>,
    #[serde(default)]
    pub ref_name: String,
    pub ref_cause: Option<u64>,
    #[serde(default)]
    pub isla_consistent_side: SideStatus,
    #[serde(default)]
    pub mismatch: MismatchVerdict,
    #[serde(flatten)]
    pub evidence: Map<String, Value>,
}

impl DifftestObservation {
    pub fn from_sides(
        sample_id: u64,
        bucket: String,
        isla_cause: Option<u64>,
        dut: SideObservation,
        reference: SideObservation,
        status: SideStatus,
        mismatch: MismatchVerdict,
    ) -> Self {
        Self {
            sample_id,
            agree: false,
            bucket,
            isla_cause,
            dut_name: dut.name,
            dut_cause: dut.cause,
            ref_name: reference.name,
            ref_cause: reference.cause,
            isla_consistent_side: status,
            mismatch,
            evidence: Map::new(),
        }
    }
}
