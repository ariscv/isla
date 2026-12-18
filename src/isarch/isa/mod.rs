//! 符号执行目标与平台执行器共用的指令集语义。
pub mod riscv;

use isla_lib::executor::samples::{ExpectedStateChecks, Sample};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub trait SampleCodec {
    fn generate_case(&self, sample: &Sample) -> Result<GeneratedCase, CaseGenerationError>;
    fn expected_outcome(&self, sample: &Sample) -> Result<ExpectedOutcome, CaseGenerationError>;

    fn replay_fill_words(&self) -> &[u64];
    fn align_replay_registers(
        &self,
        pre_registers: &mut BTreeMap<String, serde_json::Value>,
        isa_state: &mut BTreeMap<String, String>,
        parent: &Sample,
    ) -> bool;
    fn replay_patch_counter(&self) -> &'static str;

    fn corpus_fixed_lists(&self) -> &[&str] {
        &[]
    }

    fn corpus_ignored_registers(&self) -> &[&str] {
        &[]
    }
}

pub trait FeedbackExtractor {
    fn extract_coverage(&self, sample: &Sample) -> ValueCoverage;
}

pub trait Isa: SampleCodec + FeedbackExtractor + Send + Sync {}
impl<T: SampleCodec + FeedbackExtractor + Send + Sync> Isa for T {}

pub type RegInit = BTreeMap<String, u64>;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MemoryWrite {
    pub address: u64,
    pub value: u64,
    pub expected_value: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Privilege {
    User,
    Supervisor,
    Machine,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ExpectedOutcome {
    Retired { next_pc: u64, post_privilege: Privilege, checks: ExpectedStateChecks },
    SyncTrap { cause: u64, tval: Option<u64>, partial_checks: ExpectedStateChecks },
    WaitForEvent,
    UnmodeledSailException { location: String },
}

impl ExpectedOutcome {
    pub fn trap_cause(&self) -> Option<u64> {
        match self {
            Self::SyncTrap { cause, .. } => Some(*cause),
            _ => None,
        }
    }

    pub(crate) fn checks(&self) -> Option<&ExpectedStateChecks> {
        match self {
            Self::Retired { checks, .. } | Self::SyncTrap { partial_checks: checks, .. } => Some(checks),
            _ => None,
        }
    }
}

#[derive(Debug)]
pub enum IsaSystemState {
    Riscv(riscv::RiscvSystemState),
}

#[derive(Debug)]
pub struct GeneratedCase {
    pub memory_writes: Vec<MemoryWrite>,
    pub instruction_bytes: Vec<u8>,
    pub prelude: Vec<Vec<u8>>,
    pub fallthrough_shadow: Vec<Vec<u8>>,
    pub target_shadow: Vec<Vec<u8>>,
    pub display_comment: String,
    pub expected: ExpectedOutcome,
    pub sys: IsaSystemState,
}

impl GeneratedCase {
    pub fn prelude_bytes(&self) -> Vec<u8> {
        self.prelude.iter().flat_map(|insn| insn.iter().copied()).collect()
    }
    pub fn fallthrough_shadow_bytes(&self) -> Vec<u8> {
        self.fallthrough_shadow.iter().flat_map(|insn| insn.iter().copied()).collect()
    }
    #[cfg(test)]
    pub(crate) fn riscv_mut(&mut self) -> &mut riscv::RiscvSystemState {
        let IsaSystemState::Riscv(state) = &mut self.sys;
        state
    }

    pub fn riscv(&self) -> &riscv::RiscvSystemState {
        let IsaSystemState::Riscv(state) = &self.sys;
        state
    }
}

#[derive(Default)]
pub struct ValueCoverage {
    pub buckets: BTreeSet<String>,
    pub potential: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum CaseGenerationError {
    OutsideCommonRam(u64),
    UnobservableState(String),
    UnloadableReservation,
    UnplaceableBranchTarget(u64),
    Invalid(String),
}

impl std::fmt::Display for CaseGenerationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::OutsideCommonRam(address) => write!(f, "访存地址 {address:#x} 不在两侧共同 RAM 区域"),
            Self::UnobservableState(resource) => write!(f, "无法无损观测状态 {resource}"),
            Self::UnloadableReservation => f.write_str("无法装入 SC 所需的保留集"),
            Self::UnplaceableBranchTarget(address) => write!(f, "无法在跳转目标 {address:#x} 放置取证指令"),
            Self::Invalid(message) => f.write_str(message),
        }
    }
}

impl From<String> for CaseGenerationError {
    fn from(message: String) -> Self {
        Self::Invalid(message)
    }
}

impl From<&str> for CaseGenerationError {
    fn from(message: &str) -> Self {
        Self::Invalid(message.into())
    }
}
