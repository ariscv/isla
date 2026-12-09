//! 符号执行目标与平台执行器共用的指令集语义。
pub mod riscv;

use isla_lib::executor::samples::Sample;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub trait SampleCodec {
    fn lower(&self, sample: &Sample) -> Result<LoweredCase, LowerError>;
    fn expected_cause(&self, result: &Value) -> Option<u64>;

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

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MemoryWrite {
    pub address: u64,
    pub value: u64,
    pub expected_value: u64,
}

#[derive(Debug, Serialize)]
pub struct ExpectedOutcome {
    pub cause: u64,
    pub tval: u64,
    pub rd: Option<u64>,
}

#[derive(Debug)]
pub enum IsaSystemState {
    Riscv(riscv::RiscvSystemState),
}

#[derive(Debug)]
pub struct LoweredCase {
    pub registers: RegInit,
    pub memory_writes: Vec<MemoryWrite>,
    pub instruction_bytes: Vec<u8>,
    /// Sail 未返回可用结果时为 None；硬件执行器只比较 DUT 与参考模型。
    pub isla_cause: Option<u64>,
    pub expected: ExpectedOutcome,
    pub sys: IsaSystemState,
}

impl LoweredCase {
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

#[derive(Debug)]
pub enum LowerError {
    OutsideCommonRam(u64),
    Invalid(String),
}

impl std::fmt::Display for LowerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::OutsideCommonRam(address) => write!(f, "访存地址 {address:#x} 不在两侧共同 RAM 区域"),
            Self::Invalid(message) => f.write_str(message),
        }
    }
}

impl From<String> for LowerError {
    fn from(message: String) -> Self {
        Self::Invalid(message)
    }
}

impl From<&str> for LowerError {
    fn from(message: &str) -> Self {
        Self::Invalid(message.into())
    }
}
