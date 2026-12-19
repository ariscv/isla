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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RegBank {
    Gpr,
    Fpr,
    Vr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FuzzInsnClass {
    IntArith,
    IntShift,
    IntCompare,
    IntMul,
    IntDivRem,
    MemoryLoad,
    MemoryStore,
    Atomic,
    BranchJump,
    CsrSystem,
    Fence,
    FloatOp,
    FloatMem,
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedFuzzInsn {
    pub class: FuzzInsnClass,
    pub rs1: Option<String>,
    pub rs2: Option<String>,
    pub mem_width: Option<u64>,
    pub mem_imm: i64,
    pub is_word_op: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecodedSimInsn {
    pub raw: u32,
    pub opcode: u8,
    pub format_id: u8,
    pub format_field_mask: u8,
    pub category_id: u8,
    pub unit_id: u8,
    pub sub_op_id: u8,
    pub is_word_or_single: bool,
    pub is_cti: bool,
    pub rd: u8,
    pub rs1: u8,
    pub rs2: u8,
    pub funct3: u8,
    pub funct7: u8,
    pub imm20: u32,
}

/// 供通用 fuzz 引擎（Shadow / Prelude / 外部基线策略）按能力接口查询的 ISA 语义。
/// 通用层禁止直接假设具体架构寄存器名、指令格式或编码位布局。
pub trait FuzzIsa {
    fn classify_register(&self, _name: &str) -> Option<(RegBank, u8)> {
        None
    }

    fn zero_register_name(&self) -> Option<&'static str> {
        None
    }

    fn is_zero_register(&self, name: &str) -> bool {
        self.zero_register_name() == Some(name)
    }

    fn is_generically_mutable_register(&self, _name: &str) -> bool {
        false
    }

    fn outcome_ctor_can_retire(&self, _ctor: &str) -> bool {
        true
    }

    /// 返回 `(allow_compressed, allow_float, allow_vector)`。
    fn shadow_bank_enablement(&self, _sample: &Sample) -> (bool, bool, bool) {
        (true, false, false)
    }

    /// 返回 `(fallthrough, untaken_target, is_sync_trap)`。
    fn flush_slots_for_case(&self, case: &GeneratedCase) -> (bool, bool, bool) {
        let is_sync_trap = matches!(case.expected, ExpectedOutcome::SyncTrap { .. });
        (is_sync_trap, false, is_sync_trap)
    }

    fn encoding_word_to_le_bytes(&self, word: u64, width: u32) -> Option<Vec<u8>> {
        match width {
            16 => Some((word as u16).to_le_bytes().to_vec()),
            32 => Some((word as u32).to_le_bytes().to_vec()),
            _ => None,
        }
    }

    fn serialization_prelude_candidates(&self, _sample: &Sample) -> Vec<Vec<u8>> {
        Vec::new()
    }

    fn decode_drvfuzz_insn(&self, _sample: &Sample) -> DecodedFuzzInsn {
        DecodedFuzzInsn {
            class: FuzzInsnClass::Other,
            rs1: None,
            rs2: None,
            mem_width: None,
            mem_imm: 0,
            is_word_op: false,
        }
    }

    fn classify_raw_insn_bytes(&self, _bytes: &[u8]) -> FuzzInsnClass {
        FuzzInsnClass::Other
    }

    fn decode_simfuzz_word(&self, _word: u32) -> Option<DecodedSimInsn> {
        None
    }

    fn mutate_simfuzz_word(&self, word: u32, _rng_a: u64, _rng_b: u64, _rng_c: u64) -> u32 {
        word
    }
}

pub trait Isa: SampleCodec + FeedbackExtractor + FuzzIsa + Send + Sync {}
impl<T: SampleCodec + FeedbackExtractor + FuzzIsa + Send + Sync> Isa for T {}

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
