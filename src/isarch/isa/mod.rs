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

#[cfg(feature = "fuzz-drvfuzz")]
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

#[cfg(feature = "fuzz-drvfuzz")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedFuzzInsn {
    pub class: FuzzInsnClass,
    pub rs1: Option<String>,
    pub rs2: Option<String>,
    pub mem_width: Option<u64>,
    pub mem_imm: i64,
    pub is_word_op: bool,
}

#[cfg(feature = "fuzz-drvfuzz")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DrvFuzzMemoryProfile {
    pub ram_base: u64,
    pub default_anchor: u64,
    pub ram_edges: Vec<u64>,
    pub non_canonical_addrs: Vec<u64>,
}

#[cfg(feature = "fuzz-simfuzz")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimInsnField {
    pub value: u64,
    pub bits: u8,
    pub weight_milli: u16,
}

#[cfg(feature = "fuzz-simfuzz")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedSimInsn {
    pub raw: u64,
    pub opcode: u8,
    pub format_id: u8,
    pub format_field_mask: u8,
    pub category_id: u8,
    pub unit_id: u8,
    pub sub_op_id: u8,
    pub is_word_or_single: bool,
    pub is_cti: bool,
    pub fields: Vec<SimInsnField>,
}

/// 模型无关的内存布局约束，用于在路径适配与链式求解阶段约束活跃访存落点。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemoryLayoutConstraint {
    /// 允许提交访存（含 PTW）落入的多段 RAM 半开区间并集 [start, end)
    pub allowed_ram_ranges: Vec<(u64, u64)>,
    /// 只读代码/测试桩保护区间 [start, end)：允许读，严禁写（防自修改）
    pub read_only_ranges: Vec<(u64, u64)>,
    /// 彻底禁止读写访问的排除区间 [start, end)
    pub excluded_ranges: Vec<(u64, u64)>,
}

/// 回放和认证共享平台安装规则。槽内缺失字节与显式空初值的写入含义不同。
pub trait Installation {
    fn slot_bytes(&self) -> u64;
    fn fill_byte(&self) -> u8;
    fn initial_write_byte(&self, post_byte: u8) -> u8;
    fn slot_allowed(&self, address: u64, written: bool) -> bool;

    /// 仅扩展求解输入。样本仍保存实际访问足迹，未提供的槽或标签保持未知。
    fn installed_bytes(&self, sample: &Sample) -> BTreeMap<u64, u8> {
        let width = self.slot_bytes();
        assert!(width.is_power_of_two());
        let post: BTreeMap<_, _> = sample.post_memory.iter().map(|c| (c.address, c.value)).collect();
        let mut bytes = BTreeMap::new();
        for cell in &sample.pre_memory {
            let base = cell.address & !(width - 1);
            for offset in 0..width {
                bytes.entry(base + offset).or_insert_with(|| self.fill_byte());
            }
        }
        for cell in &sample.pre_memory {
            let initial = cell.value.or_else(|| {
                if !sample.checks.written_memory.contains(&cell.address) {
                    return None;
                }
                post.get(&cell.address).copied().flatten().map(|b| self.initial_write_byte(b))
            });
            if let Some(byte) = initial {
                bytes.insert(cell.address, byte);
            } else {
                bytes.remove(&cell.address);
            }
        }
        bytes
    }
    /// 包含可执行权限和载荷之后的测试桩空间。
    fn payload_allowed(&self, pc: u64, payload_len: u64) -> bool;
}

/// 供通用 fuzz 引擎（Shadow / Prelude / 外部基线策略）按能力接口查询的 ISA 语义。
/// 通用层禁止直接假设具体架构寄存器名、指令格式或编码位布局。
pub trait FuzzIsa {
    /// 独立认证只物化路径访问。保留已由输入明确给出的测试桩依赖，不能覆盖路径后态。
    fn restore_replay_inputs(&self, _: &Sample, _: &mut Sample) {}

    fn installation(&self) -> Option<&dyn Installation> {
        None
    }
    fn can_install_tags(&self) -> bool {
        false
    }
    fn can_observe_tags(&self) -> bool {
        false
    }

    fn layout_allowed(&self, sample: &Sample) -> bool {
        if (!sample.pre_tags.is_empty() && !self.can_install_tags())
            || (!sample.post_tags.is_empty() && !self.can_observe_tags())
        {
            return false;
        }
        let Some(platform) = self.installation() else {
            return true;
        };
        let Some(pc) = self.chain_start_pc(sample) else {
            return false;
        };
        let Some(bits) = sample.pre_registers.get("$encoding").and_then(|v| v["bits"].as_str()) else {
            return false;
        };
        let len = bits.len() / 8 + sample.shadow.iter().flat_map(|s| &s.chained_suffix).map(Vec::len).sum::<usize>();
        if !platform.payload_allowed(pc, len as u64) {
            return false;
        }
        let Some(end) = pc.checked_add(len as u64) else {
            return false;
        };
        let width = platform.slot_bytes();
        let allowed = |addr: u64, written| {
            let slot = addr & !(width - 1);
            (slot >= end || slot.checked_add(width).is_some_and(|limit| limit <= pc))
                && platform.slot_allowed(addr, written)
        };
        sample
            .pre_memory
            .iter()
            .chain(&sample.post_memory)
            .all(|c| allowed(c.address, sample.checks.written_memory.contains(&c.address)))
            && sample
                .pre_tags
                .keys()
                .chain(sample.post_tags.keys())
                .all(|&addr| allowed(addr, sample.pre_tags.get(&addr) != sample.post_tags.get(&addr)))
    }

    fn classify_register(&self, _name: &str) -> Option<(RegBank, u8)> {
        None
    }

    fn zero_register_name(&self) -> Option<&'static str> {
        None
    }

    fn is_zero_register(&self, name: &str) -> bool {
        self.zero_register_name() == Some(name)
    }

    /// 给定寄存器库、槽位编码位宽及已观测映射域，返回该槽位是否应补齐硬连线零寄存器映射。
    /// 压缩寄存器域（例如仅寻址子集寄存器的窄编码域）必须返回 `None`，避免将零编码误判为零寄存器。
    fn zero_register_encoding(
        &self,
        _bank: RegBank,
        _field_width: u32,
        _domain: &BTreeMap<String, String>,
    ) -> Option<(&'static str, String)> {
        None
    }

    /// 向量多寄存器分组上界（如 RVV LMUL 上界为 8；不支持分组的架构返回 1）。
    fn vector_register_group_max(&self) -> u8 {
        1
    }

    /// 判定寄存器名是否为架构程序计数器类控制寄存器（如 PC / nextPC）。
    fn is_program_counter_register(&self, _name: &str) -> bool {
        false
    }

    /// 判定给定编码位宽是否为当前架构合法的阴影指令编码宽度。具体 ISA 必须显式提供。
    fn is_valid_shadow_encoding_width(&self, _width: u32) -> bool {
        false
    }

    /// 判定给定编码位宽是否为当前架构的压缩指令宽度。
    fn is_compressed_encoding_width(&self, _width: u32) -> bool {
        false
    }

    /// 将小端指令机器码字节序列转为 `$encoding` 使用的 MSB-first 二进制位串。
    fn encoding_le_bytes_to_bitstring(&self, bytes: &[u8]) -> Option<String> {
        let width = u32::try_from(bytes.len().checked_mul(8)?).ok()?;
        if !self.is_valid_shadow_encoding_width(width) {
            return None;
        }
        let mut out = String::with_capacity(width as usize);
        for &byte in bytes.iter().rev() {
            use std::fmt::Write;
            let _ = write!(&mut out, "{byte:08b}");
        }
        Some(out)
    }

    fn is_generically_mutable_register(&self, _name: &str) -> bool {
        false
    }

    fn outcome_ctor_can_retire(&self, _ctor: &str) -> bool {
        true
    }

    /// 前向链式多指令序列所需的入口程序计数器寄存器对 `(pc_name, next_pc_name)`。
    fn chain_entry_registers(&self) -> Option<(&'static str, &'static str)> {
        None
    }

    /// 若样本可作为前向链式序列的起点，返回其入口 PC。
    fn chain_start_pc(&self, _sample: &Sample) -> Option<u64> {
        None
    }

    /// 校验链式后缀中的单条指令机器码是否合法且被当前样本/平台扩展允许。
    fn chain_encoding_allowed(&self, _sample: &Sample, _bytes: &[u8]) -> bool {
        false
    }

    /// 预检完整链式样本能否在当前回放平台安装。
    fn chain_installable(&self, _sample: &Sample) -> bool {
        false
    }

    /// 检查链式序列访存字节地址是否位于合法 RAM 且不覆盖载荷代码区与平台保留区。
    fn chain_memory_addr_allowed(&self, _sample: &Sample, addr: u64, payload_start: u64, payload_end: u64) -> bool {
        !(payload_start..payload_end).contains(&addr)
    }

    /// 返回平台通用内存布局约束（多段可写 RAM 并集、只读保护区与排除区），
    /// 供路径适配与链式求解直接约束访存落点。
    fn memory_layout_constraint(&self) -> Option<MemoryLayoutConstraint> {
        None
    }

    /// 返回 `(allow_compressed, allow_float, allow_vector)`。
    fn shadow_bank_enablement(&self, _sample: &Sample) -> (bool, bool, bool) {
        (true, false, false)
    }

    /// 复查死路径机器码的架构编码及当前样本、回放平台可用的扩展。
    fn shadow_encoding_allowed(&self, sample: &Sample, bytes: &[u8]) -> bool;

    /// 返回 `(fallthrough, untaken_target, is_sync_trap)`。
    fn flush_slots_for_case(&self, case: &GeneratedCase) -> (bool, bool, bool) {
        let is_sync_trap = matches!(case.expected, ExpectedOutcome::SyncTrap { .. });
        (is_sync_trap, false, is_sync_trap)
    }

    /// 将小端指令机器码字节序列解码为无符号编码字（与 `is_valid_shadow_encoding_width` 契约一致）。
    fn encoding_le_bytes_to_word(&self, bytes: &[u8]) -> Option<u64> {
        let width = u32::try_from(bytes.len().checked_mul(8)?).ok()?;
        if !self.is_valid_shadow_encoding_width(width) || width == 0 || width > 64 {
            return None;
        }
        let mut buf = [0u8; 8];
        buf[..bytes.len()].copy_from_slice(bytes);
        Some(u64::from_le_bytes(buf))
    }

    fn encoding_word_to_le_bytes(&self, word: u64, width: u32) -> Option<Vec<u8>> {
        if !self.is_valid_shadow_encoding_width(width) || width == 0 || width > 64 || width % 8 != 0 {
            return None;
        }
        Some(word.to_le_bytes()[..(width / 8) as usize].to_vec())
    }

    fn serialization_prelude_candidates(&self, _sample: &Sample) -> Vec<Vec<u8>> {
        Vec::new()
    }

    /// 返回对目标指令 `prestate` 无副作用、且不会触发异常的架构透明前导指令候选池（按与目标指令
    /// 语义相近度排序，可含序列化屏障、纯 `x0` 整数指令与无标志副作用的同类语义结构争用指令）；
    /// 当 `max_len == 0` 时返回空。默认退回序列化屏障候选。
    fn transparent_prelude_candidates(&self, sample: &Sample, max_len: usize) -> Vec<Vec<u8>> {
        if max_len == 0 {
            return Vec::new();
        }
        self.serialization_prelude_candidates(sample)
    }

    /// 在正式认证前校验样本携带的前导指令序列是否均为架构透明序列化屏障，并校验平台扩展与样本状态。
    fn validate_prelude(&self, _sample: &Sample, prelude: &[Vec<u8>]) -> Result<(), String> {
        if prelude.is_empty() {
            Ok(())
        } else {
            Err("当前架构未定义前导序列化屏障校验".into())
        }
    }

    #[cfg(feature = "fuzz-drvfuzz")]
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

    #[cfg(feature = "fuzz-drvfuzz")]
    fn classify_raw_insn_bytes(&self, _bytes: &[u8]) -> FuzzInsnClass {
        FuzzInsnClass::Other
    }

    #[cfg(feature = "fuzz-drvfuzz")]
    fn drvfuzz_memory_profile(&self, _sample: &Sample) -> DrvFuzzMemoryProfile {
        DrvFuzzMemoryProfile { ram_base: 0, default_anchor: 0, ram_edges: Vec::new(), non_canonical_addrs: Vec::new() }
    }

    #[cfg(feature = "fuzz-drvfuzz")]
    fn is_drvfuzz_memory_edge(&self, _addr: u64) -> bool {
        false
    }

    #[cfg(feature = "fuzz-drvfuzz")]
    fn is_drvfuzz_non_canonical_addr(&self, _sample: &Sample, _addr: u64) -> bool {
        false
    }

    #[cfg(feature = "fuzz-simfuzz")]
    fn simfuzz_insn_width_bits(&self) -> Option<u32> {
        None
    }

    #[cfg(feature = "fuzz-simfuzz")]
    fn decode_simfuzz_word(&self, _word: u64) -> Option<DecodedSimInsn> {
        None
    }

    #[cfg(feature = "fuzz-simfuzz")]
    fn mutate_simfuzz_word(&self, word: u64, _rng_a: u64, _rng_b: u64, _rng_c: u64) -> u64 {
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
    SyncTrap { cause: u64, tval: Option<u64>, source_privilege: Privilege, partial_checks: ExpectedStateChecks },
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
    pub chained_suffix: Vec<Vec<u8>>,
    pub prelude: Vec<Vec<u8>>,
    pub fallthrough_shadow: Vec<Vec<u8>>,
    pub target_shadow: Vec<Vec<u8>>,
    pub display_comment: String,
    pub expected: ExpectedOutcome,
    pub sys: IsaSystemState,
}

impl GeneratedCase {
    pub fn payload_bytes(&self) -> Vec<u8> {
        let mut out = self.instruction_bytes.clone();
        for insn in &self.chained_suffix {
            out.extend_from_slice(insn);
        }
        out
    }
    pub fn payload_len(&self) -> u64 {
        self.instruction_bytes.len() as u64 + self.chained_suffix.iter().map(|i| i.len() as u64).sum::<u64>()
    }
    pub fn all_instructions(&self) -> impl Iterator<Item = &[u8]> {
        std::iter::once(self.instruction_bytes.as_slice()).chain(self.chained_suffix.iter().map(Vec::as_slice))
    }
    pub fn instructions_with_pc(&self, start_pc: u64) -> impl Iterator<Item = (u64, &[u8])> {
        let mut pc = start_pc;
        self.all_instructions().map(move |bytes| {
            let current = pc;
            pc = pc.wrapping_add(bytes.len() as u64);
            (current, bytes)
        })
    }
    pub fn last_instruction_bytes(&self) -> &[u8] {
        self.chained_suffix.last().map(Vec::as_slice).unwrap_or(self.instruction_bytes.as_slice())
    }
    pub fn last_instruction_pc(&self, start_pc: u64) -> u64 {
        start_pc.wrapping_add(self.payload_len()).wrapping_sub(self.last_instruction_bytes().len() as u64)
    }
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

#[derive(Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash, Serialize, Deserialize)]
pub struct ContextBucketKey {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub entry_mode: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub privilege: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub outcome: Option<String>,
}

impl ContextBucketKey {
    pub fn is_empty(&self) -> bool {
        self.entry_mode.is_none() && self.privilege.is_none() && self.outcome.is_none()
    }

    pub fn priv_outcome_key(&self) -> Option<(&str, &str)> {
        Some((self.privilege.as_deref()?, self.outcome.as_deref()?))
    }
}

#[derive(Default)]
pub struct ValueCoverage {
    pub buckets: BTreeSet<String>,
    pub potential: usize,
    pub context: ContextBucketKey,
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
