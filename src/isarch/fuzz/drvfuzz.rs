//! DRVFuzz (USENIX'26) 策略模块（严格由 `--features fuzz-drvfuzz` 条件编译门控）。
//!
//! 忠实参考 DRVFuzz 真实源码（`sd_model.rs` / `data_sensitive.rs` / `transition_guidance.rs`），提供：
//! 1. `DrvFuzzMode`（`off` / `only` / `hybrid`）三模式开关；
//! 2. `apply_sdmodel_mutation`：基于指令类别的 SDModel 敏感数据与异常边界注入；
//! 3. `ExecutionState` / `StateTransition` / `TransitionTracker`：语义状态标注与相邻有序状态转换反馈。

use crate::isarch::isa::{FuzzInsnClass, Isa, RegBank};
use isla_lib::executor::samples::{ExpectedStateChecks, Sample, Terminal};
use rand::RngCore;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeSet, str::FromStr};

/// DRVFuzz 策略运行模式。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DrvFuzzMode {
    /// 完全关闭，行为与现有 IsArchFuzz-Full 100% 一致。
    #[default]
    Off,
    /// 纯 DRVFuzz 策略：跳过 Isla SMT 变异，使用 SDModel 敏感数据注入 + hardware_only 差分 + TransitionTracker 引导。
    Only,
    /// 协同模式：完整保留 Isla 语义感知 SMT 变异与全部反馈，叠加 SDModel 敏感操作数引导与 TransitionTracker 反馈。
    Hybrid,
}

impl DrvFuzzMode {
    pub fn is_enabled(self) -> bool {
        !matches!(self, Self::Off)
    }

    pub fn is_only(self) -> bool {
        matches!(self, Self::Only)
    }

    pub fn is_hybrid(self) -> bool {
        matches!(self, Self::Hybrid)
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Only => "only",
            Self::Hybrid => "hybrid",
        }
    }

    /// Combines native feedback novelty (`model_semantic` / `verilator_cov`) with DRVFuzz
    /// state-transition novelty according to the active mode:
    /// - `Off`: preserves native coverage untouched;
    /// - `Only`: isolates admission/credit strictly to DRVFuzz transition novelty (no `verilator_cov` leakage);
    /// - `Hybrid`: combines both native and DRVFuzz novelty.
    pub fn combine_novelty(self, native_coverage: usize, drv_novel: usize) -> usize {
        match self {
            Self::Off => native_coverage,
            Self::Only => drv_novel,
            Self::Hybrid => native_coverage + drv_novel,
        }
    }
}

impl FromStr for DrvFuzzMode {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "off" => Ok(Self::Off),
            "only" => Ok(Self::Only),
            "hybrid" => Ok(Self::Hybrid),
            other => Err(format!("--fuzz-drvfuzz-mode 必须为 off、only 或 hybrid，收到 {other:?}")),
        }
    }
}

/// DRVFuzz SDModel 整型边界位模式（与 `data_sensitive.rs::choose_integer_boundary_value` 对齐）。
pub const SD_INT_BOUNDARIES: &[u64] = &[
    0,
    1,
    u64::MAX,              // -1
    i64::MIN as u64,       // 0x8000_0000_0000_0000
    i64::MAX as u64,       // 0x7fff_ffff_ffff_ffff
    0x7fff_ffff,           // i32::MAX
    0xffff_ffff_8000_0000, // sign-extended i32::MIN
    0x5555_5555_5555_5555, // alternating 0101...
    0xaaaa_aaaa_aaaa_aaaa, // alternating 1010...
];

/// DRVFuzz SDModel 浮点边界位模式（含 f64 与 NaN-boxed f32：qNaN / sNaN / +Inf / -Inf / -0.0 / +0.0 / subnormal）。
pub const SD_FLOAT_BOUNDARIES: &[u64] = &[
    0x7ff8_0000_0000_0000, // f64 qNaN
    0x7ff0_0000_0000_0001, // f64 sNaN
    0x7ff0_0000_0000_0000, // f64 +Inf
    0xfff0_0000_0000_0000, // f64 -Inf
    0x8000_0000_0000_0000, // f64 -0.0
    0x0000_0000_0000_0000, // f64 +0.0
    0x0000_0000_0000_0001, // f64 min +subnormal
    0x8000_0000_0000_0001, // f64 min -subnormal
    0xffff_ffff_7fc0_0000, // NaN-boxed f32 qNaN
    0xffff_ffff_7f80_0001, // NaN-boxed f32 sNaN
    0xffff_ffff_7f80_0000, // NaN-boxed f32 +Inf
    0xffff_ffff_ff80_0000, // NaN-boxed f32 -Inf
    0xffff_ffff_8000_0000, // NaN-boxed f32 -0.0
    0xffff_ffff_0000_0001, // NaN-boxed f32 min +subnormal
];

/// DRVFuzz 访存未对齐偏移集合。
const SD_MISALIGNED_OFFSETS: &[u64] = &[1, 2, 3];

/// DRVFuzz 指令语义大类（复用 ISA 能力层 `FuzzInsnClass`）。
pub type InstructionClass = FuzzInsnClass;

fn class_as_str(class: InstructionClass) -> &'static str {
    match class {
        InstructionClass::MemoryLoad => "load",
        InstructionClass::MemoryStore => "store",
        InstructionClass::Atomic => "atomic",
        InstructionClass::IntMul => "mul",
        InstructionClass::IntDivRem => "div_rem",
        InstructionClass::IntArith => "int_arith",
        InstructionClass::IntShift => "int_shift",
        InstructionClass::IntCompare => "int_cmp",
        InstructionClass::BranchJump => "branch",
        InstructionClass::FloatOp => "fp_op",
        InstructionClass::FloatMem => "fp_mem",
        InstructionClass::CsrSystem => "csr_sys",
        InstructionClass::Fence => "fence",
        InstructionClass::Other => "other",
    }
}

fn class_is_memory(class: InstructionClass) -> bool {
    matches!(
        class,
        InstructionClass::MemoryLoad
            | InstructionClass::MemoryStore
            | InstructionClass::Atomic
            | InstructionClass::FloatMem
    )
}

fn class_is_float(class: InstructionClass) -> bool {
    matches!(class, InstructionClass::FloatOp | InstructionClass::FloatMem)
}

fn read_bitvec(val: &Value) -> Option<(u64, usize, bool)> {
    let (s, wrapped_struct) = if let Some(s) = val.get("bits").and_then(Value::as_str) {
        (s, false)
    } else if let Some(s) =
        val.get("struct").and_then(|st| st.get("bits")).and_then(|b| b.get("bits")).and_then(Value::as_str)
    {
        (s, true)
    } else {
        return None;
    };
    let width = s.len();
    if width == 0 || width > 64 || !s.bytes().all(|b| b == b'0' || b == b'1') {
        return None;
    }
    let v = u64::from_str_radix(s, 2).ok()?;
    Some((v, width, wrapped_struct))
}

fn write_bitvec(val: u64, width: usize, wrapped_struct: bool) -> Value {
    let mask = if width == 64 { u64::MAX } else { (1u64 << width) - 1 };
    let bits_str = format!("{:0width$b}", val & mask, width = width);
    if wrapped_struct {
        json!({"struct": {"bits": {"bits": bits_str}}})
    } else {
        json!({"bits": bits_str})
    }
}

fn set_reg_u64(sample: &mut Sample, name: &str, value: u64) -> bool {
    let Some((_orig, width, wrapped)) = sample.pre_registers.get(name).and_then(read_bitvec) else {
        return false;
    };
    sample.pre_registers.insert(name.to_owned(), write_bitvec(value, width, wrapped));
    true
}

fn mutable_gpr_names(sample: &Sample, isa: &dyn Isa) -> Vec<String> {
    let mut regs = sample
        .pre_registers
        .iter()
        .filter_map(|(k, v)| {
            if matches!(isa.classify_register(k), Some((RegBank::Gpr, _)))
                && !isa.is_zero_register(k)
                && read_bitvec(v).is_some()
            {
                Some(k.clone())
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    regs.sort();
    regs
}

fn mutable_fpr_names(sample: &Sample, isa: &dyn Isa) -> Vec<String> {
    let mut regs = sample
        .pre_registers
        .iter()
        .filter_map(|(k, v)| {
            if matches!(isa.classify_register(k), Some((RegBank::Fpr, _))) && read_bitvec(v).is_some() {
                Some(k.clone())
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    regs.sort();
    regs
}

fn pick_from<'a, T>(slice: &'a [T], rng: &mut impl RngCore) -> &'a T {
    &slice[(rng.next_u64() as usize) % slice.len()]
}

/// 依据 DRVFuzz SDModel 对 `Sample` 的具体寄存器值注入类别敏感边界与异常位模式。
///
/// 当 `switch_hardware_only == true`（`DrvFuzzMode::Only` 或 `Hybrid` 中的 SDModel 旁路）时，
/// 同步清理 `post_registers`/`checks`/`shadow` 并将结局切换为 `hardware_only`（DUT vs REF 差分）模式。
pub fn apply_sdmodel_mutation(
    sample: &mut Sample,
    isa: &dyn Isa,
    rng: &mut impl RngCore,
    switch_hardware_only: bool,
) -> Value {
    let decoded = isa.decode_drvfuzz_insn(sample);
    let gprs = mutable_gpr_names(sample, isa);
    let fprs = mutable_fpr_names(sample, isa);
    let mut ops = Vec::new();

    let pick_gpr = |preferred: Option<&str>, fallback: &[String], rng: &mut dyn RngCore| -> Option<String> {
        if let Some(name) = preferred {
            if fallback.iter().any(|r| r == name) {
                return Some(name.to_owned());
            }
        }
        if !fallback.is_empty() {
            Some(fallback[(rng.next_u64() as usize) % fallback.len()].clone())
        } else {
            None
        }
    };

    match decoded.class {
        InstructionClass::IntDivRem => {
            let rs1_name = pick_gpr(decoded.rs1.as_deref(), &gprs, rng);
            let rs2_name = pick_gpr(decoded.rs2.as_deref(), &gprs, rng);
            match rng.next_u64() % 3 {
                0 => {
                    // 除零角例：rs2 = 0
                    if let Some(rs2) = rs2_name {
                        if set_reg_u64(sample, &rs2, 0) {
                            ops.push(json!({"sd_op": "div_by_zero", "reg": rs2, "value": 0u64}));
                        }
                    }
                    if let Some(rs1) = rs1_name {
                        let val = *pick_from(SD_INT_BOUNDARIES, rng);
                        if set_reg_u64(sample, &rs1, val) {
                            ops.push(json!({"sd_op": "div_dividend_boundary", "reg": rs1, "value": val}));
                        }
                    }
                }
                1 => {
                    // 有符号除法溢出角例：rs1 = i64::MIN (或 i32::MIN 符号扩展), rs2 = -1
                    let min_val = if decoded.is_word_op { 0xffff_ffff_8000_0000 } else { i64::MIN as u64 };
                    if let Some(rs1) = rs1_name {
                        if set_reg_u64(sample, &rs1, min_val) {
                            ops.push(json!({"sd_op": "signed_div_overflow_lhs", "reg": rs1, "value": min_val}));
                        }
                    }
                    if let Some(rs2) = rs2_name {
                        if set_reg_u64(sample, &rs2, u64::MAX) {
                            ops.push(json!({"sd_op": "signed_div_overflow_rhs", "reg": rs2, "value": u64::MAX}));
                        }
                    }
                }
                _ => {
                    for reg in [rs1_name, rs2_name].into_iter().flatten() {
                        let val = *pick_from(SD_INT_BOUNDARIES, rng);
                        if set_reg_u64(sample, &reg, val) {
                            ops.push(json!({"sd_op": "int_boundary", "reg": reg, "value": val}));
                        }
                    }
                }
            }
        }
        InstructionClass::IntMul => {
            let rs1_name = pick_gpr(decoded.rs1.as_deref(), &gprs, rng);
            let rs2_name = pick_gpr(decoded.rs2.as_deref(), &gprs, rng);
            for reg in [rs1_name, rs2_name].into_iter().flatten() {
                let val = *pick_from(SD_INT_BOUNDARIES, rng);
                if set_reg_u64(sample, &reg, val) {
                    ops.push(json!({"sd_op": "mul_boundary", "reg": reg, "value": val}));
                }
            }
        }
        InstructionClass::MemoryLoad | InstructionClass::MemoryStore | InstructionClass::Atomic => {
            let mem_profile = isa.drvfuzz_memory_profile(sample);
            if let Some(base_reg) = pick_gpr(decoded.rs1.as_deref(), &gprs, rng) {
                let cur = sample.pre_registers.get(&base_reg).and_then(read_bitvec).map(|(v, _, _)| v);
                let (addr, op_name) = match rng.next_u64() % 3 {
                    0 => {
                        let offset = *pick_from(SD_MISALIGNED_OFFSETS, rng);
                        let anchor =
                            cur.filter(|&v| v >= mem_profile.ram_base).unwrap_or(mem_profile.default_anchor) & !0x7u64;
                        let target_base = anchor.wrapping_add(offset).wrapping_sub(decoded.mem_imm as u64);
                        (target_base, "mem_misaligned")
                    }
                    1 if !mem_profile.ram_edges.is_empty() => {
                        let edge = *pick_from(&mem_profile.ram_edges, rng);
                        (edge.wrapping_sub(decoded.mem_imm as u64), "mem_ram_edge")
                    }
                    _ if !mem_profile.non_canonical_addrs.is_empty() => {
                        let hi = *pick_from(&mem_profile.non_canonical_addrs, rng);
                        (hi.wrapping_sub(decoded.mem_imm as u64), "mem_non_canonical")
                    }
                    _ => {
                        let offset = *pick_from(SD_MISALIGNED_OFFSETS, rng);
                        let target_base =
                            mem_profile.default_anchor.wrapping_add(offset).wrapping_sub(decoded.mem_imm as u64);
                        (target_base, "mem_misaligned")
                    }
                };
                if set_reg_u64(sample, &base_reg, addr) {
                    ops.push(json!({"sd_op": op_name, "reg": base_reg, "value": addr}));
                }
            }
            if matches!(decoded.class, InstructionClass::MemoryStore | InstructionClass::Atomic) {
                if let Some(data_reg) = pick_gpr(decoded.rs2.as_deref(), &gprs, rng) {
                    let val = *pick_from(SD_INT_BOUNDARIES, rng);
                    if set_reg_u64(sample, &data_reg, val) {
                        ops.push(json!({"sd_op": "store_data_boundary", "reg": data_reg, "value": val}));
                    }
                }
            }
        }
        InstructionClass::FloatOp | InstructionClass::FloatMem => {
            if decoded.class == InstructionClass::FloatMem {
                let mem_profile = isa.drvfuzz_memory_profile(sample);
                if let Some(base_reg) = pick_gpr(decoded.rs1.as_deref(), &gprs, rng) {
                    let offset = *pick_from(SD_MISALIGNED_OFFSETS, rng);
                    let addr = mem_profile.default_anchor.wrapping_add(offset).wrapping_sub(decoded.mem_imm as u64);
                    if set_reg_u64(sample, &base_reg, addr) {
                        ops.push(json!({"sd_op": "fp_mem_misaligned", "reg": base_reg, "value": addr}));
                    }
                }
            }
            let mut targets = Vec::new();
            for cand in [decoded.rs1.as_deref(), decoded.rs2.as_deref()].into_iter().flatten() {
                if matches!(isa.classify_register(cand), Some((RegBank::Fpr, _))) && !targets.iter().any(|r| r == cand)
                {
                    targets.push(cand.to_owned());
                }
            }
            if targets.is_empty() && !fprs.is_empty() {
                targets.push(pick_from(&fprs, rng).clone());
            }
            for freg in targets {
                let bits = *pick_from(SD_FLOAT_BOUNDARIES, rng);
                if set_reg_u64(sample, &freg, bits) {
                    ops.push(json!({"sd_op": "fp_boundary", "reg": freg, "value": bits}));
                }
            }
        }
        InstructionClass::IntShift => {
            if let Some(rs1) = pick_gpr(decoded.rs1.as_deref(), &gprs, rng) {
                let val = *pick_from(SD_INT_BOUNDARIES, rng);
                if set_reg_u64(sample, &rs1, val) {
                    ops.push(json!({"sd_op": "shift_lhs_boundary", "reg": rs1, "value": val}));
                }
            }
            if let Some(rs2) = decoded.rs2.as_deref() {
                const SHIFT_CORNERS: &[u64] = &[0, 1, 31, 32, 63, 64, u64::MAX];
                let shamt = *pick_from(SHIFT_CORNERS, rng);
                if set_reg_u64(sample, rs2, shamt) {
                    ops.push(json!({"sd_op": "shift_amt_corner", "reg": rs2, "value": shamt}));
                }
            }
        }
        InstructionClass::BranchJump => {
            let rs1_name = pick_gpr(decoded.rs1.as_deref(), &gprs, rng);
            let rs2_name = decoded.rs2.clone();
            if let (Some(r1), Some(r2)) = (&rs1_name, &rs2_name) {
                if rng.next_u64() % 2 == 0 {
                    let val = *pick_from(SD_INT_BOUNDARIES, rng);
                    if set_reg_u64(sample, r1, val) {
                        ops.push(json!({"sd_op": "branch_eq_lhs", "reg": r1, "value": val}));
                    }
                    if set_reg_u64(sample, r2, val) {
                        ops.push(json!({"sd_op": "branch_eq_rhs", "reg": r2, "value": val}));
                    }
                } else {
                    let v1 = *pick_from(SD_INT_BOUNDARIES, rng);
                    let v2 = *pick_from(SD_INT_BOUNDARIES, rng);
                    if set_reg_u64(sample, r1, v1) {
                        ops.push(json!({"sd_op": "branch_boundary_lhs", "reg": r1, "value": v1}));
                    }
                    if set_reg_u64(sample, r2, v2) {
                        ops.push(json!({"sd_op": "branch_boundary_rhs", "reg": r2, "value": v2}));
                    }
                }
            } else if let Some(r1) = rs1_name {
                let val = *pick_from(SD_INT_BOUNDARIES, rng);
                if set_reg_u64(sample, &r1, val) {
                    ops.push(json!({"sd_op": "jump_target_boundary", "reg": r1, "value": val}));
                }
            }
        }
        _ => {
            let mut targets = Vec::new();
            if let Some(r1) = decoded.rs1.clone() {
                targets.push(r1);
            }
            if let Some(r2) = decoded.rs2.clone() {
                if !targets.contains(&r2) {
                    targets.push(r2);
                }
            }
            if targets.is_empty() && !gprs.is_empty() {
                let count = 1 + ((rng.next_u64() as usize) % 2);
                for _ in 0..count {
                    targets.push(pick_from(&gprs, rng).clone());
                }
            }
            for reg in targets {
                let val = *pick_from(SD_INT_BOUNDARIES, rng);
                if set_reg_u64(sample, &reg, val) {
                    ops.push(json!({"sd_op": "int_boundary", "reg": reg, "value": val}));
                }
            }
        }
    }

    if ops.is_empty() && !gprs.is_empty() {
        let reg = pick_from(&gprs, rng).clone();
        let val = *pick_from(SD_INT_BOUNDARIES, rng);
        if set_reg_u64(sample, &reg, val) {
            ops.push(json!({"sd_op": "fallback_int_boundary", "reg": reg, "value": val}));
        }
    }

    if switch_hardware_only {
        sample.sample_id = 0;
        sample.shadow = None;
        sample.terminal = Terminal::SailException { throw_location: "hardware_only".to_owned() };
        sample.result = Value::Null;
        sample.ret_val.clear();
        sample.checks = ExpectedStateChecks::default();
        sample.post_registers.clear();
        for cell in &mut sample.post_memory {
            if cell.value.is_none() {
                cell.value = Some(0);
            }
        }
    }

    Value::Array(ops)
}

/// 单条指令的 SDModel 语义执行状态（对齐 DRVFuzz `sd_model::ExecutionState`）。
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ExecutionState {
    pub opcode_class: String,
    pub predicates: BTreeSet<String>,
}

/// 相邻有序状态转换边（对齐 DRVFuzz `sd_model::StateTransition`）。
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct StateTransition {
    pub from: ExecutionState,
    pub to: ExecutionState,
}

fn label_integer_boundary(predicates: &mut BTreeSet<String>, value: u64) {
    if value == 0 {
        predicates.insert("boundary_value:int-zero".to_owned());
    }
    if value == 1 {
        predicates.insert("boundary_value:int-one".to_owned());
    }
    if value == u64::MAX {
        predicates.insert("boundary_value:int-minus-one".to_owned());
    }
    if value == i64::MIN as u64 {
        predicates.insert("boundary_value:int-signed-min".to_owned());
    }
    if value == i64::MAX as u64 {
        predicates.insert("boundary_value:int-signed-max".to_owned());
    }
    if value == 0x7fff_ffff || value == 0xffff_ffff_8000_0000 {
        predicates.insert("boundary_value:int-word-boundary".to_owned());
    }
    if value == 0x5555_5555_5555_5555
        || value == 0xaaaa_aaaa_aaaa_aaaa
        || value.count_ones() == 1
        || (!value).count_ones() == 1
    {
        predicates.insert("boundary_value:int-bitmask".to_owned());
    }
}

fn label_float_boundary(predicates: &mut BTreeSet<String>, bits: u64) {
    // 检查 NaN-boxed f32（高 32 位全 1）或标准 f64
    if (bits >> 32) == 0xffff_ffff {
        let f32_bits = bits as u32;
        let exp = (f32_bits >> 23) & 0xff;
        let frac = f32_bits & 0x7f_ffff;
        if (f32_bits & 0x7fff_ffff) == 0 {
            predicates.insert("boundary_value:fp-zero".to_owned());
        } else if exp == 0xff && frac == 0 {
            predicates.insert("boundary_value:fp-infinity".to_owned());
        } else if exp == 0xff {
            if (frac & (1 << 22)) != 0 {
                predicates.insert("boundary_value:fp-qnan".to_owned());
            } else {
                predicates.insert("boundary_value:fp-snan".to_owned());
            }
        } else if exp == 0 && frac != 0 {
            predicates.insert("boundary_value:fp-subnormal".to_owned());
        }
        return;
    }

    let exp = (bits >> 52) & 0x7ff;
    let frac = bits & 0x000f_ffff_ffff_ffff;
    if (bits & 0x7fff_ffff_ffff_ffff) == 0 {
        predicates.insert("boundary_value:fp-zero".to_owned());
    } else if exp == 0x7ff && frac == 0 {
        predicates.insert("boundary_value:fp-infinity".to_owned());
    } else if exp == 0x7ff {
        if (frac & (1 << 51)) != 0 {
            predicates.insert("boundary_value:fp-qnan".to_owned());
        } else {
            predicates.insert("boundary_value:fp-snan".to_owned());
        }
    } else if exp == 0 && frac != 0 {
        predicates.insert("boundary_value:fp-subnormal".to_owned());
    }
}

/// 为单个 `Sample` 的主指令构造 `ExecutionState` 语义标注。
pub fn label_sample_state(sample: &Sample, isa: &dyn Isa) -> ExecutionState {
    let decoded = isa.decode_drvfuzz_insn(sample);
    let mut predicates = BTreeSet::new();

    let read_reg = |reg: Option<&str>| -> Option<u64> {
        let name = reg?;
        sample.pre_registers.get(name).and_then(read_bitvec).map(|(v, _, _)| v)
    };

    // 1. 整型源寄存器边界标注
    let mut checked_int = false;
    for r in [decoded.rs1.as_deref(), decoded.rs2.as_deref()] {
        if r.is_some_and(|n| matches!(isa.classify_register(n), Some((RegBank::Gpr, _)))) {
            if let Some(val) = read_reg(r) {
                label_integer_boundary(&mut predicates, val);
                checked_int = true;
            }
        }
    }
    if !checked_int && !class_is_float(decoded.class) {
        for (k, v) in &sample.pre_registers {
            if matches!(isa.classify_register(k), Some((RegBank::Gpr, _))) && !isa.is_zero_register(k) {
                if let Some((val, _, _)) = read_bitvec(v) {
                    if val != 0 {
                        label_integer_boundary(&mut predicates, val);
                    }
                }
            }
        }
    }

    // 2. 乘除异常触发标注
    if decoded.class == InstructionClass::IntDivRem {
        if let Some(rs2_val) = read_reg(decoded.rs2.as_deref()) {
            if rs2_val == 0 {
                predicates.insert("exception_trigger:divide-by-zero".to_owned());
            }
            if let Some(rs1_val) = read_reg(decoded.rs1.as_deref()) {
                let is_min = rs1_val == i64::MIN as u64 || rs1_val == 0xffff_ffff_8000_0000;
                if is_min && rs2_val == u64::MAX {
                    predicates.insert("exception_trigger:signed-div-overflow".to_owned());
                }
            }
        }
    }

    // 3. 访存边界与未对齐异常标注
    if class_is_memory(decoded.class) {
        if let Some(base_val) = read_reg(decoded.rs1.as_deref()) {
            let eff = base_val.wrapping_add(decoded.mem_imm as u64);
            if let Some(width) = decoded.mem_width {
                if width > 1 && eff % width != 0 {
                    predicates.insert("exception_trigger:misaligned-memory".to_owned());
                }
            }
            if isa.is_drvfuzz_memory_edge(eff) {
                predicates.insert("boundary_value:memory-edge".to_owned());
            }
            if isa.is_drvfuzz_non_canonical_addr(sample, eff) {
                predicates.insert("exception_trigger:non-canonical-addr".to_owned());
            }
        }
    }

    // 4. 浮点操作数边界标注
    if class_is_float(decoded.class) {
        for r in [decoded.rs1.as_deref(), decoded.rs2.as_deref()] {
            if r.is_some_and(|n| matches!(isa.classify_register(n), Some((RegBank::Fpr, _)))) {
                if let Some(bits) = read_reg(r) {
                    label_float_boundary(&mut predicates, bits);
                }
            }
        }
    }

    // 5. 特权/CSR/屏障/陷阱标注
    match decoded.class {
        InstructionClass::CsrSystem => {
            predicates.insert("exception_trigger:system-or-privileged".to_owned());
        }
        InstructionClass::Fence => {
            predicates.insert("exception_trigger:ordering-cache-or-privileged".to_owned());
        }
        _ => {}
    }
    if sample.result.get("ctor").and_then(Value::as_str).is_some_and(|c| !isa.outcome_ctor_can_retire(c)) {
        predicates.insert("exception_trigger:trap".to_owned());
    }

    let opcode_class = if decoded.class == InstructionClass::Other && !sample.clause_id.is_empty() {
        sample.clause_id.trim_start_matches('z').to_ascii_lowercase()
    } else {
        class_as_str(decoded.class).to_owned()
    };

    ExecutionState { opcode_class, predicates }
}

fn label_raw_insn_bytes(bytes: &[u8], tag: &str, isa: &dyn Isa) -> ExecutionState {
    let class = isa.classify_raw_insn_bytes(bytes);
    let mut predicates = BTreeSet::new();
    predicates.insert(format!("sequence:{tag}"));
    ExecutionState { opcode_class: class_as_str(class).to_owned(), predicates }
}

/// 提取 `Sample`（含 prelude / shadow 序列或父种子）的有序 `ExecutionState` 序列。
pub fn label_sample_sequence(sample: &Sample, parent: Option<&Sample>, isa: &dyn Isa) -> Vec<ExecutionState> {
    let main_state = label_sample_state(sample, isa);
    if let Some(spec) = &sample.shadow {
        let mut states = Vec::with_capacity(
            spec.prelude.len() + 1 + spec.chained_suffix.len() + spec.fallthrough.len() + spec.untaken_target.len(),
        );
        for bytes in &spec.prelude {
            states.push(label_raw_insn_bytes(bytes, "prelude", isa));
        }
        states.push(main_state);
        for bytes in &spec.chained_suffix {
            states.push(label_raw_insn_bytes(bytes, "chained", isa));
        }
        for bytes in &spec.fallthrough {
            states.push(label_raw_insn_bytes(bytes, "fallthrough", isa));
        }
        for bytes in &spec.untaken_target {
            states.push(label_raw_insn_bytes(bytes, "untaken_target", isa));
        }
        if states.len() >= 2 {
            return states;
        }
        // shadow 字段存在但无额外指令时，回退至父->子边
        if let Some(parent_sample) = parent {
            return vec![label_sample_state(parent_sample, isa), states.pop().unwrap()];
        }
        return states;
    }

    if let Some(parent_sample) = parent {
        vec![label_sample_state(parent_sample, isa), main_state]
    } else {
        vec![main_state]
    }
}

/// 判断状态转换是否有效计入反馈（对齐 DRVFuzz `sd_model::counted_transition`）。
pub fn counted_transition(transition: &StateTransition) -> bool {
    if transition.from.opcode_class == "nop" || transition.to.opcode_class == "nop" {
        return false;
    }
    !transition.from.predicates.is_empty() || !transition.to.predicates.is_empty()
}

/// 全局相邻状态转换去重追踪器（对齐 DRVFuzz `transition_guidance::GuidanceState`）。
#[derive(Debug, Default)]
pub struct TransitionTracker {
    visited: BTreeSet<StateTransition>,
    total_observed: usize,
    last_state: Option<ExecutionState>,
}

impl TransitionTracker {
    pub fn new() -> Self {
        Self::default()
    }

    /// 对有序状态序列用 `windows(2)` 提取全部相邻有序转换边，返回本次新增的唯一边数。
    pub fn record_states(&mut self, states: &[ExecutionState]) -> usize {
        let mut new_transitions = 0usize;
        if states.len() >= 2 {
            for window in states.windows(2) {
                let edge = StateTransition { from: window[0].clone(), to: window[1].clone() };
                if counted_transition(&edge) {
                    self.total_observed += 1;
                    if self.visited.insert(edge) {
                        new_transitions += 1;
                    }
                }
            }
        } else if let Some(single) = states.first() {
            if let Some(prev) = &self.last_state {
                let edge = StateTransition { from: prev.clone(), to: single.clone() };
                if counted_transition(&edge) {
                    self.total_observed += 1;
                    if self.visited.insert(edge) {
                        new_transitions += 1;
                    }
                }
            }
        }
        if let Some(last) = states.last() {
            self.last_state = Some(last.clone());
        }
        new_transitions
    }

    /// 标注 `Sample`（及其 shadow 序列或父种子）并记录新增的唯一状态转换边数。
    #[allow(dead_code)]
    pub fn record_sample(&mut self, sample: &Sample, parent: Option<&Sample>, isa: &dyn Isa) -> usize {
        let states = label_sample_sequence(sample, parent, isa);
        self.record_states(&states)
    }

    pub fn unique_transitions(&self) -> usize {
        self.visited.len()
    }

    pub fn total_observed(&self) -> usize {
        self.total_observed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    fn sample_with_insn(clause_id: &str, encoding: u32) -> Sample {
        let mut s = Sample {
            terminal: Default::default(),
            schema_version: 1,
            sample_id: 1,
            mode: "fuzz".into(),
            path_signature: 0,
            clause_id: clause_id.into(),
            class_id: Some(0),
            truncated: false,
            pre_registers: Default::default(),
            post_registers: Default::default(),
            checks: Default::default(),
            isa_state: Default::default(),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: Vec::new(),
            post_memory: Vec::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: "Retire_Success(())".into(),
            shadow: None,
        };
        s.pre_registers.insert("$encoding".into(), write_bitvec(encoding as u64, 32, false));
        s.pre_registers.insert("x1".into(), write_bitvec(0x8000_1000, 64, false));
        s.pre_registers.insert("x2".into(), write_bitvec(0x1234, 64, false));
        s.pre_registers.insert("f1".into(), write_bitvec(0x3ff0_0000_0000_0000, 64, false));
        s.pre_registers.insert("f2".into(), write_bitvec(0x4000_0000_0000_0000, 64, false));
        s
    }

    #[test]
    fn sdmodel_mutation_injects_div_and_memory_boundaries() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        // div x3, x1, x2: funct7=0x01, rs2=2, rs1=1, funct3=4, rd=3, opcode=0x33
        let div_enc: u32 = (0x01 << 25) | (2 << 20) | (1 << 15) | (4 << 12) | (3 << 7) | 0x33;
        let mut rng = ChaCha8Rng::seed_from_u64(7);
        let mut saw_div_zero_or_overflow = false;
        for _ in 0..16 {
            let mut s = sample_with_insn("zDIV", div_enc);
            s.shadow = Some(isla_lib::executor::samples::ShadowSpec {
                chained_suffix: vec![0x33u32.to_le_bytes().to_vec(); 2],
                ..Default::default()
            });
            let ops = apply_sdmodel_mutation(&mut s, &isa, &mut rng, true);
            assert_eq!(s.shadow, None);
            assert!(
                matches!(s.terminal, Terminal::SailException { ref throw_location } if throw_location == "hardware_only")
            );
            assert!(ops.as_array().is_some_and(|a| !a.is_empty()));
            let state = label_sample_state(&s, &isa);
            assert_eq!(state.opcode_class, "div_rem");
            if state.predicates.contains("exception_trigger:divide-by-zero")
                || state.predicates.contains("exception_trigger:signed-div-overflow")
            {
                saw_div_zero_or_overflow = true;
            }
        }
        assert!(saw_div_zero_or_overflow, "SDModel 应注入除零或有符号溢出角例");

        // ld x3, 0(x1): imm=0, rs1=1, funct3=3, rd=3, opcode=0x03
        let ld_enc: u32 = (1 << 15) | (3 << 12) | (3 << 7) | 0x03;
        let mut saw_mem_corner = false;
        for _ in 0..16 {
            let mut s = sample_with_insn("zLOAD", ld_enc);
            let _ = apply_sdmodel_mutation(&mut s, &isa, &mut rng, false);
            let state = label_sample_state(&s, &isa);
            assert_eq!(state.opcode_class, "load");
            if state.predicates.contains("exception_trigger:misaligned-memory")
                || state.predicates.contains("boundary_value:memory-edge")
                || state.predicates.contains("exception_trigger:non-canonical-addr")
            {
                saw_mem_corner = true;
            }
        }
        assert!(saw_mem_corner, "SDModel 应注入未对齐、RAM 边界或高位非规范访存地址");
        assert_eq!(
            crate::isarch::isa::riscv::fuzz_support::classify_riscv_clause("zC_JALR"),
            FuzzInsnClass::BranchJump
        );
    }

    #[test]
    fn transition_tracker_deduplicates_ordered_edges() {
        let mut tracker = TransitionTracker::new();
        let state_a = ExecutionState {
            opcode_class: "div_rem".into(),
            predicates: ["exception_trigger:divide-by-zero".to_owned()].into_iter().collect(),
        };
        let state_b = ExecutionState {
            opcode_class: "load".into(),
            predicates: ["exception_trigger:misaligned-memory".to_owned()].into_iter().collect(),
        };

        // A -> B 为新边
        assert_eq!(tracker.record_states(&[state_a.clone(), state_b.clone()]), 1);
        // 重复 A -> B 去重为 0
        assert_eq!(tracker.record_states(&[state_a.clone(), state_b.clone()]), 0);
        // 反向 B -> A 为不同有序边，计数为 1
        assert_eq!(tracker.record_states(&[state_b.clone(), state_a.clone()]), 1);
        assert_eq!(tracker.unique_transitions(), 2);
        assert_eq!(tracker.total_observed(), 3);
    }

    #[test]
    fn drvfuzz_mode_parses_cli_values() {
        assert_eq!("off".parse::<DrvFuzzMode>().unwrap(), DrvFuzzMode::Off);
        assert_eq!("only".parse::<DrvFuzzMode>().unwrap(), DrvFuzzMode::Only);
        assert_eq!("hybrid".parse::<DrvFuzzMode>().unwrap(), DrvFuzzMode::Hybrid);
        assert_eq!("HYBRID".parse::<DrvFuzzMode>().unwrap(), DrvFuzzMode::Hybrid);
        assert!("invalid".parse::<DrvFuzzMode>().is_err());
        assert!(!DrvFuzzMode::Off.is_enabled());
        assert!(DrvFuzzMode::Only.is_only());
        assert!(DrvFuzzMode::Hybrid.is_hybrid());
    }

    #[test]
    fn drvfuzz_only_isolates_novelty_from_native_coverage() {
        // Off preserves native coverage without DRVFuzz transitions
        assert_eq!(DrvFuzzMode::Off.combine_novelty(5, 3), 5);
        // Only isolates admission/credit strictly to DRVFuzz transitions (no verilator_cov leakage)
        assert_eq!(DrvFuzzMode::Only.combine_novelty(5, 0), 0);
        assert_eq!(DrvFuzzMode::Only.combine_novelty(5, 2), 2);
        // Hybrid combines native and DRVFuzz novelty
        assert_eq!(DrvFuzzMode::Hybrid.combine_novelty(5, 2), 7);
    }
}
