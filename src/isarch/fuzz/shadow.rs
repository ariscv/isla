//! 基于 Sail/Isla 原生 `$instruction` 符号操作数识别的投机冲刷阴影依赖图合成。
//! 不做任何机器码 5-bit 手工位域替换；所有阴影指令均经 `ResidentPath` 的 Sail `encdec` 约束物化。
//! 所有具体 ISA 寄存器域、退休判定、编码合法性与冲刷槽位均通过 `Isa` trait 查询，保持模型无关。
mod chain;
use super::FlushSlots;
pub use crate::isarch::isa::RegBank;
use crate::isarch::{isa::Isa, resident::ResidentPath};
#[cfg(test)]
pub(super) use chain::prove_chain;
#[cfg(test)]
pub(super) use chain::prove_chain_with_context;
pub(super) use chain::prove_chain_with_steps_and_context;
pub(in crate::isarch::fuzz) use chain::{
    adaptive_prefix_chain_percent, can_extend_chain, can_prepend_anchor, choose_chain_is_prepend,
    execute_prepend_attempts, should_downgrade_prepend_to_fast, thread_cpu_time, try_prepend_with_fallback,
};
pub use chain::{ChainMetrics, ChainQuery};
use isla_lib::{
    bitvector::{b64::B64, BV},
    executor::samples::{Sample, SamplePath, ShadowSpec, Terminal},
    ir::{BitsSegment, Name, SharedState, Val},
    primop_util::smt_value,
    smt::{
        smtlib::{Def, Exp, Ty},
        Checkpoint, Context, Event, ManagedContext, Model, SmtResult, Solver, Sym,
    },
    source_loc::SourceLoc,
    zencode,
};
use rand::{seq::SliceRandom, RngCore};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    sync::Mutex,
    time::{Duration, Instant},
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FieldStep {
    Ctor(String),
    Struct(String),
    Seq(usize),
}

/// 从 `ResidentPath` 符号数据流原生提取的单个 `$instruction` 寄存器操作数槽位。
#[derive(Clone, Debug)]
pub struct OperandRole {
    pub field_path: Vec<FieldStep>,
    pub sym: Sym,
    pub width: u32,
    pub bank: RegBank,
    /// 架构寄存器名 -> MSB 优先位串（如 `"000"`、`"11111"`）。
    pub domain: BTreeMap<String, String>,
    /// MSB 优先位串 -> 架构寄存器名。
    pub reverse_domain: BTreeMap<String, String>,
}

/// 子句/路径级的原生寄存器读写签名。
#[derive(Clone, Debug)]
pub struct ClauseIoSignature {
    pub path_index: usize,
    pub clause_id: String,
    pub ctor_name: Option<String>,
    pub path_signature: u64,
    pub encoding_bits: Option<u32>,
    pub is_normal_terminal: bool,
    pub can_retire: bool,
    pub has_memory: bool,
    pub is_control_flow: bool,
    pub has_system_effects: bool,
    pub uses_float: bool,
    pub uses_vector: bool,
    pub srcs: Vec<OperandRole>,
    pub dsts: Vec<OperandRole>,
    pub implicit_srcs: BTreeSet<String>,
    pub implicit_dsts: BTreeSet<String>,
    pub imm_leaves: Vec<(Sym, u32)>,
    pub all_inst_leaves: Vec<(Vec<FieldStep>, Sym, Ty)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SemanticClusterKey {
    pub primary_dst_bank: Option<RegBank>,
    pub has_memory: bool,
    pub is_control_flow: bool,
}

impl ClauseIoSignature {
    fn cluster_key(&self, isa: &dyn Isa) -> SemanticClusterKey {
        SemanticClusterKey {
            primary_dst_bank: self
                .dsts
                .first()
                .map(|role| role.bank)
                .or_else(|| self.implicit_dsts.iter().find_map(|reg| isa.classify_register(reg).map(|(bank, _)| bank))),
            has_memory: self.has_memory,
            is_control_flow: self.is_control_flow,
        }
    }

    fn has_mem_or_control(&self) -> bool {
        self.has_memory || self.is_control_flow || self.has_system_effects
    }

    /// 模型无关的多指令堆叠求解开销分档：0=Fast（纯计算/无访存/无系统副作用），
    /// 1=Medium（控制流或只读访存），2=Slow（访存写如 STORE/AMO 或系统副作用）。
    fn solve_cost_tier(&self, has_mem_write: bool) -> u8 {
        if has_mem_write || self.has_system_effects {
            2
        } else if self.has_memory || self.is_control_flow {
            1
        } else {
            0
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum WindowStrategy {
    SameClusterBurst,
    CrossClusterMix,
}

/// 只登记成功具体化且通过当前样本校验的节点。独立节点锁定的簇不约束数据冒险。
struct Window {
    strategy: WindowStrategy,
    main: Option<SemanticClusterKey>,
    burst: Option<SemanticClusterKey>,
    paths: Vec<usize>,
    clusters: Vec<SemanticClusterKey>,
    roles: Vec<&'static str>,
}

impl Window {
    fn new(strategy: WindowStrategy, main: Option<SemanticClusterKey>) -> Self {
        Self { strategy, main, burst: None, paths: vec![], clusters: vec![], roles: vec![] }
    }

    fn stats(&self, inherited: usize, full_window_len: usize) -> Value {
        let clusters = self.clusters.iter().collect::<BTreeSet<_>>();
        let banks = clusters.iter().filter_map(|key| key.primary_dst_bank).collect::<BTreeSet<_>>();
        serde_json::json!({
            "strategy": self.strategy,
            "inherited_nodes": inherited,
            "added_nodes": self.paths.len(),
            "full_window_nodes": full_window_len,
            "roles": self.roles,
            "clusters": clusters.len(),
            "banks": banks.len(),
        })
    }
}

/// 多指令堆叠（前缀倒接 / 后缀前向链）降级到快指令（Fast/Medium）前的默认线程 CPU 时间预算（毫秒，5 秒）。
/// 独立于 `smt_timeout`；线程实际消耗的 CPU 时间达到该值后，后续重试只挑 Fast/Medium 子句。
pub const DEFAULT_CHAIN_FAST_FALLBACK_CPU_MS: u64 = 5000;

/// 阴影前导间距与依赖链长度的可配置自动生长参数，避免写死固定拍数窗口。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShadowGrowthConfig {
    pub initial_max_len: usize,
    pub max_len: usize,
    pub initial_max_prefix: usize,
    pub max_prefix: usize,
    pub initial_chain_len: usize,
    pub max_chain_len: usize,
    /// 前缀链占比（0..=100，默认 70，即 70% 拼在目标指令前、30% 拼在后；TOML 超过 100 时截断为 100）。
    pub prefix_chain_percent: u64,
    /// 多指令堆叠降级到 Fast/Medium 快指令前的线程 CPU 时间预算（毫秒，默认 5000ms）：
    /// `0` 表示禁用自动降级；`>0` 表示线程实际 CPU 时间达到该值后只挑 Fast/Medium 子句。
    pub chain_fast_fallback_cpu_ms: u64,
    pub allow_incremental_grow: bool,
}

impl Default for ShadowGrowthConfig {
    fn default() -> Self {
        Self {
            initial_max_len: 6,
            max_len: 24,
            initial_max_prefix: 4,
            max_prefix: 16,
            initial_chain_len: 2,
            max_chain_len: 6,
            prefix_chain_percent: chain::DEFAULT_PREFIX_CHAIN_PERCENT,
            chain_fast_fallback_cpu_ms: DEFAULT_CHAIN_FAST_FALLBACK_CPU_MS,
            allow_incremental_grow: true,
        }
    }
}

impl ShadowGrowthConfig {
    /// 冻结当前配置初值并关闭增量生长（用于 `--fuzz-no-auto-grow` 消融）。
    pub fn frozen_initial(self) -> Self {
        Self {
            initial_max_len: self.initial_max_len,
            max_len: self.initial_max_len,
            initial_max_prefix: self.initial_max_prefix,
            max_prefix: self.initial_max_prefix,
            initial_chain_len: self.initial_chain_len,
            max_chain_len: self.initial_chain_len,
            prefix_chain_percent: self.prefix_chain_percent,
            chain_fast_fallback_cpu_ms: self.chain_fast_fallback_cpu_ms,
            allow_incremental_grow: false,
        }
    }

    pub fn from_harness(harness: &toml::Value) -> Self {
        let mut cfg = Self::default();
        let Some(table) = harness.get("shadow").and_then(toml::Value::as_table) else {
            return cfg;
        };
        if let Some(v) = table.get("initial_max_len").and_then(toml::Value::as_integer) {
            cfg.initial_max_len = usize::try_from(v).unwrap_or(cfg.initial_max_len).max(2);
        }
        if let Some(v) = table.get("max_len").and_then(toml::Value::as_integer) {
            cfg.max_len = usize::try_from(v).unwrap_or(cfg.max_len).max(cfg.initial_max_len);
        }
        if let Some(v) = table.get("initial_max_prefix").and_then(toml::Value::as_integer) {
            cfg.initial_max_prefix = usize::try_from(v).unwrap_or(cfg.initial_max_prefix);
        }
        if let Some(v) = table.get("max_prefix").and_then(toml::Value::as_integer) {
            cfg.max_prefix = usize::try_from(v).unwrap_or(cfg.max_prefix).max(cfg.initial_max_prefix);
        }
        if let Some(v) = table.get("initial_chain_len").and_then(toml::Value::as_integer) {
            cfg.initial_chain_len = usize::try_from(v).expect("链式序列初始长度不能为负").clamp(2, 6);
        }
        if let Some(v) = table.get("max_chain_len").and_then(toml::Value::as_integer) {
            cfg.max_chain_len = usize::try_from(v).expect("链式序列上限不能为负").clamp(cfg.initial_chain_len, 6);
        }
        if let Some(v) = table.get("prefix_chain_percent").and_then(toml::Value::as_integer) {
            cfg.prefix_chain_percent = u64::try_from(v).expect("前缀链占比不能为负").min(100);
        }
        if let Some(v) = table.get("chain_fast_fallback_cpu_ms").and_then(toml::Value::as_integer) {
            cfg.chain_fast_fallback_cpu_ms = u64::try_from(v).expect("快指令降级 CPU 预算不能为负");
        }
        cfg
    }

    /// 解析独立于 `smt_timeout` 的线程 CPU 降级阈值；`0` 表示禁用自动降级。
    pub fn effective_chain_fast_fallback_cpu(self) -> Option<Duration> {
        (self.chain_fast_fallback_cpu_ms > 0).then(|| Duration::from_millis(self.chain_fast_fallback_cpu_ms))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum HazardTopology {
    LinearRaw,
    DiamondRaw,
    PreservedWaw,
    WarAndControl,
}

impl HazardTopology {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::LinearRaw => "linear_raw",
            Self::DiamondRaw => "diamond_raw",
            Self::PreservedWaw => "preserved_waw",
            Self::WarAndControl => "war_and_control",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WindowLengthPlan {
    prefix_spacing: usize,
    target_len: usize,
}

/// 原生与随机消融共享窗口长度和前缀间距分布；消融模式只取消寄存器依赖绑定。
fn plan_window_length(
    rng: &mut (impl RngCore + ?Sized),
    max_len: usize,
    max_prefix: usize,
    cross_cluster: bool,
) -> WindowLengthPlan {
    let prefix_spacing = (rng.next_u64() as usize % (max_prefix + 1)).min(max_len - 2);
    let prefix_spacing = if cross_cluster && max_prefix > 0 { prefix_spacing.max(1) } else { prefix_spacing };
    let remaining = max_len.saturating_sub(prefix_spacing).max(2);
    let depth_span = remaining.min(6).saturating_sub(1).max(1);
    let body_len = 2 + ((rng.next_u64() as usize) % depth_span);
    WindowLengthPlan { prefix_spacing, target_len: (prefix_spacing + body_len).min(max_len).max(2) }
}

fn extract_json_node<'a>(root: &'a Value, path: &[FieldStep]) -> Option<&'a Value> {
    let mut current = root;
    for step in path {
        match step {
            FieldStep::Ctor(name) => {
                if current.get("ctor")?.as_str()? != name {
                    return None;
                }
                current = current.get("value")?;
            }
            FieldStep::Struct(field) => {
                current = current.get("struct")?.get(field)?;
            }
            FieldStep::Seq(index) => {
                let seq = current.get("vector").or_else(|| current.get("list"))?.as_array()?;
                current = seq.get(*index)?;
            }
        }
    }
    Some(current)
}

fn set_json_bits(root: &mut Value, path: &[FieldStep], new_bits: &str) -> bool {
    let mut current = root;
    for step in path {
        match step {
            FieldStep::Ctor(name) => {
                if current.get("ctor").and_then(Value::as_str) != Some(name.as_str()) {
                    return false;
                }
                let Some(next) = current.get_mut("value") else { return false };
                current = next;
            }
            FieldStep::Struct(field) => {
                let Some(next) = current.get_mut("struct").and_then(|s| s.get_mut(field)) else { return false };
                current = next;
            }
            FieldStep::Seq(index) => {
                let key = if current.get("vector").is_some() { "vector" } else { "list" };
                let Some(seq) = current.get_mut(key).and_then(Value::as_array_mut) else {
                    return false;
                };
                let Some(next) = seq.get_mut(*index) else { return false };
                current = next;
            }
        }
    }
    if let Some(obj) = current.as_object_mut() {
        obj.insert("bits".into(), Value::String(new_bits.to_owned()));
        true
    } else {
        false
    }
}

pub fn extract_json_bits<'a>(root: &'a Value, path: &[FieldStep]) -> Option<&'a str> {
    extract_json_node(root, path)?.get("bits")?.as_str()
}

fn parse_msb_bits(bits: &str) -> u64 {
    assert!(!bits.is_empty() && bits.len() <= 64);
    bits.bytes().fold(0u64, |acc, b| (acc << 1) | u64::from(b == b'1'))
}

#[derive(Clone, Debug)]
struct InstructionLeaf {
    field_path: Vec<FieldStep>,
    sym: Sym,
    width: u32,
}

fn collect_instruction_leaves<B: BV>(
    val: &Val<B>,
    types: &HashMap<Sym, Ty>,
    decode_name: &impl Fn(Name) -> String,
    prefix: &mut Vec<FieldStep>,
    reg_leaves: &mut Vec<InstructionLeaf>,
    imm_leaves: &mut Vec<(Sym, u32)>,
    all_leaves: &mut Vec<(Vec<FieldStep>, Sym, Ty)>,
) {
    match val {
        Val::Symbolic(sym) => {
            if let Some(ty) = types.get(sym) {
                all_leaves.push((prefix.clone(), *sym, ty.clone()));
                if let Ty::BitVec(width) = ty {
                    // 不按具体架构位宽猜测角色；将可枚举的小位宽叶子（1..=6 位）作为候选，
                    // 最终必须由 IR 读写数据流证明为寄存器槽位，未证实者绝不当作寄存器。
                    if (1..=6).contains(width) {
                        reg_leaves.push(InstructionLeaf { field_path: prefix.clone(), sym: *sym, width: *width });
                    }
                    if (4..=32).contains(width) {
                        imm_leaves.push((*sym, *width));
                    }
                }
            }
        }
        Val::Ctor(name, inner) => {
            prefix.push(FieldStep::Ctor(decode_name(*name)));
            collect_instruction_leaves(inner, types, decode_name, prefix, reg_leaves, imm_leaves, all_leaves);
            prefix.pop();
        }
        Val::Struct(fields) => {
            let mut sorted: Vec<_> = fields.iter().collect();
            sorted.sort_by_key(|(name, _)| **name);
            for (name, field) in sorted {
                prefix.push(FieldStep::Struct(decode_name(*name)));
                collect_instruction_leaves(field, types, decode_name, prefix, reg_leaves, imm_leaves, all_leaves);
                prefix.pop();
            }
        }
        Val::Vector(items) | Val::List(items) => {
            for (index, item) in items.iter().enumerate() {
                prefix.push(FieldStep::Seq(index));
                collect_instruction_leaves(item, types, decode_name, prefix, reg_leaves, imm_leaves, all_leaves);
                prefix.pop();
            }
        }
        _ => (),
    }
}

fn top_ctor_name<B: BV>(val: &Val<B>, decode_name: &impl Fn(Name) -> String) -> Option<String> {
    match val {
        Val::Ctor(name, _) => Some(decode_name(*name)),
        _ => None,
    }
}

fn val_can_retire<B: BV>(val: &Val<B>, decode_name: &impl Fn(Name) -> String, isa: &dyn Isa) -> bool {
    let mut pending = vec![val];
    while let Some(value) = pending.pop() {
        match value {
            Val::Guarded(_, pair) => pending.extend([&pair.1, &pair.0]),
            Val::Ctor(name, _) if !isa.outcome_ctor_can_retire(&decode_name(*name)) => (),
            Val::SymbolicCtor(_, choices)
                if !choices.keys().any(|name| isa.outcome_ctor_can_retire(&decode_name(*name))) =>
            {
                ()
            }
            _ => return true,
        }
    }
    false
}

fn encoding_bit_width<B: BV>(val: Option<&Val<B>>, types: &HashMap<Sym, Ty>) -> Option<u32> {
    match val? {
        Val::Bits(b) => Some(b.len()),
        Val::Symbolic(s) => match types.get(s) {
            Some(Ty::BitVec(w)) => Some(*w),
            _ => None,
        },
        Val::MixedBits(segs) => {
            let mut sum = 0u32;
            for seg in segs {
                match seg {
                    BitsSegment::Concrete(b) => sum += b.len(),
                    BitsSegment::Symbolic(s) => match types.get(s) {
                        Some(Ty::BitVec(w)) => sum += *w,
                        _ => return None,
                    },
                }
            }
            Some(sum)
        }
        Val::Guarded(_, pair) => {
            let left = encoding_bit_width(Some(&pair.0), types);
            let right = encoding_bit_width(Some(&pair.1), types);
            if left == right {
                left
            } else {
                left.or(right)
            }
        }
        _ => None,
    }
}

fn exp_all_vars_in(exp: &Exp<Sym>, allowed: &HashSet<Sym>) -> bool {
    let mut all_ok = true;
    for sub in exp.subexpressions() {
        if let Exp::Var(s) = sub {
            if !allowed.contains(s) {
                all_ok = false;
                break;
            }
        }
    }
    all_ok
}

fn exp_mentions(exp: &Exp<Sym>, targets: &HashSet<Sym>) -> bool {
    let mut found = false;
    for sub in exp.subexpressions() {
        if let Exp::Var(s) = sub {
            if targets.contains(s) {
                found = true;
                break;
            }
        }
    }
    found
}

fn const_bits_vec(exp: &Exp<Sym>) -> Option<Vec<bool>> {
    match exp {
        Exp::Bits64(bv) => Some(bv.to_vec()),
        Exp::Bits(bits) => Some(bits.clone()),
        _ => None,
    }
}

fn const_bits_u128(exp: &Exp<Sym>) -> Option<(u128, u32)> {
    match exp {
        Exp::Bits64(bv) => Some((u128::from(bv.lower_u64()), bv.len())),
        Exp::Bits(bits) if !bits.is_empty() && bits.len() <= 128 => {
            let mut val = 0u128;
            for (i, &bit) in bits.iter().enumerate() {
                if bit {
                    val |= 1u128 << i;
                }
            }
            Some((val, bits.len() as u32))
        }
        _ => None,
    }
}

fn u128_to_exp(val: u128, width: u32) -> Exp<Sym> {
    let mask = if width >= 128 { u128::MAX } else { (1u128 << width) - 1 };
    let masked = val & mask;
    if width <= 64 {
        Exp::Bits64(B64::new(masked as u64, width))
    } else {
        let mut bits = Vec::with_capacity(width as usize);
        for i in 0..width {
            bits.push(((masked >> i) & 1) != 0);
        }
        Exp::Bits(bits)
    }
}

fn sign_extend_u128(val: u128, width: u32) -> i128 {
    assert!(width > 0 && width <= 128);
    let shift = 128 - width;
    ((val << shift) as i128) >> shift
}

/// 在 `Exp::eval()` 基础上补齐 128-bit 位向量算术（如 Sail `%i` 寄存器索引运算）与具体常量间的关系运算折叠。
fn fold_comparisons(mut exp: Exp<Sym>) -> Exp<Sym> {
    exp = exp.eval();
    exp.modify(&mut |node| {
        use Exp::*;
        let is_neq = matches!(node, Neq(..));
        let cmp_op = match node {
            Bvult(..) => Some(0u8),
            Bvule(..) => Some(1),
            Bvugt(..) => Some(2),
            Bvuge(..) => Some(3),
            Bvslt(..) => Some(4),
            Bvsle(..) => Some(5),
            Bvsgt(..) => Some(6),
            Bvsge(..) => Some(7),
            _ => None,
        };
        let folded = match node {
            Bvneg(a) => const_bits_u128(a).map(|(x, w)| u128_to_exp(x.wrapping_neg(), w)),
            Bvadd(a, b) => match (const_bits_u128(a), const_bits_u128(b)) {
                (Some((x, wx)), Some((y, wy))) if wx == wy => Some(u128_to_exp(x.wrapping_add(y), wx)),
                _ => None,
            },
            Bvsub(a, b) => match (const_bits_u128(a), const_bits_u128(b)) {
                (Some((x, wx)), Some((y, wy))) if wx == wy => Some(u128_to_exp(x.wrapping_sub(y), wx)),
                _ => None,
            },
            Bvand(a, b) => match (const_bits_u128(a), const_bits_u128(b)) {
                (Some((x, wx)), Some((y, wy))) if wx == wy => Some(u128_to_exp(x & y, wx)),
                _ => None,
            },
            Bvor(a, b) => match (const_bits_u128(a), const_bits_u128(b)) {
                (Some((x, wx)), Some((y, wy))) if wx == wy => Some(u128_to_exp(x | y, wx)),
                _ => None,
            },
            Bvxor(a, b) => match (const_bits_u128(a), const_bits_u128(b)) {
                (Some((x, wx)), Some((y, wy))) if wx == wy => Some(u128_to_exp(x ^ y, wx)),
                _ => None,
            },
            Bvlshr(a, b) => match (const_bits_u128(a), const_bits_u128(b)) {
                (Some((x, wx)), Some((y, wy))) if wx == wy => {
                    let v = if y >= u128::from(wx) { 0 } else { x >> (y as u32) };
                    Some(u128_to_exp(v, wx))
                }
                _ => None,
            },
            Bvshl(a, b) => match (const_bits_u128(a), const_bits_u128(b)) {
                (Some((x, wx)), Some((y, wy))) if wx == wy => {
                    let v = if y >= u128::from(wx) { 0 } else { x << (y as u32) };
                    Some(u128_to_exp(v, wx))
                }
                _ => None,
            },
            Eq(a, b) | Neq(a, b) => {
                let eq = match (a.as_ref(), b.as_ref()) {
                    (Bits64(x), Bits64(y)) => Some(x == y),
                    (Bool(x), Bool(y)) => Some(x == y),
                    (Enum(x), Enum(y)) => Some(x == y),
                    _ => match (const_bits_vec(a), const_bits_vec(b)) {
                        (Some(x), Some(y)) => Some(x == y),
                        _ => None,
                    },
                };
                eq.map(|e| Bool(e ^ is_neq))
            }
            Bvult(a, b)
            | Bvule(a, b)
            | Bvugt(a, b)
            | Bvuge(a, b)
            | Bvslt(a, b)
            | Bvsle(a, b)
            | Bvsgt(a, b)
            | Bvsge(a, b) => match (const_bits_u128(a), const_bits_u128(b)) {
                (Some((xu, wx)), Some((yu, wy))) if wx == wy && wx > 0 => {
                    let xs = sign_extend_u128(xu, wx);
                    let ys = sign_extend_u128(yu, wy);
                    Some(Bool(match cmp_op.unwrap() {
                        0 => xu < yu,
                        1 => xu <= yu,
                        2 => xu > yu,
                        3 => xu >= yu,
                        4 => xs < ys,
                        5 => xs <= ys,
                        6 => xs > ys,
                        _ => xs >= ys,
                    }))
                }
                _ => None,
            },
            And(a, b) => match (a.as_ref(), b.as_ref()) {
                (Bool(false), _) | (_, Bool(false)) => Some(Bool(false)),
                (Bool(true), _) => Some(b.as_ref().clone()),
                (_, Bool(true)) => Some(a.as_ref().clone()),
                _ => None,
            },
            Or(a, b) => match (a.as_ref(), b.as_ref()) {
                (Bool(true), _) | (_, Bool(true)) => Some(Bool(true)),
                (Bool(false), _) => Some(b.as_ref().clone()),
                (_, Bool(false)) => Some(a.as_ref().clone()),
                _ => None,
            },
            Not(a) => match a.as_ref() {
                Bool(v) => Some(Bool(!v)),
                _ => None,
            },
            Ite(c, yes, no) => match c.as_ref() {
                Bool(true) => Some(yes.as_ref().clone()),
                Bool(false) => Some(no.as_ref().clone()),
                _ if yes == no => Some(yes.as_ref().clone()),
                _ => None,
            },
            _ => None,
        };
        if let Some(replacement) = folded {
            *node = replacement;
        }
    });
    exp.eval()
}

fn substitute_and_fold(exp: &Exp<Sym>, subst: &HashMap<Sym, Exp<Sym>>) -> Exp<Sym> {
    if subst.is_empty() {
        return exp.clone();
    }
    let mut cloned = exp.clone();
    let mut touched = false;
    cloned.modify(&mut |node| {
        if let Exp::Var(sym) = node {
            if let Some(val) = subst.get(sym) {
                *node = val.clone();
                touched = true;
            }
        }
    });
    if touched {
        fold_comparisons(cloned)
    } else {
        cloned
    }
}

fn is_atomic_exp(exp: &Exp<Sym>) -> bool {
    matches!(exp, Exp::Bool(_) | Exp::Bits64(_) | Exp::Bits(_) | Exp::Enum(_) | Exp::Var(_))
}

#[derive(Clone, Default)]
struct SmallBitSet {
    words: Vec<u64>,
}

impl SmallBitSet {
    fn new(bits: usize) -> Self {
        Self { words: vec![0; bits.div_ceil(64)] }
    }

    fn set(&mut self, bit: usize) {
        let word = bit / 64;
        if word >= self.words.len() {
            self.words.resize(word + 1, 0);
        }
        self.words[word] |= 1u64 << (bit % 64);
    }

    fn contains(&self, bit: usize) -> bool {
        let word = bit / 64;
        word < self.words.len() && (self.words[word] & (1u64 << (bit % 64))) != 0
    }

    fn union_with(&mut self, other: &Self) {
        if other.words.len() > self.words.len() {
            self.words.resize(other.words.len(), 0);
        }
        for (dst, &src) in self.words.iter_mut().zip(&other.words) {
            *dst |= src;
        }
    }

    fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    fn single_bit(&self) -> Option<usize> {
        let mut found = None;
        for (word_idx, &word) in self.words.iter().enumerate() {
            if word == 0 {
                continue;
            }
            if found.is_some() || word.count_ones() != 1 {
                return None;
            }
            found = Some(word_idx * 64 + word.trailing_zeros() as usize);
        }
        found
    }

    fn iter_ones(&self) -> impl Iterator<Item = usize> + '_ {
        self.words.iter().enumerate().flat_map(|(word_idx, &word)| {
            let mut rem = word;
            std::iter::from_fn(move || {
                if rem == 0 {
                    None
                } else {
                    let tz = rem.trailing_zeros() as usize;
                    rem &= rem - 1;
                    Some(word_idx * 64 + tz)
                }
            })
        })
    }
}

#[derive(Clone, Default)]
struct LeafDep {
    leaves: SmallBitSet,
    has_other: bool,
}

impl LeafDep {
    fn union_with(&mut self, other: &Self) {
        self.leaves.union_with(&other.leaves);
        self.has_other |= other.has_other;
    }
}

fn collect_direct_vars(exp: &Exp<Sym>) -> Vec<Sym> {
    let mut vars = Vec::new();
    for sub in exp.subexpressions() {
        if let Exp::Var(s) = sub {
            if !vars.contains(s) {
                vars.push(*s);
            }
        }
    }
    vars
}

/// 仅对引用了已绑定符号的依赖定义做稀疏增量折叠，跳过未受影响的庞大下游子图。
fn build_leaf_subst_sparse(
    bindings: &HashMap<Sym, B64>,
    dependent_defs: &[(Sym, Exp<Sym>, Vec<Sym>)],
) -> HashMap<Sym, Exp<Sym>> {
    let mut subst: HashMap<Sym, Exp<Sym>> = bindings.iter().map(|(&sym, &bv)| (sym, Exp::Bits64(bv))).collect();
    for (sym, def_exp, direct_vars) in dependent_defs {
        if !direct_vars.iter().any(|v| subst.contains_key(v)) {
            continue;
        }
        let evaluated = substitute_and_fold(def_exp, &subst);
        if is_atomic_exp(&evaluated) {
            subst.insert(*sym, evaluated);
        }
    }
    subst
}

fn collect_val_regs_under<B: BV>(
    val: &Val<B>,
    subst: &HashMap<Sym, Exp<Sym>>,
    add_exp: &impl Fn(&Exp<Sym>, &mut SmallBitSet),
    add_sym: &impl Fn(Sym, &mut SmallBitSet),
    out: &mut SmallBitSet,
) {
    match val {
        Val::Symbolic(sym) => {
            if let Some(exp) = subst.get(sym) {
                add_exp(exp, out);
            } else {
                add_sym(*sym, out);
            }
        }
        Val::MixedBits(segments) => {
            for seg in segments {
                if let BitsSegment::Symbolic(sym) = seg {
                    if let Some(exp) = subst.get(sym) {
                        add_exp(exp, out);
                    } else {
                        add_sym(*sym, out);
                    }
                }
            }
        }
        Val::SymBits { data, len, .. } => {
            for sym in [data, len] {
                if let Some(exp) = subst.get(sym) {
                    add_exp(exp, out);
                } else {
                    add_sym(*sym, out);
                }
            }
        }
        Val::Guarded(guard, pair) => {
            let guard_exp = subst.get(guard).cloned().unwrap_or(Exp::Var(*guard));
            match guard_exp {
                Exp::Bool(true) => collect_val_regs_under(&pair.0, subst, add_exp, add_sym, out),
                Exp::Bool(false) => collect_val_regs_under(&pair.1, subst, add_exp, add_sym, out),
                other => {
                    add_exp(&other, out);
                    collect_val_regs_under(&pair.0, subst, add_exp, add_sym, out);
                    collect_val_regs_under(&pair.1, subst, add_exp, add_sym, out);
                }
            }
        }
        Val::SymbolicCtor(tag, choices) => {
            let tag_exp = subst.get(tag).cloned().unwrap_or(Exp::Var(*tag));
            if let Exp::Enum(member) = tag_exp {
                for (ctor, payload) in choices {
                    if ctor.to_smt::<Sym>() == Exp::Enum(member) {
                        collect_val_regs_under(payload, subst, add_exp, add_sym, out);
                    }
                }
            } else {
                add_exp(&tag_exp, out);
                for (_, payload) in choices {
                    collect_val_regs_under(payload, subst, add_exp, add_sym, out);
                }
            }
        }
        Val::Struct(fields) => {
            for value in fields.values() {
                collect_val_regs_under(value, subst, add_exp, add_sym, out);
            }
        }
        Val::Ctor(_, inner) => collect_val_regs_under(inner, subst, add_exp, add_sym, out),
        Val::Vector(items) | Val::List(items) => {
            for item in items {
                collect_val_regs_under(item, subst, add_exp, add_sym, out);
            }
        }
        Val::VectorPrefix { len, slots } => {
            if let Some(exp) = subst.get(len) {
                add_exp(exp, out);
            } else {
                add_sym(*len, out);
            }
            for item in slots {
                collect_val_regs_under(item, subst, add_exp, add_sym, out);
            }
        }
        _ => (),
    }
}

fn analyze_single_path<B: BV>(
    path_index: usize,
    resident: &ResidentPath<B>,
    shared: &SharedState<B>,
    isa: &dyn Isa,
) -> ClauseIoSignature {
    let decode_name = |name: Name| zencode::decode(shared.symtab.to_str(name));
    let mut definitions = HashMap::new();
    let mut ordered_defs = Vec::new();
    let mut types = HashMap::new();
    let mut func_types = HashMap::new();
    let mut assertions = Vec::new();
    if let Some(trace) = resident.checkpoint.trace() {
        let events = trace.to_vec();
        for event in events.into_iter().rev() {
            if let Event::Smt(def, ..) = event {
                match def {
                    Def::DeclareConst(sym, ty) => {
                        types.insert(*sym, ty.clone());
                    }
                    Def::DeclareFun(sym, args, ret) => {
                        func_types.insert(*sym, (args.clone(), ret.clone()));
                    }
                    Def::DefineConst(sym, exp) => {
                        if let Some(ty) = exp.infer(&types, &func_types) {
                            types.insert(*sym, ty);
                        }
                        definitions.insert(*sym, exp.clone());
                        ordered_defs.push((*sym, exp.clone()));
                    }
                    Def::Assert(exp) => assertions.push(exp.clone()),
                    _ => (),
                }
            }
        }
    }

    let inst_val = resident.path.pre.get("$instruction");
    let ctor_name = inst_val.and_then(|v| top_ctor_name(v, &decode_name));
    let encoding_bits = encoding_bit_width(resident.path.pre.get("$encoding"), &types);
    let is_normal_terminal = resident.path.terminal == Terminal::Normal;
    let can_retire = is_normal_terminal && val_can_retire(&resident.path.result, &decode_name, isa);

    let mut reg_leaves = Vec::new();
    let mut imm_leaves = Vec::new();
    let mut all_inst_leaves = Vec::new();
    if let Some(inst) = inst_val {
        let mut prefix = Vec::new();
        collect_instruction_leaves(
            inst,
            &types,
            &decode_name,
            &mut prefix,
            &mut reg_leaves,
            &mut imm_leaves,
            &mut all_inst_leaves,
        );
    }

    let mut pure_reg_syms: HashSet<Sym> = reg_leaves.iter().map(|leaf| leaf.sym).collect();
    let mut mux_syms: HashSet<Sym> = pure_reg_syms.clone();
    let mut dependent_defs: Vec<(Sym, Exp<Sym>, Vec<Sym>)> = Vec::new();
    for (sym, exp) in &ordered_defs {
        let is_pure = !pure_reg_syms.is_empty() && exp_all_vars_in(exp, &pure_reg_syms);
        let is_bool_mux = types.get(sym) == Some(&Ty::Bool) && exp_mentions(exp, &mux_syms);
        let is_val_mux = match exp {
            Exp::Ite(cond, ..) => exp_mentions(cond, &mux_syms),
            _ => false,
        };
        if is_pure || is_bool_mux || is_val_mux {
            if is_pure {
                pure_reg_syms.insert(*sym);
            }
            mux_syms.insert(*sym);
            let direct_vars = collect_direct_vars(exp);
            dependent_defs.push((*sym, exp.clone(), direct_vars));
        }
    }
    let mux_index: HashMap<Sym, usize> =
        dependent_defs.iter().enumerate().map(|(idx, (sym, ..))| (*sym, idx)).collect();

    // 一次 O(|DAG|) 拓扑扫描计算每个符号对 $instruction 寄存器叶子的依赖摘要，避免位级 BTreeSet 爆炸。
    let num_leaves = reg_leaves.len();
    let leaf_index: HashMap<Sym, usize> = reg_leaves.iter().enumerate().map(|(idx, l)| (l.sym, idx)).collect();
    let mut leaf_deps: HashMap<Sym, LeafDep> = HashMap::with_capacity(ordered_defs.len());
    let eval_leaf_dep = |exp: &Exp<Sym>, deps: &HashMap<Sym, LeafDep>| -> LeafDep {
        let mut out = LeafDep { leaves: SmallBitSet::new(num_leaves), has_other: false };
        for sub in exp.subexpressions() {
            if let Exp::Var(v) = sub {
                if let Some(d) = deps.get(v) {
                    out.union_with(d);
                } else if let Some(&idx) = leaf_index.get(v) {
                    out.leaves.set(idx);
                } else {
                    out.has_other = true;
                }
            }
        }
        out
    };
    for (sym, exp) in &ordered_defs {
        let dep = eval_leaf_dep(exp, &leaf_deps);
        leaf_deps.insert(*sym, dep);
    }

    // 提取仅约束单个 $instruction 寄存器叶子的路径断言（例如目的槽位排除值、向量对齐约束）。
    let mut pure_leaf_assertions: HashMap<Sym, Vec<Exp<Sym>>> = HashMap::new();
    for assertion in &assertions {
        let dep = eval_leaf_dep(assertion, &leaf_deps);
        if !dep.has_other {
            if let Some(idx) = dep.leaves.single_bit() {
                pure_leaf_assertions.entry(reg_leaves[idx].sym).or_default().push(assertion.clone());
            }
        }
    }

    let valid_leaf_values = |leaf: &InstructionLeaf| -> Vec<u64> {
        let Some(leaf_assertions) = pure_leaf_assertions.get(&leaf.sym).filter(|v| !v.is_empty()) else {
            return (0..(1u64 << leaf.width)).collect();
        };
        let mut valid = Vec::new();
        for v in 0..(1u64 << leaf.width) {
            let bindings = HashMap::from([(leaf.sym, B64::new(v, leaf.width))]);
            let subst = build_leaf_subst_sparse(&bindings, &dependent_defs);
            let ok = leaf_assertions.iter().all(|assertion| substitute_and_fold(assertion, &subst) != Exp::Bool(false));
            if ok {
                valid.push(v);
            }
        }
        valid
    };

    let mut guards_by_bank: BTreeMap<RegBank, Vec<(u8, String, Exp<Sym>, SmallBitSet)>> = BTreeMap::new();
    for (name, guard) in &resident.path.register_write_guards {
        if *guard == Exp::Bool(false) {
            continue;
        }
        if let Some((bank, idx)) = isa.classify_register(name) {
            let dep = eval_leaf_dep(guard, &leaf_deps);
            guards_by_bank.entry(bank).or_default().push((idx, name.clone(), guard.clone(), dep.leaves));
        }
    }
    for list in guards_by_bank.values_mut() {
        list.sort_by_key(|(idx, ..)| *idx);
    }

    // 步骤 1：识别显式目的寄存器槽位（dsts）与隐式写寄存器（implicit_dsts）。
    let mut dsts = Vec::new();
    let mut dst_leaf_indices_by_bank: BTreeMap<RegBank, SmallBitSet> = BTreeMap::new();
    for (leaf_idx, leaf) in reg_leaves.iter().enumerate() {
        let allowed = valid_leaf_values(leaf);
        if allowed.is_empty() {
            continue;
        }
        for (&bank, entries) in &guards_by_bank {
            let dependent_regs: Vec<_> = entries.iter().filter(|(_, _, _, leaves)| leaves.contains(leaf_idx)).collect();
            if dependent_regs.is_empty() {
                continue;
            }
            let mut domain = BTreeMap::new();
            let mut inactive_bits = BTreeSet::new();
            for &v in &allowed {
                let bindings = HashMap::from([(leaf.sym, B64::new(v, leaf.width))]);
                let subst = build_leaf_subst_sparse(&bindings, &dependent_defs);
                let active: Vec<_> = dependent_regs
                    .iter()
                    .filter(|(_, _, guard, _)| substitute_and_fold(guard, &subst) != Exp::Bool(false))
                    .collect();
                let bits_str = format!("{v:0width$b}", width = leaf.width as usize);
                if active.len() == 1 || (bank == RegBank::Vr && !active.is_empty()) {
                    let reg_name = &active[0].1;
                    domain.entry(reg_name.clone()).or_insert(bits_str);
                } else if active.is_empty() {
                    inactive_bits.insert(bits_str);
                }
            }
            // 未写回也可能是压缩槽位的守卫失效；收集完整已观测域后再交由 ISA 判定零寄存器编码。
            if let Some((zero_reg, zero_bits)) = isa.zero_register_encoding(bank, leaf.width, &domain) {
                if zero_bits.len() == leaf.width as usize
                    && isa.is_zero_register(zero_reg)
                    && inactive_bits.contains(&zero_bits)
                {
                    domain.entry(zero_reg.into()).or_insert(zero_bits);
                }
            }
            if domain.len() >= 2 {
                let reverse_domain = domain.iter().map(|(k, v)| (v.clone(), k.clone())).collect();
                dst_leaf_indices_by_bank.entry(bank).or_insert_with(|| SmallBitSet::new(num_leaves)).set(leaf_idx);
                dsts.push(OperandRole {
                    field_path: leaf.field_path.clone(),
                    sym: leaf.sym,
                    width: leaf.width,
                    bank,
                    domain,
                    reverse_domain,
                });
                break;
            }
        }
    }

    let mut implicit_dsts = BTreeSet::new();
    for (&bank, entries) in &guards_by_bank {
        let explicit_leaves = dst_leaf_indices_by_bank.get(&bank);
        for (_, name, guard, leaves) in entries {
            if *guard == Exp::Bool(false) {
                continue;
            }
            let controlled_by_explicit =
                explicit_leaves.is_some_and(|exp_set| exp_set.iter_ones().any(|idx| leaves.contains(idx)));
            if !controlled_by_explicit {
                implicit_dsts.insert(name.clone());
            }
        }
    }

    // 步骤 2：建立架构寄存器前态的紧凑位图索引，并以 O(|DAG|) 拓扑扫描预计算静态依赖，
    // 热循环中仅对受当前 bindings 影响的 mux 节点做稀疏增量折叠。
    let mut pre_reg_names: Vec<String> = Vec::new();
    let mut sym_to_pre_reg: HashMap<Sym, SmallBitSet> = HashMap::new();
    for (name, val) in &resident.path.pre {
        if isa.classify_register(name).is_some() {
            let reg_idx = pre_reg_names.len();
            pre_reg_names.push(name.clone());
            for sym in val.symbolic_variables() {
                sym_to_pre_reg.entry(sym).or_default().set(reg_idx);
            }
        }
    }
    let num_regs = pre_reg_names.len();

    let mut static_regs: HashMap<Sym, SmallBitSet> = HashMap::new();
    let mut static_muxes: HashMap<Sym, Vec<usize>> = HashMap::new();
    for (sym, exp) in &ordered_defs {
        if mux_index.contains_key(sym) || sym_to_pre_reg.contains_key(sym) {
            continue;
        }
        let mut regs = SmallBitSet::new(num_regs);
        let mut muxes: Vec<usize> = Vec::new();
        for sub in exp.subexpressions() {
            if let Exp::Var(v) = sub {
                if let Some(r) = sym_to_pre_reg.get(v) {
                    regs.union_with(r);
                } else if let Some(&m_idx) = mux_index.get(v) {
                    muxes.push(m_idx);
                } else {
                    if let Some(r) = static_regs.get(v) {
                        regs.union_with(r);
                    }
                    if let Some(ms) = static_muxes.get(v) {
                        muxes.extend_from_slice(ms);
                    }
                }
            }
        }
        if !regs.is_empty() {
            static_regs.insert(*sym, regs);
        }
        if !muxes.is_empty() {
            muxes.sort_unstable();
            muxes.dedup();
            static_muxes.insert(*sym, muxes);
        }
    }

    let mut base_static_record_regs = SmallBitSet::new(num_regs);
    let mut base_static_record_muxes: Vec<usize> = Vec::new();
    let mut mux_record_conditions = Vec::new();
    for record in &resident.records {
        let cond = record.condition;
        if mux_index.contains_key(&cond) {
            mux_record_conditions.push(cond);
        } else if let Some(r) = sym_to_pre_reg.get(&cond) {
            base_static_record_regs.union_with(r);
        } else {
            if let Some(r) = static_regs.get(&cond) {
                base_static_record_regs.union_with(r);
            }
            if let Some(ms) = static_muxes.get(&cond) {
                base_static_record_muxes.extend_from_slice(ms);
            }
        }
    }
    base_static_record_muxes.sort_unstable();
    base_static_record_muxes.dedup();

    // 入口已将顺序落点写入前态，只有程序计数器的变化才表示重定向。
    let redirects: Vec<_> = resident
        .path
        .post
        .iter()
        .filter(|(name, value)| {
            isa.is_program_counter_register(name)
                && resident.path.pre.get(*name) != Some(*value)
                && resident.path.register_write_guards.get(*name) != Some(&Exp::Bool(false))
        })
        .map(|(_, value)| value)
        .collect();

    // 预折叠纯常量或可静态化简的 dependent_defs，确保稀疏增量折叠与原全量替换语义等价。
    let mut base_subst: HashMap<Sym, Exp<Sym>> = HashMap::new();
    for (sym, def_exp, direct_vars) in &dependent_defs {
        if direct_vars.is_empty() || direct_vars.iter().any(|v| base_subst.contains_key(v)) {
            let evaluated = substitute_and_fold(def_exp, &base_subst);
            if is_atomic_exp(&evaluated) {
                base_subst.insert(*sym, evaluated);
            }
        }
    }

    let mut read_regs_cache: HashMap<Vec<(u32, u64)>, BTreeSet<String>> = HashMap::new();
    let mut active_read_regs = |bindings: &HashMap<Sym, B64>| -> BTreeSet<String> {
        let mut cache_key: Vec<(u32, u64)> = bindings.iter().map(|(s, bv)| (s.as_u32(), bv.lower_u64())).collect();
        cache_key.sort_unstable();
        if let Some(cached) = read_regs_cache.get(&cache_key) {
            return cached.clone();
        }
        let mut subst = base_subst.clone();
        for (&sym, &bv) in bindings {
            subst.insert(sym, Exp::Bits64(bv));
        }
        let mut mux_overrides: HashMap<Sym, Exp<Sym>> = HashMap::new();
        let mut mux_regs: Vec<SmallBitSet> = vec![SmallBitSet::new(num_regs); dependent_defs.len()];

        let add_sym = |sym: Sym, mux_regs: &[SmallBitSet], out: &mut SmallBitSet| {
            if let Some(r) = sym_to_pre_reg.get(&sym) {
                out.union_with(r);
            } else if let Some(&m_idx) = mux_index.get(&sym) {
                out.union_with(&mux_regs[m_idx]);
            } else {
                if let Some(r) = static_regs.get(&sym) {
                    out.union_with(r);
                }
                if let Some(ms) = static_muxes.get(&sym) {
                    for &m_idx in ms {
                        out.union_with(&mux_regs[m_idx]);
                    }
                }
            }
        };
        let add_exp =
            |exp: &Exp<Sym>, subst: &HashMap<Sym, Exp<Sym>>, mux_regs: &[SmallBitSet], out: &mut SmallBitSet| {
                for sub in exp.subexpressions() {
                    if let Exp::Var(v) = sub {
                        if let Some(rep) = subst.get(v) {
                            for inner in rep.subexpressions() {
                                if let Exp::Var(iv) = inner {
                                    add_sym(*iv, mux_regs, out);
                                }
                            }
                        } else {
                            add_sym(*v, mux_regs, out);
                        }
                    }
                }
            };

        for (k, (sym, def_exp, direct_vars)) in dependent_defs.iter().enumerate() {
            let mut reg_set = SmallBitSet::new(num_regs);
            if direct_vars.iter().any(|v| subst.contains_key(v)) {
                let evaluated = substitute_and_fold(def_exp, &subst);
                add_exp(&evaluated, &subst, &mux_regs, &mut reg_set);
                if is_atomic_exp(&evaluated) {
                    subst.insert(*sym, evaluated.clone());
                }
                mux_overrides.insert(*sym, evaluated);
            } else {
                for &v in direct_vars {
                    add_sym(v, &mux_regs, &mut reg_set);
                }
            }
            mux_regs[k] = reg_set;
        }

        let mut total_regs = base_static_record_regs.clone();
        for &m_idx in &base_static_record_muxes {
            total_regs.union_with(&mux_regs[m_idx]);
        }
        let add_sym_cur = |sym: Sym, out: &mut SmallBitSet| add_sym(sym, &mux_regs, out);
        let add_exp_cur = |exp: &Exp<Sym>, out: &mut SmallBitSet| add_exp(exp, &subst, &mux_regs, out);

        // 1. 活动访存事件的地址与存储数据
        for (index, event) in resident.path.memory.iter().enumerate() {
            if let Some(guard) = resident.path.memory_guards.get(&index) {
                if substitute_and_fold(guard, &subst) == Exp::Bool(false) {
                    continue;
                }
            }
            match event {
                Event::ReadMem { address, .. } => {
                    collect_val_regs_under(address, &subst, &add_exp_cur, &add_sym_cur, &mut total_regs);
                }
                Event::WriteMem { address, data, .. } => {
                    collect_val_regs_under(address, &subst, &add_exp_cur, &add_sym_cur, &mut total_regs);
                    collect_val_regs_under(data, &subst, &add_exp_cur, &add_sym_cur, &mut total_regs);
                }
                _ => (),
            }
        }
        // 2. 控制流与终态结果
        collect_val_regs_under(&resident.path.result, &subst, &add_exp_cur, &add_sym_cur, &mut total_regs);
        for value in &redirects {
            collect_val_regs_under(value, &subst, &add_exp_cur, &add_sym_cur, &mut total_regs);
        }
        for &cond_sym in &mux_record_conditions {
            if let Some(rep) = subst.get(&cond_sym) {
                add_exp_cur(rep, &mut total_regs);
            } else {
                add_sym_cur(cond_sym, &mut total_regs);
            }
        }
        // 3. 被写入寄存器的写入值（自动剪除未写入寄存器的透传分支！）
        for (name, guard) in &resident.path.register_write_guards {
            if *guard == Exp::Bool(false) || substitute_and_fold(guard, &subst) == Exp::Bool(false) {
                continue;
            }
            if let Some(post_val) = resident.path.post.get(name) {
                let pre_val = resident.path.pre.get(name);
                if pre_val != Some(post_val) {
                    // 合并路径的条件写回常形如 Guarded(cond, (new_val, pre_val)) 或嵌套 Ite(cond, new_val, pre_sym)，
                    // 透传分支 pre_val 仅表示未发生写回，并非真正读取该寄存器的 RMW 源操作数。
                    let mut effective_val = post_val;
                    if let Some(pre) = pre_val {
                        while let Val::Guarded(_, pair) = effective_val {
                            if &pair.1 == pre {
                                effective_val = &pair.0;
                            } else if &pair.0 == pre {
                                effective_val = &pair.1;
                            } else {
                                break;
                            }
                        }
                    }
                    if let (Val::Symbolic(post_sym), Some(Val::Symbolic(pre_sym))) = (effective_val, pre_val) {
                        let mut cur_exp = Exp::Var(*post_sym);
                        let mut peeled = false;
                        for _ in 0..8 {
                            let Some(def_exp) = (match &cur_exp {
                                Exp::Var(s) => mux_overrides.get(s).or_else(|| definitions.get(s)),
                                _ => None,
                            }) else {
                                break;
                            };
                            match def_exp {
                                Exp::Ite(_, yes, no) if matches!(no.as_ref(), Exp::Var(s) if s == pre_sym) => {
                                    cur_exp = yes.as_ref().clone();
                                    peeled = true;
                                }
                                Exp::Ite(_, yes, no) if matches!(yes.as_ref(), Exp::Var(s) if s == pre_sym) => {
                                    cur_exp = no.as_ref().clone();
                                    peeled = true;
                                }
                                _ => break,
                            }
                        }
                        if peeled {
                            add_exp_cur(&cur_exp, &mut total_regs);
                            continue;
                        }
                    }
                    collect_val_regs_under(effective_val, &subst, &add_exp_cur, &add_sym_cur, &mut total_regs);
                }
            }
        }
        let result: BTreeSet<String> = total_regs.iter_ones().map(|idx| pre_reg_names[idx].clone()).collect();
        read_regs_cache.insert(cache_key, result.clone());
        result
    };

    let leaf_valid_map: Vec<(InstructionLeaf, Vec<u64>)> = reg_leaves
        .into_iter()
        .map(|l| {
            let vals = valid_leaf_values(&l);
            (l, vals)
        })
        .collect();

    let mut srcs = Vec::new();
    for (idx, (leaf, allowed)) in leaf_valid_map.iter().enumerate() {
        if allowed.len() < 2 {
            continue;
        }
        if let Some(dst_role) = dsts.iter().find(|d| d.sym == leaf.sym) {
            // 读改写（RMW）槽位判定：固定该槽位为具体目的寄存器 R_i，其余叶子避开 R_i，检查新值是否仍读取 pre[R_i]。
            let non_zero_candidates: Vec<_> =
                dst_role.domain.iter().filter(|(reg, _)| !isa.is_zero_register(reg)).take(2).collect();
            if non_zero_candidates.is_empty() {
                continue;
            }
            let mut rmw_hits = 0usize;
            for (target_reg, bits_str) in &non_zero_candidates {
                let v = parse_msb_bits(bits_str);
                let mut bindings = HashMap::from([(leaf.sym, B64::new(v, leaf.width))]);
                for (other_idx, (other_leaf, other_allowed)) in leaf_valid_map.iter().enumerate() {
                    if other_idx == idx || other_allowed.is_empty() {
                        continue;
                    }
                    // 选择与 v 不同的合法取值，避免另一操作数恰好同号掩盖判定。
                    let pick = other_allowed.iter().copied().rev().find(|&ov| ov != v).unwrap_or(other_allowed[0]);
                    bindings.insert(other_leaf.sym, B64::new(pick, other_leaf.width));
                }
                let read_set = active_read_regs(&bindings);
                if read_set.contains(*target_reg) {
                    rmw_hits += 1;
                }
            }
            if rmw_hits == non_zero_candidates.len() {
                srcs.push(dst_role.clone());
            }
            continue;
        }

        // 非 dst 叶子：对比 L = v 与 L = v_ref（其余叶子取避开 v 与 v_ref 的固定值），提取唯随 L = v 出现的 pre[R]。
        let mut domain = BTreeMap::new();
        let mut bank_votes: BTreeMap<RegBank, usize> = BTreeMap::new();
        for &v in allowed {
            let v_ref = allowed.iter().copied().find(|&alt| alt != v).unwrap();
            let mut base_bindings = HashMap::new();
            for (other_idx, (other_leaf, other_allowed)) in leaf_valid_map.iter().enumerate() {
                if other_idx == idx || other_allowed.is_empty() {
                    continue;
                }
                let pick = other_allowed
                    .iter()
                    .copied()
                    .rev()
                    .find(|&ov| ov != v && ov != v_ref)
                    .or_else(|| other_allowed.iter().copied().rev().find(|&ov| ov != v))
                    .unwrap_or(other_allowed[0]);
                base_bindings.insert(other_leaf.sym, B64::new(pick, other_leaf.width));
            }
            let mut b_v = base_bindings.clone();
            b_v.insert(leaf.sym, B64::new(v, leaf.width));
            let regs_v = active_read_regs(&b_v);

            let mut b_ref = base_bindings;
            b_ref.insert(leaf.sym, B64::new(v_ref, leaf.width));
            let regs_ref = active_read_regs(&b_ref);

            let mut diff: Vec<_> = regs_v.difference(&regs_ref).cloned().collect();
            diff.sort_by_key(|r| isa.classify_register(r).map(|(_, i)| i).unwrap_or(u8::MAX));
            if let Some(first_reg) = diff.first() {
                if let Some((bank, _)) = isa.classify_register(first_reg) {
                    if diff.len() == 1 || bank == RegBank::Vr {
                        *bank_votes.entry(bank).or_default() += 1;
                        domain
                            .entry(first_reg.clone())
                            .or_insert_with(|| format!("{v:0width$b}", width = leaf.width as usize));
                    }
                }
            }
        }
        if let Some((&bank, &votes)) = bank_votes.iter().max_by_key(|(_, count)| *count) {
            if votes >= 2 {
                // 由 ISA 能力接口决定该寄存器槽位是否应补齐硬连线零寄存器映射
                // （压缩寄存器域的零编码可能对应其他寄存器，绝不盲目补零寄存器）。
                if let Some((zero_reg, zero_bits)) = isa.zero_register_encoding(bank, leaf.width, &domain) {
                    if zero_bits.len() == leaf.width as usize && allowed.contains(&parse_msb_bits(&zero_bits)) {
                        domain.entry(zero_reg.into()).or_insert(zero_bits);
                    }
                }
                domain.retain(|reg, _| isa.classify_register(reg).map(|(b, _)| b) == Some(bank));
                if domain.len() >= 2 {
                    let reverse_domain = domain.iter().map(|(k, v)| (v.clone(), k.clone())).collect();
                    srcs.push(OperandRole {
                        field_path: leaf.field_path.clone(),
                        sym: leaf.sym,
                        width: leaf.width,
                        bank,
                        domain,
                        reverse_domain,
                    });
                }
            }
        }
    }

    // 步骤 3：固定所有显式 src/dst 槽位后，仍然保留在活动读取集中的架构寄存器即为隐式源寄存器。
    let mut fixed_bindings = HashMap::new();
    let mut chosen_explicit_regs = BTreeSet::new();
    for (leaf, allowed) in &leaf_valid_map {
        if let Some(&pick) = allowed.last() {
            fixed_bindings.insert(leaf.sym, B64::new(pick, leaf.width));
            let bits_str = format!("{pick:0width$b}", width = leaf.width as usize);
            for role in srcs.iter().chain(dsts.iter()) {
                if role.sym == leaf.sym {
                    if let Some(reg) = role.reverse_domain.get(&bits_str) {
                        chosen_explicit_regs.insert(reg.clone());
                        // 向量多寄存器组一并排除同 bank 相邻寄存器（分组上界由 ISA 能力提供）。
                        let vec_group_max = isa.vector_register_group_max();
                        if vec_group_max > 1 {
                            if let Some((RegBank::Vr, base_idx)) = isa.classify_register(reg) {
                                for candidate_reg in resident.path.pre.keys() {
                                    if let Some((RegBank::Vr, idx)) = isa.classify_register(candidate_reg) {
                                        if idx > base_idx && idx < base_idx.saturating_add(vec_group_max) {
                                            chosen_explicit_regs.insert(candidate_reg.clone());
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    let residual_reads = active_read_regs(&fixed_bindings);
    let implicit_srcs: BTreeSet<String> =
        residual_reads.into_iter().filter(|r| !chosen_explicit_regs.contains(r)).collect();

    let has_memory = resident.path.memory.iter().enumerate().any(|(index, event)| {
        matches!(event, Event::ReadMem { .. } | Event::WriteMem { .. })
            && resident.path.memory_guards.get(&index) != Some(&Exp::Bool(false))
    });
    let is_control_flow = !redirects.is_empty();
    let has_system_effects = resident.path.register_write_guards.iter().any(|(name, guard)| {
        *guard != Exp::Bool(false) && isa.classify_register(name).is_none() && !isa.is_program_counter_register(name)
    });
    let uses_float = srcs.iter().chain(dsts.iter()).any(|r| r.bank == RegBank::Fpr)
        || implicit_srcs
            .iter()
            .chain(implicit_dsts.iter())
            .any(|r| isa.classify_register(r).map(|(b, _)| b) == Some(RegBank::Fpr));
    let uses_vector = srcs.iter().chain(dsts.iter()).any(|r| r.bank == RegBank::Vr)
        || implicit_srcs
            .iter()
            .chain(implicit_dsts.iter())
            .any(|r| isa.classify_register(r).map(|(b, _)| b) == Some(RegBank::Vr));

    // 立即数候选排除已由数据流证明为寄存器角色的叶子，保留未知角色叶子。
    let proven_reg_syms: HashSet<Sym> = srcs.iter().chain(dsts.iter()).map(|r| r.sym).collect();
    imm_leaves.retain(|(sym, _)| !proven_reg_syms.contains(sym));

    ClauseIoSignature {
        path_index,
        clause_id: resident.clause_id.clone(),
        ctor_name,
        path_signature: resident.signature,
        encoding_bits,
        is_normal_terminal,
        can_retire,
        has_memory,
        is_control_flow,
        has_system_effects,
        uses_float,
        uses_vector,
        srcs,
        dsts,
        implicit_srcs,
        implicit_dsts,
        imm_leaves,
        all_inst_leaves,
    }
}

/// 跨同子句/同构造子的退休路径与 `SyncTrap` 路径共享语法 `dst` / `src` 槽位。
pub fn analyze_paths<B: BV>(
    paths: &[ResidentPath<B>],
    shared: &SharedState<B>,
    threads: usize,
    isa: &dyn Isa,
) -> Vec<ClauseIoSignature> {
    let workers = threads.max(1).min(paths.len().max(1));
    let mut signatures: Vec<ClauseIoSignature> = if workers <= 1 {
        paths.iter().enumerate().map(|(index, path)| analyze_single_path(index, path, shared, isa)).collect()
    } else {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let slots: Vec<Mutex<Option<ClauseIoSignature>>> = (0..paths.len()).map(|_| Mutex::new(None)).collect();
        std::thread::scope(|scope| {
            let next_ref = &next;
            let slots_ref = &slots;
            let handles: Vec<_> = (0..workers)
                .map(|_| {
                    scope.spawn(move || loop {
                        let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= paths.len() {
                            break;
                        }
                        let sig = analyze_single_path(idx, &paths[idx], shared, isa);
                        *slots_ref[idx].lock().unwrap() = Some(sig);
                    })
                })
                .collect();
            for h in handles {
                h.join().expect("并行操作数分析线程异常");
            }
        });
        slots.into_iter().map(|m| m.into_inner().unwrap().expect("所有路径签名必须已生成")).collect()
    };

    // 收集同一 (clause_id, ctor_name) 下退休路径已证实的语法 dst / src 字段签名。
    let mut donor_dsts: BTreeMap<(String, Option<String>), Vec<OperandRole>> = BTreeMap::new();
    let mut donor_srcs: BTreeMap<(String, Option<String>), Vec<OperandRole>> = BTreeMap::new();
    for sig in &signatures {
        if sig.can_retire {
            let key = (sig.clause_id.clone(), sig.ctor_name.clone());
            if !sig.dsts.is_empty() {
                let entry = donor_dsts.entry(key.clone()).or_default();
                if sig.dsts.len() > entry.len() {
                    *entry = sig.dsts.clone();
                }
            }
            if !sig.srcs.is_empty() {
                let entry = donor_srcs.entry(key).or_default();
                if sig.srcs.len() > entry.len() {
                    *entry = sig.srcs.clone();
                }
            }
        }
    }

    let inherit_one = |sig: &mut ClauseIoSignature, resident: &ResidentPath<B>| {
        if !sig.dsts.is_empty() && !sig.srcs.is_empty() {
            return;
        }
        let key = (sig.clause_id.clone(), sig.ctor_name.clone());
        let Some(inst) = resident.path.pre.get("$instruction") else { return };
        let decode_name = |name: Name| zencode::decode(shared.symtab.to_str(name));
        let mut types = HashMap::new();
        let mut func_types = HashMap::new();
        if let Some(trace) = resident.checkpoint.trace() {
            for event in trace.to_vec().into_iter().rev() {
                if let Event::Smt(def, ..) = event {
                    match def {
                        Def::DeclareConst(sym, ty) => {
                            types.insert(*sym, ty.clone());
                        }
                        Def::DeclareFun(sym, args, ret) => {
                            func_types.insert(*sym, (args.clone(), ret.clone()));
                        }
                        Def::DefineConst(sym, exp) => {
                            if let Some(ty) = exp.infer(&types, &func_types) {
                                types.insert(*sym, ty);
                            }
                        }
                        _ => (),
                    }
                }
            }
        }
        let mut reg_leaves = Vec::new();
        let mut unused_imm = Vec::new();
        let mut unused_all = Vec::new();
        collect_instruction_leaves(
            inst,
            &types,
            &decode_name,
            &mut Vec::new(),
            &mut reg_leaves,
            &mut unused_imm,
            &mut unused_all,
        );

        if sig.dsts.is_empty() {
            if let Some(donors) = donor_dsts.get(&key) {
                for donor in donors {
                    if let Some(local_leaf) =
                        reg_leaves.iter().find(|l| l.field_path == donor.field_path && l.width == donor.width)
                    {
                        let mut inherited = donor.clone();
                        inherited.sym = local_leaf.sym;
                        sig.dsts.push(inherited);
                    }
                }
            }
            // 禁止在无同构退休路径证明时按位宽猜测目的寄存器：未证实的操作数保持未知。
        }
        if sig.srcs.is_empty() {
            if let Some(donors) = donor_srcs.get(&key) {
                for donor in donors {
                    if let Some(local_leaf) =
                        reg_leaves.iter().find(|l| l.field_path == donor.field_path && l.width == donor.width)
                    {
                        let mut inherited = donor.clone();
                        inherited.sym = local_leaf.sym;
                        sig.srcs.push(inherited);
                    }
                }
            }
        }
        // 同构子句补齐的语法槽位也须参与寄存器堆初筛。
        sig.uses_float |= sig.srcs.iter().chain(&sig.dsts).any(|role| role.bank == RegBank::Fpr);
        sig.uses_vector |= sig.srcs.iter().chain(&sig.dsts).any(|role| role.bank == RegBank::Vr);
        // 角色继承完成后统一从 imm_leaves 排除已证明的寄存器叶子，避免继承的寄存器叶子残留为立即数候选。
        let proven_reg_syms: HashSet<Sym> = sig.srcs.iter().chain(sig.dsts.iter()).map(|r| r.sym).collect();
        sig.imm_leaves.retain(|(sym, _)| !proven_reg_syms.contains(sym));
    };

    if workers <= 1 || signatures.len() <= 1 {
        for (sig, resident) in signatures.iter_mut().zip(paths) {
            inherit_one(sig, resident);
        }
    } else {
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        let slots: Vec<Mutex<Option<ClauseIoSignature>>> =
            signatures.into_iter().map(|s| Mutex::new(Some(s))).collect();
        std::thread::scope(|scope| {
            let next_ref = &next_idx;
            let slots_ref = &slots;
            let inherit_ref = &inherit_one;
            let handles: Vec<_> = (0..workers)
                .map(|_| {
                    scope.spawn(move || loop {
                        let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= paths.len() {
                            break;
                        }
                        let mut sig = slots_ref[idx].lock().unwrap().take().unwrap();
                        inherit_ref(&mut sig, &paths[idx]);
                        *slots_ref[idx].lock().unwrap() = Some(sig);
                    })
                })
                .collect();
            for h in handles {
                h.join().expect("并行同构子句继承线程异常");
            }
        });
        signatures = slots.into_iter().map(|m| m.into_inner().unwrap().expect("所有路径签名必须存在")).collect();
    }

    signatures
}

pub struct ShadowCatalog<B: BV = B64> {
    pub signatures: Vec<ClauseIoSignature>,
    pub(super) chain_candidates: Vec<usize>,
    chain_profiles: Vec<chain::ChainStepProfile>,
    pub(super) by_clause: BTreeMap<String, Vec<usize>>,
    by_key: BTreeMap<(String, u64), usize>,
    cluster_index: BTreeMap<SemanticClusterKey, BTreeMap<String, Vec<usize>>>,
    encoding_checkpoints: Vec<Option<Checkpoint<B>>>,
    encoding_cache: Mutex<HashMap<(usize, Vec<(u32, u64)>, u8), Option<Vec<u8>>>>,
    pub(super) prepend_cursors: Mutex<HashMap<(u64, String, bool), usize>>,
}

#[derive(Clone, Debug)]
struct MainIo {
    srcs: Vec<(RegBank, String)>,
    dsts: Vec<(RegBank, String)>,
    preserved: Vec<(RegBank, String)>,
    allow_compressed: bool,
    allow_float: bool,
    allow_vector: bool,
}

impl<B: BV> ShadowCatalog<B> {
    pub fn empty() -> Self {
        Self {
            signatures: Vec::new(),
            chain_candidates: Vec::new(),
            chain_profiles: Vec::new(),
            by_key: BTreeMap::new(),
            by_clause: BTreeMap::new(),
            cluster_index: BTreeMap::new(),
            encoding_checkpoints: Vec::new(),
            encoding_cache: Mutex::new(HashMap::new()),
            prepend_cursors: Mutex::new(HashMap::new()),
        }
    }

    pub fn from_paths(paths: &[ResidentPath<B>], shared: &SharedState<B>, threads: usize, isa: &dyn Isa) -> Self {
        let t_start = std::time::Instant::now();
        let signatures = analyze_paths(paths, shared, threads, isa);
        let analyze_ms = t_start.elapsed().as_millis();
        let mut by_key = BTreeMap::new();
        let mut by_clause = BTreeMap::<String, Vec<usize>>::new();
        let mut cluster_index = BTreeMap::<SemanticClusterKey, BTreeMap<String, Vec<usize>>>::new();
        let mut candidates = 0;
        let mut needs_encoding = vec![false; signatures.len()];
        for (index, sig) in signatures.iter().enumerate() {
            by_clause.entry(sig.clause_id.clone()).or_default().push(sig.path_index);
            by_key.insert((sig.clause_id.clone(), sig.path_signature), index);
            if sig.is_normal_terminal && sig.encoding_bits.is_some_and(|w| isa.is_valid_shadow_encoding_width(w)) {
                needs_encoding[index] = true;
                if sig.can_retire {
                    cluster_index
                        .entry(sig.cluster_key(isa))
                        .or_default()
                        .entry(sig.clause_id.clone())
                        .or_default()
                        .push(index);
                    candidates += 1;
                }
            }
        }
        let t_ckpt = std::time::Instant::now();
        let workers = threads.max(1).min(paths.len().max(1));
        let encoding_scope = |p: &ResidentPath<B>| -> Option<Checkpoint<B>> {
            let inst = p.path.pre.get("$instruction")?;
            let scope_val = match p.path.pre.get("$encoding") {
                Some(enc) => Val::List(vec![inst.clone(), enc.clone()]),
                None => inst.clone(),
            };
            Some(p.checkpoint.with_instruction_assertions(&scope_val))
        };
        let encoding_checkpoints: Vec<_> = if workers <= 1 || !needs_encoding.iter().any(|&v| v) {
            paths.iter().enumerate().map(|(idx, p)| needs_encoding[idx].then(|| encoding_scope(p)).flatten()).collect()
        } else {
            let chunk_size = paths.len().div_ceil(workers);
            std::thread::scope(|scope| {
                let needs_enc_ref = &needs_encoding;
                let encoding_scope_ref = &encoding_scope;
                let handles: Vec<_> = paths
                    .chunks(chunk_size)
                    .enumerate()
                    .map(|(chunk_idx, chunk)| {
                        let base = chunk_idx * chunk_size;
                        scope.spawn(move || {
                            chunk
                                .iter()
                                .enumerate()
                                .map(|(offset, p)| {
                                    needs_enc_ref[base + offset].then(|| encoding_scope_ref(p)).flatten()
                                })
                                .collect::<Vec<_>>()
                        })
                    })
                    .collect();
                handles.into_iter().flat_map(|h| h.join().expect("并行编码检查点提取线程异常")).collect()
            })
        };
        let ckpt_ms = t_ckpt.elapsed().as_millis();
        let with_dst = signatures.iter().filter(|s| !s.dsts.is_empty() || !s.implicit_dsts.is_empty()).count();
        let with_src = signatures.iter().filter(|s| !s.srcs.is_empty() || !s.implicit_srcs.is_empty()).count();
        eprintln!(
            "[SHADOW_CATALOG] {{\"paths\":{},\"candidates\":{},\"with_dst\":{},\"with_src\":{},\"analyze_ms\":{},\"ckpt_ms\":{}}}",
            signatures.len(),
            candidates,
            with_dst,
            with_src,
            analyze_ms,
            ckpt_ms
        );
        if std::env::var_os("ISARCH_DEBUG_SHADOW").is_some() {
            for sig in &signatures {
                let dsts: Vec<_> = sig.dsts.iter().map(|d| (&d.field_path, d.bank, d.domain.len())).collect();
                let srcs: Vec<_> = sig.srcs.iter().map(|s| (&s.field_path, s.bank, s.domain.len())).collect();
                eprintln!(
                    "[SHADOW_SIG] clause={} ctor={:?} sig={} retire={} dsts={:?} srcs={:?} imp_dst={:?} imp_src={:?}",
                    sig.clause_id,
                    sig.ctor_name,
                    sig.path_signature,
                    sig.can_retire,
                    dsts,
                    srcs,
                    sig.implicit_dsts,
                    sig.implicit_srcs
                );
            }
        }
        let chain_profiles: Vec<chain::ChainStepProfile> =
            paths.iter().map(|path| chain::ChainStepProfile::new(path, shared, isa)).collect();
        let chain_candidates: Vec<usize> = signatures
            .iter()
            .enumerate()
            .filter_map(|(i, sig)| {
                let path = &paths[i].path;
                (sig.is_normal_terminal
                    && sig.encoding_bits.is_some_and(|w| isa.is_valid_shadow_encoding_width(w))
                    && path.pre.contains_key("$encoding"))
                .then_some(i)
            })
            .collect();
        Self {
            signatures,
            chain_candidates,
            chain_profiles,
            by_key,
            by_clause,
            cluster_index,
            encoding_checkpoints,
            encoding_cache: Mutex::new(HashMap::new()),
            prepend_cursors: Mutex::new(HashMap::new()),
        }
    }

    pub fn has_candidates(&self) -> bool {
        !self.cluster_index.is_empty()
    }

    pub fn signature_for(&self, clause_id: &str, path_signature: u64) -> Option<&ClauseIoSignature> {
        self.by_key.get(&(clause_id.to_owned(), path_signature)).map(|&idx| &self.signatures[idx])
    }

    pub(in crate::isarch::fuzz) fn main_cluster(&self, sample: &Sample, isa: &dyn Isa) -> Option<SemanticClusterKey> {
        self.signature_for(&sample.clause_id, sample.path_signature).map(|sig| sig.cluster_key(isa))
    }

    /// 返回子句在可退休路径中的最低求解开销档位：0=Fast，1=Medium，2=Slow。
    pub(in crate::isarch::fuzz) fn clause_cost_tier(&self, clause: &str) -> u8 {
        self.by_clause
            .get(clause)
            .map(Vec::as_slice)
            .unwrap_or_default()
            .iter()
            .filter(|&&idx| self.signatures[idx].can_retire)
            .map(|&idx| {
                let has_mem_write = self.chain_profiles.get(idx).is_some_and(|prof| prof.has_mem_write);
                self.signatures[idx].solve_cost_tier(has_mem_write)
            })
            .min()
            .unwrap_or(2)
    }

    /// 按窗口策略（同类结构争用突发 vs 跨簇混合）对称地排序前缀倒接候选子句。
    /// 同簇优先级内保持随机顺序（避免饿死 STORE/AMO 等慢前导）；若前置尝试超时，调用方按
    /// `clause_cost_tier <= 1` 切换为仅尝试 Fast/Medium 子句。
    pub(in crate::isarch::fuzz) fn ranked_leading_clauses<'a>(
        &self,
        parent: &Sample,
        candidates: &[&'a str],
        strategy: WindowStrategy,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
    ) -> Vec<&'a str> {
        let main_cluster = self.main_cluster(parent, isa);
        let mut ranked: Vec<&'a str> = candidates.to_vec();
        ranked.shuffle(rng);
        ranked.sort_by_key(|&clause| {
            let indices = self.by_clause.get(clause).map(Vec::as_slice).unwrap_or_default();
            let same_cluster = main_cluster.is_some_and(|mc| {
                indices
                    .iter()
                    .any(|&idx| self.signatures[idx].can_retire && self.signatures[idx].cluster_key(isa) == mc)
            });
            let same_bank = main_cluster.and_then(|mc| mc.primary_dst_bank).is_some_and(|bank| {
                indices.iter().any(|&idx| {
                    self.signatures[idx].can_retire
                        && self.signatures[idx].cluster_key(isa).primary_dst_bank == Some(bank)
                })
            });
            let same_clause = clause == parent.clause_id;
            match strategy {
                WindowStrategy::SameClusterBurst => match (same_cluster, same_clause) {
                    // 优先选择同簇且不同子句，与后缀死路径/前向链对称地构造结构资源争用。
                    (true, false) => 0u8,
                    (true, true) => 1u8,
                    (false, _) => 2u8,
                },
                WindowStrategy::CrossClusterMix => {
                    if !same_cluster && !same_bank {
                        0u8
                    } else if !same_cluster {
                        1u8
                    } else {
                        2u8
                    }
                }
            }
        });
        ranked
    }
}

impl<B: BV> ShadowCatalog<B> {
    fn extract_main_io(&self, sample: &Sample, isa: &dyn Isa) -> MainIo {
        let mut srcs = Vec::new();
        let mut dsts = Vec::new();
        if let Some(sig) = self.signature_for(&sample.clause_id, sample.path_signature) {
            if let Some(inst) = sample.pre_registers.get("$instruction") {
                for role in &sig.dsts {
                    if let Some(bits) = extract_json_bits(inst, &role.field_path) {
                        if let Some(reg) = role.reverse_domain.get(bits) {
                            if !isa.is_zero_register(reg) {
                                dsts.push((role.bank, reg.clone()));
                            }
                        }
                    }
                }
                for role in &sig.srcs {
                    if let Some(bits) = extract_json_bits(inst, &role.field_path) {
                        if let Some(reg) = role.reverse_domain.get(bits) {
                            if !isa.is_zero_register(reg) {
                                srcs.push((role.bank, reg.clone()));
                            }
                        }
                    }
                }
            }
            for reg in &sig.implicit_dsts {
                if let Some((bank, _)) = isa.classify_register(reg) {
                    if !isa.is_zero_register(reg) && !dsts.iter().any(|(_, r)| r == reg) {
                        dsts.push((bank, reg.clone()));
                    }
                }
            }
            for reg in &sig.implicit_srcs {
                if let Some((bank, _)) = isa.classify_register(reg) {
                    if !isa.is_zero_register(reg) && !srcs.iter().any(|(_, r)| r == reg) {
                        srcs.push((bank, reg.clone()));
                    }
                }
            }
        }
        for reg in &sample.checks.written_registers {
            if let Some((bank, _)) = isa.classify_register(reg) {
                if !isa.is_zero_register(reg) && !dsts.iter().any(|(_, r)| r == reg) {
                    dsts.push((bank, reg.clone()));
                }
            }
        }
        let (allow_compressed, allow_float, allow_vector) = isa.shadow_bank_enablement(sample);
        let bank_enabled = |bank: RegBank| match bank {
            RegBank::Gpr => true,
            RegBank::Fpr => allow_float,
            RegBank::Vr => allow_vector,
        };
        let mut preserved = Vec::new();
        for reg in &sample.checks.preserved_registers {
            if let Some((bank, _)) = isa.classify_register(reg) {
                if !isa.is_zero_register(reg) && bank_enabled(bank) {
                    preserved.push((bank, reg.clone()));
                }
            }
        }
        MainIo { srcs, dsts, preserved, allow_compressed, allow_float, allow_vector }
    }

    fn node_allowed(&self, sig: &ClauseIoSignature, io: &MainIo, isa: &dyn Isa) -> bool {
        if !io.allow_compressed && sig.encoding_bits.is_some_and(|w| isa.is_compressed_encoding_width(w)) {
            return false;
        }
        if !io.allow_float && sig.uses_float {
            return false;
        }
        if !io.allow_vector && sig.uses_vector {
            return false;
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn materialize_node(
        &self,
        sig_index: usize,
        desired_srcs: &[Option<&str>],
        desired_dst: Option<&str>,
        avoid_dsts: &[&str],
        imm_variant: u8,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
        paths: &[ResidentPath<B>],
        context: &Context,
        smt_timeout: Duration,
    ) -> NodeOutcome<(Vec<u8>, Option<String>)> {
        let sig = &self.signatures[sig_index];
        let mut bound_by_sym: BTreeMap<u32, (Sym, u32, u64)> = BTreeMap::new();
        let mut chosen_dst: Option<String> = None;

        // 1. 先绑定目的寄存器槽位（若同时是读改写源，需与对应的源槽位一致）。
        if let Some(dst_role) = sig.dsts.first() {
            let rmw_slot = sig.srcs.iter().position(|s| s.sym == dst_role.sym);
            let target_reg = if let Some(slot) = rmw_slot {
                match (desired_dst, desired_srcs.get(slot).copied().flatten()) {
                    (Some(d), Some(s)) if d != s => return NodeOutcome::Unsat,
                    (Some(d), _) => Some(d.to_owned()),
                    (None, Some(s)) => Some(s.to_owned()),
                    (None, None) => None,
                }
            } else {
                desired_dst.map(str::to_owned)
            };
            let picked_reg = if let Some(reg) = target_reg {
                if !dst_role.domain.contains_key(&reg) {
                    return NodeOutcome::Unsat;
                }
                reg
            } else {
                let pool: Vec<_> = dst_role
                    .domain
                    .keys()
                    .filter(|r| !isa.is_zero_register(r) && !avoid_dsts.contains(&r.as_str()))
                    .cloned()
                    .collect();
                let Some(reg) = pool.choose(rng) else { return NodeOutcome::Unsat };
                reg.clone()
            };
            let bits = &dst_role.domain[&picked_reg];
            bound_by_sym.insert(dst_role.sym.as_u32(), (dst_role.sym, dst_role.width, parse_msb_bits(bits)));
            chosen_dst = Some(picked_reg);
        } else if desired_dst.is_some() {
            let want = desired_dst.unwrap();
            if !sig.implicit_dsts.contains(want) {
                return NodeOutcome::Unsat;
            }
            chosen_dst = Some(want.to_owned());
        } else if let Some(imp) = sig.implicit_dsts.iter().next() {
            chosen_dst = Some(imp.clone());
        }

        // 2. 绑定源寄存器槽位。
        for (slot_idx, src_role) in sig.srcs.iter().enumerate() {
            if let Some(&(_, _, existing_val)) = bound_by_sym.get(&src_role.sym.as_u32()) {
                // RMW 槽位已由 dst 绑定；核对是否兼容 desired_srcs[slot_idx]。
                if let Some(Some(want)) = desired_srcs.get(slot_idx) {
                    let existing_bits = format!("{existing_val:0width$b}", width = src_role.width as usize);
                    if src_role.reverse_domain.get(&existing_bits).map(String::as_str) != Some(*want) {
                        return NodeOutcome::Unsat;
                    }
                }
                continue;
            }
            let picked_reg = if let Some(Some(want)) = desired_srcs.get(slot_idx) {
                if !src_role.domain.contains_key(*want) {
                    return NodeOutcome::Unsat;
                }
                (*want).to_owned()
            } else {
                let pool: Vec<_> = src_role.domain.keys().filter(|r| !isa.is_zero_register(r)).cloned().collect();
                if pool.is_empty() {
                    let Some(first) = src_role.domain.keys().next() else {
                        return NodeOutcome::Unsat;
                    };
                    first.clone()
                } else {
                    pool[(rng.next_u64() as usize) % pool.len()].clone()
                }
            };
            let bits = &src_role.domain[&picked_reg];
            bound_by_sym.insert(src_role.sym.as_u32(), (src_role.sym, src_role.width, parse_msb_bits(bits)));
        }

        // 若调用方要求消费特定寄存器，而当前子句的源槽位数不足且未隐式读取该寄存器，则不匹配。
        for want in desired_srcs.iter().skip(sig.srcs.len()).flatten() {
            if !sig.implicit_srcs.contains(*want) {
                return NodeOutcome::Unsat;
            }
        }

        let cache_bindings: Vec<(u32, u64)> = bound_by_sym.iter().map(|(&id, &(_, _, v))| (id, v)).collect();
        let variant_tag = if sig.imm_leaves.is_empty() { 0 } else { imm_variant % 4 };
        let cache_key = (sig.path_index, cache_bindings, variant_tag);
        if let Some(cached) = self.encoding_cache.lock().unwrap().get(&cache_key).cloned() {
            return match cached {
                Some(bytes) => NodeOutcome::Ready((bytes, chosen_dst)),
                None => NodeOutcome::Unsat,
            };
        }

        let imm_hint = if variant_tag == 0 || sig.imm_leaves.is_empty() {
            None
        } else {
            let unpinned: Vec<(Sym, u32)> =
                sig.imm_leaves.iter().copied().filter(|(sym, _)| !bound_by_sym.contains_key(&sym.as_u32())).collect();
            if unpinned.is_empty() {
                None
            } else {
                let (imm_sym, imm_w) = unpinned[(variant_tag as usize) % unpinned.len()];
                let mask = if imm_w == 64 { u64::MAX } else { (1u64 << imm_w) - 1 };
                let val = match variant_tag {
                    1 => 1 & mask,
                    2 => 4u64.min(mask) & mask,
                    _ => (mask >> 1).max(1) & mask,
                };
                Some((imm_sym, imm_w, val))
            }
        };

        let resident = &paths[sig.path_index];
        let point = self.encoding_checkpoints[sig.path_index].as_ref().unwrap_or(&resident.checkpoint);
        let bindings_vec: Vec<(Sym, u32, u64)> = bound_by_sym.into_values().collect();
        let mut solver = Solver::from_checkpoint(context, point.clone());
        match materialize_on_solver(&resident.path, &mut solver, &bindings_vec, imm_hint, isa, smt_timeout) {
            MaterializeOutcome::Sat(bytes) => {
                self.encoding_cache.lock().unwrap().insert(cache_key, Some(bytes.clone()));
                NodeOutcome::Ready((bytes, chosen_dst))
            }
            MaterializeOutcome::Unsat => {
                self.encoding_cache.lock().unwrap().insert(cache_key, None);
                NodeOutcome::Unsat
            }
            MaterializeOutcome::Cancelled => NodeOutcome::Cancelled,
            MaterializeOutcome::Unknown => NodeOutcome::Unknown,
            MaterializeOutcome::SolverError(err) => NodeOutcome::SolverError(err),
        }
    }

    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    fn pick_and_materialize(
        &self,
        sample: &Sample,
        io: &MainIo,
        window: &mut Window,
        desired_srcs: &[Option<&str>],
        desired_dst: Option<&str>,
        avoid_dsts: &[&str],
        prefer_mem_or_control: bool,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
        paths: &[ResidentPath<B>],
        context: &mut isla_lib::smt::ManagedContext,
    ) -> NodeOutcome<(Vec<u8>, Option<String>)> {
        let min_srcs = desired_srcs.iter().filter(|s| s.is_some()).count();
        let require_dst = desired_dst.is_some();
        context.with_context(|ctx| {
            self.pick_and_materialize_with_shape(
                sample,
                io,
                window,
                desired_srcs,
                desired_dst,
                avoid_dsts,
                min_srcs,
                require_dst,
                prefer_mem_or_control,
                isa,
                rng,
                paths,
                ctx,
                Duration::from_secs(5),
            )
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn pick_and_materialize_with_shape(
        &self,
        sample: &Sample,
        io: &MainIo,
        window: &mut Window,
        desired_srcs: &[Option<&str>],
        desired_dst: Option<&str>,
        avoid_dsts: &[&str],
        min_srcs: usize,
        require_dst: bool,
        prefer_mem_or_control: bool,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
        paths: &[ResidentPath<B>],
        context: &Context,
        smt_timeout: Duration,
    ) -> NodeOutcome<(Vec<u8>, Option<String>)> {
        let mut saw_unknown = false;
        let independent = desired_srcs.is_empty() && desired_dst.is_none();
        let matches = |idx: usize| {
            let sig = &self.signatures[idx];
            self.node_allowed(sig, io, isa)
                && sig.srcs.len().saturating_add(sig.implicit_srcs.len()) >= min_srcs
                && (!require_dst || !sig.dsts.is_empty() || !sig.implicit_dsts.is_empty())
                && desired_dst.is_none_or(|reg| {
                    sig.dsts
                        .first()
                        .map_or_else(|| sig.implicit_dsts.contains(reg), |role| role.domain.contains_key(reg))
                })
                && desired_srcs.iter().enumerate().all(|(slot, want)| {
                    want.is_none_or(|reg| {
                        sig.srcs
                            .get(slot)
                            .map_or_else(|| sig.implicit_srcs.contains(reg), |role| role.domain.contains_key(reg))
                    })
                })
                && !sig.implicit_dsts.iter().any(|reg| avoid_dsts.contains(&reg.as_str()))
        };

        // 只访问预建桶。判断簇是否可用时在首条匹配路径处停止，不复制路径表。
        let mut clusters: Vec<_> = self
            .cluster_index
            .iter()
            .filter(|(key, _)| !independent || window.burst.is_none_or(|burst| burst == **key))
            .filter(|(_, clauses)| clauses.values().flatten().copied().any(matches))
            .collect();
        clusters.shuffle(rng);
        let previous = window.clusters.last().copied().or(window.main);
        clusters.sort_by_key(|(key, _)| match window.strategy {
            WindowStrategy::SameClusterBurst if independent => u8::from(Some(**key) != window.main),
            WindowStrategy::CrossClusterMix => match previous {
                Some(prev) if prev == **key => 2,
                Some(prev) if prev.primary_dst_bank == key.primary_dst_bank || key.primary_dst_bank.is_none() => 1,
                _ => 0,
            },
            _ => 0,
        });

        for (&key, clauses) in clusters {
            let mut buckets: Vec<_> = clauses.iter().collect();
            buckets.shuffle(rng);
            // 先换子句，再换同一子句内的路径。仅在所有新路径均不可用时重复。
            // 新子句优先级高于系统副作用偏好：同簇中尚未使用的普通子句不能被已用的副作用子句遮蔽。
            for priority in 0..3 {
                for special in [true, false] {
                    if special && !prefer_mem_or_control {
                        continue;
                    }
                    for &(clause, bucket) in &buckets {
                        let used = window.paths.iter().any(|&i| self.signatures[i].clause_id == *clause);
                        if used != (priority != 0) {
                            continue;
                        }
                        let start = rng.next_u64() as usize % bucket.len();
                        for &idx in bucket[start..].iter().chain(&bucket[..start]) {
                            let sig = &self.signatures[idx];
                            if window.paths.contains(&idx) != (priority == 2)
                                || (prefer_mem_or_control && sig.has_mem_or_control() != special)
                                || !matches(idx)
                            {
                                continue;
                            }
                            let variant = (rng.next_u64() & 3) as u8;
                            let (bytes, dst) = match self.materialize_node(
                                idx,
                                desired_srcs,
                                desired_dst,
                                avoid_dsts,
                                variant,
                                isa,
                                rng,
                                paths,
                                context,
                                smt_timeout,
                            ) {
                                NodeOutcome::Ready(done) => done,
                                NodeOutcome::Unsat => continue,
                                NodeOutcome::Unknown => {
                                    saw_unknown = true;
                                    continue;
                                }
                                NodeOutcome::Cancelled => return NodeOutcome::Cancelled,
                                NodeOutcome::SolverError(err) => return NodeOutcome::SolverError(err),
                            };
                            // 缓存只含编码，不能复用上个样本的扩展判定。
                            if !isa.shadow_encoding_allowed(sample, &bytes) {
                                continue;
                            }
                            if independent && window.strategy == WindowStrategy::SameClusterBurst {
                                window.burst = Some(key);
                            }
                            window.paths.push(idx);
                            window.clusters.push(key);
                            window.roles.push(if independent {
                                "independent"
                            } else if desired_dst.is_some() {
                                "write"
                            } else {
                                "read"
                            });
                            return NodeOutcome::Ready((bytes, dst));
                        }
                    }
                }
            }
        }
        if saw_unknown {
            NodeOutcome::Unknown
        } else {
            NodeOutcome::Unsat
        }
    }

    /// 对早陷入路径（`!can_retire` 且存在继承的语法目的寄存器槽位），若当前 `dst` 为硬连线零寄存器，
    /// 通过父路径的纯编码隔离求解器将其原生重求解为合法非零寄存器并同步 `$instruction` / `$encoding`。
    #[allow(clippy::too_many_arguments)]
    fn rematerialize_early_trap_dst(
        &self,
        candidate: &mut Sample,
        slots: FlushSlots,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
        paths: &[ResidentPath<B>],
        context: &Context,
        smt_timeout: Duration,
    ) -> NodeOutcome<bool> {
        let Some(sig) = self.signature_for(&candidate.clause_id, candidate.path_signature) else {
            return NodeOutcome::Ready(false);
        };
        let sample_wrote_arch_reg =
            candidate.checks.written_registers.iter().any(|r| isa.classify_register(r).is_some());
        if !slots.is_sync_trap || sample_wrote_arch_reg {
            return NodeOutcome::Ready(false);
        }
        let Some(dst_role) = sig.dsts.first() else {
            return NodeOutcome::Ready(false);
        };
        if sig.srcs.iter().any(|s| s.sym == dst_role.sym) {
            return NodeOutcome::Ready(false);
        }
        let Some(inst_json) = candidate.pre_registers.get("$instruction") else {
            return NodeOutcome::Ready(false);
        };
        let Some(cur_bits) = extract_json_bits(inst_json, &dst_role.field_path) else {
            return NodeOutcome::Ready(false);
        };
        if !dst_role.reverse_domain.get(cur_bits).is_some_and(|r| isa.is_zero_register(r)) {
            return NodeOutcome::Ready(false);
        }
        let non_zero: Vec<(&String, &String)> =
            dst_role.domain.iter().filter(|(reg, _)| !isa.is_zero_register(reg)).collect();
        if non_zero.is_empty() {
            return NodeOutcome::Ready(false);
        }
        let (_, new_bits) = non_zero[(rng.next_u64() as usize) % non_zero.len()];
        let mut exprs = Vec::with_capacity(sig.all_inst_leaves.len());
        for (field_path, sym, ty) in &sig.all_inst_leaves {
            if *sym == dst_role.sym {
                exprs.push(Exp::Eq(
                    Box::new(Exp::Var(*sym)),
                    Box::new(Exp::Bits64(B64::new(parse_msb_bits(new_bits), dst_role.width))),
                ));
                continue;
            }
            let Some(node) = extract_json_node(inst_json, field_path) else {
                return NodeOutcome::Ready(false);
            };
            match ty {
                Ty::BitVec(w) => {
                    let Some(bits) = node.get("bits").and_then(Value::as_str) else {
                        return NodeOutcome::Ready(false);
                    };
                    if bits.len() != *w as usize || *w == 0 || *w > 64 {
                        return NodeOutcome::Ready(false);
                    }
                    exprs.push(Exp::Eq(
                        Box::new(Exp::Var(*sym)),
                        Box::new(Exp::Bits64(B64::new(parse_msb_bits(bits), *w))),
                    ));
                }
                Ty::Bool => {
                    let Some(flag) = node.get("bool").and_then(Value::as_bool) else {
                        return NodeOutcome::Ready(false);
                    };
                    exprs.push(Exp::Eq(Box::new(Exp::Var(*sym)), Box::new(Exp::Bool(flag))));
                }
                _ => return NodeOutcome::Ready(false),
            }
        }
        let resident = &paths[sig.path_index];
        let point = self.encoding_checkpoints[sig.path_index].as_ref().unwrap_or(&resident.checkpoint);
        let new_enc = {
            let mut solver = Solver::from_checkpoint(context, point.clone());
            assert_eq!(solver.transaction_depth(), 0, "早陷入目的寄存器重求解必须在顶层事务外发起");
            let tx = solver.start_transaction();
            for e in exprs {
                solver.assert(e);
            }
            let new_enc = check_sat_and_extract_encoding(&resident.path, &mut solver, isa, smt_timeout, "早陷入重求解");
            solver.rollback_transaction(tx);
            new_enc
        };
        let enc_bytes = match new_enc {
            MaterializeOutcome::Sat(bytes) => bytes,
            MaterializeOutcome::Unsat => return NodeOutcome::Ready(false),
            MaterializeOutcome::Cancelled => return NodeOutcome::Cancelled,
            MaterializeOutcome::Unknown => return NodeOutcome::Unknown,
            MaterializeOutcome::SolverError(err) => return NodeOutcome::SolverError(err),
        };
        let Some(enc_bits) = isa.encoding_le_bytes_to_bitstring(&enc_bytes) else {
            return NodeOutcome::Ready(false);
        };
        if let Some(inst_mut) = candidate.pre_registers.get_mut("$instruction") {
            if set_json_bits(inst_mut, &dst_role.field_path, new_bits) {
                candidate.pre_registers.insert("$encoding".into(), serde_json::json!({"bits": enc_bits}));
                return NodeOutcome::Ready(true);
            }
        }
        NodeOutcome::Ready(false)
    }

    /// 返回候选样本、阴影规格、是否重求解了主指令以及本次窗口的统计信息。
    #[allow(clippy::too_many_arguments)]
    pub fn synthesize_or_grow<R: RngCore + ?Sized>(
        &self,
        parent: &Sample,
        slots: FlushSlots,
        novelty_credit: usize,
        config: ShadowGrowthConfig,
        isa: &dyn Isa,
        rng: &mut R,
        paths: &[ResidentPath<B>],
        context: &Context,
        smt_timeout: Duration,
    ) -> ShadowSynthesizeOutcome {
        self.synthesize_impl(parent, slots, novelty_credit, config, isa, rng, paths, context, smt_timeout, false)
    }

    /// 消融对照（RandomShadow）：与原生 `synthesize_or_grow` 共享完全相同的四种拓扑、主体长度分布、
    /// 前缀间距、增量生长决策与前导保留逻辑，仅在节点操作数依赖构造方式上退化为无约束随机合法节点。
    #[cfg(feature = "fuzz-ablation")]
    #[allow(clippy::too_many_arguments)]
    pub fn synthesize_random(
        &self,
        parent: &Sample,
        slots: FlushSlots,
        novelty_credit: usize,
        config: ShadowGrowthConfig,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
        paths: &[ResidentPath<B>],
        context: &Context,
        smt_timeout: Duration,
    ) -> ShadowSynthesizeOutcome {
        self.synthesize_impl(parent, slots, novelty_credit, config, isa, rng, paths, context, smt_timeout, true)
    }

    #[allow(clippy::too_many_arguments)]
    fn synthesize_impl<R: RngCore + ?Sized>(
        &self,
        parent: &Sample,
        slots: FlushSlots,
        novelty_credit: usize,
        config: ShadowGrowthConfig,
        isa: &dyn Isa,
        rng: &mut R,
        paths: &[ResidentPath<B>],
        context: &Context,
        smt_timeout: Duration,
        random_operands: bool,
    ) -> ShadowSynthesizeOutcome {
        if !(slots.fallthrough || slots.untaken_target) || self.cluster_index.is_empty() {
            return ShadowSynthesizeOutcome::NoCandidate;
        }
        let mut candidate = parent.clone();
        let rematerialized = if random_operands {
            false
        } else {
            match self.rematerialize_early_trap_dst(&mut candidate, slots, isa, rng, paths, context, smt_timeout) {
                NodeOutcome::Ready(done) => done,
                NodeOutcome::Unsat => false,
                NodeOutcome::Cancelled => return ShadowSynthesizeOutcome::Cancelled,
                NodeOutcome::Unknown => return ShadowSynthesizeOutcome::Unknown,
                NodeOutcome::SolverError(err) => return ShadowSynthesizeOutcome::SolverError(err),
            }
        };
        let io = self.extract_main_io(&candidate, isa);
        let main = self.signature_for(&candidate.clause_id, candidate.path_signature).map(|s| s.cluster_key(isa));
        let strategy =
            if rng.next_u64() & 1 == 0 { WindowStrategy::SameClusterBurst } else { WindowStrategy::CrossClusterMix };
        let mut window = Window::new(strategy, main);
        let anchor =
            io.dsts.first().or_else(|| io.srcs.first()).or_else(|| io.preserved.first()).map(|(_, reg)| reg.as_str());
        let mut saw_unknown = false;
        let mut pick = |srcs: &[Option<&str>], dst: Option<&str>, avoid: &[&str], special: bool, rng: &mut R| {
            let min_srcs = srcs.iter().filter(|s| s.is_some()).count();
            let require_dst = dst.is_some();
            let (srcs, dst, avoid) = if random_operands { (&[][..], None, &[][..]) } else { (srcs, dst, avoid) };
            self.pick_and_materialize_with_shape(
                &candidate,
                &io,
                &mut window,
                srcs,
                dst,
                avoid,
                min_srcs,
                require_dst,
                special,
                isa,
                rng,
                paths,
                context,
                smt_timeout,
            )
        };
        macro_rules! try_pick {
            ($expr:expr) => {
                match $expr {
                    NodeOutcome::Ready(val) => Some(val),
                    NodeOutcome::Unsat => None,
                    NodeOutcome::Unknown => {
                        saw_unknown = true;
                        None
                    }
                    NodeOutcome::Cancelled => return ShadowSynthesizeOutcome::Cancelled,
                    NodeOutcome::SolverError(err) => return ShadowSynthesizeOutcome::SolverError(err),
                }
            };
        }

        let (max_len, max_prefix) = compute_growth_limits(config, novelty_credit);
        let length_plan = plan_window_length(rng, max_len, max_prefix, strategy == WindowStrategy::CrossClusterMix);
        let mut sequence = Vec::with_capacity(max_len);
        let mut inherited = 0;
        let mut topology = "independent";

        // 增量生长只统计本次新选的节点，父本字节没有可验证的路径编号。
        if let Some(prev) = parent.shadow.as_ref().filter(|_| config.allow_incremental_grow) {
            let base = if slots.fallthrough { &prev.fallthrough } else { &prev.untaken_target };
            if !base.is_empty()
                && base.len() < config.max_len
                && rng.next_u64() & 1 == 0
                && base.iter().all(|bytes| isa.shadow_encoding_allowed(&candidate, bytes))
            {
                let mode = rng.next_u64() % 3;
                let add = if mode == 2 { 1 } else { 1 + (rng.next_u64() & 1) as usize };
                let mut current = anchor.map(str::to_owned);
                for _ in 0..add.min(config.max_len - base.len()) {
                    let node = match current.as_deref() {
                        Some(reg) if mode != 0 => pick(&[Some(reg)], None, &[reg], mode == 2, rng),
                        _ => pick(&[], None, anchor.as_slice(), false, rng),
                    };
                    let Some((bytes, dst)) = try_pick!(node) else { break };
                    sequence.push(bytes);
                    current = dst.filter(|r| !isa.is_zero_register(r));
                }
                if sequence.is_empty() {
                    return if saw_unknown {
                        ShadowSynthesizeOutcome::Unknown
                    } else {
                        ShadowSynthesizeOutcome::NoCandidate
                    };
                }
                inherited = base.len();
                // 父窗口没有可恢复的路径编号与依赖边，拼接后不得继续声称 linear/diamond 等拓扑。
                topology = "unverified_incremental";
                if mode == 0 {
                    sequence.extend_from_slice(base);
                } else {
                    sequence.splice(0..0, base.iter().cloned());
                }
            }
        }

        if inherited == 0 {
            let plan = match rng.next_u64() % 6 {
                0 | 1 => HazardTopology::LinearRaw,
                2 | 3 => HazardTopology::DiamondRaw,
                4 => HazardTopology::PreservedWaw,
                _ => HazardTopology::WarAndControl,
            };
            for _ in 0..length_plan.prefix_spacing {
                let Some((bytes, _)) = try_pick!(pick(&[], None, anchor.as_slice(), false, rng)) else { break };
                sequence.push(bytes);
            }

            // 在物化主体前锁定共同的拓扑、主体长度预算与尾节点总长度，避免 RandomShadow 与原生模式长度分布漂移。
            let body_target = length_plan.target_len.saturating_sub(sequence.len());
            if let Some(reg) = anchor {
                match plan {
                    HazardTopology::LinearRaw | HazardTopology::DiamondRaw => {
                        let depth = body_target.min(6);
                        let mut current = reg.to_owned();
                        for step in 0..depth {
                            let diamond = step == 1 && plan == HazardTopology::DiamondRaw && current != reg;
                            let mut pair = [Some(current.as_str()), Some(reg)];
                            if diamond && rng.next_u64() & 1 == 0 {
                                pair.swap(0, 1);
                            }
                            let srcs = if diamond { &pair[..] } else { &pair[..1] };
                            let Some((bytes, dst)) = try_pick!(pick(srcs, None, &[reg, &current], false, rng)) else {
                                break;
                            };
                            sequence.push(bytes);
                            if diamond {
                                topology = HazardTopology::DiamondRaw.as_str();
                            } else if topology == "independent" && (step != 0 || !io.dsts.is_empty()) {
                                topology = HazardTopology::LinearRaw.as_str();
                            }
                            let Some(next) = dst.filter(|r| !isa.is_zero_register(r)) else { break };
                            current = next;
                        }
                    }
                    HazardTopology::PreservedWaw => {
                        let mut targets = vec![reg];
                        if !io.preserved.is_empty() {
                            for _ in 0..1 + rng.next_u64() % 3 {
                                let target = io.preserved.choose(rng).unwrap().1.as_str();
                                if !targets.contains(&target) {
                                    targets.push(target);
                                }
                            }
                        }
                        for target in targets {
                            if sequence.len() >= length_plan.target_len {
                                break;
                            }
                            if let Some((bytes, _)) = try_pick!(pick(&[], Some(target), &[], false, rng)) {
                                sequence.push(bytes);
                                topology = plan.as_str();
                            }
                        }
                    }
                    HazardTopology::WarAndControl => {
                        let target = io.srcs.first().map_or(reg, |(_, src)| src.as_str());
                        if sequence.len() < length_plan.target_len {
                            if let Some((bytes, _)) = try_pick!(pick(&[Some(target)], None, &[target], false, rng)) {
                                sequence.push(bytes);
                                if io.dsts.iter().any(|(_, reg)| reg == target) {
                                    topology = HazardTopology::LinearRaw.as_str();
                                }
                                if sequence.len() < length_plan.target_len {
                                    if let Some((bytes, _)) = try_pick!(pick(&[], Some(target), &[], false, rng)) {
                                        sequence.push(bytes);
                                        topology = plan.as_str();
                                    }
                                }
                            }
                        }
                        if sequence.len() < length_plan.target_len {
                            if let Some((bytes, _)) = try_pick!(pick(&[], None, &[], true, rng)) {
                                sequence.push(bytes);
                            }
                        }
                    }
                }
            }

            // 约束不满足时仅补独立节点，不把独立节点计为依赖边。
            while sequence.len() < length_plan.target_len {
                let Some((bytes, _)) = try_pick!(pick(&[], None, &[], false, rng)) else { break };
                sequence.push(bytes);
            }
        }
        if sequence.is_empty() {
            return if saw_unknown { ShadowSynthesizeOutcome::Unknown } else { ShadowSynthesizeOutcome::NoCandidate };
        }
        let spec = ShadowSpec {
            topology: if random_operands { "random_shadow" } else { topology }.to_owned(),
            prelude: parent.shadow.as_ref().map(|s| s.prelude.clone()).unwrap_or_default(),
            fallthrough: if slots.fallthrough { sequence.clone() } else { Vec::new() },
            untaken_target: if slots.untaken_target { sequence } else { Vec::new() },
            ..Default::default()
        };
        let full_window_len = spec.fallthrough.len().max(spec.untaken_target.len());
        let stats = window.stats(inherited, full_window_len);
        ShadowSynthesizeOutcome::Synthesized(candidate, spec, rematerialized, stats)
    }

    /// 兼容入口：以默认自动生长配置为具备冲刷槽位的父样本合成原生数据冒险阴影序列。
    #[cfg(test)]
    pub fn synthesize(
        &self,
        parent: &Sample,
        slots: FlushSlots,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
        paths: &[ResidentPath<B>],
        context: &mut isla_lib::smt::ManagedContext,
    ) -> Option<ShadowSpec> {
        context.with_context(|ctx| {
            match self.synthesize_or_grow(
                parent,
                slots,
                0,
                ShadowGrowthConfig::default(),
                isa,
                rng,
                paths,
                ctx,
                Duration::from_secs(5),
            ) {
                ShadowSynthesizeOutcome::Synthesized(_, spec, _, _) => Some(spec),
                _ => None,
            }
        })
    }
}

pub enum ShadowSynthesizeOutcome {
    Synthesized(Sample, ShadowSpec, bool, Value),
    NoCandidate,
    Cancelled,
    Unknown,
    SolverError(String),
}

enum NodeOutcome<T> {
    Ready(T),
    Unsat,
    Cancelled,
    Unknown,
    SolverError(String),
}

fn compute_growth_limits(config: ShadowGrowthConfig, novelty_credit: usize) -> (usize, usize) {
    let max_len = if config.allow_incremental_grow {
        (config.initial_max_len + novelty_credit.saturating_mul(2)).min(config.max_len).max(2)
    } else {
        config.initial_max_len.min(config.max_len).max(2)
    };
    let max_prefix = if config.allow_incremental_grow {
        (config.initial_max_prefix + novelty_credit.saturating_mul(2)).min(config.max_prefix)
    } else {
        config.initial_max_prefix.min(config.max_prefix)
    };
    (max_len, max_prefix)
}

#[derive(Debug)]
enum MaterializeOutcome {
    Sat(Vec<u8>),
    Unsat,
    Cancelled,
    Unknown,
    #[allow(dead_code)]
    SolverError(String),
}

enum ExtractError {
    Exec(isla_lib::error::ExecError),
    MissingEncoding,
    InvalidEncoding,
}

#[cfg(test)]
thread_local! {
    static TEST_EXPIRE_EXTRACT_TIMEOUT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn extract_encoding_bytes<B: BV>(
    path: &SamplePath<B>,
    solver: &mut Solver<B>,
    isa: &dyn Isa,
) -> Result<Vec<u8>, ExtractError> {
    let run = || {
        let enc_val = path.pre.get("$encoding").ok_or(ExtractError::MissingEncoding)?;
        if let Val::Bits(bits) = enc_val {
            return isa.encoding_word_to_le_bytes(bits.lower_u64(), bits.len()).ok_or(ExtractError::InvalidEncoding);
        }
        let mut model = Model::new(solver);
        model.set_complete_model(true);
        let exp = match enc_val {
            Val::Guarded(..) | Val::SymBits { .. } => {
                let concrete = model.get_val(enc_val).map_err(ExtractError::Exec)?;
                if let Val::Bits(bits) = concrete {
                    return isa
                        .encoding_word_to_le_bytes(bits.lower_u64(), bits.len())
                        .ok_or(ExtractError::InvalidEncoding);
                }
                let sym_exp = smt_value(&concrete, SourceLoc::unknown()).map_err(ExtractError::Exec)?;
                model.get_exp(&sym_exp).map_err(ExtractError::Exec)?.unwrap_exp()
            }
            _ => {
                let sym_exp = smt_value(enc_val, SourceLoc::unknown()).map_err(ExtractError::Exec)?;
                model.get_exp(&sym_exp).map_err(ExtractError::Exec)?.unwrap_exp()
            }
        };
        match &exp {
            Exp::Bits64(bits) => {
                isa.encoding_word_to_le_bytes(bits.lower_u64(), bits.len()).ok_or(ExtractError::InvalidEncoding)
            }
            Exp::Bits(bits) if isa.is_valid_shadow_encoding_width(bits.len() as u32) => {
                let word = bits.iter().enumerate().fold(0u64, |acc, (i, &b)| acc | (u64::from(b) << i));
                isa.encoding_word_to_le_bytes(word, bits.len() as u32).ok_or(ExtractError::InvalidEncoding)
            }
            _ => Err(ExtractError::InvalidEncoding),
        }
    };
    #[cfg(test)]
    if TEST_EXPIRE_EXTRACT_TIMEOUT.replace(false) {
        return isla_lib::smt::with_interruptible_timeout(Duration::ZERO, run);
    }
    run()
}

fn classify_materialize_query(
    query: Result<Option<MaterializeOutcome>, isla_lib::error::ExecError>,
) -> MaterializeOutcome {
    use isla_lib::error::{ExecError, SmtError};
    match query {
        Ok(Some(outcome)) => outcome,
        Ok(None)
        | Err(
            ExecError::Smt(
                SmtError::DeferredQuery { .. }
                | SmtError::Z3ResourceExhausted(_)
                | SmtError::Z3Timeout(_)
                | SmtError::Z3Unknown(_),
            )
            | ExecError::Unproven(
                SmtError::DeferredQuery { .. }
                | SmtError::Z3ResourceExhausted(_)
                | SmtError::Z3Timeout(_)
                | SmtError::Z3Unknown(_),
            ),
        ) => MaterializeOutcome::Unknown,
        Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => MaterializeOutcome::Cancelled,
        Err(e) => MaterializeOutcome::SolverError(e.to_string()),
    }
}

fn check_sat_and_extract_encoding<B: BV>(
    path: &SamplePath<B>,
    solver: &mut Solver<B>,
    isa: &dyn Isa,
    smt_timeout: Duration,
    label: &str,
) -> MaterializeOutcome {
    if smt_timeout.is_zero() {
        return MaterializeOutcome::Unknown;
    }
    let query = isla_lib::smt::with_interruptible_query(smt_timeout, || match solver.check_sat(SourceLoc::unknown()) {
        SmtResult::Sat => match extract_encoding_bytes(path, solver, isa) {
            Ok(bytes) => Ok(Some(MaterializeOutcome::Sat(bytes))),
            Err(ExtractError::Exec(err)) => Err(err),
            Err(ExtractError::MissingEncoding | ExtractError::InvalidEncoding) => {
                Ok(Some(MaterializeOutcome::SolverError(format!("{label}未能提取有效指令编码"))))
            }
        },
        SmtResult::Unsat => Ok(Some(MaterializeOutcome::Unsat)),
        SmtResult::Unproven(err) => Err(isla_lib::error::ExecError::Unproven(err)),
        SmtResult::Error(err) => Err(isla_lib::error::ExecError::Smt(err)),
    });
    classify_materialize_query(query)
}

fn materialize_on_solver<B: BV>(
    path: &SamplePath<B>,
    solver: &mut Solver<B>,
    bindings: &[(Sym, u32, u64)],
    imm_hint: Option<(Sym, u32, u64)>,
    isa: &dyn Isa,
    smt_timeout: Duration,
) -> MaterializeOutcome {
    assert_eq!(solver.transaction_depth(), 0, "阴影指令物化必须在顶层求解器事务外发起");
    let tx = solver.start_transaction();
    for &(sym, width, val) in bindings {
        solver.assert(Exp::Eq(Box::new(Exp::Var(sym)), Box::new(Exp::Bits64(B64::new(val, width)))));
    }
    let result = (|| -> MaterializeOutcome {
        if let Some((imm_sym, imm_w, imm_v)) = imm_hint {
            let sub = solver.start_transaction();
            solver.assert(Exp::Eq(Box::new(Exp::Var(imm_sym)), Box::new(Exp::Bits64(B64::new(imm_v, imm_w)))));
            let hint_outcome = check_sat_and_extract_encoding(path, solver, isa, smt_timeout, "阴影立即数偏好");
            solver.rollback_transaction(sub);
            match hint_outcome {
                MaterializeOutcome::Sat(bytes) => return MaterializeOutcome::Sat(bytes),
                MaterializeOutcome::Cancelled => return MaterializeOutcome::Cancelled,
                MaterializeOutcome::Unknown => return MaterializeOutcome::Unknown,
                MaterializeOutcome::SolverError(e) => return MaterializeOutcome::SolverError(e),
                // 仅在确定 UNSAT 时回退到无立即数偏好的基础查询。
                MaterializeOutcome::Unsat => {}
            }
        }
        check_sat_and_extract_encoding(path, solver, isa, smt_timeout, "阴影基础查询")
    })();
    solver.rollback_transaction(tx);
    debug_assert_eq!(solver.transaction_depth(), 0);
    result
}

#[cfg(test)]
mod tests;
