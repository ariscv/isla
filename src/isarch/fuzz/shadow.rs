//! 基于 Sail/Isla 原生 `$instruction` 符号操作数识别的投机冲刷阴影依赖图合成。
//! 不做任何机器码 5-bit 手工位域替换；所有阴影指令均经 `ResidentPath` 的 Sail `encdec` 约束物化。
//! 所有具体 ISA 寄存器域、退休判定、编码合法性与冲刷槽位均通过 `Isa` trait 查询，保持模型无关。
pub use crate::isarch::isa::RegBank;
use crate::isarch::{isa::Isa, resident::ResidentPath};
use isla_lib::{
    bitvector::{b64::B64, BV},
    executor::{
        samples::{Sample, SamplePath, ShadowSpec, Terminal},
        Atoms, Support,
    },
    ir::{BitsSegment, Name, SharedState, Val},
    primop_util::smt_value,
    smt::{
        smtlib::{Def, Exp, Ty},
        Checkpoint, Event, ManagedContext, Model, SmtResult, Solver, Sym,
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
    /// 架构寄存器名（如 `"x8"`、`"x31"`、`"f4"`、`"vr2"`） -> MSB 优先位串（如 `"000"`、`"11111"`）。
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

/// 阴影前导间距与依赖链长度的可配置自动生长参数，避免写死固定拍数窗口。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShadowGrowthConfig {
    pub initial_max_len: usize,
    pub max_len: usize,
    pub initial_max_prefix: usize,
    pub max_prefix: usize,
    pub allow_incremental_grow: bool,
}

impl Default for ShadowGrowthConfig {
    fn default() -> Self {
        Self { initial_max_len: 6, max_len: 24, initial_max_prefix: 4, max_prefix: 16, allow_incremental_grow: true }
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
        cfg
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
pub struct FlushSlots {
    pub fallthrough: bool,
    pub untaken_target: bool,
    pub is_sync_trap: bool,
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
    match val {
        Val::Unit | Val::Bool(true) | Val::Symbolic(_) => true,
        Val::Ctor(name, _) => isa.outcome_ctor_can_retire(&decode_name(*name)),
        Val::Guarded(_, pair) => val_can_retire(&pair.0, decode_name, isa) || val_can_retire(&pair.1, decode_name, isa),
        Val::SymbolicCtor(_, choices) => {
            choices.iter().any(|(name, _)| isa.outcome_ctor_can_retire(&decode_name(*name)))
        }
        _ => true,
    }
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

/// 仅对具体常量与单变量别名做传播，保留复合算术/乘除子表达式的 SSA DAG 共享结构，杜绝树状内联爆炸。
fn build_leaf_subst(
    bindings: &HashMap<Sym, B64>,
    dependent_defs: &[(Sym, Exp<Sym>)],
) -> (HashMap<Sym, Exp<Sym>>, Vec<(Sym, Exp<Sym>)>) {
    let mut subst: HashMap<Sym, Exp<Sym>> = bindings.iter().map(|(&sym, &bv)| (sym, Exp::Bits64(bv))).collect();
    let mut folded_defs = Vec::with_capacity(dependent_defs.len());
    for (sym, def_exp) in dependent_defs {
        let evaluated = substitute_and_fold(def_exp, &subst);
        if is_atomic_exp(&evaluated) {
            subst.insert(*sym, evaluated.clone());
        }
        folded_defs.push((*sym, evaluated));
    }
    (subst, folded_defs)
}

fn collect_val_atoms_under<B: BV>(
    val: &Val<B>,
    subst: &HashMap<Sym, Exp<Sym>>,
    support: &mut Support,
    out: &mut Atoms,
) {
    match val {
        Val::Symbolic(sym) => {
            if let Some(exp) = subst.get(sym) {
                out.extend(support.collect(exp, None));
            } else {
                out.extend(support.collect(&Exp::Var(*sym), None));
            }
        }
        Val::MixedBits(segments) => {
            for seg in segments {
                if let BitsSegment::Symbolic(sym) = seg {
                    if let Some(exp) = subst.get(sym) {
                        out.extend(support.collect(exp, None));
                    } else {
                        out.extend(support.collect(&Exp::Var(*sym), None));
                    }
                }
            }
        }
        Val::SymBits { data, len, .. } => {
            for sym in [data, len] {
                if let Some(exp) = subst.get(sym) {
                    out.extend(support.collect(exp, None));
                } else {
                    out.extend(support.collect(&Exp::Var(*sym), None));
                }
            }
        }
        Val::Guarded(guard, pair) => {
            let guard_exp = subst.get(guard).cloned().unwrap_or(Exp::Var(*guard));
            match guard_exp {
                Exp::Bool(true) => collect_val_atoms_under(&pair.0, subst, support, out),
                Exp::Bool(false) => collect_val_atoms_under(&pair.1, subst, support, out),
                other => {
                    out.extend(support.collect(&other, None));
                    collect_val_atoms_under(&pair.0, subst, support, out);
                    collect_val_atoms_under(&pair.1, subst, support, out);
                }
            }
        }
        Val::SymbolicCtor(tag, choices) => {
            let tag_exp = subst.get(tag).cloned().unwrap_or(Exp::Var(*tag));
            if let Exp::Enum(member) = tag_exp {
                for (ctor, payload) in choices {
                    if ctor.to_smt::<Sym>() == Exp::Enum(member) {
                        collect_val_atoms_under(payload, subst, support, out);
                    }
                }
            } else {
                out.extend(support.collect(&tag_exp, None));
                for (_, payload) in choices {
                    collect_val_atoms_under(payload, subst, support, out);
                }
            }
        }
        Val::Struct(fields) => {
            for value in fields.values() {
                collect_val_atoms_under(value, subst, support, out);
            }
        }
        Val::Ctor(_, inner) => collect_val_atoms_under(inner, subst, support, out),
        Val::Vector(items) | Val::List(items) => {
            for item in items {
                collect_val_atoms_under(item, subst, support, out);
            }
        }
        Val::VectorPrefix { len, slots } => {
            if let Some(exp) = subst.get(len) {
                out.extend(support.collect(exp, None));
            } else {
                out.extend(support.collect(&Exp::Var(*len), None));
            }
            for item in slots {
                collect_val_atoms_under(item, subst, support, out);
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
    let mut dependent_defs = Vec::new();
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
            dependent_defs.push((*sym, exp.clone()));
        }
    }
    let mux_sym_ids: HashMap<u32, Sym> = mux_syms.iter().map(|&s| (s.as_u32(), s)).collect();
    let mut mux_support = Support::new(HashMap::new(), types.clone());
    let mut static_defs = definitions.clone();
    for s in &mux_syms {
        static_defs.remove(s);
    }
    let static_defs_ref = static_defs.clone();
    let mut static_support = Support::new(static_defs, types.clone());
    let mut support = Support::new(definitions, types);

    // 提取仅约束单个 $instruction 寄存器叶子的路径断言（例如 rd != 0、rd != 2、向量对齐约束）。
    let mut pure_leaf_assertions: HashMap<Sym, Vec<Exp<Sym>>> = HashMap::new();
    let leaf_by_id: HashMap<u32, Sym> = reg_leaves.iter().map(|l| (l.sym.as_u32(), l.sym)).collect();
    for assertion in &assertions {
        let atoms = support.collect(assertion, None);
        if atoms.is_empty() {
            continue;
        }
        let mut owner = None;
        let mut single = true;
        for (sym_id, _) in &atoms {
            match (owner, leaf_by_id.get(sym_id)) {
                (None, Some(&leaf_sym)) => owner = Some(leaf_sym),
                (Some(prev), Some(&leaf_sym)) if prev == leaf_sym => (),
                _ => {
                    single = false;
                    break;
                }
            }
        }
        if single {
            if let Some(leaf_sym) = owner {
                pure_leaf_assertions.entry(leaf_sym).or_default().push(assertion.clone());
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
            let (subst, _) = build_leaf_subst(&bindings, &dependent_defs);
            let ok = leaf_assertions.iter().all(|assertion| substitute_and_fold(assertion, &subst) != Exp::Bool(false));
            if ok {
                valid.push(v);
            }
        }
        valid
    };

    let mut guards_by_bank: BTreeMap<RegBank, Vec<(u8, String, Exp<Sym>, Atoms)>> = BTreeMap::new();
    for (name, guard) in &resident.path.register_write_guards {
        if *guard == Exp::Bool(false) {
            continue;
        }
        if let Some((bank, idx)) = isa.classify_register(name) {
            let atoms = support.collect(guard, None);
            guards_by_bank.entry(bank).or_default().push((idx, name.clone(), guard.clone(), atoms));
        }
    }
    for list in guards_by_bank.values_mut() {
        list.sort_by_key(|(idx, ..)| *idx);
    }

    // 步骤 1：识别显式目的寄存器槽位（dsts）与隐式写寄存器（implicit_dsts）。
    let mut dsts = Vec::new();
    let mut dst_syms_by_bank: BTreeMap<RegBank, HashSet<u32>> = BTreeMap::new();
    for leaf in &reg_leaves {
        let allowed = valid_leaf_values(leaf);
        if allowed.is_empty() {
            continue;
        }
        for (&bank, entries) in &guards_by_bank {
            let dependent_regs: Vec<_> = entries
                .iter()
                .filter(|(_, _, _, atoms)| atoms.iter().any(|(id, _)| *id == leaf.sym.as_u32()))
                .collect();
            if dependent_regs.is_empty() {
                continue;
            }
            let mut domain = BTreeMap::new();
            let mut inactive_bits = BTreeSet::new();
            for &v in &allowed {
                let bindings = HashMap::from([(leaf.sym, B64::new(v, leaf.width))]);
                let (subst, _) = build_leaf_subst(&bindings, &dependent_defs);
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
                if zero_bits.len() == leaf.width as usize && inactive_bits.contains(&zero_bits) {
                    domain.entry(zero_reg.into()).or_insert(zero_bits);
                }
            }
            if domain.len() >= 2 {
                let reverse_domain = domain.iter().map(|(k, v)| (v.clone(), k.clone())).collect();
                dst_syms_by_bank.entry(bank).or_default().insert(leaf.sym.as_u32());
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
        let explicit_ids = dst_syms_by_bank.get(&bank);
        for (_, name, guard, atoms) in entries {
            if *guard == Exp::Bool(false) {
                continue;
            }
            let controlled_by_explicit = explicit_ids.is_some_and(|ids| atoms.iter().any(|(id, _)| ids.contains(id)));
            if !controlled_by_explicit {
                implicit_dsts.insert(name.clone());
            }
        }
    }

    // 步骤 2：建立每个架构寄存器前态符号原子 -> 寄存器名的反向索引，识别显式源槽位（srcs）与隐式读寄存器。
    let mut atom_to_pre_reg: HashMap<(u32, Option<u32>), String> = HashMap::new();
    for (name, val) in &resident.path.pre {
        if isa.classify_register(name).is_some() {
            for sym in val.symbolic_variables() {
                for atom in support.collect(&Exp::Var(sym), None) {
                    atom_to_pre_reg.insert(atom, name.clone());
                }
            }
        }
    }

    let mut base_static_record_atoms = Atoms::new();
    let mut mux_record_conditions = Vec::new();
    for record in &resident.records {
        if mux_sym_ids.contains_key(&record.condition.as_u32()) {
            mux_record_conditions.push(record.condition);
        } else {
            for atom in static_support.collect(&Exp::Var(record.condition), None) {
                if mux_sym_ids.contains_key(&atom.0) || atom_to_pre_reg.contains_key(&atom) {
                    base_static_record_atoms.insert(atom);
                }
            }
        }
    }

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

    let mut read_regs_cache: HashMap<Vec<(u32, u64)>, BTreeSet<String>> = HashMap::new();
    let mut active_read_regs = |bindings: &HashMap<Sym, B64>| -> BTreeSet<String> {
        let mut cache_key: Vec<(u32, u64)> = bindings.iter().map(|(s, bv)| (s.as_u32(), bv.lower_u64())).collect();
        cache_key.sort_unstable();
        if let Some(cached) = read_regs_cache.get(&cache_key) {
            return cached.clone();
        }
        let (subst, folded_defs) = build_leaf_subst(bindings, &dependent_defs);
        let mux_defs: HashMap<Sym, Exp<Sym>> = folded_defs.into_iter().collect();
        let mut raw_atoms = base_static_record_atoms.clone();
        // 1. 活动访存事件的地址与存储数据
        for (index, event) in resident.path.memory.iter().enumerate() {
            if let Some(guard) = resident.path.memory_guards.get(&index) {
                if substitute_and_fold(guard, &subst) == Exp::Bool(false) {
                    continue;
                }
            }
            match event {
                Event::ReadMem { address, .. } => {
                    collect_val_atoms_under(address, &subst, &mut static_support, &mut raw_atoms)
                }
                Event::WriteMem { address, data, .. } => {
                    collect_val_atoms_under(address, &subst, &mut static_support, &mut raw_atoms);
                    collect_val_atoms_under(data, &subst, &mut static_support, &mut raw_atoms);
                }
                _ => (),
            }
        }
        // 2. 控制流与终态结果
        collect_val_atoms_under(&resident.path.result, &subst, &mut static_support, &mut raw_atoms);
        for value in &redirects {
            collect_val_atoms_under(value, &subst, &mut static_support, &mut raw_atoms);
        }
        for &cond_sym in &mux_record_conditions {
            let cond = subst.get(&cond_sym).cloned().unwrap_or(Exp::Var(cond_sym));
            raw_atoms.extend(static_support.collect(&cond, None));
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
                                Exp::Var(s) => mux_defs.get(s).or_else(|| static_defs_ref.get(s)),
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
                            raw_atoms.extend(static_support.collect(&cur_exp, None));
                            continue;
                        }
                    }
                    collect_val_atoms_under(effective_val, &subst, &mut static_support, &mut raw_atoms);
                }
            }
        }
        mux_support.reset_definitions(mux_defs);
        let mut expanded = Atoms::new();
        for (sym_id, bit) in raw_atoms {
            if let Some(&mux_sym) = mux_sym_ids.get(&sym_id) {
                expanded.extend(mux_support.collect(&Exp::Var(mux_sym), bit.map(|b| (b, b))));
            } else {
                expanded.insert((sym_id, bit));
            }
        }
        let result: BTreeSet<String> =
            expanded.into_iter().filter_map(|atom| atom_to_pre_reg.get(&atom).cloned()).collect();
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

    // 步骤 3：固定所有显式 src/dst 槽位后，仍然保留在活动读取集中的架构寄存器即为隐式源寄存器（如 c.lwsp 的 x2、掩码向量的 vr0）。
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

    let decode_name = |name: Name| zencode::decode(shared.symtab.to_str(name));
    for (sig, resident) in signatures.iter_mut().zip(paths) {
        if !sig.dsts.is_empty() && !sig.srcs.is_empty() {
            continue;
        }
        let key = (sig.clause_id.clone(), sig.ctor_name.clone());
        let Some(inst) = resident.path.pre.get("$instruction") else { continue };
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
    }

    signatures
}

pub struct ShadowCatalog<B: BV = B64> {
    pub signatures: Vec<ClauseIoSignature>,
    by_key: BTreeMap<(String, u64), usize>,
    cluster_index: BTreeMap<SemanticClusterKey, BTreeMap<String, Vec<usize>>>,
    encoding_checkpoints: Vec<Option<Checkpoint<B>>>,
    encoding_cache: Mutex<HashMap<(usize, Vec<(u32, u64)>, u8), Option<Vec<u8>>>>,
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
            by_key: BTreeMap::new(),
            cluster_index: BTreeMap::new(),
            encoding_checkpoints: Vec::new(),
            encoding_cache: Mutex::new(HashMap::new()),
        }
    }

    pub fn from_paths(paths: &[ResidentPath<B>], shared: &SharedState<B>, threads: usize, isa: &dyn Isa) -> Self {
        let t_start = std::time::Instant::now();
        let signatures = analyze_paths(paths, shared, threads, isa);
        let analyze_ms = t_start.elapsed().as_millis();
        let mut by_key = BTreeMap::new();
        let mut cluster_index = BTreeMap::<SemanticClusterKey, BTreeMap<String, Vec<usize>>>::new();
        let mut candidates = 0;
        let mut needs_encoding = vec![false; signatures.len()];
        for (index, sig) in signatures.iter().enumerate() {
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
        let encoding_checkpoints = if workers <= 1 || !needs_encoding.iter().any(|&v| v) {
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
        Self { signatures, by_key, cluster_index, encoding_checkpoints, encoding_cache: Mutex::new(HashMap::new()) }
    }

    pub fn has_candidates(&self) -> bool {
        !self.cluster_index.is_empty()
    }

    pub fn signature_for(&self, clause_id: &str, path_signature: u64) -> Option<&ClauseIoSignature> {
        self.by_key.get(&(clause_id.to_owned(), path_signature)).map(|&idx| &self.signatures[idx])
    }
}

/// 判定样本是否存在死路径流水线冲刷槽位（顺序落点 `fallthrough` 或未跳条件分支预测目标 `untaken_target`）。
pub fn flush_slots(sample: &Sample, isa: Option<&dyn Isa>) -> Option<FlushSlots> {
    let isa = isa?;
    let case = isa.generate_case(sample).ok()?;
    let (fallthrough, untaken_target, is_sync_trap) = isa.flush_slots_for_case(&case);
    (fallthrough || untaken_target).then_some(FlushSlots { fallthrough, untaken_target, is_sync_trap })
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
        context: &mut ManagedContext,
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
        match context
            .with_solver(point, |solver| materialize_on_solver(&resident.path, solver, &bindings_vec, imm_hint, isa))
        {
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
        context: &mut ManagedContext,
    ) -> NodeOutcome<(Vec<u8>, Option<String>)> {
        let min_srcs = desired_srcs.iter().filter(|s| s.is_some()).count();
        let require_dst = desired_dst.is_some();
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
            context,
        )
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
        context: &mut ManagedContext,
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
    fn rematerialize_early_trap_dst(
        &self,
        candidate: &mut Sample,
        slots: FlushSlots,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
        paths: &[ResidentPath<B>],
        context: &mut ManagedContext,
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
        let new_enc = context.with_isolated_solver(point, |solver| {
            assert_eq!(solver.transaction_depth(), 0, "早陷入目的寄存器重求解必须在顶层事务外发起");
            let tx = solver.start_transaction();
            for e in exprs {
                solver.assert(e);
            }
            let new_enc = match solver.check_sat(SourceLoc::unknown()) {
                SmtResult::Sat => match extract_encoding_bytes(&resident.path, solver, isa) {
                    Ok(bytes) => MaterializeOutcome::Sat(bytes),
                    Err(ExtractError::Cancelled) => MaterializeOutcome::Cancelled,
                    Err(ExtractError::MissingEncoding | ExtractError::InvalidEncoding) => {
                        MaterializeOutcome::SolverError("早陷入重求解未能提取有效指令编码".into())
                    }
                    Err(ExtractError::SolverError(e)) => MaterializeOutcome::SolverError(e),
                },
                SmtResult::Unsat => MaterializeOutcome::Unsat,
                SmtResult::Unproven(_) => MaterializeOutcome::Unknown,
                SmtResult::Error(isla_lib::error::SmtError::ProgramStopped) => MaterializeOutcome::Cancelled,
                SmtResult::Error(e) => MaterializeOutcome::SolverError(e.to_string()),
            };
            solver.rollback_transaction(tx);
            new_enc
        });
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
    pub fn synthesize_or_grow<R: RngCore + ?Sized>(
        &self,
        parent: &Sample,
        slots: FlushSlots,
        novelty_credit: usize,
        config: ShadowGrowthConfig,
        isa: &dyn Isa,
        rng: &mut R,
        paths: &[ResidentPath<B>],
        context: &mut ManagedContext,
    ) -> ShadowSynthesizeOutcome {
        self.synthesize_impl(parent, slots, novelty_credit, config, isa, rng, paths, context, false)
    }

    /// 消融对照（RandomShadow）：与原生 `synthesize_or_grow` 共享完全相同的四种拓扑、主体长度分布、
    /// 前缀间距、增量生长决策与前导保留逻辑，仅在节点操作数依赖构造方式上退化为无约束随机合法节点。
    #[cfg(feature = "fuzz-ablation")]
    pub fn synthesize_random(
        &self,
        parent: &Sample,
        slots: FlushSlots,
        novelty_credit: usize,
        config: ShadowGrowthConfig,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
        paths: &[ResidentPath<B>],
        context: &mut ManagedContext,
    ) -> ShadowSynthesizeOutcome {
        self.synthesize_impl(parent, slots, novelty_credit, config, isa, rng, paths, context, true)
    }

    fn synthesize_impl<R: RngCore + ?Sized>(
        &self,
        parent: &Sample,
        slots: FlushSlots,
        novelty_credit: usize,
        config: ShadowGrowthConfig,
        isa: &dyn Isa,
        rng: &mut R,
        paths: &[ResidentPath<B>],
        context: &mut ManagedContext,
        random_operands: bool,
    ) -> ShadowSynthesizeOutcome {
        if !(slots.fallthrough || slots.untaken_target) || self.cluster_index.is_empty() {
            return ShadowSynthesizeOutcome::NoCandidate;
        }
        let mut candidate = parent.clone();
        let rematerialized = if random_operands {
            false
        } else {
            match self.rematerialize_early_trap_dst(&mut candidate, slots, isa, rng, paths, context) {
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
        context: &mut ManagedContext,
    ) -> Option<ShadowSpec> {
        match self.synthesize_or_grow(parent, slots, 0, ShadowGrowthConfig::default(), isa, rng, paths, context) {
            ShadowSynthesizeOutcome::Synthesized(_, spec, _, _) => Some(spec),
            _ => None,
        }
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

enum MaterializeOutcome {
    Sat(Vec<u8>),
    Unsat,
    Cancelled,
    Unknown,
    #[allow(dead_code)]
    SolverError(String),
}

enum ExtractError {
    Cancelled,
    MissingEncoding,
    InvalidEncoding,
    SolverError(String),
}

fn extract_encoding_bytes<B: BV>(
    path: &SamplePath<B>,
    solver: &mut Solver<B>,
    isa: &dyn Isa,
) -> Result<Vec<u8>, ExtractError> {
    let enc_val = path.pre.get("$encoding").ok_or(ExtractError::MissingEncoding)?;
    if let Val::Bits(bits) = enc_val {
        return isa.encoding_word_to_le_bytes(bits.lower_u64(), bits.len()).ok_or(ExtractError::InvalidEncoding);
    }
    let mut model = Model::new(solver);
    model.set_complete_model(true);
    let map_exec_err = |err: isla_lib::error::ExecError| match err {
        isla_lib::error::ExecError::ProgramStopped
        | isla_lib::error::ExecError::Smt(isla_lib::error::SmtError::ProgramStopped) => ExtractError::Cancelled,
        other => ExtractError::SolverError(other.to_string()),
    };
    let exp = match enc_val {
        Val::Guarded(..) | Val::SymBits { .. } => {
            let concrete = model.get_val(enc_val).map_err(map_exec_err)?;
            if let Val::Bits(bits) = concrete {
                return isa
                    .encoding_word_to_le_bytes(bits.lower_u64(), bits.len())
                    .ok_or(ExtractError::InvalidEncoding);
            }
            let sym_exp = smt_value(&concrete, SourceLoc::unknown()).map_err(map_exec_err)?;
            model.get_exp(&sym_exp).map_err(map_exec_err)?.unwrap_exp()
        }
        _ => {
            let sym_exp = smt_value(enc_val, SourceLoc::unknown()).map_err(map_exec_err)?;
            model.get_exp(&sym_exp).map_err(map_exec_err)?.unwrap_exp()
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
}

fn materialize_on_solver<B: BV>(
    path: &SamplePath<B>,
    solver: &mut Solver<B>,
    bindings: &[(Sym, u32, u64)],
    imm_hint: Option<(Sym, u32, u64)>,
    isa: &dyn Isa,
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
            let hint_outcome = match solver.check_sat(SourceLoc::unknown()) {
                SmtResult::Sat => match extract_encoding_bytes(path, solver, isa) {
                    Ok(bytes) => MaterializeOutcome::Sat(bytes),
                    Err(ExtractError::Cancelled) => MaterializeOutcome::Cancelled,
                    Err(ExtractError::MissingEncoding | ExtractError::InvalidEncoding) => {
                        MaterializeOutcome::SolverError("阴影立即数偏好提取编码失败".into())
                    }
                    Err(ExtractError::SolverError(e)) => MaterializeOutcome::SolverError(e),
                },
                SmtResult::Unsat => MaterializeOutcome::Unsat,
                SmtResult::Unproven(_) => MaterializeOutcome::Unknown,
                SmtResult::Error(isla_lib::error::SmtError::ProgramStopped) => MaterializeOutcome::Cancelled,
                SmtResult::Error(e) => MaterializeOutcome::SolverError(e.to_string()),
            };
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
        match solver.check_sat(SourceLoc::unknown()) {
            SmtResult::Sat => match extract_encoding_bytes(path, solver, isa) {
                Ok(bytes) => MaterializeOutcome::Sat(bytes),
                Err(ExtractError::Cancelled) => MaterializeOutcome::Cancelled,
                Err(ExtractError::MissingEncoding | ExtractError::InvalidEncoding) => {
                    MaterializeOutcome::SolverError("阴影基础查询提取编码失败".into())
                }
                Err(ExtractError::SolverError(e)) => MaterializeOutcome::SolverError(e),
            },
            SmtResult::Unsat => MaterializeOutcome::Unsat,
            SmtResult::Unproven(_) => MaterializeOutcome::Unknown,
            SmtResult::Error(isla_lib::error::SmtError::ProgramStopped) => MaterializeOutcome::Cancelled,
            SmtResult::Error(e) => MaterializeOutcome::SolverError(e.to_string()),
        }
    })();
    solver.rollback_transaction(tx);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::{
        ir::{SharedState, Symtab},
        smt::{checkpoint, Config, Context},
    };
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;
    use serde_json::json;

    /// 构造带真实 Sail 风格符号 `$instruction`、`$encoding`、寄存器读写守卫及 `Ite` 读多路器的 `ResidentPath` 测试集：
    /// 0: 32-bit `ADD`（双 `%bv5` 源 `rs1`/`rs2` + `%bv5` 目的 `rd`）
    /// 1: 16-bit `C_ADDW`（`%bv3` 读改写 `rsd` 映射 `x8..x15` + `%bv3` 源 `rs2` 映射 `x8..x15`）
    /// 2: 16-bit `C_JALR`（`%bv5` 源 `rs1 != 0` + 隐式写 `x1`）
    /// 3: 32-bit `LOAD` 退休路径（`%bv12` 立即数 + `%bv5` `rs1` + `%bv5` `rd`）
    /// 4: 32-bit `LOAD` 同步异常路径（早陷入无寄存器写回，验证从同子句退休路径继承语法 `dst` `rd`）
    fn build_fixture_paths() -> (SharedState<'static, B64>, Vec<ResidentPath<B64>>) {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let intern = |symtab: &mut Symtab<'static>, raw: &str| {
            let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
            symtab.intern(encoded)
        };
        let ctor_add = intern(&mut symtab, "RTYPE");
        let ctor_c_addw = intern(&mut symtab, "C_ADDW");
        let ctor_c_jalr = intern(&mut symtab, "C_JALR");
        let ctor_load = intern(&mut symtab, "LOAD");
        let ctor_retire = intern(&mut symtab, "Retire_Success");
        let ctor_mem_exc = intern(&mut symtab, "Memory_Exception");
        let f_rs1 = intern(&mut symtab, "rs1");
        let f_rs2 = intern(&mut symtab, "rs2");
        let f_rd = intern(&mut symtab, "rd");
        let f_rsd = intern(&mut symtab, "rsd");
        let f_imm = intern(&mut symtab, "imm");
        let shared = SharedState::<B64>::empty(symtab);

        let mk_gpr_pre = |solver: &mut Solver<B64>| -> BTreeMap<String, (Sym, Val<B64>)> {
            (1..32u8)
                .map(|i| {
                    let s = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
                    (format!("x{i}"), (s, Val::Symbolic(s)))
                })
                .collect()
        };
        let mk_rx_mux =
            |solver: &mut Solver<B64>, idx_exp: Exp<Sym>, gprs: &BTreeMap<String, (Sym, Val<B64>)>| -> Sym {
                let mut mux = Exp::Bits64(B64::new(0, 64));
                for i in 1..32u8 {
                    let (pre_sym, _) = gprs[&format!("x{i}")];
                    mux = Exp::Ite(
                        Box::new(Exp::Eq(Box::new(idx_exp.clone()), Box::new(Exp::Bits64(B64::new(i as u64, 5))))),
                        Box::new(Exp::Var(pre_sym)),
                        Box::new(mux),
                    );
                }
                solver.define_const(mux, SourceLoc::unknown())
            };

        let ctx = Context::new(Config::new());
        let mut paths = Vec::new();

        // 0: RTYPE ADD (opcode 0x33): [7'b0, rs2(5), rs1(5), 3'b0, rd(5), 7'b0110011]
        {
            let mut solver = Solver::<B64>::new(&ctx);
            let gprs = mk_gpr_pre(&mut solver);
            let rs1 = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
            let rs2 = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
            let rd = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
            let expected_enc = Exp::Concat(
                Box::new(Exp::Bits64(B64::new(0, 7))),
                Box::new(Exp::Concat(
                    Box::new(Exp::Var(rs2)),
                    Box::new(Exp::Concat(
                        Box::new(Exp::Var(rs1)),
                        Box::new(Exp::Concat(
                            Box::new(Exp::Bits64(B64::new(0, 3))),
                            Box::new(Exp::Concat(Box::new(Exp::Var(rd)), Box::new(Exp::Bits64(B64::new(0x33, 7))))),
                        )),
                    )),
                )),
            );
            let enc = solver.define_const(expected_enc, SourceLoc::unknown());
            let v1 = mk_rx_mux(&mut solver, Exp::Var(rs1), &gprs);
            let v2 = mk_rx_mux(&mut solver, Exp::Var(rs2), &gprs);
            let sum =
                solver.define_const(Exp::Bvadd(Box::new(Exp::Var(v1)), Box::new(Exp::Var(v2))), SourceLoc::unknown());
            let mut pre = BTreeMap::new();
            let mut post = BTreeMap::new();
            let mut guards = BTreeMap::new();
            for i in 1..32u8 {
                let name = format!("x{i}");
                let (pre_s, pre_v) = gprs[&name].clone();
                let g_sym = solver.define_const(
                    Exp::Eq(Box::new(Exp::Var(rd)), Box::new(Exp::Bits64(B64::new(i as u64, 5)))),
                    SourceLoc::unknown(),
                );
                pre.insert(name.clone(), pre_v);
                post.insert(name.clone(), Val::Guarded(g_sym, Box::new((Val::Symbolic(sum), Val::Symbolic(pre_s)))));
                guards.insert(name, Exp::Var(g_sym));
            }
            guards.insert("fcsr".into(), Exp::Bool(false));
            guards.insert("vtype".into(), Exp::Bool(false));
            guards.insert("vl".into(), Exp::Bool(false));
            let inst = Val::Ctor(
                ctor_add,
                Box::new(Val::Struct(
                    [(f_rs1, Val::Symbolic(rs1)), (f_rs2, Val::Symbolic(rs2)), (f_rd, Val::Symbolic(rd))]
                        .into_iter()
                        .collect(),
                )),
            );
            pre.insert("$instruction".into(), inst);
            pre.insert("$encoding".into(), Val::Symbolic(enc));
            paths.push(ResidentPath {
                clause_id: "zRTYPE".into(),
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre,
                    post,
                    result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                    memory: Vec::new(),
                    memory_guards: BTreeMap::new(),
                    register_write_guards: guards,
                },
                records: Vec::new().into(),
                signature: 101,
                pure_definitions: Vec::new(),
            });
        }

        // 1: C_ADDW (%bv3 rsd, %bv3 rs2): [6'b100111, rsd(3), 2'b01, rs2(3), 2'b01]
        {
            let mut solver = Solver::<B64>::new(&ctx);
            let gprs = mk_gpr_pre(&mut solver);
            let rsd = solver.declare_const(Ty::BitVec(3), SourceLoc::unknown());
            let rs2 = solver.declare_const(Ty::BitVec(3), SourceLoc::unknown());
            let enc = solver.declare_const(Ty::BitVec(16), SourceLoc::unknown());
            let expected_enc = Exp::Concat(
                Box::new(Exp::Bits64(B64::new(0b100111, 6))),
                Box::new(Exp::Concat(
                    Box::new(Exp::Var(rsd)),
                    Box::new(Exp::Concat(
                        Box::new(Exp::Bits64(B64::new(0b01, 2))),
                        Box::new(Exp::Concat(Box::new(Exp::Var(rs2)), Box::new(Exp::Bits64(B64::new(0b01, 2))))),
                    )),
                )),
            );
            solver.assert(Exp::Eq(Box::new(Exp::Var(enc)), Box::new(expected_enc)));
            let rsd5 = Exp::Concat(Box::new(Exp::Bits64(B64::new(0b01, 2))), Box::new(Exp::Var(rsd)));
            let rs25 = Exp::Concat(Box::new(Exp::Bits64(B64::new(0b01, 2))), Box::new(Exp::Var(rs2)));
            let v1 = mk_rx_mux(&mut solver, rsd5.clone(), &gprs);
            let v2 = mk_rx_mux(&mut solver, rs25, &gprs);
            let sum =
                solver.define_const(Exp::Bvadd(Box::new(Exp::Var(v1)), Box::new(Exp::Var(v2))), SourceLoc::unknown());
            let mut pre = BTreeMap::new();
            let mut post = BTreeMap::new();
            let mut guards = BTreeMap::new();
            for i in 1..32u8 {
                let name = format!("x{i}");
                let (pre_s, pre_v) = gprs[&name].clone();
                pre.insert(name.clone(), pre_v.clone());
                if (8..16).contains(&i) {
                    let g_sym = solver.define_const(
                        Exp::Eq(Box::new(rsd5.clone()), Box::new(Exp::Bits64(B64::new(i as u64, 5)))),
                        SourceLoc::unknown(),
                    );
                    post.insert(
                        name.clone(),
                        Val::Guarded(g_sym, Box::new((Val::Symbolic(sum), Val::Symbolic(pre_s)))),
                    );
                    guards.insert(name, Exp::Var(g_sym));
                } else {
                    post.insert(name.clone(), pre_v);
                    guards.insert(name, Exp::Bool(false));
                }
            }
            let inst = Val::Ctor(
                ctor_c_addw,
                Box::new(Val::Struct([(f_rsd, Val::Symbolic(rsd)), (f_rs2, Val::Symbolic(rs2))].into_iter().collect())),
            );
            pre.insert("$instruction".into(), inst);
            pre.insert("$encoding".into(), Val::Symbolic(enc));
            paths.push(ResidentPath {
                clause_id: "zC_ADDW".into(),
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre,
                    post,
                    result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                    memory: Vec::new(),
                    memory_guards: BTreeMap::new(),
                    register_write_guards: guards,
                },
                records: Vec::new().into(),
                signature: 102,
                pure_definitions: Vec::new(),
            });
        }

        // 2: C_JALR (%bv5 rs1 != 0, 隐式写 x1): [4'b1001, rs1(5), 7'b0000010]
        {
            let mut solver = Solver::<B64>::new(&ctx);
            let gprs = mk_gpr_pre(&mut solver);
            let rs1 = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
            solver.assert(Exp::Neq(Box::new(Exp::Var(rs1)), Box::new(Exp::Bits64(B64::new(0, 5)))));
            let enc = solver.declare_const(Ty::BitVec(16), SourceLoc::unknown());
            let expected_enc = Exp::Concat(
                Box::new(Exp::Bits64(B64::new(0b1001, 4))),
                Box::new(Exp::Concat(Box::new(Exp::Var(rs1)), Box::new(Exp::Bits64(B64::new(0b0000010, 7))))),
            );
            solver.assert(Exp::Eq(Box::new(Exp::Var(enc)), Box::new(expected_enc)));
            let target_pc = mk_rx_mux(&mut solver, Exp::Var(rs1), &gprs);
            let link = solver.define_const(Exp::Bits64(B64::new(0x8000_1002, 64)), SourceLoc::unknown());
            let mut pre = BTreeMap::new();
            let mut post = BTreeMap::new();
            let mut guards = BTreeMap::new();
            for i in 1..32u8 {
                let name = format!("x{i}");
                let (_, pre_v) = gprs[&name].clone();
                pre.insert(name.clone(), pre_v.clone());
                if i == 1 {
                    post.insert(name.clone(), Val::Symbolic(link));
                    guards.insert(name, Exp::Bool(true));
                } else {
                    post.insert(name.clone(), pre_v);
                    guards.insert(name, Exp::Bool(false));
                }
            }
            let pre_npc = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
            pre.insert("nextPC".into(), Val::Symbolic(pre_npc));
            post.insert("nextPC".into(), Val::Symbolic(target_pc));
            pre.insert("$instruction".into(), Val::Ctor(ctor_c_jalr, Box::new(Val::Symbolic(rs1))));
            pre.insert("$encoding".into(), Val::Symbolic(enc));
            paths.push(ResidentPath {
                clause_id: "zC_JALR".into(),
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre,
                    post,
                    result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                    memory: Vec::new(),
                    memory_guards: BTreeMap::new(),
                    register_write_guards: guards,
                },
                records: Vec::new().into(),
                signature: 103,
                pure_definitions: Vec::new(),
            });
        }

        // 3 & 4: zLOAD 退休路径 (sig 104) 与 zLOAD 同步异常路径 (sig 105)
        for is_trap in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let gprs = mk_gpr_pre(&mut solver);
            let imm = solver.declare_const(Ty::BitVec(12), SourceLoc::unknown());
            let rs1 = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
            let rd = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
            let enc = solver.declare_const(Ty::BitVec(32), SourceLoc::unknown());
            let expected_enc = Exp::Concat(
                Box::new(Exp::Var(imm)),
                Box::new(Exp::Concat(
                    Box::new(Exp::Var(rs1)),
                    Box::new(Exp::Concat(
                        Box::new(Exp::Bits64(B64::new(0b001, 3))),
                        Box::new(Exp::Concat(Box::new(Exp::Var(rd)), Box::new(Exp::Bits64(B64::new(0x03, 7))))),
                    )),
                )),
            );
            solver.assert(Exp::Eq(Box::new(Exp::Var(enc)), Box::new(expected_enc)));
            let base = mk_rx_mux(&mut solver, Exp::Var(rs1), &gprs);
            let vaddr = solver.define_const(
                Exp::Bvadd(Box::new(Exp::Var(base)), Box::new(Exp::SignExtend(52, Box::new(Exp::Var(imm))))),
                SourceLoc::unknown(),
            );
            let mem_data = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
            let mut pre = BTreeMap::new();
            let mut post = BTreeMap::new();
            let mut guards = BTreeMap::new();
            for i in 1..32u8 {
                let name = format!("x{i}");
                let (pre_s, pre_v) = gprs[&name].clone();
                pre.insert(name.clone(), pre_v.clone());
                if !is_trap {
                    let g_sym = solver.define_const(
                        Exp::Eq(Box::new(Exp::Var(rd)), Box::new(Exp::Bits64(B64::new(i as u64, 5)))),
                        SourceLoc::unknown(),
                    );
                    post.insert(
                        name.clone(),
                        Val::Guarded(g_sym, Box::new((Val::Symbolic(mem_data), Val::Symbolic(pre_s)))),
                    );
                    guards.insert(name, Exp::Var(g_sym));
                } else {
                    post.insert(name.clone(), pre_v);
                    guards.insert(name, Exp::Bool(false));
                }
            }
            let inst = Val::Ctor(
                ctor_load,
                Box::new(Val::Struct(
                    [(f_imm, Val::Symbolic(imm)), (f_rs1, Val::Symbolic(rs1)), (f_rd, Val::Symbolic(rd))]
                        .into_iter()
                        .collect(),
                )),
            );
            pre.insert("$instruction".into(), inst);
            pre.insert("$encoding".into(), Val::Symbolic(enc));
            let result = if is_trap {
                Val::Ctor(ctor_mem_exc, Box::new(Val::Symbolic(vaddr)))
            } else {
                Val::Ctor(ctor_retire, Box::new(Val::Unit))
            };
            paths.push(ResidentPath {
                clause_id: "zLOAD".into(),
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre,
                    post,
                    result,
                    memory: Vec::new(),
                    memory_guards: BTreeMap::new(),
                    register_write_guards: guards,
                },
                records: Vec::new().into(),
                signature: if is_trap { 105 } else { 104 },
                pure_definitions: Vec::new(),
            });
        }

        (shared, paths)
    }

    #[test]
    fn 语义事实按有效访存和程序计数器变化独立分桶() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let (shared, mut paths) = build_fixture_paths();
        let read = Event::ReadMem {
            value: Val::Bits(B64::new(1, 16)),
            read_kind: Val::Unit,
            address: Val::Bits(B64::new(0, 64)),
            bytes: 2,
            tag_value: None,
            opts: Default::default(),
            region: "ram",
        };
        paths[0].path.memory.push(read.clone());
        paths[0].path.memory_guards.insert(0, Exp::Bool(false));
        paths[1].path.register_write_guards.insert("fcsr".into(), Exp::Bool(true));
        paths[3].path.memory.push(read);
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 2, &isa);
        let facts: Vec<_> =
            catalog.signatures.iter().map(|s| (s.has_memory, s.is_control_flow, s.has_system_effects)).collect();
        assert_eq!(
            facts,
            [
                (false, false, false),
                (false, false, true),
                (false, true, false),
                (true, false, false),
                (false, false, false)
            ]
        );
        let key = |has_memory, is_control_flow| SemanticClusterKey {
            primary_dst_bank: Some(RegBank::Gpr),
            has_memory,
            is_control_flow,
        };
        assert_eq!(
            catalog.cluster_index,
            BTreeMap::from([
                (key(false, false), BTreeMap::from([("zRTYPE".into(), vec![0]), ("zC_ADDW".into(), vec![1])])),
                (key(false, true), BTreeMap::from([("zC_JALR".into(), vec![2])])),
                (key(true, false), BTreeMap::from([("zLOAD".into(), vec![3])])),
            ])
        );
        assert_eq!(ShadowCatalog::from_paths(&paths, &shared, 1, &isa).cluster_index, catalog.cluster_index);
    }

    #[test]
    fn 固定种子同簇轮换子句和路径且跨堆混排不虚构依赖() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let (shared, mut paths) = build_fixture_paths();
        paths.truncate(2);
        let mut fixed = |name: &str, signature, word, dst: &str| {
            let mut path = paths[0].path.clone();
            path.pre = BTreeMap::from([
                ("$instruction".into(), Val::Unit),
                ("$encoding".into(), Val::Bits(B64::new(word, 32))),
            ]);
            path.post.clear();
            path.register_write_guards = BTreeMap::from([(dst.into(), Exp::Bool(true))]);
            paths.push(ResidentPath {
                clause_id: name.into(),
                signature,
                path,
                checkpoint: paths[0].checkpoint.clone(),
                records: Default::default(),
                pure_definitions: vec![],
            });
        };
        fixed("zRTYPE", 106, 0x0020_81b3, "x3");
        fixed("zFADD", 107, 0x0031_00d3, "f1");
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
        let gpr =
            SemanticClusterKey { primary_dst_bank: Some(RegBank::Gpr), has_memory: false, is_control_flow: false };
        let fpr = SemanticClusterKey { primary_dst_bank: Some(RegBank::Fpr), ..gpr };
        assert_eq!(catalog.cluster_index[&gpr]["zRTYPE"], [0, 2]);
        let mut sample = crate::isarch::fuzz::tests::example_sample();
        sample.pre_registers.insert("misa".into(), json!("0x24"));
        let mut ctx = ManagedContext::new(Config::for_model());

        // 已使用的系统副作用 C.ADDW 不得抢占同簇尚未使用的普通 RTYPE。
        sample.pre_registers.insert("mstatus".into(), json!("0x2000"));
        let io = catalog.extract_main_io(&sample, &isa);
        let mut priority_window = Window::new(WindowStrategy::SameClusterBurst, Some(gpr));
        priority_window.paths.push(1);
        priority_window.clusters.push(gpr);
        priority_window.roles.push("independent");
        let NodeOutcome::Ready(_) = catalog.pick_and_materialize(
            &sample,
            &io,
            &mut priority_window,
            &[],
            None,
            &[],
            true,
            &isa,
            &mut ChaCha8Rng::seed_from_u64(20261220),
            &paths,
            &mut ctx,
        ) else {
            panic!("预期成功生成阴影指令");
        };
        assert_eq!(*priority_window.paths.last().unwrap(), 0);

        for (strategy, status, expected) in [
            (WindowStrategy::SameClusterBurst, "0x2000", [gpr, gpr, gpr]),
            (WindowStrategy::CrossClusterMix, "0x2000", [fpr, gpr, fpr]),
            (WindowStrategy::CrossClusterMix, "0x0", [gpr, gpr, gpr]),
        ] {
            sample.pre_registers.insert("mstatus".into(), json!(status));
            let io = catalog.extract_main_io(&sample, &isa);
            let mut window = Window::new(strategy, Some(gpr));
            let mut rng = ChaCha8Rng::seed_from_u64(20261219);
            for _ in 0..3 {
                let NodeOutcome::Ready(_) = catalog.pick_and_materialize(
                    &sample,
                    &io,
                    &mut window,
                    &[],
                    None,
                    &[],
                    false,
                    &isa,
                    &mut rng,
                    &paths,
                    &mut ctx,
                ) else {
                    panic!("预期成功生成阴影指令");
                };
            }
            assert_eq!(window.clusters, expected);
            if expected == [gpr, gpr, gpr] {
                assert_eq!(window.paths.iter().copied().collect::<BTreeSet<_>>(), BTreeSet::from([0, 1, 2]));
                assert_eq!(
                    window.paths[..2].iter().map(|&i| paths[i].clause_id.as_str()).collect::<BTreeSet<_>>(),
                    BTreeSet::from(["zRTYPE", "zC_ADDW"])
                );
            }
            assert!(matches!(
                catalog.pick_and_materialize(
                    &sample,
                    &io,
                    &mut window,
                    &[Some("x5")],
                    Some("f1"),
                    &[],
                    false,
                    &isa,
                    &mut rng,
                    &paths,
                    &mut ctx
                ),
                NodeOutcome::Unsat
            ));
            assert_eq!(window.paths.len(), 3);
        }

        // 即使混排希望切换到 FPR，也只有 GPR 的 ADD 能读取 x5。
        sample.pre_registers.insert("mstatus".into(), json!("0x2000"));
        let io = catalog.extract_main_io(&sample, &isa);
        let mut window = Window::new(WindowStrategy::CrossClusterMix, Some(gpr));
        let mut rng = ChaCha8Rng::seed_from_u64(19);
        let NodeOutcome::Ready((add, dst)) = catalog.pick_and_materialize(
            &sample,
            &io,
            &mut window,
            &[Some("x5")],
            None,
            &[],
            false,
            &isa,
            &mut rng,
            &paths,
            &mut ctx,
        ) else {
            panic!("预期成功生成阴影指令");
        };
        let word = u32::from_le_bytes(add.try_into().unwrap());
        assert_eq!((word & 0x7f, (word >> 15) & 31), (0x33, 5));
        assert_eq!(dst, Some(format!("x{}", (word >> 7) & 31)));
        let NodeOutcome::Ready((fp, _)) = catalog.pick_and_materialize(
            &sample,
            &io,
            &mut window,
            &[],
            None,
            &[],
            false,
            &isa,
            &mut rng,
            &paths,
            &mut ctx,
        ) else {
            panic!("预期成功生成阴影指令");
        };
        assert_eq!(fp, 0x0031_00d3u32.to_le_bytes());
        assert_eq!(window.clusters, [gpr, fpr]);
        assert_eq!(window.roles, ["read", "independent"]);

        // 无主指令操作数时，两种策略都只能生成独立节点。
        sample.clause_id = "zRTYPE".into();
        sample.path_signature = 101;
        sample.pre_registers.insert("mstatus".into(), json!("0x2000"));
        let mut strategies = BTreeSet::new();
        let mut cross_cluster_mix_hits = 0;
        for seed in 0..8 {
            let ShadowSynthesizeOutcome::Synthesized(_, spec, _, stats) = catalog.synthesize_or_grow(
                &sample,
                FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
                0,
                ShadowGrowthConfig { initial_max_len: 2, ..Default::default() },
                &isa,
                &mut ChaCha8Rng::seed_from_u64(seed),
                &paths,
                &mut ctx,
            ) else {
                panic!("预期成功生成阴影指令");
            };
            assert_eq!(spec.topology, "independent");
            assert_eq!(stats["roles"], json!(["independent", "independent"]));
            let kinds: Vec<_> = spec.fallthrough.iter().map(|b| if b[0] & 127 == 0x53 { fpr } else { gpr }).collect();
            match stats["strategy"].as_str().unwrap() {
                "SameClusterBurst" => {
                    assert_eq!(kinds, [gpr, gpr]);
                    assert_eq!((stats["clusters"].as_u64(), stats["banks"].as_u64()), (Some(1), Some(1)));
                }
                "CrossClusterMix" => {
                    assert_eq!(kinds, [fpr, gpr]);
                    assert_eq!((stats["clusters"].as_u64(), stats["banks"].as_u64()), (Some(2), Some(2)));
                }
                other => panic!("未知窗口策略 {other}"),
            }
            strategies.insert(stats["strategy"].as_str().unwrap().to_owned());
        }
        assert_eq!(strategies, BTreeSet::from(["SameClusterBurst".to_owned(), "CrossClusterMix".to_owned()]));

        // 两条指令的窗口也应能同时容纳独立浮点节点和真实的整数依赖。
        sample.checks.written_registers.insert("x5".into());
        for seed in 0..8 {
            let ShadowSynthesizeOutcome::Synthesized(_, spec, _, stats) = catalog.synthesize_or_grow(
                &sample,
                FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
                0,
                ShadowGrowthConfig { initial_max_len: 2, ..Default::default() },
                &isa,
                &mut ChaCha8Rng::seed_from_u64(seed),
                &paths,
                &mut ctx,
            ) else {
                panic!("预期成功生成阴影指令");
            };
            if stats["strategy"] == "CrossClusterMix" {
                cross_cluster_mix_hits += 1;
                assert_eq!(stats["banks"], 2);
                assert_eq!(stats["roles"][0], "independent");
                assert_eq!(spec.fallthrough[0], 0x0031_00d3u32.to_le_bytes());
                assert_eq!(spec.fallthrough[1][0] & 0x7f, 0x33);
            }
        }
        assert_eq!(cross_cluster_mix_hits, 5);
    }

    #[test]
    fn native_operand_analysis_covers_bv5_compressed_bv3_implicit_x1_and_trap_dst_inheritance() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let (shared, paths) = build_fixture_paths();
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 2, &isa);

        // 0: zRTYPE
        let rtype = catalog.signature_for("zRTYPE", 101).unwrap();
        assert_eq!(rtype.dsts.len(), 1);
        assert_eq!(rtype.dsts[0].domain.len(), 32);
        assert_eq!(rtype.dsts[0].domain["x0"], "00000");
        assert_eq!(rtype.dsts[0].domain["x31"], "11111");
        assert_eq!(rtype.srcs.len(), 2);
        assert!(rtype.implicit_dsts.is_empty());

        // 1: zC_ADDW (%bv3 RMW rsd + %bv3 rs2)
        let c_addw = catalog.signature_for("zC_ADDW", 102).unwrap();
        assert_eq!(c_addw.dsts.len(), 1);
        assert_eq!(c_addw.dsts[0].domain.len(), 8);
        assert_eq!(c_addw.dsts[0].domain["x8"], "000");
        assert_eq!(c_addw.dsts[0].domain["x15"], "111");
        assert_eq!(c_addw.srcs.len(), 2, "C_ADDW 的 rsd 必须同时识别为源与目的槽位");
        assert_eq!(c_addw.srcs[0].domain["x8"], "000");
        assert_eq!(c_addw.srcs[1].domain["x15"], "111");

        // 2: zC_JALR (rs1 != 0 + 隐式写 x1)
        let c_jalr = catalog.signature_for("zC_JALR", 103).unwrap();
        assert!(c_jalr.dsts.is_empty());
        assert_eq!(c_jalr.implicit_dsts, BTreeSet::from(["x1".to_owned()]));
        assert_eq!(c_jalr.srcs.len(), 1);
        assert!(!c_jalr.srcs[0].domain.contains_key("x0"), "C_JALR 路径约束排除了 rs1 = x0");
        assert_eq!(c_jalr.srcs[0].domain.len(), 31);
        assert_eq!(c_jalr.srcs[0].domain["x1"], "00001");

        // 4: zLOAD SyncTrap 路径从同子句退休路径继承语法 dst `rd`
        let load_trap = catalog.signature_for("zLOAD", 105).unwrap();
        assert!(!load_trap.can_retire);
        assert_eq!(load_trap.srcs.len(), 1);
        assert_eq!(load_trap.dsts.len(), 1);
        assert_eq!(load_trap.dsts[0].domain["x31"], "11111");
    }

    #[test]
    fn 压缩目的槽位没有写回时不得假定零编码代表零寄存器() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let (shared, mut paths) = build_fixture_paths();
        let path = &mut paths[1].path;
        path.register_write_guards.insert("x8".into(), Exp::Bool(false));
        path.post.insert("x8".into(), path.pre["x8"].clone());
        let sig = analyze_single_path(1, &paths[1], &shared, &isa);
        assert_eq!(sig.dsts[0].domain["x9"], "001");
        assert!(!sig.dsts[0].reverse_domain.contains_key("000"));
    }

    #[test]
    fn 阴影编码求解失败后允许重试() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let (shared, paths) = build_fixture_paths();
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
        let encode = |managed: &mut ManagedContext| {
            catalog.materialize_node(
                0,
                &[Some("x1"), Some("x2")],
                Some("x3"),
                &[],
                0,
                &isa,
                &mut ChaCha8Rng::seed_from_u64(42),
                &paths,
                managed,
            )
        };
        let mut config = Config::for_model();
        config.solver_options.no_smt = true;
        assert!(matches!(encode(&mut ManagedContext::new(config)), NodeOutcome::Unknown | NodeOutcome::SolverError(_)));
        assert_eq!(catalog.encoding_cache.lock().unwrap().len(), 0);
        let NodeOutcome::Ready(result) = encode(&mut ManagedContext::new(Config::for_model())) else {
            panic!("预期重试后编码成功");
        };
        assert_eq!(result.1.as_deref(), Some("x3"));
        assert_eq!(catalog.encoding_cache.lock().unwrap().len(), 1);
    }

    #[cfg(feature = "fuzz-ablation")]
    #[test]
    fn 原生与随机阴影保留窗口统计且未决求解不报耗尽() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let (shared, paths) = build_fixture_paths();
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
        let mut parent = crate::isarch::fuzz::tests::example_sample();
        parent.checks.written_registers.insert("x5".into());
        let slots = FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: false };
        let config = ShadowGrowthConfig { initial_max_len: 2, ..Default::default() };
        let synthesize = |random, ctx: &mut ManagedContext| {
            let mut rng = ChaCha8Rng::seed_from_u64(19);
            if random {
                catalog.synthesize_random(&parent, slots, 0, config, &isa, &mut rng, &paths, ctx)
            } else {
                catalog.synthesize_or_grow(&parent, slots, 0, config, &isa, &mut rng, &paths, ctx)
            }
        };
        let mut no_smt = Config::for_model();
        no_smt.solver_options.no_smt = true;
        let mut ctx = ManagedContext::new(no_smt);
        for random in [false, true] {
            assert!(matches!(
                synthesize(random, &mut ctx),
                ShadowSynthesizeOutcome::Unknown | ShadowSynthesizeOutcome::SolverError(_)
            ));
        }
        assert!(catalog.encoding_cache.lock().unwrap().is_empty());
        let mut ctx = ManagedContext::new(Config::for_model());
        for random in [false, true] {
            let ShadowSynthesizeOutcome::Synthesized(_, spec, false, stats) = synthesize(random, &mut ctx) else {
                panic!("恢复求解后应合成完整窗口");
            };
            assert_eq!(spec.fallthrough.len(), 2);
            assert_eq!(stats["full_window_nodes"], 2);
            assert_eq!(stats["added_nodes"], 2);
            if random {
                assert_eq!(spec.topology, "random_shadow");
                assert_eq!(stats["roles"], json!(["independent", "independent"]));
            }
        }
    }

    #[test]
    fn synthesize_materializes_valid_sail_encodings_across_all_four_topologies() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let (shared, paths) = build_fixture_paths();
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 2, &isa);
        let mut cfg = Config::for_model();
        cfg.solver_options.memory.cache_jobs = 0;
        let mut ctx = ManagedContext::new(cfg);

        // 构造一个陷入的 zLOAD 父样本（语法目的寄存器 rd = x31，源寄存器 rs1 = x9）
        let mut parent = crate::isarch::fuzz::tests::example_sample();
        parent.clause_id = "zLOAD".into();
        parent.path_signature = 105;
        parent.pre_registers.insert(
            "$instruction".into(),
            json!({"ctor": "LOAD", "value": {"struct": {
                "imm": {"bits": "000000000100"},
                "rs1": {"bits": "01001"},
                "rd": {"bits": "11111"}
            }}}),
        );
        parent.checks.preserved_registers = BTreeSet::from(["x10".into(), "x12".into()]);

        let mut seen_topologies = BTreeSet::new();
        let mut rng = ChaCha8Rng::seed_from_u64(20261215);
        for _ in 0..32 {
            let spec = catalog
                .synthesize(
                    &parent,
                    FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
                    &isa,
                    &mut rng,
                    &paths,
                    &mut ctx,
                )
                .expect("必须成功合成阴影序列");
            assert!((2..=6).contains(&spec.fallthrough.len()));
            assert!(spec.untaken_target.is_empty());
            for insn in &spec.fallthrough {
                match insn.len() {
                    2 => {
                        let word = u16::from_le_bytes([insn[0], insn[1]]);
                        assert!(word != 0 && (word & 3) != 3);
                    }
                    4 => {
                        let word = u32::from_le_bytes([insn[0], insn[1], insn[2], insn[3]]);
                        assert!((word & 3) == 3 && (word & 31) != 31);
                    }
                    other => panic!("非法机器码字节数：{other}"),
                }
            }
            seen_topologies.insert(spec.topology);
        }
        assert_eq!(
            seen_topologies,
            BTreeSet::from([
                "linear_raw".to_owned(),
                "diamond_raw".to_owned(),
                "preserved_waw".to_owned(),
                "war_and_control".to_owned(),
            ])
        );

        // 验证经 path_cache TracePlan/TraceReader 往返后的检查点，以及无操作数 zECALL（preserved 含 f0/vr0 且 FS=VS=00）父样本均可正常物化 GPR 阴影。
        use isla_lib::executor::path_cache::{TracePlan, TraceReader};
        let mut plan = TracePlan::default();
        let captured: Vec<_> = paths.iter().map(|p| plan.capture(&p.checkpoint)).collect();
        let linked: Vec<_> = plan.segments().collect();
        let reader = TraceReader::from_linked(&linked);
        let restored_paths: Vec<ResidentPath<B64>> = paths
            .into_iter()
            .zip(captured)
            .map(|(mut p, cp)| {
                p.checkpoint = reader.restore(&cp);
                p
            })
            .collect();
        let restored_catalog = ShadowCatalog::from_paths(&restored_paths, &shared, 2, &isa);
        let mut ecall_parent = crate::isarch::fuzz::tests::example_sample();
        ecall_parent.clause_id = "zECALL".into();
        ecall_parent.path_signature = 999;
        ecall_parent.pre_registers.insert("$instruction".into(), json!({"ctor": "ECALL", "value": {"unit": true}}));
        ecall_parent
            .pre_registers
            .insert("mstatus".into(), json!({"struct": {"bits": {"bits": "00000000000000000000000000000000"}}}));
        ecall_parent.checks.preserved_registers =
            BTreeSet::from(["f0".into(), "vr0".into(), "x10".into(), "x12".into()]);
        for _ in 0..8 {
            let spec = restored_catalog
                .synthesize(
                    &ecall_parent,
                    FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
                    &isa,
                    &mut rng,
                    &restored_paths,
                    &mut ctx,
                )
                .expect("无操作数 ECALL 父样本在 FS=VS=00 下必须避开 f0/vr0 并成功物化 GPR 阴影");
            assert!((2..=6).contains(&spec.fallthrough.len()));
        }
    }

    #[test]
    fn early_trap_x0_dst_rematerializes_and_shadow_auto_grows() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let (shared, paths) = build_fixture_paths();
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 2, &isa);
        let mut cfg = Config::for_model();
        cfg.solver_options.memory.cache_jobs = 0;
        let mut ctx = ManagedContext::new(cfg);

        // 早陷入 zLOAD（rd = x0），应被原生重求解为非 x0 目的寄存器且保持 imm/rs1 不变。
        let mut trap_x0 = crate::isarch::fuzz::tests::example_sample();
        trap_x0.clause_id = "zLOAD".into();
        trap_x0.path_signature = 105;
        trap_x0.pre_registers.insert(
            "$instruction".into(),
            json!({"ctor": "LOAD", "value": {"struct": {
                "imm": {"bits": "000000000100"},
                "rs1": {"bits": "01001"},
                "rd": {"bits": "00000"}
            }}}),
        );
        trap_x0.pre_registers.insert("$encoding".into(), json!({"bits": "00000000010001001010000000000011"}));
        let mut rng = ChaCha8Rng::seed_from_u64(20261216);
        let grow_cfg = ShadowGrowthConfig {
            initial_max_len: 6,
            max_len: 14,
            initial_max_prefix: 4,
            max_prefix: 10,
            allow_incremental_grow: true,
        };
        let ShadowSynthesizeOutcome::Synthesized(mut evolved, mut spec, rematerialized, _) = catalog
            .synthesize_or_grow(
                &trap_x0,
                FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
                0,
                grow_cfg,
                &isa,
                &mut rng,
                &paths,
                &mut ctx,
            )
        else {
            panic!("早陷入 rd=x0 父样本必须合成阴影");
        };
        assert!(rematerialized, "早陷入 rd=x0 父样本应标记已重求解主指令");
        let new_rd = evolved.pre_registers["$instruction"]["value"]["struct"]["rd"]["bits"].as_str().unwrap();
        assert_ne!(new_rd, "00000", "早陷入父本的 rd 必须重求解为非 x0 寄存器");
        assert_eq!(evolved.pre_registers["$instruction"]["value"]["struct"]["rs1"]["bits"].as_str(), Some("01001"));
        assert_eq!(
            evolved.pre_registers["$instruction"]["value"]["struct"]["imm"]["bits"].as_str(),
            Some("000000000100")
        );
        let new_enc = evolved.pre_registers["$encoding"]["bits"].as_str().unwrap();
        assert_eq!(&new_enc[20..25], new_rd, "$encoding 的 rd 位域必须与重求解后的 $instruction.rd 一致");

        // 连续多轮反馈驱动生长：阴影长度必须自动突破 6 条上限并受 max_len 约束。
        let mut max_seen_len = spec.fallthrough.len();
        let mut saw_unverified_incremental = false;
        for round in 1..=10 {
            evolved.shadow = Some(spec.clone());
            let ShadowSynthesizeOutcome::Synthesized(next_sample, next_spec, _, stats) = catalog.synthesize_or_grow(
                &evolved,
                FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
                round,
                grow_cfg,
                &isa,
                &mut rng,
                &paths,
                &mut ctx,
            ) else {
                panic!("反馈驱动阴影自动生长必须成功");
            };
            assert!(next_spec.fallthrough.len() <= grow_cfg.max_len);
            if next_spec.topology == "unverified_incremental" {
                saw_unverified_incremental = true;
                assert_eq!(stats["inherited_nodes"], evolved.shadow.as_ref().unwrap().fallthrough.len());
                assert_eq!(stats["full_window_nodes"], next_spec.fallthrough.len());
                assert_eq!(
                    stats["added_nodes"].as_u64().unwrap() + stats["inherited_nodes"].as_u64().unwrap(),
                    stats["full_window_nodes"].as_u64().unwrap()
                );
            }
            max_seen_len = max_seen_len.max(next_spec.fallthrough.len());
            evolved = next_sample;
            spec = next_spec;
        }
        assert!(saw_unverified_incremental, "固定种子必须覆盖增量拼接后的未验证拓扑标签");
        assert!(max_seen_len > 6, "自动生长后的阴影长度应突破初始 6 条上限，实际最大={max_seen_len}");
    }

    #[test]
    fn incremental_grow_returns_unknown_when_no_node_added_under_no_smt() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let (shared, paths) = build_fixture_paths();
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
        let mut parent = crate::isarch::fuzz::tests::example_sample();
        parent.checks.written_registers.insert("x5".into());
        parent.shadow = Some(ShadowSpec {
            topology: "linear_raw".into(),
            prelude: vec![],
            fallthrough: vec![0x0011_0093u32.to_le_bytes().to_vec()],
            untaken_target: vec![],
        });
        let slots = FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: false };
        let grow_cfg = ShadowGrowthConfig { allow_incremental_grow: true, max_len: 8, ..Default::default() };
        let mut no_smt = Config::for_model();
        no_smt.solver_options.no_smt = true;
        let mut ctx = ManagedContext::new(no_smt);
        // 找到一个会进入增量生长分支的确定性种子，验证未新增节点且 saw_unknown 时返回 Unknown 而非原样 Synthesized。
        let mut saw_unproven_or_err = false;
        for seed in 0..32u64 {
            let mut rng = ChaCha8Rng::seed_from_u64(seed);
            let outcome = catalog.synthesize_or_grow(&parent, slots, 1, grow_cfg, &isa, &mut rng, &paths, &mut ctx);
            assert!(
                !matches!(outcome, ShadowSynthesizeOutcome::Synthesized(..) | ShadowSynthesizeOutcome::NoCandidate),
                "增量生长在 no_smt 未新增节点时绝不能原样返回 Synthesized 或误报 NoCandidate"
            );
            if matches!(outcome, ShadowSynthesizeOutcome::Unknown | ShadowSynthesizeOutcome::SolverError(_)) {
                saw_unproven_or_err = true;
            }
        }
        assert!(saw_unproven_or_err, "应观察到增量生长返回 Unknown 或 SolverError");
    }
}
