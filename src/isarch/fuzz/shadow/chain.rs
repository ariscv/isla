//! 基于具体状态的前向链式多指令序列（Forward-Chained Multi-Instruction Sequence）：
//! 从已认证样本的终态 S_1（或已有链的末态 S_j）出发，沿 `ResidentPath` 池逐条推进
//! $S_0 \xrightarrow{I_1} S_1 \xrightarrow{I_2} \dots \xrightarrow{I_k} S_k$，
//! 全程保持模型无关、寄存器衔接与内存一致性（含真实 Store-to-Load 前递与 Store-to-Store 合并）。
use super::*;
use crate::isarch::target::Target;
use isla_lib::{
    error::{ExecError, SmtError},
    executor::samples::{equal, JudgedSample, MemoryCell},
    log,
    smt::smtlib::{Def, Exp, Ty},
};
use serde_json::json;

use super::super::{
    backward::{BackwardChainOutcome, ChainProof, SlotOutcome},
    classifier::ResidentView,
    Directory,
};
use crate::isarch::{path_cache::ResidentCache, resident::ClausePositionCoverage};
use isla_lib::executor::samples::{fast::FastFacts, CertifyFatal};

/// 目录下标、静态证明和求解器使用同一批驻留路径。
pub struct ChainQuery<'a, 'ir, B: BV> {
    pub paths: Vec<ResidentPath<B>>,
    pub facts: Vec<FastFacts>,
    pub clauses: BTreeMap<String, ClausePositionCoverage<B>>,
    pub catalog: ShadowCatalog<B>,
    pub(in crate::isarch::fuzz) shared: &'a SharedState<'ir, B>,
    pub(in crate::isarch::fuzz) target: &'a dyn Target<B>,
    pub(in crate::isarch::fuzz) isa: &'a dyn Isa,
    pub(in crate::isarch::fuzz) context: ManagedContext,
    pub(in crate::isarch::fuzz) directory: &'a Directory,
    pub(in crate::isarch::fuzz) scenario: &'a str,
}

impl<'a, 'ir, B: BV> ChainQuery<'a, 'ir, B> {
    pub fn new(
        cache: ResidentCache<B>,
        shared: &'a SharedState<'ir, B>,
        target: &'a dyn Target<B>,
        isa: &'a dyn Isa,
        directory: &'a Directory,
        scenario: &'a str,
    ) -> Self {
        let ResidentCache { paths, facts, clauses } = cache;
        let catalog = ShadowCatalog::from_paths(&paths, shared, 1, isa);
        let facts = facts.into_iter().map(Into::into).collect();
        Self {
            paths,
            facts,
            clauses,
            catalog,
            shared,
            target,
            isa,
            directory,
            scenario,
            context: ManagedContext::new(isla_lib::smt::Config::for_model()),
        }
    }

    /// 合法搜索域限整链最多六条且锚点无前导序列，越界为 ProvenUnsat。
    /// 预算只计静态预筛后实际尝试的候选数，缺省不限制。
    #[allow(unused_variables)]
    pub fn prepend(
        &mut self,
        clause: &str,
        anchor: &Sample,
        budget: Option<usize>,
    ) -> BackwardChainOutcome<ChainProof> {
        todo!("Phase 1 implementation")
    }

    /// 按槽位检查路径重定位和所有编码相容子句的覆盖，包括零路径子句。
    #[allow(unused_variables)]
    pub fn bind_slot(&mut self, input: &Sample, pc: u64) -> Result<SlotOutcome, CertifyFatal> {
        todo!("Phase 1 implementation")
    }
}

/// 链式序列合成统计（写入 `log::SYM_EXEC`、`timing.json` 与 `campaign-stop.json`）。
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct ChainMetrics {
    pub attempts: usize,
    pub synthesized: usize,
    pub length_hist: BTreeMap<usize, usize>,
    pub raw_dep_hits: usize,
    pub stl_forward_hits: usize,
    pub sts_coalesce_hits: usize,
    pub trap_terminations: usize,
    pub redirect_terminations: usize,
    pub parent_ineligible_skips: usize,
    pub step_timeout_skips: usize,
    pub step_unsat_truncations: usize,
    pub step_unknown_truncations: usize,
    pub addr_conflict_rejects: usize,
}

impl ChainMetrics {
    pub fn merge(&mut self, other: &Self) {
        self.attempts += other.attempts;
        self.synthesized += other.synthesized;
        for (&len, &count) in &other.length_hist {
            *self.length_hist.entry(len).or_default() += count;
        }
        self.raw_dep_hits += other.raw_dep_hits;
        self.stl_forward_hits += other.stl_forward_hits;
        self.sts_coalesce_hits += other.sts_coalesce_hits;
        self.trap_terminations += other.trap_terminations;
        self.redirect_terminations += other.redirect_terminations;
        self.parent_ineligible_skips += other.parent_ineligible_skips;
        self.step_timeout_skips += other.step_timeout_skips;
        self.step_unsat_truncations += other.step_unsat_truncations;
        self.step_unknown_truncations += other.step_unknown_truncations;
        self.addr_conflict_rejects += other.addr_conflict_rejects;
    }
}

/// 单步最多探测的候选路径数，避免在重路径池上连续触发大量 SMT 超时。
const MAX_CHAIN_CANDIDATES_PER_STEP: usize = 6;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct EncodingMask {
    width: usize,
    fixed_mask: u128,
    fixed_value: u128,
}

impl EncodingMask {
    fn from_bits(val: u128, width: usize) -> Option<Self> {
        if width == 0 || width > 128 {
            return None;
        }
        let mask = if width == 128 { u128::MAX } else { (1u128 << width) - 1 };
        Some(Self { width, fixed_mask: mask, fixed_value: val & mask })
    }

    pub(super) fn matches(&self, bitstr: &str) -> bool {
        if bitstr.len() != self.width {
            return false;
        }
        let mut val = 0u128;
        for b in bitstr.bytes() {
            val = (val << 1) | u128::from(b == b'1');
        }
        (val & self.fixed_mask) == self.fixed_value
    }
}

fn exp_const_bits(exp: &Exp<Sym>) -> Option<(u128, usize)> {
    match exp {
        Exp::Bits64(bv) => Some((bv.lower_u64() as u128, bv.len() as usize)),
        Exp::Bits(bits) if bits.len() <= 128 => {
            let mut val = 0u128;
            for (i, &bit) in bits.iter().enumerate() {
                if bit {
                    val |= 1u128 << i;
                }
            }
            Some((val, bits.len()))
        }
        _ => None,
    }
}

fn apply_sym_bit_constraints(
    exp: &Exp<Sym>,
    target: Sym,
    defs: &HashMap<Sym, &Exp<Sym>>,
    fixed_mask: &mut u128,
    fixed_value: &mut u128,
) {
    match exp {
        Exp::And(a, b) => {
            apply_sym_bit_constraints(a, target, defs, fixed_mask, fixed_value);
            apply_sym_bit_constraints(b, target, defs, fixed_mask, fixed_value);
        }
        Exp::Var(sym) => {
            if let Some(def) = defs.get(sym) {
                apply_sym_bit_constraints(def, target, defs, fixed_mask, fixed_value);
            }
        }
        Exp::Eq(lhs, rhs) => {
            let pair = if let Some(c) = exp_const_bits(rhs) {
                Some((lhs.as_ref(), c))
            } else {
                exp_const_bits(lhs).map(|c| (rhs.as_ref(), c))
            };
            let Some((sym_exp, (cval, cwidth))) = pair else { return };
            let resolved = match sym_exp {
                Exp::Var(s) if *s != target => defs.get(s).copied().unwrap_or(sym_exp),
                _ => sym_exp,
            };
            match resolved {
                Exp::Var(s) if *s == target && cwidth <= 128 => {
                    let mask = if cwidth == 128 { u128::MAX } else { (1u128 << cwidth) - 1 };
                    *fixed_mask |= mask;
                    *fixed_value = (*fixed_value & !mask) | (cval & mask);
                }
                Exp::Extract(hi, lo, inner) => {
                    let inner_resolved = match inner.as_ref() {
                        Exp::Var(s) if *s != target => defs.get(s).copied().unwrap_or(inner.as_ref()),
                        other => other,
                    };
                    if matches!(inner_resolved, Exp::Var(s) if *s == target)
                        && *hi >= *lo
                        && (*hi as usize) < 128
                        && (*hi - *lo + 1) as usize == cwidth
                    {
                        let raw_mask = if cwidth == 128 { u128::MAX } else { (1u128 << cwidth) - 1 };
                        let shifted_mask = raw_mask << (*lo as usize);
                        *fixed_mask |= shifted_mask;
                        *fixed_value = (*fixed_value & !shifted_mask) | ((cval & raw_mask) << (*lo as usize));
                    }
                }
                _ => (),
            }
        }
        _ => (),
    }
}

/// 从路径 `$encoding` 前态及检查点 SMT 约束中提取模型无关的静态固定位掩码。
pub(super) fn extract_encoding_mask<B: BV>(resident: &ResidentPath<B>) -> Option<EncodingMask> {
    let enc = resident.path.pre.get("$encoding")?;
    match enc {
        Val::Bits(bv) => {
            let width = bv.len() as usize;
            if width <= 64 {
                EncodingMask::from_bits(bv.lower_u64() as u128, width)
            } else {
                None
            }
        }
        Val::MixedBits(segments) => {
            let trace = resident.checkpoint.trace().as_ref()?;
            let mut widths = HashMap::<Sym, usize>::new();
            let mut defs = HashMap::<Sym, &Exp<Sym>>::new();
            let mut asserts = Vec::new();
            for (event, _) in trace.events_with_guards_rev() {
                if let Event::Smt(def, ..) = event {
                    match def {
                        Def::DeclareConst(s, Ty::BitVec(w)) => {
                            widths.insert(*s, *w as usize);
                        }
                        Def::DefineConst(s, e) => {
                            defs.insert(*s, e);
                        }
                        Def::Assert(e) => asserts.push(e),
                        _ => (),
                    }
                }
            }
            let mut total_width = 0usize;
            let mut fixed_mask = 0u128;
            let mut fixed_value = 0u128;
            for seg in segments {
                match seg {
                    BitsSegment::Concrete(bv) => {
                        let w = bv.len() as usize;
                        if total_width + w > 128 || w > 64 {
                            return None;
                        }
                        let mask = if w == 128 { u128::MAX } else { (1u128 << w) - 1 };
                        fixed_mask = (fixed_mask << w) | mask;
                        fixed_value = (fixed_value << w) | ((bv.lower_u64() as u128) & mask);
                        total_width += w;
                    }
                    BitsSegment::Symbolic(sym) => {
                        let w = *widths.get(sym)?;
                        if total_width + w > 128 {
                            return None;
                        }
                        let mut sym_mask = 0u128;
                        let mut sym_val = 0u128;
                        for a in &asserts {
                            apply_sym_bit_constraints(a, *sym, &defs, &mut sym_mask, &mut sym_val);
                        }
                        let w_mask = if w == 128 { u128::MAX } else { (1u128 << w) - 1 };
                        let shifted_mask = if w == 128 { 0 } else { fixed_mask << w };
                        let shifted_value = if w == 128 { 0 } else { fixed_value << w };
                        fixed_mask = shifted_mask | (sym_mask & w_mask);
                        fixed_value = shifted_value | (sym_val & w_mask);
                        total_width += w;
                    }
                }
            }
            (total_width > 0).then_some(EncodingMask { width: total_width, fixed_mask, fixed_value })
        }
        Val::Symbolic(sym) => {
            let trace = resident.checkpoint.trace().as_ref()?;
            let mut width = None;
            let mut defs = HashMap::<Sym, &Exp<Sym>>::new();
            let mut asserts = Vec::new();
            for (event, _) in trace.events_with_guards_rev() {
                if let Event::Smt(def, ..) = event {
                    match def {
                        Def::DeclareConst(s, Ty::BitVec(w)) if s == sym => {
                            width = Some(*w as usize);
                        }
                        Def::DefineConst(s, e) => {
                            defs.insert(*s, e);
                        }
                        Def::Assert(e) => asserts.push(e),
                        _ => (),
                    }
                }
            }
            let width = width.filter(|&w| w > 0 && w <= 128)?;
            let mut fixed_mask = 0u128;
            let mut fixed_value = 0u128;
            for a in &asserts {
                apply_sym_bit_constraints(a, *sym, &defs, &mut fixed_mask, &mut fixed_value);
            }
            Some(EncodingMask { width, fixed_mask, fixed_value })
        }
        _ => None,
    }
}

/// 路径参与前向链式推进的静态摘要（完全模型无关）。
#[derive(Clone, Debug)]
pub(super) struct ChainStepProfile {
    pub pc_independent: bool,
    pub has_mem_read: bool,
    pub has_mem_write: bool,
}

impl ChainStepProfile {
    pub(super) fn new<B: BV>(resident: &ResidentPath<B>, shared: &SharedState<B>, isa: &dyn Isa) -> Self {
        let path = &resident.path;
        let decode = |name| zencode::decode(shared.symtab.to_str(name));
        let mut reads_pc = false;
        let has_trace = if let Some(trace) = resident.checkpoint.trace() {
            let events: Vec<_> = trace.events_with_guards_rev().collect();
            if resident.coverage.entry_events <= events.len() {
                for (event, _) in events.into_iter().rev().skip(resident.coverage.entry_events) {
                    if let Event::ReadReg(name, ..) | Event::AssumeReg(name, ..) = event {
                        if isa.is_program_counter_register(&decode(*name)) {
                            reads_pc = true;
                            break;
                        }
                    }
                }
                true
            } else {
                false
            }
        } else {
            false
        };
        let reg_traced = |name: &str| {
            shared.symtab.get(&zencode::encode(name)).is_some_and(|n| !shared.untraced_registers.contains(&n))
        };
        let guard_inactive = |name: &str| matches!(path.register_write_guards.get(name), None | Some(Exp::Bool(false)));
        let pc_preserved = isa.chain_entry_registers().is_some_and(|(pc_name, next_name)| {
            reg_traced(pc_name)
                && reg_traced(next_name)
                && path.pre.get(pc_name).is_some()
                && path.post.get(pc_name) == path.pre.get(pc_name)
                && guard_inactive(pc_name)
                && path.pre.get(next_name).is_some()
                && path.post.get(next_name) == path.pre.get(next_name)
                && guard_inactive(next_name)
        });
        let has_mem_read = path.memory.iter().enumerate().any(|(idx, ev)| {
            matches!(ev, Event::ReadMem { .. }) && path.memory_guards.get(&idx) != Some(&Exp::Bool(false))
        });
        let has_mem_write = path.memory.iter().enumerate().any(|(idx, ev)| {
            matches!(ev, Event::WriteMem { .. }) && path.memory_guards.get(&idx) != Some(&Exp::Bool(false))
        });
        Self { pc_independent: has_trace && !reads_pc && pc_preserved, has_mem_read, has_mem_write }
    }
}

fn json_value_same_shape(a: &Value, b: &Value) -> bool {
    let (Some(oa), Some(ob)) = (a.as_object(), b.as_object()) else {
        return false;
    };
    if oa.len() != ob.len() {
        return false;
    }
    if let (Some(ba), Some(bb)) = (oa.get("bits").and_then(Value::as_str), ob.get("bits").and_then(Value::as_str)) {
        return ba.len() == bb.len() && ba.bytes().all(|c| c == b'0' || c == b'1');
    }
    if let (Some(sa), Some(sb)) =
        (oa.get("struct").and_then(Value::as_object), ob.get("struct").and_then(Value::as_object))
    {
        return sa.len() == sb.len()
            && sa.iter().all(|(k, va)| sb.get(k).is_some_and(|vb| json_value_same_shape(va, vb)));
    }
    for key in ["vector", "list"] {
        if let (Some(va), Some(vb)) = (oa.get(key).and_then(Value::as_array), ob.get(key).and_then(Value::as_array)) {
            return va.len() == vb.len() && va.iter().zip(vb).all(|(x, y)| json_value_same_shape(x, y));
        }
    }
    if oa.get("ctor").is_some() && ob.get("ctor").is_some() {
        return oa.get("ctor").and_then(Value::as_str).is_some()
            && oa.get("value").is_some()
            && ob.get("value").is_some();
    }
    for key in ["unit", "bool", "i64", "i128", "string", "enum"] {
        if oa.contains_key(key) && ob.contains_key(key) {
            return true;
        }
    }
    false
}

pub(super) fn json_bits_u64(val: &Value) -> Option<(u64, u32)> {
    let s = val.get("bits")?.as_str()?;
    let w = u32::try_from(s.len()).ok()?;
    if w == 0 || w > 64 || !s.bytes().all(|b| b == b'0' || b == b'1') {
        return None;
    }
    let v = u64::from_str_radix(s, 2).ok()?;
    Some((v, w))
}

pub(super) fn u64_to_json_bits(val: u64, width: u32) -> Value {
    assert!(width > 0 && width <= 64);
    let mask = if width == 64 { u64::MAX } else { (1u64 << width) - 1 };
    let masked = val & mask;
    json!({"bits": format!("{masked:0width$b}", width = width as usize)})
}

fn result_is_retire(result: &Value, isa: &dyn Isa) -> bool {
    if let Some(ctor) = result.get("ctor").and_then(Value::as_str) {
        isa.outcome_ctor_can_retire(ctor)
    } else {
        result.get("unit") == Some(&Value::Bool(true)) || result.get("bool") == Some(&Value::Bool(true))
    }
}

fn encoding_bytes_from_sample(sample: &Sample, isa: &dyn Isa) -> Option<Vec<u8>> {
    let (word, width) = json_bits_u64(sample.pre_registers.get("$encoding")?)?;
    isa.encoding_word_to_le_bytes(word, width)
}

#[derive(Clone, Copy, Debug)]
enum PcMode {
    Exact,
    Translate { width: u32, old_pc: u64, old_next: u64, step_pc: u64, step_next: u64 },
    Incompatible,
}

fn resolve_pc_mode<B: BV>(
    path: &SamplePath<B>,
    pc_name: &str,
    next_name: &str,
    step_pc: u64,
    insn_len: u64,
    pc_width: u32,
    pc_independent: bool,
) -> PcMode {
    let Some(step_next) = step_pc.checked_add(insn_len) else { return PcMode::Incompatible };
    if pc_width < 64 && (step_pc >> pc_width != 0 || step_next >> pc_width != 0) {
        return PcMode::Incompatible;
    }
    match (path.pre.get(pc_name), path.pre.get(next_name)) {
        (Some(Val::Bits(old_pc)), Some(Val::Bits(old_next))) => {
            if old_pc.len() != old_next.len() || old_pc.len() != pc_width {
                return PcMode::Incompatible;
            }
            let old_pc_u64 = old_pc.lower_u64();
            let old_next_u64 = old_next.lower_u64();
            if old_next_u64.checked_sub(old_pc_u64) != Some(insn_len) {
                return PcMode::Incompatible;
            }
            if old_pc_u64 == step_pc {
                PcMode::Exact
            } else if pc_independent {
                PcMode::Translate { width: pc_width, old_pc: old_pc_u64, old_next: old_next_u64, step_pc, step_next }
            } else {
                PcMode::Incompatible
            }
        }
        (Some(_), Some(_)) => PcMode::Exact,
        _ => PcMode::Incompatible,
    }
}

fn apply_pc_translation(sample: &mut Sample, pc_name: &str, next_name: &str, mode: PcMode) {
    if let PcMode::Translate { width, step_pc, step_next, .. } = mode {
        let pc_val = u64_to_json_bits(step_pc, width);
        let next_val = u64_to_json_bits(step_next, width);
        sample.pre_registers.insert(pc_name.to_owned(), pc_val.clone());
        sample.pre_registers.insert(next_name.to_owned(), next_val.clone());
        sample.post_registers.insert(pc_name.to_owned(), pc_val);
        sample.post_registers.insert(next_name.to_owned(), next_val);
    }
}

fn sample_step_sequential_next(
    sample: &Sample,
    pc_name: &str,
    next_name: &str,
    step_pc: u64,
    insn_len: u64,
    pc_width: u32,
    isa: &dyn Isa,
) -> Option<u64> {
    if sample.terminal != Terminal::Normal || !result_is_retire(&sample.result, isa) {
        return None;
    }
    let _ = pc_name;
    let (post_next, w) = json_bits_u64(sample.post_registers.get(next_name)?)?;
    if w != pc_width {
        return None;
    }
    let expected = step_pc.checked_add(insn_len)?;
    (post_next == expected).then_some(expected)
}

#[derive(Clone, Debug)]
struct ChainState {
    initial_regs: BTreeMap<String, Value>,
    initial_mem: BTreeMap<u64, Option<u8>>,
    current_regs: BTreeMap<String, Value>,
    current_mem: BTreeMap<u64, u8>,
    written_addrs: BTreeSet<u64>,
    written_registers: BTreeSet<String>,
    nondeterministic_registers: BTreeSet<String>,
    start_pc: u64,
    pc_width: u32,
    current_pc: u64,
    suffix: Vec<Vec<u8>>,
    terminal: Terminal,
    result: Value,
    ret_val: String,
    last_written_regs: Vec<(RegBank, String)>,
    recent_written_addrs: Vec<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MergeReject {
    AddrConflict,
    StateConflict,
}

fn is_untraced_register<B: BV>(shared: &SharedState<B>, name: &str) -> bool {
    shared.symtab.get(&zencode::encode(name)).is_some_and(|n| shared.untraced_registers.contains(&n))
}

impl ChainState {
    fn from_parent(parent: &Sample, pc_name: &str, next_name: &str, isa: &dyn Isa) -> Option<Self> {
        let start_pc = isa.chain_start_pc(parent)?;
        let (pre_pc, pc_width) = json_bits_u64(parent.pre_registers.get(pc_name)?)?;
        if pre_pc != start_pc {
            return None;
        }
        let main_bytes = encoding_bytes_from_sample(parent, isa)?;
        let existing_suffix = parent.shadow.as_ref().map(|s| s.chained_suffix.clone()).unwrap_or_default();
        let existing_len: u64 = main_bytes.len() as u64 + existing_suffix.iter().map(|b| b.len() as u64).sum::<u64>();
        // 只有当前末态顺序退休（未 trap、未跳转）时才允许继续前向追加指令。
        if parent.terminal != Terminal::Normal || !result_is_retire(&parent.result, isa) {
            return None;
        }
        let (post_next, post_w) = json_bits_u64(parent.post_registers.get(next_name)?)?;
        let current_pc = start_pc.checked_add(existing_len)?;
        if post_w != pc_width || post_next != current_pc {
            return None;
        }

        let mut initial_mem = BTreeMap::new();
        let mut current_mem = BTreeMap::new();
        for cell in &parent.pre_memory {
            initial_mem.insert(cell.address, cell.value);
            if let Some(b) = cell.value {
                current_mem.insert(cell.address, b);
            }
        }
        for cell in &parent.post_memory {
            let b = cell.value?;
            initial_mem.entry(cell.address).or_insert(None);
            current_mem.insert(cell.address, b);
        }
        let written_addrs = parent.checks.written_memory.clone();
        let recent_written_addrs: Vec<u64> = written_addrs.iter().copied().collect();
        let last_written_regs: Vec<(RegBank, String)> = parent
            .checks
            .written_registers
            .iter()
            .filter_map(|r| {
                (!isa.is_zero_register(r))
                    .then(|| isa.classify_register(r).map(|(bank, _)| (bank, r.clone())))
                    .flatten()
            })
            .collect();

        Some(Self {
            initial_regs: parent.pre_registers.clone(),
            initial_mem,
            current_regs: parent.post_registers.clone(),
            current_mem,
            written_addrs,
            written_registers: parent.checks.written_registers.clone(),
            nondeterministic_registers: parent.checks.nondeterministic_registers.clone(),
            start_pc,
            pc_width,
            current_pc,
            suffix: existing_suffix,
            terminal: parent.terminal.clone(),
            result: parent.result.clone(),
            ret_val: parent.ret_val.clone(),
            last_written_regs,
            recent_written_addrs,
        })
    }

    /// 将一步物化后的 `step_sample` 合并到链式状态中。
    /// 先完成全部前置校验再写入状态，失败时绝不破坏原状态。
    #[allow(clippy::too_many_arguments)]
    fn try_merge_step<B: BV>(
        &mut self,
        base_sample: &Sample,
        step_sample: &Sample,
        step_bytes: Vec<u8>,
        pc_name: &str,
        next_name: &str,
        shared: &SharedState<B>,
        isa: &dyn Isa,
    ) -> Result<(), MergeReject> {
        let Some(new_payload_end) = self.current_pc.checked_add(step_bytes.len() as u64) else {
            return Err(MergeReject::AddrConflict);
        };
        // 既有内存地址不能被新追加的指令字节覆盖。
        if self
            .initial_mem
            .keys()
            .any(|&a| !isa.chain_memory_addr_allowed(base_sample, a, self.start_pc, new_payload_end))
        {
            return Err(MergeReject::AddrConflict);
        }
        for cell in step_sample.pre_memory.iter().chain(&step_sample.post_memory) {
            if !isa.chain_memory_addr_allowed(base_sample, cell.address, self.start_pc, new_payload_end) {
                return Err(MergeReject::AddrConflict);
            }
        }
        if step_sample.post_memory.iter().any(|cell| cell.value.is_none()) {
            return Err(MergeReject::StateConflict);
        }
        // 校验本步读到的字节与 current_mem 严格一致。
        for cell in &step_sample.pre_memory {
            if let Some(read_byte) = cell.value {
                if let Some(&expected) = self.current_mem.get(&cell.address) {
                    if read_byte != expected {
                        return Err(MergeReject::StateConflict);
                    }
                }
            }
        }
        // 校验本步不读取前步遗留的非确定寄存器，且前态寄存器与 current_regs 严格一致。
        for (name, val) in &step_sample.pre_registers {
            if self.nondeterministic_registers.contains(name) {
                return Err(MergeReject::StateConflict);
            }
            if matches!(name.as_str(), "$instruction" | "$encoding")
                || name == pc_name
                || name == next_name
                || is_untraced_register(shared, name)
            {
                continue;
            }
            if let Some(cur) = self.current_regs.get(name) {
                if cur != val {
                    return Err(MergeReject::StateConflict);
                }
            }
        }

        // 合并内存：未写过的新读地址回填到 initial_mem，写地址更新 current_mem 与 written_addrs。
        for cell in &step_sample.pre_memory {
            if let Some(read_byte) = cell.value {
                if !self.current_mem.contains_key(&cell.address) {
                    self.initial_mem.insert(cell.address, Some(read_byte));
                    self.current_mem.insert(cell.address, read_byte);
                }
            } else {
                self.initial_mem.entry(cell.address).or_insert(None);
            }
        }
        let mut new_written_addrs = Vec::new();
        for cell in &step_sample.post_memory {
            let post_byte = cell.value.expect("前置校验已确保 post_memory 字节非空");
            self.initial_mem.entry(cell.address).or_insert(None);
            self.current_mem.insert(cell.address, post_byte);
            if step_sample.checks.written_memory.contains(&cell.address) {
                self.written_addrs.insert(cell.address);
                new_written_addrs.push(cell.address);
            }
        }
        if !new_written_addrs.is_empty() {
            // 将最新写入地址置于队首，便于下一步优先引导 Store-to-Load / Store-to-Store。
            new_written_addrs.extend(self.recent_written_addrs.iter().copied());
            new_written_addrs.truncate(16);
            self.recent_written_addrs = new_written_addrs;
        }

        // 合并寄存器：前态缺失但被本步读取的寄存器回填到 initial_regs；post 更新 current_regs。
        for (name, val) in &step_sample.pre_registers {
            if matches!(name.as_str(), "$instruction" | "$encoding") || name == pc_name || name == next_name {
                continue;
            }
            if !self.current_regs.contains_key(name) {
                self.initial_regs.entry(name.clone()).or_insert_with(|| val.clone());
                self.current_regs.insert(name.clone(), val.clone());
            }
        }
        for (name, val) in &step_sample.post_registers {
            if matches!(name.as_str(), "$instruction" | "$encoding") {
                continue;
            }
            self.current_regs.insert(name.clone(), val.clone());
        }
        for name in &step_sample.checks.written_registers {
            if !step_sample.checks.nondeterministic_registers.contains(name) {
                self.nondeterministic_registers.remove(name);
            }
        }
        self.written_registers.extend(step_sample.checks.written_registers.iter().cloned());
        self.nondeterministic_registers.extend(step_sample.checks.nondeterministic_registers.iter().cloned());

        let step_written_arch: Vec<(RegBank, String)> = step_sample
            .checks
            .written_registers
            .iter()
            .filter_map(|r| {
                (!isa.is_zero_register(r))
                    .then(|| isa.classify_register(r).map(|(bank, _)| (bank, r.clone())))
                    .flatten()
            })
            .collect();
        if !step_written_arch.is_empty() {
            self.last_written_regs = step_written_arch;
        }

        self.suffix.push(step_bytes);
        self.terminal = step_sample.terminal.clone();
        self.result = step_sample.result.clone();
        self.ret_val = step_sample.ret_val.clone();
        Ok(())
    }

    fn finalize(self, base: &Sample, pc_name: &str, next_name: &str) -> Sample {
        let mut preserved_registers = BTreeSet::new();
        for (name, pre_val) in &self.initial_regs {
            if matches!(name.as_str(), "$instruction" | "$encoding")
                || name == pc_name
                || name == next_name
                || self.written_registers.contains(name)
                || self.nondeterministic_registers.contains(name)
            {
                continue;
            }
            if self.current_regs.get(name) == Some(pre_val) {
                preserved_registers.insert(name.clone());
            }
        }
        let pre_memory =
            self.initial_mem.iter().map(|(&address, &value)| MemoryCell { address, value, bytes: 1 }).collect();
        let post_memory = self
            .initial_mem
            .keys()
            .map(|&address| MemoryCell { address, value: self.current_mem.get(&address).copied(), bytes: 1 })
            .collect();
        Sample {
            terminal: self.terminal,
            schema_version: base.schema_version,
            sample_id: base.sample_id,
            mode: base.mode.clone(),
            path_signature: base.path_signature,
            clause_id: base.clause_id.clone(),
            class_id: base.class_id,
            truncated: false,
            pre_registers: self.initial_regs,
            post_registers: self.current_regs,
            checks: isla_lib::executor::samples::ExpectedStateChecks {
                written_registers: self.written_registers,
                preserved_registers,
                written_memory: self.written_addrs,
                nondeterministic_registers: self.nondeterministic_registers,
            },
            isa_state: base.isa_state.clone(),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory,
            post_memory,
            result: self.result,
            ret_val: self.ret_val,
            shadow: None,
        }
    }
}

enum StepSolveOutcome {
    Solved { sample: Sample, bytes: Vec<u8>, guard_vector: String, raw_hit: bool, stl_hit: bool, sts_hit: bool },
    Unsat,
    Unknown,
    Cancelled,
    SolverError(String),
}

#[allow(clippy::too_many_arguments)]
fn solve_next_step<B: BV>(
    paths: &[ResidentPath<B>],
    path_index: usize,
    sig: &ClauseIoSignature,
    profiles: &[ChainStepProfile],
    encoding_masks: &[Option<EncodingMask>],
    state: &ChainState,
    base_sample: &Sample,
    pc_name: &str,
    next_name: &str,
    desired_raw_reg: Option<&str>,
    target_mem_addr: Option<u64>,
    max_chain_bytes: u64,
    shared: &SharedState<B>,
    isa: &dyn Isa,
    context: &mut ManagedContext,
    step_timeout: Duration,
    chain_deadline: Instant,
) -> StepSolveOutcome {
    let resident = &paths[path_index];
    let profile = &profiles[path_index];
    if resident.path.pre.keys().any(|name| state.nondeterministic_registers.contains(name)) {
        return StepSolveOutcome::Unsat;
    }
    let Some(enc_bits) = sig.encoding_bits else { return StepSolveOutcome::Unsat };
    if enc_bits % 8 != 0 {
        return StepSolveOutcome::Unsat;
    }
    let insn_len = u64::from(enc_bits / 8);
    let pc_mode = resolve_pc_mode(
        &resident.path,
        pc_name,
        next_name,
        state.current_pc,
        insn_len,
        state.pc_width,
        profile.pc_independent,
    );
    if matches!(pc_mode, PcMode::Incompatible) {
        return StepSolveOutcome::Unsat;
    }

    let info = SourceLoc::unknown();
    let solved = context.with_solver(&resident.checkpoint, |solver| {
        assert_eq!(solver.transaction_depth(), 0, "链式步骤求解必须在顶层事务外发起");
        let tx = solver.start_transaction();
        let outcome = (|| -> StepSolveOutcome {
            // 1. 绑定入口 PC / nextPC（符号 PC 直接约束，常量 PC 在 pc_independent 下后置平移）。
            if matches!(pc_mode, PcMode::Exact) {
                let pc_val = u64_to_json_bits(state.current_pc, state.pc_width);
                let next_val = u64_to_json_bits(state.current_pc + insn_len, state.pc_width);
                for (name, val) in [(pc_name, &pc_val), (next_name, &next_val)] {
                    if let Some(reg_val) = resident.path.pre.get(name) {
                        match equal(reg_val, val, shared, solver) {
                            Ok(Exp::Bool(true)) => (),
                            Ok(Exp::Bool(false)) => return StepSolveOutcome::Unsat,
                            Ok(expr) => solver.assert(expr),
                            Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => {
                                return StepSolveOutcome::Cancelled
                            }
                            Err(e) => return StepSolveOutcome::SolverError(e.to_string()),
                        }
                    }
                }
            }

            // 2. 绑定当前具体寄存器表 current_regs 到候选路径 pre。
            for (name, reg_val) in &resident.path.pre {
                if matches!(name.as_str(), "$instruction" | "$encoding")
                    || name == pc_name
                    || name == next_name
                    || is_untraced_register(shared, name)
                {
                    continue;
                }
                let Some(cur_val) = state.current_regs.get(name) else { continue };
                if !super::super::corpus::value_shape(cur_val, Some(reg_val), shared) {
                    return StepSolveOutcome::Unsat;
                }
                match equal(reg_val, cur_val, shared, solver) {
                    Ok(Exp::Bool(true)) => (),
                    Ok(Exp::Bool(false)) => return StepSolveOutcome::Unsat,
                    Ok(expr) => solver.assert(expr),
                    Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => {
                        return StepSolveOutcome::Cancelled
                    }
                    Err(e) => return StepSolveOutcome::SolverError(e.to_string()),
                }
            }

            // 3. 绑定已知内存快照 current_mem 到读事件（支持真实 Store-to-Load 前递）。
            resident.path.bind_known_memory(solver, &state.current_mem);

            // 4. 约束活跃访存事件落在平台共同 RAM 内，且禁止覆盖保留区与整条链载荷代码区。
            let mem_events = resident.path.active_memory_events();
            let code_end = state.start_pc.saturating_add(max_chain_bytes);
            let mut layout = isa.memory_layout_constraint().unwrap_or_default();
            if state.start_pc < code_end {
                layout.read_only_ranges.push((state.start_pc, code_end));
            }
            if !layout.allowed_ram_ranges.is_empty()
                || !layout.read_only_ranges.is_empty()
                || !layout.excluded_ranges.is_empty()
            {
                for (addr_exp, commit, count, is_write) in &mem_events {
                    solver.assert(crate::isarch::path_cache::memory_layout_assertions(
                        addr_exp, commit, *count, *is_write, &layout,
                    ));
                }
            }

            // 5. 软冒险引导：在子事务内尝试 RAW 寄存器绑定与访存前递/合并地址约束，UNSAT 即回滚。
            let mut try_solve_with_hints = |extra: &[Exp<Sym>]| -> Result<Option<Sample>, StepSolveOutcome> {
                let remaining = chain_deadline.saturating_duration_since(Instant::now()).min(step_timeout);
                if remaining.is_zero() {
                    return Err(StepSolveOutcome::Unknown);
                }
                let sub = solver.start_transaction();
                for e in extra {
                    solver.assert(e.clone());
                }
                let query = isla_lib::smt::with_interruptible_query(remaining, || match solver.check_sat(info) {
                    SmtResult::Sat => {
                        let mode = if resident.records.is_empty() { "fork" } else { "merge" };
                        let mut model = Model::new(solver);
                        match resident.path.materialize(&mut model, shared, mode, resident.signature, None) {
                            Ok(sample) => Ok(Some(Ok(sample))),
                            Err(err @ (ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped))) => {
                                Err(err)
                            }
                            Err(err @ ExecError::Unproven(_)) => Err(err),
                            Err(_) => Ok(Some(Err(()))),
                        }
                    }
                    SmtResult::Unsat => Ok(Some(Err(()))),
                    SmtResult::Unproven(err) => Err(ExecError::Unproven(err)),
                    SmtResult::Error(err) => Err(ExecError::Smt(err)),
                });
                solver.rollback_transaction(sub);
                match query {
                    Ok(Some(Ok(sample))) => Ok(Some(sample)),
                    Ok(Some(Err(()))) => Ok(None),
                    Ok(None) => Err(StepSolveOutcome::Unknown),
                    Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => {
                        Err(StepSolveOutcome::Cancelled)
                    }
                    Err(e) => Err(StepSolveOutcome::SolverError(e.to_string())),
                }
            };

            let mut raw_exprs = Vec::new();
            let mut raw_guided = false;
            if let Some(reg) = desired_raw_reg {
                if let Some(role) = sig.srcs.iter().find(|r| r.domain.contains_key(reg)) {
                    let bits = &role.domain[reg];
                    raw_exprs.push(Exp::Eq(
                        Box::new(Exp::Var(role.sym)),
                        Box::new(Exp::Bits64(B64::new(parse_msb_bits(bits), role.width))),
                    ));
                    raw_guided = true;
                } else if sig.implicit_srcs.contains(reg) {
                    raw_guided = true;
                }
            }

            // 优先尝试：Store-to-Load / Store-to-Store 精确同址 -> 同 64B 缓存行 -> RAW 寄存器依赖 -> 无软引导。
            let mut candidate_attempts: Vec<(Vec<Exp<Sym>>, bool)> = Vec::new();
            if let Some(target_addr) = target_mem_addr {
                if let Some((addr_exp, commit, _, _)) = mem_events.first() {
                    let mut exact = raw_exprs.clone();
                    exact.push(commit.clone());
                    exact.push(Exp::Eq(Box::new(addr_exp.clone()), Box::new(Exp::Bits64(B64::new(target_addr, 64)))));
                    candidate_attempts.push((exact, raw_guided));

                    let line_mask = Exp::Bits64(B64::new(!63u64, 64));
                    let mut same_line = raw_exprs.clone();
                    same_line.push(commit.clone());
                    same_line.push(Exp::Eq(
                        Box::new(Exp::Bvand(Box::new(addr_exp.clone()), Box::new(line_mask))),
                        Box::new(Exp::Bits64(B64::new(target_addr & !63, 64))),
                    ));
                    candidate_attempts.push((same_line, raw_guided));
                }
            }
            if !raw_exprs.is_empty() {
                candidate_attempts.push((raw_exprs, true));
            }
            candidate_attempts.push((Vec::new(), false));

            for (hints, raw_hit) in candidate_attempts {
                match try_solve_with_hints(&hints) {
                    Ok(Some(sample)) => {
                        let Some(bytes) = encoding_bytes_from_sample(&sample, isa) else { continue };
                        if bytes.len() as u64 != insn_len || !isa.chain_encoding_allowed(base_sample, &bytes) {
                            continue;
                        }
                        return StepSolveOutcome::Solved {
                            sample,
                            bytes,
                            guard_vector: String::new(),
                            raw_hit,
                            stl_hit: false,
                            sts_hit: false,
                        };
                    }
                    Ok(None) => continue,
                    // 前一组 hint 一旦超时/未决或取消，立即跳出当前重路径，不再硬试剩余 hint。
                    Err(other) => return other,
                }
            }
            StepSolveOutcome::Unsat
        })();
        solver.rollback_transaction(tx);
        // 6. 原地步级认证：复用当前已打开的 solver 校验本步守卫唯一与后态唯一（与重放一致去掉 $instruction）。
        match outcome {
            StepSolveOutcome::Solved { mut sample, bytes, raw_hit, .. } => {
                let remaining = chain_deadline.saturating_duration_since(Instant::now()).min(step_timeout);
                if remaining.is_zero() {
                    return StepSolveOutcome::Unknown;
                }
                sample.pre_registers.remove("$instruction");
                match isla_lib::smt::with_interruptible_query(remaining, || {
                    resident
                        .path
                        .judge(solver, shared, &sample, &resident.records, resident.signature, |_, _| Ok(()))
                        .map(Some)
                }) {
                    Ok(Some(Some(mut row))) if row.guard_unique && row.post_unique => {
                        apply_pc_translation(&mut row.sample, pc_name, next_name, pc_mode);
                        let stl_hit = row
                            .sample
                            .pre_memory
                            .iter()
                            .any(|cell| cell.value.is_some() && state.written_addrs.contains(&cell.address));
                        let sts_hit =
                            row.sample.checks.written_memory.iter().any(|addr| state.written_addrs.contains(addr));
                        StepSolveOutcome::Solved {
                            sample: row.sample,
                            bytes,
                            guard_vector: row.guard_vector,
                            raw_hit,
                            stl_hit,
                            sts_hit,
                        }
                    }
                    Ok(Some(_)) => StepSolveOutcome::Unsat,
                    Ok(None) => StepSolveOutcome::Unknown,
                    Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => {
                        StepSolveOutcome::Cancelled
                    }
                    Err(_) => StepSolveOutcome::Unsat,
                }
            }
            other => other,
        }
    });

    // 7. 跨路径唯一性认证：仅对 encoding_mask 命中的其他候选路径验证无第二条接纳路径，
    // 确保在线合成与离线 prove_chain_with_context 100% 等价。
    let StepSolveOutcome::Solved { sample, bytes, guard_vector, raw_hit, stl_hit, sts_hit } = solved else {
        return solved;
    };
    let Some(step_bits) = isa.encoding_le_bytes_to_bitstring(&bytes) else {
        return StepSolveOutcome::Unsat;
    };
    let mut probe_pre_regs = state.current_regs.clone();
    for (name, val) in &sample.pre_registers {
        if matches!(name.as_str(), "$instruction" | "$encoding") || name == pc_name || name == next_name {
            continue;
        }
        probe_pre_regs.entry(name.clone()).or_insert_with(|| val.clone());
    }
    probe_pre_regs.remove("$instruction");
    probe_pre_regs.insert("$encoding".into(), json!({"bits": step_bits}));

    let mut probe_mem_map = state.current_mem.clone();
    for cell in &sample.pre_memory {
        if let Some(b) = cell.value {
            probe_mem_map.entry(cell.address).or_insert(b);
        }
    }
    let probe_pre_mem: Vec<MemoryCell> =
        probe_mem_map.into_iter().map(|(address, b)| MemoryCell { address, value: Some(b), bytes: 1 }).collect();

    for (other_idx, ((other, mask), other_profile)) in paths.iter().zip(encoding_masks).zip(profiles).enumerate() {
        if other_idx == path_index {
            continue;
        }
        if isla_lib::executor::program_control::stopping() {
            return StepSolveOutcome::Cancelled;
        }
        if let Some(m) = mask {
            if !m.matches(&step_bits) {
                continue;
            }
        }
        if other.path.pre.keys().any(|name| state.nondeterministic_registers.contains(name)) {
            continue;
        }
        let other_pc_mode = resolve_pc_mode(
            &other.path,
            pc_name,
            next_name,
            state.current_pc,
            insn_len,
            state.pc_width,
            other_profile.pc_independent,
        );
        let mut local_pre = probe_pre_regs.clone();
        match other_pc_mode {
            PcMode::Exact => {
                local_pre.insert(pc_name.into(), u64_to_json_bits(state.current_pc, state.pc_width));
                local_pre.insert(next_name.into(), u64_to_json_bits(state.current_pc + insn_len, state.pc_width));
            }
            PcMode::Translate { width, old_pc, old_next, .. } => {
                local_pre.insert(pc_name.into(), u64_to_json_bits(old_pc, width));
                local_pre.insert(next_name.into(), u64_to_json_bits(old_next, width));
            }
            PcMode::Incompatible => continue,
        }
        let step_input = Sample {
            terminal: Terminal::Normal,
            schema_version: 1,
            sample_id: base_sample.sample_id,
            mode: base_sample.mode.clone(),
            path_signature: other.signature,
            clause_id: other.clause_id.clone(),
            class_id: None,
            truncated: false,
            pre_registers: local_pre,
            post_registers: BTreeMap::new(),
            checks: Default::default(),
            isa_state: BTreeMap::new(),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: probe_pre_mem.clone(),
            post_memory: Vec::new(),
            result: Value::Null,
            ret_val: String::new(),
            shadow: None,
        };
        let remaining = chain_deadline.saturating_duration_since(Instant::now()).min(step_timeout);
        if remaining.is_zero() {
            return StepSolveOutcome::Unknown;
        }
        let other_judged = context.with_solver(&other.checkpoint, |solver| {
            isla_lib::smt::with_interruptible_query(remaining, || {
                other.path.judge(solver, shared, &step_input, &other.records, other.signature, |_, _| Ok(())).map(Some)
            })
        });
        match other_judged {
            Ok(Some(None)) => continue,
            Ok(Some(Some(_))) => return StepSolveOutcome::Unsat,
            Ok(None) => return StepSolveOutcome::Unknown,
            Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => {
                return StepSolveOutcome::Cancelled
            }
            Err(_) => return StepSolveOutcome::Unsat,
        }
    }

    StepSolveOutcome::Solved { sample, bytes, guard_vector, raw_hit, stl_hit, sts_hit }
}

/// 独立重放认证整条前向链式序列 $S_0 \xrightarrow{I_1} S_1 \xrightarrow{I_2} \dots \xrightarrow{I_k} S_k$，
/// 同时返回后缀每条 payload 指令对应的 `DagClassKey` 供 DAG Coverage 点亮。
#[allow(clippy::too_many_arguments)]
pub(in crate::isarch::fuzz) fn prove_chain_with_steps_and_context<B: BV>(
    input: &Sample,
    external_corpus: bool,
    view: ResidentView<'_, B>,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    isa: &dyn Isa,
    replay: Option<&dyn Isa>,
    ctx: &mut ManagedContext,
) -> Result<Option<(JudgedSample, String, Vec<super::super::dag_coverage::DagClassKey>)>, ExecError> {
    let paths = view.paths;
    assert!(paths.iter().all(|path| view.clauses.contains_key(&path.clause_id)), "驻留路径缺少子句目录项");
    let Some(spec) = &input.shadow else { return Ok(None) };
    if !spec.is_chained() || !(1..=5).contains(&spec.chained_suffix.len()) || !spec.prelude.is_empty() {
        return Ok(None);
    }
    let Some((pc_name, next_name)) = isa.chain_entry_registers() else { return Ok(None) };
    let Some(start_pc) = isa.chain_start_pc(input) else { return Ok(None) };
    let Some((_, pc_width)) = json_bits_u64(input.pre_registers.get(pc_name).unwrap_or(&Value::Null)) else {
        return Ok(None);
    };
    let Some(main_bytes) = encoding_bytes_from_sample(input, isa) else { return Ok(None) };
    if !spec.chained_suffix.iter().all(|bytes| isa.chain_encoding_allowed(input, bytes)) {
        return Ok(None);
    }

    let encoding_masks: Vec<Option<EncodingMask>> = paths.iter().map(extract_encoding_mask).collect();
    let profiles: Vec<ChainStepProfile> = paths.iter().map(|p| ChainStepProfile::new(p, shared, isa)).collect();

    // 第 1 步：认证主指令 I_1（匹配 S_0 与 initial_mem）。
    let mut step1_accepted: Option<(usize, JudgedSample, String)> = None;
    let main_bits = isa.encoding_le_bytes_to_bitstring(&main_bytes);
    for (path_idx, (path, mask)) in paths.iter().zip(&encoding_masks).enumerate() {
        if isla_lib::executor::program_control::stopping() {
            return Err(ExecError::ProgramStopped);
        }
        if !input.clause_id.is_empty() && input.clause_id != path.clause_id {
            continue;
        }
        if let (Some(bits), Some(m)) = (&main_bits, mask) {
            if !m.matches(bits) {
                continue;
            }
        }
        let judged = ctx.with_solver(&path.checkpoint, |solver| {
            let consume = |sample: &mut Sample, model: &mut Model<B>| {
                sample.clause_id.clone_from(&path.clause_id);
                sample.isa_state = crate::isarch::samples::isa_state(target, sample, model, shared)?;
                Ok(())
            };
            path.path.judge(solver, shared, input, &path.records, path.signature, consume)
        })?;
        if let Some(row) = judged {
            if step1_accepted.is_some() {
                return Err(ExecError::Type(
                    format!("链式输入 {} 主指令被多条路径接纳", input.sample_id),
                    SourceLoc::unknown(),
                ));
            }
            step1_accepted = Some((path_idx, row, path.clause_id.clone()));
        }
    }
    let Some((step1_path_idx, mut step1_judged, step1_clause)) = step1_accepted else { return Ok(None) };

    // 主指令必须顺序退休才能衔接后缀指令。
    let Some(mut current_pc) = sample_step_sequential_next(
        &step1_judged.sample,
        pc_name,
        next_name,
        start_pc,
        main_bytes.len() as u64,
        pc_width,
        isa,
    ) else {
        return Ok(None);
    };

    // 初始化链式重放状态：初始寄存器取 input.pre_registers（含回填的后续读取寄存器），
    // 并以 step1 认证结果为准推进到 S_1。
    let mut initial_regs = input.pre_registers.clone();
    for (k, v) in &step1_judged.sample.pre_registers {
        initial_regs.insert(k.clone(), v.clone());
    }
    let mut current_regs = initial_regs.clone();
    for (k, v) in &step1_judged.sample.post_registers {
        if !matches!(k.as_str(), "$instruction" | "$encoding") {
            current_regs.insert(k.clone(), v.clone());
        }
    }
    let mut initial_mem: BTreeMap<u64, Option<u8>> = BTreeMap::new();
    let mut current_mem: BTreeMap<u64, u8> = BTreeMap::new();
    for cell in &input.pre_memory {
        initial_mem.insert(cell.address, cell.value);
        if let Some(b) = cell.value {
            current_mem.insert(cell.address, b);
        }
    }
    for cell in &step1_judged.sample.post_memory {
        let Some(b) = cell.value else { return Ok(None) };
        initial_mem.entry(cell.address).or_insert(None);
        current_mem.insert(cell.address, b);
    }
    let mut written_addrs = step1_judged.sample.checks.written_memory.clone();
    let mut written_registers = step1_judged.sample.checks.written_registers.clone();
    let mut nondeterministic_registers = step1_judged.sample.checks.nondeterministic_registers.clone();
    let mut nondet_steps: Vec<(usize, Sample)> = Vec::new();
    let mut nondet_origins: BTreeMap<String, usize> = BTreeMap::new();
    if !nondeterministic_registers.is_empty() {
        let step_id = nondet_steps.len();
        nondet_steps.push((step1_path_idx, input.clone()));
        for name in &nondeterministic_registers {
            nondet_origins.insert(name.clone(), step_id);
        }
    }
    let mut final_terminal = step1_judged.sample.terminal.clone();
    let mut final_result = step1_judged.sample.result.clone();
    let mut final_ret_val = step1_judged.sample.ret_val.clone();

    let total_payload_len = main_bytes.len() as u64 + spec.chained_suffix.iter().map(|b| b.len() as u64).sum::<u64>();
    let Some(payload_end) = start_pc.checked_add(total_payload_len) else { return Ok(None) };
    let mut step_classes: Vec<super::super::dag_coverage::DagClassKey> = Vec::with_capacity(spec.chained_suffix.len());

    // 第 2..=k 步：逐条重放后缀指令，确保每一步在完整路径池上唯一且确定性接纳。
    for (step_idx, step_bytes) in spec.chained_suffix.iter().enumerate() {
        let Some(step_bits) = isa.encoding_le_bytes_to_bitstring(step_bytes) else { return Ok(None) };
        let insn_len = step_bytes.len() as u64;
        let is_last = step_idx + 1 == spec.chained_suffix.len();

        let mut step_pre_regs = current_regs.clone();
        step_pre_regs.remove("$instruction");
        step_pre_regs.insert("$encoding".into(), json!({"bits": step_bits}));
        let step_pre_mem: Vec<MemoryCell> =
            current_mem.iter().map(|(&address, &b)| MemoryCell { address, value: Some(b), bytes: 1 }).collect();

        let mut step_accepted: Option<(usize, Sample, Sample, String)> = None;
        for (path_idx, ((resident, mask), profile)) in paths.iter().zip(&encoding_masks).zip(&profiles).enumerate() {
            if isla_lib::executor::program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            if let Some(m) = mask {
                if !m.matches(&step_bits) {
                    continue;
                }
            }
            if resident.path.pre.keys().any(|name| nondeterministic_registers.contains(name)) {
                continue;
            }
            let pc_mode = resolve_pc_mode(
                &resident.path,
                pc_name,
                next_name,
                current_pc,
                insn_len,
                pc_width,
                profile.pc_independent,
            );
            if matches!(pc_mode, PcMode::Incompatible) {
                continue;
            }
            let mut local_pre = step_pre_regs.clone();
            match pc_mode {
                PcMode::Exact => {
                    local_pre.insert(pc_name.into(), u64_to_json_bits(current_pc, pc_width));
                    local_pre.insert(next_name.into(), u64_to_json_bits(current_pc + insn_len, pc_width));
                }
                PcMode::Translate { width, old_pc, old_next, .. } => {
                    local_pre.insert(pc_name.into(), u64_to_json_bits(old_pc, width));
                    local_pre.insert(next_name.into(), u64_to_json_bits(old_next, width));
                }
                PcMode::Incompatible => continue,
            }
            let step_input = Sample {
                terminal: Terminal::Normal,
                schema_version: 1,
                sample_id: input.sample_id,
                mode: input.mode.clone(),
                path_signature: resident.signature,
                clause_id: resident.clause_id.clone(),
                class_id: None,
                truncated: false,
                pre_registers: local_pre,
                post_registers: BTreeMap::new(),
                checks: Default::default(),
                isa_state: BTreeMap::new(),
                pre_tags: Default::default(),
                post_tags: Default::default(),
                pre_memory: step_pre_mem.clone(),
                post_memory: Vec::new(),
                result: Value::Null,
                ret_val: String::new(),
                shadow: None,
            };
            let judged = ctx.with_solver(&resident.checkpoint, |solver| {
                resident.path.judge(solver, shared, &step_input, &resident.records, resident.signature, |_, _| Ok(()))
            })?;
            if let Some(mut row) = judged {
                if !row.guard_unique || !row.post_unique {
                    return Ok(None);
                }
                apply_pc_translation(&mut row.sample, pc_name, next_name, pc_mode);
                if step_accepted.is_some() {
                    return Err(ExecError::Type(
                        format!("链式输入 {} 第 {} 步被多条路径接纳", input.sample_id, step_idx + 2),
                        SourceLoc::unknown(),
                    ));
                }
                step_accepted = Some((path_idx, step_input, row.sample, row.guard_vector));
            }
        }
        let Some((step_path_idx, step_input, step_sample, step_guard_vector)) = step_accepted else { return Ok(None) };
        step_classes.push(super::super::dag_coverage::DagClassKey::new(
            paths[step_path_idx].clause_id.clone(),
            paths[step_path_idx].signature,
            step_guard_vector,
        ));

        for cell in step_sample.pre_memory.iter().chain(&step_sample.post_memory) {
            if !isa.chain_memory_addr_allowed(input, cell.address, start_pc, payload_end) {
                return Ok(None);
            }
        }
        for cell in &step_sample.post_memory {
            let Some(b) = cell.value else { return Ok(None) };
            initial_mem.entry(cell.address).or_insert(None);
            current_mem.insert(cell.address, b);
            if step_sample.checks.written_memory.contains(&cell.address) {
                written_addrs.insert(cell.address);
            }
        }
        for (k, v) in &step_sample.post_registers {
            if !matches!(k.as_str(), "$instruction" | "$encoding") {
                current_regs.insert(k.clone(), v.clone());
            }
        }
        for name in &step_sample.checks.written_registers {
            if !step_sample.checks.nondeterministic_registers.contains(name) {
                nondeterministic_registers.remove(name);
                nondet_origins.remove(name);
            }
        }
        written_registers.extend(step_sample.checks.written_registers.iter().cloned());
        if !step_sample.checks.nondeterministic_registers.is_empty() {
            let step_id = nondet_steps.len();
            nondet_steps.push((step_path_idx, step_input));
            for name in &step_sample.checks.nondeterministic_registers {
                nondeterministic_registers.insert(name.clone());
                nondet_origins.insert(name.clone(), step_id);
            }
        }
        final_terminal = step_sample.terminal.clone();
        final_result = step_sample.result.clone();
        final_ret_val = step_sample.ret_val.clone();

        if !is_last {
            let Some(next_pc) =
                sample_step_sequential_next(&step_sample, pc_name, next_name, current_pc, insn_len, pc_width, isa)
            else {
                return Ok(None);
            };
            current_pc = next_pc;
        }
    }

    // 校验所有内存字节不与载荷代码区/保留区冲突。
    if initial_mem.keys().any(|&a| !isa.chain_memory_addr_allowed(input, a, start_pc, payload_end)) {
        return Ok(None);
    }

    let mut preserved_registers = BTreeSet::new();
    for (name, pre_val) in &initial_regs {
        if matches!(name.as_str(), "$instruction" | "$encoding")
            || name == pc_name
            || name == next_name
            || written_registers.contains(name)
            || nondeterministic_registers.contains(name)
        {
            continue;
        }
        if current_regs.get(name) == Some(pre_val) {
            preserved_registers.insert(name.clone());
        }
    }

    let pre_memory: Vec<MemoryCell> =
        initial_mem.iter().map(|(&address, &value)| MemoryCell { address, value, bytes: 1 }).collect();
    let post_memory: Vec<MemoryCell> = initial_mem
        .keys()
        .map(|&address| MemoryCell { address, value: current_mem.get(&address).copied(), bytes: 1 })
        .collect();

    let mut final_sample = Sample {
        terminal: final_terminal,
        schema_version: 1,
        sample_id: input.sample_id,
        mode: step1_judged.sample.mode.clone(),
        path_signature: step1_judged.sample.path_signature,
        clause_id: step1_clause.clone(),
        class_id: input.class_id,
        truncated: false,
        pre_registers: initial_regs,
        post_registers: current_regs,
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers,
            preserved_registers,
            written_memory: written_addrs,
            nondeterministic_registers,
        },
        isa_state: step1_judged.sample.isa_state.clone(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory,
        post_memory,
        result: final_result,
        ret_val: final_ret_val,
        shadow: input.shadow.clone(),
    };

    if external_corpus {
        if input.terminal != final_sample.terminal
            || input.result != final_sample.result
            || input.checks.nondeterministic_registers != final_sample.checks.nondeterministic_registers
        {
            return Ok(None);
        }
        let mut by_step: BTreeMap<usize, Vec<&str>> = BTreeMap::new();
        for name in &input.checks.nondeterministic_registers {
            let Some(&step_id) = nondet_origins.get(name) else { return Ok(None) };
            by_step.entry(step_id).or_default().push(name.as_str());
        }
        for (step_id, regs) in by_step {
            let (path_idx, base_step_input) = &nondet_steps[step_id];
            let resident = &paths[*path_idx];
            let mut witness_sample = base_step_input.clone();
            witness_sample.post_registers.clear();
            witness_sample.checks.nondeterministic_registers.clear();
            for name in regs {
                let Some(witness) = input.post_registers.get(name) else { return Ok(None) };
                let Some(expected_val) = final_sample.post_registers.get(name) else { return Ok(None) };
                if !super::super::corpus::value_shape(witness, resident.path.post.get(name), shared)
                    || !json_value_same_shape(witness, expected_val)
                {
                    return Ok(None);
                }
                witness_sample.post_registers.insert(name.to_owned(), witness.clone());
                witness_sample.checks.nondeterministic_registers.insert(name.to_owned());
            }
            let valid = ctx.with_solver(&resident.checkpoint, |solver| {
                resident.path.check_register_witness(solver, shared, &witness_sample)
            })?;
            if !valid {
                return Ok(None);
            }
        }
        for name in &input.checks.nondeterministic_registers {
            let Some(witness) = input.post_registers.get(name) else { return Ok(None) };
            let Some(slot) = final_sample.post_registers.get_mut(name) else { return Ok(None) };
            slot.clone_from(witness);
        }
    }

    let spec_mut = final_sample.shadow.as_mut().unwrap();
    spec_mut.main_certified = true;
    spec_mut.chain_certified = true;
    spec_mut.actual_certified = false;
    spec_mut.installed = false;
    if replay.is_some_and(|isa| !isa.chain_installable(&final_sample)) {
        return Ok(None);
    }
    super::super::classifier::record_chain_proof(&mut final_sample, replay.is_some());
    step1_judged.sample = final_sample;
    Ok(Some((step1_judged, step1_clause, step_classes)))
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(in crate::isarch::fuzz) fn prove_chain_with_context<B: BV>(
    input: &Sample,
    external_corpus: bool,
    paths: &[ResidentPath<B>],
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    isa: &dyn Isa,
    replay: Option<&dyn Isa>,
    ctx: &mut ManagedContext,
) -> Result<Option<(JudgedSample, String)>, ExecError> {
    let clauses = super::super::classifier::live_clauses(paths, shared, target);
    let facts = crate::isarch::path_cache::analyze(paths, &mut Default::default());
    let view = ResidentView { paths, facts: &facts, clauses: &clauses };
    Ok(prove_chain_with_steps_and_context(input, external_corpus, view, shared, target, isa, replay, ctx)?
        .map(|(judged, clause, _)| (judged, clause)))
}

#[cfg(test)]
pub(in crate::isarch::fuzz) fn prove_chain<B: BV>(
    input: &Sample,
    paths: &[ResidentPath<B>],
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    isa: &dyn Isa,
    replay: Option<&dyn Isa>,
) -> Result<Option<(JudgedSample, String)>, ExecError> {
    let mut ctx = ManagedContext::new(isla_lib::smt::Config::for_model());
    prove_chain_with_context(input, false, paths, shared, target, isa, replay, &mut ctx)
}

impl<B: BV> ShadowCatalog<B> {
    /// 从已认证父样本（单指令或已有链）出发，前向追加 1..=(target-len) 条真实指令并维护精确状态推进。
    #[allow(clippy::too_many_arguments)]
    pub(in crate::isarch::fuzz) fn synthesize_chained_sequence(
        &self,
        parent: &Sample,
        credit: usize,
        config: ShadowGrowthConfig,
        shared: &SharedState<B>,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
        paths: &[ResidentPath<B>],
        context: &mut ManagedContext,
        metrics: &mut ChainMetrics,
        smt_timeout: Duration,
    ) -> ShadowSynthesizeOutcome {
        metrics.attempts += 1;
        let Some((pc_name, next_name)) = isa.chain_entry_registers() else {
            metrics.parent_ineligible_skips += 1;
            return ShadowSynthesizeOutcome::NoCandidate;
        };
        if self.chain_candidates.is_empty() {
            metrics.parent_ineligible_skips += 1;
            return ShadowSynthesizeOutcome::NoCandidate;
        }
        if let Some(prev) = &parent.shadow {
            if !prev.prelude.is_empty() {
                metrics.parent_ineligible_skips += 1;
                return ShadowSynthesizeOutcome::NoCandidate;
            }
            if prev.is_chained() && (!prev.chain_is_certified() || !config.allow_incremental_grow || credit == 0) {
                metrics.parent_ineligible_skips += 1;
                return ShadowSynthesizeOutcome::NoCandidate;
            }
        }
        let Some(mut state) = ChainState::from_parent(parent, pc_name, next_name, isa) else {
            metrics.parent_ineligible_skips += 1;
            return ShadowSynthesizeOutcome::NoCandidate;
        };
        let inherited_len = 1 + state.suffix.len();
        let target_len = if inherited_len == 1 {
            config.initial_chain_len.clamp(2, config.max_chain_len)
        } else {
            (inherited_len + 1 + (rng.next_u64() & 1) as usize).min(config.max_chain_len)
        };
        if target_len <= inherited_len || !(2..=6).contains(&target_len) {
            return ShadowSynthesizeOutcome::NoCandidate;
        }

        let max_step_bytes = self
            .chain_candidates
            .iter()
            .filter_map(|&idx| self.signatures[idx].encoding_bits)
            .map(|bits| u64::from(bits.div_ceil(8)))
            .max()
            .unwrap_or(0);
        let remaining_steps = (target_len - inherited_len) as u64;
        let existing_bytes = state.current_pc.saturating_sub(state.start_pc);
        let max_chain_bytes = existing_bytes.saturating_add(remaining_steps.saturating_mul(max_step_bytes));
        let io = self.extract_main_io(parent, isa);
        let mut added_steps = 0usize;
        let mut used_clauses: Vec<String> = vec![parent.clause_id.clone()];
        let mut step_records: Vec<Value> = Vec::new();
        let mut raw_hits = 0usize;
        let mut stl_hits = 0usize;
        let mut sts_hits = 0usize;
        let mut terminated_reason: Option<&'static str> = None;
        let mut saw_unknown = false;
        let chain_deadline = Instant::now() + smt_timeout.saturating_mul(2);

        let mut order = self.chain_candidates.clone();
        while 1 + state.suffix.len() < target_len {
            if Instant::now() >= chain_deadline {
                saw_unknown = true;
                metrics.step_timeout_skips += 1;
                metrics.step_unknown_truncations += 1;
                terminated_reason = Some("step_unknown");
                break;
            }
            let prefer_mem_hazard = !state.recent_written_addrs.is_empty();
            let raw_target = state.last_written_regs.choose(rng).map(|(_, r)| r.clone());
            let target_mem_addr = state.recent_written_addrs.first().copied();

            order.shuffle(rng);
            order.sort_by_key(|&idx| {
                let sig = &self.signatures[idx];
                let prof = &self.chain_profiles[idx];
                let mem_priority = if prefer_mem_hazard {
                    if prof.has_mem_read {
                        0u8 // Store-to-Load Forwarding 最高优先级
                    } else if prof.has_mem_write {
                        1u8 // Store-to-Store 合并次之
                    } else {
                        2u8
                    }
                } else {
                    0u8
                };
                let raw_priority = if let Some(ref reg) = raw_target {
                    if sig.srcs.iter().any(|r| r.domain.contains_key(reg)) || sig.implicit_srcs.contains(reg) {
                        0u8
                    } else {
                        1u8
                    }
                } else {
                    0u8
                };
                let clause_used = u8::from(used_clauses.contains(&sig.clause_id));
                // 优先顺序：访存冒险命中 -> RAW 寄存器命中 -> 新子句多样性。
                (mem_priority, raw_priority, clause_used)
            });

            let mut step_done = false;
            let mut step_unknown = false;
            // 单步最多探测 6 个排好序的候选路径，并受整次链合成墙钟上限约束。
            let mut tried = 0usize;
            for &idx in &order {
                let sig = &self.signatures[idx];
                if !self.node_allowed(sig, &io, isa) {
                    continue;
                }
                if tried >= MAX_CHAIN_CANDIDATES_PER_STEP {
                    break;
                }
                if Instant::now() >= chain_deadline {
                    step_unknown = true;
                    saw_unknown = true;
                    metrics.step_timeout_skips += 1;
                    break;
                }
                tried += 1;

                let solved = solve_next_step(
                    paths,
                    sig.path_index,
                    sig,
                    &self.chain_profiles,
                    &self.encoding_masks,
                    &state,
                    parent,
                    pc_name,
                    next_name,
                    raw_target.as_deref(),
                    target_mem_addr,
                    max_chain_bytes,
                    shared,
                    isa,
                    context,
                    smt_timeout,
                    chain_deadline,
                );
                match solved {
                    StepSolveOutcome::Solved {
                        sample: step_sample,
                        bytes,
                        guard_vector,
                        raw_hit,
                        stl_hit,
                        sts_hit,
                    } => {
                        let step_pc = state.current_pc;
                        let step_len = bytes.len() as u64;
                        match state.try_merge_step(parent, &step_sample, bytes, pc_name, next_name, shared, isa) {
                            Ok(()) => (),
                            Err(MergeReject::AddrConflict) => {
                                metrics.addr_conflict_rejects += 1;
                                continue;
                            }
                            Err(MergeReject::StateConflict) => continue,
                        }
                        added_steps += 1;
                        used_clauses.push(sig.clause_id.clone());
                        if raw_hit {
                            raw_hits += 1;
                            metrics.raw_dep_hits += 1;
                        }
                        if stl_hit {
                            stl_hits += 1;
                            metrics.stl_forward_hits += 1;
                        }
                        if sts_hit {
                            sts_hits += 1;
                            metrics.sts_coalesce_hits += 1;
                        }
                        step_records.push(json!({
                            "clause_id": sig.clause_id,
                            "path_signature": sig.path_signature,
                            "guard_vector": guard_vector,
                            "pc": format!("{step_pc:#x}"),
                            "raw_hit": raw_hit,
                            "stl_hit": stl_hit,
                            "sts_hit": sts_hit,
                        }));
                        step_done = true;

                        // 判断是否顺序退休：若发生 trap 或重定向，自然收口。
                        if let Some(next_pc) = sample_step_sequential_next(
                            &step_sample,
                            pc_name,
                            next_name,
                            step_pc,
                            step_len,
                            state.pc_width,
                            isa,
                        ) {
                            state.current_pc = next_pc;
                        } else {
                            if step_sample.terminal != Terminal::Normal || !result_is_retire(&step_sample.result, isa) {
                                metrics.trap_terminations += 1;
                                terminated_reason = Some("trap");
                            } else {
                                metrics.redirect_terminations += 1;
                                terminated_reason = Some("redirect");
                            }
                            break;
                        }
                        break;
                    }
                    StepSolveOutcome::Unsat => continue,
                    StepSolveOutcome::Unknown => {
                        metrics.step_timeout_skips += 1;
                        step_unknown = true;
                        saw_unknown = true;
                        if Instant::now() >= chain_deadline {
                            break;
                        }
                        continue;
                    }
                    StepSolveOutcome::Cancelled => return ShadowSynthesizeOutcome::Cancelled,
                    StepSolveOutcome::SolverError(err) => return ShadowSynthesizeOutcome::SolverError(err),
                }
            }
            if terminated_reason.is_some() {
                break;
            }
            if !step_done {
                if step_unknown {
                    metrics.step_unknown_truncations += 1;
                    terminated_reason = Some("step_unknown");
                } else {
                    metrics.step_unsat_truncations += 1;
                    terminated_reason = Some("step_unsat");
                }
                break;
            }
        }

        if added_steps == 0 {
            isla_lib::log!(
                isla_lib::log::SYM_EXEC,
                &format!(
                    "chain_synth_truncated clause={} sig={} reason={} inherited_len={}",
                    parent.clause_id,
                    parent.path_signature,
                    terminated_reason.unwrap_or("no_candidate"),
                    inherited_len
                )
            );
            return if saw_unknown { ShadowSynthesizeOutcome::Unknown } else { ShadowSynthesizeOutcome::NoCandidate };
        }

        let suffix = state.suffix.clone();
        let total_len = 1 + suffix.len();
        metrics.synthesized += 1;
        *metrics.length_hist.entry(total_len).or_default() += 1;

        let child = state.finalize(parent, pc_name, next_name);
        let spec = ShadowSpec { topology: "chained_sequence".into(), chained_suffix: suffix, ..Default::default() };
        let stats = json!({
            "chain_len": total_len,
            "inherited_len": inherited_len,
            "added_steps": added_steps,
            "raw_dep_hits": raw_hits,
            "stl_forward_hits": stl_hits,
            "sts_coalesce_hits": sts_hits,
            "terminated_reason": terminated_reason,
            "novelty_credit": credit,
            "steps": step_records,
        });
        isla_lib::log!(
            isla_lib::log::SYM_EXEC,
            &format!(
                "chain_synth_ok clause={} sig={} len={} added={} raw={} stl={} sts={} term={:?}",
                parent.clause_id,
                parent.path_signature,
                total_len,
                added_steps,
                raw_hits,
                stl_hits,
                sts_hits,
                terminated_reason
            )
        );
        ShadowSynthesizeOutcome::Synthesized(child, spec, false, stats)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::{
        bitvector::{b64::B64, BV},
        executor::samples::{SamplePath, Terminal},
        ir::{BitsSegment, Val},
        smt::{checkpoint, smtlib::Exp, Config, Context, Solver},
        source_loc::SourceLoc,
    };
    use std::collections::BTreeMap;

    #[test]
    fn extract_encoding_mask_handles_128_bit_symbolic_segment() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let sym = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert(Exp::Eq(
            Box::new(Exp::Extract(7, 0, Box::new(Exp::Var(sym)))),
            Box::new(Exp::Bits64(B64::new(0x5a, 8))),
        ));
        solver.assert(Exp::Eq(
            Box::new(Exp::Extract(127, 120, Box::new(Exp::Var(sym)))),
            Box::new(Exp::Bits64(B64::new(0xa5, 8))),
        ));

        let mut pre = BTreeMap::new();
        pre.insert("$encoding".to_string(), Val::MixedBits(vec![BitsSegment::Symbolic(sym)]));
        let resident = ResidentPath {
            coverage: Default::default(),
            clause_id: "test_128bit".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post: BTreeMap::new(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
            },
            records: Vec::new().into(),
            signature: 42,
            pure_definitions: Vec::new(),
        };

        let expected_mask = (0xffu128 << 120) | 0xffu128;
        let expected_value = (0xa5u128 << 120) | 0x5au128;
        let mask = extract_encoding_mask(&resident).expect("应能提取 128 位符号段掩码");
        assert_eq!(mask, EncodingMask { width: 128, fixed_mask: expected_mask, fixed_value: expected_value });

        let matching = format!("{:08b}{}{:08b}", 0xa5u8, "0".repeat(112), 0x5au8);
        let mismatching = format!("{:08b}{}{:08b}", 0xa5u8, "0".repeat(112), 0x5bu8);
        assert!(mask.matches(&matching));
        assert!(!mask.matches(&mismatching));
    }
}
