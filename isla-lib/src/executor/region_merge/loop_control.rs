//! 按已认证的循环控制值推演，将片段交回原区域的汇合与交付逻辑。
use super::*;
use crate::ir::regions::loop_control::{
    recursive_control, EntryIterations, RecursiveControl, Site as ControlSite, Source, WidthInput,
};

mod shared_prefix;
use crate::ir::regions::RegionKind;
use crate::primop_util::{guarded_integer_expr, smt_value};
use crate::smt::FiniteDomain;
pub(super) use shared_prefix::try_shared_prefix;
pub(in crate::executor) use shared_prefix::{check_shared_prefix, PendingLoopSplit};
use smtlib::Exp::{And, Bits, Bits64, Bool, Eq, Extract, Not, Or, Var};
use std::collections::BTreeMap;
use std::ops::Range;

#[derive(Clone, Debug)]
struct Candidate<B> {
    value: Val<B>,
    guard: smtlib::Exp<Sym>,
    choices: HashMap<Sym, bool>,
}

fn candidate_bits(value: &smtlib::Exp<Sym>) -> Option<Vec<bool>> {
    match value {
        Bits(bits) => Some(bits.clone()),
        Bits64(bits) => Some((0..bits.len()).map(|i| bits.lower_u64() & (1 << i) != 0).collect()),
        _ => None,
    }
}

fn typed<B: BV>(value: &smtlib::Exp<Sym>, ty: &Ty<Name>) -> Option<Val<B>> {
    match (value, ty) {
        (Bool(value), Ty::Bool) => return Some(Val::Bool(*value)),
        (smtlib::Exp::Enum(member), Ty::Enum(name)) if member.enum_id.to_name() == *name => {
            return Some(Val::Enum(*member));
        }
        _ => (),
    }
    let bits = candidate_bits(value)?;
    let width = bits.len() as u32;
    let integer = || bits.iter().rev().fold(0u128, |value, bit| (value << 1) | u128::from(*bit));
    match ty {
        Ty::I64 if width == 64 => Some(Val::I64(integer() as i64)),
        Ty::I128 if width == 128 => Some(Val::I128(integer() as i128)),
        Ty::Bits(n) if *n != width => None,
        Ty::Bits(_) | Ty::AnyBits if width <= B::MAX_WIDTH => {
            let literal =
                format!("0b{}", bits.iter().rev().map(|bit| if *bit { '1' } else { '0' }).collect::<String>());
            B::from_str(&literal).map(Val::Bits)
        }
        _ => None,
    }
}

fn candidate_key(value: &smtlib::Exp<Sym>) -> Option<Vec<bool>> {
    match value {
        Bool(value) => Some(vec![*value]),
        smtlib::Exp::Enum(member) => Some((0..usize::BITS).map(|bit| member.member & (1 << bit) != 0).collect()),
        _ => candidate_bits(value),
    }
}

fn and(a: smtlib::Exp<Sym>, b: smtlib::Exp<Sym>) -> smtlib::Exp<Sym> {
    if a == Bool(true) {
        b
    } else if b == Bool(true) {
        a
    } else {
        And(Box::new(a), Box::new(b))
    }
}

fn guarded<B: BV>(
    value: &Val<B>,
    ty: &Ty<Name>,
    solver: &Solver<B>,
    info: SourceLoc,
) -> Option<BTreeMap<Vec<bool>, Candidate<B>>> {
    let mut found = BTreeMap::<Vec<bool>, Candidate<B>>::new();
    let mut pending = vec![(value, Bool(true), HashMap::new())];
    while let Some((value, guard, choices)) = pending.pop() {
        if let Val::Guarded(selector, values) = value {
            let selected = choices.get(selector).copied().or_else(|| solver.structural_bool(&Var(*selector)));
            for (side, next) in [(true, &values.0), (false, &values.1)] {
                if selected.is_some_and(|selected| selected != side) {
                    continue;
                }
                let mut choices = choices.clone();
                choices.insert(*selector, side);
                let condition = if side { Var(*selector) } else { Not(Box::new(Var(*selector))) };
                pending.push((next, and(guard.clone(), condition), choices));
            }
        } else {
            let literal = smt_value(value, info).ok()?;
            let bits = candidate_key(&literal)?;
            let value = typed(&literal, ty)?;
            found
                .entry(bits)
                .and_modify(|candidate| {
                    candidate.guard = Or(Box::new(candidate.guard.clone()), Box::new(guard.clone()));
                    candidate.choices.retain(|sym, side| choices.get(sym) == Some(side));
                })
                .or_insert(Candidate { value, guard, choices });
        }
    }
    Some(found)
}

#[derive(Clone, Copy)]
enum DomainUse {
    Operand,
    Entry,
    RegisterIndex(usize),
}

fn candidate_status<B: BV>(solver: &mut Solver<B>, guard: &smtlib::Exp<Sym>, info: SourceLoc) -> Option<SmtResult> {
    match solver.structural_bool(guard) {
        Some(true) => Some(SmtResult::Sat),
        Some(false) => Some(SmtResult::Unsat),
        None if solver.region_queries_deferred() => None,
        None => solver.check_candidate_sat_with(guard, info),
    }
}

fn domain<B: BV>(
    value: &Val<B>,
    ty: &Ty<Name>,
    solver: &mut Solver<B>,
    info: SourceLoc,
    usage: DomainUse,
) -> Result<Option<Vec<Candidate<B>>>, ExecError> {
    let (known, candidates): (_, BTreeMap<_, _>) = match value {
        Val::Guarded(..) => {
            let Some(values) = guarded(value, ty, solver, info) else { return Ok(None) };
            (false, values)
        }
        Val::Symbolic(sym) => {
            let resolve = |solver: &Solver<B>| {
                match (solver.resolve_scalar(*sym, info), usage) {
                    (FiniteDomain::Unknown, DomainUse::RegisterIndex(registers)) => {
                        // 只枚举原符号的已证范围。寄存器组大小本身不能排除越界输入。
                        let width = solver.length(*sym).expect("寄存器下标必须为位向量");
                        let upper = if width < usize::BITS && (1usize << width) <= registers {
                            Some((1u128 << width) - 1)
                        } else {
                            solver.structural_unsigned_upper(*sym)
                        };
                        match upper.filter(|upper| *upper < registers as u128) {
                            Some(upper) => FiniteDomain::Bounded(
                                (0..=upper as u64).map(|index| smtlib::bits64(index, width)).collect(),
                            ),
                            None => FiniteDomain::Unknown,
                        }
                    }
                    (FiniteDomain::Unknown, _) if matches!(ty, Ty::I64 | Ty::I128) => {
                        solver.project_loop_domain(*sym, matches!(usage, DomainUse::Entry))
                    }
                    (domain, _) => domain,
                }
            };
            let resolved = resolve(solver);
            let (known, values) = match resolved {
                FiniteDomain::Known(values) => (true, values),
                FiniteDomain::Bounded(values) => (false, values),
                FiniteDomain::Unknown if matches!(ty, Ty::Bool) => (false, vec![Bool(false), Bool(true)]),
                FiniteDomain::Unknown if matches!(ty, Ty::Enum(_)) => {
                    let Some(values) = solver.enum_domain(*sym) else { return Ok(None) };
                    (false, values)
                }
                FiniteDomain::Unknown => return Ok(None),
            };
            let mut candidates = BTreeMap::new();
            for literal in values {
                let (Some(bits), Some(value)) = (candidate_key(&literal), typed(&literal, ty)) else {
                    return Ok(None);
                };
                candidates.insert(
                    bits,
                    Candidate { value, guard: Eq(Box::new(Var(*sym)), Box::new(literal)), choices: HashMap::new() },
                );
            }
            (known, candidates)
        }
        _ => return Ok(None),
    };
    if matches!(usage, DomainUse::RegisterIndex(registers) if candidates.len() > registers) {
        // 组内偏移的来源有时是宽整数；此处不截取其候选。
        return Ok(None);
    }
    let mut feasible = Vec::new();
    // 高位优先，稳定地按无符号位模式排序。类型由声明保留。
    let mut ordered: Vec<_> = candidates.into_iter().collect();
    ordered.sort_unstable_by(|(a, _), (b, _)| a.iter().rev().cmp(b.iter().rev()));
    for (_, candidate) in ordered {
        let status = if known { Some(SmtResult::Sat) } else { candidate_status(solver, &candidate.guard, info) };
        // 未查询的候选保留原守卫，由区域的出口策略决定是否认证。
        match status {
            None | Some(SmtResult::Sat) => feasible.push(candidate),
            Some(SmtResult::Unsat) => (),
            Some(SmtResult::Error(SmtError::ProgramStopped)) => return Err(ExecError::ProgramStopped),
            Some(SmtResult::Error(_) | SmtResult::Unproven(_)) => return Ok(None),
        }
    }
    Ok((!feasible.is_empty()).then_some(feasible))
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Target {
    Argument { index: usize, exit: Option<(Name, usize)> },
    Local(Name),
    RegisterIndex(Name),
    Field(Name, Arc<[Name]>),
    Locals(Arc<[Name]>),
    Iterations { slots: Arc<[Name]>, prefixes: Arc<[Vec<IterationPrefix>]>, exit_when: bool },
}

/// 同轮数的所有入口组合中，控制量保持不变的高位。
#[derive(Clone, Debug, PartialEq, Eq)]
struct IterationPrefix {
    first: u64,
    varying: u64,
}

impl IterationPrefix {
    fn new<B>(value: &Val<B>) -> Self {
        match value {
            Val::I64(value) => Self { first: *value as u64, varying: 0 },
            _ => Self { first: 0, varying: u64::MAX },
        }
    }

    fn include<B>(&mut self, value: &Val<B>) {
        match value {
            Val::I64(value) => self.varying |= self.first ^ (*value as u64),
            _ => self.varying = u64::MAX,
        }
    }

    fn bind<B: BV>(&self, value: &Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
        let width = u64::BITS - self.varying.leading_zeros();
        if width == 0 {
            return Ok(Val::I64(self.first as i64));
        }
        if width == u64::BITS && !matches!(value, Val::Guarded(..)) {
            return Ok(value.clone());
        }
        let term = guarded_integer_expr(value, info)?;
        let term = if width == u64::BITS {
            term
        } else {
            let low = Extract(width - 1, 0, Box::new(term));
            let high = self.first >> width;
            if high == 0 {
                smtlib::Exp::ZeroExtend(u64::BITS - width, Box::new(low))
            } else {
                smtlib::Exp::Concat(Box::new(Bits64(B64::new(high, u64::BITS - width))), Box::new(low))
            }
        };
        Ok(Val::Symbolic(solver.define_const(term, info)))
    }
}

#[derive(Clone)]
enum Candidates<B> {
    Finite { values: Arc<[Candidate<B>]>, range: Range<usize> },
    // 位宽证明了倒数参数的完整域。逐位拆片把余集留给组织者，避免预先生成 2^width 个值。
    Bits { symbol: Sym, value: B, remaining: u32 },
}

impl<B: BV> From<Vec<Candidate<B>>> for Candidates<B> {
    fn from(values: Vec<Candidate<B>>) -> Self {
        let range = 0..values.len();
        Self::Finite { values: values.into(), range }
    }
}

impl<B: BV> Candidates<B> {
    fn guard(&self) -> smtlib::Exp<Sym> {
        match self {
            Self::Finite { values, range } => values[range.start].guard.clone(),
            Self::Bits { symbol, remaining, .. } => {
                let bit = remaining.checked_sub(1).expect("选定的控制量没有拆片守卫");
                Eq(Box::new(Extract(bit, bit, Box::new(Var(*symbol)))), Box::new(Bits64(B64::new(0, 1))))
            }
        }
    }

    fn union(&self, skip: usize) -> smtlib::Exp<Sym> {
        let Self::Finite { values, range } = self else { unreachable!("共享只使用显式有限域") };
        values[range.start + skip..range.end]
            .iter()
            .map(|candidate| candidate.guard.clone())
            .reduce(|a, b| Or(Box::new(a), Box::new(b)))
            .expect("拆分两侧都必须有候选")
    }

    fn restrict(&mut self, selected: bool) {
        match self {
            Self::Finite { range, .. } => {
                if selected {
                    range.end = range.start + 1;
                } else {
                    range.start += 1;
                }
                assert!(range.start < range.end);
            }
            Self::Bits { value, remaining, .. } => {
                *remaining -= 1;
                if !selected {
                    *value = *value | (B::new(1, value.len()) << B::new(u64::from(*remaining), value.len()));
                }
            }
        }
    }

    fn selected(&self) -> Option<Cow<'_, Candidate<B>>> {
        match self {
            Self::Finite { values, range } if range.len() == 1 => Some(Cow::Borrowed(&values[range.start])),
            Self::Bits { value, remaining: 0, .. } => {
                Some(Cow::Owned(Candidate { value: Val::Bits(*value), guard: Bool(true), choices: HashMap::new() }))
            }
            _ => None,
        }
    }

    fn trim(&mut self, solver: &Solver<B>) {
        while matches!(self, Self::Bits { remaining, .. } if *remaining > 0) {
            let Some(zero) = solver.structural_bool(&self.guard()) else { break };
            self.restrict(zero);
        }
    }
}

#[derive(Clone)]
pub(in crate::executor) struct Retry<B> {
    function: Name,
    pc: usize,
    depth: usize,
    target: Target,
    info: SourceLoc,
    candidates: Candidates<B>,
    shared: Option<Arc<shared_prefix::Recovery<B>>>,
    segment_widths: Arc<[SegmentWidth]>,
}

impl<B: BV> Retry<B> {
    pub(super) fn singleton_index(&self) -> usize {
        let Candidates::Finite { range, .. } = &self.candidates else { unreachable!() };
        assert_eq!(range.len(), 1);
        range.start
    }

    pub(super) fn same_singleton(&self, other: &Self) -> bool {
        match (&self.candidates, &other.candidates) {
            (Candidates::Finite { values, range }, Candidates::Finite { values: other_values, range: other_range }) => {
                range.len() == 1 && range == other_range && Arc::ptr_eq(values, other_values)
            }
            _ => false,
        }
    }

    pub(super) fn exit_slices<'ctx>(&self, solver: &Solver<'ctx, B>) -> Vec<LoopExitSlice<'ctx>> {
        match &self.candidates {
            Candidates::Finite { values, range } if self.is_local() && range.len() > 1 => {
                values[range.clone()].iter().map(|c| solver.loop_exit_slice(&c.guard, &c.choices)).collect()
            }
            _ => Vec::new(),
        }
    }

    pub(super) fn remainder_guard(&self) -> Option<smtlib::Exp<Sym>> {
        self.shared.as_ref().map(|_| self.candidates.union(1))
    }

    pub(super) fn single_iteration_group(&self) -> bool {
        matches!(self.target, Target::Iterations { .. }) && self.candidates.selected().is_some()
    }

    pub(super) fn is_local(&self) -> bool {
        !matches!(self.target, Target::Argument { .. })
    }

    pub(super) fn normal_exit(
        &self,
        frame: &LocalFrame<B>,
        region: &Arc<Region>,
        shared: &SharedState<B>,
    ) -> Option<normal_continuation::Pause> {
        let (function, pc, instrs, callee) = if let Target::Argument { exit, .. } = self.target {
            let (function, pc) = exit?;
            (function, pc, shared.functions[&function].2, true)
        } else {
            let pc = frame
                .loop_control_sites
                .as_ref()?
                .iter()
                .find(|site| site.region.as_ref().is_some_and(|owner| Arc::ptr_eq(owner, region)))?
                .normal_exit?;
            if !region.nodes.contains(&pc) || region.join == RegionPoint::Instruction(pc) {
                return None;
            }
            (frame.function_name, pc, frame.instrs, false)
        };
        // 若出口只把本地结果装入返回槽，已有返回汇合同时处理提前返回。
        // 在这里截断嵌套的有环区域会拆散尚未汇合的迭代，而没有共享续接可节省。
        let local = |name: &Name| !shared.registers.contains_key(name) && !frame.lets().contains_key(name);
        let forwarded = |exp: &Exp<Name>| matches!(exp, Exp::Unit) || matches!(exp, Exp::Id(n) if local(n));
        let forwards_return = instrs[pc..].iter().find(|instr| match instr {
            Instr::Decl(..) => false,
            Instr::Copy(Loc::Id(dest), exp, _) => !local(dest) || !forwarded(exp),
            Instr::Call(Loc::Id(dest), _, f, args, _) if shared.type_info.union_ctors.contains(f) => {
                !local(dest) || !args.iter().all(forwarded)
            }
            _ => true,
        });
        if matches!(forwards_return, Some(Instr::End)) {
            return None;
        }
        Some(normal_continuation::Pause {
            function,
            pc,
            depth: frame.backtrace.len() + usize::from(callee),
            callee_scope: callee.then(fresh_call_scope),
        })
    }

    fn matches(&self, frame: &LocalFrame<B>) -> bool {
        (self.function, self.pc, self.depth) == (frame.function_name, frame.pc, frame.backtrace.len())
    }

    pub(in crate::executor) fn remap(&mut self, remap: &crate::smt::SymRemap) {
        match &mut self.candidates {
            Candidates::Finite { values, .. } => {
                for candidate in Arc::make_mut(values) {
                    candidate.guard = remap.exp(&candidate.guard);
                    candidate.choices =
                        candidate.choices.iter().map(|(key, value)| (remap.get(*key), *value)).collect();
                }
            }
            Candidates::Bits { symbol, .. } => *symbol = remap.get(*symbol),
        }
    }

    pub(in crate::executor) fn collect(&self, vars: &mut HashSet<Sym, ahash::RandomState>) {
        match &self.candidates {
            Candidates::Finite { values, range } => {
                for candidate in &values[range.clone()] {
                    vars.extend(candidate.guard.variables());
                    vars.extend(candidate.choices.keys());
                }
            }
            Candidates::Bits { symbol, .. } => {
                vars.insert(*symbol);
            }
        }
    }
}

pub(super) fn select_arm<B: BV>(arm: &mut LocalFrame<B>, side: usize) {
    arm.loop_control_retry.as_mut().unwrap().candidates.restrict(side == 0);
}

/// 同线程相邻边界相减，排除其他 worker 在同一时间完成的工作。
pub(super) fn slice_counters() -> serde_json::Value {
    serde_json::json!({"thread": format!("{:?}",std::thread::current().id()),
        "cpu":crate::timing::thread_cpu_time().as_secs_f64(), "checks":crate::smt::thread_smt_check_count(),
        "process_z3_bytes":unsafe { z3_sys::Z3_get_estimated_alloc_size() },
        "simplifications":crate::smt::AST_SIMPLIFY_CALLS.get(),"merges":stats::THREAD_MERGES.get()})
}

pub(super) fn observe_slice<B>(point: &str, index: usize, tid: usize, state: &TaskState<B>) -> Result<(), ExecError> {
    #[cfg(test)]
    if let Some(hook) = &state.arm_test_hook {
        hook(&format!("slice/{point}/{index}"))?;
    }
    let _ = state;
    if crate::config::RegionOptions::current().progress || diagnostics::detail_enabled() {
        eprintln!(
            "{}",
            serde_json::json!({"kind":"loop_slice_worker", "action":point, "index":index, "worker":tid,
            "counters": slice_counters(), "unix_ms": std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_millis()})
        );
    }
    Ok(())
}

pub(super) type SliceCells<'a, 'ir, B> = &'a [(Retry<B>, Arc<parallel_arms::ArmCell<'ir, B>>)];

/// 批内共享入口快照，现场生成的逻辑臂在接收时绑定。
pub(super) fn slice_jobs<'a, 'ir: 'a, 'task, B: BV>(
    arm: &LocalFrame<'ir, B>,
    first_split: Option<(&Retry<B>, usize, &smtlib::Exp<Sym>)>,
    sink: &'a (impl ForkSink<'ir, 'task, B> + ?Sized),
    state: &TaskState<B>,
    solver: &mut Solver<B>,
    task: TaskId,
    fraction: &Fraction,
    timeout: PathTimeout,
    info: SourceLoc,
) -> Vec<(Retry<B>, Option<region_arm::ThreadSlot<'a>>, region_arm::ArmJob<'ir, B>)> {
    let remaining = match first_split {
        Some((retry, _, _)) => retry,
        None => {
            let [first, rest] = arm.region_arrivals.as_slice() else { return Vec::new() };
            let (Some(first), Some(rest)) = (&first.loop_control_retry, &rest.loop_control_retry) else {
                return Vec::new();
            };
            if !matches!((&first.candidates, &rest.candidates),
                (Candidates::Finite {values: a, range: x}, Candidates::Finite {values: b, range: y})
                if Arc::ptr_eq(a,b) && x.len() == 1 && x.end == y.start)
            {
                return Vec::new();
            }
            rest
        }
    };
    let Candidates::Finite { range, .. } = &remaining.candidates else { return Vec::new() };
    let range = range.start + usize::from(first_split.is_some())..range.end;
    if range.is_empty() {
        return Vec::new();
    }
    let Some(limits) = &state.execution_options else { return Vec::new() };
    let execution = arm.region_execution.as_ref().unwrap();
    if state.reverse_region_ready
        || !limits.path_merge.can_schedule_slices()
        || execution.remote_cancel.is_some()
        || execution.mode != MergeMode::Adaptive
        || state.stopping()
    {
        return Vec::new();
    }
    let Some(scheduler) = sink.arm_scheduler() else { return Vec::new() };
    let mut jobs = Vec::new();
    let mut rest = None;
    let mut checkpoint = None;
    for index in range.clone() {
        let Some(slot) = scheduler.threads.reserve() else { break };
        let (parent, rest) = rest.get_or_insert_with(|| {
            let parent =
                arm.region_arm.or_else(|| solver.current_logical_arm()).unwrap_or_else(|| solver.new_logical_arm(None));
            let frame = if let Some((retry, pc, guard)) = first_split {
                let mut frame = branch_arm(arm, pc, guard.clone(), parent);
                frame.loop_control_retry = Some(retry.clone());
                select_arm(&mut frame, 1);
                if frame.execution_limit_state.has_staged_jump_fork() {
                    cost::make_mut(&mut frame.execution_limit_state).consume_jump_fork(false);
                }
                frame
            } else {
                arm.region_arrivals[1].clone()
            };
            (parent, frame)
        });
        let selected = if index + 1 == range.end {
            rest.clone()
        } else {
            let retry = rest.loop_control_retry.as_ref().unwrap();
            let guard = retry.candidates.guard();
            let remainder = retry.remainder_guard().unwrap_or_else(|| Not(Box::new(guard.clone())));
            let mut selected = branch_arm(rest, rest.pc, guard, *parent);
            select_arm(&mut selected, 0);
            *rest = branch_arm(rest, rest.pc, remainder, *parent);
            select_arm(rest, 1);
            selected
        };
        let key = selected.loop_control_retry.as_ref().unwrap().clone();
        let guard = selected.local_state.speculative_access.as_ref().unwrap().guard.clone().unwrap();
        let mut base = selected;
        base.region_execution.as_mut().unwrap().verified_prefix = None;
        base.path_timing = super::super::path_timing::PathTiming::from_snapshot(arm.path_timing.fork_snapshot());
        let checkpoint =
            checkpoint.get_or_insert_with(|| solver.with_logical_arm(*parent, Solver::arm_entry_checkpoint)).clone();
        let job = region_arm::ArmJob {
            slice: Some((index, solver.region_queries_deferred())),
            pc: base.pc,
            base,
            entry: checkpoint.into(),
            options: solver.arm_context_options(),
            guard,
            task,
            fraction: fraction.clone(),
            timeout,
            info,
        };
        jobs.push((key, Some(slot), job));
    }
    jobs
}

fn install_choices<B: BV>(frame: &mut LocalFrame<B>, candidate: &Candidate<B>) {
    if let Some(choices) = &mut cost::make_mut(&mut frame.local_state).concrete_choices {
        for (&selector, &side) in &candidate.choices {
            assert!(choices.insert(selector, side).is_none_or(|old| old == side));
        }
    }
}

#[derive(Clone, Debug)]
struct SegmentWidth {
    slot: Name,
    ty: Ty<Name>,
    originals: BTreeMap<i128, i128>,
}

impl SegmentWidth {
    fn width<B: BV>(&self, count: &Val<B>, ty: &Ty<Name>) -> Option<Val<B>> {
        let count = integer_value(count)?;
        let original = *self.originals.get(&count)?;
        if original <= 0 || count <= 0 || original % count != 0 {
            return None;
        }
        let width = original / count;
        match ty {
            Ty::I64 => i64::try_from(width).ok().map(Val::I64),
            Ty::I128 => Some(Val::I128(width)),
            _ => unreachable!("段宽槽必须是整数"),
        }
    }
}

fn integer_value<B>(value: &Val<B>) -> Option<i128> {
    match value {
        Val::I64(n) => Some(i128::from(*n)),
        Val::I128(n) => Some(*n),
        _ => None,
    }
}

fn original_width<B: BV>(value: &Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Option<i128> {
    match value {
        Val::Symbolic(sym) => {
            if let Some(width) = solver.structural_i128(*sym) {
                return Some(width);
            }
            let ty = match solver.length(*sym) {
                Some(64) => Ty::I64,
                Some(128) => Ty::I128,
                _ => unreachable!("原宽度绑定必须是整数"),
            };
            integer_value(&shared_prefix::concrete_value(value, &ty, solver, info)?)
        }
        Val::Guarded(guard, arms) => match solver.structural_bool(&Var(*guard)) {
            Some(true) => original_width(&arms.0, solver, info),
            Some(false) => original_width(&arms.1, solver, info),
            None => {
                let left = original_width(&arms.0, solver, info)?;
                (original_width(&arms.1, solver, info) == Some(left)).then_some(left)
            }
        },
        _ => integer_value(value),
    }
}

fn install<B: BV>(
    frame: &mut LocalFrame<B>,
    target: &Target,
    candidate: &Candidate<B>,
    args: Option<&mut [Val<B>]>,
    widths: &[SegmentWidth],
) {
    install_choices(frame, candidate);
    match target {
        Target::Argument { index, .. } => {
            if let Some(operands) = args {
                operands[*index] = candidate.value.clone();
            } else {
                let Some((_, Val::Vector(operands))) = &mut frame.pending_retry_operand else {
                    panic!("调用控制量重试缺少已求值实参");
                };
                operands[*index] = candidate.value.clone();
            }
        }
        Target::Local(name) | Target::RegisterIndex(name) => {
            let previous = frame.vars_mut().insert(*name, UVal::Init(candidate.value.clone()));
            assert!(matches!(previous, Some(UVal::Init(_))), "控制量必须已初始化");
            for width in widths {
                if let Some(value) = width.width(&candidate.value, &width.ty) {
                    let previous = frame.vars_mut().insert(width.slot, UVal::Init(value));
                    assert!(matches!(previous, Some(UVal::Init(_))), "段宽槽必须已初始化");
                }
            }
        }
        Target::Field(name, fields) => {
            let Some(UVal::Init(binding)) = frame.vars_mut().get_mut(name) else {
                panic!("循环控制量的结构槽必须已初始化");
            };
            shared_prefix::set_field(binding, fields, candidate.value.clone());
        }
        Target::Iterations { .. } => unreachable!("轮数只写入当前循环片"),
        Target::Locals(names) => {
            let Val::Vector(values) = &candidate.value else { unreachable!() };
            assert_eq!(names.len(), values.len());
            for (&name, value) in names.iter().zip(values) {
                let previous = frame.vars_mut().insert(name, UVal::Init(value.clone()));
                assert!(matches!(previous, Some(UVal::Init(_))), "控制量必须已初始化");
            }
        }
    }
}

/// 仅余集重新到达入口。保留该条原指令的参数快照和完整守卫。
pub(in crate::executor) fn resume<B: BV>(
    frame: &mut LocalFrame<B>,
    solver: &mut Solver<B>,
    shared: &SharedState<B>,
) -> Result<Option<bool>, ExecError> {
    let Some(mut retry) = frame.loop_control_retry.take() else { return Ok(None) };
    assert!(retry.matches(frame), "循环控制量重试必须在原函数及调用帧消费");
    retry.candidates.trim(solver);
    if let Some(selected) = retry.candidates.selected() {
        if retry.is_local() && frame.region_execution.is_some() {
            solver.mark_loop_slice();
            if let (Some(slice), Candidates::Finite { range, .. }) =
                (&mut frame.region_execution.as_mut().unwrap().local_control_slice, &retry.candidates)
            {
                slice.index = Some(range.start);
            }
        }
        if let Target::Iterations { slots, prefixes, exit_when } = &retry.target {
            let (count, optional) = match &selected.value {
                Val::I128(count) => (*count, 0),
                Val::Vector(bounds) => match bounds.as_slice() {
                    [Val::I128(min), Val::I128(max)] => (*min, max - min),
                    _ => unreachable!("循环轮数区间必须有上下界"),
                },
                _ => unreachable!("循环轮数必须有界"),
            };
            if let Some(slice) =
                frame.region_execution.as_mut().and_then(|execution| execution.local_control_slice.as_mut())
            {
                if (slice.function, slice.depth, slice.head) == (retry.function, retry.depth, retry.pc) {
                    slice.iterations = Some(count);
                    slice.exit_when = *exit_when;
                    slice.optional = optional;
                    let Candidates::Finite { range, .. } = &retry.candidates else { unreachable!() };
                    for (name, prefix) in slots.iter().zip(&prefixes[range.start]) {
                        let Some(UVal::Init(value)) = frame.vars_mut().get_mut(name) else {
                            unreachable!("循环入口的控制量必须已初始化");
                        };
                        // 进片守卫保证控制量来自本组组合。只把仍可变化的低位交给后续算术。
                        *value = prefix.bind(value, solver, retry.info)?;
                    }
                }
            }
            install_choices(frame, &selected);
        } else if let Some(shared) = &retry.shared {
            let Candidates::Finite { range, .. } = &retry.candidates else { unreachable!() };
            shared.install(frame, range.start);
            install_choices(frame, &selected);
        } else {
            install(frame, &retry.target, &selected, None, &retry.segment_widths);
        }
        if diagnostics::enabled() {
            eprintln!(
                "{}",
                serde_json::json!({
                    "kind":"loop_control_fragment", "function":zencode::decode(shared.symtab.to_str(frame.function_name)),
                    "pc":frame.pc, "location":retry.info, "value":format!("{:?}", selected.value),
                    "counters": slice_counters(), "unix_ms": std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_millis()
                })
            );
        }
        // 同一循环还可以有其他下标和轮数控制量。安装后该槽已具体，重新检查同一入口。
        return Ok((!matches!(retry.target, Target::RegisterIndex(_))).then_some(false));
    }
    if frame.region_execution.is_none() {
        // 认证切点可把整个余集交回普通执行；此时保留其守卫和已求值实参。
        return Ok(Some(false));
    }
    let guard = retry.candidates.guard();
    let pc = frame.pc;
    let remainder = retry.remainder_guard().unwrap_or_else(|| Not(Box::new(guard.clone())));
    separate_nested_fragments(frame, solver, [(pc, guard), (pc, remainder)]);
    let mut first = retry.clone();
    first.candidates.restrict(true);
    retry.candidates.restrict(false);
    frame.region_arrivals[0].loop_control_retry = Some(first);
    frame.region_arrivals[1].loop_control_retry = Some(retry);
    Ok(Some(true))
}

/// 已选定控制量的循环片可能穿过嵌套区域。随区域继承原调用深度和循环头。
#[derive(Clone, Copy, Debug)]
pub(in crate::executor) struct ControlSlice {
    function: Name,
    depth: usize,
    head: usize,
    info: SourceLoc,
    comparison: usize,
    iterations: Option<i128>,
    exit_when: bool,
    optional: i128,
    pub(super) index: Option<usize>,
}

/// 同一控制量可从多条正常路径退出。按入口序号保留每一条到达守卫。
pub(super) fn record_exit_arrival<B: BV>(exit_slices: &mut [LoopExitSlice], arrival: &LocalFrame<B>) {
    let slice = arrival.region_execution.as_ref().unwrap().local_control_slice.expect("循环出口必须来自控制量拆片");
    let guard = arrival.local_state.speculative_access.as_ref().unwrap().guard.clone().expect("出口必须有到达守卫");
    // 正常出口已跨片汇合时，每片认证仍与自己的入口守卫合取。
    let slices = match slice.index {
        Some(i) => &mut exit_slices[i..=i],
        None => exit_slices,
    };
    for slice in slices {
        slice.reach = Some(match slice.reach.take() {
            None => guard.clone(),
            Some(previous) => smtlib::Exp::Or(Box::new(previous), Box::new(guard.clone())),
        });
    }
}

impl ControlSlice {
    pub(super) fn key(self) -> Option<(Name, usize, usize, usize)> {
        Some((self.function, self.depth, self.head, self.index?))
    }

    pub(super) fn new(function: Name, depth: usize, region: &Arc<Region>, sites: Option<&[ControlSite]>) -> Self {
        let site = sites
            .and_then(|sites| {
                sites.iter().find(|site| site.region.as_ref().is_some_and(|control| Arc::ptr_eq(control, region)))
            })
            .expect("控制量拆片必须来自当前调用的循环分析");
        Self {
            function,
            depth,
            head: site.head,
            info: site.info,
            comparison: site.comparison,
            iterations: None,
            exit_when: true,
            optional: 0,
            index: None,
        }
    }
}

/// 同一片的每个成员都从已证明的轮数开始，每次继续只执行一次单位更新。
pub(in crate::executor) fn iteration_jump<B: BV>(frame: &mut LocalFrame<B>) -> Option<bool> {
    let slice = frame.region_execution.as_mut()?.local_control_slice.as_mut()?;
    if (slice.function, slice.depth, slice.comparison) != (frame.function_name, frame.backtrace.len(), frame.pc) {
        return None;
    }
    let remaining = slice.iterations.as_mut()?;
    if *remaining == 0 && slice.optional > 0 {
        // 同一起点存在多个终点。本轮由原比较决定是否退出，继续臂继承剩余上界。
        slice.optional -= 1;
        None
    } else if *remaining == 0 {
        Some(slice.exit_when)
    } else {
        *remaining -= 1;
        Some(!slice.exit_when)
    }
}

pub(super) fn resumes_loop_body<B: BV>(frame: &LocalFrame<B>) -> bool {
    frame.region_execution.as_ref().and_then(|execution| execution.local_control_slice).is_some_and(|slice| {
        (frame.function_name, frame.backtrace.len(), frame.pc) == (slice.function, slice.depth, slice.head)
    })
}

/// 直接递归复用既有的递减参数证明。循环入口前的分支可能整臂死亡，
/// 必须先判定它，才能正确撤销该臂在进入循环之前产生的访问。
pub(super) fn bounded_scan<'ir, B: BV>(
    frame: &LocalFrame<'ir, B>,
    region: &Region,
    shared: &SharedState<'ir, B>,
    solver: &Solver<B>,
) -> bool {
    if !region.has_back_edge {
        let function = frame.function_name;
        if !region
            .nodes
            .iter()
            .any(|&pc| matches!(frame.instrs[pc], Instr::Call(_, false, callee, ..) if callee == function))
            || !shared.effect_summaries().get(&function).is_some_and(FunctionEffect::can_defer)
        {
            return false;
        }
        let Some(RecursiveControl::Decreasing(index)) = recursion(function, shared) else { return false };
        let parameter = shared.functions[&function].0[index].0;
        return matches!(frame.vars().get(&parameter), Some(UVal::Init(value)) if concrete_recursive_control(value, solver));
    }
    let Some(sites) = &frame.loop_control_sites else { return false };
    let value = |name| match frame.vars().get(&name) {
        Some(UVal::Init(Val::I64(n))) => Some(*n),
        _ => None,
    };
    sites.iter().any(|site| {
        let Source::Entry { iterations: Some(shape), .. } = &site.source else { return false };
        if site.head != site.comparison
            || site.head >= region.branch_pc
            || site.join != region.join
            || !region.nodes.contains(&site.head)
            || !site.latches.iter().any(|&pc| pc >= region.branch_pc)
        {
            return false;
        }
        let (Some(index), Some(end), Some(step)) =
            (value(shape.index), value(shape.end), shape.step.map_or(Some(1), value))
        else {
            return false;
        };
        // 不能在出口才发现某轮读取了死臂寄存器。只接受对局部值的纯计算。
        let Some(count) = shape.count(index, end, step).filter(|&n| n > 0) else { return false };
        let first = i128::from(index);
        let last = first + (count - 1) * i128::from(step) * i128::from(shape.increment);
        region.nodes.iter().copied().chain([region.branch_pc]).all(|pc| match frame.instrs[pc] {
            Instr::Jump(_, target, _) | Instr::Goto(target) if target <= pc => {
                target == site.head && site.latches.contains(&pc)
            }
            _ => true,
        }) && local_computation(
            frame,
            region,
            shared,
            solver,
            Some((site.head, shape, first.min(last), first.max(last))),
        )
    })
}

/// 只推迟已经离开迭代路径的纯计算。下一轮的状态访问仍由原循环臂判定。
pub(super) fn pure_exit<'ir, B: BV>(
    frame: &LocalFrame<'ir, B>,
    region: &Region,
    shared: &SharedState<'ir, B>,
    solver: &Solver<B>,
) -> bool {
    !region.has_back_edge
        && frame.region_execution.as_ref().is_some_and(|parent| {
            parent.region.has_back_edge
                && parent.entry_depth == frame.backtrace.len()
                && parent.region.join == region.join
        })
        && local_computation(frame, region, shared, solver, None)
}

fn local_computation<'ir, B: BV>(
    frame: &LocalFrame<'ir, B>,
    region: &Region,
    shared: &SharedState<'ir, B>,
    solver: &Solver<B>,
    scan: Option<(usize, &EntryIterations, i128, i128)>,
) -> bool {
    use super::super::region_summary::{local_effects, LocalSlot};
    let entry = frame
        .vars()
        .iter()
        .map(|(name, value)| {
            let slot = match value {
                UVal::Init(Val::Bits(bits)) => LocalSlot::FixedBits(bits.len()),
                UVal::Init(Val::I64(n)) => LocalSlot::I64(*n),
                UVal::Init(Val::I128(n)) => i64::try_from(*n).map_or(LocalSlot::Scalar, LocalSlot::Int),
                UVal::Init(Val::Bool(_) | Val::Enum(_) | Val::Unit) => LocalSlot::Scalar,
                UVal::Init(Val::Ctor(tag, _)) => LocalSlot::Constructor(*tag),
                UVal::Init(Val::Poison) => LocalSlot::Uninit,
                UVal::Init(Val::Vector(values)) => {
                    let len = u32::try_from(values.len()).expect("向量长度必须可由 IR 表示");
                    if values.iter().any(region_engine::contains_poison) {
                        LocalSlot::VectorLen(len)
                    } else {
                        LocalSlot::InitializedVector(len)
                    }
                }
                UVal::Init(Val::Symbolic(sym)) => match solver.scalar_sort(*sym) {
                    Some(smtlib::Ty::BitVec(width)) if solver.is_sail_bitvector(*sym) => LocalSlot::FixedBits(width),
                    Some(smtlib::Ty::Bool | smtlib::Ty::Enum(_) | smtlib::Ty::BitVec(_)) => LocalSlot::Scalar,
                    _ => LocalSlot::Init,
                },
                UVal::Init(value @ Val::MixedBits(_)) => {
                    let width = crate::primop_util::merge_bit_width(value, solver, SourceLoc::unknown())
                        .expect("混合位向量的各段必须具有已知位宽")
                        .unwrap();
                    LocalSlot::FixedBits(width)
                }
                UVal::Init(_) => LocalSlot::Init,
                UVal::Uninit(_) => LocalSlot::Uninit,
            };
            (*name, slot)
        })
        .collect();
    with_function_regions(frame, shared, shared.effect_summaries(), true, |analysis| {
        // 普通向量访问可能越界。仅当循环头的继续边直接把计数器拓宽为下标，
        // 向量不变且整个单调区间都在界内时，该访问才对本次扫描全定义。
        let bounded_access = scan.and_then(|(head, shape, low, high)| {
            use crate::ir::regions::instruction_operands;
            let [Instr::PrimopUnary(Loc::Id(offset), cast, Exp::Id(index), _),
                Instr::PrimopBinary(_, read, Exp::Id(vector), Exp::Id(input), _)] =
                frame.instrs.get(head + 1..region.branch_pc)? else { return None };
            let Some(UVal::Init(Val::Vector(values))) = frame.vars().get(vector) else { return None };
            (shape.exit_when && shape.index == *index && input == offset && low >= 0 && high < values.len() as i128
                && primop::unary_effect_name(*cast).as_deref() == Some("%i64->%i")
                && std::ptr::fn_addr_eq(*read, primop::vector_access::<B> as primop::Binary<B>)
                && (head + 1..=region.branch_pc).all(|pc| analysis.cfg().predecessors(pc).eq([pc - 1]))
                && region.nodes.iter().all(|&pc| match &frame.instrs[pc] {
                    Instr::Decl(name, ..) | Instr::Init(name, ..) => name != vector,
                    instr => instruction_operands(instr).1.is_none_or(|loc| loc.id() != *vector),
                })).then_some(head + 2)
        });
        local_effects(frame.instrs, analysis.cfg(), shared, Some(region), entry, bounded_access)
            == (primop::Effect::Pure, true)
    })
}

/// 到达下一段时只交回一个继续帧。组织者照常为该帧建立保存点与活动条件。
pub(in crate::executor) fn abbreviate_back_edge<B: BV>(frame: &mut LocalFrame<B>, solver: &mut Solver<B>) -> bool {
    let Some(execution) = &frame.region_execution else { return false };
    let Some(slice) = execution.local_control_slice else { return false };
    if !resumes_loop_body(frame) {
        return false;
    }
    let access = frame.local_state.speculative_access.as_ref().unwrap();
    let guard = access.guard.as_ref().expect("继续帧必须有到达条件");
    let symbol = solver.abbreviate_guard(guard.clone(), slice.info);
    let mut continued = frame.clone();
    let owner = solver.new_logical_arm(frame.region_arm);
    continued.region_arm = Some(owner);
    let access = cost::make_mut(&mut continued.local_state).speculative_access.as_mut().unwrap();
    access.guard = Some(Var(symbol));
    access.abbreviate_read_guards(solver, slice.info);
    abbreviate_written_registers(&mut continued, solver, slice.info);
    frame.region_arrivals.push(continued);
    true
}

fn enabled<B: BV>(frame: &LocalFrame<B>, state: &TaskState<B>, info: SourceLoc) -> bool {
    state.execution_options.as_ref().is_some_and(|limits| limits.path_merge.region_loop_analysis)
        && can_fold_iterations(state, policy(frame, state, info))
        && !frame.execution_limit_state.has_sampled_branch()
        && !super::super::region_engine::prefix_resume::active(frame)
}

pub(in crate::executor) fn controls<B: BV>(
    function: Name,
    body: &[Instr<Name, B>],
    shared: &SharedState<B>,
) -> Arc<[ControlSite]> {
    if !body.iter().enumerate().any(|(pc, instr)| match instr {
        Instr::Jump(_, target, _) | Instr::Goto(target) => *target <= pc,
        _ => false,
    }) {
        return Arc::from([]);
    }
    let summaries = shared.effect_summaries();
    let mut cache = shared.function_regions.lock().unwrap();
    cache
        .entry((function, true))
        .or_insert_with(|| function_regions(body, shared, summaries, true))
        .loop_controls(Some((function, shared)))
}

fn recursion<B: BV>(function: Name, shared: &SharedState<B>) -> Option<RecursiveControl> {
    let (params, _, body) = shared.functions.get(&function)?;
    let mut controls = shared.recursive_controls.lock().unwrap();
    controls.entry(function).or_insert_with(|| (recursive_control(function, params, body), false)).0
}

fn concrete_recursive_control<B: BV>(value: &Val<B>, solver: &Solver<B>) -> bool {
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        match value {
            Val::Bits(_) | Val::I64(_) | Val::I128(_) | Val::List(_) => (),
            Val::Guarded(_, values) => pending.extend([&values.0, &values.1]),
            Val::Symbolic(sym) if solver.has_concrete_value_arms(*sym) => (),
            _ => return false,
        }
    }
    true
}

/// 未能拆分的符号递归沿原分叉和查询推进。
pub(super) fn recursive_queries<B: BV>(frame: &LocalFrame<B>, solver: &Solver<B>, shared: &SharedState<B>) -> bool {
    if !solver.region_queries_deferred() {
        return false;
    }
    let function = frame.function_name;
    let mut ancestors = frame.backtrace.iter().enumerate().filter(|(_, (caller, _))| *caller == function).peekable();
    if ancestors.peek().is_none() {
        return false;
    }
    let Some(control) = recursion(function, shared) else { return true };
    let name = shared.functions[&function].0[control.parameter()].0;
    match (control, frame.vars().get(&name)) {
        (RecursiveControl::Decreasing(_), Some(UVal::Init(value))) => {
            !frame.backtrace.last().is_some_and(|(caller, _)| *caller == function)
                || !concrete_recursive_control(value, solver)
        }
        (RecursiveControl::Finite(_), Some(UVal::Init(value @ (Val::Enum(_) | Val::Bool(_) | Val::Bits(_))))) => {
            // 只有调用链尚未重访同一具体值，才可用有限类型给当前调用链定界。
            !ancestors.all(|(depth, _)| {
                matches!(frame.stack_vars.get(depth).and_then(|vars| vars.get(&name)),
                    Some(UVal::Init(previous @ (Val::Enum(_) | Val::Bool(_) | Val::Bits(_)))) if previous != value)
            })
        }
        _ => true,
    }
}

pub(super) fn report_recursive_unproven<B: BV>(frame: &LocalFrame<B>, info: SourceLoc, shared: &SharedState<B>) {
    if !diagnostics::enabled() {
        return;
    }
    let function = frame.function_name;
    let index = recursion(function, shared).map(RecursiveControl::parameter);
    let mut controls = shared.recursive_controls.lock().unwrap();
    let reported = &mut controls.entry(function).or_default().1;
    if !std::mem::replace(reported, true) {
        let parameter = index.map(|index| shared.functions[&function].0[index].0);
        let dependency = parameter.and_then(|slot| match frame.vars().get(&slot) {
            Some(UVal::Init(Val::Symbolic(sym) | Val::Guarded(sym, _))) => Some(sym.as_u32()),
            _ => None,
        });
        eprintln!(
            "{}",
            serde_json::json!({
                "kind":"loop_control_unproven",
                "function":zencode::decode(shared.symtab.to_str(function)), "pc":frame.pc, "location":info,
                "parameter":parameter.map(|name| zencode::decode(shared.symtab.to_str(name))),
                "dependency":dependency, "reason":"recursive_control_unproven",
            })
        );
    }
}

/// 以完整组合守卫覆盖每个轮数。片内原始下标、上界和数据绑定都继续使用原值。
fn group_entry_iterations<B: BV>(
    shape: &EntryIterations,
    frame: &LocalFrame<B>,
    names: Arc<[Name]>,
    combinations: &[Candidate<B>],
) -> Option<(Target, Vec<Candidate<B>>)> {
    let input = |slot| {
        let position = names.iter().position(|&name| name == slot);
        let Some(UVal::Init(value)) = frame.vars().get(&slot) else { unreachable!("组合槽必须已初始化") };
        move |selected: &[Val<B>]| match position.map_or(value, |index| &selected[index]) {
            Val::I64(value) => Some(*value),
            _ => None,
        }
    };
    let start = input(shape.index);
    let end = input(shape.end);
    let step = shape.step.map(input);
    fn disjunction(guards: &[&smtlib::Exp<Sym>]) -> smtlib::Exp<Sym> {
        if let [guard] = guards {
            return (*guard).clone();
        }
        let (left, right) = guards.split_at(guards.len() / 2);
        Or(Box::new(disjunction(left)), Box::new(disjunction(right)))
    }

    let mut groups = BTreeMap::new();
    for candidate in combinations {
        let Val::Vector(values) = &candidate.value else { unreachable!("循环入口需要组合值") };
        let step = match &step {
            Some(step) => step(values)?,
            None => 1,
        };
        let count = shape.count(start(values)?, end(values)?, step)?;
        let position = if shape.indexed && count > 0 { Some(start(values)?) } else { None };
        let key = (if shape.indexed { 0 } else { count }, position);
        let (guards, choices, prefixes, min, max) = groups.entry(key).or_insert_with(|| {
            (
                Vec::new(),
                candidate.choices.clone(),
                values.iter().map(IterationPrefix::new).collect::<Vec<_>>(),
                count,
                count,
            )
        });
        *min = (*min).min(count);
        *max = (*max).max(count);
        if !guards.is_empty() {
            choices.retain(|sym, side| candidate.choices.get(sym) == Some(side));
            for (prefix, value) in prefixes.iter_mut().zip(values) {
                prefix.include(value);
            }
        }
        guards.push(&candidate.guard);
    }
    (groups.len() < combinations.len()).then(|| {
        // 大量入口组合可归入同一轮数。保持叶序，按半区间构造析取以限制映射守卫时的栈深。
        let (groups, prefixes): (Vec<_>, Vec<_>) = groups
            .into_iter()
            .map(|((_, position), (guards, choices, prefixes, min, max))| {
                let value = if min == max { Val::I128(min) } else { Val::Vector(vec![Val::I128(min), Val::I128(max)]) };
                let endpoint = |slot| match frame.vars().get(&slot) {
                    Some(UVal::Init(Val::Symbolic(sym))) if names.contains(&slot) => Some(*sym),
                    _ => None,
                };
                let endpoints = endpoint(shape.index).zip(endpoint(shape.end)).filter(|_| {
                    shape.indexed
                        && shape.inclusive
                        && shape.ascending
                        && shape.step.is_none()
                        && names.len() == 2
                        && combinations.iter().all(|c| c.choices.is_empty())
                });
                let guard = match (endpoints, position) {
                    (Some((a, b)), None) => smtlib::Exp::Bvsgt(Box::new(Var(a)), Box::new(Var(b))),
                    (Some((a, b)), Some(start)) => and(
                        Eq(Box::new(Var(a)), Box::new(crate::primop_util::smt_i64(start))),
                        smtlib::Exp::Bvsle(Box::new(Var(a)), Box::new(Var(b))),
                    ),
                    _ => disjunction(&guards),
                };
                (Candidate { value, guard, choices }, prefixes)
            })
            .unzip();
        (Target::Iterations { slots: names, prefixes: prefixes.into(), exit_when: shape.exit_when }, groups)
    })
}

fn entry_domain<B: BV>(
    frame: &LocalFrame<B>,
    slots: &[(Name, Ty<Name>)],
    iterations: Option<&EntryIterations>,
    site: &ControlSite,
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<(Target, Vec<Candidate<B>>)>, ExecError> {
    let mut domains = Vec::new();
    for (name, ty) in slots {
        let Some(UVal::Init(value)) = frame.vars().get(name) else { return Ok(None) };
        match value {
            Val::Symbolic(_) | Val::Guarded(..) => {
                let Some(values) = domain(value, ty, solver, info, DomainUse::Entry)? else {
                    report_unproven(site, frame.function_name, value, shared);
                    return Ok(None);
                };
                let values = if iterations.is_some_and(|shape| shape.indexed)
                    && solver.region_queries_deferred()
                    && solver.validates_candidates()
                {
                    // 先独立过滤每个端点。只要单个分量已不可达，包含它的所有组合都可去除。
                    let mut keep = Vec::new();
                    for candidate in values {
                        match solver.check_region_prefix_candidate(&candidate.guard, info) {
                            SmtResult::Unsat => (),
                            SmtResult::Error(SmtError::ProgramStopped) => return Err(ExecError::ProgramStopped),
                            SmtResult::Error(error) => return Err(ExecError::Smt(error)),
                            SmtResult::Unproven(_) | SmtResult::Sat => keep.push(candidate),
                        }
                    }
                    keep
                } else {
                    values
                };
                if values.is_empty() {
                    return Ok(None);
                }
                domains.push((*name, values));
            }
            Val::I64(_) | Val::I128(_) | Val::Bits(_) => (),
            _ => return Ok(None),
        }
    }
    if domains.is_empty() {
        return Ok(None);
    }
    if domains.len() == 1 {
        let (name, values) = domains.pop().unwrap();
        return Ok(Some((Target::Local(name), values)));
    }

    // 每个分量已有穷尽值域。合取守卫只保留在同一前态可取得的值。
    let names: Arc<[Name]> = domains.iter().map(|(name, _)| *name).collect();
    let mut combinations =
        vec![Candidate { value: Val::Vector(Vec::new()), guard: Bool(true), choices: HashMap::new() }];
    for (_, domain) in domains {
        let mut next = Vec::new();
        for prefix in combinations {
            let Val::Vector(values) = prefix.value else { unreachable!() };
            for candidate in &domain {
                if candidate.choices.iter().any(|(sym, side)| prefix.choices.get(sym).is_some_and(|old| old != side)) {
                    continue;
                }
                let guard = and(prefix.guard.clone(), candidate.guard.clone());
                if !values.is_empty() {
                    match candidate_status(solver, &guard, info) {
                        None | Some(SmtResult::Sat) => (),
                        Some(SmtResult::Unsat) => continue,
                        Some(SmtResult::Error(SmtError::ProgramStopped)) => return Err(ExecError::ProgramStopped),
                        _ => return Ok(None),
                    }
                }
                let mut selected = values.clone();
                selected.push(candidate.value.clone());
                let mut choices = prefix.choices.clone();
                choices.extend(candidate.choices.iter().map(|(sym, side)| (*sym, *side)));
                next.push(Candidate { value: Val::Vector(selected), guard, choices });
            }
        }
        combinations = next;
    }
    if let Some(grouped) =
        iterations.and_then(|shape| group_entry_iterations(shape, frame, names.clone(), &combinations))
    {
        return Ok(Some(grouped));
    }
    Ok((!combinations.is_empty()).then_some((Target::Locals(names), combinations)))
}

#[allow(clippy::too_many_arguments)]
pub(in crate::executor) fn call<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    function: Name,
    args: &mut [Val<B>],
    info: SourceLoc,
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    sink: &S,
    frame: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
) -> Result<Option<bool>, ExecError> {
    if !enabled(frame, state, info)
        || frame.pending_retry_operand.is_some()
        || !args.iter().any(|arg| matches!(arg, Val::Symbolic(_) | Val::Guarded(..)))
    {
        return Ok(None);
    }
    let (params, _, body) = &shared.functions[&function];
    let sites;
    let recursive = (function == frame.function_name).then(|| recursion(function, shared)).flatten();
    let (site, index, ty) = if let Some(control) = recursive {
        let index = control.parameter();
        let value = &args[index];
        if !matches!(value, Val::Symbolic(_) | Val::Guarded(..))
            || (matches!(control, RecursiveControl::Decreasing(_))
                && solver.region_queries_deferred()
                && concrete_recursive_control(value, solver))
        {
            return Ok(None);
        }
        (None, index, params[index].1)
    } else {
        sites = controls(function, body, shared);
        let Some((site, index, ty)) = sites.iter().find_map(|site| {
            let Source::Parameter(name) = site.source else { return None };
            if !site.entry_pure {
                return None;
            }
            params
                .iter()
                .enumerate()
                .find(|(index, (param, _))| {
                    *param == name && matches!(args[*index], Val::Symbolic(_) | Val::Guarded(..))
                })
                .map(|(index, (_, ty))| (site, index, *ty))
        }) else {
            return Ok(None);
        };
        (Some(site), index, ty)
    };
    let mut candidates = match domain(&args[index], ty, solver, info, DomainUse::Operand)? {
        Some(candidates) => candidates.into(),
        None => match (&args[index], ty) {
            (Val::Symbolic(symbol), Ty::Bits(width))
                if matches!(recursive, Some(RecursiveControl::Decreasing(_))) && *width <= B::MAX_WIDTH =>
            {
                Candidates::Bits { symbol: *symbol, value: B::zeros(*width), remaining: *width }
            }
            _ => {
                if let Some(site) = site {
                    report_unproven(site, function, &args[index], shared);
                }
                return Ok(None);
            }
        },
    };
    candidates.trim(solver);
    let target = Target::Argument { index, exit: site.and_then(|s| s.normal_exit.map(|pc| (function, pc))) };
    if let Some(only) = candidates.selected() {
        install(frame, &target, &only, Some(args), &[]);
        return Ok(None);
    }
    let pc = frame.pc;
    let region = Arc::new(Region {
        branch_pc: pc,
        join: RegionPoint::Instruction(pc + 1),
        nodes: [pc].into_iter().collect(),
        has_back_edge: false,
        kind: RegionKind::Reconvergent,
        local_variables: Default::default(),
    });
    partition(
        target,
        candidates,
        region,
        Some(args),
        Arc::from([]),
        info,
        tid,
        task_id,
        fraction,
        timeout,
        stop,
        sink,
        frame,
        state,
        shared,
        solver,
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::executor) fn local<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    sink: &S,
    frame: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
) -> Result<Option<bool>, ExecError> {
    if !state.execution_options.as_ref().is_some_and(|limits| limits.path_merge.region_loop_analysis)
        || frame.pending_retry_operand.is_some()
    {
        return Ok(None);
    }
    if frame.loop_control_sites.is_none()
        && !enabled(frame, state, stats::instr_source_loc(&frame.instrs[frame.pc]).unwrap_or(SourceLoc::unknown()))
    {
        return Ok(None);
    }
    if frame.pending_loop_split.as_ref().is_some_and(|pending| pending.is_entry(frame)) {
        return Ok(None);
    }
    let sites =
        frame.loop_control_sites.get_or_insert_with(|| controls(frame.function_name, frame.instrs, shared)).clone();
    for site in sites.iter() {
        if let Source::Entry { pc, slots, iterations } = &site.source {
            if *pc != frame.pc {
                continue;
            }
            let info = stats::instr_source_loc(&frame.instrs[frame.pc]).unwrap_or(site.info);
            let Some(region) = site.region.as_ref().filter(|region| fits_parent(frame, region)) else { continue };
            if !enabled(frame, state, info)
                || frame.region_execution.as_ref().and_then(|execution| execution.local_control_slice).is_some_and(
                    |slice| {
                        slice.iterations.is_some()
                            && (slice.function, slice.depth, slice.head)
                                == (frame.function_name, frame.backtrace.len(), frame.pc)
                    },
                )
            {
                continue;
            }
            let Some((target, candidates)) =
                entry_domain(frame, slots, iterations.as_ref(), site, shared, solver, info)?
            else {
                continue;
            };
            if !matches!(target, Target::Iterations { .. }) {
                if let [only] = candidates.as_slice() {
                    install(frame, &target, only, None, &[]);
                    continue;
                }
            }
            if let Some(result) = partition(
                target,
                candidates.into(),
                region.clone(),
                None,
                Arc::from([]),
                info,
                tid,
                task_id,
                fraction,
                timeout,
                stop,
                sink,
                frame,
                state,
                shared,
                solver,
            )? {
                return Ok(Some(result));
            }
            continue;
        }
        let (slot, fields) = match &site.source {
            Source::Local { pc, slot } | Source::RegisterIndex { pc, slot, .. } if *pc == frame.pc => (*slot, None),
            Source::CallResult { pc, slot, fields, forwarded_by } if *pc == frame.pc => {
                if forwarded_by.iter().any(|function| {
                    frame.function_assumptions.contains_key(function)
                        || stop
                            .and_then(|stops| stops.should_stop(*function, frame.function_name, &frame.backtrace))
                            .is_some()
                }) {
                    continue;
                }
                (*slot, (!fields.is_empty()).then_some(fields))
            }
            Source::Order { pc, function, slot } if *pc == frame.pc => {
                let Some(fields) = &site.order_fields else { unreachable!() };
                if stop.and_then(|stops| stops.should_stop(*function, frame.function_name, &frame.backtrace)).is_some()
                    || frame.function_assumptions.contains_key(function)
                {
                    continue;
                }
                if !*site.order_supported.get_or_init(|| {
                    let Some((params, _, body)) = shared.functions.get(function) else { return false };
                    let summaries = shared.effect_summaries();
                    summaries.get(function).is_some_and(|effect| effect.effect <= primop::Effect::ReadsState)
                        && matches!(params.as_slice(), [(parameter, _)]
                            if crate::ir::regions::loop_control::proves_order(body, *parameter, fields, &shared.registers))
                }) {
                    continue;
                }
                (*slot, None)
            }
            _ => continue,
        };
        let info = stats::instr_source_loc(&frame.instrs[frame.pc]).unwrap_or(site.info);
        if !enabled(frame, state, info) {
            continue;
        }
        let (Some(ty), Some(region)) = (&site.ty, &site.region) else { continue };
        if !fits_parent(frame, region) {
            continue;
        }
        let Some(UVal::Init(binding)) = frame.vars().get(&slot) else { continue };
        let (value, ty, target) = if let Some(fields) = fields {
            let Some(ty) = fields.iter().try_fold(ty, |ty, field| match ty {
                Ty::Struct(name) => shared.type_info.structs.get(name)?.get(field),
                _ => None,
            }) else {
                continue;
            };
            let Some(value) = shared_prefix::field(binding, fields) else { continue };
            (value, ty, Target::Field(slot, fields.clone()))
        } else if matches!(site.source, Source::RegisterIndex { .. }) {
            (binding, ty, Target::RegisterIndex(slot))
        } else {
            (binding, ty, Target::Local(slot))
        };
        if !matches!(value, Val::Symbolic(_) | Val::Guarded(..)) {
            continue;
        }
        let value = value.clone();
        let usage = match site.source {
            Source::RegisterIndex { registers, .. } => DomainUse::RegisterIndex(registers),
            _ => DomainUse::Operand,
        };
        let Some(candidates) = domain(&value, ty, solver, info, usage)? else {
            report_unproven(site, frame.function_name, &value, shared);
            continue;
        };
        let widths = site.segment_widths.get_or_init(|| {
            shared.function_regions.lock().unwrap()[&(frame.function_name, true)].find_segment_widths(site, shared)
        });
        let widths: Arc<[_]> = widths
            .iter()
            .filter_map(|width| {
                if width.producer.is_some_and(|function| {
                    frame.function_assumptions.contains_key(&function)
                        || stop
                            .and_then(|stops| stops.should_stop(function, frame.function_name, &frame.backtrace))
                            .is_some()
                }) || !matches!(frame.vars().get(&width.slot), Some(UVal::Init(_)))
                {
                    return None;
                }
                let originals = match width.input {
                    WidthInput::Constant(width) => candidates
                        .iter()
                        .filter_map(|candidate| Some((integer_value(&candidate.value)?, width)))
                        .collect(),
                    WidthInput::Local(name) => {
                        let UVal::Init(value) = frame.vars().get(&name)? else { return None };
                        let common = original_width(value, solver, info);
                        candidates
                            .iter()
                            .filter_map(|candidate| {
                                let count = integer_value(&candidate.value)?;
                                if let Some(width) = common {
                                    return Some((count, width));
                                }
                                let tx = solver.start_transaction_with_guard(Some(candidate.guard.clone()));
                                let width = original_width(value, solver, info);
                                solver.rollback_transaction(tx);
                                Some((count, width?))
                            })
                            .collect()
                    }
                };
                Some(SegmentWidth { slot: width.slot, ty: width.ty.clone(), originals })
            })
            .collect();
        if let [only] = candidates.as_slice() {
            install(frame, &target, only, None, &widths);
            continue;
        }
        if let Some(result) = partition(
            target,
            candidates.into(),
            region.clone(),
            None,
            widths,
            info,
            tid,
            task_id,
            fraction,
            timeout,
            stop,
            sink,
            frame,
            state,
            shared,
            solver,
        )? {
            return Ok(Some(result));
        }
    }
    Ok(None)
}

fn fits_parent<B>(frame: &LocalFrame<B>, region: &Region) -> bool {
    !frame.region_execution.as_ref().is_some_and(|parent| {
        parent.entry_depth == frame.backtrace.len()
            && (region.join != parent.region.join
                && !matches!(region.join, RegionPoint::Instruction(pc) if parent.region.nodes.contains(&pc))
                || !region.nodes.iter().all(|pc| *pc == parent.region.branch_pc || parent.region.nodes.contains(pc)))
    })
}

fn report_unproven<B: BV>(site: &ControlSite, function: Name, value: &Val<B>, shared: &SharedState<B>) {
    if !diagnostics::enabled() {
        return;
    }
    let dependency = match value {
        Val::Symbolic(sym) | Val::Guarded(sym, _) => Some(sym.as_u32()),
        _ => None,
    };
    if site.reported.lock().unwrap().insert(dependency) {
        eprintln!(
            "{}",
            serde_json::json!({
                "kind":"loop_control_unproven", "function":zencode::decode(shared.symtab.to_str(function)),
                "head":site.head, "comparison":site.comparison, "latches":site.latches,
                "location":site.info, "join":format!("{:?}", site.join),
                "source":format!("{:?}", site.source), "dependency":dependency, "reason":"finite_domain_unproven"
            })
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn partition<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    target: Target,
    candidates: Candidates<B>,
    region: Arc<Region>,
    args: Option<&[Val<B>]>,
    segment_widths: Arc<[SegmentWidth]>,
    info: SourceLoc,
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    sink: &S,
    frame: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
) -> Result<Option<bool>, ExecError> {
    let retry = Retry {
        function: frame.function_name,
        pc: frame.pc,
        depth: frame.backtrace.len(),
        target,
        info,
        candidates,
        shared: None,
        segment_widths,
    };
    let guard = retry.candidates.guard();
    if diagnostics::enabled() {
        let detail = match &retry.candidates {
            Candidates::Finite { values, range } => serde_json::json!({
                "values":values[range.clone()].iter().map(|candidate| format!("{:?}", candidate.value)).collect::<Vec<_>>(),
                "guards":values[range.clone()].iter().map(|candidate| format!("{:?}", candidate.guard)).collect::<Vec<_>>(),
            }),
            Candidates::Bits { remaining, .. } => serde_json::json!({"remaining_bits":remaining}),
        };
        let mut row = serde_json::json!({
            "kind":"loop_control_partition", "function":zencode::decode(shared.symtab.to_str(frame.function_name)),
            "pc":frame.pc, "location":info, "join":format!("{:?}", region.join),
        });
        row.as_object_mut().unwrap().extend(detail.as_object().unwrap().clone());
        eprintln!("{row}");
    }
    let previous = frame.pending_retry_operand.take();
    frame.loop_control_retry = Some(retry);
    if let Some(args) = args {
        frame.pending_retry_operand = Some((frame.pc, Val::Vector(args.to_vec())));
    }
    let result = concrete_consumer(
        ConsumerRetry::LoopControl { guard, region },
        info,
        tid,
        task_id,
        fraction,
        timeout,
        stop,
        sink,
        frame,
        state,
        shared,
        solver,
    );
    if !matches!(result, Ok(Some(_))) {
        frame.loop_control_retry = None;
        frame.pending_retry_operand = previous;
    }
    result
}

#[cfg(test)]
#[path = "loop_control_tests.rs"]
mod tests;
