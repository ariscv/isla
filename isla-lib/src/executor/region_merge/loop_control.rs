//! 按已认证的循环控制值推演，将片段交回原区域的汇合与交付逻辑。
use super::*;
use crate::ir::regions::loop_control::{Site as ControlSite, Source};
use crate::ir::regions::{instruction_operands, RegionKind};
use crate::primop_util::smt_value;
use crate::smt::FiniteDomain;
use smtlib::Exp::{And, Bits, Bits64, Bool, Eq, Not, Or, Var};
use std::collections::BTreeMap;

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
            let bits = candidate_bits(&literal)?;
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

fn domain<B: BV>(
    value: &Val<B>,
    ty: &Ty<Name>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<Vec<Candidate<B>>>, ExecError> {
    let (known, candidates): (_, BTreeMap<_, _>) = match value {
        Val::Guarded(..) => {
            let Some(values) = guarded(value, ty, solver, info) else { return Ok(None) };
            (false, values)
        }
        Val::Symbolic(sym) => {
            let resolved = if solver.finite_domain_enabled() {
                solver.resolve_scalar(*sym, info)
            } else {
                solver.with_finite_domain(|solver| solver.resolve_scalar(*sym, info))
            };
            let (known, values) = match resolved {
                FiniteDomain::Known(values) => (true, values),
                FiniteDomain::Bounded(values) => (false, values),
                FiniteDomain::Unknown => return Ok(None),
            };
            let mut candidates = BTreeMap::new();
            for literal in values {
                let (Some(bits), Some(value)) = (candidate_bits(&literal), typed(&literal, ty)) else {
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
    let mut feasible = Vec::new();
    // 高位优先，稳定地按无符号位模式排序。类型由声明保留。
    let mut ordered: Vec<_> = candidates.into_iter().collect();
    ordered.sort_unstable_by(|(a, _), (b, _)| a.iter().rev().cmp(b.iter().rev()));
    for (_, candidate) in ordered {
        let status = if known {
            SmtResult::Sat
        } else if solver.structural_bool(&candidate.guard) == Some(false) {
            SmtResult::Unsat
        } else if solver.region_queries_deferred() && solver.structural_bool(&candidate.guard) == Some(true) {
            // 唯一或结构已定的方向直接继承当前臂的可达性。
            SmtResult::Sat
        } else if solver.region_queries_deferred() {
            return Ok(None);
        } else {
            solver.check_sat_with(&candidate.guard, info)
        };
        match status {
            SmtResult::Sat => feasible.push(candidate),
            SmtResult::Unsat => (),
            SmtResult::Error(SmtError::ProgramStopped) => return Err(ExecError::ProgramStopped),
            SmtResult::Error(_) | SmtResult::Unproven(_) => return Ok(None),
        }
    }
    Ok((!feasible.is_empty()).then_some(feasible))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Target {
    Argument(usize),
    Local(Name),
}

#[derive(Clone)]
pub(in crate::executor) struct Retry<B> {
    function: Name,
    pc: usize,
    depth: usize,
    target: Target,
    info: SourceLoc,
    candidates: Arc<[Candidate<B>]>,
    first: usize,
    end: usize,
}

impl<B: BV> Retry<B> {
    fn matches(&self, frame: &LocalFrame<B>) -> bool {
        (self.function, self.pc, self.depth) == (frame.function_name, frame.pc, frame.backtrace.len())
    }

    fn guard(&self) -> smtlib::Exp<Sym> {
        self.candidates[self.first].guard.clone()
    }

    fn restrict(&mut self, selected: bool) {
        if selected {
            self.end = self.first + 1;
        } else {
            self.first += 1;
        }
        assert!(self.first < self.end);
    }

    pub(in crate::executor) fn remap(&mut self, remap: &crate::smt::SymRemap) {
        for candidate in Arc::make_mut(&mut self.candidates) {
            candidate.guard = remap.exp(&candidate.guard);
            candidate.choices = candidate.choices.iter().map(|(key, value)| (remap.get(*key), *value)).collect();
        }
    }

    pub(in crate::executor) fn collect(&self, vars: &mut HashSet<Sym, ahash::RandomState>) {
        for candidate in &self.candidates[self.first..self.end] {
            vars.extend(candidate.guard.variables());
            vars.extend(candidate.choices.keys());
        }
    }
}

pub(super) fn select_arm<B: BV>(arm: &mut LocalFrame<B>, side: usize) {
    arm.loop_control_retry.as_mut().unwrap().restrict(side == 0);
}

fn install<B: BV>(frame: &mut LocalFrame<B>, target: Target, candidate: &Candidate<B>, args: Option<&mut [Val<B>]>) {
    if let Some(choices) = &mut cost::make_mut(&mut frame.local_state).concrete_choices {
        for (&selector, &side) in &candidate.choices {
            assert!(choices.insert(selector, side).is_none_or(|old| old == side));
        }
    }
    match target {
        Target::Argument(index) => {
            if let Some(operands) = args {
                operands[index] = candidate.value.clone();
            } else {
                let Some((_, Val::Vector(operands))) = &mut frame.pending_retry_operand else {
                    panic!("调用控制量重试缺少已求值实参");
                };
                operands[index] = candidate.value.clone();
            }
        }
        Target::Local(name) => {
            let previous = frame.vars_mut().insert(name, UVal::Init(candidate.value.clone()));
            assert!(matches!(previous, Some(UVal::Init(_))), "控制量必须已初始化");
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
    if retry.end - retry.first == 1 {
        let selected = &retry.candidates[retry.first];
        install(frame, retry.target, selected, None);
        if diagnostics::enabled() {
            eprintln!(
                "{}",
                serde_json::json!({
                    "kind":"loop_control_fragment", "function":zencode::decode(shared.symtab.to_str(frame.function_name)),
                    "pc":frame.pc, "location":retry.info, "value":format!("{:?}", selected.value)
                })
            );
        }
        return Ok(Some(false));
    }
    if frame.region_execution.is_none() {
        // 认证切点可把整个余集交回普通执行；此时保留其守卫和已求值实参。
        return Ok(Some(false));
    }
    let guard = retry.guard();
    let pc = frame.pc;
    separate_nested_fragments(frame, solver, [(pc, guard.clone()), (pc, Not(Box::new(guard)))])?;
    let mut first = retry.clone();
    first.restrict(true);
    retry.restrict(false);
    frame.region_arrivals[0].loop_control_retry = Some(first);
    frame.region_arrivals[1].loop_control_retry = Some(retry);
    Ok(Some(true))
}

fn enabled<B: BV>(frame: &LocalFrame<B>, state: &TaskState<B>, info: SourceLoc) -> bool {
    state.execution_limits.as_ref().is_some_and(|limits| limits.merge_concrete_values && limits.region_loop_analysis)
        && can_fold_iterations(state, policy(frame, state, info))
        && !frame.execution_limit_state.has_sampled_branch()
        && !super::super::region_engine::prefix_resume::active(frame)
}

fn controls<B: BV>(
    function: Name,
    body: &[Instr<Name, B>],
    state: &TaskState<B>,
    shared: &SharedState<B>,
) -> Arc<[ControlSite]> {
    if !body.iter().enumerate().any(|(pc, instr)| match instr {
        Instr::Jump(_, target, _) | Instr::Goto(target) => *target <= pc,
        _ => false,
    }) {
        return Arc::from([]);
    }
    let global = state.execution_limits.as_ref().is_some_and(|limits| limits.region_global_state);
    let summaries = state.region_effect_summaries.get_or_init(|| function_effect_summaries(shared, global));
    let mut cache = shared.function_regions.lock().unwrap();
    cache.entry((function, true)).or_insert_with(|| function_regions(body, shared, summaries, true)).loop_controls()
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
    let sites = controls(function, body, state, shared);
    let Some((site, index, ty)) = sites.iter().find_map(|site| {
        let Source::Parameter(name) = site.source else { return None };
        if !site.entry_pure
            || body[..site.head].iter().any(|instr| {
                let (args, dest, _) = instruction_operands(instr);
                let mut reads = HashSet::new();
                for arg in args {
                    arg.collect_ids(&mut reads);
                }
                reads.iter().any(|name| shared.registers.contains_key(name))
                    || dest.is_some_and(|loc| shared.registers.contains_key(&loc.id()))
            })
        {
            return None;
        }
        params
            .iter()
            .enumerate()
            .find(|(index, (param, _))| *param == name && matches!(args[*index], Val::Symbolic(_) | Val::Guarded(..)))
            .map(|(index, (_, ty))| (site, index, *ty))
    }) else {
        return Ok(None);
    };
    let Some(candidates) = domain(&args[index], ty, solver, info)? else {
        if matches!(args[index], Val::Symbolic(_) | Val::Guarded(..)) {
            report_unproven(site, function, &args[index], shared);
        }
        return Ok(None);
    };
    let target = Target::Argument(index);
    if let [only] = candidates.as_slice() {
        install(frame, target, only, Some(args));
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
    if !state
        .execution_limits
        .as_ref()
        .is_some_and(|limits| limits.merge_concrete_values && limits.region_loop_analysis)
        || frame.pending_retry_operand.is_some()
    {
        return Ok(None);
    }
    if frame.loop_control_sites.is_none()
        && !enabled(frame, state, stats::instr_source_loc(&frame.instrs[frame.pc]).unwrap_or(SourceLoc::unknown()))
    {
        return Ok(None);
    }
    let sites = frame
        .loop_control_sites
        .get_or_insert_with(|| controls(frame.function_name, frame.instrs, state, shared))
        .clone();
    for site in sites.iter() {
        let slot = match site.source {
            Source::Local { pc, slot } if pc == frame.pc => slot,
            Source::Order { pc, function, slot } if pc == frame.pc => {
                let Some(fields) = site.order_fields else { unreachable!() };
                if stop.and_then(|stops| stops.should_stop(function, frame.function_name, &frame.backtrace)).is_some()
                    || frame.function_assumptions.contains_key(&function)
                {
                    continue;
                }
                if !*site.order_supported.get_or_init(|| {
                    let Some((params, _, body)) = shared.functions.get(&function) else { return false };
                    let summaries = state.region_effect_summaries.get().expect("站点分析前已加载效应摘要");
                    summaries.get(&function).is_some_and(|effect| effect.effect <= primop::Effect::ReadsState)
                        && matches!(params.as_slice(), [(parameter, _)]
                            if crate::ir::regions::loop_control::proves_order(body, *parameter, fields, &shared.registers))
                }) {
                    continue;
                }
                slot
            }
            _ => continue,
        };
        let info = stats::instr_source_loc(&frame.instrs[frame.pc]).unwrap_or(site.info);
        if !enabled(frame, state, info) {
            continue;
        }
        let (Some(ty), Some(region)) = (&site.ty, &site.region) else { continue };
        if frame.region_execution.as_ref().is_some_and(|parent| {
            parent.entry_depth == frame.backtrace.len()
                && (region.join != parent.region.join
                    && !matches!(region.join, RegionPoint::Instruction(pc) if parent.region.nodes.contains(&pc))
                    || !region
                        .nodes
                        .iter()
                        .all(|pc| *pc == parent.region.branch_pc || parent.region.nodes.contains(pc)))
        }) {
            continue;
        }
        let Some(UVal::Init(value @ (Val::Symbolic(_) | Val::Guarded(..)))) = frame.vars().get(&slot) else { continue };
        let value = value.clone();
        let Some(candidates) = domain(&value, ty, solver, info)? else {
            report_unproven(site, frame.function_name, &value, shared);
            continue;
        };
        let target = Target::Local(slot);
        if let [only] = candidates.as_slice() {
            install(frame, target, only, None);
            continue;
        }
        if let Some(result) = partition(
            target,
            candidates,
            region.clone(),
            None,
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
    candidates: Vec<Candidate<B>>,
    region: Arc<Region>,
    args: Option<&[Val<B>]>,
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
    let end = candidates.len();
    let remaining = frame
        .region_execution
        .as_ref()
        .and_then(|parent| parent.additional_fragments.as_ref())
        .map(|remaining| remaining.load(Ordering::Relaxed))
        .or_else(|| state.execution_limits.as_ref().and_then(|limits| limits.max_region_fragments.map(|n| n - 1)));
    if remaining.is_some_and(|left| left < end - 1) {
        return Ok(None);
    }
    let retry = Retry {
        function: frame.function_name,
        pc: frame.pc,
        depth: frame.backtrace.len(),
        target,
        info,
        candidates: candidates.into(),
        first: 0,
        end,
    };
    let guard = retry.guard();
    if diagnostics::enabled() {
        eprintln!(
            "{}",
            serde_json::json!({
                "kind":"loop_control_partition", "function":zencode::decode(shared.symtab.to_str(frame.function_name)),
                "pc":frame.pc, "location":info, "join":format!("{:?}", region.join),
                "values":retry.candidates.iter().map(|candidate| format!("{:?}", candidate.value)).collect::<Vec<_>>(),
                "guards":retry.candidates.iter().map(|candidate| format!("{:?}", candidate.guard)).collect::<Vec<_>>(),
            })
        );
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
