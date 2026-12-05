//! 在实际捕获点汇合普通返回与异常返回，两侧独立执行相同的调用者延续。
use super::*;
use crate::ir::regions::{
    exception_polarity, expression_reads_values, instruction_operands, known_boolean, EdgeKind, RegionCfg,
};
use crate::primop::Effect;
use std::collections::BTreeSet;

pub(super) struct Catcher<'ir, B> {
    function: Name,
    instrs: &'ir [Instr<Name, B>],
    region: Arc<Region>,
    start: usize,
    forwarders: Vec<Arc<Region>>,
    dead_return_slot: Option<Name>,
}

pub(super) fn find_catcher<'ir, B: BV>(
    frame: &LocalFrame<'ir, B>,
    callee_region: &Region,
    shared: &SharedState<'ir, B>,
) -> Option<Catcher<'ir, B>> {
    if frame.stack_call.is_none() || !callee_region.nodes.iter().any(|pc| matches!(frame.instrs[*pc], Instr::Arbitrary))
    {
        return None;
    }
    let mut callee = frame.function_name;
    let mut forwarders = Vec::new();
    for (caller_depth, &(function, caller_pc)) in frame.backtrace.iter().enumerate().rev() {
        // 逐臂返回会重复记录同一次调用的返回事件。
        if shared.trace_functions.contains(&callee) {
            return None;
        }
        let &(_, _, instrs) = shared.functions.get(&function)?;
        let Some(Instr::Call(dest, _, name, ..)) = instrs.get(caller_pc) else { return None };
        if *name != callee {
            return None;
        }
        let parent = frame.region_execution.as_ref();
        if let Some(parent) = parent {
            // 不能越过父组织者，连同一调用帧内的转发出口也要交回父组织者。
            let &(_, parent_call) = frame.backtrace.get(parent.entry_depth)?;
            if caller_depth < parent.entry_depth
                || !parent.region.nodes.contains(&parent_call)
                || parent.region.join == RegionPoint::Instruction(parent_call)
            {
                return None;
            }
        }
        let start = caller_pc + 1;
        if parent.is_none_or(|parent| caller_depth > parent.entry_depth) {
            if let Loc::Id(slot) = dest {
                let caller_vars = frame.stack_vars[caller_depth].as_ref();
                if caller_vars.contains_key(slot) {
                    if let Some(region) = forwarding_region(instrs, start, *slot, caller_vars, shared) {
                        forwarders.push(Arc::new(region));
                        callee = function;
                        continue;
                    }
                }
            }
        }
        let (region, dead_return_slot) = catcher_region(instrs, start, dest)?;
        let RegionPoint::Instruction(join) = region.join else { unreachable!() };
        if let Some(parent) = parent.filter(|parent| caller_depth == parent.entry_depth) {
            let parent_exit = |pc| {
                parent.region.join == RegionPoint::Instruction(pc)
                    || (parent.region.join == RegionPoint::FunctionExit
                        && (matches!(instrs.get(pc), Some(Instr::End))
                            || (parent.catch_return.is_some() && matches!(instrs.get(pc), Some(Instr::Arbitrary)))))
            };
            if region.nodes.iter().any(|pc| !parent.region.nodes.contains(pc) || parent_exit(*pc))
                || !(parent_exit(join) || parent.region.nodes.contains(&join))
            {
                return None;
            }
        }
        return Some(Catcher { function, instrs, region: Arc::new(region), start, forwarders, dead_return_slot });
    }
    None
}

#[derive(Clone)]
struct ForwardValues {
    locals: HashSet<Name>,
    initialized: HashSet<Name>,
    forwarded: HashSet<Name>,
    booleans: HashMap<Name, bool>,
}

impl ForwardValues {
    fn intersect(&mut self, other: &Self) {
        self.locals.retain(|name| other.locals.contains(name));
        self.initialized.retain(|name| other.initialized.contains(name));
        self.forwarded.retain(|name| other.forwarded.contains(name));
        self.booleans.retain(|name, value| other.booleans.get(name) == Some(value));
    }
}

fn forwarding_region<B: BV>(
    instrs: &[Instr<Name, B>],
    start: usize,
    slot: Name,
    caller_vars: &Bindings<B>,
    shared: &SharedState<B>,
) -> Option<Region> {
    let cfg = RegionCfg::new(instrs, RegionOptions::default());
    let order = cfg.topological_order(&cfg.reachable_from(start))?;
    let mut nodes = BTreeSet::new();
    // 两种返回独立传播。未知的分支必须在两条边上都保留转发语义。
    for exceptional in [false, true] {
        let mut initial = ForwardValues {
            locals: caller_vars.keys().copied().collect(),
            initialized: caller_vars
                .iter()
                .filter_map(|(&name, value)| {
                    matches!(value, UVal::Init(value) if !matches!(value, Val::Poison)).then_some(name)
                })
                .chain([HAVE_EXCEPTION])
                .collect(),
            forwarded: HashSet::new(),
            booleans: HashMap::from([(HAVE_EXCEPTION, exceptional)]),
        };
        if exceptional {
            initial.initialized.remove(&slot);
        } else {
            initial.initialized.insert(slot);
            initial.forwarded.insert(slot);
        }
        let mut inputs = HashMap::from([(start, initial)]);
        let mut exits = false;
        for &pc in &order {
            let Some(mut values) = inputs.remove(&pc) else { continue };
            nodes.insert(pc);
            let instr = &instrs[pc];
            let (operands, _, implicit) = instruction_operands(instr);
            if !operands.iter().all(|exp| expression_reads_values(exp, &values.initialized))
                || implicit.is_some_and(|name| !values.initialized.contains(&name))
            {
                return None;
            }
            let condition = match instr {
                Instr::End if !exceptional && values.forwarded.contains(&RETURN) => {
                    exits = true;
                    continue;
                }
                Instr::Arbitrary if exceptional => {
                    exits = true;
                    continue;
                }
                Instr::Jump(exp, ..) => known_boolean(exp, &values.booleans),
                Instr::Goto(_) => None,
                Instr::Decl(name, ..) => {
                    values.locals.insert(*name);
                    values.initialized.remove(name);
                    values.forwarded.remove(name);
                    values.booleans.remove(name);
                    None
                }
                _ => {
                    let (name, value) = match instr {
                        Instr::Init(name, _, exp, _) => {
                            values.locals.insert(*name);
                            (*name, Some(exp))
                        }
                        Instr::Copy(Loc::Id(name), exp, _) => (*name, Some(exp)),
                        Instr::PrimopUnary(Loc::Id(name), op, ..)
                            if primop::unary_effect(*op) == Some(Effect::Pure) =>
                        {
                            (*name, None)
                        }
                        Instr::PrimopBinary(Loc::Id(name), op, ..)
                            if primop::binary_effect(*op) == Some(Effect::Pure) =>
                        {
                            (*name, None)
                        }
                        Instr::PrimopVariadic(Loc::Id(name), op, ..)
                            if shared.variadic_effect(*op) == Some(Effect::Pure) =>
                        {
                            (*name, None)
                        }
                        _ => return None,
                    };
                    if !values.locals.contains(&name) || name == HAVE_EXCEPTION {
                        return None;
                    }
                    if matches!(value, Some(Exp::Id(source)) if values.forwarded.contains(source)) {
                        values.forwarded.insert(name);
                    } else {
                        values.forwarded.remove(&name);
                    }
                    match value.and_then(|exp| known_boolean(exp, &values.booleans)) {
                        Some(value) => {
                            values.booleans.insert(name, value);
                        }
                        None => {
                            values.booleans.remove(&name);
                        }
                    }
                    values.initialized.insert(name);
                    None
                }
            };
            for (target, kind) in cfg.successors(pc) {
                if matches!(kind, EdgeKind::Jump(side) if condition.is_some_and(|value| side != value)) {
                    continue;
                }
                let RegionPoint::Instruction(target) = target else { return None };
                inputs.entry(target).and_modify(|old| old.intersect(&values)).or_insert_with(|| values.clone());
            }
        }
        if !exits {
            return None;
        }
    }
    Some(Region {
        branch_pc: start,
        join: RegionPoint::FunctionExit,
        has_back_edge: false,
        nodes,
        kind: crate::ir::regions::RegionKind::FunctionReturn,
        local_variables: Default::default(),
    })
}

fn catcher_region<B: BV>(instrs: &[Instr<Name, B>], start: usize, dest: &Loc<Name>) -> Option<(Region, Option<Name>)> {
    let is_exception_check =
        |pc| matches!(instrs.get(pc), Some(Instr::Jump(exp, ..)) if exception_polarity(exp, HAVE_EXCEPTION).is_some());
    if !is_exception_check(start) {
        return None;
    }
    let mut analysis = FunctionRegions::with_options(
        instrs,
        RegionOptions {
            bounded_loops: false,
            filter_assertion_failures: true,
            recreated_slot_liveness: true,
            have_exception: None,
            terminal_calls: &[],
        },
    );
    let mut region = (*analysis.region(start).ok()?).clone();
    while let RegionPoint::Instruction(join) = region.join {
        if join <= region.branch_pc {
            return None;
        }
        if !is_exception_check(join) {
            break;
        }
        let next = analysis.region(join).ok()?;
        region.nodes.insert(join);
        region.nodes.extend(&next.nodes);
        region.local_variables.extend(&next.local_variables);
        region.join = next.join;
    }
    let RegionPoint::Instruction(join) = region.join else { return None };
    if !region.nodes.iter().any(|pc| matches!(&instrs[*pc], Instr::Copy(Loc::Id(HAVE_EXCEPTION), Exp::Bool(false), _)))
    {
        return None;
    }
    // 延续从实际返回位置进入，第一条异常检查也要执行。
    region.nodes.insert(start);
    let dead_return_slot = match dest {
        Loc::Id(slot) if *slot != RETURN && analysis.slot_unused_at(join, *slot) => Some(*slot),
        _ => None,
    };
    Some((region, dead_return_slot))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn finish_catch<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    catcher: Catcher<'ir, B>,
    record_id: usize,
    condition: Sym,
    mut base: LocalFrame<'ir, B>,
    mut arms: [Vec<LocalFrame<'ir, B>>; 2],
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
    info: SourceLoc,
) -> Result<RegionResult, ExecError> {
    for part in arms.iter().flatten() {
        assert!(Arc::ptr_eq(part.stack_call.as_ref().unwrap(), base.stack_call.as_ref().unwrap()));
    }
    // 普通返回值在 End 已经就绪。同一返回位置先合并，再沿包装和捕获点续接。
    let (normal, exceptional): (Vec<_>, Vec<_>) =
        arms.into_iter().flatten().partition(|part| matches!(part.instrs[part.pc], Instr::End));
    let mut reached = merge_same_pc(normal, &base, state, shared, solver, info)?;
    reached.extend(exceptional);
    arms = [reached, Vec::new()];
    let mut execution = base.region_execution.take().unwrap();
    for (hop, region) in catcher.forwarders.into_iter().chain(std::iter::once(Arc::clone(&catcher.region))).enumerate()
    {
        execution.region = region;
        execution.entry_depth -= 1;
        if hop > 0 {
            execution.catch_return = Some(fresh_call_scope());
        }

        let mut reached = [Vec::new(), Vec::new()];
        for (side, arrivals) in arms.into_iter().enumerate() {
            for mut part in arrivals {
                assert_eq!(part.backtrace.len(), execution.entry_depth + 1);
                part.region_execution = Some(execution.clone());
                let owner = part.region_arm.unwrap();
                let guard = part.local_state.speculative_access.as_ref().unwrap().guard.clone().unwrap();
                let tx = solver.start_transaction_with_guard(Some(guard));
                let alive = solver.with_logical_arm(owner, |solver| {
                    advance_region_arm(
                        tid,
                        task_id,
                        fraction,
                        timeout,
                        stop,
                        sink,
                        &mut part,
                        state,
                        shared,
                        solver,
                        false,
                        &[],
                        tx,
                        info,
                    )
                })?;
                if alive {
                    if part.region_arrivals.is_empty() {
                        reached[side].push(part);
                    } else {
                        reached[side].append(&mut part.region_arrivals);
                    }
                } else {
                    solver.discard_logical_arm_effects(owner);
                }
            }
        }
        arms = reached;
    }
    // 声明和返回目的槽取自这一串实际调用。
    let mut caller = base.clone();
    while caller.backtrace.len() > execution.entry_depth {
        pop_call_stack(&mut caller);
        cost::make_mut(&mut caller.backtrace).pop().expect("捕获必须发生在祖先调用者");
    }
    caller.function_name = catcher.function;
    caller.instrs = catcher.instrs;
    caller.pc = catcher.start;
    if let Some(first) = arms.iter().flatten().next() {
        caller.stack_call = first.stack_call.clone();
        let scope = first.local_state.speculative_access.as_ref().unwrap().call_scope;
        cost::make_mut(&mut caller.local_state).speculative_access.as_mut().unwrap().call_scope = scope;
    }
    // 异常返回留下 Poison。汇合点之后已经证明无读取的调用结果不参与合并。
    let dead_return_slot = catcher.dead_return_slot.filter(|slot| caller.vars().contains_key(slot));
    if let Some(slot) = dead_return_slot {
        caller.vars_mut().remove(&slot);
    }
    for part in arms.iter_mut().flatten() {
        assert_eq!(*part.backtrace, *caller.backtrace);
        assert_eq!(part.function_name, caller.function_name);
        if !matches!(part.lets().get(&HAVE_EXCEPTION), Some(UVal::Init(Val::Bool(false))))
            && part.get_exception().is_none()
        {
            return Err(reject(part, SpeculativeRejectReason::ExceptionCheck));
        }
        if let Some(slot) = dead_return_slot {
            part.vars_mut().remove(&slot);
        }
        promote_initials(&mut caller, part, solver);
    }
    let limits = state.execution_limits.as_ref().unwrap();
    let summaries = state.region_effect_summaries.get().expect("被调区域必须已建立效应摘要");
    with_function_regions(&caller, shared, summaries, limits.region_loop_analysis, |_| ());
    caller.region_execution = Some(execution);
    let mut restored = caller.clone();
    restored.region_execution = frame.region_execution.clone();
    restored.speculation_mode = frame.speculation_mode;
    let result = finish_arrivals(
        record_id,
        condition,
        &catcher.region,
        false,
        restored.region_execution.is_none(),
        &caller,
        arms,
        &mut restored,
        state,
        shared,
        solver,
        info,
    )?;
    *frame = restored;
    Ok(result)
}
