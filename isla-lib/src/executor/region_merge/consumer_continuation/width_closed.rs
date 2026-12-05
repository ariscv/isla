//! 沿控制流和调用栈追踪各臂的变长值，直到活跃值恢复定宽。
use super::*;
use crate::ir::regions::{expression_reads_values, instruction_operands, RegionCfg, RegionOptions};
use crate::primop::Effect;
use std::collections::BTreeSet;

struct Join<'ir, B> {
    function: Name,
    instrs: &'ir [Instr<Name, B>],
    depth: usize,
    region: Arc<Region>,
    dead: HashSet<Name>,
}

fn fixed_width(ty: &Ty<Name>, types: &crate::ir::IRTypeInfo, visiting: &mut HashSet<Name>) -> bool {
    match ty {
        Ty::Bits(_) | Ty::Bool | Ty::Bit | Ty::I64 | Ty::I128 | Ty::Enum(_) | Ty::Unit => true,
        Ty::FixedVector(_, elem) => fixed_width(elem, types, visiting),
        Ty::Struct(name) if visiting.insert(*name) => {
            let fixed = types
                .structs
                .get(name)
                .is_some_and(|fields| fields.values().all(|field| fixed_width(field, types, visiting)));
            visiting.remove(name);
            fixed
        }
        _ => false,
    }
}

#[derive(Clone, Default)]
struct WidthValues {
    locals: HashSet<Name>,
    initialized: HashSet<Name>,
    fixed: HashSet<Name>,
    depends_on_width: HashSet<Name>,
    tainted: HashSet<Name>,
    dirty: HashSet<Name>,
    width_dependent_control: bool,
}

fn propagate(states: &mut HashMap<usize, WidthValues>, target: usize, values: &WidthValues) {
    states
        .entry(target)
        .and_modify(|old| {
            old.locals.retain(|name| values.locals.contains(name));
            old.initialized.retain(|name| values.initialized.contains(name));
            old.fixed.retain(|name| values.fixed.contains(name));
            old.depends_on_width.extend(&values.depends_on_width);
            old.tainted.extend(&values.tainted);
            old.dirty.extend(&values.dirty);
            old.width_dependent_control |= values.width_dependent_control;
        })
        .or_insert_with(|| values.clone());
}

struct Scan<'a, 'ir, B> {
    shared: &'a SharedState<'ir, B>,
    summaries: &'a HashMap<Name, FunctionEffect>,
    assumptions: &'a HashMap<Name, Vec<(Vec<Val<B>>, Val<B>)>>,
    wrappers: HashMap<Name, bool>,
}

impl<'ir, B: BV> Scan<'_, 'ir, B> {
    fn pure_wrapper(&mut self, name: Name) -> bool {
        if let Some(pure) = self.wrappers.get(&name) {
            return *pure;
        }
        if self.shared.trace_functions.contains(&name)
            || self.shared.probes.contains(&name)
            || self.assumptions.contains_key(&name)
            || !self.summaries.get(&name).is_some_and(|s| s.effect == Effect::Pure && !s.non_returning)
        {
            return false;
        }
        let Some((params, _, body)) = self.shared.functions.get(&name) else { return false };
        // 在遍历子调用前标记；遇到递归边时不能证明包装有限。
        self.wrappers.insert(name, false);
        let mut locals = HashSet::from([RETURN]);
        let initialized: HashSet<_> = params.iter().map(|(name, _)| *name).collect();
        locals.extend(initialized.iter().copied());
        let cfg = RegionCfg::new(body, RegionOptions::default());
        let pure = cfg.topological_order(&cfg.reachable_instructions()).is_some_and(|order| {
            let mut states = HashMap::from([(0, WidthValues { locals, initialized, ..Default::default() })]);
            let mut returned = false;
            for pc in order {
                let mut values = states.remove(&pc).expect("拓扑节点必须有到达状态");
                if matches!(body[pc], Instr::End) {
                    if !values.initialized.contains(&RETURN) {
                        return false;
                    }
                    returned = true;
                    continue;
                }
                if self.update(&body[pc], &mut values).is_none() {
                    return false;
                }
                for (target, _) in cfg.successors(pc) {
                    let RegionPoint::Instruction(target) = target else { return false };
                    propagate(&mut states, target, &values);
                }
            }
            returned
        });
        self.wrappers.insert(name, pure);
        pure
    }

    /// 仅接受确定执行的局部计算。普通推演允许的内存读、断言与寄存器访问
    /// 禁止进入这个延续，因为原定出口后只应重复执行纯计算。
    fn step(
        &mut self,
        instr: &Instr<Name, B>,
        locals: &mut HashSet<Name>,
        initialized: &mut HashSet<Name>,
    ) -> Option<(Name, HashSet<Name>)> {
        let (expressions, dest, _) = instruction_operands(instr);
        if !expressions.iter().all(|exp| expression_reads_values(exp, initialized)) {
            return None;
        }
        let name = match instr {
            Instr::Decl(name, ..) => {
                locals.insert(*name);
                initialized.remove(name);
                return Some((*name, HashSet::new()));
            }
            Instr::Init(name, ..) => {
                locals.insert(*name);
                *name
            }
            _ => {
                let Loc::Id(name) = dest? else { return None };
                if !locals.contains(name) {
                    return None;
                }
                match instr {
                    Instr::Copy(..) => (),
                    Instr::PrimopUnary(_, f, ..) if primop::unary_effect(*f) == Some(Effect::Pure) => (),
                    Instr::PrimopBinary(_, f, ..) if primop::binary_effect(*f) == Some(Effect::Pure) => (),
                    Instr::PrimopVariadic(_, f, ..) if self.shared.variadic_effect(*f) == Some(Effect::Pure) => (),
                    Instr::Call(_, _, callee, args, ..)
                        if !self.shared.functions.contains_key(callee)
                            && self.shared.type_info.union_ctors.contains(callee)
                            && args.len() == 1 =>
                    {
                        ()
                    }
                    Instr::Call(_, _, callee, ..) if self.pure_wrapper(*callee) => (),
                    _ => return None,
                }
                *name
            }
        };
        let mut inputs = HashSet::new();
        for exp in expressions {
            exp.collect_ids(&mut inputs);
        }
        initialized.insert(name);
        Some((name, inputs))
    }

    fn update(&mut self, instr: &Instr<Name, B>, values: &mut WidthValues) -> Option<()> {
        match instr {
            Instr::Jump(exp, ..) => {
                if !expression_reads_values(exp, &values.initialized) {
                    return None;
                }
                if !values.depends_on_width.is_empty() {
                    let mut inputs = HashSet::new();
                    exp.collect_ids(&mut inputs);
                    values.width_dependent_control |= !values.depends_on_width.is_disjoint(&inputs);
                }
                return Some(());
            }
            Instr::Goto(_) => return Some(()),
            _ => (),
        }
        let (name, inputs) = self.step(instr, &mut values.locals, &mut values.initialized)?;
        if let Instr::Decl(_, ty, _) | Instr::Init(_, ty, ..) = instr {
            if fixed_width(ty, &self.shared.type_info, &mut HashSet::new()) {
                values.fixed.insert(name);
            } else {
                values.fixed.remove(&name);
            }
        }
        // 定宽结果也可将位宽差异带入控制流。只有可能变宽的值阻止出口汇合。
        let depends = values.initialized.contains(&name)
            && (values.width_dependent_control || !values.depends_on_width.is_disjoint(&inputs));
        if depends {
            values.depends_on_width.insert(name);
        } else {
            values.depends_on_width.remove(&name);
        }
        if depends && !values.fixed.contains(&name) {
            values.tainted.insert(name);
            values.dirty.insert(name);
        } else {
            values.tainted.remove(&name);
        }
        Some(())
    }

    fn find_join(
        &mut self,
        frame: &LocalFrame<'ir, B>,
        first: &LocalFrame<'ir, B>,
        dest: Name,
    ) -> Option<Join<'ir, B>> {
        let mut site = first.clone();
        let mut start = frame.pc;
        let mut tainted = HashSet::from([dest]);
        loop {
            let depth = site.backtrace.len();
            let parent = frame.region_execution.as_ref().filter(|parent| parent.entry_depth == depth);
            let locals = site.vars().keys().copied().collect();
            let initialized: HashSet<_> = site
                .vars()
                .iter()
                .filter_map(|(name, val)| matches!(val, UVal::Init(_)).then_some(*name))
                .chain(tainted.iter().copied())
                .collect();
            // 返回目的槽在快照里仍是调用前的内容；实际返回会初始化它。
            let types = self
                .shared
                .functions
                .get(&site.function_name)
                .into_iter()
                .flat_map(|(params, ret_ty, _)| params.iter().copied().chain([(RETURN, *ret_ty)]));
            let mut pc = start + 1;
            let fixed = types
                .chain(site.instrs[..pc].iter().filter_map(|instr| match instr {
                    Instr::Decl(name, ty, _) | Instr::Init(name, ty, ..) => Some((*name, ty)),
                    _ => None,
                }))
                .collect::<HashMap<_, _>>()
                .into_iter()
                .filter_map(|(name, ty)| fixed_width(ty, &self.shared.type_info, &mut HashSet::new()).then_some(name))
                .collect();
            let mut values = WidthValues { locals, initialized, fixed, tainted, ..Default::default() };
            values.dirty.clone_from(&values.tainted);
            values.depends_on_width.clone_from(&values.tainted);
            let mut nodes = BTreeSet::new();
            let next = with_function_regions(&site, self.shared, self.summaries, true, |analysis| {
                let inside_parent = |pc| {
                    parent.is_none_or(|parent| {
                        parent.region.nodes.contains(&pc)
                            && parent.region.join != RegionPoint::Instruction(pc)
                            && !(parent.region.join == RegionPoint::FunctionExit
                                && matches!(site.instrs[pc], Instr::End))
                    })
                };
                loop {
                    let instr = site.instrs.get(pc)?;
                    values.depends_on_width.retain(|name| !analysis.slot_unused_at(pc, *name));
                    values.tainted.retain(|name| !analysis.slot_unused_at(pc, *name));
                    if values.tainted.is_empty() {
                        let dead = values.dirty.into_iter().filter(|name| analysis.slot_unused_at(pc, *name)).collect();
                        return Some(Ok((pc, nodes, dead)));
                    }
                    if !inside_parent(pc) || !nodes.insert(pc) {
                        return None;
                    }
                    if matches!(instr, Instr::End) && values.tainted.contains(&RETURN) {
                        return Some(Err(()));
                    }
                    let (first, multiple) = {
                        let mut edges = analysis.cfg().successors(pc);
                        (edges.next()?.0, edges.next().is_some())
                    };
                    if !multiple {
                        let RegionPoint::Instruction(target) = first else { return None };
                        let control = values.width_dependent_control;
                        self.update(instr, &mut values)?;
                        values.width_dependent_control = control;
                        pc = target;
                        continue;
                    }

                    let branch = analysis.region(pc).ok()?;
                    let RegionPoint::Instruction(join) = branch.join else { return None };
                    if branch.has_back_edge
                        || nodes.contains(&join)
                        || !nodes.is_disjoint(&branch.nodes)
                        || !branch.nodes.iter().all(|&pc| inside_parent(pc))
                    {
                        return None;
                    }
                    let cfg = analysis.cfg();
                    let mut states = HashMap::new();
                    let control = values.width_dependent_control;
                    self.update(instr, &mut values)?;
                    for (target, _) in cfg.successors(pc) {
                        let RegionPoint::Instruction(target) = target else { return None };
                        propagate(&mut states, target, &values);
                    }
                    for pc in cfg.topological_order(&branch.nodes)? {
                        let mut input = states.remove(&pc)?;
                        self.update(&site.instrs[pc], &mut input)?;
                        for (target, _) in cfg.successors(pc) {
                            let RegionPoint::Instruction(target) = target else { return None };
                            propagate(&mut states, target, &input);
                        }
                    }
                    nodes.extend(&branch.nodes);
                    values = states.remove(&join)?;
                    values.width_dependent_control = control;
                    pc = join;
                }
            })?;
            if let Ok((join, nodes, dead)) = next {
                return Some(Join {
                    function: site.function_name,
                    instrs: site.instrs,
                    depth,
                    region: Arc::new(Region {
                        branch_pc: start,
                        join: RegionPoint::Instruction(join),
                        has_back_edge: false,
                        nodes,
                        kind: crate::ir::regions::RegionKind::Reconvergent,
                        local_variables: Default::default(),
                    }),
                    dead,
                });
            }
            if self.shared.trace_functions.contains(&site.function_name) {
                return None;
            }
            let &(caller, call_pc) = site.backtrace.last()?;
            let &(_, _, instrs) = self.shared.functions.get(&caller)?;
            let Instr::Call(Loc::Id(slot), _, callee, _, _) = instrs.get(call_pc)? else { return None };
            if *callee != site.function_name {
                return None;
            }
            pop_call_stack(&mut site);
            if !site.vars().contains_key(slot) {
                return None;
            }
            cost::make_mut(&mut site.backtrace).pop();
            site.function_name = caller;
            site.instrs = instrs;
            site.pc = call_pc + 1;
            start = call_pc;
            tainted = HashSet::from([*slot]);
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::executor::region_merge) fn try_join<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    record_id: usize,
    condition: Sym,
    base: &LocalFrame<'ir, B>,
    arms: &[Vec<LocalFrame<'ir, B>>; 2],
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
) -> Result<Option<RegionResult>, ExecError> {
    if stop.is_some() || !shared.probes.is_empty() || !shared.probe_functions.is_empty() {
        return Ok(None);
    }
    let pc = frame.pc;
    let same_producer = frame
        .region_execution
        .as_ref()
        .is_some_and(|parent| parent.entry_depth == frame.backtrace.len() && parent.region.branch_pc == pc);
    let (_, dest, _) = instruction_operands(&frame.instrs[pc]);
    let Some(Loc::Id(dest)) = dest else { return Ok(None) };
    let dest = *dest;
    if !frame.vars().contains_key(&dest) {
        return Ok(None);
    }
    let Some(first) = arms.iter().flatten().next() else { return Ok(None) };
    let width = |part: &LocalFrame<'ir, B>| match part.vars().get(&dest) {
        Some(UVal::Init(value)) => crate::primop_util::merge_bit_width(value, solver, info).ok().flatten(),
        _ => None,
    };
    let Some(first_width) = width(first) else { return Ok(None) };
    let mut differs = false;
    for arm in arms.iter().flatten() {
        if arm.pc != pc + 1 || arm.function_name != frame.function_name || arm.backtrace != frame.backtrace {
            return Ok(None);
        }
        let Some(width) = width(arm) else { return Ok(None) };
        differs |= width != first_width;
    }
    if !differs {
        return Ok(None);
    }

    // 发布可见事件的生产者优先在实际发生点交付可用守卫承载的值。
    // 这样后继对宽度的消费不会延长这些事件所属的区域。
    if solver.transaction_has_visible_events()
        && arms.iter().flatten().all(|part| {
            matches!(part.vars().get(&dest),
                Some(UVal::Init(value)) if crate::primop_util::guarded_bits::is_bits(value, solver))
        })
    {
        return Ok(None);
    }

    let summaries = state.effect_summaries(shared);
    let mut scan = Scan { shared, summaries, assumptions: &frame.function_assumptions, wrappers: HashMap::new() };
    let mut scan_origin = frame.clone();
    if same_producer {
        // 同一指令继续枚举剩余长度，由最外层一次性推进全部具体宽度。
        // 不再创建中间 Guarded 位向量，也不在这里跨越父层出口。
        scan_origin.region_execution = None;
    }
    let Some(join) = scan.find_join(&scan_origin, first, dest) else { return Ok(None) };
    if same_producer {
        if charge_fragment_growth(base, arms.iter().map(Vec::len).sum::<usize>() - 1).is_err() {
            return Ok(None);
        }
        frame.region_arrivals = arms
            .iter()
            .flatten()
            .map(|part| {
                let mut part = part.clone();
                part.region_execution = frame.region_execution.clone();
                part.speculation_mode = frame.speculation_mode;
                part
            })
            .collect();
        return Ok(Some(RegionResult::Separate {
            reason: SpeculativeRejectReason::IncompatibleState,
            merged_groups: false,
        }));
    }
    let source_depth = frame.backtrace.len();
    let mut execution = base.region_execution.as_ref().unwrap().clone();
    execution.region = Arc::clone(&join.region);
    execution.entry_depth = join.depth;
    execution.verified_prefix = None;
    if join.depth < source_depth && frame.region_execution.is_none() {
        execution.catch_return = Some(fresh_call_scope());
    }

    let tx = solver.start_transaction();
    let pending = ArmErrorSink::new();
    let result = (|| {
        let mut reached = [Vec::new(), Vec::new()];
        for (side, arms) in arms.iter().enumerate() {
            for arrival in arms {
                let mut part = arrival.clone();
                part.region_execution = Some(execution.clone());
                let owner = part.region_arm.expect("到达项必须拥有逻辑臂");
                let guard = part.local_state.speculative_access.as_ref().unwrap().guard.clone().unwrap();
                let part_tx = solver.start_transaction_with_guard(Some(guard));
                let alive = solver.with_logical_arm(owner, |solver| {
                    advance_region_arm(
                        tid,
                        task_id,
                        fraction,
                        timeout,
                        stop,
                        &pending,
                        &mut part,
                        state,
                        shared,
                        solver,
                        true,
                        &[],
                        part_tx,
                        info,
                    )
                })?;
                if alive {
                    if part.region_arrivals.is_empty() {
                        reached[side].push(part);
                    } else {
                        reached[side].append(&mut part.region_arrivals);
                    }
                }
            }
        }
        let Some(first) = reached.iter().flatten().next() else { return Ok(None) };
        if reached.iter().flatten().any(prefix_commit::is_cut) {
            return Ok(None);
        }
        let mut base = base.clone();
        let mut candidate = frame.clone();
        for position in [&mut base, &mut candidate] {
            for _ in join.depth..source_depth {
                pop_call_stack(position);
                cost::make_mut(&mut position.backtrace).pop().expect("目标在当前调用栈内");
            }
            position.function_name = join.function;
            position.instrs = join.instrs;
            position.pc = join.region.branch_pc;
            position.stack_call = first.stack_call.clone();
            position.vars_mut().retain(|name, _| !join.dead.contains(name));
            let local = cost::make_mut(&mut position.local_state);
            local.call_instance = first.local_state.call_instance;
            local.loop_attempt_seen = first.local_state.loop_attempt_seen;
            if let Some(access) = local.speculative_access.as_mut() {
                access.call_scope = first.local_state.speculative_access.as_ref().unwrap().call_scope;
            }
        }
        execution.catch_return = None;
        base.region_execution = Some(execution);
        for part in reached.iter_mut().flatten() {
            assert_eq!(part.function_name, join.function);
            assert_eq!(part.backtrace.len(), join.depth);
            assert_eq!(RegionPoint::Instruction(part.pc), join.region.join);
            part.vars_mut().retain(|name, _| !join.dead.contains(name));
            promote_initials(&mut base, part, solver);
        }
        let result = finish_arrivals(
            record_id,
            condition,
            &join.region,
            true,
            candidate.region_execution.is_none(),
            &base,
            reached,
            &mut candidate,
            state,
            shared,
            solver,
            info,
        )?;
        Ok(matches!(result, RegionResult::Merged).then_some((result, candidate)))
    })();
    match result {
        Ok(Some((result, candidate))) => {
            solver.commit_transaction();
            *frame = candidate;
            pending.forward(sink);
            if diagnostics::enabled() {
                eprintln!(
                    "{}",
                    serde_json::json!({
                        "kind": "width_closed_continuation",
                        "function": diagnostics::name_string(first.function_name, &shared.symtab),
                        "pc": pc,
                        "join_function": diagnostics::name_string(join.function, &shared.symtab),
                        "join": frame.pc,
                        "arms": arms.iter().map(Vec::len).sum::<usize>(),
                    })
                );
            }
            Ok(Some(result))
        }
        Ok(None) | Err(ExecError::SpeculativeReject { .. }) => {
            solver.rollback_transaction(tx);
            Ok(None)
        }
        Err(error) => {
            solver.rollback_transaction(tx);
            Err(error)
        }
    }
}
