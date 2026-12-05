//! 首个根的两组在原事务中走到紧接的局部区域出口，再一起分组。
use super::*;
use crate::ir::regions::instruction_operands;
use crate::primop::Effect;

fn local_exp(exp: &Exp<Name>, local: &impl Fn(Name) -> bool) -> bool {
    match exp {
        Exp::Id(name) => local(*name),
        Exp::Call(_, args) => args.iter().all(|arg| local_exp(arg, local)),
        Exp::Bool(_) | Exp::Bits(_) | Exp::String(_) | Exp::Unit | Exp::I64(_) | Exp::I128(_) => true,
        _ => false,
    }
}

fn local_step<B: BV>(instr: &Instr<Name, B>, local: &impl Fn(Name) -> bool, shared: &SharedState<B>) -> bool {
    match instr {
        Instr::Decl(name, ..) | Instr::Init(name, ..) if !local(*name) => return false,
        Instr::Decl(..) | Instr::Init(..) | Instr::Copy(..) | Instr::Jump(..) | Instr::Goto(..) => (),
        Instr::PrimopUnary(_, f, ..) if primop::unary_effect(*f) == Some(Effect::Pure) => (),
        Instr::PrimopBinary(_, f, ..) if primop::binary_effect(*f) == Some(Effect::Pure) => (),
        Instr::PrimopVariadic(_, f, ..) if shared.variadic_effect(*f) == Some(Effect::Pure) => (),
        _ => return false,
    }
    let (operands, dest, _) = instruction_operands(instr);
    dest.is_none_or(|dest| matches!(dest, Loc::Id(name) if local(*name)))
        && operands.iter().all(|exp| local_exp(exp, local))
}

fn same_call<B: BV>(base: &LocalFrame<B>, part: &LocalFrame<B>) -> bool {
    base.function_name == part.function_name
        && std::ptr::eq(base.instrs, part.instrs)
        && base.backtrace == part.backtrace
        && base.local_state.call_instance == part.local_state.call_instance
        && base.local_state.speculative_access.as_ref().unwrap().call_scope
            == part.local_state.speculative_access.as_ref().unwrap().call_scope
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_join<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    condition: Sym,
    base: &LocalFrame<'ir, B>,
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
    let execution = base.region_execution.as_ref().unwrap();
    if frame.region_execution.is_some()
        || !unrestricted_adaptive(state, execution.mode)
        || state.pc_limit.is_some()
        || execution.remaining.is_some()
        || execution.additional_fragments.is_some()
        || stop.is_some()
        || !shared.probes.is_empty()
        || !shared.probe_functions.is_empty()
    {
        return Ok(None);
    }
    let RegionPoint::Instruction(start) = execution.region.join else { return Ok(None) };
    let [left, right] = frame.region_arrivals.as_slice() else { return Ok(None) };
    // 分组交付会统一发布最终寄存器写入。续接只处理无需扩大原写入可见域的组。
    if [left, right].iter().any(|part| {
        part.pc != start
            || !same_call(base, part)
            || !part.local_state.speculative_access.as_ref().unwrap().writes.modified_regs.is_empty()
    }) {
        return Ok(None);
    }
    // 严格合并时仍要保留两种具体字符串，直到后续使用结束。
    let different_strings: Vec<_> = left
        .vars()
        .iter()
        .filter_map(|(&name, slot)| match (slot, right.vars().get(&name)) {
            (UVal::Init(Val::String(a)), Some(UVal::Init(Val::String(b)))) if a != b => Some(name),
            _ => None,
        })
        .collect();
    if different_strings.is_empty() {
        return Ok(None);
    }
    let local = |name| !shared.registers.contains_key(&name) && !base.lets().contains_key(&name);
    // 后一个分支独立于旧槽。旧槽只能在其臂内消费，不能用消费旧值的分支当作顺序区域。
    let independent = |name| local(name) && !different_strings.contains(&name);
    let Some(branch) = (start..frame.instrs.len()).find(|&pc| {
        let instr = &frame.instrs[pc];
        matches!(instr, Instr::Jump(..) | Instr::Goto(..)) || !local_step(instr, &independent, shared)
    }) else {
        return Ok(None);
    };
    let Instr::Jump(_, _, branch_info) = &frame.instrs[branch] else { return Ok(None) };
    if !local_step(&frame.instrs[branch], &independent, shared)
        || policy(frame, state, *branch_info) != MergeMode::Adaptive
    {
        return Ok(None);
    }
    let summaries = state.effect_summaries(shared);
    let Some((next, join)) = with_function_regions(frame, shared, summaries, true, |analysis| {
        let next = analysis.region(branch).ok()?;
        let RegionPoint::Instruction(join) = next.join else { return None };
        if next.has_back_edge
            || join <= branch
            || !different_strings.iter().all(|&name| analysis.slot_unused_at(join, name))
            || different_strings.iter().all(|&name| analysis.slot_unused_at(start, name))
        {
            return None;
        }
        Some((next, join))
    }) else {
        return Ok(None);
    };
    if !next.nodes.iter().all(|&pc| pc > branch && local_step(&frame.instrs[pc], &local, shared)) {
        return Ok(None);
    }

    let mut extended = (*execution.region).clone();
    extended.join = next.join;
    extended.nodes.extend(start..=branch);
    extended.nodes.extend(&next.nodes);
    let mut execution = execution.clone();
    execution.region = Arc::new(extended);
    execution.verified_prefix = None;
    // 挂起组保留在原帧中供撤销。候选只复制没有挂起组的帧。
    let original = std::mem::take(&mut frame.region_arrivals);
    let mut candidate = frame.clone();
    frame.region_arrivals = original;
    let tx = solver.start_transaction();
    let mut errors = ArmErrorSink::new();
    let result = (|| {
        let mut reached = [Vec::new(), Vec::new()];
        for (arrival, reached) in frame.region_arrivals.iter().zip(&mut reached) {
            let mut part = arrival.clone();
            part.region_execution = Some(execution.clone());
            part.speculation_mode = SpeculationMode::On;
            let owner = part.region_arm.expect("未发布的汇合组必须拥有逻辑臂");
            let guard = part.local_state.speculative_access.as_ref().unwrap().guard.clone().unwrap();
            let part_tx = solver.start_transaction_with_guard(Some(guard));
            let scheduled = ScheduledErrors { errors: &errors, scheduler: sink.arm_scheduler() };
            let alive = solver.with_logical_arm(owner, |solver| {
                advance_region_arm(
                    tid,
                    task_id,
                    fraction,
                    timeout,
                    stop,
                    &scheduled,
                    &mut part,
                    state,
                    shared,
                    solver,
                    false,
                    &[],
                    part_tx,
                    info,
                )
            })?;
            if !alive || !errors.tasks.get_mut().unwrap().is_empty() {
                return Ok(None);
            }
            if part.region_arrivals.is_empty() {
                reached.push(part);
            } else {
                reached.append(&mut part.region_arrivals);
            }
        }
        if reached.iter().flatten().any(|part| part.pc != join || !same_call(base, part) || prefix_commit::is_cut(part))
        {
            return Ok(None);
        }
        let mut base = base.clone();
        base.region_execution = Some(execution.clone());
        // 旧冲突槽和后续区域创建的临时槽只在到达后修剪。活跃槽继续参与普通分组。
        let dead = with_function_regions(frame, shared, summaries, true, |analysis| {
            reached
                .iter()
                .flatten()
                .flat_map(|part| part.vars().keys().copied())
                .filter(|name| {
                    *name != RETURN
                        && (!base.vars().contains_key(name) || different_strings.contains(name))
                        && analysis.slot_unused_at(join, *name)
                })
                .collect::<HashSet<_>>()
        });
        base.vars_mut().retain(|name, _| !dead.contains(name));
        for part in reached.iter_mut().flatten() {
            part.vars_mut().retain(|name, _| !dead.contains(name));
            promote_initials(&mut base, part, solver);
        }
        let result = finish_arrivals(
            next_region_record(),
            condition,
            &execution.region,
            false,
            true,
            &base,
            reached,
            &mut candidate,
            state,
            shared,
            solver,
            info,
        )?;
        Ok(Some((result, candidate)))
    })();
    match result {
        Ok(Some((result, candidate))) => {
            solver.commit_transaction();
            *frame = candidate;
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
