//! 在同一事务内推进未能汇合的到达组，直到冲突槽位在后续控制流中失活。
use super::*;
use crate::ir::regions::{indirect_destination, instruction_operands};
use std::collections::BTreeSet;

pub(super) enum Outcome<T> {
    PreserveGroups,
    Continued(T),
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
) -> Result<Option<Outcome<RegionResult>>, ExecError> {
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
    let arrivals = &frame.region_arrivals;
    let first = arrivals.first().expect("顺序续行必须有未交付的到达组");
    if arrivals.iter().any(|part| part.pc != start || !same_call(base, part)) {
        return Ok(None);
    }
    let differing: HashSet<_> = arrivals
        .iter()
        .flat_map(|part| part.vars().keys())
        .filter(|&&name| {
            name != RETURN
                && arrivals.iter().skip(1).any(|part| match (first.vars().get(&name), part.vars().get(&name)) {
                    (Some(UVal::Init(a)), Some(UVal::Init(b))) => a != b,
                    (Some(UVal::Uninit(a)), Some(UVal::Uninit(b))) => a != b,
                    (None, None) => false,
                    _ => true,
                })
        })
        .copied()
        .collect();
    if differing.is_empty() {
        return Ok(None);
    }
    let summaries = state.effect_summaries(shared);
    let Some((suffix, join)) = with_function_regions(frame, shared, summaries, true, |analysis| {
        let live: Vec<_> = differing.iter().copied().filter(|&name| !analysis.slot_unused_at(start, name)).collect();
        if live.is_empty() {
            return None;
        }
        let mut pc = start;
        let mut nodes = BTreeSet::new();
        loop {
            if !nodes.insert(pc) {
                return None;
            }
            if let Instr::Jump(_, _, info) = frame.instrs[pc] {
                if policy(frame, state, info) != MergeMode::Adaptive {
                    return None;
                }
            }
            let edges = {
                let mut edges = analysis.cfg().successors(pc);
                (edges.next(), edges.next())
            };
            pc = match edges {
                (Some((RegionPoint::Instruction(next), _)), None) => next,
                (Some(_), Some(_)) => {
                    let next = analysis.region(pc).ok()?;
                    let RegionPoint::Instruction(join) = next.join else { return None };
                    if next.has_back_edge || !nodes.is_disjoint(&next.nodes) {
                        return None;
                    }
                    nodes.extend(&next.nodes);
                    if live
                        .iter()
                        .any(|&name| !analysis.slot_unused_at(pc, name) && analysis.slot_unused_at(join, name))
                    {
                        return Some((nodes, join));
                    }
                    join
                }
                _ => return None,
            };
            if nodes.contains(&pc) {
                return None;
            }
        }
    }) else {
        return Ok(None);
    };

    let pending_writes: HashSet<_> = arrivals
        .iter()
        .flat_map(|part| &part.local_state.speculative_access.as_ref().unwrap().writes.modified_regs)
        .copied()
        .filter(|reg| !shared.untraced_registers.contains(reg))
        .collect();
    if !pending_writes.is_empty()
        && suffix.iter().any(|&pc| {
            let instr = &frame.instrs[pc];
            let (_, dest, _) = instruction_operands(instr);
            let effect = match instr {
                Instr::Call(_, _, callee, ..) if summaries.contains_key(callee) => summaries[callee].effect,
                _ => crate::executor::region_summary::direct_effect(instr, shared),
            };
            dest.is_some_and(|loc| indirect_destination(loc) || pending_writes.contains(&loc.id()))
                || effect >= primop::Effect::WritesState
                || effect == primop::Effect::Unknown
        })
    {
        // 覆写已有待发布值会吞掉原区域的写入事件。
        return Ok(Some(Outcome::PreserveGroups));
    }

    let mut extended = (*execution.region).clone();
    extended.join = RegionPoint::Instruction(join);
    extended.nodes.extend(suffix);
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
        let mut reached = Vec::new();
        let mut base = base.clone();
        base.region_execution = Some(execution.clone());
        for arrival in &frame.region_arrivals {
            let mut part = arrival.clone();
            for previous in &reached {
                promote_initials(&mut part, previous, solver);
            }
            part.region_execution = Some(execution.clone());
            part.speculation_mode = SpeculationMode::On;
            // 暂存原出口的待发布次序。保留 modified_regs，以便读取仍使用本臂的最新状态。
            let access = cost::make_mut(&mut part.local_state).speculative_access.as_mut().unwrap();
            let pending = std::mem::take(&mut access.writes.register_write_order);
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
            let mut fragments =
                if part.region_arrivals.is_empty() { vec![part] } else { std::mem::take(&mut part.region_arrivals) };
            for fragment in &mut fragments {
                let access = cost::make_mut(&mut fragment.local_state).speculative_access.as_mut().unwrap();
                let order = &mut access.writes.register_write_order;
                // 区域出口只补发最终值。续行内的可见写入需留在各组的原执行顺序中。
                if order.iter().any(|reg| !shared.untraced_registers.contains(reg)) {
                    return Ok(Some(Outcome::PreserveGroups));
                }
                order.retain(|reg| !pending.contains(reg));
                order.splice(..0, pending.iter().copied());
                promote_initials(&mut base, fragment, solver);
            }
            reached.append(&mut fragments);
        }
        // 此出口还服务于直接消费事件序列的调用者。仅有事务守卫不足以保持逐组事件次序。
        if solver.transaction_has_visible_events() {
            return Ok(Some(Outcome::PreserveGroups));
        }
        if reached.iter().any(|part| part.pc != join || !same_call(&base, part) || prefix_commit::is_cut(part)) {
            return Ok(None);
        }
        // 普通区域出口按寄存器身份发布合并写入。只有每个输入都有同一写入次序才可共用该出口。
        let traced_writes = |part: &LocalFrame<B>| {
            part.local_state
                .speculative_access
                .as_ref()
                .unwrap()
                .writes
                .register_write_order
                .iter()
                .copied()
                .filter(|reg| !shared.untraced_registers.contains(reg))
                .collect::<Vec<_>>()
        };
        let order = traced_writes(&reached[0]);
        if !order.is_sorted()
            || reached[1..].iter().any(|part| traced_writes(part) != order)
            || frame.region_arrivals.iter().any(|part| !order.starts_with(&traced_writes(part)))
        {
            return Ok(Some(Outcome::PreserveGroups));
        }
        // 旧冲突槽和后续区域创建的临时槽只在到达后修剪。活跃槽继续参与普通分组。
        let dead = with_function_regions(frame, shared, summaries, true, |analysis| {
            reached
                .iter()
                .flat_map(|part| part.vars().keys().copied())
                .filter(|name| {
                    *name != RETURN
                        && (!base.vars().contains_key(name) || differing.contains(name))
                        && analysis.slot_unused_at(join, *name)
                })
                .collect::<HashSet<_>>()
        });
        base.vars_mut().retain(|name, _| !dead.contains(name));
        for part in reached.iter_mut() {
            part.vars_mut().retain(|name, _| !dead.contains(name));
        }
        let result = finish_arrivals(
            next_region_record(),
            condition,
            &execution.region,
            false,
            true,
            &base,
            // 到达组可能已跨越原分支的两侧，折叠时使用各组自己的完整守卫。
            [reached, Vec::new()],
            &mut candidate,
            state,
            shared,
            solver,
            info,
        )?;
        Ok(matches!(result, RegionResult::Merged | RegionResult::Separate { merged_groups: true, .. })
            .then_some(Outcome::Continued((result, candidate))))
    })();
    match result {
        Ok(Some(Outcome::Continued((result, candidate)))) => {
            solver.commit_transaction();
            *frame = candidate;
            Ok(Some(Outcome::Continued(result)))
        }
        Ok(Some(Outcome::PreserveGroups)) => {
            solver.rollback_transaction(tx);
            Ok(Some(Outcome::PreserveGroups))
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
