//! 只将需要不透明回调的原成员交回普通执行，其余成员仍在原区域汇合。
use super::*;
use smtlib::Exp::{Eq, Not, Var};

#[derive(Clone)]
pub(in crate::executor) enum Frontier {
    Callback(ExecError),
    Terminal,
}

pub(in crate::executor) fn is_interrupt<B: BV>(
    instruction: &Instr<Name, B>,
    state: &TaskState<B>,
    shared: &SharedState<B>,
) -> bool {
    matches!(instruction, Instr::Call(_, _, INTERRUPT_PENDING, args, _) if args.is_empty())
        && !state.interrupts.is_empty()
        && !shared.functions.contains_key(&INTERRUPT_PENDING)
}

pub(in crate::executor) fn pause<'ir, B: BV>(
    frame: &mut LocalFrame<'ir, B>,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    timeout: PathTimeout,
) -> Result<Option<Run<B>>, ExecError> {
    let instruction = &frame.instrs[frame.pc];
    if matches!(instruction, Instr::PrimopVariadic(_, f, _, _)
        if primop::variadic_effect(*f) == Some(primop::Effect::ReadsMemory))
        && frame.memory().has_opaque_read_callback(false)
    {
        if timeout.timed_out_with(|| frame.path_timing.snapshot()) {
            return Err(ExecError::Timeout);
        }
        let reason = if frame.memory().is_pure_reader() {
            SpeculativeRejectReason::StateEffect
        } else {
            SpeculativeRejectReason::ImpureMemoryRead
        };
        return Ok(Some(suspend(frame, reason)));
    }
    if is_interrupt(instruction, state, shared) {
        if timeout.timed_out_with(|| frame.path_timing.snapshot()) {
            return Err(ExecError::Timeout);
        }
        let reason = SpeculativeRejectReason::Interrupt;
        let info = stats::instr_source_loc(instruction).unwrap();
        for interrupt in &state.interrupts {
            // 查看初始化后的严格寄存器，避免在交付前初始化或改变 relaxed 读取历史。
            if !frame.regs().contains_key(interrupt.trigger_register)
                || frame.regs().is_relaxed(interrupt.trigger_register)
            {
                return Ok(Some(suspend(frame, reason)));
            }
            match frame.regs().get_last_if_initialized(interrupt.trigger_register) {
                Some(Val::Bits(value)) if *value != interrupt.trigger_value => (),
                Some(Val::Symbolic(sym)) => {
                    let guard =
                        Eq(Box::new(Var(*sym)), Box::new(crate::primop_util::smt_sbits(interrupt.trigger_value)));
                    let complement = Not(Box::new(guard.clone()));
                    let (yes, no) = solver.with_region_resume_queries(|solver| -> Result<_, ExecError> {
                        Ok((
                            solver.check_sat_with(&guard, info).is_sat()?,
                            solver.check_sat_with(&complement, info).is_sat()?,
                        ))
                    })?;
                    match (yes, no) {
                        (false, true) => (),
                        (false, false) => return Ok(Some(Run::Dead)),
                        (true, false) => return Ok(Some(suspend(frame, reason))),
                        (true, true) => {
                            let pc = frame.pc;
                            let selector = solver.define_const(guard, info);
                            separate_nested_fragments(
                                frame,
                                solver,
                                [(pc, Var(selector)), (pc, Not(Box::new(Var(selector))))],
                            )?;
                            suspend(&mut frame.region_arrivals[0], reason);
                            return Ok(Some(Run::Suspended));
                        }
                    }
                }
                _ => return Ok(Some(suspend(frame, reason))),
            }
        }
    }
    Ok(None)
}

fn suspend<B: BV>(frame: &mut LocalFrame<B>, reason: SpeculativeRejectReason) -> Run<B> {
    let error = if reason == SpeculativeRejectReason::StateEffect {
        reject_with_detail(frame, reason, RejectionDetail::StateEffect(StateEffectReason::CustomRegion))
    } else {
        reject(frame, reason)
    };
    frame.region_execution.as_mut().unwrap().ordinary_effect = Some(Frontier::Callback(error));
    Run::Suspended
}

#[allow(clippy::too_many_arguments)]
pub(super) fn finish<'ir, B: BV>(
    record_id: usize,
    region: &Region,
    base: &LocalFrame<'ir, B>,
    arms: [Vec<LocalFrame<'ir, B>>; 2],
    frame: &mut LocalFrame<'ir, B>,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<RegionResult, ExecError> {
    let (mut effects, normal): (Vec<_>, Vec<_>) =
        arms.into_iter().flatten().partition(|arm| arm.region_execution.as_ref().unwrap().ordinary_effect.is_some());
    let first_reason =
        effects.iter().find_map(|arm| match arm.region_execution.as_ref()?.ordinary_effect.as_ref()? {
            Frontier::Callback(reason) => Some(reason.clone()),
            Frontier::Terminal => None,
        });
    if frame.region_execution.is_none() && first_reason.is_none() {
        for arm in &mut effects {
            record_projected_arrival(arm, base, region, solver, info);
        }
    }
    if !normal.is_empty() {
        let guard = loop_exit_guard(&normal);
        let condition = solver.define_const(guard.clone(), info);
        let owner = solver.new_logical_arm(base.region_arm);
        let mut group = base.clone();
        group.region_arm = Some(owner);
        cost::make_mut(&mut group.local_state).speculative_access.as_mut().unwrap().guard = Some(guard.clone());
        let result = solver.with_logical_arm(owner, |solver| {
            solver.with_transaction_condition(&guard, |solver| {
                finish_arrivals(
                    record_id,
                    condition,
                    region,
                    false,
                    frame.region_execution.is_none(),
                    base,
                    [normal, Vec::new()],
                    &mut group,
                    state,
                    shared,
                    solver,
                    info,
                )
            })
        })?;
        match result {
            RegionResult::Merged => effects.push(group),
            RegionResult::Separate { .. } => effects.append(&mut group.region_arrivals),
            _ => unreachable!("普通续行有存活成员"),
        }
    }
    for group in &mut effects {
        let effect = group.region_execution.as_mut().unwrap().ordinary_effect.take();
        group.region_execution = frame.region_execution.clone();
        group.speculation_mode = frame.speculation_mode;
        if let Some(parent) = &mut group.region_execution {
            debug_assert!(match &effect {
                Some(Frontier::Callback(_)) => parent.ordinary_effect_exits,
                Some(Frontier::Terminal) => parent.terminal_exits,
                None => true,
            });
            parent.ordinary_effect = effect;
        }
    }
    frame.region_arrivals = effects;
    Ok(first_reason.map_or(RegionResult::GuardedExits, RegionResult::VerifiedPrefix))
}
