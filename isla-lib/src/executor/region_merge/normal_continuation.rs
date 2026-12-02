//! 提前返回前沿留在原区域，先在内部会合点汇合可继续执行的臂。
use super::*;

#[derive(Clone, Copy)]
pub(in crate::executor) struct Pause {
    pub(super) function: Name,
    pub(super) depth: usize,
    pub(super) pc: usize,
    pub(super) callee_scope: Option<usize>,
}

impl Pause {
    pub(in crate::executor) fn scope_for_call(self, function: Name, depth: usize) -> Option<usize> {
        self.callee_scope.filter(|_| self.function == function && self.depth == depth + 1)
    }

    pub(super) fn at(self, function: Name, depth: usize, pc: usize) -> bool {
        (self.function, self.depth, self.pc) == (function, depth, pc)
    }
}

pub(super) fn pause_pc<'ir, B: BV>(
    frame: &LocalFrame<'ir, B>,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    region: &Region,
    mode: MergeMode,
) -> Option<usize> {
    if !can_fold_iterations(state, mode)
        || frame.region_execution.as_ref().is_some_and(|execution| execution.continuation_pc.is_some())
        || matches!(region.join, RegionPoint::Instruction(pc) if !matches!(frame.instrs[pc], Instr::End))
    {
        return None;
    }
    let limits = state.execution_limits.as_ref().unwrap();
    // Force 点的出口是其策略的一部分，不在穿越暂停点时把它展开为普通片段。
    if region.nodes.iter().any(|pc| {
        matches!(frame.instrs[*pc], Instr::Jump(_, _, info)
            if limits.merge_mode(frame.function_name, info, Some(mode)) == MergeMode::Force)
    }) {
        return None;
    }
    let summaries = state.effect_summaries(shared);
    with_function_regions(frame, shared, summaries, limits.region_loop_analysis, |regions| {
        regions
            .normal_continuation(frame.pc, limits.filter_model_exceptions.is_empty() && !limits.filter_match_failures)
    })
}

pub(super) fn crosses_pause<'ir, B: BV>(
    frame: &LocalFrame<'ir, B>,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    mode: MergeMode,
) -> bool {
    let Some(parent) = &frame.region_execution else { return false };
    let Some(pause) = parent.continuation_pc else { return false };
    if mode != MergeMode::Adaptive || pause.function != frame.function_name || pause.depth != frame.backtrace.len() {
        return false;
    }
    let summaries = state.effect_summaries(shared);
    let loops = state.execution_limits.as_ref().unwrap().region_loop_analysis;
    region(frame, shared, summaries, loops).is_ok_and(|child| child.nodes.contains(&pause.pc))
}

/// 上层消费的是完整到达域。用同一事务内的布尔等式共享非原子守卫，
/// 使续行的状态选择和下游查询可以重复引用它。
fn share_guard<B: BV>(frame: &mut LocalFrame<B>, solver: &mut Solver<B>, info: SourceLoc) {
    let access = cost::make_mut(&mut frame.local_state).speculative_access.as_mut().unwrap();
    let guard = access.guard.as_mut().expect("续行成员必须有完整守卫");
    if solver.guard_needs_abbreviation(guard) {
        *guard = smtlib::Exp::Var(solver.abbreviate_guard(guard.clone(), info));
    }
}

/// 用等式共享返回数据中的位向量。整数位宽、构造子标签和布尔守卫
/// 保留原定义，供后续的分支选边和有限域投影直接读取。
pub(super) fn share_return<B: BV>(
    frame: &mut LocalFrame<B>,
    first_symbol: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) {
    let Some(UVal::Init(value)) = frame.vars().get(&RETURN) else { return };
    let mut symbols: Vec<_> = value
        .symbolic_variables()
        .into_iter()
        .filter(|s| s.as_u32() >= first_symbol && solver.is_sail_bitvector(*s))
        .collect();
    symbols.sort_unstable_by_key(|sym| sym.as_u32());
    let aliases: HashMap<_, _> =
        symbols.into_iter().filter_map(|s| solver.abbreviate_value(s, info).map(|alias| (s, alias))).collect();
    if !aliases.is_empty() {
        let value = value.remap_symbols(&crate::smt::SymRemap::for_value_substitution(aliases));
        frame.vars_mut().insert(RETURN, UVal::Init(value));
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn resume<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    pause: Pause,
    control: bool,
    base: &mut LocalFrame<'ir, B>,
    arms: &mut [Vec<LocalFrame<'ir, B>>; 2],
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    sink: &S,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<bool, ExecError> {
    let mut arrivals = Vec::new();
    let mut finished = Vec::new();
    for mut frame in arms.iter_mut().flat_map(|arm| arm.drain(..)) {
        let execution = frame.region_execution.as_mut().unwrap();
        execution.continuation_pc = None;
        if execution.ordinary_effect.is_none() && pause.at(frame.function_name, frame.backtrace.len(), frame.pc) {
            arrivals.push(frame);
        } else {
            finished.push(frame);
        }
    }
    base.region_execution.as_mut().unwrap().continuation_pc = None;
    let mut callee_base;
    let join_base = if let (Some(scope), Some(first)) = (pause.callee_scope, arrivals.first()) {
        // 所有片都在本次直接调用之前拆开。恢复这一调用共同的调用者快照，
        // 保留被调函数内各片自己的返回值、内存和事件。
        callee_base = base.clone();
        push_call_stack(&mut callee_base);
        callee_base.function_name = first.function_name;
        callee_base.instrs = first.instrs;
        callee_base.pc = pause.pc;
        callee_base.backtrace = first.backtrace.clone();
        callee_base.stack_call = first.stack_call.clone();
        callee_base.loop_control_sites = first.loop_control_sites.clone();
        callee_base.region_execution.as_mut().unwrap().entry_depth = pause.depth;
        let local = cost::make_mut(&mut callee_base.local_state);
        local.call_instance = first.local_state.call_instance;
        local.speculative_access.as_mut().unwrap().call_scope = scope;
        for part in &mut arrivals {
            assert_eq!(part.local_state.speculative_access.as_ref().unwrap().call_scope, scope);
            part.stack_call = callee_base.stack_call.clone();
        }
        &callee_base
    } else if control && base.stack_call.is_some() && arrivals.len() > 1 {
        // 拆片入口已有的控制槽也可能在正常出口失活，例如保存段数的结构字段。
        callee_base = base.clone();
        let summaries = state.effect_summaries(shared);
        with_function_regions(base, shared, summaries, true, |analysis| {
            callee_base.vars_mut().retain(|name, _| *name == RETURN || !analysis.slot_unused_at(pause.pc, *name));
        });
        &callee_base
    } else {
        &*base
    };
    if control {
        // 选择缓存只对所属片成立。交给汇合规划的各帧保留完整到达守卫。
        for part in &mut arrivals {
            cost::make_mut(&mut part.local_state).concrete_choices.clone_from(&base.local_state.concrete_choices);
        }
    }
    let mut cut = false;
    for mut frame in merge_same_pc(arrivals, join_base, state, shared, solver, info)? {
        if pause.callee_scope.is_some() {
            frame.region_execution.clone_from(&base.region_execution);
        }
        if cut {
            finished.push(frame);
            continue;
        }
        share_guard(&mut frame, solver, info);
        let owner = frame.region_arm.expect("正常延续必须拥有逻辑臂");
        let guard = frame.local_state.speculative_access.as_ref().unwrap().guard.clone().unwrap();
        let tx = solver.start_transaction_with_guard(Some(guard));
        let live = solver.with_logical_arm(owner, |solver| {
            advance_region_arm(
                tid,
                task_id,
                fraction,
                timeout,
                stop,
                sink,
                &mut frame,
                state,
                shared,
                solver,
                false,
                &[],
                tx,
                info,
            )
        })?;
        if live {
            if frame.region_arrivals.is_empty() {
                cut = prefix_commit::is_cut(&frame);
                promote_initials(base, &frame, solver);
                finished.push(frame);
            } else {
                cut = frame.region_arrivals.iter().any(prefix_commit::is_cut);
                for reached in frame.region_arrivals {
                    promote_initials(base, &reached, solver);
                    finished.push(reached);
                }
            }
        } else {
            solver.discard_logical_arm_effects(owner);
        }
    }
    // 续行组可能涵盖分叉的两边。出口规划必须读取每组完整守卫。
    for frame in &mut finished {
        share_guard(frame, solver, info);
    }
    arms[0] = finished;
    Ok(cut)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::smt::{Config, Context};

    #[test]
    fn shared_return_preserves_the_integer_width_choice() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let flag = solver.declare_const(smtlib::Ty::Bool, info);
        let first = solver.next_join_symbol();
        let width = solver.define_const(
            smtlib::Exp::Ite(
                Box::new(smtlib::Exp::Var(flag)),
                Box::new(crate::primop_util::smt_i64(9)),
                Box::new(crate::primop_util::smt_i64(18)),
            ),
            info,
        );
        let mut frame = LocalFrame::new(Name::from_u32(100), &[], &Ty::I64, None, &[Instr::End]);
        frame.vars_mut().insert(RETURN, UVal::Init(Val::Symbolic(width)));
        share_return(&mut frame, first, &mut solver, info);
        assert!(
            matches!(&frame.vars()[&RETURN], UVal::Init(Val::Symbolic(s)) if *s == width),
            "整数选择可能用作位宽，必须保留原始有限域定义"
        );
    }
}
