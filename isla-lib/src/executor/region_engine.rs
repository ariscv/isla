//! 区域引擎的执行、状态合并与记录边界，不决定待办的调度顺序。
use super::region_merge::{reject, union_read_guard, AccessLog, OrderedWrites, RegionResult};
use super::stats::merge_diagnostics as diagnostics;
use super::*;
use crate::executor::stats::region_cost as cost;
use crate::ir::regions::{Region, RegionPoint};
use crate::primop_util::{build_join_ite, merge_terms::MergeTerms, merge_val_mode, symbolic_terms};
use std::borrow::Cow;

mod dependencies;
pub(super) mod join_groups;
mod join_terms;
mod organizer;
mod poison_slots;
pub(super) mod prefix_resume;
pub(super) use dependencies::LoopDependencies;
pub(super) use organizer::{ReadyFragments, WaveOrder};

#[cfg(test)]
thread_local! {
    pub(super) static READ_FOOTPRINT_INPUTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static READ_FOOTPRINT_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static MERGE_SLOT_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// 构造具体臂帧并保存完整守卫；片段由调用栈或队列持有。
pub(super) fn branch_arm<'ir, B: BV>(
    base: &LocalFrame<'ir, B>,
    pc: usize,
    guard: smtlib::Exp<Sym>,
    owner: crate::smt::LogicalArm,
) -> LocalFrame<'ir, B> {
    let mut arm = base.clone();
    arm.pc = pc;
    arm.region_arm = Some(owner);
    arm.pending_join_branch = Some(Arc::new(guard.clone()));
    let access = cost::make_mut(&mut arm.local_state).speculative_access.as_mut().unwrap();
    access.guard = Some(match access.guard.take() {
        Some(parent) => smtlib::Exp::And(Box::new(parent), Box::new(guard)),
        None => guard,
    });
    arm
}

/// Some 表示本次前沿已关闭；None 表示调用栈需继续分开的片段，臂保存点仍打开。
#[allow(clippy::too_many_arguments)]
pub(super) fn advance_arm<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    sink: &S,
    arm: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    consumer: bool,
    tx: crate::smt::SolverTransaction,
    info: SourceLoc,
) -> Result<Option<bool>, ExecError> {
    if arm.region_execution.as_ref().is_some_and(|execution| execution.ordinary_effect.is_some()) {
        solver.commit_transaction();
        return Ok(Some(true));
    }
    let resuming = prefix_resume::active(arm);
    let mut advance = |solver: &mut Solver<B>| {
        let mut run = || run_loop(tid, task_id, fraction, timeout, stop, sink, arm, state, shared, solver);
        // 标量消费者可递归进入下一区域，为原语和求解器调用预留栈空间。
        if crate::config::RegionOptions::current().symbolic_scalar_resolver {
            stacker::maybe_grow(1024 * 1024, 8 * 1024 * 1024, run)
        } else {
            run()
        }
    };
    let result = if resuming { solver.with_region_resume_queries(advance) } else { advance(solver) };
    if let Err(error) = &result {
        let assertion = matches!(error, ExecError::AssertionFailure(..));
        let keep_error = assertion
            || ((consumer || crate::config::RegionOptions::current().arm_error_leaf) && is_arm_execution_error(error));
        if keep_error {
            let reach = arm.local_state.speculative_access.as_ref().unwrap().guard.as_ref().unwrap();
            buffer_error(error, reach, arm, task_id, fraction, stop, sink, state, shared, solver);
            // 正常域排除此臂。失败守卫已在独立前缀冻结，后续断言不会改变它。
            solver.commit_dead_transaction();
            return Ok(Some(false));
        }
    }
    if arm.region_arrivals.is_empty() {
        close_arm(result, tx, arm, shared, solver, info).map(Some)
    } else {
        assert!(matches!(result, Ok(Run::Suspended)), "只有区域挂起点可以交付未合并片段");
        Ok(None)
    }
}

#[allow(clippy::too_many_arguments)]
fn buffer_error<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    error: &ExecError,
    reach: &smtlib::Exp<Sym>,
    arm: &LocalFrame<'ir, B>,
    task_id: TaskId,
    fraction: &Fraction,
    stop: Option<&'task StopConditions>,
    sink: &S,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
) {
    if !solver.arm_error_guard_is_dead(reach) {
        let owner = arm.region_arm.expect("失败前沿必须有逻辑臂");
        let location = error.source_loc();
        let selector = solver.define_const(reach.clone(), location);
        let mut failed = arm.clone();
        // 认证只依赖失败点的断言。含向量的写入连同原写序冻结，
        // 在失败叶实际交付时才生成外部寄存器值。
        let defer_writes =
            failed.local_state.speculative_access.as_ref().unwrap().writes.register_write_order.iter().any(|reg| {
                !shared.untraced_registers.contains(reg)
                    && failed.regs().get_last_if_initialized(*reg).is_some_and(Val::contains_overlay_vector)
            });
        if !defer_writes {
            publish_register_writes(&mut failed, shared, solver);
        }
        let (checkpoint, memory_guards) = solver.arm_error_snapshot(owner);
        failed.arm_error = Some((error.clone(), false));
        failed.arm_error_memory_guards = memory_guards.into();
        failed.speculation_mode = SpeculationMode::Off;
        let slice = failed.region_execution.as_ref().and_then(|execution| execution.local_control_slice);
        failed.region_execution = None;
        failed.region_replay = None;
        failed.capture_path_smt_stats();
        let mut frame = freeze_frame(&failed);
        frame.arm_error_slice = slice;
        sink.submit_consumer_error(Task {
            id: task_id,
            fraction: fraction.clone(),
            frame,
            checkpoint,
            fork_cond: Some((smtlib::Def::Assert(smtlib::Exp::Var(selector)), Event::Fork(0, selector, 0, location))),
            state,
            stop_conditions: stop,
        });
    }
}

/// 按断言真假划分输入域，分别交付错误叶并继续正常执行。
#[allow(clippy::too_many_arguments)]
pub(super) fn split_assertion<'ir, 'task, B: BV>(
    condition: Sym,
    message: &Val<B>,
    frame: &mut LocalFrame<'ir, B>,
    task_id: TaskId,
    fraction: &mut Fraction,
    stop: Option<&'task StopConditions>,
    sink: &dyn ForkSink<'ir, 'task, B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<bool, ExecError> {
    use smtlib::Exp::{And, Not, Var};
    let success = Var(condition);
    let failure = Not(Box::new(success.clone()));
    let feasible = |guard: &smtlib::Exp<Sym>, solver: &mut Solver<B>| {
        solver.with_region_resume_queries(|solver| solver.check_sat_with(guard, info).is_sat())
    };
    if solver.no_smt() {
        if let Some(value) = solver.structural_bool(&success) {
            return Ok(value);
        }
    } else {
        if !feasible(&failure, solver)? {
            return Ok(true);
        }
        if !feasible(&success, solver)? {
            return Ok(false);
        }
    }
    let error = ExecError::AssertionFailure(
        match message {
            Val::String(msg) => Some(msg.clone()),
            _ => None,
        },
        info,
    );
    if let Some(access) = &frame.local_state.speculative_access {
        let reach = And(Box::new(access.guard.clone().unwrap()), Box::new(failure.clone()));
        let tx = solver.start_transaction_with_guard(Some(failure));
        buffer_error(&error, &reach, frame, task_id, fraction, stop, sink, state, shared, solver);
        solver.rollback_transaction(tx);
    } else {
        let id = cost::make_mut(&mut frame.execution_limit_state).record_fork();
        fraction.halve();
        frame.capture_path_smt_stats();
        let mut failed = freeze_frame(frame);
        failed.arm_error = Some((error, solver.validates_candidates()));
        cost::make_mut(&mut failed.execution_limit_state).advance_path_signature(false);
        cost::make_mut(&mut frame.execution_limit_state).advance_path_signature(true);
        sink.submit(Task {
            id: task_id,
            fraction: fraction.clone(),
            frame: failed,
            checkpoint: checkpoint(solver),
            fork_cond: Some((smtlib::Def::Assert(failure), Event::Fork(id, condition, 1, info))),
            state,
            stop_conditions: stop,
        });
        solver.add_event(Event::Fork(id, condition, 0, info));
    }
    solver.assert(success);
    Ok(true)
}

/// 只接纳执行值或原语错误；控制信号、求解失败与不变量走既有出口。
fn is_arm_execution_error(error: &ExecError) -> bool {
    matches!(
        error,
        ExecError::Type(..)
            | ExecError::MatchFailure(..)
            | ExecError::Overflow
            | ExecError::SymbolicLength(..)
            | ExecError::SymbolicNatural { .. }
            | ExecError::NoSymbolicType
            | ExecError::Unmapped
            | ExecError::BadRead(..)
            | ExecError::BadWrite(..)
            | ExecError::OutOfBounds(..)
            | ExecError::Unimplemented
    )
}

/// true 表示可作为到达前沿或待展开片段保留；延迟模式的保留不代表已认证。
pub(super) fn close_arm<B: BV>(
    result: Result<Run<B>, ExecError>,
    tx: crate::smt::SolverTransaction,
    arm: &mut LocalFrame<B>,
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<bool, ExecError> {
    arm.arrival_facts = None;
    match result {
        Ok(Run::Suspended) if region_merge::prefix_commit::is_cut(arm) => {
            // 失败指令已撤销。各组使用各自完整守卫，在区域边界统一认证。
            solver.commit_transaction();
            Ok(true)
        }
        Ok(Run::Suspended) => {
            let close_scope = super::stats::region_progress::QueryScope::enter("arm_close");
            let close_result = solver.check_sat_for_arm(info);
            drop(close_scope);
            match close_result {
                None | Some(SmtResult::Sat) => {
                    assert!(!solver.transaction_invalid(), "臂提交前保存点必须有效");
                    if let Some(access) = &arm.local_state.speculative_access {
                        let mut symbols = Default::default();
                        for name in &access.writes.modified_vars {
                            if let Some(UVal::Init(value)) = arm.vars().get(name).or_else(|| arm.lets().get(name)) {
                                value.collect_symbolic_variables(&mut symbols);
                            }
                        }
                        for &reg in &access.writes.modified_regs {
                            if let Some(value) = arm.regs().get_last_if_initialized(reg) {
                                value.collect_symbolic_variables(&mut symbols);
                            }
                        }
                        arm.arrival_facts = solver.arrival_fact_summary(symbols);
                    }
                    solver.commit_transaction();
                    Ok(true)
                }
                Some(SmtResult::Unsat) => {
                    solver.commit_dead_transaction();
                    Ok(false)
                }
                Some(SmtResult::Unproven(cause)) => {
                    solver.rollback_transaction(tx);
                    Err(region_merge::reject_query(arm, cause))
                }
                Some(SmtResult::Error(error)) => {
                    let error = ExecError::Smt(error);
                    if stats::solver_failures::handle_solver_path_failure(
                        solver.exploration_on_unknown(),
                        &error,
                        arm,
                        shared,
                    ) {
                        solver.commit_dead_transaction();
                        Ok(false)
                    } else {
                        solver.rollback_transaction(tx);
                        Err(error)
                    }
                }
            }
        }
        Err(ExecError::AssertionFailure(..))
            if !match &arm.instrs[arm.pc] {
                Instr::Exit(ExitCause::AssertionFailure, _) => true,
                Instr::PrimopBinary(_, f, _, _, _) => {
                    std::ptr::fn_addr_eq(*f, primop::optimistic_assert::<B> as primop::Binary<B>)
                        || std::ptr::fn_addr_eq(*f, primop::pessimistic_assert::<B> as primop::Binary<B>)
                }
                _ => false,
            } =>
        {
            solver.rollback_transaction(tx);
            Err(reject(arm, SpeculativeRejectReason::SymbolicAssertion))
        }
        Ok(Run::Dead) | Err(ExecError::AssertionFailure(..)) => {
            // 具体失败与普通执行同义：仅删除完整到达守卫覆盖的臂。
            // 符号断言已在原语处记录义务，不会从这里静默丢弃。
            solver.commit_dead_transaction();
            Ok(false)
        }
        Err(error) => {
            diagnostics::execute_arm_error(arm.function_name, arm.pc, &error, &shared.symtab);
            solver.rollback_transaction(tx);
            Err(match error {
                ExecError::SpeculativeReject { .. }
                | ExecError::Smt(_)
                | ExecError::Timeout
                | ExecError::ProgramStopped => error,
                ExecError::Unproven(cause) => region_merge::reject_query(arm, cause),
                _ => reject(arm, SpeculativeRejectReason::IncompatibleState),
            })
        }
        Ok(_) => {
            solver.rollback_transaction(tx);
            Err(reject(arm, SpeculativeRejectReason::RegionEscaped))
        }
    }
}

/// 提交后的返回前沿与继续前沿共用相同的条件事件后缀，分别保留自己的根记录。
pub(super) fn publish_committed_records<B: BV>(
    frame: &mut LocalFrame<B>,
    start: usize,
    task: TaskId,
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
) {
    let events = solver.committed_transaction_events();
    let count = events.iter().filter(|(_, event)| event.is_memory_read_or_write()).count();
    if count != 0 {
        let offset = solver
            .trace()
            .to_vec()
            .iter()
            .filter(|event| event.is_memory_read_or_write())
            .count()
            .checked_sub(count)
            .expect("提交事件必须属于主迹后缀");
        let root = frame.region_merge_records.last_mut().expect("提交必须有根记录");
        assert!(root.parent_record.is_none());
        root.memory_reads = events
            .iter()
            .filter(|(_, event)| event.is_memory_read_or_write())
            .enumerate()
            .filter_map(|(i, (guard, event))| guard.as_ref().map(|guard| (offset + i, guard.clone(), event.clone())))
            .collect();
    }
    publish_region_records(frame, start, task, shared, solver);
}

pub(super) fn publish_region_records<B: BV>(
    frame: &mut LocalFrame<B>,
    start: usize,
    task: TaskId,
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
) {
    if super::merge_record::enabled() {
        frame.region_merge_records.materialize_reads(start, solver);
        frame.region_merge_records.edit_suffix(start, |records| {
            super::merge_record::publish(records, &frame.local_state.pure_definitions, task, shared, solver)
        });
    }
}

/// 同一循环的退出前沿可能有多个兼容组。一次折叠失败只留下原两个前沿。
pub(super) fn append_loop_exit<'ir, B: BV>(
    exits: &mut Vec<LocalFrame<'ir, B>>,
    history_ids: &mut Option<HashSet<usize>>,
    next: LocalFrame<'ir, B>,
    symtab: &Symtab,
    solver: &mut Solver<B>,
    fold: impl FnOnce(
        LocalFrame<'ir, B>,
        LocalFrame<'ir, B>,
        &mut Option<HashSet<usize>>,
        &mut Solver<B>,
    ) -> Result<LocalFrame<'ir, B>, ExecError>,
) -> Result<(), ExecError> {
    let Some(previous) = exits.pop() else {
        exits.push(next);
        return Ok(());
    };
    let tx = solver.start_transaction();
    match fold(previous.clone(), next.clone(), history_ids, solver) {
        Ok(frame) => {
            solver.commit_transaction();
            exits.push(frame);
            Ok(())
        }
        Err(error) => {
            solver.rollback_transaction(tx);
            if !matches!(&error, ExecError::SpeculativeReject { reason, .. } if is_join_rejection(*reason) || matches!(reason, SpeculativeRejectReason::StateEffect))
            {
                return Err(error);
            }
            diagnostics::emit_rejection(
                || serde_json::json!({"stage":"loop_fold_rejected","difference":"loop_fold_rejected"}),
                &error,
                symtab,
                RejectionStage::FinalDelivery,
            );
            charge_fragment_growth(&next, 1)?;
            exits.extend([previous, next]);
            *history_ids = None;
            Ok(())
        }
    }
}

pub(super) fn loop_exit_guard<B: BV>(exits: &[LocalFrame<B>]) -> smtlib::Exp<Sym> {
    let mut guards = exits.iter().map(|frame| {
        frame.local_state.speculative_access.as_ref().unwrap().guard.clone().expect("退出片段必须保存原守卫")
    });
    let first = guards.next().expect("退出合集不能为空");
    guards.fold(first, |left, right| smtlib::Exp::Or(Box::new(left), Box::new(right)))
}

fn is_join_rejection(reason: SpeculativeRejectReason) -> bool {
    matches!(
        reason,
        SpeculativeRejectReason::IncompatibleState
            | SpeculativeRejectReason::UnionPayload
            | SpeculativeRejectReason::RegisterSequence
            | SpeculativeRejectReason::RelaxedRegister
            | SpeculativeRejectReason::LoopHistoryMismatch
            // 到达汇合点的独立组仍保留各自的控制流计数和 PC。
            | SpeculativeRejectReason::DepthMismatch
            | SpeculativeRejectReason::SamplingState
    )
}

/// 所有区域内片段拆分共用同一个配额；缺省不设上限。
pub(super) fn charge_fragment_growth<B: BV>(frame: &LocalFrame<B>, additional: usize) -> Result<(), ExecError> {
    if let Some(remaining) =
        frame.region_execution.as_ref().and_then(|execution| execution.additional_fragments.as_ref())
    {
        if remaining.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |left| left.checked_sub(additional)).is_err() {
            return Err(reject(frame, SpeculativeRejectReason::FragmentLimit));
        }
    }
    Ok(())
}

/// 所有成员先形成纯计划，再发布已批准的汇合。
#[allow(clippy::too_many_arguments)]
pub(super) fn finish_arrivals<'ir, B: BV>(
    record_id: usize,
    condition: Sym,
    region: &Region,
    consumer: bool,
    project_groups: bool,
    base: &LocalFrame<'ir, B>,
    arms: [Vec<LocalFrame<'ir, B>>; 2],
    frame: &mut LocalFrame<'ir, B>,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<RegionResult, ExecError> {
    assert!(
        arms.iter()
            .flatten()
            .all(|arm| arm.region_execution.as_ref().is_none_or(|execution| execution.pending_branch.is_none())),
        "挂起分叉必须由有环组织者消费后再规划汇合"
    );
    let count = arms.iter().map(Vec::len).sum::<usize>();
    if crate::config::RegionOptions::current().progress && diagnostics::enabled() {
        super::stats::merge_timing::live_sample(
            base.function_name,
            region.branch_pc,
            &shared.symtab,
            "finish_arrivals",
        );
    }
    let keep_separate = consumer || base.region_execution.as_ref().unwrap().mode == crate::config::MergeMode::Adaptive;
    let arrivals = arms
        .into_iter()
        .enumerate()
        .flat_map(|(side, arm)| {
            arm.into_iter().enumerate().map(move |(index, frame)| join_groups::Arrival { source: (side, index), frame })
        })
        .collect();
    let plan =
        join_groups::JoinPlan::prepare(arrivals, condition, keep_separate, base, region, state, shared, solver, info)?;
    if let Some(groups) = plan.separate_groups() {
        charge_fragment_growth(base, groups - 1)?;
    }
    match plan.construct(base, region, state, shared, solver, info)? {
        join_groups::Joined::Complete { arms, pair } => {
            finish_prepared_region(record_id, condition, region, base, arms, frame, state, shared, solver, info, pair)
        }
        join_groups::Joined::Groups { frames: groups, reason } => {
            let error = reject(base, reason);
            diagnostics::emit_rejection(
                || serde_json::json!({"stage":"local_join_rejected","difference":"local_join_rejected"}),
                &error,
                &shared.symtab,
                RejectionStage::FinalDelivery,
            );
            let merged_groups = groups.len() < count;
            shared.execution_stats.merge_rejected(frame.function_name, region.branch_pc, &error);
            state.speculation_stats.record_reject(reason);
            let mut separate = Vec::with_capacity(groups.len());
            for (mut fragment, combined) in groups {
                if project_groups && !combined {
                    record_projected_arrival(&mut fragment, base, region, solver, info);
                }
                fragment.region_execution = frame.region_execution.clone();
                fragment.speculation_mode = frame.speculation_mode;
                separate.push(fragment);
            }
            assert!(frame.region_arrivals.is_empty());
            frame.region_arrivals = separate;
            Ok(RegionResult::Separate { reason, merged_groups })
        }
    }
}

/// 单片段也需要一条出口记录承载条件内存读取。
pub(super) fn record_projected_arrival<B: BV>(
    fragment: &mut LocalFrame<B>,
    base: &LocalFrame<B>,
    region: &Region,
    solver: &mut Solver<B>,
    info: SourceLoc,
) {
    let guard = fragment.local_state.speculative_access.as_ref().unwrap().guard.as_ref().unwrap();
    let selector = solver.define_const(guard.clone(), info);
    let id = super::region_merge::next_region_record();
    let prefix = base.region_merge_records.len();
    attach_child_records(fragment, prefix, id, "then");
    record_single_arrival(fragment, base, region, id, selector, info, RegionRecordOutcome::Projected);
    fragment.region_merge_records.mark_closed(prefix);
    cost::make_mut(&mut fragment.local_state).speculative_access.as_mut().unwrap().guard =
        Some(smtlib::Exp::Var(selector));
}

fn attach_child_records<B: BV>(arm: &mut LocalFrame<B>, start: usize, parent: usize, side: &'static str) {
    arm.region_merge_records.attach_roots(start, parent, side);
}

fn record_single_arrival<B: BV>(
    arm: &mut LocalFrame<B>,
    base: &LocalFrame<B>,
    region: &Region,
    record_id: usize,
    condition: Sym,
    info: SourceLoc,
    outcome: RegionRecordOutcome,
) {
    let access = arm.local_state.speculative_access.as_ref().unwrap();
    let single_arm_reads: Vec<_> = access
        .reads
        .iter()
        .zip(&access.read_guards)
        .skip(base.local_state.speculative_access.as_ref().unwrap().reads.len())
        .map(|((register, accessor, value), guard)| GuardedRegisterRead {
            register: *register,
            accessor: accessor.clone(),
            value: value.clone(),
            guard: guard.clone(),
        })
        .collect();
    arm.region_merge_records.push(RegionMergeRecord {
        record_id,
        parent_record: None,
        arm: "root",
        function: base.function_name,
        branch_pc: region.branch_pc,
        join: region.join,
        condition,
        source_loc: info,
        depth: base.region_execution.as_ref().unwrap().depth,
        outcome,
        value_symbols: HashSet::from([condition]).into(),
        input_symbols: HashSet::new().into(),
        single_arm_reads: single_arm_reads.into(),
        memory_reads: Vec::new().into(),
    });
}

#[allow(clippy::too_many_arguments)]
pub(super) fn finish_region<'ir, B: BV>(
    record_id: usize,
    condition: Sym,
    region: &Region,
    base: &LocalFrame<'ir, B>,
    arms: Vec<Option<LocalFrame<'ir, B>>>,
    frame: &mut LocalFrame<'ir, B>,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<RegionResult, ExecError> {
    finish_prepared_region(record_id, condition, region, base, arms, frame, state, shared, solver, info, None)
}

pub(in crate::executor) struct PreparedPair<'ir, B> {
    state: PreparedState<'ir, B>,
    operations: Vec<join_terms::Operation<B>>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn finish_prepared_region<'ir, B: BV>(
    record_id: usize,
    condition: Sym,
    region: &Region,
    base: &LocalFrame<'ir, B>,
    mut arms: Vec<Option<LocalFrame<'ir, B>>>,
    frame: &mut LocalFrame<'ir, B>,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
    prepared: Option<PreparedPair<'ir, B>>,
) -> Result<RegionResult, ExecError> {
    let cost_scope = cost::Scope::enter(cost::Category::StateMerge);
    let _ = &cost_scope;
    let depth = base.region_execution.as_ref().unwrap().depth;
    let prefix = frame.region_merge_records.len();
    // 只修改本次推演产生的根记录。历史前缀和已连接的后代保持原上下文。
    for (index, arm) in arms.iter_mut().enumerate() {
        if let Some(arm) = arm {
            let side = if index == 0 { "then" } else { "else" };
            attach_child_records(arm, prefix, record_id, side);
        }
    }
    let right = arms.pop().unwrap();
    let left = arms.pop().unwrap();
    let sources = [left.as_ref().and_then(|arm| arm.region_arm), right.as_ref().and_then(|arm| arm.region_arm)];
    let mut merged = match (left, right) {
        (None, None) => {
            frame.region_merge_records.push(RegionMergeRecord {
                record_id,
                parent_record: None,
                arm: "root",
                function: frame.function_name,
                branch_pc: region.branch_pc,
                join: region.join,
                condition,
                source_loc: info,
                depth,
                outcome: RegionRecordOutcome::Dead,
                value_symbols: HashSet::from([condition]).into(),
                input_symbols: HashSet::new().into(),
                single_arm_reads: Vec::new().into(),
                memory_reads: Vec::new().into(),
            });
            frame.region_merge_records.mark_closed(prefix);
            return Ok(RegionResult::Dead);
        }
        (Some(mut arm), None) | (None, Some(mut arm)) => {
            record_single_arrival(&mut arm, base, region, record_id, condition, info, RegionRecordOutcome::Merged);
            arm
        }
        (Some(left), Some(right)) => {
            let start = prepared
                .as_ref()
                .and_then(|pair| {
                    pair.operations
                        .iter()
                        .filter_map(|op| match op {
                            join_terms::Operation::Define(sym, ..) => Some(sym.as_u32()),
                            _ => None,
                        })
                        .min()
                })
                .unwrap_or_else(|| solver.next_join_symbol());
            let facts = [left.arrival_facts.clone(), right.arrival_facts.clone()];
            let merged = match prepared {
                Some(prepared) => {
                    join_terms::emit(prepared.operations, solver);
                    assemble_state(prepared.state, record_id, condition, base, left, right, region, info)
                }
                None => merge_states(record_id, condition, base, left, right, region, state, shared, solver, info)
                    .inspect_err(|error| {
                        diagnostics::note_failure_phase(diagnostics::FailurePhase::StateMerge, error)
                    })?,
            };
            solver.install_arrival_choices(start, facts[0].as_deref(), facts[1].as_deref());
            merged
        }
    };
    let mut symbols = HashSet::with_hasher(ahash::RandomState::new());
    symbols.insert(condition);
    for (bindings, original) in [(merged.vars(), frame.vars()), (merged.lets(), frame.lets())] {
        if std::ptr::eq(bindings, original) {
            continue;
        }
        for (name, value) in bindings {
            if let UVal::Init(value) = value {
                if !matches!(original.get(name), Some(UVal::Init(old)) if value == old) {
                    value.collect_symbolic_variables(&mut symbols);
                }
            }
        }
    }
    let access = merged.local_state.speculative_access.as_ref().unwrap();
    for reg in &access.writes.modified_regs {
        if let Some(value) = merged.local_state.regs.get_last_if_initialized(*reg) {
            value.collect_symbolic_variables(&mut symbols);
        }
    }
    let record = merged.region_merge_records.last_mut().expect("成功合并必须有记录");
    Arc::make_mut(&mut record.value_symbols).extend(symbols);
    cost::make_mut(&mut merged.local_state).speculative_access.as_mut().unwrap().guard =
        frame.local_state.speculative_access.as_ref().and_then(|access| access.guard.clone());
    merged.region_execution = frame.region_execution.clone();
    merged.region_arm = frame.region_arm;
    merged.speculation_mode = frame.speculation_mode;
    if merged.region_execution.is_none() {
        publish_register_writes(&mut merged, shared, solver);
    }
    if let Some(owner) = merged.region_arm {
        solver.join_logical_arm(owner, sources.into_iter().flatten());
    }
    solver.add_event(Event::Fork(0, condition, 0, info));
    solver.add_event(Event::Merge(0, 2, info));
    merged.region_merge_records.mark_closed(prefix);
    *frame = merged;
    Ok(RegionResult::Merged)
}

/// 读取已条件缓冲；离开根区域时补发所选汇合组的最终寄存器写入。
pub(super) fn publish_register_writes<B: BV>(
    frame: &mut LocalFrame<B>,
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
) {
    let access = cost::make_mut(&mut frame.local_state).speculative_access.take().unwrap();
    if let Some(ordered) = access.ordered_writes {
        if let OrderedWrites::AtExit(writes) = ordered {
            let last: HashMap<_, _> = writes.iter().enumerate().map(|(index, (reg, _, _))| (*reg, index)).collect();
            for (index, (reg, accessor, value)) in writes.into_iter().enumerate() {
                let value = if last[&reg] == index {
                    // 复用终态位向量的读写投影。此前的写各自保留原值。
                    frame.regs_mut().prepare_write_event(reg, solver, SourceLoc::unknown());
                    frame.regs().get_last_if_initialized(reg).unwrap().clone()
                } else {
                    value
                };
                solver.add_ordered_region_register_write(Event::WriteReg(reg, accessor, value));
            }
        }
        return;
    }
    for reg in access.writes.register_write_order {
        if !shared.untraced_registers.contains(&reg) {
            frame.regs_mut().prepare_write_event(reg, solver, SourceLoc::unknown());
            let value = frame.regs().get_last_if_initialized(reg).unwrap().clone();
            solver.add_event(Event::WriteReg(reg, Vec::new(), value));
        }
    }
}

/// 配置注入的具体枚举可能从未经过 IR 常量读取；登记必须进入当前合并事务的事件迹。
fn register_value_enums<B: BV>(value: &Val<B>, types: &IRTypeInfo, solver: &mut dyn MergeTerms<B>) {
    match value {
        Val::OverlayVector(vector) => {
            for value in vector.base.iter().chain(vector.writes.iter().map(|write| &write.value)) {
                register_value_enums(value, types, solver);
            }
        }
        Val::Enum(member) => {
            let name = member.enum_id.to_name();
            solver.get_enum(name, types.enums[&name].len());
        }
        Val::Struct(fields) | Val::SymbolicCtor(_, fields) => {
            for value in fields.values() {
                register_value_enums(value, types, solver);
            }
        }
        Val::Ctor(_, value) => register_value_enums(value, types, solver),
        Val::Vector(values) | Val::List(values) => {
            for value in values {
                register_value_enums(value, types, solver);
            }
        }
        _ => (),
    }
}

#[allow(clippy::too_many_arguments)]
fn diagnose_slot<B: BV>(
    base: &LocalFrame<B>,
    region: &Region,
    space: &str,
    name: Name,
    raw_a: diagnostics::RawValue<B>,
    raw_b: diagnostics::RawValue<B>,
    a: Option<&Val<B>>,
    b: Option<&Val<B>>,
    failure: Option<diagnostics::Failure>,
    error: Option<&ExecError>,
    shared: &SharedState<B>,
    solver: &dyn MergeTerms<B>,
) {
    use serde_json::json;
    let original = match space {
        "vars" => base.vars().get(&name),
        "lets" => base.lets().get(&name),
        _ => None,
    };
    let ty = if space == "registers" {
        shared.registers.get(&name)
    } else {
        [diagnostics::RawValue::from_uval(original), raw_a, raw_b]
            .into_iter()
            .find_map(|value| value.ty())
            .or_else(|| {
                base.instrs.iter().find_map(|instr| match instr {
                    Instr::Decl(id, ty, _) | Instr::Init(id, ty, _, _) if *id == name => Some(ty),
                    _ => None,
                })
            })
            .or_else(|| {
                shared
                    .functions
                    .get(&base.function_name)
                    .and_then(|(args, _, _)| args.iter().find_map(|(id, ty)| (*id == name).then_some(*ty)))
            })
    };
    let left = diagnostics::describe_raw(raw_a, solver, &shared.symtab);
    let right = diagnostics::describe_raw(raw_b, solver, &shared.symtab);
    let leaf = failure.as_ref().map(|failure| failure.json(&shared.symtab));
    let difference = if raw_a.is_missing() || raw_b.is_missing() {
        "missing_arm"
    } else if left["raw"] != right["raw"] {
        "init_mismatch"
    } else {
        failure.as_ref().map_or("unsupported_value", |failure| failure.difference)
    };
    diagnostics::emit(json!({"stage":"merge_states",
        "at":{"function":diagnostics::name_string(base.function_name,&shared.symtab),"pc":base.pc,
            "location":base.instrs.get(base.pc).and_then(stats::instr_source_loc)},
        "slot":{"space":space,"name":diagnostics::name_string(name,&shared.symtab),
            "decl_type":ty.map(|ty|diagnostics::type_string(ty,&shared.symtab)),
            "base_present":if space=="registers" {shared.registers.contains_key(&name)} else {original.is_some()},
            "drop_eligible":space=="vars" && region.local_variables.contains(&name) && original.is_none()},
        "path":leaf.as_ref().map(|leaf|&leaf["path"]),"left":left,"right":right,
        "after_init":{"left":diagnostics::describe_value(a,solver,&shared.symtab),"right":diagnostics::describe_value(b,solver,&shared.symtab)},
        "failure":leaf,"difference":difference,
        "error":error.map(diagnostics::describe_error),
        "reason":if matches!(error,Some(ExecError::IncompatibleUnionPayload)) {SpeculativeRejectReason::UnionPayload} else {SpeculativeRejectReason::IncompatibleState}
    }));
}

struct PreparedState<'ir, B> {
    frame: LocalFrame<'ir, B>,
    single_arm_reads: Vec<GuardedRegisterRead<B>>,
}

#[allow(clippy::too_many_arguments)]
fn merge_states<'ir, B: BV>(
    record_id: usize,
    condition: Sym,
    base: &LocalFrame<'ir, B>,
    left: LocalFrame<'ir, B>,
    right: LocalFrame<'ir, B>,
    region: &Region,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<LocalFrame<'ir, B>, ExecError> {
    let prepared = prepare_state(condition, base, &left, &right, region, state, shared, solver, info)?;
    Ok(assemble_state(prepared, record_id, condition, base, left, right, region, info))
}

/// 下一条完整赋值直接覆盖局部字符串。保留两个旧值供帧的可见消费者读取。
fn overwrites_string<B>(region: &Region, frame: &LocalFrame<B>, slot: Name) -> bool {
    region.join == RegionPoint::Instruction(frame.pc)
        && matches!(frame.instrs.get(frame.pc), Some(Instr::Copy(Loc::Id(dst), Exp::String(_), _)) if *dst == slot)
}

#[allow(clippy::too_many_arguments)]
fn prepare_state<'ir, B: BV>(
    condition: Sym,
    base: &LocalFrame<'ir, B>,
    left: &LocalFrame<'ir, B>,
    right: &LocalFrame<'ir, B>,
    region: &Region,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<PreparedState<'ir, B>, ExecError> {
    let cost_scope = cost::Scope::enter(cost::Category::StateMerge);
    let _ = &cost_scope;
    use super::stats::merge_scan::Kind;
    shared.execution_stats.record_merge_scan(Kind::JoinStateTrials, 0);
    let incompatible = || reject(base, SpeculativeRejectReason::IncompatibleState);
    let entry_depth = base.region_execution.as_ref().unwrap().entry_depth;
    let at_end = |frame: &LocalFrame<B>| matches!(frame.instrs.get(frame.pc), Some(Instr::End));
    let at_join = |frame: &LocalFrame<B>| {
        frame.function_name == base.function_name
            && frame.backtrace.len() == entry_depth
            && match region.join {
                RegionPoint::Instruction(pc) => frame.pc == pc,
                RegionPoint::FunctionExit => at_end(frame),
            }
    };
    let pending_matches = |other: &LocalFrame<B>| match (&base.pending_loop_split, &other.pending_loop_split) {
        (None, None) => true,
        (Some(a), Some(b)) => a.compatible(b),
        _ => false,
    };
    if !pending_matches(left)
        || !pending_matches(right)
        || !at_join(left)
        || !at_join(right)
        || !std::ptr::eq(left.instrs, right.instrs)
        || !match (&left.stack_call, &right.stack_call) {
            (None, None) => true,
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    {
        return Err(incompatible());
    }
    // 捕获延续可以交付仍在传播的异常。它的构造子、载荷和来源保持在独立状态里。
    if base.region_execution.as_ref().is_some_and(|execution| execution.catch_return.is_some())
        && (left.get_exception().is_some() || right.get_exception().is_some())
    {
        return Err(incompatible());
    }
    if left.memory().has_opaque_read_callback(left.local_state.speculative_access.as_ref().unwrap().ordered_events)
        && region_merge::continuation_contains(left, shared, |instruction| {
            matches!(instruction, Instr::PrimopVariadic(_, f, _, _)
                if primop::variadic_effect(*f) == Some(primop::Effect::ReadsMemory))
        })
    {
        return Err(incompatible());
    }
    if !state.interrupts.is_empty()
        && region_merge::continuation_contains(left, shared, |instruction| {
            region_merge::ordinary_effect::is_interrupt(instruction, state, shared)
        })
    {
        return Err(incompatible());
    }
    if base.region_execution.as_ref().unwrap().depth == 1 {
        // 普通悲观断言按整条路径判定。汇合不得把一条成功成员扩大到失败域。
        for instruction in &left.instrs[left.pc..] {
            match instruction {
                Instr::PrimopBinary(_, f, condition, _, _)
                    if std::ptr::fn_addr_eq(*f, primop::pessimistic_assert::<B> as primop::Binary<B>)
                        && !matches!(condition, Exp::Bool(true)) =>
                {
                    return Err(incompatible());
                }
                Instr::Jump(..)
                | Instr::Goto(..)
                | Instr::Call(..)
                | Instr::End
                | Instr::Arbitrary
                | Instr::Exit(..) => {
                    break;
                }
                _ => (),
            }
        }
    }
    let mut merged = base.clone();
    if left.local_state.cycles != right.local_state.cycles {
        let left = left.local_state.cycles.as_ref().unwrap_or(&Val::I128(0));
        let right = right.local_state.cycles.as_ref().unwrap_or(&Val::I128(0));
        cost::make_mut(&mut merged.local_state).cycles = Some(build_join_ite(condition, left, right, solver, info)?);
    } else if merged.local_state.cycles != left.local_state.cycles {
        cost::make_mut(&mut merged.local_state).cycles = left.local_state.cycles.clone();
    }
    let (left_ram, right_ram) = (left.memory.ram_version(), right.memory.ram_version());
    match (left_ram, right_ram) {
        (Some(a), Some(b)) if a == b => {
            // 两臂已选到同一个当前版本时，直接继承其内存快照。
            merged.memory = left.memory.clone();
        }
        (Some(a), Some(b)) => {
            use smtlib::Exp::{Ite, Var};
            let version =
                solver.define_join(Ite(Box::new(Var(condition)), Box::new(Var(a)), Box::new(Var(b))), false, info);
            merged.memory_mut().set_ram_version(version);
        }
        (None, None) if Arc::ptr_eq(&left.memory, &right.memory) => merged.memory = left.memory.clone(),
        (None, None) => (),
        _ => panic!("同一分支区域的内存回调必须具有相同的版本契约"),
    }
    let lhs = left.local_state.speculative_access.as_ref().unwrap();
    let rhs = right.local_state.speculative_access.as_ref().unwrap();
    let limits = state.execution_limits.as_ref();
    let mut policy_mismatch = None;
    if let Some(limits) = limits {
        // 即使计数相同，合并值仍可能在消费者处引入额外分叉。
        if limits.tracks_policy_forks() && !Arc::ptr_eq(&left.execution_limit_state, &right.execution_limit_state) {
            policy_mismatch = Some(SpeculativeRejectReason::SamplingState);
        } else if limits.max_path_depth.is_some()
            && left.execution_limit_state.control_flow_steps() != right.execution_limit_state.control_flow_steps()
        {
            policy_mismatch = Some(SpeculativeRejectReason::DepthMismatch);
        } else if limits.max_backjumps_per_loop.is_some()
            && left.execution_limit_state.loop_counts != right.execution_limit_state.loop_counts
        {
            policy_mismatch = Some(SpeculativeRejectReason::LoopHistoryMismatch);
        }
    }
    if let Some((reg, _)) = state.pc_limit {
        if lhs.writes.modified_regs.contains(&reg) || rhs.writes.modified_regs.contains(&reg) {
            return Err(reject(base, SpeculativeRejectReason::SamplingState));
        }
    }
    merged.execution_limit_state =
        if left.execution_limit_state.control_flow_steps() >= right.execution_limit_state.control_flow_steps() {
            left.execution_limit_state.clone()
        } else {
            right.execution_limit_state.clone()
        };
    let poison_limits = state.execution_limits.as_ref().filter(|limits| limits.merge_poison_slots);
    let same_value = |a: Option<&UVal<'ir, B>>, b: Option<&UVal<'ir, B>>| match (a, b) {
        (Some(UVal::Init(a)), Some(UVal::Init(b))) => a == b,
        (Some(UVal::Uninit(a)), Some(UVal::Uninit(b))) => std::ptr::eq(*a, *b),
        _ => false,
    };
    // 被调函数的 End 只读取返回槽，返回时从调用栈恢复调用者的绑定。
    // 顶层 End 会把完整帧交给收集器，仍保留收集器可读的槽位。
    let both_at_end = at_end(left) && at_end(right);
    let drop_callee_locals = both_at_end && left.stack_call.is_some();
    let split_loop_exit = match region.join {
        RegionPoint::Instruction(pc)
            if region.has_back_edge
                && left.stack_call.is_some()
                && base.region_execution.as_ref().unwrap().local_control_slice.is_some()
                && base.loop_control_sites.as_ref().is_some_and(|sites| {
                    sites.iter().any(|site| site.region.as_deref().is_some_and(|owner| std::ptr::eq(owner, region)))
                }) =>
        {
            Some(pc)
        }
        _ => None,
    };
    if drop_callee_locals {
        merged.vars_mut().retain(|name, _| *name == RETURN);
    }
    // 活跃的区域局部槽位必须两臂存在。出口只比较仍可读取的槽位。
    for lets in [false, true] {
        let poison_limits = poison_limits.filter(|_| !lets);
        let a = if lets { left.lets() } else { left.vars() };
        let b = if lets { right.lets() } else { right.vars() };
        let original = if lets { base.lets() } else { base.vars() };
        // 复制后的 let 表只有在发生写入时才分离。
        if lets && std::ptr::eq(a, original) && std::ptr::eq(b, original) {
            continue;
        }
        let names: std::collections::BTreeSet<_> = {
            let mut scan = shared.execution_stats.measure_merge_scan(Kind::JoinLocalNames);
            if !lets && drop_callee_locals {
                scan.items = 1;
                [RETURN].into_iter().filter(|name| a.contains_key(name) || b.contains_key(name)).collect()
            } else {
                scan.items = a.len() + b.len();
                a.keys().chain(b.keys()).copied().collect()
            }
        };
        #[cfg(test)]
        MERGE_SLOT_VISITS.set(MERGE_SLOT_VISITS.get() + names.len());
        for name in names {
            let (left_slot, right_slot, base_slot) = (a.get(&name), b.get(&name), original.get(&name));
            // 路径选边使已有候选槽具体化时，仍保留顶层出口可见的同一槽。
            if !lets
                && name != RETURN
                && both_at_end
                && !matches!(base_slot, Some(UVal::Init(Val::Guarded(..))))
                && matches!(
                    (left_slot, right_slot),
                    (Some(UVal::Init(Val::I64(_))), _) | (_, Some(UVal::Init(Val::I64(_))))
                )
            {
                if base_slot.is_some() {
                    merged.vars_mut().remove(&name);
                }
                continue;
            }
            if !lets && region.local_variables.contains(&name) && base_slot.is_none() {
                continue;
            }
            if same_value(left_slot, right_slot) {
                if !same_value(left_slot, base_slot) {
                    let bindings = if lets { merged.lets_mut() } else { merged.vars_mut() };
                    bindings.insert(name, left_slot.unwrap().clone());
                }
                continue;
            }
            // 拆片恢复的循环控制槽可能在入口已存在。退出后，只有续点仍会使用的槽须合并。
            if !lets
                && name != RETURN
                && split_loop_exit.is_some_and(|pc| {
                    shared.function_regions.lock().unwrap()[&(base.function_name, true)].slot_unused_at(pc, name)
                })
            {
                merged.vars_mut().remove(&name);
                continue;
            }
            let reads_guarded = |payload: Option<(&[crate::ir::regions::SlotProjection], Name)>| {
                poison_limits.is_some_and(|limits| {
                    let cache = shared.function_regions.lock().unwrap();
                    cache[&(base.function_name, limits.region_loop_analysis)].slot_reads_guarded(
                        region.join,
                        name,
                        payload,
                    )
                })
            };
            if let Some(ty) = poison_slots::dead_uninit_union(left_slot, right_slot, || reads_guarded(None)) {
                // 覆盖赋值仍需要旧槽存在。先保留槽位，避免为不可读的载荷创建新标签和字段。
                merged.vars_mut().insert(name, UVal::Uninit(ty));
                continue;
            }
            let (mut va, mut vb) = (left_slot.map(Cow::Borrowed), right_slot.map(Cow::Borrowed));
            let ty = match (base_slot, left_slot, right_slot) {
                (Some(UVal::Uninit(ty)), _, _) => Some(*ty),
                (_, Some(UVal::Uninit(ty)), _) | (_, _, Some(UVal::Uninit(ty))) => Some(*ty),
                _ => None,
            };
            let initial = ty
                .filter(|_| matches!(left_slot, Some(UVal::Uninit(_))) || matches!(right_slot, Some(UVal::Uninit(_))))
                .map(|ty| symbolic_terms(ty, shared.typedefs(), solver, info))
                .transpose()?;
            if poison_limits.is_some() {
                let dead_uninit = poison_slots::prepare_local(
                    &mut va,
                    &mut vb,
                    matches!(initial, Some(Val::Poison)),
                    condition,
                    solver,
                    reads_guarded,
                );
                if let Some(ty) = dead_uninit {
                    // 普通赋值需要原槽位，保留其类型和存在性，只跳过旧内容的合并。
                    merged.vars_mut().insert(name, UVal::Uninit(ty));
                    continue;
                }
            }
            if let Some(initial) = initial {
                if matches!(left_slot, Some(UVal::Uninit(_))) {
                    va = Some(Cow::Owned(UVal::Init(initial.clone())));
                }
                if matches!(right_slot, Some(UVal::Uninit(_))) {
                    vb = Some(Cow::Owned(UVal::Init(initial)));
                }
            }
            let (Some(UVal::Init(a)), Some(UVal::Init(b))) = (va.as_deref(), vb.as_deref()) else {
                if diagnostics::enabled() {
                    diagnose_slot(
                        base,
                        region,
                        if lets { "lets" } else { "vars" },
                        name,
                        diagnostics::RawValue::from_uval(a.get(&name)),
                        diagnostics::RawValue::from_uval(b.get(&name)),
                        None,
                        None,
                        None,
                        None,
                        shared,
                        solver,
                    );
                }
                return Err(incompatible());
            };
            register_value_enums(a, &shared.type_info, solver);
            register_value_enums(b, &shared.type_info, solver);
            // 帧内普通Sail整数已固定为128位表示，可沿用通用ITE承载计数数据。
            // 机器整数、寄存器及复合载荷仍走严格合并，保持长度／位宽与载荷边界。
            let mut value_trace = diagnostics::enabled().then(diagnostics::ValueTrace::start);
            let value = match (a, b) {
                _ if lets
                    && name == THROW_LOCATION
                    && base.region_execution.as_ref().is_some_and(|execution| execution.catch_return.is_some()) =>
                {
                    // 捕获后位置不活跃，但仍保留普通臂尚未初始化的位置。
                    let guard = solver.define_join(smtlib::Exp::Var(condition), false, info);
                    Ok(Val::Guarded(guard, Box::new((a.clone(), b.clone()))))
                }
                _ if !lets && name != RETURN && (a.carries_register_reference() || b.carries_register_reference())
                    && limits.is_some_and(|limits| !limits.ordered_events &&
                        matches!(region.join, RegionPoint::Instruction(pc) if
                            shared.function_regions.lock().unwrap().get(&(base.function_name, limits.region_loop_analysis))
                                .is_some_and(|regions| regions.reference_unused(pc, name)))) =>
                {
                    // 后续 IR 不再读取该槽。收集器仍可按输入守卫查看原引用或完整的构造子。
                    let guard = solver.define_join(smtlib::Exp::Var(condition), false, info);
                    Ok(Val::Guarded(guard, Box::new((a.clone(), b.clone()))))
                }
                (Val::String(_), Val::String(_)) if !lets && overwrites_string(region, left, name) => {
                    merge_val_mode::<B, true>(condition, a, b, solver, info)
                }
                (Val::I128(_), Val::I128(_)) => build_join_ite(condition, a, b, solver, info),
                _ if state.execution_limits.as_ref().is_some_and(|limits| limits.merge_concrete_values) => {
                    merge_val_mode::<B, true>(condition, a, b, solver, info)
                }
                _ => merge_val_mode::<B, false>(condition, a, b, solver, info),
            }
            .map_err(|error| {
                if diagnostics::enabled() && !matches!(error, ExecError::Smt(_) | ExecError::Timeout) {
                    diagnose_slot(
                        base,
                        region,
                        if lets { "lets" } else { "vars" },
                        name,
                        diagnostics::RawValue::from_uval(if lets { left.lets() } else { left.vars() }.get(&name)),
                        diagnostics::RawValue::from_uval(if lets { right.lets() } else { right.vars() }.get(&name)),
                        Some(a),
                        Some(b),
                        value_trace.take().and_then(diagnostics::ValueTrace::finish),
                        Some(&error),
                        shared,
                        solver,
                    );
                }
                match error {
                    ExecError::Smt(_) | ExecError::Timeout => error,
                    ExecError::IncompatibleUnionPayload => reject(base, SpeculativeRejectReason::UnionPayload),
                    _ => incompatible(),
                }
            })?;
            if lets {
                merged.lets_mut().insert(name, UVal::Init(value));
            } else {
                merged.vars_mut().insert(name, UVal::Init(value));
            }
        }
    }
    let registers: HashSet<_> = lhs.writes.modified_regs.union(&rhs.writes.modified_regs).copied().collect();
    let mut retained_initials = Vec::new();
    let read_or_written: std::collections::BTreeSet<_> =
        lhs.writes.read_regs.union(&rhs.writes.read_regs).chain(registers.iter()).collect();
    for &reg in &read_or_written {
        if lhs.ordered_events && (base.regs().is_relaxed(*reg) || base.regs().has_old_writes(*reg)) {
            return Err(reject(base, SpeculativeRejectReason::RelaxedRegister));
        }
        let a = left.regs().get_last_if_initialized(*reg);
        let b = right.regs().get_last_if_initialized(*reg);
        if base.regs().is_relaxed(*reg) {
            if a.is_none() || b.is_none() {
                let value = merged.regs_mut().merge_initial(*reg, shared, solver, info)?;
                solver.assume_reg(*reg, value.clone());
                retained_initials.push((*reg, value));
            }
            merged.regs_mut().merge_relaxed(*reg, condition, left.regs(), right.regs(), solver, info).map_err(
                |error| match error {
                    ExecError::Smt(_) | ExecError::Timeout => error,
                    ExecError::IncompatibleUnionPayload => reject(base, SpeculativeRejectReason::UnionPayload),
                    _ => incompatible(),
                },
            )?;
            continue;
        }
        if !registers.contains(reg) {
            let value = a.or(b).expect("已读取寄存器必须初始化");
            // 已初始化的入口值在两臂都未被写入；臂内选边只在本臂守卫下有效。
            if base.regs().get_last_if_initialized(*reg).is_none() {
                merged.regs_mut().assign(*reg, value.clone(), shared);
            }
            continue;
        }
        let value = {
            let initial = if a.is_none() || b.is_none() {
                let value = merged.regs_mut().merge_initial(*reg, shared, solver, info)?;
                // 未写臂保留的初值也是后态依赖；发布初态元数据，不伪造架构读取。
                solver.assume_reg(*reg, value.clone());
                retained_initials.push((*reg, value.clone()));
                Some(value)
            } else {
                None
            };
            let a = a.or(initial.as_ref()).unwrap();
            let b = b.or(initial.as_ref()).unwrap();
            register_value_enums(a, &shared.type_info, solver);
            register_value_enums(b, &shared.type_info, solver);
            let mut value_trace = diagnostics::enabled().then(diagnostics::ValueTrace::start);
            let merge = if region.has_back_edge && matches!((a, b), (Val::I128(_), Val::I128(_))) && a != b {
                build_join_ite
            } else if state.execution_limits.as_ref().is_some_and(|limits| limits.merge_concrete_values)
                && (matches!(a, Val::MixedBits(_)) || matches!(b, Val::MixedBits(_)))
            {
                merge_val_mode::<B, true>
            } else {
                merge_val_mode::<B, false>
            };
            merge(condition, a, b, solver, info).map_err(|error| {
                if diagnostics::enabled() && !matches!(error, ExecError::Smt(_) | ExecError::Timeout) {
                    let declared = shared.registers.get(reg).expect("诊断寄存器必须有声明");
                    let raw_a = left
                        .regs()
                        .get_last_if_initialized(*reg)
                        .map_or(diagnostics::RawValue::Uninit(declared), diagnostics::RawValue::Init);
                    let raw_b = right
                        .regs()
                        .get_last_if_initialized(*reg)
                        .map_or(diagnostics::RawValue::Uninit(declared), diagnostics::RawValue::Init);
                    diagnose_slot(
                        base,
                        region,
                        "registers",
                        *reg,
                        raw_a,
                        raw_b,
                        Some(a),
                        Some(b),
                        value_trace.take().and_then(diagnostics::ValueTrace::finish),
                        Some(&error),
                        shared,
                        solver,
                    );
                }
                match error {
                    ExecError::Smt(_) | ExecError::Timeout => error,
                    ExecError::IncompatibleUnionPayload => reject(base, SpeculativeRejectReason::UnionPayload),
                    _ => incompatible(),
                }
            })?
        };
        if value.contains_sym_bits() {
            // 寄存器的后态和读取事件必须保持定长。沿用区域的分离或重放保留两臂。
            return Err(incompatible());
        }
        merged.regs_mut().assign(*reg, value, shared);
    }
    for reg in read_or_written {
        merged.regs_mut().merge_initialization(*reg, condition, left.regs(), right.regs(), solver, info);
    }
    let ordered_writes = match (&lhs.ordered_writes, &rhs.ordered_writes) {
        (None, None) => None,
        (Some(OrderedWrites::Emitted), Some(OrderedWrites::Emitted)) => Some(OrderedWrites::Emitted),
        (Some(OrderedWrites::AtExit(a)), Some(OrderedWrites::AtExit(b))) if a.len() == b.len() => {
            let mut writes = Vec::with_capacity(a.len());
            let reject_order = || reject(base, SpeculativeRejectReason::RegisterSequence);
            for ((reg, path, a), (other_reg, other_path, b)) in a.iter().zip(b) {
                if reg != other_reg || path != other_path {
                    return Err(reject_order());
                }
                register_value_enums(a, &shared.type_info, solver);
                register_value_enums(b, &shared.type_info, solver);
                let value = merge_val_mode::<B, false>(condition, a, b, solver, info).map_err(|error| match error {
                    ExecError::Smt(_) | ExecError::Timeout => error,
                    _ => reject_order(),
                })?;
                if value.contains_sym_bits() {
                    return Err(reject_order());
                }
                writes.push((*reg, path.clone(), value));
            }
            Some(OrderedWrites::AtExit(writes))
        }
        _ => return Err(reject(base, SpeculativeRejectReason::RegisterSequence)),
    };
    let merge_read_footprint = lhs.global_state || !lhs.ordered_events;
    let shared_regs: HashSet<_> = if merge_read_footprint {
        HashSet::new()
    } else {
        lhs.writes.read_regs.intersection(&rhs.writes.read_regs).copied().collect()
    };
    let write_order = if lhs.ordered_events {
        let common = |access: &AccessLog<B>| {
            access
                .reads
                .iter()
                .filter(|(reg, _, _)| shared_regs.contains(reg))
                .map(|(reg, accessor, _)| (*reg, accessor.clone()))
                .collect::<Vec<_>>()
        };
        if !lhs.global_state && common(lhs) != common(rhs) {
            return Err(reject(base, SpeculativeRejectReason::RegisterSequence));
        }
        // 严格模式同时保留两臂的写偏序。
        let mut graph = petgraph::graph::DiGraph::<Name, ()>::new();
        let mut nodes = HashMap::new();
        for order in [&lhs.writes.register_write_order, &rhs.writes.register_write_order] {
            for reg in order {
                nodes.entry(*reg).or_insert_with(|| graph.add_node(*reg));
            }
            for pair in order.windows(2) {
                graph.update_edge(nodes[&pair[0]], nodes[&pair[1]], ());
            }
        }
        petgraph::algo::toposort(&graph, None)
            .map_err(|_| reject(base, SpeculativeRejectReason::RegisterSequence))?
            .into_iter()
            .map(|node| graph[node])
            .collect()
    } else {
        let mut order: Vec<_> = registers.iter().copied().collect();
        order.sort_unstable();
        order
    };
    let mut access = AccessLog {
        writes: lhs.writes.clone(),
        reads: if merge_read_footprint { Vec::new() } else { lhs.reads.clone() },
        read_guards: if merge_read_footprint { Vec::new() } else { lhs.read_guards.clone() },
        guard: base.local_state.speculative_access.as_ref().unwrap().guard.clone(),
        initial_registers: lhs.initial_registers.clone(),
        initial_variables: lhs.initial_variables.clone(),
        initial_lets: lhs.initial_lets.clone(),
        call_scope: lhs.call_scope,
        function: lhs.function,
        pc: lhs.pc,
        location: lhs.location,
        arm: base.region_arm,
        writes_allowed: lhs.writes_allowed,
        global_state: lhs.global_state,
        ordered_events: lhs.ordered_events,
        ordered_writes,
    };
    let local = cost::make_mut(&mut merged.local_state);
    local.pure_definitions.clone_from(&left.local_state.pure_definitions);
    local
        .pure_definitions
        .extend(right.local_state.pure_definitions[base.local_state.pure_definitions.len()..].iter().copied());
    let mut single_arm_reads = Vec::new();
    if merge_read_footprint {
        // 与写入相同，前态读取按两臂首次访问的偏序合并；节点包含完整 accessor。
        let mut graph = petgraph::graph::DiGraph::new();
        let mut nodes = HashMap::new();
        let mut reads = HashMap::new();
        for (side, source) in [lhs, rhs].into_iter().enumerate() {
            let side = 1u8 << side;
            let mut previous = None;
            for ((reg, accessor, value), guard) in source.reads.iter().zip(&source.read_guards) {
                #[cfg(test)]
                {
                    READ_FOOTPRINT_INPUTS.set(READ_FOOTPRINT_INPUTS.get() + 1);
                    READ_FOOTPRINT_VISITS.set(READ_FOOTPRINT_VISITS.get() + 1);
                }
                let key = (*reg, accessor.as_slice());
                if lhs.ordered_events {
                    let node = *nodes.entry(key).or_insert_with(|| graph.add_node(key));
                    if let Some(previous) = previous {
                        graph.update_edge(previous, node, ());
                    }
                    previous = Some(node);
                }
                reads
                    .entry(key)
                    .and_modify(|(_, old_guard, sides): &mut (Val<B>, smtlib::Exp<Sym>, u8)| {
                        *sides |= side;
                        union_read_guard(old_guard, guard, |expr| smtlib::Exp::Var(solver.define_const(expr, info)));
                    })
                    .or_insert_with(|| (value.clone(), guard.clone(), side));
            }
        }
        let order = if lhs.ordered_events {
            petgraph::algo::toposort(&graph, None)
                .map_err(|_| reject(base, SpeculativeRejectReason::RegisterSequence))?
                .into_iter()
                .map(|node| graph[node])
                .collect::<Vec<_>>()
        } else {
            let mut order: Vec<_> = reads.keys().copied().collect();
            order.sort_unstable_by(|(a, p), (b, q)| {
                a.cmp(b).then_with(|| {
                    let name = |accessor: &Accessor| match accessor {
                        Accessor::Field(name) => *name,
                    };
                    p.iter().map(name).cmp(q.iter().map(name))
                })
            });
            order
        };
        access.reads.reserve(order.len());
        access.read_guards.reserve(order.len());
        for (reg, accessor) in order {
            let (value, guard, sides) = reads.remove(&(reg, accessor)).unwrap();
            let accessor = accessor.to_vec();
            if sides != 0b11 {
                single_arm_reads.push(GuardedRegisterRead {
                    register: reg,
                    accessor: accessor.clone(),
                    value: value.clone(),
                    guard: guard.clone(),
                });
            }
            access.reads.push((reg, accessor, value));
            access.read_guards.push(guard);
        }
    } else {
        for source in [lhs, rhs] {
            for ((reg, accessor, value), guard) in source.reads.iter().zip(&source.read_guards) {
                if !shared_regs.contains(reg) {
                    single_arm_reads.push(GuardedRegisterRead {
                        register: *reg,
                        accessor: accessor.clone(),
                        value: value.clone(),
                        guard: guard.clone(),
                    });
                }
            }
        }
        let mut right_common =
            rhs.reads.iter().zip(&rhs.read_guards).filter(|((reg, _, _), _)| shared_regs.contains(reg));
        for ((reg, _, _), guard) in access.reads.iter().zip(&mut access.read_guards) {
            if shared_regs.contains(reg) {
                let (_, right_guard) = right_common.next().expect("共同读取序列必须对齐");
                union_read_guard(guard, right_guard, |expr| smtlib::Exp::Var(solver.define_const(expr, info)));
            }
        }
        for (read, guard) in rhs.reads.iter().zip(&rhs.read_guards) {
            if !shared_regs.contains(&read.0) {
                access.reads.push(read.clone());
                access.read_guards.push(guard.clone());
            }
        }
    }
    access.initial_registers.extend(rhs.initial_registers.clone());
    // 外层另一臂必须复用同一入口初值，不能为嵌套保留状态再次创建自由变量。
    access.initial_registers.extend(retained_initials);
    access.initial_variables.extend(rhs.initial_variables.clone());
    access.initial_lets.extend(rhs.initial_lets.clone());
    access.writes.modified_vars.extend(&rhs.writes.modified_vars);
    access.writes.read_regs.extend(&rhs.writes.read_regs);
    access.writes.modified_regs.extend(&rhs.writes.modified_regs);
    access.writes.register_write_order = write_order;
    local.speculative_access = Some(access);
    merged.pc = left.pc;
    if let Some(reason) = policy_mismatch {
        let limits = limits.unwrap();
        if ![left, right, &merged]
            .into_iter()
            .all(|frame| region_merge::limits_unreachable(frame, solver, shared, limits))
        {
            return Err(reject(base, reason));
        }
    }
    Ok(PreparedState { frame: merged, single_arm_reads })
}

#[allow(clippy::too_many_arguments)]
fn assemble_state<'ir, B: BV>(
    prepared: PreparedState<'ir, B>,
    record_id: usize,
    condition: Sym,
    base: &LocalFrame<'ir, B>,
    left: LocalFrame<'ir, B>,
    right: LocalFrame<'ir, B>,
    region: &Region,
    info: SourceLoc,
) -> LocalFrame<'ir, B> {
    let PreparedState { frame: mut merged, single_arm_reads } = prepared;
    let prefix = base.region_merge_records.len();
    merged.region_merge_records.append_suffix(&left.region_merge_records, prefix);
    merged.region_merge_records.append_suffix(&right.region_merge_records, prefix);
    merged.region_merge_records.push(RegionMergeRecord {
        record_id,
        parent_record: None,
        arm: "root",
        function: base.function_name,
        branch_pc: region.branch_pc,
        join: region.join,
        condition,
        source_loc: info,
        depth: base.region_execution.as_ref().unwrap().depth,
        outcome: RegionRecordOutcome::Merged,
        value_symbols: HashSet::new().into(),
        input_symbols: HashSet::new().into(),
        single_arm_reads: single_arm_reads.into(),
        memory_reads: Vec::new().into(),
    });
    merged
}
