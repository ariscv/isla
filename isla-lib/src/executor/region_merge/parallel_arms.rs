//! A 独占主求解器。领取者只提交从入口重放所得的 B 臂数据。
use super::*;
use crate::executor::arm_cost::{ArmCost, ArmCpu};
use crate::executor::region_arm::{
    self, ArmJob, ArmPath, Delivery, ErrorLeaf, JoinCell, QueuedArm, RegionId, RemoteArrival, Scheduler, ThreadSlot,
};
use crate::executor::region_summary::{constraint_binary, constraint_unary};
use crate::smt::{ArmReplay, ArmSuffixEvent, SymRemap};

pub(super) use region_arm::ArmCell;
pub(super) struct Entry<'a, B> {
    pub cost: Option<Arc<ArmCost>>,
    pub remote: Option<(Option<ThreadSlot<'a>>, Checkpoint<B>)>,
}

/// B 只执行能在私有帧和事务中隔离的指令。按实际路径检查，允许被调函数内的循环和递归。
pub(super) fn transferable_instruction<B: BV>(
    frame: &LocalFrame<B>,
    shared: &SharedState<B>,
    variadic_effect: Option<primop::Effect>,
    data_write: bool,
) -> bool {
    use primop::Effect;
    match &frame.instrs[frame.pc] {
        Instr::Decl(..)
        | Instr::Init(..)
        | Instr::Copy(..)
        | Instr::End
        | Instr::Goto(_)
        | Instr::Jump(..)
        | Instr::Exit(..)
        | Instr::Arbitrary => true,
        Instr::PrimopUnary(_, f, ..) => {
            primop::unary_effect(*f) == Some(Effect::Pure)
                || constraint_unary(*f)
                || primop::cycle_primitive(*f).is_some()
        }
        Instr::PrimopBinary(_, f, ..) => {
            primop::binary_effect(*f) == Some(Effect::Pure) || constraint_binary(*f) || primop::is_branch_announce(*f)
        }
        // 多元内存读已通过共同的 preflight 读取检查。
        Instr::PrimopVariadic(..) => data_write || matches!(variadic_effect, Some(Effect::Pure | Effect::ReadsMemory)),
        Instr::Call(_, _, name, ..) => {
            shared.functions.contains_key(name)
                || shared.type_info.union_ctors.contains(name)
                || matches!(
                    *name,
                    REG_DEREF
                        | READ_REGISTER_FROM_VECTOR
                        | WRITE_REGISTER_FROM_VECTOR
                        | INTERNAL_VECTOR_INIT
                        | INTERNAL_VECTOR_UPDATE
                        | ITE_PHI
                )
        }
        _ => false,
    }
}

pub(super) fn entry<'a, 'ir: 'a, 'task, B: BV>(
    sink: &'a (impl ForkSink<'ir, 'task, B> + ?Sized),
    frame: &LocalFrame<'ir, B>,
    state: &TaskState<B>,
    region: &Region,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
) -> Option<Entry<'a, B>> {
    let limits = state.execution_limits.as_ref()?;
    if !limits.can_schedule_region_arm()
        || !region_arm::transferable_entry(frame)
        || solver.transaction_invalid()
        || (solver.transaction_depth() != 0
            && (solver.current_logical_arm().is_none() || solver.current_logical_arm() != frame.region_arm))
        || region.has_back_edge
        || state.reverse_region_ready
        || state.region_step_budget().is_some()
    {
        return None;
    }
    let scheduler = sink.arm_scheduler()?;
    let minimum = limits.parallel.min_arm_instructions;
    let mut estimated = region.nodes.len();
    if estimated < minimum
        && !region.nodes.iter().any(|pc| {
            if let Instr::Call(_, _, name, ..) = &frame.instrs[*pc] {
                if let Some((_, _, body)) = shared.functions.get(name) {
                    estimated = estimated.saturating_add(body.len());
                }
            }
            estimated >= minimum
        })
    {
        return None;
    }
    let percent = limits.parallel.arm_cost_ratio_percent;
    let cost = (percent != 0).then(|| state.arm_costs.site(frame.function_name, region.branch_pc));
    if cost.as_ref().is_some_and(|cost| !cost.admits(percent)) {
        return Some(Entry { cost, remote: None });
    }
    let dispatch = cost.as_ref().map(|_| ArmCpu::start());
    let slot = scheduler.threads.reserve();
    if slot.is_none() && !scheduler.queue.has_helper() {
        region_arm::observe(state, "no_slot").expect("名额观察点不可失败");
        return Some(Entry { cost, remote: None });
    }
    let checkpoint = region_arm::capture_arm_entry_checkpoint(solver);
    if let (Some(cost), Some(timer)) = (&cost, dispatch) {
        ArmCost::sample(&cost.dispatch, timer.elapsed());
    }
    Some(Entry { cost, remote: Some((slot, checkpoint)) })
}

#[allow(clippy::too_many_arguments)]
fn run_b<'ir, B: BV>(
    job: ArmJob<'ir, B>,
    replay: &mut ArmReplay<B>,
    startup: Duration,
    tid: usize,
    cancelled: Arc<AtomicBool>,
    scheduler: Option<Scheduler<'_, 'ir, B>>,
    stop: Option<&StopConditions>,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
) -> Result<Delivery<'ir, B>, ExecError> {
    let _checks = program_control::CheckScope::enter(state.stopped_paths.is_some());
    if state.stopping() {
        return Err(ExecError::ProgramStopped);
    }
    let ArmJob { slice, cost, checkpoint, options, mut base, pc, guard, task, mut fraction, timeout, info } = job;
    let memory_task = stats::memory_stats::enabled().then(|| stats::memory_stats::begin_task(task.as_usize()));
    let _ = &memory_task;
    base.path_timing.start_active();
    assert_eq!(replay.options(), options);
    region_arm::observe(state, "context")?;
    let setup = cost.as_ref().map(|_| ArmCpu::start());
    let prefix = Arc::clone(checkpoint.path_cache_parts().2);
    let entry_address = Arc::as_ptr(&prefix);
    let (solver, visited) = replay.restore(checkpoint);
    if let Some((index, _)) = slice.filter(|_| diagnostics::detail_enabled()) {
        let memory = solver.memory_stats();
        eprintln!(
            "{}",
            serde_json::json!({"kind":"loop_slice_replay","index":index,"events":visited,"prefix":format!("{entry_address:p}"),"solver_bytes":memory.bytes,"models":memory.model_caches})
        );
    }
    let setup = setup.map_or(Duration::ZERO, |timer| timer.elapsed());
    let body = cost.as_ref().map(|_| ArmCpu::start());
    #[cfg(test)]
    if let Some(hook) = &state.arm_test_hook {
        hook(&format!("replayed/{visited}"))?;
    }
    let start = solver.next_join_symbol();
    let root = solver.start_transaction();
    let mut errors = ArmErrorSink::new();
    let mut run = |solver: &mut Solver<B>| {
        let execution = base.region_execution.as_mut().unwrap();
        execution.remote_cancel =
            Some(region_arm::Cancellation::new(cancelled.clone(), execution.remote_cancel.take()));
        if crate::config::RegionOptions::current().progress {
            eprintln!(
                "{}",
                serde_json::json!({"kind":"region_arm_start","root_attempt":diagnostics::root_attempt(),
                "task":task.as_usize(),"function":diagnostics::name_string(base.function_name,&shared.symtab),
                "pc":execution.region.branch_pc,"replayed_events":visited})
            );
        }
        let region = RegionId::new(vec![base.function_name.as_u32() as usize, execution.region.branch_pc]);
        let entry_depth = execution.entry_depth;
        let outer_region = execution.region.clone();
        let owner = solver.new_logical_arm(None);
        let mut frame = if slice.is_some() {
            let mut frame = base.clone();
            frame.region_arm = Some(owner);
            cost::make_mut(&mut frame.local_state).speculative_access.as_mut().unwrap().arm = Some(owner);
            frame
        } else {
            branch_arm(&base, pc, guard.clone(), owner)
        };
        let tx = solver.start_transaction_with_guard(Some(guard.clone()));
        if slice.is_none() && frame.execution_limit_state.has_staged_jump_fork() {
            cost::make_mut(&mut frame.execution_limit_state).consume_jump_fork(false);
        }
        let result = solver.with_logical_arm(owner, |solver| {
            advance_region_arm(
                tid,
                task,
                &mut fraction,
                timeout,
                stop,
                &ScheduledErrors { errors: &errors, scheduler },
                &mut frame,
                state,
                shared,
                solver,
                slice.is_some(),
                &[],
                tx,
                info,
            )
        });
        if let Some((index, _)) = slice.filter(|_| diagnostics::detail_enabled()) {
            loop_control::observe_slice("advanced", index, tid, state)?;
            let memory = solver.memory_stats();
            eprintln!(
                "{}",
                serde_json::json!({"kind":"loop_slice_storage","index":index,"events":memory.buffered_event_count,"event_bytes":memory.buffered_events_bytes,"solver_bytes":memory.bytes,"errors":errors.tasks.lock().unwrap().len()})
            );
        }
        let dead = match result {
            Ok(live) => !live,
            Err(error @ ExecError::SpeculativeReject { .. }) => {
                diagnostics::emit_rejection(
                    || serde_json::json!({"stage":"remote_arm_rejected","difference":"remote_arm_rejected"}),
                    &error,
                    &shared.symtab,
                    RejectionStage::ChildPropagation,
                );
                return Ok(None);
            }
            Err(e) => return Err(e),
        };
        if cancelled.load(Ordering::Acquire) {
            return Ok(None);
        }
        frame.path_timing.pause_active();
        let timing = frame.path_timing.snapshot();
        let mut frames = if dead {
            Vec::new()
        } else if frame.region_arrivals.is_empty() {
            vec![frame]
        } else {
            std::mem::take(&mut frame.region_arrivals)
        };
        for frame in &mut frames {
            let Some(outer) = &frame.region_execution else { return Ok(None) };
            let at_join = frame.backtrace.len() == entry_depth
                && match outer_region.join {
                    RegionPoint::Instruction(join) => frame.pc == join,
                    RegionPoint::FunctionExit => matches!(frame.instrs.get(frame.pc), Some(Instr::End)),
                };
            let at_join = at_join
                || (slice.is_some()
                    && outer
                        .continuation_pc
                        .is_some_and(|pause| pause.at(frame.function_name, frame.backtrace.len(), frame.pc)));
            let returned_to_caller = match (&base.stack_call, &frame.stack_call) {
                (Some(a), Some(b)) => Arc::ptr_eq(a, b),
                (None, None) => true,
                _ => false,
            };
            if !at_join
                || !returned_to_caller
                || !Arc::ptr_eq(&outer.region, &outer_region)
                || outer.pending_branch.is_some()
                || !region_arm::transferable_entry(frame)
                || prefix_commit::is_cut(frame)
            {
                return Ok(None);
            }
            frame.region_execution.as_mut().unwrap().remote_cancel = None;
        }
        let suffix = solver.export_slice_suffix();
        if dead && !suffix.closes_dead_arm(&guard) {
            return Ok(None);
        }
        if suffix.events.iter().any(|event| matches!(event.as_ref(), Event::Smt(smtlib::Def::DefineEnum(..), ..))) {
            return Ok(None);
        }
        if !errors.tasks.get_mut().unwrap().iter().all(|task| transferable_error(task, &prefix, start)) {
            return Ok(None);
        }
        let errors = std::mem::take(errors.tasks.get_mut().unwrap())
            .into_iter()
            .map(|task| ErrorLeaf {
                task: task.id,
                fraction: task.fraction,
                frame: task.frame,
                checkpoint: task.checkpoint,
                fork: task.fork_cond.expect("错误叶须有选择条件"),
            })
            .collect();
        Ok(Some(RemoteArrival {
            errors,
            dead,
            region,
            arm: ArmPath::new(vec![slice.map_or(1, |(index, _)| index)]),
            symbols: start..solver.next_join_symbol(),
            scalar_layouts: solver.export_scalar_layouts(start),
            suffix,
            slice_guard: slice.map(|_| guard.clone()),
            deferred: solver.take_arm_assertions(),
            filtered: solver.take_filtered_model_exceptions(),
            frames,
            timing,
        }))
    };
    let deferred = slice.map_or_else(|| solver.defer_region_checks(), |(_, deferred)| deferred);
    let result = if deferred { solver.with_deferred_region_queries(run) } else { run(solver) };
    let body = body.map(|timer| timer.elapsed());
    let teardown = cost.as_ref().map(|_| ArmCpu::start());
    solver.rollback_transaction(root);
    replay.finish();
    if let (Some(cost), Some(teardown)) = (cost, teardown) {
        ArmCost::sample(&cost.restore, startup + setup + teardown.elapsed());
        if matches!(&result, Ok(Some(_))) {
            ArmCost::sample(&cost.body, body.unwrap());
        }
    }
    if program_control::interrupted() {
        Err(ExecError::ProgramStopped)
    } else {
        result
    }
}

fn guard_available(guard: &smtlib::Exp<Sym>, start: u32, defined: &HashSet<Sym>) -> bool {
    let mut available = true;
    guard.clone().modify(&mut |part| {
        if let smtlib::Exp::Var(sym) | smtlib::Exp::App(sym, _) = part {
            available &= sym.as_u32() < start || defined.contains(sym);
        }
    });
    available
}

/// 叶快照只交付入口检查点后的本段。定义和守卫必须在失败边界以前可用。
fn transferable_error<B: BV>(task: &Task<B>, prefix: &Arc<Option<crate::smt::Trace<B>>>, start: u32) -> bool {
    let trace = task.checkpoint.trace().as_ref().expect("错误叶必须有冻结前缀");
    if !Arc::ptr_eq(trace.path_cache_parts().2, prefix) {
        return false;
    }
    let count = trace.path_cache_parts().1.count();
    let mut defined = HashSet::new();
    let events: Vec<_> = trace.events_with_guards_rev().take(count).collect();
    let Some((_, Event::Fork(_, selector, _, _))) = task.fork_cond.as_ref() else { return false };
    // 失败点先定义 selector，再补寄存器写入，最后由快照附上从外到内的活动条件。
    let marker = events
        .iter()
        .skip_while(|(e, _)| matches!(e, Event::Smt(smtlib::Def::Assert(_), ..)))
        .skip_while(|(e, _)| matches!(e, Event::WriteReg(..)))
        .next();
    if !matches!(marker, Some((Event::Smt(smtlib::Def::DefineConst(sym, _), ..), _)) if sym == selector) {
        return false;
    }
    for (event, guard) in events.into_iter().rev() {
        if guard.is_some_and(|g| !guard_available(g, start, &defined)) {
            return false;
        }
        match event {
            Event::Smt(smtlib::Def::DefineEnum(..), ..) => return false,
            _ => (),
        }
        defined.extend(event.defines());
    }
    true
}

/// 在 A 的 B 入口重新投影错误叶。A 更早产生的定义和可复用读取位置必须进入冻结前缀。
fn import_error<'ir, 'task, B: BV>(
    leaf: &ErrorLeaf<'ir, B>,
    mapped_events: &mut HashMap<*const Event<B>, Arc<Event<B>>>,
    owner: crate::smt::LogicalArm,
    remap: &SymRemap,
    history_prefix: usize,
    state: &'task TaskState<B>,
    stop: Option<&'task StopConditions>,
    solver: &mut Solver<B>,
) -> Task<'ir, 'task, B> {
    let trace = leaf.checkpoint.trace().as_ref().unwrap();
    let local_events = trace.path_cache_parts().1.count();
    let events: Vec<_> = trace.events_with_guards_rev().take(local_events).collect();
    let condition_count =
        events.iter().take_while(|(e, _)| matches!(e, Event::Smt(smtlib::Def::Assert(_), ..))).count();
    let (conditions, body) = events.split_at(condition_count);
    let mut reads = Vec::new();
    let mut occurrences = leaf.frame.arm_error_reads.iter();
    let events = body.iter().rev().map(|&(event, guard)| ArmSuffixEvent {
        guard: guard.map(|g| remap.exp(g)),
        event: mapped_events.entry(std::ptr::from_ref(event)).or_insert_with(|| Arc::new(remap.event(event))).clone(),
        register_read_occurrence: if matches!(event, Event::ReadReg(..)) {
            *occurrences.next().expect("失败前缀必须保存读取序号")
        } else {
            None
        },
        cycle: matches!(event, Event::Cycle),
    });
    let conditions = conditions.iter().rev().map(|(event, _)| {
        let Event::Smt(smtlib::Def::Assert(guard), ..) = event else { unreachable!() };
        remap.exp(guard)
    });
    let (checkpoint, memory_guards) = solver.freeze_imported_error(owner, events, conditions, &mut reads);
    assert!(occurrences.next().is_none());
    let mut frame = unfreeze_frame(&leaf.frame);
    let (error, certified) = frame.arm_error.take().unwrap();
    frame.remap_symbols(remap, history_prefix);
    frame.arm_error = Some((error.remap_symbols(remap), certified));
    frame.arm_error_memory_guards = memory_guards.into();
    let mut frame = freeze_frame(&frame);
    frame.path_account = leaf.frame.path_account.clone();
    frame.arm_error_reads = reads;
    frame.arm_error_slice = leaf.frame.arm_error_slice;
    Task {
        id: leaf.task,
        fraction: leaf.fraction.clone(),
        state,
        stop_conditions: stop,
        checkpoint,
        frame,
        fork_cond: Some((remap.def(&leaf.fork.0), remap.event(&leaf.fork.1))),
    }
}

/// A 提前结束或调试构建意外展开时唤醒等待者。真正的 panic 仍由线程作用域传播。
struct CancelOnDrop<'a, 'ir, B: BV> {
    cell: &'a ArmCell<'ir, B>,
    scheduler: Option<Scheduler<'a, 'ir, B>>,
    error: Option<ExecError>,
}

impl<B: BV> Drop for CancelOnDrop<'_, '_, B> {
    fn drop(&mut self) {
        if let Some(error) = self.error.take() {
            self.cell.cancel(error);
        }
        if let Some(scheduler) = self.scheduler {
            scheduler.queue.wake();
        }
    }
}

pub(in crate::executor) fn execute_job<'ir, B: BV>(
    work: QueuedArm<'ir, B>,
    replay: &mut ArmReplay<B>,
    startup: Duration,
    tid: usize,
    scheduler: Option<Scheduler<'_, 'ir, B>>,
    state: &TaskState<B>,
    stop: Option<&StopConditions>,
    shared: &SharedState<'ir, B>,
) {
    let QueuedArm { job, cell, failure, parent_attempt } = work;
    let before_claim = region_arm::observe(state, "before_claim");
    if !cell.try_claim() {
        return;
    }
    let mut cleanup = CancelOnDrop { cell: &cell, scheduler, error: Some(failure) };

    struct RestoreDiagnostics(Option<usize>);
    impl Drop for RestoreDiagnostics {
        fn drop(&mut self) {
            diagnostics::replace_arm_parent(self.0);
        }
    }
    let _restore_diagnostics = RestoreDiagnostics(diagnostics::replace_arm_parent(parent_attempt));
    struct RestoreSmt(crate::timeout::SmtCallStats);
    impl Drop for RestoreSmt {
        fn drop(&mut self) {
            crate::smt::restore_path_smt_stats(self.0.clone());
        }
    }
    let prior_smt = RestoreSmt(crate::smt::path_smt_stats());

    let slice = job.slice;
    let result = before_claim.and_then(|()| {
        #[cfg(test)]
        cell.observe_id(state, "claim")?;
        region_arm::observe(state, "worker_claimed")?;
        if let Some((index, _)) = slice {
            loop_control::observe_slice("claim", index, tid, state)?;
        }
        let packet = run_b(job, replay, startup, tid, cell.cancelled.clone(), scheduler, stop, state, shared)?;
        if let Some((index, _)) = slice {
            loop_control::observe_slice("ready", index, tid, state)?;
        }
        region_arm::observe(state, "before_delivery")?;
        Ok(packet)
    });

    drop(prior_smt);
    let failed = result.is_err();
    cell.deliver(result);
    #[cfg(test)]
    if let Some((index, _)) = slice {
        loop_control::observe_slice("delivered", index, tid, state).expect("交付后观察点不可失败");
    }
    cleanup.error = None;
    drop(cleanup);
    region_arm::observe(state, if failed { "failed" } else { "delivered" }).expect("交付后观察点不可失败");
}

pub(super) fn with_worker<'ir, B: BV, T>(
    slot: Option<ThreadSlot<'_>>,
    scheduler: Option<Scheduler<'_, 'ir, B>>,
    state: &TaskState<B>,
    stop: Option<&StopConditions>,
    shared: &SharedState<'ir, B>,
    failure: ExecError,
    job: ArmJob<'ir, B>,
    local: impl FnOnce(Option<&ArmCell<'ir, B>>) -> Result<T, ExecError>,
) -> Result<T, ExecError> {
    with_slice_workers(vec![((), slot, job)], scheduler, state, stop, shared, Some(failure), |cells| {
        local(Some(&cells[0].1))
    })
}

pub(super) fn with_slice_workers<'ir, B: BV, T, K>(
    jobs: Vec<(K, Option<ThreadSlot<'_>>, ArmJob<'ir, B>)>,
    scheduler: Option<Scheduler<'_, 'ir, B>>,
    state: &TaskState<B>,
    stop: Option<&StopConditions>,
    shared: &SharedState<'ir, B>,
    failure: Option<ExecError>,
    local: impl FnOnce(&[(K, Arc<ArmCell<'ir, B>>)]) -> Result<T, ExecError>,
) -> Result<T, ExecError> {
    if jobs.is_empty() {
        return local(&[]);
    }
    let failure = failure.expect("派单需要撤回原因");
    let scheduler = scheduler.expect("调度远端臂必须有任务队列");
    struct Batch<'a, 'ir, B: BV, K> {
        cells: Vec<(K, Arc<ArmCell<'ir, B>>)>,
        scheduler: Scheduler<'a, 'ir, B>,
        failure: ExecError,
    }
    impl<B: BV, K> Drop for Batch<'_, '_, B, K> {
        fn drop(&mut self) {
            for (_, cell) in &self.cells {
                cell.cancel(self.failure.clone());
            }
            self.scheduler.queue.wake();
            for (_, cell) in &self.cells {
                self.scheduler.queue.retire(cell);
            }
            for (_, cell) in &self.cells {
                cell.wait_for_worker();
            }
        }
    }
    std::thread::scope(|scope| {
        let mut batch = Batch { cells: Vec::with_capacity(jobs.len()), scheduler, failure };
        for (key, slot, job) in jobs {
            let cell = Arc::new(JoinCell::new());
            let work = QueuedArm {
                job,
                cell: cell.clone(),
                failure: batch.failure.clone(),
                parent_attempt: diagnostics::root_attempt(),
            };
            batch.cells.push((key, cell));
            if let Some(mut slot) = slot {
                if let Some(work) = scheduler.threads.enqueue_reserved(work, &mut slot) {
                    // 定向测试直接提供名额，生产队列由既有线程池领取。
                    scope.spawn(move || {
                        let startup = work.job.cost.as_ref().map(|_| ArmCpu::start());
                        let ctx = arm_context(work.job.options);
                        let mut replay = ArmReplay::new(&ctx);
                        let startup = startup.map_or(Duration::ZERO, |timer| timer.elapsed());
                        execute_job(work, &mut replay, startup, slot.tid, Some(scheduler), state, stop, shared);
                        drop(slot);
                    });
                }
            } else {
                scheduler.queue.enqueue(work);
            }
        }
        local(&batch.cells)
    })
}

pub(in crate::executor) fn arm_context(options: (crate::smt::SolverOptions, bool)) -> Context {
    let mut config = Config::new();
    (config.solver_options, config.validation) = options;
    Context::new(config)
}

pub(super) enum Received<'ir, B> {
    Retry,
    Dead,
    Arrived(Vec<LocalFrame<'ir, B>>),
}

pub(super) fn receive_slice<'ir, 'task, B: BV>(
    cells: loop_control::SliceCells<'_, 'ir, B>,
    frame: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    solver: &mut Solver<B>,
    sink: &(impl ForkSink<'ir, 'task, B> + ?Sized),
    tid: usize,
    stop: Option<&'task StopConditions>,
    shared: &SharedState<'ir, B>,
) -> Result<Received<'ir, B>, ExecError> {
    let Some((entry, cell)) =
        frame.loop_control_retry.as_ref().and_then(|retry| cells.iter().find(|(entry, _)| retry.same_singleton(entry)))
    else {
        return Ok(Received::Retry);
    };
    let initial = frame.local_state.clone();
    let cost =
        state.execution_limits.as_ref().filter(|limits| limits.parallel.arm_cost_ratio_percent != 0).map(|_| {
            state.arm_costs.site(frame.function_name, frame.region_execution.as_ref().unwrap().region.branch_pc)
        });
    if diagnostics::detail_enabled() {
        loop_control::observe_slice("join", entry.singleton_index(), tid, state)?;
    }
    let result = receive(
        cell,
        &initial,
        &[],
        frame,
        state,
        solver,
        sink,
        tid,
        stop,
        shared,
        cost.as_deref(),
        Some(entry.singleton_index()),
    )?;
    if !matches!(result, Received::Retry) {
        loop_control::observe_slice("import", entry.singleton_index(), tid, state).expect("成功导入后的观察点不可失败");
    }
    Ok(result)
}

pub(super) fn receive<'ir, 'task, B: BV>(
    cell: &JoinCell<Delivery<'ir, B>>,
    initial_state: &Arc<LocalState<'ir, B>>,
    a: &[LocalFrame<'ir, B>],
    base: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    solver: &mut Solver<B>,
    sink: &(impl ForkSink<'ir, 'task, B> + ?Sized),
    tid: usize,
    stop: Option<&'task StopConditions>,
    shared: &SharedState<'ir, B>,
    cost: Option<&ArmCost>,
    slice: Option<usize>,
) -> Result<Received<'ir, B>, ExecError> {
    #[cfg(test)]
    cell.observe_id(state, "join")?;
    region_arm::observe(state, "a_join")?;
    if cell.try_reclaim() {
        region_arm::observe(state, "reclaimed")?;
        return Ok(Received::Retry);
    }

    // A 提升了初值或交付多个片段时，立即停止基于旧入口的 B，在本地从正确的入口重跑。
    if a.len() > 1 || !Arc::ptr_eq(initial_state, &base.local_state) {
        cell.cancel(reject(base, SpeculativeRejectReason::IncompatibleState));
        region_arm::observe(state, "serial_retry")?;
        return Ok(Received::Retry);
    }
    base.path_timing.pause_active();
    region_arm::observe(state, "waiting").expect("等待观察点不可失败");
    if let Some(scheduler) = sink.arm_scheduler() {
        let context = std::cell::OnceCell::new();
        let mut replay = None;
        scheduler.queue.help_until(
            cell,
            |work| {
                region_arm::observe(state, "helping").expect("帮助执行观察点不可失败");
                let helper = state
                    .execution_limits
                    .as_ref()
                    .filter(|limits| limits.parallel.arm_cost_ratio_percent != 0)
                    .map(|_| ArmCpu::start());
                let startup = (context.get().is_none() && work.job.cost.is_some()).then(ArmCpu::start);
                let context = context.get_or_init(|| arm_context(work.job.options));
                let replay = replay.get_or_insert_with(|| ArmReplay::new(context));
                let startup = startup.map_or(Duration::ZERO, |timer| timer.elapsed());
                execute_job(work, replay, startup, tid, Some(scheduler), state, stop, shared);
                if let Some(helper) = helper {
                    helper.finish_help();
                }
            },
            state,
        );
    }
    let result = cell.take();
    if let Ok(Some(packet)) = &result {
        base.path_timing.include_parallel(packet.timing);
    }
    base.path_timing.start_active();
    let Some(mut packet) = result? else {
        region_arm::observe(state, "serial_retry")?;
        return Ok(Received::Retry);
    };
    let phase = |label| {
        if diagnostics::detail_enabled() {
            if let Some(index) = slice {
                loop_control::observe_slice(label, index, tid, state).expect("导入阶段观察点不可失败");
            }
        }
    };
    phase("take");
    let import = cost.map(|_| ArmCpu::start());
    let remap =
        region_arm::reserve_arm_symbols(solver, packet.region.clone(), packet.arm.clone(), packet.symbols.clone());
    let identity = SymRemap::default();
    let parent = solver.current_logical_arm();
    let owner = solver.new_logical_arm(parent);
    // 源检查点与主事件都存活到重命名结束，缓存中的地址只用于本包内的身份比较。
    let mut mapped_events = HashMap::new();
    for leaf in &packet.errors {
        region_arm::observe(state, "imported_error").expect("错误叶观察点不可失败");
        sink.submit_consumer_error(import_error(
            leaf,
            &mut mapped_events,
            owner,
            remap.as_ref().unwrap_or(&identity),
            base.region_merge_records.len(),
            state,
            stop,
            solver,
        ));
    }
    phase("errors");
    packet.remap_symbols(remap.as_ref(), base.region_merge_records.len(), &mapped_events);
    if let Some(index) = slice.filter(|_| diagnostics::detail_enabled()) {
        let mut seen = HashSet::new();
        let source_bytes: usize = packet.errors.iter().map(|leaf| leaf.checkpoint.estimated_bytes(&mut seen)).sum();
        let event_bytes: usize = mapped_events.values().map(|event| crate::smt::event_allocation_bytes(event)).sum();
        let main_shared = packet.suffix.events.iter().filter(|event| Arc::strong_count(event) > 1).count();
        eprintln!(
            "{}",
            serde_json::json!({"kind":"loop_slice_projections","index":index,"source_checkpoint_bytes":source_bytes,
            "mapped_events":mapped_events.len(),"mapped_event_bytes":event_bytes,"shared_main_events":main_shared})
        );
    }
    drop(mapped_events);
    drop(packet.errors);
    phase("renamed");
    solver.import_suffix_assertions(packet.deferred, packet.suffix.events.iter_mut(), packet.slice_guard);
    solver.import_filtered_model_exceptions(packet.filtered);
    phase("assertions");
    let mapped = solver.import_slice_suffix(owner, packet.suffix);
    phase("events");
    if packet.dead {
        solver.discard_logical_arm_effects(owner);
        if let (Some(cost), Some(timer)) = (cost, import) {
            ArmCost::sample(&cost.import, timer.elapsed());
        }
        region_arm::observe(state, "imported")?;
        return Ok(Received::Dead);
    }
    solver.import_scalar_layouts(packet.scalar_layouts);
    for frame in &mut packet.frames {
        frame.region_execution.as_mut().unwrap().remote_cancel =
            base.region_execution.as_ref().unwrap().remote_cancel.clone();
        let arm = mapped.get(frame.region_arm.expect("到达帧必须有逻辑臂"));
        frame.region_arm = Some(arm);
        crate::executor::stats::region_cost::make_mut(&mut frame.local_state)
            .speculative_access
            .as_mut()
            .unwrap()
            .arm = Some(arm);
        frame.path_timing = base.path_timing.clone();
        promote_initials(base, frame, solver);
    }
    if let (Some(cost), Some(timer)) = (cost, import) {
        ArmCost::sample(&cost.import, timer.elapsed());
    }
    region_arm::observe(state, "imported")?;
    Ok(Received::Arrived(packet.frames))
}
