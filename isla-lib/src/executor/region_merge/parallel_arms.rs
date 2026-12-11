//! A 独占主求解器。领取者只提交从入口重放所得的 B 臂数据。
use super::*;
use crate::executor::region_arm::{
    self, ArmJob, ArmPath, Delivery, ErrorLeaf, JoinCell, QueuedArm, RegionId, RemoteArrival, Scheduler, ThreadSlot,
};
use crate::smt::{ArmEntry, ArmReplay, ArmSuffixEvent, EventGuard, SymRemap};

pub(super) use region_arm::ArmCell;
pub(super) fn entry<'a, 'ir: 'a, 'task, B: BV>(
    sink: &'a (impl ForkSink<'ir, 'task, B> + ?Sized),
    frame: &LocalFrame<'ir, B>,
    state: &TaskState<B>,
    region: &Region,
    condition: Sym,
    solver: &mut Solver<B>,
) -> Option<(Option<ThreadSlot<'a>>, ArmEntry<B>)> {
    let limits = state.execution_limits.as_ref()?;
    if !limits.can_schedule_slices()
        || !region_arm::transferable_entry(frame)
        || solver.transaction_invalid()
        || solver.transaction_depth() != 0
        || region.has_back_edge
        || state.reverse_region_ready
    {
        return None;
    }
    let scheduler = sink.arm_scheduler()?;
    // 仅余一个名额时，优先交给同任务的等待者，复用它的执行栈。
    let helper_capacity = scheduler.queue.helper_capacity(scheduler.threads);
    let slot = if helper_capacity == 1 { None } else { scheduler.threads.reserve() };
    if slot.is_none() && helper_capacity == 0 {
        region_arm::observe(state, "no_slot").expect("名额观察点不可失败");
        return None;
    }
    Some((slot, solver.complementary_arm_entry(condition)))
}

#[allow(clippy::too_many_arguments)]
fn run_b<'ir, B: BV>(
    job: ArmJob<'ir, B>,
    replay: &mut ArmReplay<B>,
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
    let ArmJob { slice, entry, options, mut base, pc, guard, task, mut fraction, timeout, info } = job;
    let memory_task = stats::memory_stats::enabled().then(|| stats::memory_stats::begin_task(task.as_usize()));
    let _ = &memory_task;
    base.path_timing.start_active();
    assert_eq!(replay.options(), options);
    region_arm::observe(state, "context")?;
    let prefix = Arc::clone(entry.checkpoint().path_cache_parts().2);
    let entry_address = Arc::as_ptr(&prefix);
    let (solver, visited) = replay.restore_entry(entry);
    if let Some((index, _)) = slice.filter(|_| diagnostics::detail_enabled()) {
        let memory = solver.memory_stats();
        eprintln!(
            "{}",
            serde_json::json!({"kind":"loop_slice_replay","index":index,"events":visited,"prefix":format!("{entry_address:p}"),"solver_bytes":memory.bytes,"models":memory.model_caches})
        );
    }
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
                None,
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
            base.memory.assert_symbolic_layout_matches(&frame.memory);
            frame.memory.validate_symbolic_state(solver);
            frame.region_execution.as_mut().unwrap().remote_cancel = None;
        }
        let suffix = solver.export_slice_suffix();
        if dead && !suffix.closes_dead_arm(&guard) {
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
            witnesses: solver.witness_pool(),
            suffix,
            slice_guard: slice.map(|_| guard.clone()),
            deferred: solver.take_arm_assertions(),
            frames,
            timing,
            calls: None,
            control_entry: if slice.is_some() { base.control_observation.clone() } else { None },
        }))
    };
    let deferred = slice.map_or_else(|| solver.defer_region_checks(), |(_, deferred)| deferred);
    let result = if deferred { solver.with_deferred_region_queries(run) } else { run(solver) };
    solver.rollback_transaction(root);
    replay.finish();
    if program_control::interrupted() {
        Err(ExecError::ProgramStopped)
    } else {
        result
    }
}

/// 叶快照只交付入口检查点后的本段。定义和守卫必须在失败边界以前可用。
fn transferable_error<B: BV>(task: &Task<B>, prefix: &Arc<Option<crate::smt::Trace<B>>>, start: u32) -> bool {
    let trace = task.checkpoint.trace().as_ref().expect("错误叶必须有冻结前缀");
    if !Arc::ptr_eq(trace.path_cache_parts().2, prefix) {
        return false;
    }
    let count = trace.path_cache_parts().1.count();
    let mut defined = HashSet::new();
    let events: Vec<_> = trace.events_with_guard_nodes_rev().take(count).collect();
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
        if guard.is_some_and(|guard| !guard.support().all(|sym| sym.as_u32() < start || defined.contains(&sym))) {
            return false;
        }
        defined.extend(event.defines());
    }
    true
}

/// 将工作线程已投影的错误叶接到 A 的 B 入口，共用组织者的前缀。
fn import_error<'ir, 'task, B: BV>(
    leaf: &ErrorLeaf<'ir, B>,
    mapped_events: &mut HashMap<*const Event<B>, Arc<Event<B>>>,
    mapped_guards: &mut HashMap<*const EventGuard, Arc<EventGuard>>,
    owner: crate::smt::LogicalArm,
    rename: Option<&SymRemap>,
    history_prefix: usize,
    state: &'task TaskState<B>,
    stop: Option<&'task StopConditions>,
    solver: &mut Solver<B>,
) -> Task<'ir, 'task, B> {
    let trace = leaf.checkpoint.trace().as_ref().unwrap();
    let local_events = trace.path_cache_parts().1.count();
    let events: Vec<_> = trace.events_with_guard_nodes_rev().take(local_events).collect();
    let condition_count =
        events.iter().take_while(|(e, _)| matches!(e, Event::Smt(smtlib::Def::Assert(_), ..))).count();
    let (conditions, body) = events.split_at(condition_count);
    let mut reads = Vec::new();
    let mut occurrences = leaf.frame.arm_error_reads.iter();
    let identity = SymRemap::default();
    let remap = rename.unwrap_or(&identity);
    let events = body.iter().rev().map(|&(event, guard)| ArmSuffixEvent {
        guard: guard.map(|guard| match rename {
            Some(remap) => guard.remap(remap, mapped_guards),
            None => guard.clone(),
        }),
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
    let (mut checkpoint, memory_guards) = solver.freeze_imported_error(owner, events, conditions, &mut reads);
    checkpoint.witnesses = leaf.checkpoint.witnesses.clone();
    if let Some(rename) = rename {
        checkpoint.witnesses.remap(rename);
    }
    assert!(occurrences.next().is_none());
    let mut frame = unfreeze_frame(&leaf.frame);
    let (error, certified) = frame.arm_error.take().unwrap();
    frame.arm_error_memory_guards = None;
    frame.remap_symbols(remap, history_prefix);
    frame.arm_error = Some((error.remap_symbols(remap), certified));
    frame.arm_error_memory_guards = crate::executor::frame::ArmErrorMemoryGuards::shared(memory_guards);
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
        let (result, calls) = stats::loop_observations::capture_calls(|| {
            region_arm::capture_register_initials(cell.register_initials.clone(), || {
                run_b(job, replay, tid, cell.cancelled.clone(), scheduler, stop, state, shared)
            })
        });
        let mut packet = result?;
        if let Some(packet) = &mut packet {
            packet.calls = calls;
        }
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
    solver: &mut Solver<B>,
    local: impl FnOnce(Option<&ArmCell<'ir, B>>, &mut Solver<B>) -> Result<T, ExecError>,
) -> Result<T, ExecError> {
    with_slice_workers(vec![((), slot, job)], scheduler, state, stop, shared, Some(failure), solver, |cells, solver| {
        local(Some(&cells[0].1), solver)
    })
}

pub(super) fn with_slice_workers<'ir, B: BV, T, K>(
    jobs: Vec<(K, Option<ThreadSlot<'_>>, ArmJob<'ir, B>)>,
    scheduler: Option<Scheduler<'_, 'ir, B>>,
    state: &TaskState<B>,
    stop: Option<&StopConditions>,
    shared: &SharedState<'ir, B>,
    failure: Option<ExecError>,
    solver: &mut Solver<B>,
    local: impl FnOnce(&[(K, Arc<ArmCell<'ir, B>>)], &mut Solver<B>) -> Result<T, ExecError>,
) -> Result<T, ExecError> {
    if jobs.is_empty() {
        return local(&[], solver);
    }
    let failure = failure.expect("派单需要撤回原因");
    let scheduler = scheduler.expect("调度远端臂必须有任务队列");
    solver.record_memo_remote_dispatch();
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
                cell.wait_for_worker(self.scheduler.threads);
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
                        let ctx = arm_context(work.job.options);
                        let mut replay = ArmReplay::new(&ctx);
                        execute_job(work, &mut replay, slot.tid, Some(scheduler), state, stop, shared);
                        drop(slot);
                    });
                }
            } else {
                scheduler.queue.enqueue(work);
            }
        }
        local(&batch.cells, solver)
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

#[derive(Clone, Copy)]
pub(super) struct EntryState<'a, 'ir, B: BV> {
    pub initial: &'a Arc<LocalState<'ir, B>>,
    pub siblings: &'a [LocalFrame<'ir, B>],
}

pub(super) fn receive_slice<'ir, 'task, B: BV>(
    cells: loop_control::SliceCells<'_, 'ir, B>,
    entry_state: Option<EntryState<'_, 'ir, B>>,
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
    if diagnostics::detail_enabled() {
        loop_control::observe_slice("join", entry.singleton_index(), tid, state)?;
    }
    let entry_state = entry_state.unwrap_or(EntryState { initial: &initial, siblings: &[] });
    let result =
        receive(cell, entry_state, frame, state, solver, sink, tid, stop, shared, Some(entry.singleton_index()))?;
    if !matches!(result, Received::Retry) {
        loop_control::observe_slice("import", entry.singleton_index(), tid, state).expect("成功导入后的观察点不可失败");
    }
    Ok(result)
}

pub(super) fn receive<'ir, 'task, B: BV>(
    cell: &JoinCell<Delivery<'ir, B>>,
    entry: EntryState<'_, 'ir, B>,
    base: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    solver: &mut Solver<B>,
    sink: &(impl ForkSink<'ir, 'task, B> + ?Sized),
    tid: usize,
    stop: Option<&'task StopConditions>,
    shared: &SharedState<'ir, B>,
    slice: Option<usize>,
) -> Result<Received<'ir, B>, ExecError> {
    #[cfg(test)]
    cell.observe_id(state, "join")?;
    region_arm::observe(state, "a_join")?;
    if cell.try_reclaim() {
        region_arm::observe(state, "reclaimed")?;
        return Ok(Received::Retry);
    }

    let mut promoted = HashMap::new();
    let mut incompatibility = None;
    let EntryState { initial: initial_state, siblings } = entry;
    if !Arc::ptr_eq(initial_state, &base.local_state) {
        let base_access = base.local_state.speculative_access.as_ref().unwrap();
        for arm in siblings {
            let access = arm.local_state.speculative_access.as_ref().unwrap();
            let locals = access.initial_variables.scope(base_access.call_scope, base.function_name);
            // 局部槽可在 B 内重新声明。只有寄存器初值拥有跨交付的统一槽身份。
            if let Some((name, value)) = locals.and_then(|slots| {
                slots.iter().find(|(name, _)| matches!(initial_state.vars.get(name), Some(UVal::Uninit(_))))
            }) {
                incompatibility.get_or_insert(("remote_local_initial", *name, value));
            }
            if let Some((name, value)) = access
                .initial_lets
                .iter()
                .find(|(name, _)| matches!(initial_state.lets.get(name), Some(UVal::Uninit(_))))
            {
                incompatibility.get_or_insert(("remote_let_initial", *name, value));
            }
            for (&reg, value) in &access.initial_registers {
                if initial_state.regs.get_last_if_initialized(reg).is_none() {
                    // relaxed 寄存器读写保留历史值，需要在执行前安装初值。
                    if !base.regs().can_join_conditional_write(reg) {
                        incompatibility.get_or_insert(("remote_relaxed_register_initial", reg, value));
                    }
                    promoted.entry(reg).or_insert(value);
                }
            }
        }
    }
    let overlapping = || {
        if promoted.is_empty() {
            return None;
        }
        let remote = cell.register_initials.lock().unwrap();
        promoted
            .iter()
            .filter(|(reg, _)| remote.contains(reg))
            .min_by_key(|(reg, _)| reg.as_u32())
            .map(|(&reg, &value)| ("remote_register_initial_overlap", reg, value))
    };
    let initial_conflict = |base: &LocalFrame<B>, (detail, name, value), solver: &Solver<B>| {
        let error = reject_with_detail(
            base,
            SpeculativeRejectReason::IncompatibleState,
            RejectionDetail::IncompatibleState(detail),
        );
        diagnostics::emit_rejection(
            || {
                serde_json::json!({
                    "stage":"remote_entry_initial", "difference":detail, "slice":slice,
                    "slot":{"name":diagnostics::name_string(name,&shared.symtab)},
                    "left":diagnostics::describe_value(Some(value),solver,&shared.symtab)
                })
            },
            &error,
            &shared.symtab,
            RejectionStage::FinalDelivery,
        );
        error
    };
    if let Some(conflict) = incompatibility.or_else(overlapping) {
        cell.cancel(initial_conflict(base, conflict, solver));
        region_arm::observe(state, "serial_retry")?;
        return Ok(Received::Retry);
    }
    base.path_timing.pause_active();
    region_arm::observe(state, "waiting").expect("等待观察点不可失败");
    if let Some(scheduler) = sink.arm_scheduler() {
        let context = std::cell::OnceCell::new();
        let mut replay = None;
        scheduler.queue.help_until_with(
            cell,
            |work| {
                region_arm::observe(state, "helping").expect("帮助执行观察点不可失败");
                let context = context.get_or_init(|| arm_context(work.job.options));
                let replay = replay.get_or_insert_with(|| ArmReplay::new(context));
                execute_job(work, replay, tid, Some(scheduler), state, stop, shared);
            },
            || {
                let memory = solver.memory_config();
                if memory.budget_mb != 0 && memory.under_pressure(crate::smt::memory_reclaim::estimated_bytes()) {
                    scheduler.threads.wake_idle_caches();
                    solver.reclaim_transient_caches_for_sleep();
                }
            },
            Some(scheduler.threads),
            state,
        );
    }
    let result = cell.take().map(|packet| {
        packet.filter(|packet| {
            // 等待期间新增的初值也可能冲突。死臂和错误叶同样参与检查。
            let conflict = if let Some(conflict) = overlapping() {
                initial_conflict(base, conflict, solver);
                true
            } else {
                false
            };
            if !conflict {
                base.path_timing.include_parallel(packet.timing);
            }
            !conflict
        })
    });
    base.path_timing.start_active();
    let Some(mut packet) = result? else {
        region_arm::observe(state, "serial_retry")?;
        return Ok(Received::Retry);
    };
    region_arm::include_register_initials(std::mem::take(&mut *cell.register_initials.lock().unwrap()));
    let install_promoted = |local: &mut Arc<LocalState<'ir, B>>| {
        for (&reg, &value) in &promoted {
            if local.regs.get_last_if_initialized(reg).is_none() {
                cost::make_mut(local).regs.reserve_initial(reg, value.clone());
            }
        }
    };
    let phase = |label| {
        if diagnostics::detail_enabled() {
            if let Some(index) = slice {
                loop_control::observe_slice(label, index, tid, state).expect("导入阶段观察点不可失败");
            }
        }
    };
    phase("take");
    base.memory.validate_symbolic_state(solver);
    for frame in &packet.frames {
        base.memory.assert_symbolic_layout_matches(&frame.memory);
    }
    for leaf in &packet.errors {
        base.memory.assert_symbolic_layout_matches(&leaf.frame.memory);
    }
    let remap =
        region_arm::reserve_arm_symbols(solver, packet.region.clone(), packet.arm.clone(), packet.symbols.clone());
    let parent = solver.current_logical_arm();
    let owner = solver.new_logical_arm(parent);
    // 源检查点与主事件都存活到重命名结束，缓存中的地址只用于本包内的身份比较。
    let mut mapped_events = HashMap::new();
    let mut mapped_guards = HashMap::new();
    let control_entry = packet.control_entry.take();
    let mut control_nodes = HashMap::new();
    let rebase_slice = |observation: &mut Option<crate::executor::control_observation::ControlObservation>,
                        control_nodes: &mut HashMap<usize, usize>| {
        if let Some(entry) = &control_entry {
            let local = base.control_observation.as_ref().expect("循环片接收方必须继承控制观测");
            observation.as_mut().expect("循环片交付必须保留控制观测").rebase_slice(entry, local, control_nodes);
        }
    };
    for leaf in &packet.errors {
        region_arm::observe(state, "imported_error").expect("错误叶观察点不可失败");
        let mut task = import_error(
            leaf,
            &mut mapped_events,
            &mut mapped_guards,
            owner,
            remap.as_ref(),
            base.region_merge_records.len(),
            state,
            stop,
            solver,
        );
        rebase_slice(&mut task.frame.control_observation, &mut control_nodes);
        install_promoted(&mut task.frame.local_state);
        sink.submit_consumer_error(task);
    }
    phase("errors");
    packet.remap_symbols(remap.as_ref(), base.region_merge_records.len(), &mapped_events, &mut mapped_guards);
    for frame in &mut packet.frames {
        rebase_slice(&mut frame.control_observation, &mut control_nodes);
        install_promoted(&mut frame.local_state);
    }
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
    drop(mapped_guards);
    drop(packet.errors);
    phase("renamed");
    solver.import_suffix_assertions(packet.deferred, packet.suffix.events.iter_mut(), packet.slice_guard);
    phase("assertions");
    let mapped = solver.import_slice_suffix(owner, packet.suffix);
    phase("events");
    if let Some(calls) = packet.calls {
        calls.publish();
    }
    if packet.dead {
        solver.discard_logical_arm_effects(owner);
        region_arm::observe(state, "imported")?;
        return Ok(Received::Dead);
    }
    solver.import_scalar_layouts(packet.scalar_layouts);
    solver.remember_witness_pool(&packet.witnesses);
    for frame in &mut packet.frames {
        frame.memory.validate_symbolic_state(solver);
        frame.region_execution.as_mut().unwrap().remote_cancel =
            base.region_execution.as_ref().unwrap().remote_cancel.clone();
        let arm = mapped.get(frame.region_arm.expect("到达帧必须有逻辑臂"));
        frame.region_arm = Some(arm);
        frame.path_timing = base.path_timing.clone();
        promote_initials(base, frame, solver);
    }
    region_arm::observe(state, "imported")?;
    Ok(Received::Arrived(packet.frames))
}
