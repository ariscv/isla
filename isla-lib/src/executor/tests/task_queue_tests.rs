use super::*;
use std::sync::mpsc;

#[test]
fn memory_pressure_defers_optional_work_but_preserves_reserved_slots() {
    use crate::smt::{memory_reclaim::TEST_ESTIMATED_BYTES, test_queries, SolverOptions};
    use region_arm::ArmThreads;
    let shared = empty_shared_state();
    let state = TaskState::<B64>::new();
    let watermark = 1024 * 1024;
    for (budget, expected) in [(0, (2, true, true)), (1, (0, false, false))] {
        let mut options = SolverOptions::default();
        options.memory.budget_mb = budget;
        test_queries::with_solver_options(options, || {
            thread::scope(|scope| {
                let runtime = Arc::new(MultiRuntime::new(
                    3,
                    PathTimeout::unlimited(),
                    true,
                    &shared,
                    Arc::new(()),
                    &|_, _, _, _, _, _| {},
                ));
                let sink = MultiForkSink {
                    runtime: runtime.clone(),
                    arms: Some(Arc::new(region_arm::ArmQueue::new())),
                    state: &state,
                    stop: None,
                    scope,
                };
                TEST_ESTIMATED_BYTES.set(Some(watermark - 1));
                let held = sink.reserve().unwrap();
                let check = || {
                    let capacity = sink.helper_capacity();
                    let arm = sink.reserve().is_some();
                    let join = sink.reserve_join_slots(2).is_some();
                    (capacity, arm, join)
                };
                assert_eq!(check(), (2, true, true));
                TEST_ESTIMATED_BYTES.set(Some(watermark));
                assert_eq!(check(), expected);
                assert_eq!(runtime.permits.lock().unwrap().active, 1);
                TEST_ESTIMATED_BYTES.set(Some(watermark - 1));
                assert_eq!(check(), (2, true, true));
                drop(held);
                assert_eq!(runtime.permits.lock().unwrap().active, 0);
                runtime.workers.as_ref().unwrap().close();
                TEST_ESTIMATED_BYTES.set(None);
            });
        });
    }
}

#[test]
fn memory_pressure_defers_new_contexts_without_losing_tasks() {
    use crate::smt::{memory_reclaim::TEST_ESTIMATED_BYTES, test_queries, SolverOptions};
    let shared = empty_shared_state();
    let frame = make_frame(vec![Instr::End]);
    let state = TaskState::new();
    let watermark = 1024 * 1024;
    for (budget, bytes, expected) in [(0, watermark, 2), (1, watermark - 1, 2), (1, watermark, 1)] {
        let mut options = SolverOptions::default();
        options.memory.budget_mb = budget;
        test_queries::with_solver_options(options, || {
            TEST_ESTIMATED_BYTES.set(Some(bytes));
            let runtime = Arc::new(MultiRuntime::new(
                2,
                PathTimeout::unlimited(),
                true,
                &shared,
                Arc::new(()),
                &|_, _, _, _, _, _| {},
            ));
            thread::scope(|scope| {
                let workers = runtime.workers.as_ref().unwrap();
                let ids = [TaskId::fresh(), TaskId::fresh(), TaskId::fresh()];
                for id in ids {
                    runtime.submit(scope, frame.task_with_checkpoint(id, &state, Checkpoint::new()));
                }
                let counts = || {
                    let permits = runtime.permits.lock().unwrap();
                    (permits.active, permits.queued_tasks.len(), permits.pending_tasks)
                };
                assert_eq!(counts(), (expected, 3 - expected, 3));
                let finish = |tid, id| {
                    let Some(WorkerJob::Task(task)) = workers.take(tid, false) else { panic!() };
                    assert_eq!(task.id, id);
                    workers.advertise(tid, None);
                    assert!(runtime.finish_job(scope, true, false).is_none());
                };
                finish(0, ids[0]);
                if expected == 1 {
                    // 水位一直不降也必须推进最近一次分叉。回落后恢复其余名额。
                    assert_eq!(counts(), (1, 1, 2));
                    TEST_ESTIMATED_BYTES.set(Some(0));
                    let id = TaskId::fresh();
                    runtime.submit(scope, frame.task_with_checkpoint(id, &state, Checkpoint::new()));
                    assert_eq!(counts(), (2, 1, 3));
                    finish(1, id);
                    finish(1, ids[1]);
                } else {
                    finish(1, ids[1]);
                }
                finish(0, ids[2]);
                assert_eq!(counts(), (0, 0, 0));
                workers.close();
            });
            TEST_ESTIMATED_BYTES.set(None);
        });
    }
}

#[test]
fn per_task_spawner_enqueues_child_while_another_root_is_running() {
    use per_task::TestWorkerEvent::{Idle, Woken};

    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::per_task_spawner_enqueues_child_while_another_root_is_running"
    )) {
        return;
    }

    #[derive(Default)]
    struct Links {
        visited: Mutex<Option<TaskId>>,
        idle_worker: Mutex<Option<usize>>,
        children: Mutex<Vec<TaskId>>,
        parent: Mutex<Option<TaskId>>,
    }

    impl Collection for Links {
        fn link_child(&self, task_id: TaskId) {
            self.children.lock().unwrap().push(task_id);
        }

        fn link_parent(&self, task_id: TaskId) {
            self.parent.lock().unwrap().replace(task_id);
        }
    }

    let shared = empty_shared_state();
    let frame = make_frame(vec![Instr::End]);
    let state: &TaskState<B64> = Box::leak(Box::new(TaskState::new()));
    let parent = TaskId::fresh();
    let other_root = TaskId::fresh();
    let child = TaskId::fresh();
    let roots = [parent, other_root].map(|id| frame.task_with_checkpoint(id, state, Checkpoint::new()));
    let (child_visited, visit) = mpsc::channel();
    let visit = Mutex::new(visit);
    let (worker_events, observed) = mpsc::channel();
    let observed = Arc::new(Mutex::new(observed));
    let worker_observed = Arc::clone(&observed);
    per_task::TEST_WORKER_EVENTS.set(Some(worker_events));
    let results = start_multi_per_task(
        3,
        None,
        roots.into(),
        &shared,
        &move |tid, id, result, _, _, links: &Links| {
            assert!(matches!(result, Ok((Run::Finished(_), _))));
            assert!(links.visited.lock().unwrap().replace(id).is_none());
            if id == parent {
                let observed = worker_observed.lock().unwrap();
                let idle = loop {
                    if let Idle(idle) = observed.recv_timeout(Duration::from_secs(2)).unwrap() {
                        break idle;
                    }
                };
                assert_ne!(tid, idle);
                assert!(links.idle_worker.lock().unwrap().replace(idle).is_none());
            } else if id == other_root {
                visit.lock().unwrap().recv_timeout(Duration::from_secs(2)).unwrap();
            } else if id == child {
                child_visited.send(()).unwrap();
            }
        },
        &move |links| {
            if *links.visited.lock().unwrap() == Some(parent) {
                vec![frame.task_with_checkpoint(child, state, Checkpoint::new())]
            } else {
                Vec::new()
            }
        },
    );
    assert_eq!(results.len(), 3);
    let idle = results[&parent].idle_worker.lock().unwrap().unwrap();
    assert!(observed.lock().unwrap().try_iter().any(|event| event == Woken(idle)));
    for id in [parent, other_root, child] {
        assert_eq!(*results[&id].visited.lock().unwrap(), Some(id));
    }
    assert_eq!(*results[&parent].children.lock().unwrap(), [child]);
    assert_eq!(*results[&child].parent.lock().unwrap(), Some(parent));
}

#[test]
fn per_task_global_steal_leaves_later_roots_visible_to_the_other_worker() {
    use crossbeam::deque::Injector;

    let [first, second, third] = std::array::from_fn(|_| TaskId::fresh());
    let global = &Injector::new();
    let scanned_stealers = &RwLock::new(Vec::new());
    let limit = Duration::from_secs(3);
    for root in [first, second, third] {
        global.push(root);
    }

    thread::scope(|scope| {
        let (claimed, first_claim) = mpsc::channel();
        let (release_first, released) = mpsc::channel();
        let owner = scope.spawn(move || {
            let local = Worker::new_lifo();
            claimed.send(per_task::find_task(&local, global, scanned_stealers)).unwrap();
            released.recv_timeout(limit).unwrap();
        });
        // 模拟另一线程已扫过仍为空的本地队列，再从全局队列取后续根任务。
        assert_eq!(first_claim.recv_timeout(limit).unwrap(), Some(first));
        let peer = scope.spawn(move || {
            let local = Worker::new_lifo();
            [
                per_task::find_task(&local, global, scanned_stealers),
                per_task::find_task(&local, global, scanned_stealers),
            ]
        });
        let observed = peer.join().unwrap();
        release_first.send(()).unwrap();
        assert_eq!(observed, [Some(second), Some(third)]);
        owner.join().unwrap();
    });
}

#[test]
fn per_task_stop_drains_cancelled_roots_and_delivers_independent_roots() {
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::per_task_stop_drains_cancelled_roots_and_delivers_independent_roots"
    )) {
        return;
    }

    #[derive(Default)]
    struct Collected(AtomicBool);

    impl Collection for Collected {
        fn link_child(&self, _: TaskId) {
            unreachable!()
        }

        fn link_parent(&self, _: TaskId) {
            unreachable!()
        }
    }

    let _control = program_control::ProgramControl::install();
    let state = TaskState::new().with_program_control();
    let independent_state = TaskState::new();
    let shared = empty_shared_state();
    let frame = make_frame(vec![Instr::End]);
    let stopped = TaskId::fresh();
    let independent = TaskId::fresh();
    let roots = vec![
        frame.task_with_checkpoint(stopped, &state, Checkpoint::new()),
        frame.task_with_checkpoint(independent, &independent_state, Checkpoint::new()),
    ];
    assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
    let results = start_multi_per_task(
        2,
        None,
        roots,
        &shared,
        &move |_, id, result, _, _, collected: &Collected| {
            assert_eq!(id, independent);
            assert!(matches!(result, Ok((Run::Finished(_), _))));
            assert!(!collected.0.swap(true, Ordering::Relaxed));
        },
        &|collected| {
            assert!(collected.0.load(Ordering::Relaxed), "已取消的根任务不得衍生新任务");
            Vec::new()
        },
    );
    assert_eq!(state.stopped_paths(), 1);
    assert!(!results[&stopped].0.load(Ordering::Relaxed));
    assert!(results[&independent].0.load(Ordering::Relaxed));
}

#[test]
fn 普通分叉将已证子臂的见证交给调度任务() {
    if !crate::run_in_test_process(concat!(module_path!(), "::普通分叉将已证子臂的见证交给调度任务"))
    {
        return;
    }
    use smtlib::Exp::{Bool, Not, Var};
    crate::smt::configure_tastic(crate::smt::Tactic::Default);
    let defs = &[];
    let shared = SharedState::new(
        Symtab::new(),
        defs,
        IRTypeInfo::new(defs),
        HashSet::new(),
        HashSet::new(),
        HashSet::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let choice = solver.declare_const(smtlib::Ty::Bool, info());
    let value = solver.declare_bitvector(8, info());
    solver.assert_eq(Var(value), smtlib::bits64(37, 8));
    let branch = test_name(9010);
    let mut frame = make_frame(vec![
        Instr::Jump(Exp::Id(branch), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::End,
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ]);
    frame.vars_mut().insert(branch, UVal::Init(Val::Symbolic(choice)));

    let point = checkpoint(&mut solver);
    let state = TaskState::new();
    for workers in [0, 4] {
        let task = frame.task_with_checkpoint(TaskId::fresh(), &state, point.clone());
        let observed = Arc::new(Mutex::new(Vec::new()));
        let collect: &Collector<'_, B64, Mutex<Vec<(bool, usize)>>> = &|_, _, outcome, _, mut solver, observed| {
            let Ok((Run::Finished(Val::Bool(side)), _)) = outcome else {
                panic!("分叉必须在两臂各返回一个布尔值")
            };
            let goal = if side { Var(choice) } else { Not(Box::new(Var(choice))) };
            let before = crate::smt::test_query_count();
            assert_eq!(solver.check_sat_with_for_branch(&goal, info(), false), Some(SmtResult::Sat));
            let mut model = solver.take_stashed_model().unwrap();
            assert_eq!(model.get_var(choice).unwrap().unwrap_exp(), Bool(side));
            assert_eq!(model.get_var(value).unwrap().unwrap_exp(), smtlib::bits64(37, 8));
            observed.lock().unwrap().push((side, crate::smt::test_query_count() - before));
        };
        if workers == 0 {
            start_single(task, &shared, observed.as_ref(), collect);
        } else {
            start_multi(workers, None, vec![task], &shared, observed.clone(), collect);
        }
        let mut results = observed.lock().unwrap();
        results.sort_unstable();
        assert_eq!(results.as_slice(), [(false, 0), (true, 0)]);
    }
}

#[test]
fn idle_join_reservations_share_worker_slots_and_release_unused_slots() {
    use std::sync::Barrier;

    let shared = empty_shared_state();
    let state = TaskState::new();
    let contenders = 8;
    let held = Barrier::new(contenders + 1);
    let release = Barrier::new(contenders + 1);
    let granted = AtomicUsize::new(0);
    let runtime =
        Arc::new(MultiRuntime::new(4, PathTimeout::unlimited(), false, &shared, Arc::new(()), &|_, _, _, _, _, _| {}));
    assert!(runtime.try_reserve_thread() && runtime.try_reserve_thread());
    assert_eq!(runtime.idle_worker_slots.load(Ordering::Relaxed), 2);

    thread::scope(|scope| {
        for _ in 0..contenders {
            let sink = MultiForkSink { runtime: Arc::clone(&runtime), arms: None, state: &state, stop: None, scope };
            let (held, release, granted) = (&held, &release, &granted);
            scope.spawn(move || {
                let reservation = sink.reserve_join_slots(1);
                granted.fetch_add(usize::from(reservation.is_some()), Ordering::Relaxed);
                held.wait();
                release.wait();
                drop(reservation);
            });
        }
        held.wait();
        let observed = (granted.load(Ordering::Relaxed), runtime.idle_worker_slots.load(Ordering::Relaxed));
        let extra = runtime.try_reserve_join_slots(1);
        release.wait();
        assert_eq!(observed, (2, 0));
        assert!(!extra, "已满时并发汇合不能追加普通任务");
        runtime.release_thread(scope);
        runtime.release_thread(scope);
        runtime.wait_until_finished();
    });
    assert_eq!(runtime.idle_worker_slots.load(Ordering::Relaxed), 4);
}

#[test]
fn 收集器中的原生检查响应程序限时() {
    if !crate::run_in_test_process(concat!(module_path!(), "::收集器中的原生检查响应程序限时")) {
        return;
    }
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    crate::smt::enable_native_check_count();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let left = solver.declare_bitvector(64, info());
    let right = solver.declare_bitvector(64, info());
    use smtlib::Exp::{Bits, Bvmul, Eq, Var, ZeroExtend};
    let extend = |symbol| Box::new(ZeroExtend(64, Box::new(Var(symbol))));
    // 两个 64 位因子无法构成梅森素数 2^127 - 1。
    let mut prime = vec![true; 127];
    prime.push(false);
    solver.assert(Eq(Box::new(Bvmul(extend(left), extend(right))), Box::new(Bits(prime))));
    let entry = checkpoint(&mut solver);
    let frame = make_frame(vec![Instr::End]);
    let shared = empty_shared_state();
    for workers in [Some(0), Some(1), Some(2), None] {
        let control = Arc::new(Mutex::new(program_control::ProgramControl::install()));
        let state = TaskState::new()
            .with_program_control()
            .with_execution_options(ExecutionOptions::default().with_path_merging(workers == Some(2)));
        let task = frame.task_with_checkpoint(TaskId::fresh(), &state, entry.clone());
        let collect: &Collector<'_, B64, Mutex<program_control::ProgramControl>> =
            &|_, _, result, _, mut solver, control| {
                assert!(matches!(result, Ok((Run::Finished(_), _))));
                assert!(program_control::checks_enabled(), "收集器必须继承程序限时作用域");
                assert!(!solver.has_stashed_model());
                let before = crate::smt::native_check_count();
                std::thread::scope(|scope| {
                    let (finished, done) = std::sync::mpsc::channel();
                    let timer = scope.spawn(move || {
                        while crate::smt::native_check_count() == before {
                            if done.recv_timeout(Duration::from_millis(1))
                                != Err(std::sync::mpsc::RecvTimeoutError::Timeout)
                            {
                                return;
                            }
                        }
                        control
                            .lock()
                            .unwrap()
                            .set_timeout(Instant::now() - Duration::from_secs(1), Duration::from_secs(1));
                    });
                    let stopped = solver.check_candidate_sat(info());
                    let _ = finished.send(());
                    timer.join().unwrap();
                    assert_eq!(stopped, Some(SmtResult::Error(crate::error::SmtError::ProgramStopped)));
                });
                assert_eq!(crate::smt::native_check_count() - before, 1);
                assert_eq!(program_control::reason(), Some("program-timeout"));
                assert!(!solver.has_stashed_model());
            };
        if let Some(workers) = workers {
            start_multi(workers, None, vec![task], &shared, control, collect);
        } else {
            let queue = Worker::new_lifo();
            let sink = SingleForkSink { queue: &queue };
            per_task::do_work(0, PathTimeout::unlimited(), &sink, task, &shared, control.as_ref(), collect);
        }
        assert!(!program_control::checks_enabled());
    }
}

#[test]
fn 深度优先调度保留全部布尔路径并限制驻留队列() {
    const DEPTH: usize = 6;
    for workers in [1, 4] {
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut instructions = Vec::new();
        let conditions: Vec<_> = (0..DEPTH)
            .map(|index| (test_name(9000 + index as u32), solver.declare_const(smtlib::Ty::Bool, info())))
            .collect();
        for (name, _) in &conditions {
            let pc = instructions.len();
            instructions.push(Instr::Jump(Exp::Id(*name), pc + 2, info()));
            instructions.push(Instr::Goto(pc + 3));
            instructions.push(Instr::Goto(pc + 3));
        }
        instructions.push(Instr::End);
        let mut frame = make_frame(instructions);
        for (name, condition) in &conditions {
            frame.vars_mut().insert(*name, UVal::Init(Val::Symbolic(*condition)));
        }
        let state = TaskState::new();
        let output = Arc::new(Mutex::new(Vec::new()));
        let task = frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver));
        start_multi(workers, None, vec![task], &shared, output.clone(), &|_, _, result, _, mut solver, output| {
            assert!(matches!(result, Ok((Run::Finished(_), _))), "每条布尔路径必须正常结束");
            assert!(solver.check_sat(info()).is_sat().unwrap());
            let mut model = crate::smt::Model::new(&solver);
            let mut assignment = 0usize;
            for (index, (_, condition)) in conditions.iter().enumerate() {
                let smtlib::Exp::Bool(value) = model.get_var(*condition).unwrap().unwrap_exp() else {
                    panic!("布尔分支必须由本条完整路径唯一确定")
                };
                assignment |= usize::from(value) << index;
            }
            output.lock().unwrap().push(assignment);
        });
        let mut actual = output.lock().unwrap().clone();
        actual.sort_unstable();
        assert_eq!(actual, (0..1 << DEPTH).collect::<Vec<_>>(), "不得遗漏或重复任何可达赋值");
        let snapshot = shared.execution_stats.merge_json();
        let runtime = &snapshot["runtime"];
        assert_eq!(runtime["submitted_tasks"], 1 << DEPTH);
        assert_eq!(runtime["completed_tasks"], 1 << DEPTH);
        assert_eq!(runtime["queued_tasks"], 0);
        let peak = runtime["queued_tasks_peak"].as_u64().unwrap();
        eprintln!("调度驻留：workers={workers}，全部路径={}，队列峰值={peak}", actual.len());
        if workers == 1 {
            assert_eq!(peak, 6, "单工作线程深度优先的队列峰值");
        }
    }
}
