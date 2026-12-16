use super::super::*;
use region_arm::ArmThreads;
use std::sync::mpsc;

use crate::config::path_merge::{PathMergeCli, PATH_MERGE_CLI};
use crate::config::{ExecutionConfig, PathMergeMemoryConfig};
use crate::smt::SmtResult::{Sat, Unsat};
use crate::smt::{configure_tastic, Model, SolverOptions, Tactic};

const WAIT: Duration = Duration::from_secs(5);

fn remote_arm<'ir>(
    frame: &LocalFrame<'ir, B64>,
    entry: Checkpoint<B64>,
    memory: PathMergeMemoryConfig,
) -> region_arm::QueuedArm<'ir, B64> {
    let info = SourceLoc::unknown();
    let region = Arc::new(crate::ir::regions::Region {
        branch_pc: 0,
        has_back_edge: false,
        join: crate::ir::regions::RegionPoint::Instruction(1),
        nodes: [0].into_iter().collect(),
        kind: crate::ir::regions::RegionKind::Reconvergent,
        local_variables: Default::default(),
    });
    region_arm::QueuedArm {
        job: region_arm::ArmJob {
            slice: None,
            entry: entry.into(),
            options: (SolverOptions { memory, ..Default::default() }, false),
            base: region_merge::prepare_region_base(frame, &region, 1, crate::config::MergeMode::Adaptive, info),
            pc: 0,
            guard: smtlib::Exp::Bool(true),
            task: TaskId::fresh(),
            fraction: Fraction::one(),
            timeout: PathTimeout::unlimited(),
            info,
        },
        cell: Arc::new(region_arm::ArmCell::new()),
        failure: ExecError::Type("测试区域臂被取消".into(), info),
        parent_attempt: None,
    }
}

#[test]
fn z3_memory_budget_cli_overrides_toml_and_parses_units() {
    configure_tastic(Tactic::Qfaufbv);
    let platform: toml::Value = "[path_merge.memory]\nbudget_mb=23\ncache_idle_ms=14".parse().unwrap();
    let platform: ExecutionConfig = platform.try_into().unwrap();
    let override_file = std::env::temp_dir().join(format!("isla-memory-limits-{}.toml", std::process::id()));
    std::fs::write(&override_file, "[path_merge.memory]\nbudget_mb=17\ncache_jobs=19").unwrap();
    let override_limits = ExecutionConfig {
        path_merge: crate::config::PathMergeConfig::from_file(&override_file).unwrap(),
        ..Default::default()
    };
    std::fs::remove_file(override_file).unwrap();
    let cases = [
        (None, None, (0, 1000, 128, 60)),
        (None, Some(platform.clone()), (23, 14, 128, 60)),
        (Some(override_limits.clone()), Some(platform), (17, 1000, 19, 60)),
    ];
    for (override_limits, platform, expected) in cases {
        let limits = override_limits.or(platform).unwrap_or_default();
        let memory = crate::smt::SolverOptions::from_config(&limits).memory;
        assert_eq!((memory.budget_mb, memory.cache_idle_ms, memory.cache_jobs, memory.trim_interval_secs), expected);
    }
    let apply = |limits: &mut ExecutionConfig, name: &str, value: &str| {
        let apply = PATH_MERGE_CLI
            .iter()
            .find_map(|option| match option {
                PathMergeCli::Value { flag, apply, .. } if *flag == name => Some(apply),
                _ => None,
            })
            .unwrap();
        apply(limits, value)
    };
    let mut limits = override_limits;
    for (input, expected) in
        [("32G", 32768), ("32768M", 32768), ("1025K", 2), ("1K", 1), ("1t", 1 << 20), ("3", 3), ("0", 0)]
    {
        apply(&mut limits, "z3-memory-budget", input).unwrap();
        assert_eq!(limits.path_merge.memory.budget_mb, expected, "{input}");
    }
    for input in ["", "-1", "+1", "1.5G", "6GB", "G", "18446744073709551615T"] {
        assert!(apply(&mut limits, "z3-memory-budget", input).unwrap_err().contains("--z3-memory-budget"));
        assert_eq!(limits.path_merge.memory.budget_mb, 0);
    }
    apply(&mut limits, "z3-cache-idle-ms", "9").unwrap();
    apply(&mut limits, "z3-cache-jobs", "7").unwrap();
    apply(&mut limits, "z3-trim-interval-secs", "3").unwrap();
    assert_eq!(
        limits.path_merge.memory,
        PathMergeMemoryConfig { budget_mb: 0, cache_idle_ms: 9, cache_jobs: 7, trim_interval_secs: 3 }
    );
}

#[test]
fn reclaim_transient_caches_for_sleep_preserves_stashed_model_and_transaction() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let fixed = solver.declare_const(smtlib::Ty::Bool, info);
    solver.assert(smtlib::Exp::Var(fixed));
    assert_eq!(solver.check_sat(info), Sat);
    let saved = solver.start_transaction();
    let local = solver.declare_const(smtlib::Ty::Bool, info);
    solver.assert(smtlib::Exp::Var(local));
    assert_eq!(solver.check_sat(info), Sat);
    solver.populate_transient_caches_for_test();
    assert_eq!(solver.transient_caches_for_test(), (true, 1, true, 1));
    solver.reclaim_transient_caches_for_sleep();
    assert_eq!(solver.transient_caches_for_test(), (false, 0, false, 0));
    assert_eq!(solver.transaction_depth(), 1);
    for symbol in [fixed, local] {
        assert_eq!(Model::new(&solver).get_var(symbol).unwrap().unwrap_exp(), smtlib::Exp::Bool(true));
    }
    assert_eq!(solver.check_sat_with(&smtlib::Exp::Not(Box::new(smtlib::Exp::Var(local))), info), Unsat);
    solver.rollback_transaction(saved);
    assert_eq!(solver.transaction_depth(), 0);
    assert_eq!(Model::new(&solver).get_var(fixed).unwrap().unwrap_exp(), smtlib::Exp::Bool(true));
    assert_eq!(solver.check_sat_with(&smtlib::Exp::Var(fixed), info), Sat);
}

#[test]
fn budget_watermark_controls_idle_context_retention() {
    configure_tastic(Tactic::Qfaufbv);
    let memory = PathMergeMemoryConfig { budget_mb: 2, cache_idle_ms: 0, cache_jobs: 1, ..Default::default() };
    let watermark = 2 * 1024 * 1024;
    assert_eq!(memory.idle_cache_timeout(watermark - 1), None);
    assert_eq!(memory.idle_cache_timeout(watermark), Some(Duration::ZERO));
    assert!(!memory.recycle_worker(watermark - 1, 1));
    assert!(memory.recycle_worker(watermark, 1));
    assert!(!memory.recycle_worker(watermark, 0));
    let default = PathMergeMemoryConfig::default();
    assert_eq!(default.idle_cache_timeout(0), Some(Duration::from_secs(1)));
    assert!(!default.recycle_worker(0, 127));
    assert!(default.recycle_worker(0, 128));

    let info = SourceLoc::unknown();
    let code = [Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info), Instr::End];
    let frame = LocalFrame::<B64>::new(Name::from_u32(25), &[], &Ty::Bool, None, &code);
    let ctx = Context::new(Config::new());
    let entry = checkpoint(&mut Solver::new(&ctx));
    let shared = super::empty_shared_state();
    let collector = |_, _, _, _: &SharedState<B64>, _: Solver<B64>, _: &()| unreachable!();
    for (bytes, second_claim, final_counts, reused) in
        [(watermark - 1, (1, 0), (1, 1), 1), (watermark + 1, (2, 1), (2, 2), 0)]
    {
        let mut state = TaskState::new();
        let (observed, claims) = mpsc::channel();
        state.arm_test_hook = Some(Arc::new(move |point| {
            if point == "worker_claimed" {
                observed.send(crate::smt::TEST_CONTEXT_LIFETIMES.get()).unwrap();
            }
            Ok(())
        }));
        thread::scope(|scope| {
            let runtime =
                Arc::new(MultiRuntime::new(1, PathTimeout::unlimited(), true, &shared, Arc::new(()), &collector));
            let sink = MultiForkSink {
                runtime: runtime.clone(),
                arms: Some(Arc::new(region_arm::ArmQueue::new())),
                state: &state,
                stop: None,
                scope,
            };
            let worker = scope.spawn({
                let runtime = runtime.clone();
                move || {
                    crate::smt::memory_reclaim::TEST_ESTIMATED_BYTES.set(Some(bytes));
                    runtime.worker_loop(scope, 0);
                    crate::smt::TEST_CONTEXT_LIFETIMES.get()
                }
            });
            let mut observed = Vec::new();
            for _ in 0..2 {
                let work = remote_arm(&frame, entry.clone(), memory);
                let cell = work.cell.clone();
                assert!(sink.enqueue_reserved(work, &mut sink.reserve().unwrap()).is_none());
                let claim = claims.recv_timeout(WAIT);
                let arrived = claim.is_ok() && matches!(cell.take(), Ok(Some(packet)) if !packet.dead);
                observed.push((claim, arrived));
                runtime.wait_until_finished();
            }
            let workers = runtime.workers.as_ref().unwrap();
            workers.close();
            let counts = worker.join().unwrap();
            assert!(workers.panic.lock().unwrap().is_none());
            assert_eq!(observed, [(Ok((1, 0)), true), (Ok(second_claim), true)]);
            assert_eq!(counts, final_counts);
            assert_eq!(2 - counts.0, reused);
        });
    }
}

#[test]
fn region_arm_delivery_keeps_a_permit_before_parent_calls_resume() {
    configure_tastic(Tactic::Qfaufbv);
    let shared = super::empty_shared_state();
    let info = SourceLoc::unknown();
    let code = [Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info), Instr::End];
    let frame = LocalFrame::<B64>::new(Name::from_u32(25), &[], &Ty::Bool, None, &code);
    let ctx = Context::new(Config::new());
    let entry = checkpoint(&mut Solver::new(&ctx));
    let collector = |_, _, _, _: &SharedState<B64>, _: Solver<B64>, _: &()| ();
    let arms = Arc::new(region_arm::ArmQueue::new());
    let cell = region_arm::ArmCell::new();
    assert!(cell.try_claim());
    let (sleeping, slept) = mpsc::channel();
    let (waking, woke) = mpsc::channel();
    let (resume, may_resume) = mpsc::channel();
    let may_resume = Mutex::new(may_resume);
    let mut parent_state = TaskState::new();
    parent_state.arm_test_hook = Some(Arc::new(move |point| {
        if point == "idle_helper" {
            sleeping.send(()).unwrap();
        }
        if point == "before_resume" {
            waking.send(()).unwrap();
            may_resume.lock().unwrap().recv_timeout(WAIT).unwrap();
        }
        Ok(())
    }));

    thread::scope(|scope| {
        let runtime = Arc::new(MultiRuntime::new(1, PathTimeout::unlimited(), true, &shared, Arc::new(()), &collector));
        let workers = runtime.workers.as_ref().unwrap();
        let sink = MultiForkSink {
            runtime: runtime.clone(),
            arms: Some(arms.clone()),
            state: &parent_state,
            stop: None,
            scope,
        };
        assert!(runtime.try_reserve_thread());
        let (arms, cell, parent_state) = (&arms, &cell, &parent_state);
        let parent = scope.spawn(move || {
            arms.help_until_with(cell, |_| unreachable!(), || {}, Some(&sink), parent_state);
            assert!(matches!(cell.take(), Ok(None)));
        });
        slept.recv_timeout(WAIT).unwrap();
        assert!(runtime.try_reserve_thread());
        runtime.submit(scope, frame.task_with_checkpoint(TaskId::fresh(), parent_state, entry));
        let remote_runtime = runtime.clone();
        scope
            .spawn(move || {
                cell.deliver(Ok(None));
                arms.wake();
                remote_runtime.finish_job(scope, false, false);
            })
            .join()
            .unwrap();
        woke.recv_timeout(WAIT).unwrap();
        let (active, queued) = {
            let permits = runtime.permits.lock().unwrap();
            (permits.active, permits.queued_tasks.len())
        };
        let run_task = || {
            let Some(WorkerJob::Task(task)) = workers.take(0, false) else { panic!("应派发普通任务") };
            runtime.clone().execute_task(scope, 0, task);
            workers.advertise(0, None);
            runtime.finish_job(scope, true, false);
        };
        // 即使普通任务抢先取得名额，也先排空它再报告断言失败。
        if queued == 0 {
            run_task();
        }
        resume.send(()).unwrap();
        parent.join().unwrap();
        let (resumed_active, resumed_queued) = {
            let permits = runtime.permits.lock().unwrap();
            (permits.active, permits.queued_tasks.len())
        };
        runtime.release_thread(scope);
        if queued != 0 {
            run_task();
        }
        runtime.wait_until_finished();
        workers.close();
        assert_eq!((active, queued), (0, 1));
        assert_eq!((resumed_active, resumed_queued), (1, 1));
    });
}

#[test]
fn idle_join_cannot_take_a_finishing_arm_parents_permit() {
    configure_tastic(Tactic::Qfaufbv);
    let shared = super::empty_shared_state();
    let info = SourceLoc::unknown();
    let code = [Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info), Instr::End];
    let frame = LocalFrame::<B64>::new(Name::from_u32(25), &[], &Ty::Bool, None, &code);
    let ctx = Context::new(Config::new());
    let entry = checkpoint(&mut Solver::new(&ctx));
    let collector = |_, _, _, _: &SharedState<B64>, _: Solver<B64>, _: &()| unreachable!();
    let (finishing, reached_finish) = mpsc::channel();
    let (finish, may_finish) = mpsc::channel();
    let may_finish = Mutex::new(may_finish);
    let mut state = TaskState::new();
    state.arm_test_hook = Some(Arc::new(move |point| {
        if point == "before_worker_finished" {
            finishing.send(()).unwrap();
            may_finish.lock().unwrap().recv_timeout(WAIT).unwrap();
        }
        Ok(())
    }));
    let work = remote_arm(&frame, entry, Default::default());
    let cell = work.cell.clone();
    thread::scope(|scope| {
        let runtime = Arc::new(MultiRuntime::new(2, PathTimeout::unlimited(), true, &shared, Arc::new(()), &collector));
        let workers = runtime.workers.as_ref().unwrap();
        let sink = MultiForkSink {
            runtime: runtime.clone(),
            arms: Some(Arc::new(region_arm::ArmQueue::new())),
            state: &state,
            stop: None,
            scope,
        };
        let worker = scope.spawn({
            let runtime = runtime.clone();
            move || runtime.worker_loop(scope, 0)
        });
        assert!(runtime.try_reserve_thread());
        assert!(sink.enqueue_reserved(work, &mut sink.reserve().unwrap()).is_none());
        reached_finish.recv_timeout(WAIT).unwrap();
        let parent_sink = MultiForkSink { runtime: runtime.clone(), arms: None, ..sink };
        let parent = scope.spawn(move || {
            assert!(matches!(cell.take(), Ok(Some(packet)) if !packet.dead));
            cell.wait_for_worker(&parent_sink);
        });
        let deadline = Instant::now() + WAIT;
        while runtime.permits.lock().unwrap().sleeping == 0 && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(1));
        }
        let sleeping = runtime.permits.lock().unwrap().sleeping;
        let filler = runtime.try_reserve_thread();
        let stolen = sink.reserve_join_slots(1);
        let granted = stolen.is_some();
        drop(stolen);
        finish.send(()).unwrap();
        parent.join().unwrap();
        runtime.release_thread(scope);
        if filler {
            runtime.release_thread(scope);
        }
        runtime.wait_until_finished();
        workers.close();
        worker.join().unwrap();
        assert_eq!(sleeping, 1);
        assert!(filler);
        assert!(!granted, "父线程等待收尾时，推迟汇合不能取得远端臂的名额");
    });
}

#[test]
fn region_arm_worker_finishes_cell_when_teardown_panics() {
    configure_tastic(Tactic::Qfaufbv);
    let shared = super::empty_shared_state();
    let info = SourceLoc::unknown();
    let code = [Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info), Instr::End];
    let frame = LocalFrame::<B64>::new(Name::from_u32(25), &[], &Ty::Bool, None, &code);
    let ctx = Context::new(Config::new());
    let entry = checkpoint(&mut Solver::new(&ctx));
    let collector = |_, _, _, _: &SharedState<B64>, _: Solver<B64>, _: &()| unreachable!();
    let (finishing, reached_finish) = mpsc::channel();
    let (finish, may_finish) = mpsc::channel();
    let may_finish = Mutex::new(may_finish);
    let mut state = TaskState::new();
    state.arm_test_hook = Some(Arc::new(move |point| {
        if point == "before_worker_finished" {
            finishing.send(()).unwrap();
            may_finish.lock().unwrap().recv_timeout(WAIT).unwrap();
            panic!("远端臂收尾测试 panic");
        }
        Ok(())
    }));

    struct Waiter(mpsc::Sender<()>);
    impl<'ir> ArmThreads<'ir, B64> for Waiter {
        fn reserve(&self) -> Option<region_arm::ThreadSlot<'_>> {
            None
        }

        fn suspend(&self) -> Option<Box<dyn FnOnce() + '_>> {
            self.0.send(()).unwrap();
            None
        }
    }

    let work = remote_arm(&frame, entry, Default::default());
    let cell = work.cell.clone();
    thread::scope(|scope| {
        let runtime = Arc::new(MultiRuntime::new(1, PathTimeout::unlimited(), true, &shared, Arc::new(()), &collector));
        let workers = runtime.workers.as_ref().unwrap();
        let sink = MultiForkSink {
            runtime: runtime.clone(),
            arms: Some(Arc::new(region_arm::ArmQueue::new())),
            state: &state,
            stop: None,
            scope,
        };
        let worker = scope.spawn({
            let runtime = runtime.clone();
            move || runtime.worker_loop(scope, 0)
        });
        assert!(sink.enqueue_reserved(work, &mut sink.reserve().unwrap()).is_none());
        reached_finish.recv_timeout(WAIT).unwrap();
        let (waiting, waited) = mpsc::channel();
        let (done, completed) = mpsc::channel();
        let cell = &cell;
        let parent = scope.spawn(move || {
            assert!(matches!(cell.take(), Ok(Some(packet)) if !packet.dead));
            cell.wait_for_worker(&Waiter(waiting));
            done.send(()).unwrap();
        });
        waited.recv_timeout(WAIT).unwrap();
        finish.send(()).unwrap();
        runtime.wait_until_finished();
        workers.close();
        worker.join().unwrap();
        let completion = completed.recv_timeout(WAIT);
        if completion.is_err() {
            // 工作线程已经退出，可由测试清除登记以便报告回归。
            cell.worker_finished();
        }
        parent.join().unwrap();
        assert_eq!(completion, Ok(()));
        let panic = workers.panic.lock().unwrap().take().unwrap();
        assert_eq!(panic.downcast_ref::<&str>().copied(), Some("远端臂收尾测试 panic"));
    });
}

#[test]
fn sleep_handoff_spawns_spare_worker_and_resumes_parent_within_limit() {
    configure_tastic(Tactic::Qfaufbv);
    for mode in ["normal", "cancel", "panic"] {
        let mut state = TaskState::new();
        let (started, start) = mpsc::channel();
        let (finish, can_finish) = mpsc::channel();
        let can_finish = Mutex::new(can_finish);
        state.arm_test_hook = Some(Arc::new(move |point| {
            if point == "before_claim" {
                started.send(thread::current().id()).unwrap();
                can_finish.lock().unwrap().recv_timeout(Duration::from_secs(5)).unwrap();
                if mode == "panic" {
                    panic!("替补线程测试 panic");
                }
            }
            Ok(())
        }));
        let shared = super::empty_shared_state();
        let collected = Arc::new(Mutex::new(Vec::new()));
        let collector = |_, _, outcome, _: &SharedState<B64>, _: Solver<B64>, output: &Mutex<Vec<bool>>| {
            output.lock().unwrap().push(matches!(outcome, Ok((Run::Finished(Val::Bool(true)), _))));
        };
        let info = SourceLoc::unknown();
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        let entry = checkpoint(&mut solver);
        let code = [Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info), Instr::End];
        let frame = LocalFrame::<B64>::new(Name::from_u32(25), &[], &Ty::Bool, None, &code);
        let task = || frame.task_with_checkpoint(TaskId::fresh(), &state, entry.clone());
        start_multi(1, None, vec![task()], &shared, collected.clone(), &collector);
        let serial = std::mem::take(&mut *collected.lock().unwrap());
        assert_eq!(serial, vec![true]);

        let arms = Arc::new(region_arm::ArmQueue::new());
        let target = region_arm::ArmCell::new();
        assert!(target.try_claim());
        let (parent_sleeping, sleep_registered) = mpsc::channel();
        let (parent_resumed, resumed) = mpsc::channel();
        let (parent_finish, parent_can_finish) = mpsc::channel();
        let mut parent_state = TaskState::new();
        parent_state.arm_test_hook = Some(Arc::new(move |point| {
            if point == "idle_helper" {
                parent_sleeping.send(()).unwrap();
            }
            Ok(())
        }));

        thread::scope(|scope| {
            let runtime =
                Arc::new(MultiRuntime::new(2, PathTimeout::unlimited(), true, &shared, collected.clone(), &collector));
            let workers = runtime.workers.as_ref().unwrap();
            // 两个常驻位置由定向测试模拟。替补使用真实派发入口和线程循环。
            for index in 0..2 {
                assert!(runtime.try_reserve_thread());
                workers.push(WorkerJob::Task(task()));
                assert!(matches!(workers.take(index, false), Some(WorkerJob::Task(_))));
            }
            let stopped = Arc::new(AtomicBool::new(false));
            let ancestor = region_arm::Cancellation::new(stopped.clone(), None);
            let parent_runtime = runtime.clone();
            let arms_ref = &arms;
            let target_ref = &target;
            let parent_state_ref = &parent_state;
            let parent = scope.spawn(move || {
                let sink = MultiForkSink {
                    runtime: parent_runtime,
                    arms: Some(arms_ref.clone()),
                    state: parent_state_ref,
                    stop: None,
                    scope,
                };
                arms_ref.help_until_with(target_ref, |_| unreachable!(), || {}, Some(&sink), parent_state_ref);
                parent_resumed.send(()).unwrap();
                parent_can_finish.recv_timeout(Duration::from_secs(5)).unwrap();
                assert!(matches!(target_ref.take(), Ok(None)));
            });
            sleep_registered.recv_timeout(Duration::from_secs(5)).unwrap();
            let sink =
                MultiForkSink { runtime: runtime.clone(), arms: Some(arms.clone()), state: &state, stop: None, scope };
            let mut slot = sink.reserve().expect("睡眠父线程应让出名额");
            let mut work = remote_arm(&frame, entry.clone(), Default::default());
            work.job.base.region_execution.as_mut().unwrap().remote_cancel = Some(ancestor);
            let spare_cell = work.cell.clone();
            assert!(sink.enqueue_reserved(work, &mut slot).is_none());
            let spare_tid = start.recv_timeout(Duration::from_secs(5)).unwrap();
            assert_ne!(spare_tid, thread::current().id());
            assert_ne!(spare_tid, parent.thread().id());
            assert_eq!(runtime.permits.lock().unwrap().active, 2);

            target.deliver(Ok(None));
            arms.wake();
            assert_eq!(runtime.resume_requests.load(Ordering::Acquire), 1);
            assert!(!runtime.try_reserve_thread());
            runtime.submit(scope, task());
            assert_eq!(runtime.permits.lock().unwrap().queued_tasks.len(), 1);
            workers.advertise(1, None);
            runtime.release_thread(scope);
            resumed.recv_timeout(Duration::from_secs(5)).unwrap();
            assert_eq!(runtime.permits.lock().unwrap().active, 2);
            assert_eq!(runtime.permits.lock().unwrap().queued_tasks.len(), 1);
            if mode == "cancel" {
                stopped.store(true, Ordering::Release);
            }
            finish.send(()).unwrap();
            let Some(WorkerJob::Task(next)) = workers.take(1, false) else {
                panic!("恢复父线程后应执行普通任务")
            };
            runtime.clone().execute_task(scope, 1, next);
            workers.advertise(1, None);
            runtime.finish_job(scope, true, false);
            parent_finish.send(()).unwrap();
            parent.join().unwrap();
            runtime.release_thread(scope);
            runtime.wait_until_finished();
            match (mode, spare_cell.take()) {
                ("normal", Ok(Some(packet))) => {
                    assert!(!packet.dead);
                    assert_eq!(packet.frames.len(), 1);
                    assert!(matches!(packet.frames[0].vars().get(&RETURN), Some(UVal::Init(Val::Bool(true)))));
                }
                ("cancel", Ok(None)) | ("panic", Err(ExecError::Type(..))) => (),
                _ => panic!("替补线程交付结果与 {mode} 路径不符"),
            }
            let permits = runtime.permits.lock().unwrap();
            assert_eq!((permits.active, permits.sleeping, runtime.resume_requests.load(Ordering::Acquire)), (0, 0, 0));
            assert_eq!(*collected.lock().unwrap(), serial);
            let panic = workers.panic.lock().unwrap().take();
            assert_eq!(
                panic.as_ref().and_then(|value| value.downcast_ref::<&str>()).copied(),
                (mode == "panic").then_some("替补线程测试 panic")
            );
            workers.close();
        });
    }
}
