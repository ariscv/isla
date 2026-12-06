use super::super::*;
use crate::config::path_merge::{PathMergeCli, PATH_MERGE_CLI};
use crate::config::{ExecutionLimitsConfig, PathMergeMemoryConfig};
use crate::smt::SmtResult::{Sat, Unsat};
use crate::smt::{configure_tastic, Model, Tactic};

#[test]
fn z3_memory_budget_cli_overrides_toml_and_parses_units() {
    configure_tastic(Tactic::Qfaufbv);
    let platform: toml::Value = "[execution_limits.path_merge.memory]\nbudget_mb=23\ncache_idle_ms=14".parse().unwrap();
    let platform: ExecutionLimitsConfig = platform["execution_limits"].clone().try_into().unwrap();
    let override_file = std::env::temp_dir().join(format!("isla-memory-limits-{}.toml", std::process::id()));
    std::fs::write(&override_file, "[execution_limits.path_merge.memory]\nbudget_mb=17\ncache_jobs=19").unwrap();
    let override_limits = ExecutionLimitsConfig::from_file(&override_file).unwrap();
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
    let apply = |limits: &mut ExecutionLimitsConfig, name: &str, value: &str| {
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

    let queue = WorkerQueue::new(1);
    let info = SourceLoc::unknown();
    let state = TaskState::new();
    let frame = LocalFrame::<B64>::new(Name::from_u32(25), &[], &Ty::Unit, None, &[Instr::End]);
    let task = TaskId::fresh();
    let entry = {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        let entry = checkpoint(&mut solver);
        queue.push(WorkerJob::Task(frame.task_with_checkpoint(task, &state, entry.clone())));
        assert!(matches!(queue.take(0, false), Some(WorkerJob::Task(_))));
        queue.advertise(0, Some((task, entry.clone())));
        assert_eq!(solver.check_sat(info), Sat);
        assert!(crate::smt::memory_reclaim::estimated_bytes() >= 1024 * 1024);
        let pressure = PathMergeMemoryConfig { budget_mb: 1, ..memory };
        assert!(queue.take_with_cache(0, Some(pressure)).is_none());
        entry
    };
    queue.push(WorkerJob::Task(frame.task_with_checkpoint(task, &state, entry)));
    let Some(WorkerJob::Task(job)) = queue.take(0, false) else { panic!("回收后必须继续派发") };
    let ctx = Context::new(Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, job.checkpoint);
    assert_eq!(solver.check_sat(info), Sat);
    queue.close();
}

#[test]
fn sleep_handoff_spawns_spare_worker_and_resumes_parent_within_limit() {
    configure_tastic(Tactic::Qfaufbv);
    use region_arm::ArmThreads;
    use std::sync::mpsc;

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
            let spare_cell = Arc::new(region_arm::ArmCell::new());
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
            let failure = ExecError::Type("测试区域臂被取消".into(), info);
            let mut base = frame.clone();
            let region = Arc::new(crate::ir::regions::Region {
                branch_pc: 0,
                has_back_edge: false,
                join: crate::ir::regions::RegionPoint::Instruction(1),
                nodes: [0].into_iter().collect(),
                kind: crate::ir::regions::RegionKind::Reconvergent,
                local_variables: Default::default(),
            });
            base = region_merge::prepare_region_base(&base, &region, 1, crate::config::MergeMode::Adaptive, info);
            base.region_execution.as_mut().unwrap().remote_cancel = Some(ancestor);
            let work = region_arm::QueuedArm {
                job: region_arm::ArmJob {
                    slice: None,
                    checkpoint: entry.clone(),
                    options: (Default::default(), false),
                    base,
                    pc: 0,
                    guard: smtlib::Exp::Bool(true),
                    task: TaskId::fresh(),
                    fraction: Fraction::one(),
                    timeout: PathTimeout::unlimited(),
                    info,
                },
                cell: spare_cell.clone(),
                failure,
                parent_attempt: None,
            };
            assert!(sink.enqueue_reserved(work, &mut slot).is_none());
            let spare_tid = start.recv_timeout(Duration::from_secs(5)).unwrap();
            assert_ne!(spare_tid, thread::current().id());
            assert_ne!(spare_tid, parent.thread().id());
            assert_eq!(runtime.permits.lock().unwrap().active, 2);

            target.deliver(Ok(None));
            arms.wake();
            runtime.wait_for_resume_request_for_test();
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
            assert_eq!((permits.active, permits.sleeping, permits.resuming), (0, 0, 0));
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
