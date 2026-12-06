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
