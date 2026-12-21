//! 领域 1：统一调度防饿死与路径跳转 75/25 真实派发（P0-2A + P0-2B + P1-4）。
//! - Part A（P0-2A）：2 条 6 守卫位热路径 + 2 条 1 守卫位零增益冷路径（仅启用 `verilator_cov` 严格隔离冷类零增益），
//!   按精确 `parent_corpus_entry.identity`（初始冷类自身，绝不与动态派生冷类混算）核对两个初始冷类各自完成 `>= 2` 次探底，
//!   结合 `ledger.jsonl` 动态类注册时序证明在第 2 次探底发生时活跃类数已 `> 32`（探底窗口 64 与常规窗口 `2*N > 64` 真正分离），
//!   且探底完成后长期预算向热类（含动态派生类）集中；
//! - Part B（P0-2B）：`workers = 2` 下严格仅阻塞首个冷任务（严禁吞掉 `wait_timeout` 超时），验证并发在途无死锁、
//!   热任务在冷任务在途期间并发完成、冷类首次完成前得分恒为 `1.0`、首次零增益完成且轮次推进后明确衰减至 `< 1.0`
//!   （`completed_rounds >= 7` 且在途未完成类的 `decay == 1.0` 核心不变量由内部 `campaign::tests::inflight_uncompleted_class_preserves_unit_decay_across_advanced_rounds_until_completion` 直接锁定）；
//! - Part C（P1-4）：固定随机流 + 单生产者真实 campaign 精确锁定 `Off` / `Near75Far25` / `Near75Far25Guided` 派发计数与节流次数。
use crate::support::{
    campaign::{
        agreeing_observation, build_mock_platform, default_campaign_options, run_real_campaign, MockPlatformRunner,
        TempDirGuard,
    },
    fixtures::{
        build_replayable_path_from_seed, build_symbolic_path, make_replayable_riscv_seed, make_shared_state,
        make_symbolic_seed,
    },
    observations::{write_jsonl, CampaignArtifacts},
    registry::ScenarioResult,
};
use isla::isarch::fuzz::{
    platform::runners::ExecutionResult, FeedbackMode, FeedbackSelection, PathJumpMode, Selection,
};
use isla_lib::executor::samples::Terminal;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{
        atomic::{AtomicBool, AtomicUsize, Ordering},
        Arc, Condvar, Mutex,
    },
    time::Duration,
};

/// P0-2A + P0-2B：真实 campaign 窗口分离、逐类两次探底时序、长期预算让渡与并发在途无死锁/零超时验证。
pub fn test_real_campaign_antistarvation_and_probe_lifecycle() {
    let mut result = ScenarioResult::new("real_campaign_antistarvation_and_probe_lifecycle");

    // --- Part A: 逐类探底时序 + 窗口分离（第 2 次探底前活跃类数已 > 32）+ 严格隔离冷类零增益 ---
    {
        let tmp = TempDirGuard::new("sched-antistarvation-window-sep");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");

        let (shared, syms) = make_shared_state();
        let base_seed = make_replayable_riscv_seed(0, "zLOAD", 1, 0x0000_b103);

        // 2 个热子句各带 6 个守卫位（可达 128 个动态热类 >> 32），2 个冷子句各带 1 个守卫位且零覆盖增益。
        let (p_store, mut s_store) = build_replayable_path_from_seed(&base_seed, &syms, "zSTORE", 10, 1, 6);
        let (p_btype, mut s_btype) = build_replayable_path_from_seed(&base_seed, &syms, "zBTYPE", 20, 2, 6);
        let (p_add, mut s_add) = build_replayable_path_from_seed(&base_seed, &syms, "zADD", 30, 3, 1);
        let (p_lui, mut s_lui) = build_replayable_path_from_seed(&base_seed, &syms, "zLUI", 40, 4, 1);

        s_store.sample_id = 0;
        s_btype.sample_id = 1;
        s_add.sample_id = 2;
        s_lui.sample_id = 3;
        write_jsonl(&corpus_path, &[s_store, s_btype, s_add, s_lui]);

        let hot_seq = Arc::new(AtomicUsize::new(0));
        let hot_seq_cb = Arc::clone(&hot_seq);
        let platform = build_mock_platform(
            |_| {},
            MockPlatformRunner::new(move |sample, case, req| {
                let mut res = ExecutionResult::new(req.submit_index, agreeing_observation(sample, case));
                if sample.clause_id == "zSTORE" || sample.clause_id == "zBTYPE" {
                    let n = hot_seq_cb.fetch_add(1, Ordering::SeqCst);
                    res.parsed_coverage = Some(BTreeMap::from([
                        (format!("TOP.core.memBlock.lsq.hot_{}_{n}", sample.clause_id), 1),
                        (format!("TOP.core.backend.rob.hot_{}_{n}", sample.clause_id), 1),
                    ]));
                } else {
                    res.parsed_coverage = Some(BTreeMap::new());
                }
                res
            }),
        );

        let mut options = default_campaign_options(
            output.clone(),
            Some(corpus_path),
            Some(Selection::new(platform, 1).unwrap()),
        );
        // 仅启用 verilator_cov，避免模型语义反馈把跨路径增益误算到冷父类，严格隔离冷类零增益条件。
        options.feedback = "verilator_cov".parse().unwrap();
        options.feedback_mode = FeedbackMode::VectorUarch;
        options.path_jump_mode = PathJumpMode::Near75Far25;
        options.budget = Some(180);
        options.random_seed = 42;
        options.fuzz_producers = Some(1);

        run_real_campaign(&options, vec![p_store, p_btype, p_add, p_lui], &shared, 1)
            .expect("real antistarvation Part A campaign 必须成功完成");

        let artifacts = CampaignArtifacts::load(&output);

        // 1. 按 ledger 真实完成时序统计每一步结束时的活跃语义类总数（初始 4 类 + 动态注册新类）。
        let mut seen_classes: BTreeSet<(String, u64, String)> = BTreeSet::from([
            ("zSTORE".into(), 10, "000000".into()),
            ("zBTYPE".into(), 20, "000000".into()),
            ("zADD".into(), 30, "0".into()),
            ("zLUI".into(), 40, "0".into()),
        ]);
        let mut active_classes_before_step: Vec<usize> = Vec::with_capacity(artifacts.ledger.len());
        for row in &artifacts.ledger {
            active_classes_before_step.push(seen_classes.len());
            let id = &row["actual_identity"];
            seen_classes.insert((
                id["clause_id"].as_str().unwrap().to_owned(),
                id["path_signature"].as_u64().unwrap(),
                id["guard_vector"].as_str().unwrap().to_owned(),
            ));
        }

        // 2. 按精确 parent_corpus_entry.identity 统计两个初始冷类自身的服务位置（绝不与动态派生冷类混算！），
        //    同时按 parent_clause_id 汇总全量热侧与冷侧预算。
        let init_add_key = ("zADD".to_owned(), 30u64, "0".to_owned());
        let init_lui_key = ("zLUI".to_owned(), 40u64, "0".to_owned());
        let mut init_add_positions = Vec::new();
        let mut init_lui_positions = Vec::new();
        let mut parent_clause_hits: BTreeMap<String, usize> = BTreeMap::new();

        for (step, row) in artifacts.mutations.iter().enumerate() {
            let p_clause = row["parent_clause_id"].as_str().unwrap().to_owned();
            *parent_clause_hits.entry(p_clause).or_default() += 1;
            let pid = &row["parent_corpus_entry"]["identity"];
            let key = (
                pid["clause_id"].as_str().unwrap().to_owned(),
                pid["path_signature"].as_u64().unwrap(),
                pid["guard_vector"].as_str().unwrap().to_owned(),
            );
            if key == init_add_key {
                init_add_positions.push(step);
            } else if key == init_lui_key {
                init_lui_positions.push(step);
            }
        }

        let hot_hits = parent_clause_hits.get("zSTORE").copied().unwrap_or(0)
            + parent_clause_hits.get("zBTYPE").copied().unwrap_or(0);
        let cold_hits = parent_clause_hits.get("zADD").copied().unwrap_or(0)
            + parent_clause_hits.get("zLUI").copied().unwrap_or(0);

        result.assert_eq("partA::total_mutations_exact_budget", &artifacts.mutations.len(), &180usize);
        // 两个初始冷类自身（精确 identity）必须各自完成 >= 2 次探底服务！
        result.record(
            "partA::initial_cold_zADD_class_two_probes",
            init_add_positions.len() >= 2,
            "initial (zADD,30,'0') serviced >= 2 times",
            format!("positions={init_add_positions:?}"),
        );
        result.record(
            "partA::initial_cold_zLUI_class_two_probes",
            init_lui_positions.len() >= 2,
            "initial (zLUI,40,'0') serviced >= 2 times",
            format!("positions={init_lui_positions:?}"),
        );
        // 证明在第 2 次探底发生之前，活跃语义类数已经 > 32（此时探底窗口 64 与常规窗口 2*N > 64 真正分离！）
        if init_add_positions.len() >= 2 && init_lui_positions.len() >= 2 {
            let classes_at_add_probe2 = active_classes_before_step[init_add_positions[1]];
            let classes_at_lui_probe2 = active_classes_before_step[init_lui_positions[1]];
            result.record(
                "partA::windows_separated_before_second_probe",
                classes_at_add_probe2 > 32 && classes_at_lui_probe2 > 32,
                "active_classes > 32 before both initial cold classes' 2nd probe",
                format!(
                    "zADD probe2 step={} classes={}, zLUI probe2 step={} classes={}, final_classes={}",
                    init_add_positions[1],
                    classes_at_add_probe2,
                    init_lui_positions[1],
                    classes_at_lui_probe2,
                    seen_classes.len()
                ),
            );
        }
        // 探底完成后，长期预算向热类（含动态派生类）集中。
        result.record(
            "partA::hot_clauses_dominate_long_run_budget",
            hot_hits >= cold_hits * 4,
            format!("hot_hits >= 4 * cold_hits ({})", cold_hits * 4),
            format!("hot_hits={hot_hits}, cold_hits={cold_hits}, by_clause={parent_clause_hits:?}"),
        );
    }

    // --- Part B: workers = 2 确定性门控（零超时容忍，仅阻塞首个冷任务）---
    // 如实限定外部验收范围：验证并发在途无死锁、热任务在冷任务在途期间并发完成、
    // 冷类首次完成前得分恒为 1.0、首次零增益完成且后续轮次推进后明确衰减至 < 1.0。
    {
        let tmp = TempDirGuard::new("sched-inflight-protection");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");

        let (shared, syms) = make_shared_state();
        let base_seed = make_replayable_riscv_seed(0, "zLOAD", 1, 0x0000_b103);

        let (p_add, mut s_add) = build_replayable_path_from_seed(&base_seed, &syms, "zADD", 30, 3, 1);
        let (p_btype, mut s_btype) = build_replayable_path_from_seed(&base_seed, &syms, "zBTYPE", 20, 2, 1);
        let (p_store, mut s_store) = build_replayable_path_from_seed(&base_seed, &syms, "zSTORE", 10, 1, 1);
        s_add.sample_id = 0;
        s_btype.sample_id = 1;
        s_store.sample_id = 2;
        write_jsonl(&corpus_path, &[s_add, s_btype, s_store]);

        // 确定性同步原语：1 个冷类 + 2 个热类 + 2 worker。
        // 仅阻塞首个冷任务；另一 worker 顺序执行第 1 个热任务并入队结果通道后，在进入第 2 个热任务时唤醒冷任务，
        // 借助结果通道 FIFO 顺序确保首个热任务严格先于冷任务被消费并写入 schedule-scores.jsonl，无竞态且超时直接 panic。
        struct InFlightGate {
            cold_first_blocked: AtomicBool,
            cold_currently_inflight: AtomicBool,
            cold_released: Mutex<bool>,
            cold_cv: Condvar,
            hot_completed_while_cold_inflight: AtomicUsize,
            hot_seq: AtomicUsize,
            cold_first_sample_id: Mutex<Option<u64>>,
        }
        let gate = Arc::new(InFlightGate {
            cold_first_blocked: AtomicBool::new(false),
            cold_currently_inflight: AtomicBool::new(false),
            cold_released: Mutex::new(false),
            cold_cv: Condvar::new(),
            hot_completed_while_cold_inflight: AtomicUsize::new(0),
            hot_seq: AtomicUsize::new(0),
            cold_first_sample_id: Mutex::new(None),
        });
        let gate_cb = Arc::clone(&gate);

        let platform = build_mock_platform(
            |_| {},
            MockPlatformRunner::new(move |sample, case, req| {
                let mut res = ExecutionResult::new(req.submit_index, agreeing_observation(sample, case));
                if sample.clause_id == "zADD" {
                    if !gate_cb.cold_first_blocked.swap(true, Ordering::SeqCst) {
                        *gate_cb.cold_first_sample_id.lock().unwrap() = Some(sample.sample_id);
                        gate_cb.cold_currently_inflight.store(true, Ordering::SeqCst);
                        let released = gate_cb.cold_released.lock().unwrap();
                        let (_guard, wait_res) = gate_cb
                            .cold_cv
                            .wait_timeout_while(released, Duration::from_secs(5), |r| !*r)
                            .unwrap();
                        gate_cb.cold_currently_inflight.store(false, Ordering::SeqCst);
                        assert!(!wait_res.timed_out(), "InFlightGate 发生超时，不允许靠超时解除阻塞");
                    }
                    res.parsed_coverage = Some(BTreeMap::new());
                } else {
                    let n = gate_cb.hot_seq.fetch_add(1, Ordering::SeqCst);
                    res.parsed_coverage = Some(BTreeMap::from([(
                        format!("TOP.core.memBlock.lsq.inflight_hot_{n}"),
                        1,
                    )]));
                    // 仅在冷任务确实处于在途阻塞状态时计数；第 2 个热任务进入执行时，第 1 个热任务已发送至结果通道，
                    // 此时唤醒冷任务即可确定性保证冷任务首次完成前已有热任务得分记录落盘。
                    if gate_cb.cold_currently_inflight.load(Ordering::SeqCst) {
                        let done = gate_cb.hot_completed_while_cold_inflight.fetch_add(1, Ordering::SeqCst) + 1;
                        if done >= 2 {
                            *gate_cb.cold_released.lock().unwrap() = true;
                            gate_cb.cold_cv.notify_all();
                        }
                    }
                }
                res
            }),
        );

        let mut options = default_campaign_options(
            output.clone(),
            Some(corpus_path),
            Some(Selection::new(platform, 2).unwrap()),
        );
        options.feedback = "verilator_cov".parse().unwrap();
        options.feedback_mode = FeedbackMode::VectorUarch;
        options.path_jump_mode = PathJumpMode::Off;
        options.budget = Some(18);
        options.random_seed = 42;
        options.fuzz_producers = Some(1);

        run_real_campaign(&options, vec![p_add, p_btype, p_store], &shared, 3)
            .expect("real antistarvation Part B in-flight campaign 必须成功完成");

        let artifacts = CampaignArtifacts::load(&output);
        let cold_first_id = *gate.cold_first_sample_id.lock().unwrap();
        let hot_while_inflight = gate.hot_completed_while_cold_inflight.load(Ordering::SeqCst);

        result.record(
            "partB::cold_first_dispatch_observed",
            cold_first_id.is_some(),
            "Some(sample_id) for cold first dispatch",
            format!("{cold_first_id:?}"),
        );
        result.record(
            "partB::hot_completed_while_cold_inflight",
            hot_while_inflight >= 1,
            "hot_completed_while_cold_inflight >= 1 (strictly while cold blocked)",
            format!("{hot_while_inflight}"),
        );
        result.record(
            "partB::schedule_scores_recorded",
            !artifacts.schedule_scores.is_empty(),
            "schedule-scores.jsonl non-empty",
            format!("{} rows", artifacts.schedule_scores.len()),
        );

        let cold_first_id = cold_first_id.unwrap();
        // 按真实 ledger 完成顺序确认至少有热样本在冷类首次完成前或并行完成，并核对得分曲线：
        // 首次冷类完成前的分数记录恒等于 1.0；冷类首次零增益完成且后续轮次推进后分数明确衰减至 < 1.0。
        let cold_score_pos = artifacts
            .schedule_scores
            .iter()
            .position(|row| row["begin"].as_u64() == Some(cold_first_id));
        if let Some(pos) = cold_score_pos {
            let pre_scores: Vec<f64> = artifacts.schedule_scores[..pos]
                .iter()
                .map(|row| row["scores"][0].as_f64().unwrap())
                .collect();
            let post_scores: Vec<f64> = artifacts.schedule_scores[pos..]
                .iter()
                .map(|row| row["scores"][0].as_f64().unwrap())
                .collect();
            result.record(
                "partB::cold_score_unit_until_first_completion",
                !pre_scores.is_empty() && pre_scores.iter().all(|&s| (s - 1.0).abs() < 1e-12),
                "all scores strictly before cold first completion == 1.0",
                format!("cold_first_id={cold_first_id}, pre_scores={pre_scores:?}"),
            );
            result.record(
                "partB::post_completion_zero_gain_cold_decays",
                post_scores.iter().any(|&s| s < 1.0 - 1e-9),
                "at least one score at/after cold first completion < 1.0",
                format!("{post_scores:?}"),
            );
        } else {
            // 若首次冷类完成时分数未变化而未写新行，仍须验证最早记录为 1.0 且后续确实衰减到 < 1.0。
            let all_scores: Vec<f64> = artifacts
                .schedule_scores
                .iter()
                .map(|row| row["scores"][0].as_f64().unwrap())
                .collect();
            result.record(
                "partB::cold_score_starts_unit_and_decays_after_completion",
                all_scores.first().is_some_and(|&s| (s - 1.0).abs() < 1e-12)
                    && all_scores.iter().any(|&s| s < 1.0 - 1e-9),
                "first score == 1.0 and later scores decay < 1.0",
                format!("{all_scores:?}"),
            );
        }
    }

    result.assert_all_passed();
}

/// P1-4：固定随机流 + 单生产者真实 campaign 验证 `Off` / `Near75Far25` / `Near75Far25Guided`。
pub fn test_real_campaign_path_jump_75_25_and_guided_throttle() {
    let (shared, _syms) = make_shared_state();

    let run_mode = |mode: PathJumpMode, tag: &str| -> CampaignArtifacts {
        let tmp = TempDirGuard::new(tag);
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");

        let paths = vec![
            build_symbolic_path("zLOAD", 10, 1, Terminal::Normal, 2),
            build_symbolic_path("zLOAD", 20, 2, Terminal::Normal, 1),
            build_symbolic_path("zSTORE", 30, 3, Terminal::Normal, 1),
        ];
        let seed = make_symbolic_seed(0, "zLOAD", 10, 1, 2, 0, 0);
        write_jsonl(&corpus_path, &[seed]);

        let mut options = default_campaign_options(output.clone(), Some(corpus_path), None);
        options.scenario = "dag-jump-ext".into();
        options.random_seed = 42;
        options.budget = Some(60);
        options.fuzz_producers = Some(1);
        options.path_jump_mode = mode;
        options.feedback = FeedbackSelection::None;

        run_real_campaign(&options, paths, &shared, 1)
            .unwrap_or_else(|e| panic!("path_jump mode {tag} 运行失败：{e}"));
        CampaignArtifacts::load(&output)
    };

    let mut result = ScenarioResult::new("real_campaign_path_jump_75_25_and_guided_throttle");

    let off = run_mode(PathJumpMode::Off, "pj-off");
    result.assert_eq("off::mutations_non_empty_exact_60", &off.mutations.len(), &60usize);
    result.assert_eq(
        "off::newly_discovered_paths",
        &off.feedback_summary["path_jump"]["newly_discovered_paths"].as_u64().unwrap(),
        &0u64,
    );
    result.assert_eq(
        "off::dynamically_admitted_classes",
        &off.feedback_summary["path_jump"]["dynamically_admitted_classes"].as_u64().unwrap(),
        &0u64,
    );
    let off_only_initial = off
        .mutations
        .iter()
        .all(|m| m["actual_identity"]["path_signature"] == 10 && m["actual_identity"]["guard_vector"] == "00");
    result.record(
        "off::stays_on_initial_class",
        off_only_initial,
        "all 60 mutations on (10, 00)",
        format!("{off_only_initial}"),
    );

    let on = run_mode(PathJumpMode::Near75Far25, "pj-75-25");
    let near_count = on.statistics["dag-jump-ext/near_jump"]["total"].as_u64().unwrap_or(0);
    let far_count = on.statistics["dag-jump-ext/far_jump"]["total"].as_u64().unwrap_or(0);
    result.assert_eq("near75_far25::exact_near_far_counts", &(near_count, far_count), &(47u64, 13u64));
    result.assert_eq(
        "near75_far25::newly_discovered_paths",
        &on.feedback_summary["path_jump"]["newly_discovered_paths"].as_u64().unwrap(),
        &2u64,
    );
    result.assert_eq(
        "near75_far25::dynamically_admitted_classes",
        &on.feedback_summary["path_jump"]["dynamically_admitted_classes"].as_u64().unwrap(),
        &7u64,
    );
    let visited_clauses_sigs: BTreeSet<(String, u64)> = on
        .mutations
        .iter()
        .map(|m| {
            (
                m["actual_identity"]["clause_id"].as_str().unwrap().to_owned(),
                m["actual_identity"]["path_signature"].as_u64().unwrap(),
            )
        })
        .collect();
    result.assert_eq(
        "near75_far25::visited_all_3_paths",
        &visited_clauses_sigs,
        &BTreeSet::from([("zLOAD".into(), 10), ("zLOAD".into(), 20), ("zSTORE".into(), 30)]),
    );

    let guided = run_mode(PathJumpMode::Near75Far25Guided, "pj-guided");
    let throttled = guided.feedback_summary["path_jump"]["hscheduler_throttled_pulls"].as_u64().unwrap_or(0);
    let guided_near = guided.statistics["dag-jump-ext/near_jump"]["total"].as_u64().unwrap_or(0);
    let guided_far = guided.statistics["dag-jump-ext/far_jump"]["total"].as_u64().unwrap_or(0);
    let expected_throttled = if cfg!(feature = "fuzz-structured-mut") { 44u64 } else { 41u64 };
    result.assert_eq("guided::exact_throttled_pulls", &throttled, &expected_throttled);
    result.assert_eq("guided::exact_near_far_counts", &(guided_near, guided_far), &(35u64, 25u64));

    result.assert_all_passed();
}
