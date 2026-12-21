//! 领域 1：统一调度防饿死与路径跳转 75/25 真实派发（P0-2 + P1-1 + P1-4）。
//! - 彻底删除测试侧第二套调度生命周期循环；
//! - Part A：扩大热路径守卫位至 6 位（动态类数远超 32，使 `2 * counts.len() > 64`，在数学上真正分离探底窗口 64 与常规窗口），
//!   精确验证两个冷子句各自完成 `>= 2` 次探底且长期预算向热类（含动态派生类）集中；
//! - Part B：配置 `workers = 2` 与确定性门控，将冷类首次派发保持在途，同时放行热类完成推进轮次，
//!   读取 `schedule-scores.jsonl` 验证在途期间冷类绝不提前衰减（得分恒为 `1.0`），仅在首次零增益完成回传并继续推进轮次后才开始衰减；
//! - Part C：固定随机流 + 单生产者真实 campaign 精确锁定 `Off` / `Near75Far25` / `Near75Far25Guided` 的派发计数与节流次数。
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

/// P0-2 + P1-1（Part A）：窗口数学分离（动态类数 > 32 -> 常规窗口 `2*N > 64` vs 探底窗口 64）、
/// 两个冷子句各自完成 `>= 2` 次探底、以及探底完成后长期预算向热类（含动态派生类）集中。
pub fn test_real_campaign_antistarvation_and_probe_lifecycle() {
    let mut result = ScenarioResult::new("real_campaign_antistarvation_and_probe_lifecycle");

    // --- Part A: 6-guard 热路径动态扩充超过 32 个类，分离探底窗口(64)与常规窗口(2*N > 64) ---
    {
        let tmp = TempDirGuard::new("sched-antistarvation-window-sep");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");

        let (shared, syms) = make_shared_state();
        let base_seed = make_replayable_riscv_seed(0, "zLOAD", 1, 0x0000_b103);

        // 2 个热子句各带 6 个守卫位（单路径可达 64 类，合计可达 128 个动态热类 >> 32），
        // 2 个冷子句各带 1 个守卫位且零覆盖增益。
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
        options.feedback = FeedbackSelection::All;
        options.feedback_mode = FeedbackMode::VectorUarch;
        options.path_jump_mode = PathJumpMode::Near75Far25;
        options.budget = Some(180);
        options.random_seed = 42;
        options.fuzz_producers = Some(1);

        run_real_campaign(&options, vec![p_store, p_btype, p_add, p_lui], &shared, 1)
            .expect("real antistarvation Part A campaign 必须成功完成");

        let artifacts = CampaignArtifacts::load(&output);

        // 按父子句归属统计全部派发次数（包含初始类与所有动态派生类）。
        let mut parent_clause_hits: BTreeMap<String, usize> = BTreeMap::new();
        let mut cold_service_positions: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for (step, row) in artifacts.mutations.iter().enumerate() {
            let clause = row["parent_clause_id"].as_str().unwrap().to_owned();
            *parent_clause_hits.entry(clause.clone()).or_default() += 1;
            if clause == "zADD" || clause == "zLUI" {
                cold_service_positions.entry(clause).or_default().push(step);
            }
        }

        let hot_hits = parent_clause_hits.get("zSTORE").copied().unwrap_or(0)
            + parent_clause_hits.get("zBTYPE").copied().unwrap_or(0);
        let add_hits = parent_clause_hits.get("zADD").copied().unwrap_or(0);
        let lui_hits = parent_clause_hits.get("zLUI").copied().unwrap_or(0);
        let cold_hits = add_hits + lui_hits;

        let dynamic_classes =
            artifacts.feedback_summary["path_jump"]["dynamically_admitted_classes"].as_u64().unwrap_or(0);
        let total_classes = 4 + dynamic_classes;

        result.assert_eq("partA::total_mutations_exact_budget", &artifacts.mutations.len(), &180usize);
        // 1. 数学上真正分离两种窗口：总类数 > 32，使常规窗口 2 * counts.len() > 64 = initial_overdue_window()
        result.record(
            "partA::windows_mathematically_separated",
            total_classes > 32,
            "total_classes = 4 + dynamically_admitted_classes > 32 (so 2*N > 64)",
            format!("total_classes={total_classes} (dynamic={dynamic_classes})"),
        );
        // 2. 两个冷子句均完成 >= 2 次探底（MIN_PROBE_COUNT = 2），不再放过 1 次探底！
        result.record(
            "partA::cold_zADD_completed_two_probes",
            add_hits >= 2,
            "zADD hits >= 2 (MIN_PROBE_COUNT)",
            format!("add_hits={add_hits}, positions={:?}", cold_service_positions.get("zADD")),
        );
        result.record(
            "partA::cold_zLUI_completed_two_probes",
            lui_hits >= 2,
            "zLUI hits >= 2 (MIN_PROBE_COUNT)",
            format!("lui_hits={lui_hits}, positions={:?}", cold_service_positions.get("zLUI")),
        );
        // 3. 长期预算向热类（含动态派生类）集中，冷类完成探底后不再高频抢占热点预算
        result.record(
            "partA::hot_clauses_dominate_long_run_budget",
            hot_hits >= cold_hits * 4,
            format!("hot_hits >= 4 * cold_hits ({})", cold_hits * 4),
            format!("hot_hits={hot_hits}, cold_hits={cold_hits}, by_clause={parent_clause_hits:?}"),
        );
    }

    // --- Part B: workers = 2 确定性门控验证“首次派发在途保护（不提前衰减）+ 首次零增益完成后开始衰减” ---
    {
        let tmp = TempDirGuard::new("sched-inflight-protection");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");

        let (shared, syms) = make_shared_state();
        let base_seed = make_replayable_riscv_seed(0, "zLOAD", 1, 0x0000_b103);

        // 1 个冷类 zADD（排序后 class_id = 0）+ 1 个热类 zSTORE（排序后 class_id = 1），不启用 path_jump 保持 2 类确定。
        let (p_add, mut s_add) = build_replayable_path_from_seed(&base_seed, &syms, "zADD", 30, 3, 1);
        let (p_store, mut s_store) = build_replayable_path_from_seed(&base_seed, &syms, "zSTORE", 10, 1, 1);
        s_add.sample_id = 0;
        s_store.sample_id = 1;
        write_jsonl(&corpus_path, &[s_add, s_store]);

        // 确定性同步原语：当 zADD 首次进入 execute 时阻塞保持在途；等 zSTORE 在另一 worker 完成 >= 2 次后再放行 zADD。
        struct InFlightGate {
            cold_entered: AtomicBool,
            cold_released: Mutex<bool>,
            cold_cv: Condvar,
            hot_completed_while_cold_inflight: AtomicUsize,
            hot_seq: AtomicUsize,
            cold_first_sample_id: Mutex<Option<u64>>,
        }
        let gate = Arc::new(InFlightGate {
            cold_entered: AtomicBool::new(false),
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
                    if !gate_cb.cold_entered.swap(true, Ordering::SeqCst) {
                        *gate_cb.cold_first_sample_id.lock().unwrap() = Some(sample.sample_id);
                    }
                    // 在热类完成 >= 2 次之前，所有 zADD 派发均保持在途，防止第二次 zADD 抢先完成回传。
                    let released = gate_cb.cold_released.lock().unwrap();
                    if !*released {
                        let _ = gate_cb.cold_cv.wait_timeout_while(released, Duration::from_secs(3), |r| !*r);
                    }
                    res.parsed_coverage = Some(BTreeMap::new());
                } else {
                    let n = gate_cb.hot_seq.fetch_add(1, Ordering::SeqCst);
                    res.parsed_coverage = Some(BTreeMap::from([(
                        format!("TOP.core.memBlock.lsq.inflight_hot_{n}"),
                        1,
                    )]));
                    if gate_cb.cold_entered.load(Ordering::SeqCst) {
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
        // 只启用 verilator_cov，确保冷类 zADD 为纯零增益（energy = 0.0），在途得分精确恒为 1.0，完成后才从 1.0 衰减。
        options.feedback = "verilator_cov".parse().unwrap();
        options.feedback_mode = FeedbackMode::VectorUarch;
        options.path_jump_mode = PathJumpMode::Off;
        options.budget = Some(16);
        options.random_seed = 42;
        options.fuzz_producers = Some(1);

        run_real_campaign(&options, vec![p_add, p_store], &shared, 2)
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
            hot_while_inflight >= 2,
            "hot_completed_while_cold_inflight >= 2",
            format!("{hot_while_inflight}"),
        );
        result.record(
            "partB::schedule_scores_recorded",
            !artifacts.schedule_scores.is_empty(),
            "schedule-scores.jsonl non-empty",
            format!("{} rows", artifacts.schedule_scores.len()),
        );

        // schedule-scores.jsonl 按真实完成回传顺序追加：
        // 1) 在 begin == cold_first_id 之前写入的每一行均发生在冷类首次派发在途期间 -> scores[0] 精确恒为 1.0；
        // 2) 在 begin == cold_first_id 之后写入的行发生在冷类首次零增益完成回传之后 -> scores[0] 随轮次推进真正衰减（< 1.0）。
        let cold_first_id = cold_first_id.unwrap();
        let cold_complete_pos = artifacts
            .schedule_scores
            .iter()
            .position(|row| row["begin"].as_u64() == Some(cold_first_id))
            .expect("schedule-scores.jsonl 必须包含冷类首次完成的记录");
        let inflight_scores: Vec<f64> = artifacts.schedule_scores[..cold_complete_pos]
            .iter()
            .map(|row| row["scores"][0].as_f64().unwrap())
            .collect();
        let post_complete_scores: Vec<f64> = artifacts.schedule_scores[cold_complete_pos + 1..]
            .iter()
            .map(|row| row["scores"][0].as_f64().unwrap())
            .collect();
        result.record(
            "partB::inflight_cold_never_prematurely_decayed",
            !inflight_scores.is_empty() && inflight_scores.iter().all(|&s| (s - 1.0).abs() < 1e-12),
            "non-empty pre-completion scores all == 1.0",
            format!("cold_first_id={cold_first_id}, inflight_scores={inflight_scores:?}"),
        );
        result.record(
            "partB::post_completion_zero_gain_cold_decays",
            post_complete_scores.iter().any(|&s| s < 1.0 - 1e-9),
            "at least one post-completion score < 1.0",
            format!("{post_complete_scores:?}"),
        );
    }

    result.assert_all_passed();
}

/// P1-4：固定随机流 + 单生产者真实 campaign 验证 `Off` / `Near75Far25` / `Near75Far25Guided`：
/// - `Off` 严格停留在初始单类且 `mutations.len() == 60`（非空）；
/// - `Near75Far25` 精确锁定 `(near_count, far_count)` 与全部 8 个语义类动态准入；
/// - `Near75Far25Guided` 精确锁定近跳停滞节流次数 `hscheduler_throttled_pulls` 与 `(guided_near, guided_far)`。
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

    // 1. Off: 必须产出精确 60 条变异且全部停留在初始单类 (zLOAD, 10, "00")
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

    // 2. Near75Far25: 固定随机流精确锁定 (near_count, far_count) = (47, 13) 与全部 8 个语义类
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

    // 3. Near75Far25Guided: 固定随机流精确锁定节流次数与 (guided_near, guided_far) = (35, 25)
    let guided = run_mode(PathJumpMode::Near75Far25Guided, "pj-guided");
    let throttled = guided.feedback_summary["path_jump"]["hscheduler_throttled_pulls"].as_u64().unwrap_or(0);
    let guided_near = guided.statistics["dag-jump-ext/near_jump"]["total"].as_u64().unwrap_or(0);
    let guided_far = guided.statistics["dag-jump-ext/far_jump"]["total"].as_u64().unwrap_or(0);
    let expected_throttled = if cfg!(feature = "fuzz-structured-mut") { 44u64 } else { 41u64 };
    result.assert_eq("guided::exact_throttled_pulls", &throttled, &expected_throttled);
    result.assert_eq("guided::exact_near_far_counts", &(guided_near, guided_far), &(35u64, 25u64));

    result.assert_all_passed();
}
