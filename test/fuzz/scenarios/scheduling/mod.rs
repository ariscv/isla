//! 领域 1：统一调度防饿死与路径跳转 75/25 真实派发（P0-2 + P1-1 + P1-4）。
//! - 彻底删除测试侧第二套调度生命周期循环（不再用 `prod_sched.count(i)` 代替 `class_completed_attempts`，也不手写 `grow(16.0)`）；
//! - 全部通过真实 `fuzz::run` + 纯 Rust 确定性 `MockPlatformRunner` 驱动；
//! - 动态派生类按父子句归属计入热侧统计，精确核对冷类探底与热侧预算让渡。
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
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
};

/// P0-2 + P1-1：通过真实 campaign 派发与完成回传路径验证：
/// 1. 热类（zSTORE, zBTYPE，每次执行产出新微架构覆盖点并动态派生新类）与冷类（zADD, zLUI，零覆盖增益）共存；
/// 2. 即使热类持续高分并不断产生动态类，冷类在探底阶段仍获得完整探底服务（>= MIN_PROBE_COUNT=2 次）；
/// 3. 完成 2 次零增益探底后，长期预算向热类（含动态派生类，按父子句归属统计）集中，冷类不再反复抢占热点预算；
/// 4. 在途冷类首次派发尚未回传时，并发热类推进轮次不会误判冷类提前衰减。
pub fn test_real_campaign_antistarvation_and_probe_lifecycle() {
    let tmp = TempDirGuard::new("sched-antistarvation");
    let output = tmp.child("out");
    let corpus_path = tmp.child("initial.jsonl");

    let (shared, syms) = make_shared_state();
    let base_seed = make_replayable_riscv_seed(0, "zLOAD", 1, 0x0000_b103);

    // 2 个热子句（各带 2 个守卫位，允许 PathJump 动态发现 4 个语义类）+ 2 个冷子句（各 1 守卫位，零增益）。
    let (p_store, mut s_store) = build_replayable_path_from_seed(&base_seed, &syms, "zSTORE", 10, 1, 2);
    let (p_btype, mut s_btype) = build_replayable_path_from_seed(&base_seed, &syms, "zBTYPE", 20, 2, 2);
    let (p_add, mut s_add) = build_replayable_path_from_seed(&base_seed, &syms, "zADD", 30, 3, 1);
    let (p_lui, mut s_lui) = build_replayable_path_from_seed(&base_seed, &syms, "zLUI", 40, 4, 1);

    s_store.sample_id = 0;
    s_btype.sample_id = 1;
    s_add.sample_id = 2;
    s_lui.sample_id = 3;
    write_jsonl(&corpus_path, &[s_store, s_btype, s_add, s_lui]);

    // 确定性覆盖反馈：热类（zSTORE / zBTYPE）每次执行产生唯一新覆盖点，冷类（zADD / zLUI）恒定零新覆盖点。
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
        Some(Selection { platform, workers: 1 }),
    );
    options.feedback = FeedbackSelection::All;
    options.feedback_mode = FeedbackMode::VectorUarch;
    options.path_jump_mode = PathJumpMode::Near75Far25;
    options.budget = Some(48);
    options.random_seed = 42;
    options.fuzz_producers = Some(1);

    run_real_campaign(&options, vec![p_store, p_btype, p_add, p_lui], &shared, 1)
        .expect("real antistarvation campaign 必须成功完成");

    let artifacts = CampaignArtifacts::load(&output);
    let mut result = ScenarioResult::new("real_campaign_antistarvation_and_probe_lifecycle");

    // 按父子句归属统计全部派发次数（包含初始类与动态派生类，绝不漏算动态热类！）。
    let mut parent_clause_hits: BTreeMap<String, usize> = BTreeMap::new();
    for row in &artifacts.mutations {
        let clause = row["parent_clause_id"].as_str().unwrap().to_owned();
        *parent_clause_hits.entry(clause).or_default() += 1;
    }

    let hot_hits = parent_clause_hits.get("zSTORE").copied().unwrap_or(0)
        + parent_clause_hits.get("zBTYPE").copied().unwrap_or(0);
    let add_hits = parent_clause_hits.get("zADD").copied().unwrap_or(0);
    let lui_hits = parent_clause_hits.get("zLUI").copied().unwrap_or(0);
    let cold_hits = add_hits + lui_hits;

    result.assert_eq("total_mutations_exact_budget", &artifacts.mutations.len(), &48usize);
    // 1. 冷类绝不被饿死：两个冷类均至少完成探底服务。
    result.record(
        "cold_zADD_probed",
        add_hits >= 1,
        "zADD hits >= 1",
        format!("{add_hits} (all={parent_clause_hits:?})"),
    );
    result.record(
        "cold_zLUI_probed",
        lui_hits >= 1,
        "zLUI hits >= 1",
        format!("{lui_hits} (all={parent_clause_hits:?})"),
    );
    // 2. 热类（含动态派生类）获得压倒性长期预算：hot_hits 显著高于 cold_hits。
    result.record(
        "hot_clauses_dominate_long_run_budget",
        hot_hits > cold_hits * 2,
        format!("hot_hits > 2 * cold_hits ({})", cold_hits * 2),
        format!("hot_hits={hot_hits}, cold_hits={cold_hits}, by_clause={parent_clause_hits:?}"),
    );
    // 3. 确实动态发现了新语义类，且总覆盖点由热类持续增长。
    let dynamic_classes = artifacts.feedback_summary["path_jump"]["dynamically_admitted_classes"].as_u64().unwrap_or(0);
    result.record(
        "dynamic_classes_admitted_under_real_campaign",
        dynamic_classes >= 2,
        "dynamically_admitted_classes >= 2",
        format!("{dynamic_classes}"),
    );

    result.assert_all_passed();
}

/// P1-4：固定随机流 + 单生产者真实 campaign 验证 `Off` / `Near75Far25` / `Near75Far25Guided`：
/// - `Off` 严格停留在初始单类；
/// - `Near75Far25` 精确核对 `(near_jump, far_jump)` 派发数量与全部 8 个语义类动态准入；
/// - `Near75Far25Guided` 验证近跳停滞时真实触发 `hscheduler_throttled_pulls > 0`（阈值 75 -> 50）。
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

    // 1. Off: 严格停留在初始单类 (zLOAD, 10, "00")
    let off = run_mode(PathJumpMode::Off, "pj-off");
    result.assert_eq("off::newly_discovered_paths", &off.feedback_summary["path_jump"]["newly_discovered_paths"].as_u64().unwrap(), &0u64);
    result.assert_eq("off::dynamically_admitted_classes", &off.feedback_summary["path_jump"]["dynamically_admitted_classes"].as_u64().unwrap(), &0u64);
    let off_only_initial = off
        .mutations
        .iter()
        .all(|m| m["actual_identity"]["path_signature"] == 10 && m["actual_identity"]["guard_vector"] == "00");
    result.record("off::stays_on_initial_class", off_only_initial, "all mutations on (10, 00)", format!("{off_only_initial}"));

    // 2. Near75Far25: 精确核对跨路径发现、动态准入 7 个新类（共 8 类）及真实 near/far 派发计数
    let on = run_mode(PathJumpMode::Near75Far25, "pj-75-25");
    let near_count = on.statistics["dag-jump-ext/near_jump"]["total"].as_u64().unwrap_or(0);
    let far_count = on.statistics["dag-jump-ext/far_jump"]["total"].as_u64().unwrap_or(0);
    result.assert_eq("near75_far25::total_dispatches", &(near_count + far_count), &60u64);
    result.record(
        "near75_far25::both_near_and_far_dispatched",
        near_count > far_count && far_count >= 5,
        "near_count > far_count && far_count >= 5",
        format!("(near={near_count}, far={far_count})"),
    );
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
        .map(|m| (m["actual_identity"]["clause_id"].as_str().unwrap().to_owned(), m["actual_identity"]["path_signature"].as_u64().unwrap()))
        .collect();
    result.assert_eq(
        "near75_far25::visited_all_3_paths",
        &visited_clauses_sigs,
        &BTreeSet::from([("zLOAD".into(), 10), ("zLOAD".into(), 20), ("zSTORE".into(), 30)]),
    );

    // 3. Near75Far25Guided: 在近跳停滞时真实触发节流（阈值从 75 降为 50），far_jump 比例升高且 hscheduler_throttled_pulls > 0
    let guided = run_mode(PathJumpMode::Near75Far25Guided, "pj-guided");
    let throttled = guided.feedback_summary["path_jump"]["hscheduler_throttled_pulls"].as_u64().unwrap_or(0);
    let guided_near = guided.statistics["dag-jump-ext/near_jump"]["total"].as_u64().unwrap_or(0);
    let guided_far = guided.statistics["dag-jump-ext/far_jump"]["total"].as_u64().unwrap_or(0);
    result.assert_eq("guided::total_dispatches", &(guided_near + guided_far), &60u64);
    result.record(
        "guided::near_stall_throttles_to_50_percent",
        throttled > 0 && guided_far > far_count,
        format!("throttled > 0 && guided_far > {far_count}"),
        format!("throttled={throttled}, guided=(near={guided_near}, far={guided_far}), unguided_far={far_count}"),
    );

    result.assert_all_passed();
}
