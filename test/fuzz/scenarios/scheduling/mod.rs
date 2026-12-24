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
use isla::isarch::resident::{ClauseCoverage, PathPositionSemantics};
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

        // 2 个热子句各带 6 个守卫位（可达 128 个动态热类 >> 32），
        // 2 个冷子句各带 3 个守卫位且零覆盖增益（近跳 1..=2 位与远跳 >=3 位均优先同路径翻守卫，
        // 避免冷父类跨子句跳到热目标窃取覆盖增益，从而严格保持冷父类全程零增益）。
        let (p_store, mut s_store) = build_replayable_path_from_seed(&base_seed, &syms, "zSTORE", 10, 1, 6);
        let (p_btype, mut s_btype) = build_replayable_path_from_seed(&base_seed, &syms, "zBTYPE", 20, 2, 6);
        let (p_add, mut s_add) = build_replayable_path_from_seed(&base_seed, &syms, "zADD", 30, 3, 3);
        let (p_lui, mut s_lui) = build_replayable_path_from_seed(&base_seed, &syms, "zLUI", 40, 4, 3);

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

        let mut options =
            default_campaign_options(output.clone(), Some(corpus_path), Some(Selection::new(platform, 1).unwrap()));
        // 仅启用 verilator_cov + Near75Far25：两条 6 守卫位热路径迅速产生 >> 32 个动态类，
        // 同时两条 3 守卫位冷路径在近/远跳均停留在冷路径内部，严格验证冷父类全程零增益。
        options.feedback = "verilator_cov".parse().unwrap();
        options.feedback_mode = FeedbackMode::VectorUarch;
        options.path_jump_mode = PathJumpMode::Near75Far25;
        options.budget = Some(180);
        options.random_seed = 42;
        options.fuzz_producers = Some(1);

        let mut paths = vec![p_store, p_btype, p_add, p_lui];
        for path in &mut paths {
            path.coverage = ClauseCoverage::complete(1);
            path.coverage.position = PathPositionSemantics::Fixed { pc: 0x8000_1000 };
        }
        run_real_campaign(&options, paths, &shared, 1).expect("real antistarvation Part A campaign 必须成功完成");

        let artifacts = CampaignArtifacts::load(&output);

        // 1. 建立 sample_id -> (parent_clause_id, parent_identity) 与 sample_id -> feedback_observation 索引。
        let mut parent_by_sample: BTreeMap<u64, (String, (String, u64, String))> = BTreeMap::new();
        for row in &artifacts.mutations {
            let sid = row["sample_id"].as_u64().unwrap();
            let p_clause = row["parent_clause_id"].as_str().unwrap().to_owned();
            let pid = &row["parent_corpus_entry"]["identity"];
            let p_key = (
                pid["clause_id"].as_str().unwrap().to_owned(),
                pid["path_signature"].as_u64().unwrap(),
                pid["guard_vector"].as_str().unwrap().to_owned(),
            );
            parent_by_sample.insert(sid, (p_clause, p_key));
        }
        let obs_by_sample: BTreeMap<u64, &serde_json::Value> =
            artifacts.feedback_observations.iter().map(|row| (row["sample_id"].as_u64().unwrap(), row)).collect();

        // 2. 从 corpus-added.jsonl 提取每个动态准入语义类首次进入语料池的 sample_id，
        //    证明活跃类不仅在 ledger 出现，而且已真实准入并激活于调度器。
        let initial_classes: BTreeSet<(String, u64, String)> = BTreeSet::from([
            ("zSTORE".into(), 10, "000000".into()),
            ("zBTYPE".into(), 20, "000000".into()),
            ("zADD".into(), 30, "000".into()),
            ("zLUI".into(), 40, "000".into()),
        ]);
        let mut first_admitted_sid: BTreeMap<(String, u64, String), u64> = BTreeMap::new();
        for row in &artifacts.corpus_added {
            let sid = row["sample_id"].as_u64().unwrap();
            let id = &row["identity"];
            let key = (
                id["clause_id"].as_str().unwrap().to_owned(),
                id["path_signature"].as_u64().unwrap(),
                id["guard_vector"].as_str().unwrap().to_owned(),
            );
            if !initial_classes.contains(&key) {
                first_admitted_sid.entry(key).and_modify(|e| *e = (*e).min(sid)).or_insert(sid);
            }
        }
        // 单生产者 + 单 worker 下 prepared_capacity(1, 1) == 1，最大在途+预取管道深度不超过 3；
        // 因此任意满足 admitted_sid + 4 <= target_sid 的动态类，必然在 target_sid 派发之前已提交并激活。
        let active_classes_before_dispatch = |target_sid: u64| -> usize {
            let admitted_before = first_admitted_sid
                .values()
                .filter(|&&admitted_sid| admitted_sid.saturating_add(4) <= target_sid)
                .count();
            initial_classes.len() + admitted_before
        };

        // 3. 按 ledger.jsonl 真实完成顺序统计：
        //    - 两个初始冷类自身（精确 parent_identity）的完成位置与 sample_id；
        //    - 严格验证每一个冷父类样本的实际反馈增益（new_coverage == 0 && !new_bug）均为 0。
        let init_add_key = ("zADD".to_owned(), 30u64, "000".to_owned());
        let init_lui_key = ("zLUI".to_owned(), 40u64, "000".to_owned());
        let mut init_add_events: Vec<(usize, u64)> = Vec::new();
        let mut init_lui_events: Vec<(usize, u64)> = Vec::new();
        let mut cold_parent_nonzero_gain_sids: Vec<u64> = Vec::new();

        for (ledger_pos, row) in artifacts.ledger.iter().enumerate() {
            let sid = row["sample_id"].as_u64().unwrap();
            let (p_clause, p_key) =
                parent_by_sample.get(&sid).unwrap_or_else(|| panic!("ledger sample_id={sid} 缺失于 mutations.jsonl"));
            if p_clause == "zADD" || p_clause == "zLUI" {
                let obs = obs_by_sample
                    .get(&sid)
                    .unwrap_or_else(|| panic!("ledger sample_id={sid} 缺失于 feedback-observations.jsonl"));
                let new_cov = obs["new_coverage"].as_u64().unwrap();
                let new_bug = obs["new_bug"].as_bool().unwrap();
                if new_cov != 0 || new_bug {
                    cold_parent_nonzero_gain_sids.push(sid);
                }
            }
            if *p_key == init_add_key {
                init_add_events.push((ledger_pos, sid));
            } else if *p_key == init_lui_key {
                init_lui_events.push((ledger_pos, sid));
            }
        }

        result.assert_eq("partA::total_mutations_exact_budget", &artifacts.mutations.len(), &180usize);
        result.assert_eq("partA::total_ledger_exact_budget", &artifacts.ledger.len(), &180usize);
        result.record(
            "partA::cold_parents_strictly_zero_feedback_gain",
            cold_parent_nonzero_gain_sids.is_empty(),
            "every sample with cold parent has new_coverage == 0 && !new_bug",
            format!("nonzero_sids={cold_parent_nonzero_gain_sids:?}"),
        );
        result.record(
            "partA::initial_cold_zADD_class_two_probes",
            init_add_events.len() >= 2,
            "initial (zADD,30,'0') serviced >= 2 times",
            format!("events(ledger_pos,sample_id)={init_add_events:?}"),
        );
        result.record(
            "partA::initial_cold_zLUI_class_two_probes",
            init_lui_events.len() >= 2,
            "initial (zLUI,40,'0') serviced >= 2 times",
            format!("events(ledger_pos,sample_id)={init_lui_events:?}"),
        );

        // 4. 排除未形成完成记录的丢弃派发（确保第 2 次完成记录即对应调度器第 2 次探底派发），
        //    按 corpus-added.jsonl 准入 sample_id 与冷类第 2 次派发 sample_id 证明窗口分离（活跃类 > 32），
        //    并独立验证“两个冷类均完成第 2 次探底之后”的非空后缀区间长期预算向热类集中（>= 80% 且 >= 4x）。
        let near_dispatches = artifacts.feedback_summary["path_jump"]["near_jump_dispatches"]
            .as_u64()
            .expect("path_jump.near_jump_dispatches 必须存在");
        let far_dispatches = artifacts.feedback_summary["path_jump"]["far_jump_dispatches"]
            .as_u64()
            .expect("path_jump.far_jump_dispatches 必须存在");
        let within_dispatches = artifacts.feedback_summary["path_jump"]["within_class_dispatches"].as_u64().unwrap();
        result.assert_eq(
            "partA::no_dropped_dispatches_before_ledger",
            &(near_dispatches + far_dispatches + within_dispatches, artifacts.ledger.len() as u64),
            &(180u64, 180u64),
        );
        if init_add_events.len() >= 2 && init_lui_events.len() >= 2 {
            let (add_pos2, add_sid2) = init_add_events[1];
            let (lui_pos2, lui_sid2) = init_lui_events[1];
            let active_at_add_probe2 = active_classes_before_dispatch(add_sid2);
            let active_at_lui_probe2 = active_classes_before_dispatch(lui_sid2);
            result.record(
                "partA::windows_separated_before_second_probe_dispatch",
                active_at_add_probe2 > 32 && active_at_lui_probe2 > 32,
                "admitted active classes (with sample_id + 4 <= probe2_sid) > 32 before both 2nd probes",
                format!(
                    "zADD probe2=(pos={add_pos2},sid={add_sid2}) active={active_at_add_probe2}, \
                     zLUI probe2=(pos={lui_pos2},sid={lui_sid2}) active={active_at_lui_probe2}, \
                     total_admitted_classes={}",
                    initial_classes.len() + first_admitted_sid.len()
                ),
            );

            let after_probes_idx = add_pos2.max(lui_pos2) + 1;
            let suffix = &artifacts.ledger[after_probes_idx..];
            let mut hot_after = 0usize;
            let mut cold_after = 0usize;
            for row in suffix {
                let sid = row["sample_id"].as_u64().unwrap();
                let (p_clause, _) = &parent_by_sample[&sid];
                if p_clause == "zSTORE" || p_clause == "zBTYPE" {
                    hot_after += 1;
                } else {
                    cold_after += 1;
                }
            }
            result.record(
                "partA::post_probe_suffix_non_empty",
                suffix.len() >= 30,
                "post-probe suffix length >= 30",
                format!("after_probes_idx={after_probes_idx}, suffix_len={}", suffix.len()),
            );
            result.record(
                "partA::hot_clauses_dominate_post_probe_suffix",
                !suffix.is_empty() && hot_after * 100 >= suffix.len() * 80 && hot_after >= cold_after * 4,
                "post-probe suffix hot_after >= 80% and hot_after >= 4 * cold_after",
                format!(
                    "suffix_len={}, hot_after={hot_after} ({:.1}%), cold_after={cold_after}",
                    suffix.len(),
                    if suffix.is_empty() { 0.0 } else { hot_after as f64 * 100.0 / suffix.len() as f64 }
                ),
            );
        }
    }

    // --- Part B: workers = 2 确定性门控（零超时容忍，仅阻塞首个冷任务）---
    // 严格通过 ledger.jsonl 确定冷类真实首次完成位置，并将稀疏 schedule-scores.jsonl 全部映射到真实完成顺序，
    // 统一核对完成前恒为 1.0、完成后明确衰减至 < 1.0（无任何弱化回退分支）。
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
                        let (_guard, wait_res) =
                            gate_cb.cold_cv.wait_timeout_while(released, Duration::from_secs(5), |r| !*r).unwrap();
                        gate_cb.cold_currently_inflight.store(false, Ordering::SeqCst);
                        assert!(!wait_res.timed_out(), "InFlightGate 发生超时，不允许靠超时解除阻塞");
                    }
                    res.parsed_coverage = Some(BTreeMap::new());
                } else {
                    let n = gate_cb.hot_seq.fetch_add(1, Ordering::SeqCst);
                    res.parsed_coverage =
                        Some(BTreeMap::from([(format!("TOP.core.memBlock.lsq.inflight_hot_{n}"), 1)]));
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

        let mut options =
            default_campaign_options(output.clone(), Some(corpus_path), Some(Selection::new(platform, 2).unwrap()));
        options.feedback = "verilator_cov".parse().unwrap();
        options.feedback_mode = FeedbackMode::VectorUarch;
        options.path_jump_mode = PathJumpMode::Off;
        options.budget = Some(18);
        options.random_seed = 42;
        options.fuzz_producers = Some(1);

        let mut paths = vec![p_add, p_btype, p_store];
        for path in &mut paths {
            path.coverage = ClauseCoverage::complete(1);
            path.coverage.position = PathPositionSemantics::Fixed { pc: 0x8000_1000 };
        }
        run_real_campaign(&options, paths, &shared, 3)
            .expect("real antistarvation Part B in-flight campaign 必须成功完成");

        let artifacts = CampaignArtifacts::load(&output);
        let cold_blocked_id = *gate.cold_first_sample_id.lock().unwrap();
        let hot_while_inflight = gate.hot_completed_while_cold_inflight.load(Ordering::SeqCst);

        result.record(
            "partB::cold_first_dispatch_observed",
            cold_blocked_id.is_some(),
            "Some(sample_id) for blocked cold dispatch",
            format!("{cold_blocked_id:?}"),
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

        // 按真实 ledger.jsonl 完成顺序建立 sample_id -> ledger_pos 映射，
        // 找出冷类 ("zADD", 30, "0") 真实的首次完成位置 first_cold_ledger_pos。
        let parent_id_by_sample: BTreeMap<u64, (String, u64, String)> = artifacts
            .mutations
            .iter()
            .map(|row| {
                let sid = row["sample_id"].as_u64().unwrap();
                let pid = &row["parent_corpus_entry"]["identity"];
                (
                    sid,
                    (
                        pid["clause_id"].as_str().unwrap().to_owned(),
                        pid["path_signature"].as_u64().unwrap(),
                        pid["guard_vector"].as_str().unwrap().to_owned(),
                    ),
                )
            })
            .collect();
        let ledger_pos_by_sample: BTreeMap<u64, usize> =
            artifacts.ledger.iter().enumerate().map(|(pos, row)| (row["sample_id"].as_u64().unwrap(), pos)).collect();
        let cold_key = ("zADD".to_owned(), 30u64, "0".to_owned());
        let first_cold_ledger_pos = artifacts
            .ledger
            .iter()
            .position(|row| {
                let sid = row["sample_id"].as_u64().unwrap();
                parent_id_by_sample.get(&sid) == Some(&cold_key)
            })
            .expect("ledger.jsonl 中必须存在冷类完成记录");

        result.record(
            "partB::hot_completes_in_ledger_before_first_cold_completion",
            first_cold_ledger_pos >= 1,
            "first_cold_ledger_pos >= 1 in ledger.jsonl",
            format!("first_cold_ledger_pos={first_cold_ledger_pos}, cold_blocked_id={cold_blocked_id:?}"),
        );

        // 将稀疏 schedule-scores.jsonl 全部映射到真实 ledger 完成顺序（无回退分支）：
        // 严格早于首次冷类完成 (pos < first_cold_ledger_pos) 的所有得分必须恒等于 1.0；
        // 首次冷类零增益完成及之后 (pos >= first_cold_ledger_pos) 必须出现明确衰减 (< 1.0)。
        let mut strictly_before_scores = Vec::new();
        let mut at_or_after_scores = Vec::new();
        for row in &artifacts.schedule_scores {
            let sid = row["begin"].as_u64().unwrap();
            let pos = *ledger_pos_by_sample
                .get(&sid)
                .unwrap_or_else(|| panic!("schedule-scores begin={sid} 缺失于 ledger.jsonl"));
            let cold_score = row["scores"][0].as_f64().unwrap();
            if pos < first_cold_ledger_pos {
                strictly_before_scores.push((pos, sid, cold_score));
            } else {
                at_or_after_scores.push((pos, sid, cold_score));
            }
        }

        result.record(
            "partB::cold_score_unit_strictly_before_first_ledger_completion",
            !strictly_before_scores.is_empty()
                && strictly_before_scores.iter().all(|&(_, _, s)| (s - 1.0).abs() < 1e-12),
            "at least one score strictly before first_cold_ledger_pos, and all scores at pos < first_cold_ledger_pos == 1.0",
            format!(
                "first_cold_ledger_pos={first_cold_ledger_pos}, strictly_before={strictly_before_scores:?}"
            ),
        );
        result.record(
            "partB::at_or_after_first_ledger_completion_cold_decays",
            !at_or_after_scores.is_empty() && at_or_after_scores.iter().any(|&(_, _, s)| s < 1.0 - 1e-9),
            "at least one score at ledger_pos >= first_cold_ledger_pos decays < 1.0",
            format!("at_or_after={at_or_after_scores:?}"),
        );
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

        let mut paths = vec![
            build_symbolic_path("zLOAD", 10, 1, Terminal::Normal, 2),
            build_symbolic_path("zLOAD", 20, 2, Terminal::Normal, 1),
            build_symbolic_path("zSTORE", 30, 3, Terminal::Normal, 1),
        ];
        for (path, count) in paths.iter_mut().zip([2, 2, 1]) {
            path.coverage = ClauseCoverage::complete(count);
        }
        let seed = make_symbolic_seed(0, "zLOAD", 10, 1, 2, 0, 0);
        write_jsonl(&corpus_path, &[seed]);

        let mut options = default_campaign_options(output.clone(), Some(corpus_path), None);
        options.scenario = "dag-jump-ext".into();
        options.random_seed = 42;
        options.budget = Some(60);
        options.fuzz_producers = Some(1);
        options.path_jump_mode = mode;
        options.feedback = FeedbackSelection::None;

        run_real_campaign(&options, paths, &shared, 1).unwrap_or_else(|e| panic!("path_jump mode {tag} 运行失败：{e}"));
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
    let near_count = on.statistics["dag-jump-ext/near_jump"]["total"].as_u64().unwrap();
    let far_count = on.statistics["dag-jump-ext/far_jump"]["total"].as_u64().unwrap();
    let within_count = on.statistics["dag-jump-ext/A"]["total"].as_u64().unwrap();
    result.assert_eq(
        "near75_far25::exact_near_far_within_counts",
        &(near_count, far_count, within_count),
        &(30, 14, 16),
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
    let throttled = guided.feedback_summary["path_jump"]["hscheduler_throttled_pulls"].as_u64().unwrap();
    let guided_near = guided.statistics["dag-jump-ext/near_jump"]["total"].as_u64().unwrap();
    let guided_far = guided.statistics["dag-jump-ext/far_jump"]["total"].as_u64().unwrap();
    result.assert_eq("guided::exact_throttled_pulls", &throttled, &22u64);
    let guided_within = guided.statistics["dag-jump-ext/A"]["total"].as_u64().unwrap();
    result.assert_eq("guided::exact_near_far_within_counts", &(guided_near, guided_far, guided_within), &(24, 20, 16));

    for (mode, artifacts) in [("near75_far25", &on), ("guided", &guided)] {
        let dispatched = artifacts.feedback_summary["path_jump"]["within_class_dispatches"].as_u64().unwrap();
        // 统计表按初始目录把动态类记作新类，直接按完整身份核对每次类内变异。
        let stayed = artifacts
            .mutations
            .iter()
            .filter(|row| {
                row["operator"] == "A"
                    && row["actual_certified"] == true
                    && row["actual_identity"] == row["target_identity"]
                    && row["actual_identity"] == row["parent_corpus_entry"]["identity"]
            })
            .count();
        result.assert_eq(format!("{mode}::within_class_stays"), &(dispatched, stayed), &(16, 16));
    }

    result.assert_all_passed();
}
