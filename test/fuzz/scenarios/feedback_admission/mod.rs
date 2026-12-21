//! 领域 3：反馈模式隔离与语料准入链路。
//! 通过真实 `fuzz::run` + `MockPlatformRunner` 分别运行 `VectorUarch`、`DataDiversity`、`FcovData`，
//! 核对 `feedback-summary.json`、`feedback-observations.jsonl` 与 `corpus-added.jsonl` 的真实准入行为。
use crate::support::{
    campaign::{
        agreeing_observation, build_mock_platform, default_campaign_options, run_real_campaign, MockPlatformRunner,
        TempDirGuard,
    },
    fixtures::{build_replayable_path_from_seed, make_replayable_riscv_seed, make_shared_state},
    observations::{write_jsonl, CampaignArtifacts},
    registry::ScenarioResult,
};
use isla::isarch::fuzz::{
    platform::runners::ExecutionResult, FeedbackMode, FeedbackSelection, Selection,
};
use std::{
    collections::BTreeMap,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
};

pub fn test_feedback_mode_isolation_and_corpus_admission() {
    let (shared, syms) = make_shared_state();
    let base_seed = make_replayable_riscv_seed(0, "zLOAD", 50, 0x0000_b103);
    let mut result = ScenarioResult::new("feedback_mode_isolation_and_corpus_admission");

    // 1. VectorUarch: 仅当核心覆盖点出现时准入，纯 uncore/noise 点绝不产生新颖性或准入。
    {
        let tmp = TempDirGuard::new("fb-vector-uarch");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");
        let (path, seed) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 50, 1, 1);
        write_jsonl(&corpus_path, &[seed]);

        let step = Arc::new(AtomicUsize::new(0));
        let step_cb = Arc::clone(&step);
        let platform = build_mock_platform(
            |_| {},
            MockPlatformRunner::new(move |sample, case, req| {
                let idx = step_cb.fetch_add(1, Ordering::SeqCst);
                let mut res = ExecutionResult::new(req.submit_index, agreeing_observation(sample, case));
                res.parsed_coverage = Some(if idx == 0 {
                    // 第 1 次：纯 uncore / debug 噪声点 -> 零核心新颖性
                    BTreeMap::from([
                        ("TOP.soc.uncore.plic.irq0".into(), 1),
                        ("TOP.soc.debug.jtag_dtm.state".into(), 1),
                    ])
                } else if idx == 1 {
                    // 第 2 次：真实核心 LSU 覆盖点 -> 触发准入
                    BTreeMap::from([("TOP.core.memBlock.lsq.loadQueue.enq".into(), 1)])
                } else {
                    // 第 3 次：重复核心覆盖点 -> 零新增
                    BTreeMap::from([("TOP.core.memBlock.lsq.loadQueue.enq".into(), 1)])
                });
                res
            }),
        );

        let mut options = default_campaign_options(
            output.clone(),
            Some(corpus_path),
            Some(Selection { platform, workers: 1 }),
        );
        options.feedback = "verilator_cov".parse().unwrap();
        options.feedback_mode = FeedbackMode::VectorUarch;
        options.budget = Some(3);

        run_real_campaign(&options, vec![path], &shared, 1).expect("VectorUarch campaign 必须成功");
        let artifacts = CampaignArtifacts::load(&output);

        result.assert_eq("vector_uarch::obs_count", &artifacts.feedback_observations.len(), &3usize);
        result.assert_eq(
            "vector_uarch::uncore_noise_not_novel",
            &artifacts.feedback_observations[0]["novel"].as_bool().unwrap(),
            &false,
        );
        result.assert_eq(
            "vector_uarch::core_lsu_point_novel",
            &artifacts.feedback_observations[1]["novel"].as_bool().unwrap(),
            &true,
        );
        result.assert_eq(
            "vector_uarch::duplicate_core_point_not_novel",
            &artifacts.feedback_observations[2]["novel"].as_bool().unwrap(),
            &false,
        );
        result.assert_eq("vector_uarch::corpus_added_exact_one", &artifacts.corpus_added.len(), &1usize);
    }

    // 2. FcovData: 不启用 Verilator 覆盖时，通过被动 Δcycle 停滞梯度产生新颖性并准入 corpus。
    {
        let tmp = TempDirGuard::new("fb-fcov-data");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");
        let (path, seed) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 51, 2, 1);
        write_jsonl(&corpus_path, &[seed]);

        let step = Arc::new(AtomicUsize::new(0));
        let step_cb = Arc::clone(&step);
        let platform = build_mock_platform(
            |_| {},
            MockPlatformRunner::new(move |sample, case, req| {
                let idx = step_cb.fetch_add(1, Ordering::SeqCst);
                let mut res = ExecutionResult::new(req.submit_index, agreeing_observation(sample, case));
                // 第 1 次建立 cycles=100 基线；第 2 次 cycles=180（明显 Δcycle 停滞档位）；第 3 次重复 cycles=180。
                let cycles = match idx {
                    0 => 100,
                    _ => 180,
                };
                res.perf_counters.insert("hardware_cycles".into(), cycles);
                res
            }),
        );

        let mut options = default_campaign_options(
            output.clone(),
            Some(corpus_path),
            Some(Selection { platform, workers: 1 }),
        );
        options.feedback = "model_semantic,data_diversity,dut_native_perf".parse().unwrap();
        options.feedback_mode = FeedbackMode::FcovData;
        options.budget = Some(3);

        run_real_campaign(&options, vec![path], &shared, 1).expect("FcovData campaign 必须成功");
        let artifacts = CampaignArtifacts::load(&output);

        result.assert_eq(
            "fcov_data::mode_reported_in_summary",
            &artifacts.feedback_summary["final"]["fcov_isa"]["mode"].as_str().unwrap().to_owned(),
            &"fcov_data".to_owned(),
        );
        let stall_tiers = artifacts.feedback_summary["final"]["fcov_isa"]["stall_tiers_discovered"]
            .as_u64()
            .unwrap_or(0);
        result.assert_eq("fcov_data::stall_tier_discovered", &stall_tiers, &1u64);
        result.record(
            "fcov_data::admitted_entries_non_empty",
            !artifacts.corpus_added.is_empty(),
            "corpus_added.len() >= 1",
            format!("{}", artifacts.corpus_added.len()),
        );
    }

    // 3. DataDiversity: 独立于 Verilator 覆盖，按不同数据边界值产生新颖性与准入。
    {
        let tmp = TempDirGuard::new("fb-data-diversity");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");
        let (path, seed) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 52, 3, 1);
        write_jsonl(&corpus_path, &[seed]);

        let platform = build_mock_platform(
            |_| {},
            MockPlatformRunner::new(|sample, case, req| {
                ExecutionResult::new(req.submit_index, agreeing_observation(sample, case))
            }),
        );

        let mut options = default_campaign_options(
            output.clone(),
            Some(corpus_path),
            Some(Selection { platform, workers: 1 }),
        );
        options.feedback = FeedbackSelection::All;
        options.feedback_mode = FeedbackMode::DataDiversity;
        options.budget = Some(4);

        run_real_campaign(&options, vec![path], &shared, 1).expect("DataDiversity campaign 必须成功");
        let artifacts = CampaignArtifacts::load(&output);
        let unique_fp = artifacts.feedback_summary["final"]["data_diversity"]["unique_state_fingerprints"]
            .as_u64()
            .unwrap_or(0);
        result.record(
            "data_diversity::tracks_unique_fingerprints",
            unique_fp >= 1,
            "unique_state_fingerprints >= 1",
            format!("{unique_fp}"),
        );
    }

    result.assert_all_passed();
}
