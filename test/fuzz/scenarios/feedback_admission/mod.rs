//! 领域 3：反馈模式隔离与语料准入链路（P1-5）。
//! 通过真实 `fuzz::run` + `MockPlatformRunner` 分别运行 `VectorUarch`、`FcovData`（纯被动周期隔离）、`DataDiversity`（验证变异新增指纹与真实准入）。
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
                    BTreeMap::from([
                        ("TOP.soc.uncore.plic.irq0".into(), 1),
                        ("TOP.soc.debug.jtag_dtm.state".into(), 1),
                    ])
                } else if idx == 1 {
                    BTreeMap::from([("TOP.core.memBlock.lsq.loadQueue.enq".into(), 1)])
                } else {
                    BTreeMap::from([("TOP.core.memBlock.lsq.loadQueue.enq".into(), 1)])
                });
                res
            }),
        );

        let mut options = default_campaign_options(
            output.clone(),
            Some(corpus_path),
            Some(Selection::new(platform, 1).unwrap()),
        );
        options.feedback = "verilator_cov".parse().unwrap();
        options.feedback_mode = FeedbackMode::VectorUarch;
        options.budget = Some(3);

        run_real_campaign(&options, vec![path], &shared, 1).expect("VectorUarch campaign 必须成功");
        let artifacts = CampaignArtifacts::load(&output);

        result.assert_eq("vector_uarch::obs_count", &artifacts.feedback_observations.len(), &3usize);
        let novelties: Vec<bool> = artifacts
            .feedback_observations
            .iter()
            .map(|o| o["novel"].as_bool().unwrap())
            .collect();
        result.assert_eq("vector_uarch::exact_novelty_sequence", &novelties, &vec![false, true, false]);
        result.assert_eq("vector_uarch::corpus_added_exact_one", &artifacts.corpus_added.len(), &1usize);
    }

    // 2. FcovData（纯被动周期隔离，不启用 model_semantic/data_diversity）：
    //    输入 [100, 80, 100, 102, 140]，精确核对最低周期刷新与准入序列 [false, false, true, false, true]！
    {
        let tmp = TempDirGuard::new("fb-fcov-data-isolated");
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
                let cycles = [100u64, 80, 100, 102, 140][idx.min(4)];
                res.perf_counters.insert("hardware_cycles".into(), cycles);
                res
            }),
        );

        let mut options = default_campaign_options(
            output.clone(),
            Some(corpus_path),
            Some(Selection::new(platform, 1).unwrap()),
        );
        // 严格隔离变量：只启用 dut_native_perf，确保全部新颖性与准入 100% 来自被动 Δcycle！
        options.feedback = "dut_native_perf".parse().unwrap();
        options.feedback_mode = FeedbackMode::FcovData;
        options.budget = Some(5);

        run_real_campaign(&options, vec![path], &shared, 1).expect("FcovData campaign 必须成功");
        let artifacts = CampaignArtifacts::load(&output);

        let novelties: Vec<bool> = artifacts
            .feedback_observations
            .iter()
            .map(|o| o["novel"].as_bool().unwrap())
            .collect();
        result.assert_eq(
            "fcov_data::isolated_cycle_delta_novelty_sequence",
            &novelties,
            &vec![false, false, true, false, true],
        );
        result.assert_eq(
            "fcov_data::isolated_cycle_delta_corpus_added_count",
            &artifacts.corpus_added.len(),
            &2usize,
        );
    }

    // 3. DataDiversity（独立于 Verilator 覆盖）：验证变异相对初始种子确实产生新增指纹（final > initial）与真实准入！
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
            Some(Selection::new(platform, 1).unwrap()),
        );
        options.feedback = FeedbackSelection::All;
        options.feedback_mode = FeedbackMode::DataDiversity;
        options.budget = Some(4);

        run_real_campaign(&options, vec![path], &shared, 1).expect("DataDiversity campaign 必须成功");
        let artifacts = CampaignArtifacts::load(&output);
        let initial_fp = artifacts.feedback_summary["initial"]["data_diversity"]["unique_state_fingerprints"]
            .as_u64()
            .expect("initial snapshot 必须包含 data_diversity.unique_state_fingerprints");
        let final_fp = artifacts.feedback_summary["final"]["data_diversity"]["unique_state_fingerprints"]
            .as_u64()
            .expect("final snapshot 必须包含 data_diversity.unique_state_fingerprints");
        result.assert_eq("data_diversity::initial_seed_fingerprint_exact_one", &initial_fp, &1u64);
        result.record(
            "data_diversity::mutations_add_new_fingerprints_beyond_initial_seed",
            final_fp > initial_fp,
            format!("final_fp > initial_fp ({initial_fp})"),
            format!("initial_fp={initial_fp}, final_fp={final_fp}"),
        );
        result.record(
            "data_diversity::admits_novel_data_samples",
            !artifacts.corpus_added.is_empty(),
            "corpus_added.len() >= 1",
            format!("{}", artifacts.corpus_added.len()),
        );
    }

    result.assert_all_passed();
}
