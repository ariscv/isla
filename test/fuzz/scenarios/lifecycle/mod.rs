//! 领域 6：真实 campaign 停机条件与控制文件热重载（含非法 TOML 负向测试）。
use crate::support::{
    campaign::{
        agreeing_observation, build_mock_platform, default_campaign_options, disagreeing_observation,
        run_real_campaign, MockPlatformRunner, TempDirGuard,
    },
    fixtures::{
        build_replayable_path_from_seed, build_symbolic_path, make_replayable_riscv_seed, make_shared_state,
        make_symbolic_seed,
    },
    observations::{read_json, write_jsonl, CampaignArtifacts},
    registry::ScenarioResult,
};
use isla::isarch::fuzz::{
    platform::{
        observation::ObservedSideOutcome,
        runners::ExecutionResult,
        SideObservation,
    },
    FeedbackSelection, Selection,
};
use isla_lib::executor::samples::Terminal;

pub fn test_campaign_stop_conditions_and_hot_reload_control_file() {
    let (shared, syms) = make_shared_state();
    let mut result = ScenarioResult::new("campaign_stop_conditions_and_hot_reload_control_file");

    // 1. max_rounds = Some(2) 精确在完成 2 轮后以 "max-rounds" 停机
    {
        let tmp = TempDirGuard::new("lifecycle-max-rounds");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");
        let paths = vec![
            build_symbolic_path("zLOAD", 10, 1, Terminal::Normal, 1),
            build_symbolic_path("zSTORE", 20, 2, Terminal::Normal, 1),
        ];
        write_jsonl(
            &corpus_path,
            &[
                make_symbolic_seed(0, "zLOAD", 10, 1, 1, 0, 1),
                make_symbolic_seed(1, "zSTORE", 20, 2, 1, 0, 2),
            ],
        );
        let mut options = default_campaign_options(output.clone(), Some(corpus_path), None);
        options.budget = Some(50);
        options.max_rounds = Some(2);
        run_real_campaign(&options, paths, &shared, 1).expect("max_rounds campaign 必须成功");

        let timing = read_json(&output.join("timing.json"));
        let summary = timing.get("campaign").unwrap_or(&timing);
        result.assert_eq(
            "max_rounds::stop_reason",
            &summary["stop_reason"].as_str().unwrap().to_owned(),
            &"max-rounds".to_owned(),
        );
        result.assert_eq("max_rounds::rounds_completed", &summary["rounds"].as_u64().unwrap(), &2u64);
    }

    // 2. stall_samples = Some(3) 在连续 3 次零新覆盖样本后精确以 "stall-samples" 停机
    {
        let tmp = TempDirGuard::new("lifecycle-stall-samples");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");
        let base_seed = make_replayable_riscv_seed(0, "zLOAD", 70, 0x0000_b103);
        let (path, seed) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 70, 1, 1);
        write_jsonl(&corpus_path, &[seed]);

        let platform = build_mock_platform(
            |_| {},
            MockPlatformRunner::new(|sample, case, req| {
                let mut res = ExecutionResult::new(req.submit_index, agreeing_observation(sample, case));
                // 恒定返回空覆盖 -> 每次执行都无新进展，连续 3 次触发 stall-samples。
                res.parsed_coverage = Some(Default::default());
                res
            }),
        );
        let mut options = default_campaign_options(
            output.clone(),
            Some(corpus_path),
            Some(Selection { platform, workers: 1 }),
        );
        options.feedback = "verilator_cov".parse().unwrap();
        options.budget = Some(50);
        options.stall_samples = Some(3);
        run_real_campaign(&options, vec![path], &shared, 1).expect("stall_samples campaign 必须成功");

        let timing = read_json(&output.join("timing.json"));
        let summary = timing.get("campaign").unwrap_or(&timing);
        let artifacts = CampaignArtifacts::load(&output);
        result.assert_eq(
            "stall_samples::stop_reason",
            &summary["stop_reason"].as_str().unwrap().to_owned(),
            &"stall-samples".to_owned(),
        );
        result.assert_eq("stall_samples::exact_ledger_count", &artifacts.ledger.len(), &3usize);
    }

    // 3. stop_on_bugs = Some(1) 在首个新分歧出现时精确以 "stop-on-bugs" 停机
    {
        let tmp = TempDirGuard::new("lifecycle-stop-on-bugs");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");
        let base_seed = make_replayable_riscv_seed(0, "zLOAD", 71, 0x0000_b103);
        let (path, seed) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 71, 1, 1);
        write_jsonl(&corpus_path, &[seed]);

        let platform = build_mock_platform(
            |_| {},
            MockPlatformRunner::new(|sample, case, req| {
                let dut = SideObservation::new(
                    "DUT",
                    ObservedSideOutcome::SyncTrap { cause: 5, tval: Some(0x1000), trap_priv: None, source_priv: None },
                );
                let reference = SideObservation::new(
                    "REF",
                    ObservedSideOutcome::SyncTrap { cause: 13, tval: Some(0x1000), trap_priv: None, source_priv: None },
                );
                let obs = disagreeing_observation(sample, case, dut, reference);
                ExecutionResult::new(req.submit_index, obs)
            }),
        );
        let mut options = default_campaign_options(
            output.clone(),
            Some(corpus_path),
            Some(Selection { platform, workers: 1 }),
        );
        options.feedback = FeedbackSelection::All;
        options.budget = Some(50);
        options.stop_on_bugs = Some(1);
        run_real_campaign(&options, vec![path], &shared, 1).expect("stop_on_bugs campaign 必须成功");

        let timing = read_json(&output.join("timing.json"));
        let summary = timing.get("campaign").unwrap_or(&timing);
        result.assert_eq(
            "stop_on_bugs::stop_reason",
            &summary["stop_reason"].as_str().unwrap().to_owned(),
            &"stop-on-bugs".to_owned(),
        );
    }

    // 4. 控制文件热重载（含真实非法 TOML 负向测试：不得导致 campaign 崩溃，且维持合法配置安全退出）
    {
        let tmp = TempDirGuard::new("lifecycle-hot-reload-invalid-toml");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");
        let control_path = tmp.child("control.toml");
        // 故意写入语法非法的控制文件，验证生产 AutoBalancer 安全忽略而不崩溃。
        std::fs::write(&control_path, "core_budget = \"not_a_number\"\n[[invalid_toml").unwrap();

        let base_seed = make_replayable_riscv_seed(0, "zLOAD", 72, 0x0000_b103);
        let (path, seed) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 72, 1, 1);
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
        options.fuzz_core_budget = Some(4);
        options.fuzz_control_file = Some(control_path);
        options.budget = Some(4);
        run_real_campaign(&options, vec![path], &shared, 2).expect("非法热重载控制文件不应导致 campaign 崩溃");

        let artifacts = CampaignArtifacts::load(&output);
        result.assert_eq("hot_reload_invalid_toml::completed_budget", &artifacts.ledger.len(), &4usize);
    }

    result.assert_all_passed();
}
