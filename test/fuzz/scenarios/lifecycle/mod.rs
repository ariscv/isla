//! 领域 6：真实 campaign 停机条件与控制文件热重载（有效重载生效 + 非法 TOML 负向测试）。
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
    platform::{observation::ObservedSideOutcome, runners::ExecutionResult, SideObservation},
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
                res.parsed_coverage = Some(Default::default());
                res
            }),
        );
        let mut options = default_campaign_options(
            output.clone(),
            Some(corpus_path),
            Some(Selection::new(platform, 1).unwrap()),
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
            Some(Selection::new(platform, 1).unwrap()),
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

    // 4. 控制文件热重载（正向：合法 TOML 真正生效并核对 hot_reloads/生效配置）
    {
        let tmp = TempDirGuard::new("lifecycle-hot-reload-valid-toml");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");
        let control_path = tmp.child("control.toml");
        std::fs::write(&control_path, "producers = 2\nworkers = 3\n").unwrap();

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
            Some(Selection::new(platform, 1).unwrap()),
        );
        options.fuzz_core_budget = Some(4);
        options.fuzz_control_file = Some(control_path);
        options.budget = Some(4);
        run_real_campaign(&options, vec![path], &shared, 2).expect("合法热重载控制文件 campaign 必须成功");

        let timing = read_json(&output.join("timing.json"));
        let ab = &timing.get("campaign").unwrap_or(&timing)["auto_balance"];
        result.assert_eq("hot_reload_valid::hot_reloads", &ab["hot_reloads"].as_u64().unwrap(), &1u64);
        result.assert_eq(
            "hot_reload_valid::mode_switched_to_manual",
            &ab["mode"].as_str().unwrap().to_owned(),
            &"manual".to_owned(),
        );
        result.assert_eq(
            "hot_reload_valid::effective_producers_workers",
            &(ab["final_producers"].as_u64().unwrap(), ab["final_workers"].as_u64().unwrap()),
            &(2u64, 3u64),
        );
    }

    // 5. 控制文件热重载（负向：非法 TOML 被安全忽略，hot_reloads == 0 且保持原 auto 配置安全退出）
    {
        let tmp = TempDirGuard::new("lifecycle-hot-reload-invalid-toml");
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");
        let control_path = tmp.child("control.toml");
        std::fs::write(&control_path, "core_budget = \"not_a_number\"\n[[invalid_toml").unwrap();

        let base_seed = make_replayable_riscv_seed(0, "zLOAD", 73, 0x0000_b103);
        let (path, seed) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 73, 1, 1);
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
        options.fuzz_core_budget = Some(4);
        options.fuzz_control_file = Some(control_path);
        options.budget = Some(4);
        run_real_campaign(&options, vec![path], &shared, 2).expect("非法热重载控制文件不应导致 campaign 崩溃");

        let timing = read_json(&output.join("timing.json"));
        let ab = &timing.get("campaign").unwrap_or(&timing)["auto_balance"];
        let artifacts = CampaignArtifacts::load(&output);
        result.assert_eq("hot_reload_invalid::hot_reloads_zero", &ab["hot_reloads"].as_u64().unwrap(), &0u64);
        result.assert_eq(
            "hot_reload_invalid::preserves_auto_mode",
            &ab["mode"].as_str().unwrap().to_owned(),
            &"auto".to_owned(),
        );
        result.assert_eq("hot_reload_invalid::completed_budget", &artifacts.ledger.len(), &4usize);
    }

    result.assert_all_passed();
}
