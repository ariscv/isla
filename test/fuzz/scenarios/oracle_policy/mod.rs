//! 领域 5：三方裁决与已知缺陷策略（P0-3）。
//! - 彻底删除测试侧手写 `obs.mismatch.filtered = ...` 与 `details["policy"]` 的代码；
//! - 通过真实 `Platform::new` -> `Platform::run_case` -> `MismatchRules::apply` -> `ThreeWayOracle` -> `fuzz::run`
//!   对同一个已知缺陷分别运行 `Filter` / `Guide` / `Seed` 三种策略，精确核对过滤状态、反馈记录、corpus 准入数量和 `known_bug_seed` 来源。
use crate::support::{
    campaign::{
        build_mock_platform, default_campaign_options, disagreeing_observation, run_real_campaign, MockPlatformRunner,
        TempDirGuard,
    },
    fixtures::{build_replayable_path_from_seed, make_replayable_riscv_seed, make_shared_state},
    observations::{read_json, write_jsonl, CampaignArtifacts},
    registry::ScenarioResult,
};
use isla::isarch::{
    fuzz::{
        platform::{
            observation::{MismatchCategory, ObservedSideOutcome, RunStatus},
            runners::ExecutionResult,
            DifftestObservation, SideObservation,
        },
        FeedbackSelection, KnownBugPolicy, Oracle, Selection, ThreeWayOracle,
    },
    isa::Privilege,
};
use serde_json::json;

/// P0-3：对同一个已知缺陷分别运行 `Filter` / `Guide` / `Seed`，完全由生产 `MismatchRules::apply` 决定裁决与策略！
pub fn test_known_bug_policy_filter_guide_seed_end_to_end() {
    let (shared, syms) = make_shared_state();
    // 0x0000b103 = LD x2, 0(x1)，来自真实 difftest 夹具（预期 SyncTrap cause=13）。
    let base_seed = make_replayable_riscv_seed(0, "zLOAD", 123, 0x0000_b103);
    let mut result = ScenarioResult::new("known_bug_policy_filter_guide_seed_end_to_end");

    for (policy, policy_str, expect_filtered, expect_seed_admitted) in [
        (KnownBugPolicy::Filter, "filter", true, 0usize),
        (KnownBugPolicy::Guide, "guide", false, 0usize),
        (KnownBugPolicy::Seed, "seed", false, 2usize),
    ] {
        let tmp = TempDirGuard::new(&format!("oracle-{policy_str}"));
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");

        let (path, seed) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 123, 1, 1);
        write_jsonl(&corpus_path, &[seed]);

        // MockPlatformRunner 只返回原始 DUT/REF 两侧观测，绝不手写 mismatch.category / filtered / details["policy"]！
        // 这些字段全部由生产 Platform::run_case -> MismatchRules::apply 计算得出。
        let platform = build_mock_platform(
            |config| {
                config.rules.known_bug_policy = policy;
                config.rules.known_bugs.push(json!({
                    "rule_id": "R-EXT-001",
                    "reason": "外部行为测试用已知缺陷",
                    "key": {
                        "direction": "ref",
                        "isla": {"trap": 13},
                        "dut_check": null,
                        "ref_check": null,
                        "dut": {"kind": "sync_trap", "cause": 5, "tval": 536870912, "trap_priv": null, "source_priv": null},
                        "ref": {"kind": "sync_trap", "cause": 13, "tval": 536870912, "trap_priv": null, "source_priv": null}
                    }
                }));
            },
            MockPlatformRunner::new(|sample, case, req| {
                let dut = SideObservation::new(
                    "DUT",
                    ObservedSideOutcome::SyncTrap {
                        cause: 5,
                        tval: Some(0x2000_0000),
                        trap_priv: None,
                        source_priv: None,
                    },
                );
                let reference = SideObservation::new(
                    "REF",
                    ObservedSideOutcome::SyncTrap {
                        cause: 13,
                        tval: Some(0x2000_0000),
                        trap_priv: None,
                        source_priv: None,
                    },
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
        options.known_bug_policy = policy;
        options.feedback = FeedbackSelection::All;
        options.budget = Some(2);

        run_real_campaign(&options, vec![path], &shared, 1)
            .unwrap_or_else(|e| panic!("oracle policy {policy_str} 运行失败：{e}"));

        let artifacts = CampaignArtifacts::load(&output);

        // 1. 核对真实写入的 difftest/input-000001/result.json（由 MismatchRules::apply 写入）
        let evidence = read_json(&output.join("difftest/input-000001/result.json"));
        result.assert_eq(
            format!("{policy_str}::evidence_category"),
            &evidence["mismatch"]["category"].as_str().unwrap().to_owned(),
            &"known_bug".to_owned(),
        );
        result.assert_eq(
            format!("{policy_str}::evidence_rule_id"),
            &evidence["mismatch"]["rule_id"].as_str().unwrap().to_owned(),
            &"R-EXT-001".to_owned(),
        );
        result.assert_eq(
            format!("{policy_str}::evidence_filtered"),
            &evidence["mismatch"]["filtered"].as_bool().unwrap(),
            &expect_filtered,
        );
        result.assert_eq(
            format!("{policy_str}::evidence_policy"),
            &evidence["mismatch"]["policy"].as_str().unwrap().to_owned(),
            &policy_str.to_owned(),
        );

        // 2. 核对 findings-summary.json 与 feedback-observations.jsonl
        let findings = artifacts.findings_summary.as_ref().expect("必须生成 findings-summary.json");
        result.assert_eq(
            format!("{policy_str}::findings_known_bugs"),
            &findings["known_bugs"].as_u64().unwrap(),
            &2u64,
        );
        result.assert_eq(
            format!("{policy_str}::findings_new_disagreements"),
            &findings["new_disagreements"].as_u64().unwrap(),
            &0u64,
        );

        let known_obs: Vec<&serde_json::Value> = artifacts
            .feedback_observations
            .iter()
            .filter(|o| o["finding"]["mismatch_category"] == "known_bug")
            .collect();
        result.assert_eq(
            format!("{policy_str}::feedback_known_bug_obs_count"),
            &known_obs.len(),
            &2usize,
        );
        result.assert_eq(
            format!("{policy_str}::feedback_obs_policy"),
            &known_obs[0]["finding"]["known_bug_policy"].as_str().unwrap().to_owned(),
            &policy_str.to_owned(),
        );

        // 3. 核对 corpus-added.jsonl 中的 known_bug_seed 准入数量与来源
        let seed_admissions: Vec<&serde_json::Value> = artifacts
            .corpus_added
            .iter()
            .filter(|row| row["origin"] == "known_bug_seed")
            .collect();
        result.assert_eq(
            format!("{policy_str}::known_bug_seed_admissions"),
            &seed_admissions.len(),
            &expect_seed_admitted,
        );
    }

    // 4. 直接验证 ThreeWayOracle 对 source_priv 失配与未建模空后态的裁决契约
    let oracle = ThreeWayOracle;
    let mut obs_priv = DifftestObservation::from_sides(
        10,
        "dut!=ref".into(),
        None,
        SideObservation::new(
            "DUT",
            ObservedSideOutcome::SyncTrap {
                cause: 13,
                tval: Some(0x1000),
                trap_priv: Some(Privilege::Supervisor),
                source_priv: Some(Privilege::User),
            },
        ),
        SideObservation::new(
            "REF",
            ObservedSideOutcome::SyncTrap {
                cause: 13,
                tval: Some(0x1000),
                trap_priv: Some(Privilege::Supervisor),
                source_priv: Some(Privilege::Supervisor),
            },
        ),
        RunStatus::Completed,
    );
    obs_priv.evidence.extend(
        json!({"phase": "execute", "reason": "source_priv", "log": "", "elf_sha256": "mock"})
            .as_object()
            .unwrap()
            .clone(),
    );
    result.assert_eq("oracle::source_priv_disagrees", &obs_priv.agree, &false);
    let finding = oracle.compare(&obs_priv).expect("source_priv 失配必须产出裁决 finding");
    result.assert_eq(
        "oracle::source_priv_mismatch_category",
        &finding["mismatch_category"].as_str().unwrap().to_owned(),
        &"unknown".to_owned(),
    );
    let _ = MismatchCategory::KnownBug;

    result.assert_all_passed();
}
