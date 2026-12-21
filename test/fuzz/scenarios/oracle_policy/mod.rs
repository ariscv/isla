//! 领域 5：三方裁决与已知缺陷策略（P0-3 + P1-1 + P1-2）。
//! - 完全经由真实 `Platform::run_case` -> `MismatchRules::apply` -> `ThreeWayOracle` -> `fuzz::run` 跑通 `Filter`/`Guide`/`Seed`；
//! - P1-1：精确核对三种策略的全部准入记录（数量、来源、样本编号）、过滤总数，以及 `Filter` 与 `Guide` 在模型/覆盖反馈上的实际差异；
//! - P1-2：传入真实 `ExpectedOutcome::SyncTrap` 验证 `source_priv` 一致（agree=true）与失配（agree=false）对照，
//!         并验证 `UnmodeledSailException` 空后态（`retired_poststate = []`）拒绝与非空一致后态放行对照。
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
            observation::{ObservedSideOutcome, RunStatus},
            runners::ExecutionResult,
            DifftestObservation, SideObservation,
        },
        FeedbackSelection, KnownBugPolicy, Oracle, Selection, ThreeWayOracle,
    },
    isa::{ExpectedOutcome, Privilege},
};
use serde_json::json;
use std::{
    collections::BTreeMap,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
};

/// P0-3 + P1-1 + P1-2：对同一个已知缺陷分别运行 `Filter` / `Guide` / `Seed`，精确比较全部准入、过滤与反馈差异，
/// 并验证 `ThreeWayOracle` 的 `source_priv` 一致/失配对照与 `UnmodeledSailException` 空后态拒绝。
pub fn test_known_bug_policy_filter_guide_seed_end_to_end() {
    let (shared, syms) = make_shared_state();
    // 0x0000b103 = LD x2, 0(x1)，来自真实 RISC-V 夹具（预期 SyncTrap cause=13）。
    let base_seed = make_replayable_riscv_seed(0, "zLOAD", 123, 0x0000_b103);
    let mut result = ScenarioResult::new("known_bug_policy_filter_guide_seed_end_to_end");

    for (policy, policy_str, expect_filtered, expect_cov_preserved, expect_admissions) in [
        (KnownBugPolicy::Filter, "filter", true, false, vec![]),
        (KnownBugPolicy::Guide, "guide", false, true, vec![]),
        (
            KnownBugPolicy::Seed,
            "seed",
            false,
            true,
            vec![(1u64, "known_bug_seed".to_owned()), (2u64, "known_bug_seed".to_owned())],
        ),
    ] {
        let tmp = TempDirGuard::new(&format!("oracle-{policy_str}"));
        let output = tmp.child("out");
        let corpus_path = tmp.child("initial.jsonl");

        let (path, seed) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 123, 1, 1);
        write_jsonl(&corpus_path, &[seed]);

        // 每次执行附带唯一核心覆盖点，使 Filter（过滤丢弃反馈）与 Guide（保留反馈但绝不准入）在模型/覆盖反馈上产生明确可观测差异！
        let cov_seq = Arc::new(AtomicUsize::new(0));
        let cov_seq_cb = Arc::clone(&cov_seq);

        // MockPlatformRunner 只返回原始 DUT/REF 两侧观测，绝不手写 mismatch.category / filtered / policy！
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
            MockPlatformRunner::new(move |sample, case, req| {
                let n = cov_seq_cb.fetch_add(1, Ordering::SeqCst);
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
                let mut res = ExecutionResult::new(req.submit_index, obs);
                res.parsed_coverage = Some(BTreeMap::from([(format!("TOP.core.memBlock.lsq.kb_pt_{n}"), 1)]));
                res
            }),
        );

        let mut options = default_campaign_options(
            output.clone(),
            Some(corpus_path),
            Some(Selection::new(platform, 1).unwrap()),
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

        // 2. 核对 findings-summary.json（已知缺陷数、新分歧数、允许失配数与过滤总数：Filter=2, Guide=0, Seed=0）
        let findings = artifacts.findings_summary.as_ref().expect("必须生成 findings-summary.json");
        let expect_filtered_total = if expect_filtered { 2u64 } else { 0u64 };
        result.assert_eq(
            format!("{policy_str}::findings_known_bugs"),
            &findings["known_bugs"].as_u64().unwrap(),
            &2u64,
        );
        result.assert_eq(
            format!("{policy_str}::findings_filtered_total"),
            &findings["filtered"].as_u64().unwrap(),
            &expect_filtered_total,
        );
        result.assert_eq(
            format!("{policy_str}::findings_new_disagreements"),
            &findings["new_disagreements"].as_u64().unwrap(),
            &0u64,
        );
        result.assert_eq(
            format!("{policy_str}::findings_allowed_mismatches"),
            &findings["allowed_mismatches"].as_u64().unwrap(),
            &0u64,
        );

        // 3. 精确核对 Filter vs Guide/Seed 在模型与覆盖反馈上的实际差异以及反馈记录中的策略字段（P1-1）
        result.assert_eq(
            format!("{policy_str}::feedback_obs_count"),
            &artifacts.feedback_observations.len(),
            &2usize,
        );
        let obs_policies: Vec<String> = artifacts
            .feedback_observations
            .iter()
            .map(|o| o["finding"]["known_bug_policy"].as_str().unwrap().to_owned())
            .collect();
        result.assert_eq(
            format!("{policy_str}::feedback_obs_known_bug_policy"),
            &obs_policies,
            &vec![policy_str.to_owned(), policy_str.to_owned()],
        );
        let obs_new_cov: Vec<u64> = artifacts
            .feedback_observations
            .iter()
            .map(|o| o["new_coverage"].as_u64().unwrap())
            .collect();
        let obs_feature_present: Vec<bool> = artifacts
            .feedback_observations
            .iter()
            .map(|o| !o["feature"].is_null())
            .collect();
        if expect_cov_preserved {
            // Guide / Seed 保留模型语义反馈（第 1 条额外贡献 2 个模型桶 -> new_coverage=[3, 1]，feature=[true, false]）
            result.assert_eq(
                format!("{policy_str}::preserves_model_and_cov_feedback"),
                &obs_new_cov,
                &vec![3u64, 1u64],
            );
            result.assert_eq(
                format!("{policy_str}::preserves_model_feature"),
                &obs_feature_present,
                &vec![true, false],
            );
        } else {
            // Filter 过滤丢弃模型语义反馈（仅保留硬件覆盖点计数 -> new_coverage=[1, 1]，feature=[false, false]）
            result.assert_eq(
                format!("{policy_str}::filter_suppresses_model_feedback_buckets"),
                &obs_new_cov,
                &vec![1u64, 1u64],
            );
            result.assert_eq(
                format!("{policy_str}::filter_suppresses_model_feature"),
                &obs_feature_present,
                &vec![false, false],
            );
        }

        // 4. 核对全部 corpus-added.jsonl（不仅筛 known_bug_seed，彻底杜绝 Guide 误以 novel 来源准入！）
        let actual_admissions: Vec<(u64, String)> = artifacts
            .corpus_added
            .iter()
            .map(|row| (row["sample_id"].as_u64().unwrap(), row["origin"].as_str().unwrap().to_owned()))
            .collect();
        result.assert_eq(
            format!("{policy_str}::exact_all_corpus_admissions"),
            &actual_admissions,
            &expect_admissions,
        );
    }

    // 5. P1-2：传入真实 ExpectedOutcome::SyncTrap，构造 source_priv 一致（agree=true）与失配（agree=false）对照！
    let oracle = ThreeWayOracle;
    let expected_trap = ExpectedOutcome::SyncTrap {
        cause: 13,
        tval: Some(0x1000),
        partial_checks: Default::default(),
    };

    let obs_priv_match = DifftestObservation::from_sides(
        10,
        "agree".into(),
        Some(&expected_trap),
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
                source_priv: Some(Privilege::User),
            },
        ),
        RunStatus::Completed,
    );
    result.assert_eq("oracle::source_priv_match_agrees", &obs_priv_match.agree, &true);
    result.assert_eq("oracle::source_priv_match_no_finding", &oracle.compare(&obs_priv_match).is_none(), &true);

    let mut obs_priv_mismatch = DifftestObservation::from_sides(
        11,
        "dut!=ref".into(),
        Some(&expected_trap),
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
    obs_priv_mismatch.evidence.extend(
        json!({"phase": "execute", "reason": "source_priv", "log": "", "elf_sha256": "mock"})
            .as_object()
            .unwrap()
            .clone(),
    );
    result.assert_eq("oracle::source_priv_mismatch_disagrees", &obs_priv_mismatch.agree, &false);
    let finding = oracle.compare(&obs_priv_mismatch).expect("source_priv 失配必须产出裁决 finding");
    result.assert_eq(
        "oracle::source_priv_mismatch_category",
        &finding["mismatch_category"].as_str().unwrap().to_owned(),
        &"unknown".to_owned(),
    );

    // 6. P1-2：恢复 UnmodeledSailException 空后态（retired_poststate = []）拒绝与非空一致后态放行对照
    let expected_unmodeled = ExpectedOutcome::UnmodeledSailException { location: "trap:1".into() };
    let mut dut_empty = SideObservation::new("DUT", ObservedSideOutcome::Retired);
    let mut ref_empty = SideObservation::new("REF", ObservedSideOutcome::Retired);
    dut_empty.evidence.insert("retired_poststate".into(), json!([]));
    ref_empty.evidence.insert("retired_poststate".into(), json!([]));
    let obs_empty_poststate = DifftestObservation::from_sides(
        12,
        "dut!=ref".into(),
        Some(&expected_unmodeled),
        dut_empty,
        ref_empty,
        RunStatus::Completed,
    );
    result.assert_eq("oracle::unmodeled_empty_poststate_rejected", &obs_empty_poststate.agree, &false);

    let mut dut_with_post = SideObservation::new("DUT", ObservedSideOutcome::Retired);
    let mut ref_with_post = SideObservation::new("REF", ObservedSideOutcome::Retired);
    dut_with_post.evidence.insert("retired_poststate".into(), json!([0x1234]));
    ref_with_post.evidence.insert("retired_poststate".into(), json!([0x1234]));
    let obs_matching_poststate = DifftestObservation::from_sides(
        13,
        "agree".into(),
        Some(&expected_unmodeled),
        dut_with_post,
        ref_with_post,
        RunStatus::Completed,
    );
    result.assert_eq("oracle::unmodeled_matching_poststate_agrees", &obs_matching_poststate.agree, &true);

    result.assert_all_passed();
}
