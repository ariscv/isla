//! 独立外部行为验收套件（`cargo test --test fuzz_behavioral`）：
//! 仅通过 `isla::isarch::fuzz` 稳定公共入口（`Session::new` + `fuzz::run` + `Platform::new` + `Selection::new`）
//! 驱动 6 类核心外部行为领域，零 Verilator 外部仿真依赖，零内部状态机直改，零伪造 `--simulate-broken` 分支。
mod scenarios;
mod support;

#[test]
fn domain_scheduling_antistarvation_and_probe_lifecycle() {
    scenarios::scheduling::test_real_campaign_antistarvation_and_probe_lifecycle();
}

#[test]
fn domain_scheduling_path_jump_75_25_and_guided_throttle() {
    scenarios::scheduling::test_real_campaign_path_jump_75_25_and_guided_throttle();
}

#[test]
fn domain_target_scope_isolation_and_negative_inputs() {
    scenarios::target_scope::test_target_scope_isolation_and_negative_inputs();
}

#[test]
fn domain_target_scope_vs_real_shadow_aux_pool() {
    scenarios::target_scope::test_target_scope_vs_real_shadow_aux_pool();
}

#[test]
fn domain_feedback_mode_isolation_and_corpus_admission() {
    scenarios::feedback_admission::test_feedback_mode_isolation_and_corpus_admission();
}

#[test]
fn domain_recovery_narrow_scope_unique_disk_max_sample_id() {
    scenarios::recovery::test_narrow_scope_resume_unique_disk_max_sample_id();
}

#[test]
fn domain_recovery_full_journal_resume_and_tamper_rejection() {
    scenarios::recovery::test_full_journal_recovery_resume_and_tamper_rejection();
}

#[test]
fn domain_oracle_policy_known_bug_filter_guide_seed() {
    scenarios::oracle_policy::test_known_bug_policy_filter_guide_seed_end_to_end();
}

#[test]
fn domain_lifecycle_stop_conditions_and_hot_reload() {
    scenarios::lifecycle::test_campaign_stop_conditions_and_hot_reload_control_file();
}

#[test]
fn registry_rejects_empty_checks_unknown_fields_and_zero_workers() {
    use isla::isarch::fuzz::Selection;
    use support::{
        campaign::{agreeing_observation, build_mock_platform, MockPlatformRunner},
        registry::{discover_domain_fixtures, ScenarioResult},
    };

    // 1. 空检查集合绝不允许返回通过
    let empty = ScenarioResult::new("empty-guard");
    assert!(!empty.passed());

    // 2. 不存在的领域目录必须返回错误
    assert!(discover_domain_fixtures("nonexistent_domain").is_err());

    // 3. 使用真实 ScopeFixtureFile 与 load_fixture 验证 #[serde(deny_unknown_fields)] 拒绝未知字段
    let tmp = support::campaign::TempDirGuard::new("registry-unknown-field");
    let bad_path = tmp.child("bad_scope.json");
    std::fs::write(
        &bad_path,
        r#"{"name": "bad", "variants": [], "typo_field": 123}"#,
    )
    .unwrap();
    let err = support::registry::load_fixture::<scenarios::target_scope::ScopeFixtureFile>(&bad_path)
        .expect_err("真实 ScopeFixtureFile 必须通过 deny_unknown_fields 拒绝未知字段");
    assert!(err.contains("unknown field"), "unexpected error: {err}");

    // 4. Selection::new 必须拒绝 workers == 0，防止绕过校验触发内部断言
    let platform = build_mock_platform(
        |_| {},
        MockPlatformRunner::new(|sample, case, req| {
            isla::isarch::fuzz::platform::runners::ExecutionResult::new(
                req.submit_index,
                agreeing_observation(sample, case),
            )
        }),
    );
    assert!(Selection::new(platform, 0).is_err());
}
