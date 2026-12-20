//! 独立外部行为测试集成套件（`cargo test --test fuzz_behavioral`）：
//! 1. 仅通过 `isla` 对外公开 API 驱动 12 个纯抽象、零业务耦合的 fuzz 核心行为场景；
//! 2. 验证所有场景在生产逻辑下 100% PASS；
//! 3. 验证 `--simulate-broken` 反例模式下确实触发截然不同的 FAIL 诊断输出与 `[VIOLATION]` 明细。

#[allow(dead_code)]
#[path = "driver.rs"]
mod driver;

use std::path::PathBuf;

fn scenario_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("test/fuzz/scenarios").join(name)
}

fn assert_prod_passes_and_broken_fails(file: &str, expected_violations: &[&str]) {
    let path = scenario_path(file);

    let prod = driver::run_scenario_file(&path, false).unwrap();
    let prod_text = prod.render();
    assert!(prod.passed(), "production behavioral test {file} failed:\n{prod_text}");
    assert!(prod_text.contains("VERDICT: PASS"));

    let broken = driver::run_scenario_file(&path, true).unwrap();
    let broken_text = broken.render();
    assert!(!broken.passed(), "broken baseline for {file} must fail:\n{broken_text}");
    assert!(broken_text.contains("VERDICT: FAIL"));
    for v in expected_violations {
        assert!(
            broken_text.contains(v),
            "expected violation {v:?} in broken output for {file}:\n{broken_text}"
        );
    }
    assert_ne!(prod_text, broken_text);
}

#[test]
fn behavioral_unified_antistarvation_passes_and_broken_baseline_fails_visibly() {
    assert_prod_passes_and_broken_fails(
        "unified_antistarvation.json",
        &[
            "[VIOLATION] unscheduled_cold_decay",
            "[VIOLATION] max_hot_score_multiplier",
            "[VIOLATION] overdue_window_after_grow",
            "[VIOLATION] cold_target_hits[zADD]",
            "[VIOLATION] cold_target_hits[zLUI]",
        ],
    );
}

#[test]
fn behavioral_target_scope_vs_aux_pool_passes_and_broken_baseline_catches_leaks() {
    assert_prod_passes_and_broken_fails(
        "target_scope_vs_aux_pool.json",
        &[
            "[VIOLATION] scoped_load_store::zero_scope_leaks",
            "[VIOLATION] contrast::scoped_differs_from_unscoped",
        ],
    );
}

#[test]
fn behavioral_dag_path_jump_plan() {
    assert_prod_passes_and_broken_fails(
        "dag_path_jump_plan.json",
        &[
            "[VIOLATION] near_tier1_same_path_flip",
            "[VIOLATION] exhausted_and_unvisited_flip_filtered",
            "[VIOLATION] far_tier1_diff_terminal_first",
            "[VIOLATION] far_tier3_light_before_heavy",
        ],
    );
}

#[test]
fn behavioral_semantic_prior_sliding_window() {
    assert_prod_passes_and_broken_fails(
        "semantic_prior_sliding_window.json",
        &[
            "[VIOLATION] stagnant_floor_strictly_positive",
            "[VIOLATION] dynamic_overtake_low_over_high",
            "[VIOLATION] disabled_returns_unit_weight",
        ],
    );
}

#[test]
fn behavioral_data_diversity_feedback() {
    assert_prod_passes_and_broken_fails(
        "data_diversity_feedback.json",
        &[
            "[VIOLATION] nan_boxed_f32_in_64bit_detected",
            "[VIOLATION] same_path_distinct_data_novel",
            "[VIOLATION] u128_fingerprint_json_roundtrip",
        ],
    );
}

#[test]
fn behavioral_vector_feedback_and_cycle_delta() {
    assert_prod_passes_and_broken_fails(
        "vector_feedback_and_cycle_delta.json",
        &[
            "[VIOLATION] hifuzz_dim_weights_monotonic_decay",
            "[VIOLATION] uncore_and_noise_zero_gain",
            "[VIOLATION] fcov_isa_2d_novel_after_1d_sat",
            "[VIOLATION] passive_cycle_delta_tiers",
            "[VIOLATION] mode_isolation_fcov_data_vs_dd",
        ],
    );
}

#[test]
fn behavioral_compact_journal_recovery() {
    assert_prod_passes_and_broken_fails(
        "compact_journal_recovery.json",
        &[
            "[VIOLATION] point_table_sparse_lossless_roundtrip",
            "[VIOLATION] crash_recovery_truncates_to_last_commit",
            "[VIOLATION] tamper_committed_stream_fails_fast",
        ],
    );
}

#[test]
fn behavioral_corpus_dedup_and_reconfirm() {
    assert_prod_passes_and_broken_fails(
        "corpus_dedup_and_reconfirm.json",
        &[
            "[VIOLATION] input_key_invariant_to_metadata",
            "[VIOLATION] reconfirm_compacts_subset_class_ids",
            "[VIOLATION] narrow_scope_resume_never_reuses_disk_id",
        ],
    );
}

#[test]
fn behavioral_lazy_seed_fair_ordering() {
    assert_prod_passes_and_broken_fails(
        "lazy_seed_fair_ordering.json",
        &[
            "[VIOLATION] ascending_clause_size_and_normal_first",
            "[VIOLATION] class_limit_fair_truncation",
        ],
    );
}

#[test]
fn behavioral_autobalance_and_gates() {
    assert_prod_passes_and_broken_fails(
        "autobalance_and_gates.json",
        &[
            "[VIOLATION] budget_conserved_and_non_yielding",
            "[VIOLATION] nominal_core_floor_no_oversubscribe",
            "[VIOLATION] gate_excess_only_shrink_and_close",
            "[VIOLATION] parallelism_guard_3_long_runs_rule",
            "[VIOLATION] hot_reload_invalid_toml_preserves_old",
        ],
    );
}

#[test]
fn behavioral_three_way_oracle_and_policy() {
    assert_prod_passes_and_broken_fails(
        "three_way_oracle_and_policy.json",
        &[
            "[VIOLATION] source_priv_mismatch_disagrees",
            "[VIOLATION] unmodeled_empty_poststate_rejected",
            "[VIOLATION] known_bug_policy_filter_guide_seed",
        ],
    );
}

#[test]
fn behavioral_round_and_stop_invariants() {
    assert_prod_passes_and_broken_fails(
        "round_and_stop_invariants.json",
        &[
            "[VIOLATION] round_inactive_class_non_blocking",
            "[VIOLATION] stop_consecutive_invalid_reset_and_fuse",
            "[VIOLATION] feedback_none_suppresses_stall_stop",
            "[VIOLATION] replay_scheduler_batch_and_rr",
        ],
    );
}
