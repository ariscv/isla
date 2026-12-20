//! 独立外部行为测试集成套件（`cargo test --test fuzz_behavioral`）：
//! 1. 仅通过 `isla` 对外公开 API 驱动真实调度器与范围隔离引擎；
//! 2. 验证所有虚拟文本场景在生产逻辑下 100% PASS；
//! 3. 验证 `--simulate-broken` 反例模式下确实触发截然不同的 FAIL 诊断输出与违例明细。

#[allow(dead_code)]
#[path = "driver.rs"]
mod driver;

use std::path::PathBuf;

fn scenario_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("test/fuzz/scenarios").join(name)
}

#[test]
fn behavioral_unified_antistarvation_passes_and_broken_baseline_fails_visibly() {
    let path = scenario_path("unified_antistarvation.json");

    let prod = driver::run_scenario_file(&path, false).unwrap();
    let prod_text = prod.render();
    assert!(prod.passed(), "production behavioral test failed:\n{prod_text}");
    assert!(prod_text.contains("VERDICT: PASS"));

    let broken = driver::run_scenario_file(&path, true).unwrap();
    let broken_text = broken.render();
    assert!(!broken.passed(), "broken baseline must fail behavioral checks:\n{broken_text}");
    assert!(broken_text.contains("VERDICT: FAIL"));
    assert!(broken_text.contains("[VIOLATION] unscheduled_cold_decay"));
    assert!(broken_text.contains("[VIOLATION] max_hot_score_multiplier"));
    assert!(broken_text.contains("[VIOLATION] overdue_window_after_grow"));
    assert!(broken_text.contains("[VIOLATION] cold_target_hits[zADD]"));
    assert!(broken_text.contains("[VIOLATION] cold_target_hits[zLUI]"));
    assert_ne!(prod_text, broken_text);
}

#[test]
fn behavioral_target_scope_vs_aux_pool_passes_and_broken_baseline_catches_leaks() {
    let path = scenario_path("target_scope_vs_aux_pool.json");

    let prod = driver::run_scenario_file(&path, false).unwrap();
    let prod_text = prod.render();
    assert!(prod.passed(), "production target_scope behavioral test failed:\n{prod_text}");
    assert!(prod_text.contains("VERDICT: PASS"));

    let broken = driver::run_scenario_file(&path, true).unwrap();
    let broken_text = broken.render();
    assert!(!broken.passed(), "broken baseline must fail scope isolation checks:\n{broken_text}");
    assert!(broken_text.contains("VERDICT: FAIL"));
    assert!(broken_text.contains("[VIOLATION] scoped_load_store::zero_scope_leaks"));
    assert!(broken_text.contains("[VIOLATION] contrast::scoped_differs_from_unscoped"));
    assert_ne!(prod_text, broken_text);
}
