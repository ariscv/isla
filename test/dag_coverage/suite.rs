//! 独立黑盒行为测试：DAG Coverage（架构守卫类覆盖率）。
//!
//! 仅通过 `isla::isarch::fuzz` 对外公开的最小抽象 API 驱动，与具体 RISC-V 业务零耦合：
//! 1. O(V + E) 图遍历 / 树形 DP 统计总 class 数（空图、线性路径、串联、嵌套互斥、Dead、跨子句、防溢出）；
//! 2. 单指令分类、严格去重与非法/范围外观测防护；
//! 3. 多指令 payload 全部点亮、用例内/跨用例去重及单指令混合累计；
//! 4. 输出契约（`<covered>/<total>`、精确 `f64` 百分比、格式化百分比、`0/0` 与 `100%` 边界、JSON 契约）。

use isla::isarch::fuzz::{DagClassKey, DagCoverageReport, DagCoverageTracker, DagGuardNode, DagPathSpec, GuardArm};

fn root(id: usize) -> DagGuardNode {
    DagGuardNode::root(id)
}

fn child(id: usize, parent: usize, arm: GuardArm) -> DagGuardNode {
    DagGuardNode::child(id, parent, arm)
}

fn dead_root(id: usize) -> DagGuardNode {
    DagGuardNode::dead_root(id)
}

fn dead_child(id: usize, parent: usize, arm: GuardArm) -> DagGuardNode {
    DagGuardNode::dead_child(id, parent, arm)
}

fn class_key(clause: &str, sig: u64, gv: &str) -> DagClassKey {
    DagClassKey::new(clause, sig, gv)
}

#[test]
fn empty_dag_has_zero_total_and_safe_zero_percentage() {
    let tracker = DagCoverageTracker::new(Vec::<DagPathSpec>::new()).unwrap();
    let report: DagCoverageReport = tracker.report();

    assert_eq!(report.covered(), 0);
    assert_eq!(report.total(), 0);
    assert_eq!(report.fraction(), "0/0");
    assert!(!report.percentage().is_nan());
    assert!(report.percentage().is_finite());
    assert_eq!(report.percentage(), 0.0);
    assert_eq!(report.percentage_formatted(), "0.00%");
    assert_eq!(report.covered_paths(), 0);
    assert_eq!(report.total_paths(), 0);
    assert_eq!(report.rejected_observations(), 0);
}

#[test]
fn single_linear_path_without_guards_has_one_class() {
    let mut tracker = DagCoverageTracker::new([DagPathSpec::new("C0", 100, vec![])]).unwrap();

    assert_eq!(tracker.total_classes(), 1);
    assert_eq!(tracker.path_total_classes("C0", 100), Some(1));
    assert_eq!(tracker.report().fraction(), "0/1");
    assert_eq!(tracker.report().percentage(), 0.0);
    assert_eq!(tracker.report().percentage_formatted(), "0.00%");

    assert!(tracker.record_class(&class_key("C0", 100, "")));
    assert!(!tracker.record_class(&class_key("C0", 100, "")));

    let report = tracker.report();
    assert_eq!(report.covered(), 1);
    assert_eq!(report.total(), 1);
    assert_eq!(report.fraction(), "1/1");
    assert_eq!(report.percentage(), 100.0);
    assert_eq!(report.percentage_formatted(), "100.00%");
    assert_eq!(report.covered_paths(), 1);
    assert_eq!(report.total_paths(), 1);
}

#[test]
fn serial_root_guards_multiply_and_saturate_without_overflow() {
    let tracker = DagCoverageTracker::new([DagPathSpec::new("SERIAL", 1, vec![root(0), root(1), root(2)])]).unwrap();
    assert_eq!(tracker.total_classes(), 8);

    // 127 个独立 root 守卫：2^127 仍在 u128 精确表示范围内。
    let wide_127: Vec<_> = (0..127).map(root).collect();
    let tracker_127 = DagCoverageTracker::new([DagPathSpec::new("WIDE127", 2, wide_127)]).unwrap();
    assert_eq!(tracker_127.total_classes(), 1u128 << 127);

    // 200 个独立 root 守卫：饱和为 u128::MAX，绝不溢出 panic，且 O(V+E) 瞬时完成。
    let wide_200: Vec<_> = (0..200).map(root).collect();
    let tracker_200 = DagCoverageTracker::new([DagPathSpec::new("WIDE200", 3, wide_200)]).unwrap();
    assert_eq!(tracker_200.total_classes(), u128::MAX);
}

#[test]
fn nested_and_mutually_exclusive_guards_follow_tree_dp_and_enforce_canonical_vectors() {
    // Path 1: root 0 -> then child 1 (no else child): dp(0) = 2 + 1 = 3
    // Canonical guard order: [0, 1]. Valid: "00", "10", "11". Invalid: "01".
    let p1 = DagPathSpec::new("NESTED", 1, vec![root(0), child(1, 0, GuardArm::Then)]);

    // Path 2: root 0 -> then child 1, else child 2: dp(0) = 2 + 2 = 4
    // Canonical guard order: [0, 1, 2]. Valid: "000", "001", "100", "110".
    // Invalid: "010", "011", "101", "111".
    let p2 = DagPathSpec::new("MUTEX", 2, vec![root(0), child(1, 0, GuardArm::Then), child(2, 0, GuardArm::Else)]);

    // Path 3: children listed BEFORE parent in input; deep nested:
    // root 10 -> then: serial(20, 30) => 2*2=4; else: 40 -> then: 50 => 2+1=3; total = 4 + 3 = 7.
    let p3 = DagPathSpec::new(
        "DEEP",
        3,
        vec![
            child(50, 40, GuardArm::Then),
            child(30, 10, GuardArm::Then),
            child(40, 10, GuardArm::Else),
            child(20, 10, GuardArm::Then),
            root(10),
        ],
    );

    // Path 4: dead guard nodes do not multiply classes.
    // root 0 (live) + root 1 (dead) => 2; dead child under live root => still 2.
    let p4 = DagPathSpec::new("DEAD_MIX", 4, vec![root(0), dead_root(1), dead_child(2, 0, GuardArm::Then)]);

    let mut tracker = DagCoverageTracker::new([p1, p2, p3, p4]).unwrap();
    assert_eq!(tracker.path_total_classes("NESTED", 1), Some(3));
    assert_eq!(tracker.path_total_classes("MUTEX", 2), Some(4));
    assert_eq!(tracker.path_total_classes("DEEP", 3), Some(7));
    assert_eq!(tracker.path_total_classes("DEAD_MIX", 4), Some(2));
    assert_eq!(tracker.total_classes(), 16);

    // Path 1: non-canonical "01" (inactive then-child set to 1) must be rejected.
    assert!(!tracker.record_class(&class_key("NESTED", 1, "01")));
    assert_eq!(tracker.covered_classes(), 0);
    assert_eq!(tracker.report().rejected_observations(), 1);

    // Path 1: all 3 valid canonical classes accepted.
    assert!(tracker.record_class(&class_key("NESTED", 1, "00")));
    assert!(tracker.record_class(&class_key("NESTED", 1, "10")));
    assert!(tracker.record_class(&class_key("NESTED", 1, "11")));
    assert_eq!(tracker.covered_classes(), 3);

    // Path 2: mutually exclusive inactive arms set to 1 must be rejected.
    assert!(!tracker.record_class(&class_key("MUTEX", 2, "111")));
    assert!(!tracker.record_class(&class_key("MUTEX", 2, "010")));
    assert!(!tracker.record_class(&class_key("MUTEX", 2, "101")));
    assert_eq!(tracker.report().rejected_observations(), 4);

    // Path 2: valid canonical classes accepted.
    assert!(tracker.record_class(&class_key("MUTEX", 2, "000")));
    assert!(tracker.record_class(&class_key("MUTEX", 2, "001")));
    assert!(tracker.record_class(&class_key("MUTEX", 2, "100")));
    assert!(tracker.record_class(&class_key("MUTEX", 2, "110")));
    assert_eq!(tracker.covered_classes(), 7);

    // Path 4: dead guard bits must be '0'; setting a dead bit to '1' is rejected.
    assert!(!tracker.record_class(&class_key("DEAD_MIX", 4, "010")));
    assert!(!tracker.record_class(&class_key("DEAD_MIX", 4, "101")));
    assert!(tracker.record_class(&class_key("DEAD_MIX", 4, "000")));
    assert!(tracker.record_class(&class_key("DEAD_MIX", 4, "100")));
    assert_eq!(tracker.covered_classes(), 9);
}

#[test]
fn multi_path_cross_clause_same_signature_are_distinct_and_duplicates_or_invalid_graphs_fail() {
    let mut tracker = DagCoverageTracker::new([
        DagPathSpec::new("CLAUSE_A", 42, vec![root(0)]),
        DagPathSpec::new("CLAUSE_B", 42, vec![root(0), root(1)]),
    ])
    .unwrap();

    assert_eq!(tracker.total_classes(), 6);
    assert_eq!(tracker.report().total_paths(), 2);

    assert!(tracker.record_class(&class_key("CLAUSE_A", 42, "1")));
    assert!(tracker.record_class(&class_key("CLAUSE_B", 42, "10")));
    assert_eq!(tracker.covered_classes(), 2);
    assert_eq!(tracker.report().covered_paths(), 2);

    // Duplicate (clause_id, path_signature) must be rejected on construction.
    assert!(DagCoverageTracker::new([
        DagPathSpec::new("CLAUSE_A", 42, vec![root(0)]),
        DagPathSpec::new("CLAUSE_A", 42, vec![root(1)]),
    ])
    .is_err());

    // Missing parent node must be rejected.
    assert!(DagCoverageTracker::new([DagPathSpec::new("ORPHAN", 1, vec![child(2, 999, GuardArm::Then)],)]).is_err());

    // Cycle in parent links must be rejected.
    assert!(DagCoverageTracker::new([DagPathSpec::new(
        "CYCLE",
        1,
        vec![child(1, 2, GuardArm::Then), child(2, 1, GuardArm::Else)],
    )])
    .is_err());

    // Duplicate record_id within the same path must be rejected.
    assert!(DagCoverageTracker::new([DagPathSpec::new("DUP_ID", 1, vec![root(7), root(7)])]).is_err());
}

#[test]
fn single_instruction_dedup_and_invalid_observations_do_not_pollute() {
    let mut tracker = DagCoverageTracker::new([
        DagPathSpec::new("ADD", 10, vec![root(0)]),
        DagPathSpec::new("SUB", 20, vec![root(0), root(1)]),
    ])
    .unwrap();
    assert_eq!(tracker.total_classes(), 6);

    // Same class hit 5 times -> counted once.
    assert!(tracker.record_class(&class_key("ADD", 10, "0")));
    for _ in 0..4 {
        assert!(!tracker.record_class(&class_key("ADD", 10, "0")));
    }
    assert_eq!(tracker.covered_classes(), 1);
    assert_eq!(tracker.report().fraction(), "1/6");

    // Accumulate 2 more distinct classes -> 3/6 = 50.00%.
    assert!(tracker.record_class(&class_key("SUB", 20, "01")));
    assert!(tracker.record_class(&class_key("SUB", 20, "10")));
    assert_eq!(tracker.report().fraction(), "3/6");
    assert_eq!(tracker.report().percentage(), 50.0);
    assert_eq!(tracker.report().percentage_formatted(), "50.00%");

    // Out-of-scope / malformed classes must be rejected without mutating numerator or denominator.
    let invalid_cases = [
        class_key("UNKNOWN", 10, "0"),
        class_key("ADD", 999, "0"),
        class_key("ADD", 10, ""),
        class_key("ADD", 10, "01"),
        class_key("SUB", 20, "1x"),
    ];
    for bad in &invalid_cases {
        assert!(!tracker.record_class(bad));
    }
    let report = tracker.report();
    assert_eq!(report.covered(), 3);
    assert_eq!(report.total(), 6);
    assert_eq!(report.fraction(), "3/6");
    assert_eq!(report.percentage(), 50.0);
    assert_eq!(report.rejected_observations(), invalid_cases.len());
}

#[test]
fn multi_instruction_payload_lights_all_payload_classes_and_dedups() {
    // P_ADD: 2 classes, P_LD: 3 classes (root 0 -> then child 1), P_BR: 4 classes (2 serial roots). Total = 9.
    let mut tracker = DagCoverageTracker::new([
        DagPathSpec::new("P_ADD", 1, vec![root(0)]),
        DagPathSpec::new("P_LD", 2, vec![root(0), child(1, 0, GuardArm::Then)]),
        DagPathSpec::new("P_BR", 3, vec![root(0), root(1)]),
    ])
    .unwrap();
    assert_eq!(tracker.total_classes(), 9);

    // Multi-instruction testcase 1: 3 payload instructions, all distinct -> lights all 3.
    let tc1 = vec![class_key("P_ADD", 1, "0"), class_key("P_LD", 2, "11"), class_key("P_BR", 3, "10")];
    assert_eq!(tracker.record_testcase(&tc1), 3);
    let r1 = tracker.report();
    assert_eq!(r1.covered(), 3);
    assert_eq!(r1.total(), 9);
    assert_eq!(r1.fraction(), "3/9");
    assert_eq!(r1.percentage(), 300.0 / 9.0);
    assert_eq!(r1.percentage_formatted(), "33.33%");
    assert_eq!(r1.covered_paths(), 3);

    // Multi-instruction testcase 2: contains intra-case duplicate + cross-case duplicate + 1 new payload class.
    let tc2 = vec![class_key("P_ADD", 1, "0"), class_key("P_ADD", 1, "0"), class_key("P_LD", 2, "00")];
    assert_eq!(tracker.record_testcase(&tc2), 1);
    assert_eq!(tracker.report().fraction(), "4/9");

    // Single-instruction testcase 3 mixed with multi-instruction history.
    let tc3 = vec![class_key("P_BR", 3, "01")];
    assert_eq!(tracker.record_testcase(&tc3), 1);
    assert_eq!(tracker.report().fraction(), "5/9");

    // Empty payload (e.g., no payload classes) changes nothing.
    assert_eq!(tracker.record_testcase(&[]), 0);
    assert_eq!(tracker.report().fraction(), "5/9");

    // Multi-instruction testcase with 1 invalid non-canonical class + 1 valid new class.
    let tc4 = vec![class_key("P_LD", 2, "01"), class_key("P_ADD", 1, "1")];
    assert_eq!(tracker.record_testcase(&tc4), 1);
    let r4 = tracker.report();
    assert_eq!(r4.covered(), 6);
    assert_eq!(r4.total(), 9);
    assert_eq!(r4.fraction(), "6/9");
    assert_eq!(r4.percentage_formatted(), "66.67%");
    assert_eq!(r4.rejected_observations(), 1);
}

#[test]
fn output_contract_partial_full_and_json_serialization() {
    // 3 paths * 4 classes = 12 total classes.
    let mut tracker = DagCoverageTracker::new([
        DagPathSpec::new("C1", 1, vec![root(0), root(1)]),
        DagPathSpec::new("C2", 2, vec![root(0), root(1)]),
        DagPathSpec::new("C3", 3, vec![root(0), root(1)]),
    ])
    .unwrap();
    assert_eq!(tracker.total_classes(), 12);

    // 3/12 = 25.00%
    assert_eq!(
        tracker.record_testcase(&[class_key("C1", 1, "00"), class_key("C1", 1, "01"), class_key("C2", 2, "10"),]),
        3
    );
    let mid = tracker.report();
    assert_eq!(mid.fraction(), "3/12");
    assert_eq!(mid.percentage(), 25.0);
    assert_eq!(mid.percentage_formatted(), "25.00%");

    let json = tracker.to_json();
    assert_eq!(json["covered"], serde_json::json!(3));
    assert_eq!(json["total"], serde_json::json!(12));
    assert_eq!(json["fraction"], serde_json::json!("3/12"));
    assert_eq!(json["percentage"], serde_json::json!(25.0));
    assert_eq!(json["percentage_formatted"], serde_json::json!("25.00%"));
    assert_eq!(json["covered_paths"], serde_json::json!(2));
    assert_eq!(json["total_paths"], serde_json::json!(3));
    assert_eq!(json["rejected_observations"], serde_json::json!(0));

    // Cover all remaining 9 classes -> 12/12 = 100.00%
    let rest = [
        class_key("C1", 1, "10"),
        class_key("C1", 1, "11"),
        class_key("C2", 2, "00"),
        class_key("C2", 2, "01"),
        class_key("C2", 2, "11"),
        class_key("C3", 3, "00"),
        class_key("C3", 3, "01"),
        class_key("C3", 3, "10"),
        class_key("C3", 3, "11"),
    ];
    assert_eq!(tracker.record_testcase(&rest), 9);
    let full = tracker.report();
    assert_eq!(full.covered(), 12);
    assert_eq!(full.total(), 12);
    assert_eq!(full.fraction(), "12/12");
    assert_eq!(full.percentage(), 100.0);
    assert_eq!(full.percentage_formatted(), "100.00%");
    assert_eq!(full.covered_paths(), 3);
    assert_eq!(full.total_paths(), 3);

    // 验证小分母与超 u64::MAX 大分母（2^64、2^127、u128::MAX）的 JSON 序列化与 DagCoverageReport 反序列化无损往返。
    let full_rt: DagCoverageReport = serde_json::from_value(full.to_json()).unwrap();
    assert_eq!(full_rt, full);

    for (width, expected_total) in [(64usize, 1u128 << 64), (127, 1u128 << 127), (200, u128::MAX)] {
        let guards: Vec<_> = (0..width).map(root).collect();
        let mut wide = DagCoverageTracker::new([DagPathSpec::new("WIDE", width as u64, guards)]).unwrap();
        let gv = "0".repeat(width);
        assert!(wide.record_class(&class_key("WIDE", width as u64, &gv)));
        let report = wide.report();
        assert_eq!(report.covered(), 1);
        assert_eq!(report.total(), expected_total);
        assert_eq!(report.fraction(), format!("1/{expected_total}"));

        let via_to_json = wide.to_json();
        let via_serde = serde_json::to_value(&report).unwrap();
        assert_eq!(via_to_json, via_serde);
        let decoded: DagCoverageReport = serde_json::from_value(via_serde).unwrap();
        assert_eq!(decoded, report);
    }

    // 兼容超 u64::MAX 的裸 JSON 整数文本反序列化（含 2^64、2^64 + 1、2^127、u128::MAX，绝不经 f64 丢精度）。
    for raw_total in [u128::from(u64::MAX), 1u128 << 64, (1u128 << 64) + 1, 1u128 << 127, u128::MAX] {
        let raw_json = format!(
            r#"{{"covered":1,"total":{raw_total},"fraction":"1/{raw_total}","percentage":0.0,"percentage_formatted":"0.00%","covered_paths":1,"total_paths":1,"rejected_observations":0}}"#
        );
        let decoded: DagCoverageReport = serde_json::from_str(&raw_json).unwrap();
        assert_eq!(decoded.covered(), 1);
        assert_eq!(decoded.total(), raw_total);
        assert_eq!(decoded.fraction(), format!("1/{raw_total}"));
    }
}
