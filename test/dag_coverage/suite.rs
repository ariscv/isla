//! 独立黑盒行为测试：DAG Guard-Arm Coverage（线性 O(V) 架构守卫分支臂覆盖率）及在线/离线双路线契约。
//!
//! 仅通过 `isla::isarch::fuzz` 对外公开的最小抽象 API 驱动，与具体 RISC-V/RTL 业务零耦合：
//! 1. 抽象 DAG 拓扑与校验（空图、0 守卫线性路径、多根串联、嵌套互斥、多层 dead 子树、非激活父节点下 Else 子节点、子节点先于父节点、深链迭代遍历、非法图拒绝）；
//! 2. 单个 live guard-arm 线性 O(V) 分母与激活点亮、参数化非法观测防污染、跨签名唯一键、向量附注与分支臂独立性、多指令 payload 点亮与去重；
//! 3. 在线独立计时线程定频采样契约（t=0 首帧、主线程阻塞时不漏拍且采样到更新快照、finish() 与 Drop 立即唤醒并刷出终帧、JSONL 字段精确结构）；
//! 4. 离线逐 ELF 打标器与宽松清单契约（空/注释/纯列表/`id [ts] elf_path` TSV、`--interval` 可选、非自证字面量 `hit_guards`/`class_hash` 顺序无关与防仅计长度、乱序时间分桶与空桶边界、在线==离线严格一致）。

use isla::isarch::fuzz::{
    aggregate_replay_timeseries, compute_guard_class_hash, parse_replay_manifest, DagClassKey, DagCovLiveSnapshot,
    DagCovTimeseriesPoint, DagCovTimeseriesSampler, DagCoverageReport, DagCoverageTracker, DagGuardNode, DagPathSpec,
    GuardArm, OfflineDagCovTagger, OfflineElfTagRecord,
};
use std::path::PathBuf;
use std::sync::{
    atomic::{AtomicU64, AtomicUsize, Ordering},
    Arc, Condvar, Mutex,
};
use std::time::{Duration, Instant};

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

fn temp_test_file(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "isla-dag-arm-cov-{tag}-{}-{}",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir.join("dag-coverage-timeseries.jsonl")
}

#[test]
fn empty_dag_has_zero_guards_and_safe_zero_ratio_without_nan() {
    let tracker = DagCoverageTracker::new(Vec::<DagPathSpec>::new()).unwrap();
    let report: DagCoverageReport = tracker.report();

    assert_eq!(report.covered_guards(), 0);
    assert_eq!(report.total_guards(), 0);
    assert_eq!(report.fraction(), "0/0");
    assert!(!report.ratio().is_nan());
    assert!(report.ratio().is_finite());
    assert_eq!(report.ratio(), 0.0);
    assert!(!report.percentage().is_nan());
    assert!(report.percentage().is_finite());
    assert_eq!(report.percentage(), 0.0);
    assert_eq!(report.percentage_formatted(), "0.00%");
    assert_eq!(report.covered_paths(), 0);
    assert_eq!(report.total_paths(), 0);
    assert_eq!(report.unique_guard_vectors(), 0);
    assert_eq!(report.rejected_observations(), 0);
}

#[test]
fn zero_guard_linear_path_lights_path_coverage_with_safe_zero_guard_denominator() {
    let mut tracker = DagCoverageTracker::new([DagPathSpec::new("LINEAR", 100, vec![])]).unwrap();

    assert_eq!(tracker.total_guards(), 0);
    assert_eq!(tracker.path_total_guards("LINEAR", 100), Some(0));
    assert_eq!(tracker.report().fraction(), "0/0");
    assert_eq!(tracker.report().ratio(), 0.0);
    assert_eq!(tracker.report().percentage_formatted(), "0.00%");
    assert_eq!(tracker.report().covered_paths(), 0);
    assert_eq!(tracker.report().total_paths(), 1);

    // 0 守卫线性路径合法观测：新点亮 0 条 guard-arm，但点亮终结路径覆盖与 unique_guard_vectors。
    assert_eq!(tracker.record_class(&class_key("LINEAR", 100, "")), Some(0));
    assert_eq!(tracker.record_class(&class_key("LINEAR", 100, "")), Some(0));

    // 非法非空向量被拒绝且不污染状态。
    assert_eq!(tracker.record_class(&class_key("LINEAR", 100, "0")), None);

    let report = tracker.report();
    assert_eq!(report.covered_guards(), 0);
    assert_eq!(report.total_guards(), 0);
    assert_eq!(report.fraction(), "0/0");
    assert_eq!(report.ratio(), 0.0);
    assert!(!report.ratio().is_nan());
    assert_eq!(report.percentage(), 0.0);
    assert_eq!(report.percentage_formatted(), "0.00%");
    assert_eq!(report.covered_paths(), 1);
    assert_eq!(report.total_paths(), 1);
    assert_eq!(report.unique_guard_vectors(), 1);
    assert_eq!(report.rejected_observations(), 1);
}

#[test]
fn serial_roots_and_deep_chain_scale_linearly_and_track_vectors_independently() {
    // 2 个独立 root 守卫 -> 线性 4 条 live guard-arm；验证新向量新增 0 臂时 unique_guard_vectors 仍独立递增。
    let mut pair_tracker = DagCoverageTracker::new([DagPathSpec::new("PAIR", 1, vec![root(10), root(20)])]).unwrap();
    assert_eq!(pair_tracker.total_guards(), 4);
    assert_eq!(pair_tracker.record_class(&class_key("PAIR", 1, "00")), Some(2));
    assert_eq!(pair_tracker.record_class(&class_key("PAIR", 1, "11")), Some(2));
    // "01" 是首次出现的合法向量，但两条臂均已点亮 -> 返回 Some(0)，覆盖仍 4/4，unique_guard_vectors 增至 3。
    assert_eq!(pair_tracker.record_class(&class_key("PAIR", 1, "01")), Some(0));
    let pair_report = pair_tracker.report();
    assert_eq!(pair_report.covered_guards(), 4);
    assert_eq!(pair_report.total_guards(), 4);
    assert_eq!(pair_report.fraction(), "4/4");
    assert_eq!(pair_report.unique_guard_vectors(), 3);

    // 200 个独立 root 守卫 -> 线性 2 * 200 = 400 条 live guard-arm（彻底消除笛卡尔积爆炸）。
    let wide_200: Vec<_> = (0..200).map(root).collect();
    let mut tracker_200 = DagCoverageTracker::new([DagPathSpec::new("WIDE200", 2, wide_200)]).unwrap();
    assert_eq!(tracker_200.total_guards(), 400);
    assert_eq!(tracker_200.record_class(&class_key("WIDE200", 2, &"0".repeat(200))), Some(200));
    let mid = tracker_200.report();
    assert_eq!(mid.fraction(), "200/400");
    assert_eq!(mid.ratio(), 0.5);
    assert_eq!(mid.percentage(), 50.0);
    assert_eq!(mid.percentage_formatted(), "50.00%");
    assert_eq!(mid.unique_guard_vectors(), 1);
    assert_eq!(tracker_200.record_class(&class_key("WIDE200", 2, &"1".repeat(200))), Some(200));
    let full = tracker_200.report();
    assert_eq!(full.fraction(), "400/400");
    assert_eq!(full.ratio(), 1.0);
    assert_eq!(full.percentage(), 100.0);
    assert_eq!(full.percentage_formatted(), "100.00%");
    assert_eq!(full.unique_guard_vectors(), 2);

    // 2000 层深链：验证显式栈迭代遍历不栈溢出，且总臂数线性等于 4000。
    let mut deep_chain = Vec::with_capacity(2000);
    deep_chain.push(root(0));
    for i in 1..2000 {
        deep_chain.push(child(i, i - 1, GuardArm::Then));
    }
    let mut deep_tracker = DagCoverageTracker::new([DagPathSpec::new("DEEP_CHAIN", 3, deep_chain)]).unwrap();
    assert_eq!(deep_tracker.total_guards(), 4000);
    assert_eq!(deep_tracker.record_class(&class_key("DEEP_CHAIN", 3, &"1".repeat(2000))), Some(2000));
    assert_eq!(deep_tracker.covered_guards(), 2000);
}

#[test]
fn nested_mutex_deep_dead_subtrees_and_inactive_else_descendants_follow_live_arm_semantics() {
    // Path 1 (NESTED_ELSE_UNDER_INACTIVE):
    // root(100) -> then child(200) -> else child(300)。3 个 live 节点 => total_guards = 6。
    // 当 root(100) = '0' 时，child(200) 非激活取规范位 '0'，但 child(300) 作为 200 的 Else 子节点仍不可激活！
    let p1 = DagPathSpec::new(
        "INACTIVE_ELSE",
        1,
        vec![root(100), child(200, 100, GuardArm::Then), child(300, 200, GuardArm::Else)],
    );

    // Path 2 (MUTEX): root 0 -> then child 1, else child 2。3 个 live 节点 => total_guards = 6。
    let p2 = DagPathSpec::new("MUTEX", 2, vec![root(0), child(1, 0, GuardArm::Then), child(2, 0, GuardArm::Else)]);

    // Path 3 (DEEP_UNORDERED): 非连续编号且子节点先于父节点。5 个 live 节点 => total_guards = 10。
    // 输入索引: 0->50(then of 40), 1->30(then of 10), 2->40(else of 10), 3->20(then of 10), 4->10(root).
    // 规范前序坐标: [10, 30, 40, 50, 20]。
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

    // Path 4 (MULTI_LEVEL_DEAD_SUBTREE):
    // root(0) -> dead_child(10, 0, Then) -> child(20, 10, Then) -> child(30, 20, Else)
    // 以及 dead_root(40) -> child(50, 40, Else) -> child(60, 50, Then)。
    // 孙节点 30 与 60 的直接父节点均未标 dead，但祖先链含 dead，必须全部不可达且不计入分母！
    // 仅 root(0) 为 live => total_guards = 2。
    let p4 = DagPathSpec::new(
        "DEAD_MULTI",
        4,
        vec![
            root(0),
            dead_child(10, 0, GuardArm::Then),
            child(20, 10, GuardArm::Then),
            child(30, 20, GuardArm::Else),
            dead_root(40),
            child(50, 40, GuardArm::Else),
            child(60, 50, GuardArm::Then),
        ],
    );

    let mut tracker = DagCoverageTracker::new([p1, p2, p3, p4]).unwrap();
    assert_eq!(tracker.path_total_guards("INACTIVE_ELSE", 1), Some(6));
    assert_eq!(tracker.path_total_guards("MUTEX", 2), Some(6));
    assert_eq!(tracker.path_total_guards("DEEP", 3), Some(10));
    assert_eq!(tracker.path_total_guards("DEAD_MULTI", 4), Some(2));
    assert_eq!(tracker.total_guards(), 24);

    // INACTIVE_ELSE: root(100)=0 时，child(200) 非激活，故其 Else 子节点 child(300) 亦不可激活：
    // "001" 必须拒绝；"000" 仅点亮 100:else（1 条臂，绝不可点亮 200:else 或 300:else）！
    assert_eq!(tracker.record_class(&class_key("INACTIVE_ELSE", 1, "001")), None);
    assert_eq!(tracker.record_class(&class_key("INACTIVE_ELSE", 1, "000")), Some(1));
    // 随后 "100" 激活 100:then, 200:else, 300:else -> 全部 3 条均应为新臂（证明此前 "000" 未误点亮 200/300）！
    assert_eq!(tracker.record_class(&class_key("INACTIVE_ELSE", 1, "100")), Some(3));
    assert_eq!(tracker.record_class(&class_key("INACTIVE_ELSE", 1, "101")), Some(1));
    assert_eq!(tracker.record_class(&class_key("INACTIVE_ELSE", 1, "110")), Some(1));
    assert_eq!(tracker.covered_guards(), 6);

    // MUTEX: 合法向量逐臂点亮 -> +2, +1, +2, +1 = +6（共 12）。
    assert_eq!(tracker.record_class(&class_key("MUTEX", 2, "000")), Some(2));
    assert_eq!(tracker.record_class(&class_key("MUTEX", 2, "001")), Some(1));
    assert_eq!(tracker.record_class(&class_key("MUTEX", 2, "100")), Some(2));
    assert_eq!(tracker.record_class(&class_key("MUTEX", 2, "110")), Some(1));
    assert_eq!(tracker.covered_guards(), 12);

    // DEEP (preorder [10, 30, 40, 50, 20]):
    // "00110" => 10=0(else), 30 inactive, 40=1(then), 50=1(then), 20 inactive -> 合法，点亮 3 条臂。
    assert_eq!(tracker.record_class(&class_key("DEEP", 3, "00110")), Some(3));
    assert_eq!(tracker.record_class(&class_key("DEEP", 3, "01000")), None);
    assert_eq!(tracker.covered_guards(), 15);

    // DEAD_MULTI (preorder [0, 10, 20, 30, 40, 50, 60]):
    // 任意 dead 节点或其多层后代位为 '1'（含孙节点 30、60）均必须拒绝。
    for bad in ["1100000", "1010000", "1001000", "0000100", "0000010", "0000001"] {
        assert_eq!(tracker.record_class(&class_key("DEAD_MULTI", 4, bad)), None, "dead 子树位 {bad} 必须拒绝");
    }
    assert_eq!(tracker.record_class(&class_key("DEAD_MULTI", 4, "0000000")), Some(1));
    assert_eq!(tracker.record_class(&class_key("DEAD_MULTI", 4, "1000000")), Some(1));
    assert_eq!(tracker.covered_guards(), 17);
}

#[test]
fn invalid_observations_never_pollute_any_report_field_and_never_prelight_arms() {
    let mut tracker = DagCoverageTracker::new([
        DagPathSpec::new("ADD", 10, vec![root(5)]),
        DagPathSpec::new("SUB", 20, vec![root(1), child(2, 1, GuardArm::Then)]),
        DagPathSpec::new(
            "DEAD_TREE",
            30,
            vec![
                root(0),
                dead_child(10, 0, GuardArm::Then),
                child(20, 10, GuardArm::Then),
                child(30, 20, GuardArm::Else),
            ],
        ),
    ])
    .unwrap();
    assert_eq!(tracker.total_guards(), 8);

    let invalid_cases = [
        class_key("UNKNOWN_CLAUSE", 10, "0"),
        class_key("ADD", 999, "0"),         // 已知子句 + 未知签名
        class_key("ADD", 10, ""),           // 有守卫路径传空向量（过短）
        class_key("ADD", 10, "01"),         // 过长
        class_key("SUB", 20, "0"),          // 非空但过短
        class_key("SUB", 20, "000"),        // 过长
        class_key("SUB", 20, "1x"),         // 非法字符
        class_key("SUB", 20, "20"),         // 非法数字字符
        class_key("SUB", 20, "01"),         // 非激活子节点置 '1'
        class_key("DEAD_TREE", 30, "1100"), // dead 子节点置 '1'
        class_key("DEAD_TREE", 30, "1010"), // dead 子树子代置 '1'
        class_key("DEAD_TREE", 30, "1001"), // dead 子树孙代置 '1'
    ];

    for (idx, bad) in invalid_cases.iter().enumerate() {
        let before = tracker.report();
        assert_eq!(tracker.record_class(bad), None, "非法观测 {bad:?} 必须拒绝");
        let after = tracker.report();
        assert_eq!(after.covered_guards(), before.covered_guards());
        assert_eq!(after.total_guards(), before.total_guards());
        assert_eq!(after.fraction(), before.fraction());
        assert_eq!(after.ratio(), before.ratio());
        assert_eq!(after.percentage(), before.percentage());
        assert_eq!(after.percentage_formatted(), before.percentage_formatted());
        assert_eq!(after.covered_paths(), before.covered_paths());
        assert_eq!(after.total_paths(), before.total_paths());
        assert_eq!(after.unique_guard_vectors(), before.unique_guard_vectors());
        assert_eq!(after.rejected_observations(), idx + 1);
    }

    // 确认前述所有拒绝未提前点亮任何臂或路径：后续合法观测应完整贡献全部新臂。
    assert_eq!(tracker.record_class(&class_key("ADD", 10, "0")), Some(1));
    assert_eq!(tracker.record_class(&class_key("ADD", 10, "1")), Some(1));
    assert_eq!(tracker.record_class(&class_key("SUB", 20, "00")), Some(1));
    assert_eq!(tracker.record_class(&class_key("SUB", 20, "10")), Some(2));
    assert_eq!(tracker.record_class(&class_key("SUB", 20, "11")), Some(1));
    assert_eq!(tracker.record_class(&class_key("DEAD_TREE", 30, "0000")), Some(1));
    assert_eq!(tracker.record_class(&class_key("DEAD_TREE", 30, "1000")), Some(1));
    let final_report = tracker.report();
    assert_eq!(final_report.covered_guards(), 8);
    assert_eq!(final_report.total_guards(), 8);
    assert_eq!(final_report.covered_paths(), 3);
    assert_eq!(final_report.rejected_observations(), invalid_cases.len());
}

#[test]
fn same_clause_different_signature_and_cross_clause_keys_are_distinct_and_invalid_graphs_fail() {
    // 同一 clause_id 不同 path_signature 拥有相同的 record_id(7) 与臂，必须独立计数！
    // 不同 clause_id 相同 path_signature(42) 亦必须独立计数！
    let mut tracker = DagCoverageTracker::new([
        DagPathSpec::new("CLAUSE_A", 42, vec![root(7)]),
        DagPathSpec::new("CLAUSE_A", 43, vec![root(7)]),
        DagPathSpec::new("CLAUSE_B", 42, vec![root(7), root(8)]),
    ])
    .unwrap();

    assert_eq!(tracker.total_guards(), 8);
    assert_eq!(tracker.report().total_paths(), 3);

    assert_eq!(tracker.record_class(&class_key("CLAUSE_A", 42, "1")), Some(1));
    assert_eq!(tracker.record_class(&class_key("CLAUSE_A", 43, "1")), Some(1));
    assert_eq!(tracker.record_class(&class_key("CLAUSE_B", 42, "10")), Some(2));
    assert_eq!(tracker.covered_guards(), 4);
    assert_eq!(tracker.report().covered_paths(), 3);

    // 重复 (clause_id, path_signature) 拒绝。
    assert!(DagCoverageTracker::new([
        DagPathSpec::new("CLAUSE_A", 42, vec![root(0)]),
        DagPathSpec::new("CLAUSE_A", 42, vec![root(1)]),
    ])
    .is_err());

    // 缺失父节点拒绝。
    assert!(DagCoverageTracker::new([DagPathSpec::new("ORPHAN", 1, vec![child(2, 999, GuardArm::Then)])]).is_err());

    // 自环拒绝。
    assert!(DagCoverageTracker::new([DagPathSpec::new("SELF_LOOP", 1, vec![child(1, 1, GuardArm::Then)])]).is_err());

    // 双节点环拒绝。
    assert!(DagCoverageTracker::new([DagPathSpec::new(
        "CYCLE",
        1,
        vec![child(1, 2, GuardArm::Then), child(2, 1, GuardArm::Else)],
    )])
    .is_err());

    // 同路径内重复 record_id 拒绝。
    assert!(DagCoverageTracker::new([DagPathSpec::new("DUP_ID", 1, vec![root(7), root(7)])]).is_err());
}

#[test]
fn multi_instruction_payload_empty_payload_dedup_and_json_roundtrip() {
    // P_ADD: 2 arms, P_LD: 4 arms (root 0 -> then child 1), P_BR: 4 arms (2 serial roots). Total = 10.
    let mut tracker = DagCoverageTracker::new([
        DagPathSpec::new("P_ADD", 1, vec![root(0)]),
        DagPathSpec::new("P_LD", 2, vec![root(0), child(1, 0, GuardArm::Then)]),
        DagPathSpec::new("P_BR", 3, vec![root(0), root(1)]),
    ])
    .unwrap();
    assert_eq!(tracker.total_guards(), 10);

    // 空 payload 不改变任何计数。
    assert_eq!(tracker.record_testcase(&[]), 0);
    assert_eq!(tracker.covered_guards(), 0);
    assert_eq!(tracker.report().covered_paths(), 0);

    // 多指令 testcase 1: P_ADD:"0"(+1), P_LD:"11"(+2), P_BR:"10"(+2) => +5 -> 5/10 = 50.00%。
    let tc1 = vec![class_key("P_ADD", 1, "0"), class_key("P_LD", 2, "11"), class_key("P_BR", 3, "10")];
    assert_eq!(tracker.record_testcase(&tc1), 5);
    let r1 = tracker.report();
    assert_eq!(r1.covered_guards(), 5);
    assert_eq!(r1.total_guards(), 10);
    assert_eq!(r1.fraction(), "5/10");
    assert_eq!(r1.ratio(), 0.5);
    assert_eq!(r1.percentage(), 50.0);
    assert_eq!(r1.percentage_formatted(), "50.00%");
    assert_eq!(r1.covered_paths(), 3);
    assert_eq!(r1.total_paths(), 3);
    assert_eq!(r1.unique_guard_vectors(), 3);
    assert_eq!(r1.rejected_observations(), 0);

    let json = tracker.to_json();
    assert_eq!(json["covered_guards"], serde_json::json!(5));
    assert_eq!(json["total_guards"], serde_json::json!(10));
    assert_eq!(json["fraction"], serde_json::json!("5/10"));
    assert_eq!(json["ratio"], serde_json::json!(0.5));
    assert_eq!(json["percentage"], serde_json::json!(50.0));
    assert_eq!(json["percentage_formatted"], serde_json::json!("50.00%"));
    assert_eq!(json["covered_paths"], serde_json::json!(3));
    assert_eq!(json["total_paths"], serde_json::json!(3));
    assert_eq!(json["unique_guard_vectors"], serde_json::json!(3));
    assert_eq!(json["rejected_observations"], serde_json::json!(0));
    let decoded: DagCoverageReport = serde_json::from_value(json).unwrap();
    assert_eq!(decoded, r1);

    // 多指令 testcase 2: 含用例内重复、跨用例重复、非法非规范、范围外与合法新臂。
    let tc2 = vec![
        class_key("P_ADD", 1, "0"),
        class_key("P_LD", 2, "01"),
        class_key("UNKNOWN", 1, "0"),
        class_key("P_BR", 3, "01"),
        class_key("P_BR", 3, "01"),
    ];
    assert_eq!(tracker.record_testcase(&tc2), 2);
    let r2 = tracker.report();
    assert_eq!(r2.covered_guards(), 7);
    assert_eq!(r2.total_guards(), 10);
    assert_eq!(r2.fraction(), "7/10");
    assert_eq!(r2.unique_guard_vectors(), 4);
    assert_eq!(r2.rejected_observations(), 2);
}

#[test]
fn online_timer_sampler_writes_t0_ticks_while_main_blocked_and_recovers_on_finish_and_drop() {
    let tracker = Arc::new(Mutex::new(
        DagCoverageTracker::new([
            DagPathSpec::new("C0", 1, vec![root(0), root(1)]),
            DagPathSpec::new("C1", 2, vec![root(0)]),
        ])
        .unwrap(),
    ));
    let samples = Arc::new(AtomicU64::new(0));

    // interval == 0 与极大溢出间隔（u64::MAX 秒）均必须拒绝。
    let bad_path = temp_test_file("zero-interval");
    for bad_dur in [Duration::ZERO, Duration::from_secs(u64::MAX)] {
        let bad = DagCovTimeseriesSampler::start(bad_path.clone(), bad_dur, {
            let tracker = Arc::clone(&tracker);
            move || DagCovLiveSnapshot { report: tracker.lock().unwrap().report(), samples: 0, core_hours: 0.0 }
        });
        assert!(bad.is_err(), "非法间隔 {bad_dur:?} 必须拒绝");
    }
    let _ = std::fs::remove_dir_all(bad_path.parent().unwrap());

    // 正常启动：50ms 周期，记录每次回调 (Instant, samples) 并通过 Condvar 同步确认定频节拍与更新快照均已采集。
    let out_path = temp_test_file("periodic");
    let tick_sync = Arc::new((Mutex::new(Vec::<(Instant, u64)>::new()), Condvar::new()));
    let sampler = DagCovTimeseriesSampler::start(out_path.clone(), Duration::from_millis(50), {
        let tracker = Arc::clone(&tracker);
        let samples = Arc::clone(&samples);
        let tick_sync = Arc::clone(&tick_sync);
        move || {
            let s = samples.load(Ordering::Relaxed);
            let snap = DagCovLiveSnapshot {
                report: tracker.lock().unwrap().report(),
                samples: s,
                core_hours: (s as f64) * 0.01,
            };
            let (lock, cvar) = &*tick_sync;
            let mut stamps = lock.lock().unwrap();
            stamps.push((Instant::now(), s));
            cvar.notify_all();
            snap
        }
    })
    .unwrap();

    // start() 返回后至少已同步写入 t=0 首帧（允许调度抖动使首周期已触发，故校验 >= 1 并严格校验第 0 行）。
    let t0_raw = std::fs::read_to_string(&out_path).unwrap();
    let t0_lines: Vec<&str> = t0_raw.lines().collect();
    assert!(!t0_lines.is_empty(), "start() 返回后必须已写入 t=0 首帧");
    let t0_json: serde_json::Value = serde_json::from_str(t0_lines[0]).unwrap();
    for key in [
        "covered_guards",
        "total_guards",
        "fraction",
        "ratio",
        "elapsed_sec",
        "core_hours",
        "samples",
        "covered_paths",
        "total_paths",
        "unique_guard_vectors",
    ] {
        assert!(t0_json.get(key).is_some(), "JSONL 缺少必填字段 {key}");
    }
    let t0_point: DagCovTimeseriesPoint = serde_json::from_value(t0_json).unwrap();
    assert_eq!(t0_point.elapsed_sec, 0.0, "t=0 首帧 elapsed_sec 必须严格为 0.0");
    assert_eq!(t0_point.covered_guards, 0);
    assert_eq!(t0_point.total_guards, 6);
    assert_eq!(t0_point.fraction, "0/6");
    assert_eq!(t0_point.samples, 0);
    assert_eq!(t0_point.core_hours, 0.0);

    // 更新状态并模拟主线程阻塞：同时等待至少 3 次周期节拍且更新后的 samples=5 已被周期帧实际采集（避免调度竞态）。
    tracker.lock().unwrap().record_class(&class_key("C0", 1, "10"));
    samples.store(5, Ordering::Relaxed);
    let recorded_stamps = {
        let (lock, cvar) = &*tick_sync;
        let deadline = Instant::now() + Duration::from_millis(500);
        let mut stamps = lock.lock().unwrap();
        while stamps.len() < 4 || !stamps.iter().skip(1).any(|&(_, s)| s == 5) {
            let remaining = deadline.saturating_duration_since(Instant::now());
            assert!(
                !remaining.is_zero(),
                "50ms 周期采样器在 500ms 内未能触发 3 次周期节拍并采集到更新快照（仅 {} 次回调）",
                stamps.len()
            );
            let (guard, _) = cvar.wait_timeout(stamps, remaining).unwrap();
            stamps = guard;
        }
        stamps.clone()
    };
    let span_3_ticks = recorded_stamps[3].0.saturating_duration_since(recorded_stamps[0].0);
    assert!(
        span_3_ticks >= Duration::from_millis(120) && span_3_ticks <= Duration::from_millis(450),
        "3 次 50ms 周期节拍跨度应落在合理频率窗口 [120ms, 450ms]，实际 {:?}",
        span_3_ticks
    );

    // 退出前再次更新状态，finish() 同步 join 后台线程并刷出终帧（无固定 sleep 落盘竞态）。
    tracker.lock().unwrap().record_class(&class_key("C1", 2, "1"));
    samples.store(9, Ordering::Relaxed);
    sampler.finish().unwrap();

    let points: Vec<DagCovTimeseriesPoint> =
        std::fs::read_to_string(&out_path).unwrap().lines().map(|line| serde_json::from_str(line).unwrap()).collect();
    assert!(points.len() >= 5, "应包含 t=0 首帧 + 至少 3 条周期帧 + finish 终帧，实际 {}", points.len());
    let periodic_frames = &points[1..points.len() - 1];
    assert!(periodic_frames.len() >= 3);
    for frame in periodic_frames {
        assert!(frame.elapsed_sec > 0.0, "每条周期帧的 elapsed_sec 必须大于 0.0");
    }
    assert!(
        periodic_frames.iter().any(|p| p.covered_guards == 2 && p.samples == 5 && (p.core_hours - 0.05).abs() < 1e-9),
        "周期帧必须采集到更新后的 covered_guards=2, samples=5, core_hours=0.05"
    );
    for pair in points.windows(2) {
        assert!(pair[1].elapsed_sec >= pair[0].elapsed_sec);
        assert!(pair[1].covered_guards >= pair[0].covered_guards);
    }
    let last = points.last().unwrap();
    assert!(last.elapsed_sec > 0.0);
    assert_eq!(last.covered_guards, 3);
    assert_eq!(last.total_guards, 6);
    assert_eq!(last.fraction, "3/6");
    assert_eq!(last.ratio, 0.5);
    assert_eq!(last.samples, 9);
    assert!((last.core_hours - 0.09).abs() < 1e-9);
    assert_eq!(last.covered_paths, 2);
    assert_eq!(last.total_paths, 2);
    assert_eq!(last.unique_guard_vectors, 2);
    let _ = std::fs::remove_dir_all(out_path.parent().unwrap());

    // 验证 finish() 在长周期（60s）下立即唤醒回收（< 1s）。
    let fast_exit_path = temp_test_file("fast-exit");
    let long_sampler = DagCovTimeseriesSampler::start(fast_exit_path.clone(), Duration::from_secs(60), {
        let tracker = Arc::clone(&tracker);
        move || DagCovLiveSnapshot { report: tracker.lock().unwrap().report(), samples: 9, core_hours: 0.09 }
    })
    .unwrap();
    let stop_started = Instant::now();
    long_sampler.finish().unwrap();
    assert!(stop_started.elapsed() < Duration::from_secs(1), "finish() 必须立即唤醒等待线程");
    let lines: Vec<DagCovTimeseriesPoint> =
        std::fs::read_to_string(&fast_exit_path).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    assert_eq!(lines.len(), 2, "60s 周期立即退出应恰好包含 t=0 首帧与退出终帧");
    let _ = std::fs::remove_dir_all(fast_exit_path.parent().unwrap());

    // 验证隐式 Drop 契约：长周期（60s）直接释放采样器，必须 < 1s 回收、刷出终帧，且释放后不再触发回调。
    let drop_path = temp_test_file("drop-exit");
    let drop_calls = Arc::new(AtomicUsize::new(0));
    let scoped = DagCovTimeseriesSampler::start(drop_path.clone(), Duration::from_secs(60), {
        let tracker = Arc::clone(&tracker);
        let drop_calls = Arc::clone(&drop_calls);
        move || {
            drop_calls.fetch_add(1, Ordering::SeqCst);
            DagCovLiveSnapshot { report: tracker.lock().unwrap().report(), samples: 9, core_hours: 0.09 }
        }
    })
    .unwrap();
    let drop_started = Instant::now();
    drop(scoped);
    assert!(drop_started.elapsed() < Duration::from_secs(1), "Drop 必须立即唤醒并回收后台线程，不得阻塞 60s");
    let calls_at_drop = drop_calls.load(Ordering::SeqCst);
    assert_eq!(calls_at_drop, 2, "Drop 应恰好触发 t=0 首帧与退出终帧两次回调");
    let drop_lines: Vec<DagCovTimeseriesPoint> =
        std::fs::read_to_string(&drop_path).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    assert_eq!(drop_lines.len(), 2);
    std::thread::sleep(Duration::from_millis(80));
    assert_eq!(drop_calls.load(Ordering::SeqCst), calls_at_drop, "Drop 完成后不得再触发任何回调");
    let _ = std::fs::remove_dir_all(drop_path.parent().unwrap());
}

#[test]
fn offline_manifest_lenient_parsing_and_edge_cases() {
    // 空清单与纯注释清单返回空列表。
    assert_eq!(parse_replay_manifest("").unwrap(), vec![]);
    assert_eq!(parse_replay_manifest("\n  \n# only comment\n# second comment\n").unwrap(), vec![]);

    let manifest = "\
# comment line

/abs/path/case_a.elf
/abs/path/case_a2.elf
case_b\t/abs/path/with space/case_b.elf
case_c\t0\t/abs/path/case_c.elf
case_d 30.5 /abs/path/case_d.elf
";
    let entries = parse_replay_manifest(manifest).unwrap();
    assert_eq!(entries.len(), 5);

    // 连续自动编号 1-based。
    assert_eq!(entries[0].id, "1");
    assert_eq!(entries[0].ts, None);
    assert_eq!(entries[0].elf, PathBuf::from("/abs/path/case_a.elf"));

    assert_eq!(entries[1].id, "2");
    assert_eq!(entries[1].ts, None);
    assert_eq!(entries[1].elf, PathBuf::from("/abs/path/case_a2.elf"));

    // TSV 含空格路径无歧义。
    assert_eq!(entries[2].id, "case_b");
    assert_eq!(entries[2].ts, None);
    assert_eq!(entries[2].elf, PathBuf::from("/abs/path/with space/case_b.elf"));

    // ts == 0.0 合法。
    assert_eq!(entries[3].id, "case_c");
    assert_eq!(entries[3].ts, Some(0.0));
    assert_eq!(entries[3].elf, PathBuf::from("/abs/path/case_c.elf"));

    assert_eq!(entries[4].id, "case_d");
    assert_eq!(entries[4].ts, Some(30.5));
    assert_eq!(entries[4].elf, PathBuf::from("/abs/path/case_d.elf"));

    // 非法 ts / 空字段 / 多余列必须报错。
    for bad in [
        "bad\tnot_a_number\t/a.elf\n",
        "bad\t-1.0\t/a.elf\n",
        "bad\tNaN\t/a.elf\n",
        "bad\tinf\t/a.elf\n",
        "bad\t-inf\t/a.elf\n",
        "\t/a.elf\n",
        "id\t\n",
        "a\t1.0\t/a.elf\textra\n",
    ] {
        assert!(parse_replay_manifest(bad).is_err(), "非法清单行 {bad:?} 必须报错");
    }
}

#[test]
fn offline_tagger_literal_hit_guards_non_circular_class_hash_and_online_parity() {
    // 故意使用非连续、含多位数与乱序 record_id（10, 2, 7），确保 record_id != 前序坐标。
    let specs = vec![
        DagPathSpec::new("LOAD", 10, vec![child(2, 10, GuardArm::Then), root(10)]),
        DagPathSpec::new("STORE", 20, vec![root(10), root(2)]),
        DagPathSpec::new("NOP", 30, vec![]),
    ];
    // LOAD: 4 arms (10, 2), STORE: 4 arms (10, 2), NOP: 0 arms => total_guards = 8, total_paths = 3.
    let mut online = DagCoverageTracker::new(specs.clone()).unwrap();
    let mut offline = OfflineDagCovTagger::new(DagCoverageTracker::new(specs).unwrap());

    // 独立仅含非法观测的 ELF（零点亮前置状态），彻底验证非法观测绝不污染 hit_paths / hit_guards / cum_covered。
    let obs_elf_invalid_only = vec![class_key("LOAD", 10, "01"), class_key("UNKNOWN", 99, "0")];

    // 同一 ELF 内同时命中 LOAD:10:10 的 then 与 else 两条臂，以及多位 record_id "10" vs "2"。
    let obs_elf1 = vec![
        class_key("LOAD", 10, "11"),  // 10:then, 2:then
        class_key("LOAD", 10, "00"),  // 10:else (同节点双臂!)
        class_key("STORE", 20, "01"), // 10:else, 2:then
    ];
    let obs_elf2_reordered_dup = vec![
        class_key("STORE", 20, "01"),
        class_key("LOAD", 10, "00"),
        class_key("LOAD", 10, "11"),
        class_key("LOAD", 10, "11"),
    ];
    // obs_elf3 命中与 obs_elf4 相同数量（2 条）但不同集合的臂，防仅按数量哈希的假实现。
    let obs_elf3_set_a = vec![class_key("STORE", 20, "10")]; // STORE:20:10:then, STORE:20:2:else
    let obs_elf4_set_b = vec![class_key("LOAD", 10, "10")]; // LOAD:10:10:then, LOAD:10:2:else
    let obs_elf5_linear = vec![class_key("NOP", 30, "")]; // 0 守卫线性路径，hit_guards 为空

    for obs in
        [&obs_elf_invalid_only, &obs_elf1, &obs_elf2_reordered_dup, &obs_elf3_set_a, &obs_elf4_set_b, &obs_elf5_linear]
    {
        online.record_testcase(obs);
    }

    let expected_empty_hash = "f50af8bb8aa2240495a04bf83560672b6318659ddf527870e6667217369769bf";

    // 不传 --interval 时，无时间戳（ts = None）输入直接完成逐 ELF 打标。
    let r_bad: OfflineElfTagRecord = offline.tag_elf("elf_bad", None, "/tmp/bad.elf", &obs_elf_invalid_only);
    assert!(r_bad.hit_paths.is_empty(), "仅含非法观测的 ELF 不得产生任何 hit_paths");
    assert!(r_bad.hit_guards.is_empty(), "仅含非法观测的 ELF 不得产生任何 hit_guards");
    assert_eq!(r_bad.new_guards, 0);
    assert_eq!(r_bad.cum_covered, 0);
    assert_eq!(r_bad.total_guards, 8);
    assert_eq!(r_bad.class_hash, expected_empty_hash);

    let r1: OfflineElfTagRecord = offline.tag_elf("elf1", None, "/tmp/e1.elf", &obs_elf1);
    let r2: OfflineElfTagRecord = offline.tag_elf("elf2", Some(15.0), "/tmp/e2.elf", &obs_elf2_reordered_dup);
    let r3: OfflineElfTagRecord = offline.tag_elf("elf3", None, "/tmp/e3.elf", &obs_elf3_set_a);
    let r4: OfflineElfTagRecord = offline.tag_elf("elf4", None, "/tmp/e4.elf", &obs_elf4_set_b);
    let r5: OfflineElfTagRecord = offline.tag_elf("elf5", None, "/tmp/e5.elf", &obs_elf5_linear);

    let r1_json = serde_json::to_value(&r1).unwrap();
    assert!(r1_json.get("ts").is_none());
    assert_eq!(r1_json["id"], serde_json::json!("elf1"));
    assert_eq!(r1_json["elf"], serde_json::json!("/tmp/e1.elf"));
    assert_eq!(r1.hit_paths, vec!["LOAD:10", "STORE:20"]);

    // 独立字面量断言：严格按字符串字典序排序（"10" < "2"，"else" < "then"），且使用真实 record_id 而非前序坐标！
    assert_eq!(
        r1.hit_guards,
        vec!["LOAD:10:10:else", "LOAD:10:10:then", "LOAD:10:2:then", "STORE:20:10:else", "STORE:20:2:then",]
    );
    assert_eq!(r1.new_guards, 5);
    assert_eq!(r1.cum_covered, 5);
    assert_eq!(r1.total_guards, 8);
    // 独立计算的规范 SHA-256 期望值（验证域前缀、u64 小端长度前缀及字典序编码）。
    assert_eq!(r1.class_hash, "c2f5db4898073b26baf0367628517e1dd24f4a1223b534d16009d8bfe9419c69");

    // 乱序 + 重复命中相同集合 -> class_hash 严格相等，new_guards = 0。
    assert_eq!(r2.hit_guards, r1.hit_guards);
    assert_eq!(r2.class_hash, r1.class_hash);
    assert_eq!(r2.new_guards, 0);
    assert_eq!(r2.cum_covered, 5);
    assert_eq!(serde_json::to_value(&r2).unwrap()["ts"], serde_json::json!(15.0));

    // 同数量（2 条臂）但不同集合 -> class_hash 必须不同！
    assert_eq!(r3.hit_guards, vec!["STORE:20:10:then", "STORE:20:2:else"]);
    assert_eq!(r4.hit_guards, vec!["LOAD:10:10:then", "LOAD:10:2:else"]);
    assert_ne!(r3.class_hash, r4.class_hash, "同数量不同守卫臂集合的 class_hash 必须不同");
    assert_eq!(r3.new_guards, 2);
    assert_eq!(r4.new_guards, 1);

    // 空 hit_guards（0 守卫线性路径）应严格匹配空集合独立 SHA-256 期望值，且与非空集合不同。
    assert_eq!(r5.hit_paths, vec!["NOP:30"]);
    assert!(r5.hit_guards.is_empty());
    assert_eq!(r5.class_hash, expected_empty_hash);
    assert_eq!(compute_guard_class_hash(&[]), expected_empty_hash);
    assert_ne!(r5.class_hash, r3.class_hash);
    assert_eq!(r5.new_guards, 0);
    assert_eq!(r5.cum_covered, 8);

    // 独立验证 compute_guard_class_hash 对乱序与重复输入稳定。
    let h_a = compute_guard_class_hash(&["A:1:2:then".into(), "A:1:10:else".into(), "A:1:2:then".into()]);
    let h_b = compute_guard_class_hash(&["A:1:10:else".into(), "A:1:2:then".into()]);
    let h_c = compute_guard_class_hash(&["A:1:10:then".into(), "A:1:2:else".into()]);
    assert_eq!(h_a, h_b);
    assert_ne!(h_a, h_c);

    // 严格在线 == 离线一致性校验！
    assert_eq!(offline.report(), online.report());
    assert_eq!(online.report().covered_guards(), 8);
    assert_eq!(online.report().total_guards(), 8);
    assert_eq!(online.report().covered_paths(), 3);
    assert_eq!(online.report().total_paths(), 3);
    assert_eq!(online.report().rejected_observations(), 2);
}

#[test]
fn offline_optional_interval_time_bucketing_discriminates_out_of_order_and_boundary_cases() {
    let specs = vec![DagPathSpec::new("C", 1, vec![root(0), root(1)])]; // 4 arms
    let mut tagger = OfflineDagCovTagger::new(DagCoverageTracker::new(specs).unwrap());

    // 反例构造（精准区分 4 种累积算法）：
    // 先录入晚记录（ts=12.0）命中 "01"+"11"（3 条臂：0:else, 1:then, 0:then；new_guards=3）；
    // 后录入早记录（ts=3.0）命中 "00"（2 条臂：0:else, 1:else；与晚记录交集 0:else，new_guards=1）。
    // 正确按时间顺序并集：[0,10)->2, [10,20)->4；
    // 按录入顺序得 3,4；按时间累加 new_guards 得 1,4；直接累加命中数得 2,5。
    let r_late = tagger.tag_elf("late", Some(12.0), "/late.elf", &[class_key("C", 1, "01"), class_key("C", 1, "11")]);
    let r_early = tagger.tag_elf("early", Some(3.0), "/early.elf", &[class_key("C", 1, "00")]);
    let r_no_ts = tagger.tag_elf("no_ts", None, "/no_ts.elf", &[class_key("C", 1, "10")]);

    // 空记录列表返回空时间序列。
    assert_eq!(aggregate_replay_timeseries(&[], 10.0).unwrap(), vec![]);

    // 非法 interval 拒绝。
    for bad_iv in [0.0, -5.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(aggregate_replay_timeseries(&[r_early.clone()], bad_iv).is_err());
    }

    // 缺少 ts 或非法 ts（负数、NaN、正负无穷）的记录传入时间分桶时拒绝。
    assert!(aggregate_replay_timeseries(&[r_early.clone(), r_no_ts], 10.0).is_err());
    for bad_ts in [-1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let mut bad_rec = r_early.clone();
        bad_rec.ts = Some(bad_ts);
        assert!(aggregate_replay_timeseries(&[bad_rec], 10.0).is_err(), "非法时间戳 ts={bad_ts:?} 必须被时间分桶拒绝");
    }

    // 极大时间戳/溢出分桶拒绝（防止 OOM 或无穷大 elapsed_sec）。
    let mut huge_rec = r_early.clone();
    huge_rec.ts = Some(1e308);
    assert!(aggregate_replay_timeseries(&[huge_rec.clone()], 1e308).is_err());
    assert!(aggregate_replay_timeseries(&[huge_rec], 1.0).is_err());

    // 乱序双记录验证精确结果 2、4。
    let buckets = aggregate_replay_timeseries(&[r_late.clone(), r_early.clone()], 10.0).unwrap();
    assert_eq!(buckets.len(), 2);
    assert_eq!(buckets[0].elapsed_sec, 10.0);
    assert_eq!(buckets[0].covered_guards, 2);
    assert_eq!(buckets[0].total_guards, 4);
    assert_eq!(buckets[0].fraction, "2/4");
    assert_eq!(buckets[0].ratio, 0.5);
    assert_eq!(buckets[0].elf_count, 1);

    assert_eq!(buckets[1].elapsed_sec, 20.0);
    assert_eq!(buckets[1].covered_guards, 4);
    assert_eq!(buckets[1].total_guards, 4);
    assert_eq!(buckets[1].fraction, "4/4");
    assert_eq!(buckets[1].ratio, 1.0);
    assert_eq!(buckets[1].elf_count, 2);

    // 边界验证：ts=0.0、相同 ts 合并、恰落桶边界 ts=10.0 归入 [10,20)、以及中间空桶 [10,20) / [20,30) 连续沿用累积值。
    let mut boundary_tagger =
        OfflineDagCovTagger::new(DagCoverageTracker::new([DagPathSpec::new("C", 1, vec![root(0), root(1)])]).unwrap());
    let b0_a = boundary_tagger.tag_elf("b0a", Some(0.0), "/b0a.elf", &[class_key("C", 1, "00")]);
    let b0_b = boundary_tagger.tag_elf("b0b", Some(0.0), "/b0b.elf", &[class_key("C", 1, "01")]); // 同 ts=0.0 -> 3 arms
    let b2_edge = boundary_tagger.tag_elf("b2", Some(20.0), "/b2.elf", &[class_key("C", 1, "11")]); // 落入 [20,30)，[10,20) 为空桶

    let edge_buckets = aggregate_replay_timeseries(&[b2_edge, b0_a, b0_b], 10.0).unwrap();
    assert_eq!(edge_buckets.len(), 3);
    // [0, 10) -> elapsed_sec=10.0, 3/4, elf_count=2
    assert_eq!(edge_buckets[0].elapsed_sec, 10.0);
    assert_eq!(edge_buckets[0].covered_guards, 3);
    assert_eq!(edge_buckets[0].elf_count, 2);
    // [10, 20) 空桶 -> elapsed_sec=20.0, 沿用 3/4, elf_count=2
    assert_eq!(edge_buckets[1].elapsed_sec, 20.0);
    assert_eq!(edge_buckets[1].covered_guards, 3);
    assert_eq!(edge_buckets[1].elf_count, 2);
    // [20, 30) -> elapsed_sec=30.0, 4/4, elf_count=3
    assert_eq!(edge_buckets[2].elapsed_sec, 30.0);
    assert_eq!(edge_buckets[2].covered_guards, 4);
    assert_eq!(edge_buckets[2].elf_count, 3);

    // 0 守卫路径时间分桶：安全返回 0/0 与 ratio=0.0，无 NaN。
    let mut zero_tagger =
        OfflineDagCovTagger::new(DagCoverageTracker::new([DagPathSpec::new("NOP", 1, vec![])]).unwrap());
    let z0 = zero_tagger.tag_elf("z0", Some(5.0), "/z0.elf", &[class_key("NOP", 1, "")]);
    let zero_buckets = aggregate_replay_timeseries(&[z0], 10.0).unwrap();
    assert_eq!(zero_buckets.len(), 1);
    assert_eq!(zero_buckets[0].fraction, "0/0");
    assert_eq!(zero_buckets[0].ratio, 0.0);
    assert!(!zero_buckets[0].ratio.is_nan());
    assert_eq!(zero_buckets[0].elf_count, 1);
}
