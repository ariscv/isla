//! 独立黑盒行为测试：DAG Guard-Arm Coverage（线性 O(V) 架构守卫分支臂覆盖率）及在线/离线双路线契约。
//!
//! 仅通过 `isla::isarch::fuzz` 对外公开的最小抽象 API 驱动，与具体 RISC-V/RTL 业务零耦合：
//! 1. 抽象 DAG 拓扑与校验（空图、0 守卫线性路径、多根串联、嵌套互斥、dead 节点与 dead 子树、子节点先于父节点、非法图拒绝）；
//! 2. 单个 live guard-arm 线性 O(V) 分母与激活点亮、非激活/dead 不计入也不点亮、多指令 payload 点亮与去重、`covered_paths/total_paths` 与 `unique_guard_vectors` 附注；
//! 3. 在线独立计时线程定频采样契约（t=0 首帧、主线程阻塞时不漏拍、退出立即唤醒并刷出终帧、JSONL 字段精确结构）；
//! 4. 离线逐 ELF 打标器与宽松清单契约（纯列表与 `id [ts] elf_path` TSV、`--interval` 可选、确定性顺序无关 `class_hash`、跨 ELF 累积去重、在线==离线严格一致）。

use isla::isarch::fuzz::{
    aggregate_replay_timeseries, compute_guard_class_hash, parse_replay_manifest, DagClassKey, DagCovLiveSnapshot,
    DagCovTimeseriesPoint, DagCovTimeseriesSampler, DagCoverageReport, DagCoverageTracker, DagGuardArmKey,
    DagGuardNode, DagPathSpec, GuardArm, OfflineDagCovTagger, OfflineElfTagRecord,
};
use std::path::PathBuf;
use std::sync::{
    atomic::{AtomicU64, Ordering},
    Arc, Mutex,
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
fn serial_roots_scale_linearly_eliminating_cartesian_explosion() {
    // 3 个独立 root 守卫 -> 线性 2 * 3 = 6 条 live guard-arm（不再是 2^3 = 8）。
    let tracker_3 = DagCoverageTracker::new([DagPathSpec::new("SERIAL", 1, vec![root(0), root(1), root(2)])]).unwrap();
    assert_eq!(tracker_3.total_guards(), 6);
    assert_eq!(tracker_3.path_total_guards("SERIAL", 1), Some(6));

    // 200 个独立 root 守卫 -> 线性 2 * 200 = 400 条 live guard-arm（彻底消除笛卡尔积爆炸）。
    let wide_200: Vec<_> = (0..200).map(root).collect();
    let mut tracker_200 = DagCoverageTracker::new([DagPathSpec::new("WIDE200", 2, wide_200)]).unwrap();
    assert_eq!(tracker_200.total_guards(), 400);

    // 全 0 向量点亮 200 条 Else 臂 -> 200/400 = 50.00%。
    assert_eq!(tracker_200.record_class(&class_key("WIDE200", 2, &"0".repeat(200))), Some(200));
    let mid = tracker_200.report();
    assert_eq!(mid.covered_guards(), 200);
    assert_eq!(mid.total_guards(), 400);
    assert_eq!(mid.fraction(), "200/400");
    assert_eq!(mid.ratio(), 0.5);
    assert_eq!(mid.percentage(), 50.0);
    assert_eq!(mid.percentage_formatted(), "50.00%");
    assert_eq!(mid.unique_guard_vectors(), 1);

    // 全 1 向量点亮剩余 200 条 Then 臂 -> 400/400 = 100.00%。
    assert_eq!(tracker_200.record_class(&class_key("WIDE200", 2, &"1".repeat(200))), Some(200));
    let full = tracker_200.report();
    assert_eq!(full.covered_guards(), 400);
    assert_eq!(full.total_guards(), 400);
    assert_eq!(full.fraction(), "400/400");
    assert_eq!(full.ratio(), 1.0);
    assert_eq!(full.percentage(), 100.0);
    assert_eq!(full.percentage_formatted(), "100.00%");
    assert_eq!(full.unique_guard_vectors(), 2);
}

#[test]
fn nested_mutex_unordered_and_dead_subtrees_follow_live_guard_arm_semantics() {
    // Path 1 (NESTED): root 0 -> then child 1。2 个 live 节点 => total_guards = 4。
    let p1 = DagPathSpec::new("NESTED", 1, vec![root(0), child(1, 0, GuardArm::Then)]);

    // Path 2 (MUTEX): root 0 -> then child 1, else child 2。3 个 live 节点 => total_guards = 6。
    let p2 = DagPathSpec::new("MUTEX", 2, vec![root(0), child(1, 0, GuardArm::Then), child(2, 0, GuardArm::Else)]);

    // Path 3 (DEEP_UNORDERED): 子节点在输入中位于父节点之前。5 个 live 节点 => total_guards = 10。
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

    // Path 4 (DEAD_SUBTREE): dead 节点及其整棵子树（即使子孙节点自身未标 dead）均不计入分母且不可被点亮。
    // 仅 root(0) 为 live => total_guards = 2。
    let p4 = DagPathSpec::new(
        "DEAD_SUBTREE",
        4,
        vec![
            root(0),
            dead_root(1),
            child(2, 1, GuardArm::Then), // 祖先 1 为 dead -> 不可达，不计入 total_guards
            dead_child(3, 0, GuardArm::Then),
            child(4, 3, GuardArm::Else), // 祖先 3 为 dead -> 不可达，不计入 total_guards
        ],
    );

    let mut tracker = DagCoverageTracker::new([p1, p2, p3, p4]).unwrap();
    assert_eq!(tracker.path_total_guards("NESTED", 1), Some(4));
    assert_eq!(tracker.path_total_guards("MUTEX", 2), Some(6));
    assert_eq!(tracker.path_total_guards("DEEP", 3), Some(10));
    assert_eq!(tracker.path_total_guards("DEAD_SUBTREE", 4), Some(2));
    assert_eq!(tracker.total_guards(), 22);

    // NESTED: 非激活子节点置 '1' 必须拒绝。
    assert_eq!(tracker.record_class(&class_key("NESTED", 1, "01")), None);
    assert_eq!(tracker.covered_guards(), 0);
    assert_eq!(tracker.report().rejected_observations(), 1);

    // NESTED: "00" 仅激活 root 0 (Else)，child 1 未激活不被点亮 -> +1。
    assert_eq!(tracker.record_class(&class_key("NESTED", 1, "00")), Some(1));
    // NESTED: "10" 激活 root 0 (Then) 与 child 1 (Else) -> +2（共 3）。
    assert_eq!(tracker.record_class(&class_key("NESTED", 1, "10")), Some(2));
    // NESTED: "11" root 0 (Then) 已点亮，child 1 (Then) 新点亮 -> +1（共 4）。
    assert_eq!(tracker.record_class(&class_key("NESTED", 1, "11")), Some(1));
    assert_eq!(tracker.covered_guards(), 4);

    // MUTEX: 互斥非激活臂置 '1' 必须拒绝。
    assert_eq!(tracker.record_class(&class_key("MUTEX", 2, "111")), None);
    assert_eq!(tracker.record_class(&class_key("MUTEX", 2, "010")), None);
    assert_eq!(tracker.record_class(&class_key("MUTEX", 2, "101")), None);
    assert_eq!(tracker.report().rejected_observations(), 4);

    // MUTEX: 合法向量逐臂点亮 -> +2, +1, +2, +1 = +6（共 10）。
    assert_eq!(tracker.record_class(&class_key("MUTEX", 2, "000")), Some(2));
    assert_eq!(tracker.record_class(&class_key("MUTEX", 2, "001")), Some(1));
    assert_eq!(tracker.record_class(&class_key("MUTEX", 2, "100")), Some(2));
    assert_eq!(tracker.record_class(&class_key("MUTEX", 2, "110")), Some(1));
    assert_eq!(tracker.covered_guards(), 10);

    // DEEP (preorder [10, 30, 40, 50, 20]):
    // "00110" => 10=0(else), 30 inactive, 40=1(then), 50=1(then), 20 inactive -> 合法，点亮 3 条臂。
    assert_eq!(tracker.record_class(&class_key("DEEP", 3, "00110")), Some(3));
    // "01000" => 10=0 但 then 子节点 30=1 -> 非法拒绝。
    assert_eq!(tracker.record_class(&class_key("DEEP", 3, "01000")), None);
    assert_eq!(tracker.covered_guards(), 13);

    // DEAD_SUBTREE (preorder [0, 3, 4, 1, 2]):
    // 任意 dead 节点或其子树节点为 '1' 都必须拒绝。
    assert_eq!(tracker.record_class(&class_key("DEAD_SUBTREE", 4, "11000")), None);
    assert_eq!(tracker.record_class(&class_key("DEAD_SUBTREE", 4, "10100")), None);
    assert_eq!(tracker.record_class(&class_key("DEAD_SUBTREE", 4, "00010")), None);
    assert_eq!(tracker.record_class(&class_key("DEAD_SUBTREE", 4, "00001")), None);
    // 仅 root(0) 的 Else/Then 可被点亮。
    assert_eq!(tracker.record_class(&class_key("DEAD_SUBTREE", 4, "00000")), Some(1));
    assert_eq!(tracker.record_class(&class_key("DEAD_SUBTREE", 4, "10000")), Some(1));
    assert_eq!(tracker.covered_guards(), 15);
    assert_eq!(tracker.report().covered_paths(), 4);
    assert_eq!(tracker.report().total_paths(), 4);
    assert_eq!(tracker.report().unique_guard_vectors(), 10);
}

#[test]
fn cross_clause_same_signature_and_invalid_graphs_are_enforced() {
    let mut tracker = DagCoverageTracker::new([
        DagPathSpec::new("CLAUSE_A", 42, vec![root(0)]),
        DagPathSpec::new("CLAUSE_B", 42, vec![root(0), root(1)]),
    ])
    .unwrap();

    assert_eq!(tracker.total_guards(), 6);
    assert_eq!(tracker.report().total_paths(), 2);

    assert_eq!(tracker.record_class(&class_key("CLAUSE_A", 42, "1")), Some(1));
    assert_eq!(tracker.record_class(&class_key("CLAUSE_B", 42, "10")), Some(2));
    assert_eq!(tracker.covered_guards(), 3);
    assert_eq!(tracker.report().covered_paths(), 2);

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
fn multi_instruction_payload_dedup_invalid_rejection_and_json_roundtrip() {
    // P_ADD: 2 arms, P_LD: 4 arms (root 0 -> then child 1), P_BR: 4 arms (2 serial roots). Total = 10.
    let mut tracker = DagCoverageTracker::new([
        DagPathSpec::new("P_ADD", 1, vec![root(0)]),
        DagPathSpec::new("P_LD", 2, vec![root(0), child(1, 0, GuardArm::Then)]),
        DagPathSpec::new("P_BR", 3, vec![root(0), root(1)]),
    ])
    .unwrap();
    assert_eq!(tracker.total_guards(), 10);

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

    // 验证 JSON 导出字段与反序列化往返。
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

    // 多指令 testcase 2: 含重复、非法非规范、范围外与合法新臂。
    // P_ADD:"0"(重复 +0), P_LD:"01"(非法拒收), UNKNOWN:"0"(范围外拒收), P_BR:"01"(2条新臂 +2)。
    let tc2 = vec![
        class_key("P_ADD", 1, "0"),
        class_key("P_LD", 2, "01"),
        class_key("UNKNOWN", 1, "0"),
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
fn online_timer_sampler_writes_t0_ticks_while_main_blocked_and_exits_promptly() {
    let tracker = Arc::new(Mutex::new(
        DagCoverageTracker::new([
            DagPathSpec::new("C0", 1, vec![root(0), root(1)]),
            DagPathSpec::new("C1", 2, vec![root(0)]),
        ])
        .unwrap(),
    ));
    let samples = Arc::new(AtomicU64::new(0));

    // interval == 0 必须拒绝。
    let bad_path = temp_test_file("zero-interval");
    let bad = DagCovTimeseriesSampler::start(bad_path.clone(), Duration::ZERO, {
        let tracker = Arc::clone(&tracker);
        move || DagCovLiveSnapshot { report: tracker.lock().unwrap().report(), samples: 0, core_hours: 0.0 }
    });
    assert!(bad.is_err());
    let _ = std::fs::remove_dir_all(bad_path.parent().unwrap());

    // 正常启动：60ms 周期，立即校验 t=0 首帧落盘。
    let out_path = temp_test_file("periodic");
    let sampler = DagCovTimeseriesSampler::start(out_path.clone(), Duration::from_millis(60), {
        let tracker = Arc::clone(&tracker);
        let samples = Arc::clone(&samples);
        move || {
            let s = samples.load(Ordering::Relaxed);
            DagCovLiveSnapshot { report: tracker.lock().unwrap().report(), samples: s, core_hours: (s as f64) * 0.01 }
        }
    })
    .unwrap();

    // t=0 首帧在 start() 返回时必须已写入。
    let t0_raw = std::fs::read_to_string(&out_path).unwrap();
    let t0_lines: Vec<&str> = t0_raw.lines().collect();
    assert_eq!(t0_lines.len(), 1, "start() 返回后必须已写入 t=0 首帧");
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
    assert_eq!(t0_json["covered_guards"], serde_json::json!(0));
    assert_eq!(t0_json["total_guards"], serde_json::json!(6));
    assert_eq!(t0_json["fraction"], serde_json::json!("0/6"));
    assert_eq!(t0_json["samples"], serde_json::json!(0));

    // 模拟主线程长时间阻塞（例如长 SMT 步骤），独立计时线程不应漏拍。
    tracker.lock().unwrap().record_class(&class_key("C0", 1, "10"));
    samples.store(5, Ordering::Relaxed);
    std::thread::sleep(Duration::from_millis(230));

    let mid_raw = std::fs::read_to_string(&out_path).unwrap();
    let mid_count = mid_raw.lines().count();
    assert!(mid_count >= 3, "主线程阻塞 230ms 期间（60ms 节拍）应至少采样 3 帧，实际 {mid_count}");

    // 退出前再推进一次覆盖，finish() 必须强制刷出终帧。
    tracker.lock().unwrap().record_class(&class_key("C1", 2, "1"));
    samples.store(9, Ordering::Relaxed);
    sampler.finish().unwrap();

    let final_raw = std::fs::read_to_string(&out_path).unwrap();
    let points: Vec<DagCovTimeseriesPoint> =
        final_raw.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
    assert!(points.len() > mid_count, "finish() 必须追加终帧");
    for pair in points.windows(2) {
        assert!(pair[1].elapsed_sec >= pair[0].elapsed_sec);
        assert!(pair[1].covered_guards >= pair[0].covered_guards);
    }
    let last = points.last().unwrap();
    assert_eq!(last.covered_guards, 3);
    assert_eq!(last.total_guards, 6);
    assert_eq!(last.fraction, "3/6");
    assert_eq!(last.ratio, 0.5);
    assert_eq!(last.samples, 9);
    assert_eq!(last.covered_paths, 2);
    assert_eq!(last.total_paths, 2);
    assert_eq!(last.unique_guard_vectors, 2);
    let _ = std::fs::remove_dir_all(out_path.parent().unwrap());

    // 验证 Condvar 干净退出：即使 interval 为 60s，调用 finish() 也必须立即可回收（< 1s）。
    let fast_exit_path = temp_test_file("fast-exit");
    let long_sampler = DagCovTimeseriesSampler::start(fast_exit_path.clone(), Duration::from_secs(60), {
        let tracker = Arc::clone(&tracker);
        move || DagCovLiveSnapshot { report: tracker.lock().unwrap().report(), samples: 9, core_hours: 0.09 }
    })
    .unwrap();
    let stop_started = Instant::now();
    long_sampler.finish().unwrap();
    assert!(stop_started.elapsed() < Duration::from_secs(1), "退出信号必须立即唤醒等待线程，不得卡满 60s 周期");
    let lines: Vec<DagCovTimeseriesPoint> =
        std::fs::read_to_string(&fast_exit_path).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    assert_eq!(lines.len(), 2, "60s 周期立即退出应恰好包含 t=0 首帧与退出终帧");
    let _ = std::fs::remove_dir_all(fast_exit_path.parent().unwrap());
}

#[test]
fn offline_manifest_lenient_parsing_and_validation() {
    let manifest = "\
# comment line

/abs/path/case_a.elf
case_b\t/abs/path/with space/case_b.elf
case_c\t12.5\t/abs/path/case_c.elf
case_d 30.0 /abs/path/case_d.elf
";
    let entries = parse_replay_manifest(manifest).unwrap();
    assert_eq!(entries.len(), 4);

    assert_eq!(entries[0].id, "1");
    assert_eq!(entries[0].ts, None);
    assert_eq!(entries[0].elf, PathBuf::from("/abs/path/case_a.elf"));

    assert_eq!(entries[1].id, "case_b");
    assert_eq!(entries[1].ts, None);
    assert_eq!(entries[1].elf, PathBuf::from("/abs/path/with space/case_b.elf"));

    assert_eq!(entries[2].id, "case_c");
    assert_eq!(entries[2].ts, Some(12.5));
    assert_eq!(entries[2].elf, PathBuf::from("/abs/path/case_c.elf"));

    assert_eq!(entries[3].id, "case_d");
    assert_eq!(entries[3].ts, Some(30.0));
    assert_eq!(entries[3].elf, PathBuf::from("/abs/path/case_d.elf"));

    // 非法 ts / 多余列必须报错。
    assert!(parse_replay_manifest("bad\tnot_a_number\t/a.elf\n").is_err());
    assert!(parse_replay_manifest("bad\t-1.0\t/a.elf\n").is_err());
    assert!(parse_replay_manifest("bad\tNaN\t/a.elf\n").is_err());
    assert!(parse_replay_manifest("a\t1.0\t/a.elf\textra\n").is_err());
}

#[test]
fn offline_tagger_class_hash_order_invariance_cumulative_dedup_and_online_parity() {
    let specs = vec![
        DagPathSpec::new("LOAD", 10, vec![root(0), child(1, 0, GuardArm::Then)]),
        DagPathSpec::new("STORE", 20, vec![root(0), root(1)]),
        DagPathSpec::new("NOP", 30, vec![]),
    ];
    // LOAD: 4 arms, STORE: 4 arms, NOP: 0 arms => total_guards = 8, total_paths = 3.
    let mut online = DagCoverageTracker::new(specs.clone()).unwrap();
    let mut offline = OfflineDagCovTagger::new(DagCoverageTracker::new(specs).unwrap());

    let obs_elf1 = vec![
        class_key("LOAD", 10, "11"),  // arms: LOAD:10:0:then, LOAD:10:1:then
        class_key("STORE", 20, "01"), // arms: STORE:20:0:else, STORE:20:1:then
        class_key("LOAD", 10, "01"),  // 非法非激活观测，必须拒绝不入 hit_guards
    ];
    let obs_elf2_reordered_dup =
        vec![class_key("STORE", 20, "01"), class_key("LOAD", 10, "11"), class_key("LOAD", 10, "11")];
    let obs_elf3 = vec![
        class_key("LOAD", 10, "00"), // 新臂: LOAD:10:0:else
        class_key("NOP", 30, ""),    // 0 守卫线性路径: 点亮 hit_paths，0 新臂
    ];

    // 在线与离线输入完全一致的观测序列。
    online.record_testcase(&obs_elf1);
    online.record_testcase(&obs_elf2_reordered_dup);
    online.record_testcase(&obs_elf3);

    let r1: OfflineElfTagRecord = offline.tag_elf("elf1", None, "/tmp/e1.elf", &obs_elf1);
    let r2: OfflineElfTagRecord = offline.tag_elf("elf2", Some(15.0), "/tmp/e2.elf", &obs_elf2_reordered_dup);
    let r3: OfflineElfTagRecord = offline.tag_elf("elf3", Some(30.0), "/tmp/e3.elf", &obs_elf3);

    // 验证 r1 JSON 结构：ts 为 None 时不输出 ts 字段。
    let r1_json = serde_json::to_value(&r1).unwrap();
    assert!(r1_json.get("ts").is_none());
    assert_eq!(r1_json["id"], serde_json::json!("elf1"));
    assert_eq!(r1_json["elf"], serde_json::json!("/tmp/e1.elf"));
    assert_eq!(r1.hit_paths, vec!["LOAD:10", "STORE:20"]);
    assert_eq!(
        r1.hit_guards,
        vec![
            DagGuardArmKey::new("LOAD", 10, 0, GuardArm::Then).canonical_id(),
            DagGuardArmKey::new("LOAD", 10, 1, GuardArm::Then).canonical_id(),
            DagGuardArmKey::new("STORE", 20, 0, GuardArm::Else).canonical_id(),
            DagGuardArmKey::new("STORE", 20, 1, GuardArm::Then).canonical_id(),
        ]
    );
    assert_eq!(r1.new_guards, 4);
    assert_eq!(r1.cum_covered, 4);
    assert_eq!(r1.total_guards, 8);
    assert!(!r1.class_hash.is_empty());
    assert_eq!(r1.class_hash, compute_guard_class_hash(&r1.hit_guards));

    // r2 命中完全相同的 guard-arm 集合（顺序不同且含重复）-> class_hash 必须严格相等，new_guards = 0，cum_covered = 4。
    assert_eq!(r2.hit_guards, r1.hit_guards);
    assert_eq!(r2.class_hash, r1.class_hash);
    assert_eq!(r2.new_guards, 0);
    assert_eq!(r2.cum_covered, 4);
    assert_eq!(serde_json::to_value(&r2).unwrap()["ts"], serde_json::json!(15.0));

    // r3 命中新臂 LOAD:10:0:else 与 0 守卫路径 NOP:30 -> class_hash 不同，new_guards = 1，cum_covered = 5。
    assert_ne!(r3.class_hash, r1.class_hash);
    assert_eq!(r3.hit_paths, vec!["LOAD:10", "NOP:30"]);
    assert_eq!(r3.hit_guards, vec![DagGuardArmKey::new("LOAD", 10, 0, GuardArm::Else).canonical_id()]);
    assert_eq!(r3.new_guards, 1);
    assert_eq!(r3.cum_covered, 5);
    assert_eq!(r3.total_guards, 8);

    // 严格在线 == 离线一致性校验！
    assert_eq!(offline.report(), online.report());
    assert_eq!(online.report().covered_guards(), 5);
    assert_eq!(online.report().total_guards(), 8);
    assert_eq!(online.report().covered_paths(), 3);
    assert_eq!(online.report().total_paths(), 3);
    assert_eq!(online.report().rejected_observations(), 1);
}

#[test]
fn offline_optional_interval_time_bucketing_handles_unsorted_ts_and_rejects_invalid_inputs() {
    let specs = vec![DagPathSpec::new("C", 1, vec![root(0), root(1)])]; // 4 arms
    let mut tagger = OfflineDagCovTagger::new(DagCoverageTracker::new(specs).unwrap());

    // 故意乱序输入 ts=12.0 再输入 ts=3.0，验证时间分桶按 ts 升序单调累积。
    let r_late = tagger.tag_elf("late", Some(12.0), "/late.elf", &[class_key("C", 1, "11")]); // 0:then, 1:then
    let r_early = tagger.tag_elf("early", Some(3.0), "/early.elf", &[class_key("C", 1, "00")]); // 0:else, 1:else
    let r_no_ts = tagger.tag_elf("no_ts", None, "/no_ts.elf", &[class_key("C", 1, "01")]);

    // 非法 interval 拒绝。
    assert!(aggregate_replay_timeseries(&[r_early.clone()], 0.0).is_err());
    assert!(aggregate_replay_timeseries(&[r_early.clone()], -5.0).is_err());
    assert!(aggregate_replay_timeseries(&[r_early.clone()], f64::NAN).is_err());

    // 缺少 ts 的记录传入时间分桶时拒绝。
    assert!(aggregate_replay_timeseries(&[r_early.clone(), r_no_ts], 10.0).is_err());

    // 按 10.0s 分桶：[0, 10) 包含 early (2/4, elf_count=1)，[10, 20) 包含 early+late (4/4, elf_count=2)。
    let buckets = aggregate_replay_timeseries(&[r_late, r_early], 10.0).unwrap();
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
}
