//! DAG Guard-Arm Coverage（线性 O(V) 架构守卫分支臂覆盖率）及在线/离线双路线核心契约：
//! - 分子与分母统一为单个 live 守卫分支臂 `(clause_id, path_signature, record_id, GuardArm::{Then, Else})`；
//! - 仅可达/存活（祖先链无 `dead` 且自身非 `dead`）的守卫节点贡献 2 条臂到 `total_guards`；
//! - 保留 `covered_paths / total_paths`（终结路径覆盖）与 `unique_guard_vectors`（绝对去重计数附注）；
//! - 提供在线独立计时线程定频采样器 `DagCovTimeseriesSampler` 与离线逐 ELF 打标器 `OfflineDagCovTagger`。

use super::corpus::ClassIdentity;
use crate::isarch::resident::ResidentPath;
use isla_lib::{bitvector::BV, executor::RegionRecordOutcome};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::path::PathBuf;
use std::time::Duration;

/// 守卫节点在父守卫下的条件分支臂。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GuardArm {
    Then,
    Else,
}

impl GuardArm {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Then => "then",
            Self::Else => "else",
        }
    }
}

/// 抽象的 DAG 守卫节点，与具体 ISA 无关。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagGuardNode {
    record_id: usize,
    parent: Option<(usize, GuardArm)>,
    dead: bool,
}

impl DagGuardNode {
    pub fn root(record_id: usize) -> Self {
        Self { record_id, parent: None, dead: false }
    }

    pub fn child(record_id: usize, parent_id: usize, arm: GuardArm) -> Self {
        Self { record_id, parent: Some((parent_id, arm)), dead: false }
    }

    pub fn dead_root(record_id: usize) -> Self {
        Self { record_id, parent: None, dead: true }
    }

    pub fn dead_child(record_id: usize, parent_id: usize, arm: GuardArm) -> Self {
        Self { record_id, parent: Some((parent_id, arm)), dead: true }
    }

    pub fn record_id(&self) -> usize {
        self.record_id
    }

    pub fn parent(&self) -> Option<(usize, GuardArm)> {
        self.parent
    }

    pub fn is_dead(&self) -> bool {
        self.dead
    }
}

/// 一条路径的抽象 DAG 守卫规格，由 `(clause_id, path_signature)` 唯一标识。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagPathSpec {
    clause_id: String,
    path_signature: u64,
    guards: Vec<DagGuardNode>,
}

impl DagPathSpec {
    pub fn new(clause_id: impl Into<String>, path_signature: u64, guards: Vec<DagGuardNode>) -> Self {
        Self { clause_id: clause_id.into(), path_signature, guards }
    }

    /// 从生产 `ResidentPath` 提取抽象守卫树，与 `MergeHistory` 语义严格一致。
    pub fn from_resident_path<B: BV>(path: &ResidentPath<B>) -> Self {
        let guards = path
            .records
            .iter()
            .map(|record| {
                let dead = record.outcome == RegionRecordOutcome::Dead;
                let parent = match (record.parent_record, record.arm) {
                    (None, "root") => None,
                    (Some(parent_id), "then") => Some((parent_id, GuardArm::Then)),
                    (Some(parent_id), "else") => Some((parent_id, GuardArm::Else)),
                    (parent_id, arm) => panic!("无效的合并记录父臂：{parent_id:?} {arm}"),
                };
                DagGuardNode { record_id: record.record_id, parent, dead }
            })
            .collect();
        Self { clause_id: path.clause_id.clone(), path_signature: path.signature, guards }
    }

    pub fn clause_id(&self) -> &str {
        &self.clause_id
    }

    pub fn path_signature(&self) -> u64 {
        self.path_signature
    }

    pub fn guards(&self) -> &[DagGuardNode] {
        &self.guards
    }
}

/// 单个观测到的路径守卫向量键（用于输入观测与 `unique_guard_vectors` 附注去重）。
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, Serialize, Deserialize)]
pub struct DagClassKey {
    clause_id: String,
    path_signature: u64,
    guard_vector: String,
}

impl DagClassKey {
    pub fn new(clause_id: impl Into<String>, path_signature: u64, guard_vector: impl Into<String>) -> Self {
        Self { clause_id: clause_id.into(), path_signature, guard_vector: guard_vector.into() }
    }

    pub fn from_class_identity(identity: &ClassIdentity) -> Self {
        Self {
            clause_id: identity.clause_id.clone(),
            path_signature: identity.path_signature,
            guard_vector: identity.guard_vector.clone(),
        }
    }

    pub fn clause_id(&self) -> &str {
        &self.clause_id
    }

    pub fn path_signature(&self) -> u64 {
        self.path_signature
    }

    pub fn guard_vector(&self) -> &str {
        &self.guard_vector
    }

    pub fn path_key(&self) -> (&str, u64) {
        (&self.clause_id, self.path_signature)
    }
}

/// 单个 live 守卫分支臂的规范唯一键：`(clause_id, path_signature, record_id, arm)`。
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, Serialize, Deserialize)]
pub struct DagGuardArmKey {
    clause_id: String,
    path_signature: u64,
    record_id: usize,
    arm: GuardArm,
}

impl DagGuardArmKey {
    pub fn new(clause_id: impl Into<String>, path_signature: u64, record_id: usize, arm: GuardArm) -> Self {
        Self { clause_id: clause_id.into(), path_signature, record_id, arm }
    }

    pub fn clause_id(&self) -> &str {
        &self.clause_id
    }

    pub fn path_signature(&self) -> u64 {
        self.path_signature
    }

    pub fn record_id(&self) -> usize {
        self.record_id
    }

    pub fn arm(&self) -> GuardArm {
        self.arm
    }

    /// 稳定规范标识：`"<clause_id>:<path_signature>:<record_id>:<then|else>"`。
    pub fn canonical_id(&self) -> String {
        format!("{}:{}:{}:{}", self.clause_id, self.path_signature, self.record_id, self.arm.as_str())
    }
}

/// DAG Guard-Arm Coverage 只读快照报告。
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct DagCoverageReport {
    covered_guards: usize,
    total_guards: usize,
    fraction: String,
    ratio: f64,
    percentage: f64,
    percentage_formatted: String,
    covered_paths: usize,
    total_paths: usize,
    unique_guard_vectors: usize,
    rejected_observations: usize,
}

impl DagCoverageReport {
    pub fn covered_guards(&self) -> usize {
        self.covered_guards
    }

    pub fn total_guards(&self) -> usize {
        self.total_guards
    }

    pub fn fraction(&self) -> &str {
        &self.fraction
    }

    pub fn ratio(&self) -> f64 {
        self.ratio
    }

    pub fn percentage(&self) -> f64 {
        self.percentage
    }

    pub fn percentage_formatted(&self) -> &str {
        &self.percentage_formatted
    }

    pub fn covered_paths(&self) -> usize {
        self.covered_paths
    }

    pub fn total_paths(&self) -> usize {
        self.total_paths
    }

    pub fn unique_guard_vectors(&self) -> usize {
        self.unique_guard_vectors
    }

    pub fn rejected_observations(&self) -> usize {
        self.rejected_observations
    }

    pub fn to_json(&self) -> Value {
        serde_json::to_value(self).expect("DagCoverageReport 必须可序列化为 JSON")
    }
}

/// DAG Guard-Arm Coverage 追踪器（只暴露最小只读查询与观测记录方法，不泄露可变内部状态）。
#[derive(Clone, Debug, Default)]
pub struct DagCoverageTracker {
    _private: (),
}

impl DagCoverageTracker {
    /// 从抽象路径规格集合构造追踪器。拒绝重复 `(clause_id, path_signature)` 与非法守卫图。
    pub fn new(_specs: impl IntoIterator<Item = DagPathSpec>) -> Result<Self, String> {
        todo!("Stage 3: implement linear O(V) live guard-arm DAG model")
    }

    /// 从生产 `ResidentPath` 列表构造追踪器。
    pub fn from_resident_paths<B: BV>(resident_paths: &[ResidentPath<B>]) -> Result<Self, String> {
        Self::new(resident_paths.iter().map(DagPathSpec::from_resident_path))
    }

    /// 整个 DAG 的 live 守卫分支臂总数（线性 O(V)：每个存活且祖先链无 dead 的守卫节点贡献 2 条臂）。
    pub fn total_guards(&self) -> usize {
        todo!("Stage 3")
    }

    /// 已去重点亮的 live 守卫分支臂总数。
    pub fn covered_guards(&self) -> usize {
        todo!("Stage 3")
    }

    /// 查询单条路径的 live 守卫分支臂总数。
    pub fn path_total_guards(&self, _clause_id: &str, _path_signature: u64) -> Option<usize> {
        todo!("Stage 3")
    }

    /// 点亮一条路径观测（`guard_vector`）：
    /// - 合法观测：点亮所有激活且 live 守卫节点所走的臂，标记终结路径与 `unique_guard_vectors`，
    ///   返回 `Some(newly_covered_guards)`（0 守卫线性路径或重复命中返回 `Some(0)`）；
    /// - 非法观测（未知路径、长度错误、非法字符、非激活或 `dead` 节点为 `'1'`）：
    ///   拒绝并递增 `rejected_observations`，不污染分子/分母/路径/附注计数，返回 `None`。
    pub fn record_class(&mut self, _class: &DagClassKey) -> Option<usize> {
        todo!("Stage 3")
    }

    /// 点亮一个测试用例的所有 payload 指令对应的观测列表。
    /// 返回本次累计新点亮的 live guard-arm 数量；非法项被拒绝而不影响其余合法项。
    pub fn record_testcase(&mut self, _payload_classes: &[DagClassKey]) -> usize {
        todo!("Stage 3")
    }

    /// 生成当前覆盖率只读报告快照。
    pub fn report(&self) -> DagCoverageReport {
        todo!("Stage 3")
    }

    /// 导出结构化 JSON 摘要。
    pub fn to_json(&self) -> Value {
        self.report().to_json()
    }
}

/// 在线定频采样器每次节拍采集的瞬时只读快照。
#[derive(Clone, Debug)]
pub struct DagCovLiveSnapshot {
    pub report: DagCoverageReport,
    pub samples: u64,
    pub core_hours: f64,
}

/// 在线定频采样写出的单行 JSONL 记录。
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct DagCovTimeseriesPoint {
    pub covered_guards: usize,
    pub total_guards: usize,
    pub fraction: String,
    pub ratio: f64,
    pub elapsed_sec: f64,
    pub core_hours: f64,
    pub samples: u64,
    pub covered_paths: usize,
    pub total_paths: usize,
    pub unique_guard_vectors: usize,
}

/// 在线独立轻量计时线程采样器（`Condvar::wait_timeout` + 干净退出信号）。
///
/// 隐式退出契约（`Drop`）：若调用方未显式调用 `finish()` 即提前返回或释放采样器，
/// `Drop` 必须同样发送退出信号、立即唤醒计时线程、刷出终帧并 `join` 回收线程，
/// 确保释放完成后不再触发任何 `snapshot_fn` 回调。
pub struct DagCovTimeseriesSampler {
    _private: (),
}

impl DagCovTimeseriesSampler {
    /// 启动独立计时线程并立即同步写出 `t=0` 首帧（`elapsed_sec == 0.0`）。
    /// `interval` 必须大于 0，否则返回 `Err`。
    pub fn start<F>(_output_path: PathBuf, _interval: Duration, _snapshot_fn: F) -> Result<Self, String>
    where
        F: Fn() -> DagCovLiveSnapshot + Send + 'static,
    {
        todo!("Stage 3: implement Condvar::wait_timeout independent sampler thread")
    }

    /// 发送退出信号、立即唤醒计时线程、强制刷出终帧并干净回收线程。
    pub fn finish(self) -> Result<(), String> {
        todo!("Stage 3")
    }
}

impl Drop for DagCovTimeseriesSampler {
    fn drop(&mut self) {
        // Stage 3: 若尚未 finish，则通过 Condvar 立即唤醒后台线程、刷出终帧并 join。
    }
}

/// 离线重放清单条目（宽松支持纯 ELF 列表与 `id [ts] elf_path` TSV）。
#[derive(Clone, Debug, PartialEq)]
pub struct ReplayManifestEntry {
    pub id: String,
    pub ts: Option<f64>,
    pub elf: PathBuf,
}

/// 宽松解析离线重放清单：
/// - 忽略空行与 `#` 注释行；空清单或纯注释清单返回 `Ok(vec![])`；
/// - 解析优先级：若行内包含 `\t`，严格按 `\t` 分列（允许路径含空格）；否则按空白分列；
/// - 1 列：`<elf_path>` -> 按有效条目顺序生成确定性 1-based `id`（`"1"`, `"2"`, ...），`ts = None`；
/// - 2 列：`<id>` `<elf_path>` -> `ts = None`；
/// - 3 列：`<id>` `<ts>` `<elf_path>` -> `ts = Some(f64)`（校验有限非负 `f64`，`0.0` 合法）；
/// - 空 `id`、空 `elf_path`、超过 3 列或 `ts` 非法（负数/`NaN`/`inf`/非数字）时返回 `Err`。
pub fn parse_replay_manifest(_content: &str) -> Result<Vec<ReplayManifestEntry>, String> {
    todo!("Stage 3: implement lenient replay manifest parser")
}

/// 离线逐 ELF 打标器输出的 JSONL 行。
/// - `hit_paths`：按字符串字典序升序排序去重，格式 `"<clause_id>:<path_signature>"`；
/// - `hit_guards`：按字符串字典序升序排序去重，格式 `"<clause_id>:<path_signature>:<record_id>:<then|else>"`。
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct OfflineElfTagRecord {
    pub id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ts: Option<f64>,
    pub elf: String,
    pub hit_paths: Vec<String>,
    pub hit_guards: Vec<String>,
    pub new_guards: usize,
    pub class_hash: String,
    pub cum_covered: usize,
    pub total_guards: usize,
}

/// 可选 `--interval <secs>` 离线时间分桶输出点。
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ReplayTimeseriesPoint {
    pub elapsed_sec: f64,
    pub covered_guards: usize,
    pub total_guards: usize,
    pub fraction: String,
    pub ratio: f64,
    pub elf_count: usize,
}

/// 由 `hit_guards` 计算确定性 `class_hash`（顺序无关、去重、返回 64 位小写十六进制 SHA-256）：
/// - 将输入去重并按字符串字典序升序排序；
/// - 依次喂入域分隔前缀 `b"dag-guard-arm-class-v1\0"` 及每个元素的 `(len as u64).to_le_bytes()` + UTF-8 字节；
/// - 空集合亦返回确定性哈希且与任何非空集合不同。
pub fn compute_guard_class_hash(_hit_guards: &[String]) -> String {
    todo!("Stage 3: implement deterministic SHA-256 class_hash over sorted deduped hit_guards")
}

/// 离线逐 ELF 打标器：复用同一个 `DagCoverageTracker` 核心，保证在线与离线口径严格一致。
#[derive(Clone, Debug)]
pub struct OfflineDagCovTagger {
    _private: (),
}

impl OfflineDagCovTagger {
    pub fn new(_tracker: DagCoverageTracker) -> Self {
        todo!("Stage 3")
    }

    pub fn tag_elf(
        &mut self,
        _id: impl Into<String>,
        _ts: Option<f64>,
        _elf: impl Into<String>,
        _observations: &[DagClassKey],
    ) -> OfflineElfTagRecord {
        todo!("Stage 3")
    }

    pub fn report(&self) -> DagCoverageReport {
        todo!("Stage 3")
    }
}

/// 当用户显式传入可选 `--interval <secs>` 时，按时间分桶聚合离线打标记录：
/// - `interval_secs` 必须为有限正数（`> 0.0`），否则返回 `Err`；
/// - 空记录列表返回 `Ok(vec![])`；
/// - 所有记录均须携带合法非负有限 `ts`，否则返回 `Err`；
/// - 桶区间采用左闭右开 `[k * I, (k + 1) * I)`（`k = floor(ts / I)`，输出 `elapsed_sec = (k + 1) * I`）；
/// - 即使输入 `ts` 乱序，仍按 `ts` 升序对 `hit_guards` 求单调累积并集，且连续输出中间空桶（沿用累积值）；
/// - `total_guards == 0` 时 `ratio` 安全为 `0.0`、`fraction` 为 `"0/0"`。
pub fn aggregate_replay_timeseries(
    _records: &[OfflineElfTagRecord],
    _interval_secs: f64,
) -> Result<Vec<ReplayTimeseriesPoint>, String> {
    todo!("Stage 3: implement optional --interval time-bucketing")
}

/// 将父本已继承的链式后缀类列表与本次增量合成的 `window["steps"]` 拼接为完整后缀类列表，
/// 并严格校验长度与 `expected_suffix_len` 一致。
pub(crate) fn assemble_chained_payload_classes(
    inherited: &[DagClassKey],
    window: &Value,
    expected_suffix_len: usize,
) -> Vec<DagClassKey> {
    let steps = window.get("steps").and_then(Value::as_array).expect("链式合成结果必须包含 steps 列表");
    let mut classes = Vec::with_capacity(inherited.len() + steps.len());
    classes.extend(inherited.iter().cloned());
    for step in steps {
        let clause_id = step.get("clause_id").and_then(Value::as_str).expect("链式步骤缺少 clause_id");
        let path_signature = step.get("path_signature").and_then(Value::as_u64).expect("链式步骤缺少 path_signature");
        let guard_vector = step.get("guard_vector").and_then(Value::as_str).expect("链式步骤缺少 guard_vector");
        classes.push(DagClassKey::new(clause_id, path_signature, guard_vector));
    }
    assert_eq!(classes.len(), expected_suffix_len, "链式序列 payload_chain_classes 长度必须与 chained_suffix 一致");
    classes
}

/// 从 `judged` JSON 行严格解析多指令链式后缀的 `DagClassKey` 列表。
/// 若样本携带非空 `chained_suffix`，则要求 `chain_step_classes` 存在、格式合法且长度与后缀一致。
pub(crate) fn parse_chain_step_classes(row: &Value) -> Vec<DagClassKey> {
    let expected_suffix_len = row
        .get("sample")
        .and_then(|s| s.get("shadow"))
        .and_then(|s| s.get("chained_suffix"))
        .and_then(Value::as_array)
        .map_or(0, Vec::len);
    let parsed = match row.get("chain_step_classes") {
        Some(steps) => serde_json::from_value::<Vec<DagClassKey>>(steps.clone())
            .expect("chain_step_classes 必须是合法的 DagClassKey 列表"),
        None => Vec::new(),
    };
    if expected_suffix_len > 0 {
        assert_eq!(
            parsed.len(),
            expected_suffix_len,
            "已认证链式样本的 chain_step_classes 长度必须与 chained_suffix 一致"
        );
    }
    parsed
}

/// 从主指令 `ClassIdentity` 与可选的多指令后缀 payload 步骤类列表组装完整 payload class 列表。
/// 仅包含 payload 指令，不包含 prelude / fallthrough / untaken_target 等非 payload 辅助指令。
pub(crate) fn collect_payload_classes(
    main_identity: Option<&ClassIdentity>,
    chain_step_classes: &[DagClassKey],
) -> Vec<DagClassKey> {
    let mut classes = Vec::with_capacity(usize::from(main_identity.is_some()) + chain_step_classes.len());
    if let Some(identity) = main_identity {
        classes.push(DagClassKey::from_class_identity(identity));
    }
    classes.extend(chain_step_classes.iter().cloned());
    classes
}
