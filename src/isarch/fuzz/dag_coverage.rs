//! DAG Guard-Arm Coverage（线性 O(V) 架构守卫分支臂覆盖率）及在线/离线双路线核心实现：
//! - 分子与分母统一为单个 live 守卫分支臂 `(clause_id, path_signature, record_id, GuardArm::{Then, Else})`；
//! - 仅可达/存活（祖先链无 `dead` 且自身非 `dead`）的守卫节点贡献 2 条臂到 `total_guards`；
//! - 保留 `covered_paths / total_paths`（终结路径覆盖）与 `unique_guard_vectors`（绝对去重计数附注）；
//! - 提供在线独立计时线程定频采样器 `DagCovTimeseriesSampler` 与离线逐 ELF 打标器 `OfflineDagCovTagger`。

use super::corpus::ClassIdentity;
use crate::isarch::resident::ResidentPath;
use isla_lib::{bitvector::BV, executor::RegionRecordOutcome};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::PathBuf;
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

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

    pub fn covered_guard_arms(&self) -> usize {
        self.covered_guards
    }

    pub fn total_guard_arms(&self) -> usize {
        self.total_guards
    }

    pub fn guard_arm_percentage(&self) -> f64 {
        self.percentage
    }

    pub fn guard_arm_percentage_formatted(&self) -> &str {
        &self.percentage_formatted
    }

    pub fn to_json(&self) -> Value {
        serde_json::to_value(self).expect("DagCoverageReport 必须可序列化为 JSON")
    }
}

fn compute_ratio_and_percentage(covered_guards: usize, total_guards: usize) -> (f64, f64) {
    if total_guards == 0 {
        (0.0, 0.0)
    } else if covered_guards >= total_guards {
        (1.0, 100.0)
    } else {
        let ratio = ((covered_guards as f64) / (total_guards as f64)).clamp(0.0, 1.0);
        let percentage = ((covered_guards as f64) * 100.0 / (total_guards as f64)).clamp(0.0, 100.0);
        (ratio, percentage)
    }
}

/// 单条路径预处理后的前序守卫树模型（严格 O(V + E) 显式栈构造与校验）。
#[derive(Clone, Debug)]
struct PathDagModel {
    /// 按规范 `guard_order`（与 `isla-lib` 完全一致）排列的父坐标与分支臂。
    /// 因前序遍历保证父节点必在子节点之前，对任意 `coord`，`parent_coord < coord`。
    parent_by_coord: Vec<Option<(usize, GuardArm)>>,
    /// 每个规范坐标对应的原始 `record_id`。
    record_id_by_coord: Vec<usize>,
    /// 节点是否存活且可达（自身非 `dead` 且全部祖先均非 `dead`）。
    live_by_coord: Vec<bool>,
    /// 每个规范坐标已点亮的分支臂位图（bit 0 = `Else`，bit 1 = `Then`），保证单次观测 O(V) 点亮。
    covered_arms_by_coord: Vec<u8>,
    /// 本路径的 live 守卫分支臂总数（`2 * live_count`）。
    total_guards: usize,
}

impl PathDagModel {
    fn build(spec: &DagPathSpec) -> Result<Self, String> {
        let n = spec.guards.len();
        if n == 0 {
            return Ok(Self {
                parent_by_coord: Vec::new(),
                record_id_by_coord: Vec::new(),
                live_by_coord: Vec::new(),
                covered_arms_by_coord: Vec::new(),
                total_guards: 0,
            });
        }

        // 1. 映射 record_id -> 输入切片索引，检测重复 record_id。
        let mut id_to_idx = HashMap::with_capacity(n);
        for (idx, node) in spec.guards.iter().enumerate() {
            if id_to_idx.insert(node.record_id, idx).is_some() {
                return Err(format!(
                    "路径 ({}, {}) 内存在重复的守卫 record_id={}",
                    spec.clause_id, spec.path_signature, node.record_id
                ));
            }
        }

        // 2. 构建邻接表（所有子节点按原始切片索引升序保留，保证前序遍历与 `guard_order` 字典序完全等价）。
        let mut roots = Vec::new();
        let mut all_children: Vec<Vec<(usize, GuardArm)>> = vec![Vec::new(); n];
        for (idx, node) in spec.guards.iter().enumerate() {
            match node.parent {
                None => roots.push(idx),
                Some((parent_id, arm)) => {
                    let Some(&parent_idx) = id_to_idx.get(&parent_id) else {
                        return Err(format!(
                            "路径 ({}, {}) 的守卫 record_id={} 引用了不存在的父节点 parent_id={}",
                            spec.clause_id, spec.path_signature, node.record_id, parent_id
                        ));
                    };
                    if parent_idx == idx {
                        return Err(format!(
                            "路径 ({}, {}) 的守卫 record_id={} 存在自环",
                            spec.clause_id, spec.path_signature, node.record_id
                        ));
                    }
                    all_children[parent_idx].push((idx, arm));
                }
            }
        }

        // 3. 显式栈前序遍历：生成与 `guard_order` 一致的坐标映射，传播祖先 dead 状态并检测环/不可达节点。
        let mut parent_by_coord = Vec::with_capacity(n);
        let mut record_id_by_coord = Vec::with_capacity(n);
        let mut live_by_coord = Vec::with_capacity(n);
        let mut visited = vec![false; n];
        // 栈元素：(node_idx, parent_coord_and_arm, parent_live)
        let mut preorder_stack: Vec<(usize, Option<(usize, GuardArm)>, bool)> = Vec::with_capacity(n);
        for &root_idx in roots.iter().rev() {
            preorder_stack.push((root_idx, None, true));
        }
        let mut live_count = 0usize;
        while let Some((idx, parent_coord, parent_live)) = preorder_stack.pop() {
            if visited[idx] {
                return Err(format!(
                    "路径 ({}, {}) 的守卫图存在环或重复父边（record_id={}）",
                    spec.clause_id, spec.path_signature, spec.guards[idx].record_id
                ));
            }
            visited[idx] = true;
            let coord = parent_by_coord.len();
            let node = &spec.guards[idx];
            let live = parent_live && !node.dead;
            if live {
                live_count += 1;
            }
            parent_by_coord.push(parent_coord);
            record_id_by_coord.push(node.record_id);
            live_by_coord.push(live);
            // 逆序入栈，保证按原切片索引升序出栈访问子节点。
            for &(child_idx, arm) in all_children[idx].iter().rev() {
                preorder_stack.push((child_idx, Some((coord, arm)), live));
            }
        }
        if parent_by_coord.len() != n {
            return Err(format!(
                "路径 ({}, {}) 存在无法从根节点到达的守卫（可能存在环）",
                spec.clause_id, spec.path_signature
            ));
        }

        let total_guards = live_count.checked_mul(2).ok_or_else(|| {
            format!("路径 ({}, {}) 的 live 守卫分支臂总数溢出 usize", spec.clause_id, spec.path_signature)
        })?;

        Ok(Self {
            parent_by_coord,
            record_id_by_coord,
            live_by_coord,
            covered_arms_by_coord: vec![0u8; n],
            total_guards,
        })
    }

    /// 校验 `guard_vector` 规范性并提取所有激活且 live 守卫节点所走的 `(coord, record_id, GuardArm)` 列表。
    /// - 长度必须等于守卫数，字符仅含 `'0'`/`'1'`；
    /// - 非激活节点（祖先未走向其所在臂）与 `dead`（或祖先含 `dead`）节点的位必须为 `'0'`；
    /// - 合法时返回 `Some(active_arms)`，非法时返回 `None`。
    fn extract_active_arms(&self, guard_vector: &str) -> Option<Vec<(usize, usize, GuardArm)>> {
        let n = self.parent_by_coord.len();
        if guard_vector.len() != n {
            return None;
        }
        let bytes = guard_vector.as_bytes();
        let mut active_nodes = vec![false; n];
        let mut values = vec![false; n];
        let mut active_arms = Vec::new();
        for coord in 0..n {
            let val = match bytes[coord] {
                b'0' => false,
                b'1' => true,
                _ => return None,
            };
            let parent_active = match self.parent_by_coord[coord] {
                None => true,
                Some((parent_coord, arm)) => {
                    active_nodes[parent_coord]
                        && match arm {
                            GuardArm::Then => values[parent_coord],
                            GuardArm::Else => !values[parent_coord],
                        }
                }
            };
            if !self.live_by_coord[coord] || !parent_active {
                if val {
                    return None;
                }
                active_nodes[coord] = false;
                values[coord] = false;
            } else {
                active_nodes[coord] = true;
                values[coord] = val;
                let taken = if val { GuardArm::Then } else { GuardArm::Else };
                active_arms.push((coord, self.record_id_by_coord[coord], taken));
            }
        }
        Some(active_arms)
    }
}

/// DAG Guard-Arm Coverage 追踪器（只暴露最小只读查询与观测记录方法，不泄露可变内部状态）。
#[derive(Clone, Debug, Default)]
pub struct DagCoverageTracker {
    paths: BTreeMap<(String, u64), PathDagModel>,
    total_guards: usize,
    covered_guards_count: usize,
    covered_paths: BTreeSet<(String, u64)>,
    unique_guard_vectors: BTreeSet<DagClassKey>,
    rejected_observations: usize,
}

impl DagCoverageTracker {
    /// 从抽象路径规格集合构造追踪器。拒绝重复 `(clause_id, path_signature)` 与非法守卫图。
    pub fn new(specs: impl IntoIterator<Item = DagPathSpec>) -> Result<Self, String> {
        let mut paths = BTreeMap::new();
        let mut total_guards = 0usize;
        for spec in specs {
            let key = (spec.clause_id.clone(), spec.path_signature);
            if paths.contains_key(&key) {
                return Err(format!("DAG 中存在重复的路径键 ({}, {})", key.0, key.1));
            }
            let model = PathDagModel::build(&spec)?;
            total_guards = total_guards
                .checked_add(model.total_guards)
                .ok_or_else(|| "DAG 总 guard-arm 数溢出 usize".to_owned())?;
            paths.insert(key, model);
        }
        Ok(Self {
            paths,
            total_guards,
            covered_guards_count: 0,
            covered_paths: BTreeSet::new(),
            unique_guard_vectors: BTreeSet::new(),
            rejected_observations: 0,
        })
    }

    /// 从生产 `ResidentPath` 列表构造追踪器。
    pub fn from_resident_paths<B: BV>(resident_paths: &[ResidentPath<B>]) -> Result<Self, String> {
        Self::new(resident_paths.iter().map(DagPathSpec::from_resident_path))
    }

    /// 整个 DAG 的 live 守卫分支臂总数（线性 O(V)：每个存活且祖先链无 dead 的守卫节点贡献 2 条臂）。
    pub fn total_guards(&self) -> usize {
        self.total_guards
    }

    /// 已去重点亮的 live 守卫分支臂总数。
    pub fn covered_guards(&self) -> usize {
        self.covered_guards_count
    }

    /// 查询单条路径的 live 守卫分支臂总数。
    pub fn path_total_guards(&self, clause_id: &str, path_signature: u64) -> Option<usize> {
        self.paths.get(&(clause_id.to_owned(), path_signature)).map(|model| model.total_guards)
    }

    /// 内部记录辅助：校验合法性，以 O(V) 按坐标位图点亮全部激活 live 守卫臂，并返回 `(新点亮臂数, 本次命中的全部臂键)`。
    fn record_class_detailed(&mut self, class: &DagClassKey) -> Option<(usize, Vec<DagGuardArmKey>)> {
        let path_key = (class.clause_id.clone(), class.path_signature);
        let Some(model) = self.paths.get_mut(&path_key) else {
            self.rejected_observations += 1;
            return None;
        };
        let Some(active_arms) = model.extract_active_arms(&class.guard_vector) else {
            self.rejected_observations += 1;
            return None;
        };
        let mut newly_covered = 0usize;
        let mut arm_keys = Vec::with_capacity(active_arms.len());
        for (coord, record_id, arm) in active_arms {
            let bit = match arm {
                GuardArm::Else => 1u8,
                GuardArm::Then => 2u8,
            };
            if (model.covered_arms_by_coord[coord] & bit) == 0 {
                model.covered_arms_by_coord[coord] |= bit;
                self.covered_guards_count += 1;
                newly_covered += 1;
            }
            arm_keys.push(DagGuardArmKey::new(&class.clause_id, class.path_signature, record_id, arm));
        }
        self.covered_paths.insert(path_key);
        self.unique_guard_vectors.insert(class.clone());
        Some((newly_covered, arm_keys))
    }

    /// 点亮一条路径观测（`guard_vector`）：
    /// - 合法观测：点亮所有激活且 live 守卫节点所走的臂，标记终结路径与 `unique_guard_vectors`，
    ///   返回 `Some(newly_covered_guards)`（0 守卫线性路径或重复命中返回 `Some(0)`）；
    /// - 非法观测（未知路径、长度错误、非法字符、非激活或 `dead` 节点为 `'1'`）：
    ///   拒绝并递增 `rejected_observations`，不污染分子/分母/路径/附注计数，返回 `None`。
    pub fn record_class(&mut self, class: &DagClassKey) -> Option<usize> {
        self.record_class_detailed(class).map(|(new_guards, _)| new_guards)
    }

    /// 点亮一个测试用例的所有 payload 指令对应的观测列表。
    /// 返回本次累计新点亮的 live guard-arm 数量；非法项被拒绝而不影响其余合法项。
    pub fn record_testcase(&mut self, payload_classes: &[DagClassKey]) -> usize {
        let mut newly_covered = 0usize;
        for class in payload_classes {
            if let Some(added) = self.record_class(class) {
                newly_covered += added;
            }
        }
        newly_covered
    }

    /// 生成当前覆盖率只读报告快照。
    pub fn report(&self) -> DagCoverageReport {
        let covered_guards = self.covered_guards_count;
        let total_guards = self.total_guards;
        let (ratio, percentage) = compute_ratio_and_percentage(covered_guards, total_guards);
        DagCoverageReport {
            covered_guards,
            total_guards,
            fraction: format!("{covered_guards}/{total_guards}"),
            ratio,
            percentage,
            percentage_formatted: format!("{percentage:.2}%"),
            covered_paths: self.covered_paths.len(),
            total_paths: self.paths.len(),
            unique_guard_vectors: self.unique_guard_vectors.len(),
            rejected_observations: self.rejected_observations,
        }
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

impl DagCovTimeseriesPoint {
    fn from_snapshot(snap: DagCovLiveSnapshot, elapsed_sec: f64) -> Self {
        Self {
            covered_guards: snap.report.covered_guards,
            total_guards: snap.report.total_guards,
            fraction: snap.report.fraction,
            ratio: snap.report.ratio,
            elapsed_sec,
            core_hours: snap.core_hours,
            samples: snap.samples,
            covered_paths: snap.report.covered_paths,
            total_paths: snap.report.total_paths,
            unique_guard_vectors: snap.report.unique_guard_vectors,
        }
    }
}

/// 在追加写入时间序列前修复上次异常中断留下的尾行：
/// - 完整末行缺换行时补写 `\n` 以保留已有记录；
/// - 截断的半条 JSON / 不完整 UTF-8 尾行按行首偏移截断；
/// - 文件不存在时视为空文件直接返回 `Ok(())`。
pub(crate) fn repair_timeseries_jsonl(path: &std::path::Path) -> Result<(), String> {
    use std::io::{BufRead, BufReader};
    let file = match File::open(path) {
        Ok(file) => file,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(format!("打开 DAG 覆盖率输出文件 {} 失败：{error}", path.display())),
    };
    let mut reader = BufReader::new(file);
    let mut row = Vec::new();
    let mut offset = 0u64;
    let mut line = 1usize;
    loop {
        row.clear();
        let read = reader
            .read_until(b'\n', &mut row)
            .map_err(|e| format!("读取 DAG 覆盖率输出文件 {} 失败：{e}", path.display()))?;
        if read == 0 {
            break;
        }
        let complete = row.ends_with(b"\n");
        let parsed = serde_json::from_slice::<serde_json::Value>(&row);
        if let Err(error) = &parsed {
            let partial_utf8 = std::str::from_utf8(&row).is_err_and(|e| {
                e.error_len().is_none()
                    && serde_json::from_slice::<serde_json::Value>(&row[..e.valid_up_to()]).is_err_and(|e| e.is_eof())
            });
            if complete || (!error.is_eof() && !partial_utf8) {
                return Err(format!("DAG 覆盖率输出文件 {} 第 {} 行损坏：{error}", path.display(), line));
            }
        }
        if !complete {
            let mut file = OpenOptions::new()
                .write(true)
                .append(true)
                .open(path)
                .map_err(|e| format!("修复 DAG 覆盖率输出文件 {} 失败：{e}", path.display()))?;
            if parsed.is_err() {
                file.set_len(offset).map_err(|e| format!("截断 DAG 覆盖率残行 {} 失败：{e}", path.display()))?;
            } else {
                file.write_all(b"\n").map_err(|e| format!("补全 DAG 覆盖率尾行换行 {} 失败：{e}", path.display()))?;
            }
            break;
        }
        offset += read as u64;
        line += 1;
    }
    Ok(())
}

fn write_timeseries_point(file: &mut File, point: &DagCovTimeseriesPoint) -> Result<(), String> {
    let line = serde_json::to_string(point).map_err(|e| format!("序列化 DAG 覆盖率时间序列失败：{e}"))?;
    writeln!(file, "{line}").and_then(|()| file.flush()).map_err(|e| format!("写入 DAG 覆盖率时间序列失败：{e}"))
}

/// 在线独立轻量计时线程采样器（`Condvar::wait_timeout` + 干净退出信号）。
///
/// 隐式退出契约（`Drop`）：若调用方未显式调用 `finish()` 即提前返回或释放采样器，
/// `Drop` 必须同样发送退出信号、立即唤醒计时线程、刷出终帧并 `join` 回收线程，
/// 确保释放完成后不再触发任何 `snapshot_fn` 回调。
pub struct DagCovTimeseriesSampler {
    stop_signal: Arc<(Mutex<bool>, Condvar)>,
    handle: Option<JoinHandle<Result<(), String>>>,
}

impl DagCovTimeseriesSampler {
    /// 启动独立计时线程并立即同步写出 `t=0` 首帧（`elapsed_sec == 0.0`）。
    /// `interval` 必须大于 0，否则返回 `Err`。
    pub fn start<F>(output_path: PathBuf, interval: Duration, snapshot_fn: F) -> Result<Self, String>
    where
        F: Fn() -> DagCovLiveSnapshot + Send + 'static,
    {
        Self::start_with_origin(output_path, interval, Instant::now(), true, snapshot_fn)
    }

    /// 使用调用方指定的统一计时起点 `started` 启动独立计时线程并同步写出 `t=0` 首帧（`elapsed_sec == 0.0`、`core_hours == 0.0`）。
    /// 当 `repair_existing` 为 `false` 时，调用方已提前在 `started` 之前完成 `repair_timeseries_jsonl`。
    pub(crate) fn start_with_origin<F>(
        output_path: PathBuf,
        interval: Duration,
        started: Instant,
        repair_existing: bool,
        snapshot_fn: F,
    ) -> Result<Self, String>
    where
        F: Fn() -> DagCovLiveSnapshot + Send + 'static,
    {
        if interval.is_zero() {
            return Err("DAG 覆盖率采样间隔必须大于 0".into());
        }
        let first_tick = started
            .checked_add(interval)
            .ok_or_else(|| format!("DAG 覆盖率采样间隔过大（{interval:?}），超出时钟可表示范围"))?;
        if let Some(parent) = output_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent)
                    .map_err(|e| format!("创建 DAG 覆盖率输出目录 {} 失败：{e}", parent.display()))?;
            }
        }
        if repair_existing {
            repair_timeseries_jsonl(&output_path)?;
        }
        let mut file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&output_path)
            .map_err(|e| format!("打开 DAG 覆盖率输出文件 {} 失败：{e}", output_path.display()))?;

        let mut init_snap = snapshot_fn();
        init_snap.core_hours = 0.0;
        let initial = DagCovTimeseriesPoint::from_snapshot(init_snap, 0.0);
        write_timeseries_point(&mut file, &initial)?;

        let stop_signal = Arc::new((Mutex::new(false), Condvar::new()));
        let signal_clone = Arc::clone(&stop_signal);
        let handle = thread::Builder::new()
            .name("dag-cov-sampler".into())
            .spawn(move || -> Result<(), String> {
                let (lock, cvar) = &*signal_clone;
                let mut next_tick = Some(first_tick);
                let mut last_error: Option<String> = None;
                loop {
                    let now = Instant::now();
                    let wait_for = next_tick.map(|t| t.saturating_duration_since(now));
                    let stopped = {
                        let guard = lock.lock().unwrap_or_else(|e| e.into_inner());
                        if *guard {
                            true
                        } else if let Some(wait_dur) = wait_for {
                            if !wait_dur.is_zero() {
                                let (guard, _) = cvar.wait_timeout(guard, wait_dur).unwrap_or_else(|e| e.into_inner());
                                *guard
                            } else {
                                false
                            }
                        } else {
                            let guard = cvar.wait(guard).unwrap_or_else(|e| e.into_inner());
                            *guard
                        }
                    };
                    if stopped {
                        // 退出前强制刷出终帧。
                        let final_point =
                            DagCovTimeseriesPoint::from_snapshot(snapshot_fn(), started.elapsed().as_secs_f64());
                        if let Err(err) = write_timeseries_point(&mut file, &final_point) {
                            last_error.get_or_insert(err);
                        }
                        break;
                    }
                    let tick_now = Instant::now();
                    if let Some(mut scheduled) = next_tick {
                        if tick_now >= scheduled {
                            let point = DagCovTimeseriesPoint::from_snapshot(
                                snapshot_fn(),
                                tick_now.duration_since(started).as_secs_f64(),
                            );
                            if let Err(err) = write_timeseries_point(&mut file, &point) {
                                last_error.get_or_insert(err);
                            }
                            while scheduled <= tick_now {
                                match scheduled.checked_add(interval) {
                                    Some(next) => scheduled = next,
                                    None => {
                                        next_tick = None;
                                        break;
                                    }
                                }
                            }
                            if next_tick.is_some() {
                                next_tick = Some(scheduled);
                            }
                        }
                    }
                }
                match last_error {
                    Some(err) => Err(err),
                    None => Ok(()),
                }
            })
            .map_err(|e| format!("启动 DAG 覆盖率计时线程失败：{e}"))?;

        Ok(Self { stop_signal, handle: Some(handle) })
    }

    fn shutdown_inner(&mut self) -> Result<(), String> {
        {
            let (lock, cvar) = &*self.stop_signal;
            let mut stopped = lock.lock().unwrap_or_else(|e| e.into_inner());
            *stopped = true;
            cvar.notify_all();
        }
        if let Some(handle) = self.handle.take() {
            handle.join().map_err(|_| "DAG 覆盖率计时线程异常 panic".to_owned())?
        } else {
            Ok(())
        }
    }

    /// 发送退出信号、立即唤醒计时线程、强制刷出终帧并干净回收线程。
    pub fn finish(mut self) -> Result<(), String> {
        self.shutdown_inner()
    }
}

impl Drop for DagCovTimeseriesSampler {
    fn drop(&mut self) {
        let _ = self.shutdown_inner();
    }
}

/// 离线重放清单条目（宽松支持纯 ELF 列表与 `id [ts] elf_path` TSV）。
#[derive(Clone, Debug, PartialEq)]
pub struct ReplayManifestEntry {
    pub id: String,
    pub ts: Option<f64>,
    pub elf: PathBuf,
}

fn parse_valid_ts(raw: &str, line_no: usize) -> Result<f64, String> {
    let ts: f64 = raw.parse().map_err(|_| format!("清单第 {line_no} 行时间戳无效：{raw:?}"))?;
    if !ts.is_finite() || ts < 0.0 {
        return Err(format!("清单第 {line_no} 行时间戳必须为有限非负数：{raw:?}"));
    }
    Ok(if ts == 0.0 { 0.0 } else { ts })
}

/// 宽松解析离线重放清单：
/// - 忽略空行与 `#` 注释行；空清单或纯注释清单返回 `Ok(vec![])`；
/// - 解析优先级：若行内包含 `\t`，严格按 `\t` 分列（允许路径含空格）；否则按空白分列；
/// - 1 列：`<elf_path>` -> 按有效条目顺序生成确定性 1-based `id`（`"1"`, `"2"`, ...），`ts = None`；
/// - 2 列：`<id>` `<elf_path>` -> `ts = None`；
/// - 3 列：`<id>` `<ts>` `<elf_path>` -> `ts = Some(f64)`（校验有限非负 `f64`，`0.0` 合法）；
/// - 空 `id`、空 `elf_path`、超过 3 列或 `ts` 非法（负数/`NaN`/`inf`/非数字）时返回 `Err`。
pub fn parse_replay_manifest(content: &str) -> Result<Vec<ReplayManifestEntry>, String> {
    let mut entries = Vec::new();
    let mut auto_idx = 0usize;
    for (raw_idx, raw_line) in content.lines().enumerate() {
        let line_no = raw_idx + 1;
        let line = raw_line.trim_end_matches('\r');
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        auto_idx += 1;
        let cols: Vec<&str> = if line.contains('\t') {
            line.split('\t').map(str::trim).collect()
        } else {
            trimmed.split_whitespace().collect()
        };
        match cols.as_slice() {
            [elf] => {
                if elf.is_empty() {
                    return Err(format!("清单第 {line_no} 行缺少 ELF 路径"));
                }
                entries.push(ReplayManifestEntry { id: auto_idx.to_string(), ts: None, elf: PathBuf::from(elf) });
            }
            [id, elf] => {
                if id.is_empty() || elf.is_empty() {
                    return Err(format!("清单第 {line_no} 行 id 或 ELF 路径为空"));
                }
                entries.push(ReplayManifestEntry { id: (*id).to_owned(), ts: None, elf: PathBuf::from(elf) });
            }
            [id, ts_raw, elf] => {
                if id.is_empty() || elf.is_empty() {
                    return Err(format!("清单第 {line_no} 行 id 或 ELF 路径为空"));
                }
                let ts = parse_valid_ts(ts_raw, line_no)?;
                entries.push(ReplayManifestEntry { id: (*id).to_owned(), ts: Some(ts), elf: PathBuf::from(elf) });
            }
            _ => return Err(format!("清单第 {line_no}行列数非法（仅支持 1/2/3 列，实际 {} 列）", cols.len())),
        }
    }
    Ok(entries)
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
pub fn compute_guard_class_hash(hit_guards: &[String]) -> String {
    let unique_sorted: BTreeSet<&str> = hit_guards.iter().map(String::as_str).collect();
    let mut hasher = Sha256::new();
    hasher.input(b"dag-guard-arm-class-v1\0");
    for guard in unique_sorted {
        hasher.input((guard.len() as u64).to_le_bytes());
        hasher.input(guard.as_bytes());
    }
    let digest = hasher.result();
    let mut hex = String::with_capacity(digest.len() * 2);
    for byte in digest {
        use std::fmt::Write as _;
        let _ = write!(hex, "{byte:02x}");
    }
    hex
}

/// 离线逐 ELF 打标器：复用同一个 `DagCoverageTracker` 核心，保证在线与离线口径严格一致。
#[derive(Clone, Debug)]
pub struct OfflineDagCovTagger {
    tracker: DagCoverageTracker,
}

impl OfflineDagCovTagger {
    pub fn new(tracker: DagCoverageTracker) -> Self {
        Self { tracker }
    }

    pub fn tag_elf(
        &mut self,
        id: impl Into<String>,
        ts: Option<f64>,
        elf: impl Into<String>,
        observations: &[DagClassKey],
    ) -> OfflineElfTagRecord {
        let mut hit_paths = BTreeSet::new();
        let mut hit_guards = BTreeSet::new();
        let mut new_guards = 0usize;
        for obs in observations {
            if let Some((added, arms)) = self.tracker.record_class_detailed(obs) {
                new_guards += added;
                hit_paths.insert(format!("{}:{}", obs.clause_id(), obs.path_signature()));
                for arm in arms {
                    hit_guards.insert(arm.canonical_id());
                }
            }
        }
        let hit_paths: Vec<String> = hit_paths.into_iter().collect();
        let hit_guards: Vec<String> = hit_guards.into_iter().collect();
        let class_hash = compute_guard_class_hash(&hit_guards);
        OfflineElfTagRecord {
            id: id.into(),
            ts,
            elf: elf.into(),
            hit_paths,
            hit_guards,
            new_guards,
            class_hash,
            cum_covered: self.tracker.covered_guards(),
            total_guards: self.tracker.total_guards(),
        }
    }

    pub fn report(&self) -> DagCoverageReport {
        self.tracker.report()
    }
}

/// 将非负有限浮点数的最短科学计数十进制表示解析为 `(mantissa, exp10)`（值 = `mantissa * 10^exp10`）。
/// `f64` 有效十进制数字不超过 17 位，因此 `mantissa` 永不溢出 `u128`（覆盖 `1e-308..1e308` 全量范围）。
fn parse_decimal_f64(val: f64) -> Option<(u128, i32)> {
    if !val.is_finite() || val < 0.0 {
        return None;
    }
    let s = format!("{val:e}");
    let (coeff, exp_part) = match s.split_once(['e', 'E']) {
        Some((c, e)) => (c, e.parse::<i32>().ok()?),
        None => (s.as_str(), 0),
    };
    let (int_part, frac_part) = match coeff.split_once('.') {
        Some((i, f)) => (i, f),
        None => (coeff, ""),
    };
    let mut digits = String::with_capacity(int_part.len() + frac_part.len());
    digits.push_str(int_part);
    digits.push_str(frac_part);
    let mantissa = digits.parse::<u128>().ok()?;
    let exp10 = exp_part.checked_sub(i32::try_from(frac_part.len()).ok()?)?;
    Some((mantissa, exp10))
}

const MAX_REPLAY_BUCKETS: usize = 10_000_000;

/// 左闭右开 `[k * interval, (k + 1) * interval)` 十进制精确桶索引（彻底消除 `0.3 / 0.1`、`3e44 / 1e44` 等二进制浮点边界误差）。
fn exact_bucket_index(ts: f64, interval_secs: f64, max_buckets: usize) -> f64 {
    if let (Some((m_t, e_t)), Some((m_i, e_i))) = (parse_decimal_f64(ts), parse_decimal_f64(interval_secs)) {
        if m_i > 0 {
            let min_e = e_t.min(e_i);
            let shift_t = e_t.saturating_sub(min_e);
            let shift_i = e_i.saturating_sub(min_e);
            if shift_t <= 38 && shift_i <= 38 {
                if let (Some(p_t), Some(p_i)) = (10u128.checked_pow(shift_t as u32), 10u128.checked_pow(shift_i as u32))
                {
                    if let (Some(num), Some(den)) = (m_t.checked_mul(p_t), m_i.checked_mul(p_i)) {
                        let q = num / den;
                        return if q >= (max_buckets as u128) { max_buckets as f64 } else { q as f64 };
                    }
                }
            }
        }
    }
    let mut idx = (ts / interval_secs).floor();
    if !idx.is_finite() || idx < 0.0 || idx >= (max_buckets as f64) {
        return idx;
    }
    if (idx + 1.0) * interval_secs <= ts {
        idx += 1.0;
    } else if idx > 0.0 && idx * interval_secs > ts {
        idx -= 1.0;
    }
    idx
}

/// 在打开输出文件前预校验清单时间戳与 `--interval` 的分桶数量与终点时间上限，避免失败前截断已有输出。
pub(crate) fn validate_replay_timeseries_bounds(timestamps: &[f64], interval_secs: f64) -> Result<(), String> {
    if !interval_secs.is_finite() || interval_secs <= 0.0 {
        return Err(format!("--interval 必须为有限正数，收到 {interval_secs}"));
    }
    let Some(max_ts) = timestamps.iter().copied().max_by(f64::total_cmp) else {
        return Ok(());
    };
    let max_bucket_f = exact_bucket_index(max_ts, interval_secs, MAX_REPLAY_BUCKETS);
    if !max_bucket_f.is_finite() || max_bucket_f < 0.0 || max_bucket_f >= (MAX_REPLAY_BUCKETS as f64) {
        return Err(format!("时间戳 {max_ts} 与 --interval {interval_secs} 产生的桶数超出安全上限"));
    }
    let max_bucket = max_bucket_f as usize;
    let bucket_count = max_bucket.checked_add(1).ok_or_else(|| "分桶计数溢出".to_owned())?;
    let max_elapsed = (bucket_count as f64) * interval_secs;
    if !max_elapsed.is_finite() {
        return Err(format!("分桶终点时间 ({bucket_count} * {interval_secs}) 溢出为非有限值"));
    }
    Ok(())
}

/// 当用户显式传入可选 `--interval <secs>` 时，按时间分桶聚合离线打标记录：
/// - `interval_secs` 必须为有限正数（`> 0.0`），否则返回 `Err`；
/// - 空记录列表返回 `Ok(vec![])`；
/// - 所有记录均须携带合法非负有限 `ts`，否则返回 `Err`；
/// - 桶区间采用左闭右开 `[k * I, (k + 1) * I)`（`k = floor(ts / I)`，输出 `elapsed_sec = (k + 1) * I`）；
/// - 即使输入 `ts` 乱序，仍按 `ts` 升序对 `hit_guards` 求单调累积并集，且连续输出中间空桶（沿用累积值）；
/// - `total_guards == 0` 时 `ratio` 安全为 `0.0`、`fraction` 为 `"0/0"`。
pub fn aggregate_replay_timeseries(
    records: &[OfflineElfTagRecord],
    interval_secs: f64,
) -> Result<Vec<ReplayTimeseriesPoint>, String> {
    if !interval_secs.is_finite() || interval_secs <= 0.0 {
        return Err(format!("--interval 必须为有限正数，收到 {interval_secs}"));
    }
    if records.is_empty() {
        return Ok(Vec::new());
    }
    let total_guards = records[0].total_guards;
    let mut indexed: Vec<(f64, &OfflineElfTagRecord)> = Vec::with_capacity(records.len());
    for rec in records {
        let Some(ts) = rec.ts else {
            return Err(format!("记录 id={:?} 缺少时间戳 ts，无法执行 --interval 时间分桶", rec.id));
        };
        if !ts.is_finite() || ts < 0.0 {
            return Err(format!("记录 id={:?} 时间戳 ts={ts:?} 非法（必须为有限非负数）", rec.id));
        }
        if rec.total_guards != total_guards {
            return Err(format!(
                "记录 id={:?} 的 total_guards={} 与首条记录 total_guards={} 不一致",
                rec.id, rec.total_guards, total_guards
            ));
        }
        indexed.push((ts, rec));
    }
    indexed.sort_by(|a, b| a.0.total_cmp(&b.0));

    let max_ts = indexed.last().unwrap().0;
    let max_bucket_f = exact_bucket_index(max_ts, interval_secs, MAX_REPLAY_BUCKETS);
    if !max_bucket_f.is_finite() || max_bucket_f < 0.0 || max_bucket_f >= (MAX_REPLAY_BUCKETS as f64) {
        return Err(format!("时间戳 {max_ts} 与 --interval {interval_secs} 产生的桶数超出安全上限"));
    }
    let max_bucket = max_bucket_f as usize;
    let bucket_count = max_bucket.checked_add(1).ok_or_else(|| "分桶计数溢出".to_owned())?;
    let max_elapsed = (bucket_count as f64) * interval_secs;
    if !max_elapsed.is_finite() {
        return Err(format!("分桶终点时间 ({bucket_count} * {interval_secs}) 溢出为非有限值"));
    }

    let mut seen_guards: BTreeSet<&str> = BTreeSet::new();
    let mut elf_count = 0usize;
    let mut cursor = 0usize;
    let mut points = Vec::with_capacity(bucket_count);
    for bucket in 0..=max_bucket {
        while cursor < indexed.len() {
            let rec_bucket = exact_bucket_index(indexed[cursor].0, interval_secs, MAX_REPLAY_BUCKETS) as usize;
            if rec_bucket > bucket {
                break;
            }
            for guard in &indexed[cursor].1.hit_guards {
                seen_guards.insert(guard.as_str());
            }
            elf_count += 1;
            cursor += 1;
        }
        let covered_guards = seen_guards.len();
        let (ratio, _) = compute_ratio_and_percentage(covered_guards, total_guards);
        points.push(ReplayTimeseriesPoint {
            elapsed_sec: ((bucket + 1) as f64) * interval_secs,
            covered_guards,
            total_guards,
            fraction: format!("{covered_guards}/{total_guards}"),
            ratio,
            elf_count,
        });
    }
    Ok(points)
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

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::{
        bitvector::b64::B64,
        executor::{MergeHistory, RegionMergeRecord},
        ir::{regions::RegionPoint, Name},
        smt::Sym,
        source_loc::SourceLoc,
    };

    fn make_record(
        record_id: usize,
        parent_record: Option<usize>,
        arm: &'static str,
        outcome: RegionRecordOutcome,
    ) -> RegionMergeRecord<B64> {
        RegionMergeRecord {
            record_id,
            parent_record,
            arm,
            function: Name::from_u32(0),
            branch_pc: 0,
            join: RegionPoint::Instruction(0),
            condition: Sym::from_u32(0),
            source_loc: SourceLoc::unknown(),
            depth: 0,
            outcome,
            value_symbols: Default::default(),
            input_symbols: Default::default(),
            single_arm_reads: Vec::new().into(),
            memory_reads: Vec::new().into(),
        }
    }

    #[test]
    fn preorder_matches_isla_lib_guard_order_when_children_precede_parents() {
        let records = vec![
            make_record(30, Some(10), "else", RegionRecordOutcome::Merged),
            make_record(20, Some(10), "then", RegionRecordOutcome::Merged),
            make_record(10, None, "root", RegionRecordOutcome::Merged),
        ];
        let history = MergeHistory::from(records);
        let guards = history
            .iter()
            .map(|r| match (r.parent_record, r.arm) {
                (None, "root") => DagGuardNode::root(r.record_id),
                (Some(p), "then") => DagGuardNode::child(r.record_id, p, GuardArm::Then),
                (Some(p), "else") => DagGuardNode::child(r.record_id, p, GuardArm::Else),
                _ => unreachable!(),
            })
            .collect();
        let spec = DagPathSpec::new("ORDER", 1, guards);
        let model = PathDagModel::build(&spec).unwrap();
        // 输入索引：0 -> id 30 (else of 10), 1 -> id 20 (then of 10), 2 -> id 10 (root).
        // guard_order 按祖先索引链字典序：[2] (id 10), [2, 0] (id 30, else), [2, 1] (id 20, then)。
        assert_eq!(model.parent_by_coord, vec![None, Some((0, GuardArm::Else)), Some((0, GuardArm::Then))]);
        assert_eq!(model.record_id_by_coord, vec![10, 30, 20]);
        assert_eq!(model.total_guards, 6);
        assert_eq!(model.extract_active_arms("010"), Some(vec![(0, 10, GuardArm::Else), (1, 30, GuardArm::Then)]));
        assert_eq!(model.extract_active_arms("001"), None);
        assert_eq!(model.extract_active_arms("101"), Some(vec![(0, 10, GuardArm::Then), (2, 20, GuardArm::Then)]));
        assert_eq!(model.extract_active_arms("110"), None);
    }

    #[test]
    fn repair_timeseries_jsonl_truncates_partial_tail_adds_newline_and_preserves_valid_rows() {
        let dir = std::env::temp_dir().join(format!("dag_cov_repair_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        // 1. 截断的半条 JSON 尾行：保留首条完整行，截断残行，续写新帧后三行均为合法 JSON。
        let p_trunc = dir.join("trunc.jsonl");
        let valid_row = r#"{"covered_guards":1,"total_guards":4,"fraction":"1/4","ratio":0.25,"elapsed_sec":0.0,"core_hours":0.0,"samples":1,"covered_paths":1,"total_paths":1,"unique_guard_vectors":1}"#;
        fs::write(&p_trunc, format!("{valid_row}\n{{\"covered_guards\":2,\"trun")).unwrap();
        let sampler = DagCovTimeseriesSampler::start(p_trunc.clone(), Duration::from_secs(60), || DagCovLiveSnapshot {
            report: DagCoverageReport {
                covered_guards: 2,
                total_guards: 4,
                fraction: "2/4".into(),
                ratio: 0.5,
                percentage: 50.0,
                percentage_formatted: "50.00%".into(),
                covered_paths: 1,
                total_paths: 1,
                unique_guard_vectors: 2,
                rejected_observations: 0,
            },
            core_hours: 0.0,
            samples: 2,
        })
        .unwrap();
        sampler.finish().unwrap();
        let lines: Vec<serde_json::Value> =
            fs::read_to_string(&p_trunc).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect();
        assert_eq!(lines.len(), 3);
        assert_eq!(lines[0]["covered_guards"], 1);
        assert_eq!(lines[1]["covered_guards"], 2);

        // 2. 完整末行缺换行：补写换行保留原记录，续写新帧不拼接损坏。
        let p_nonl = dir.join("nonl.jsonl");
        fs::write(&p_nonl, valid_row).unwrap();
        let sampler2 = DagCovTimeseriesSampler::start(p_nonl.clone(), Duration::from_secs(60), || DagCovLiveSnapshot {
            report: DagCoverageReport {
                covered_guards: 3,
                total_guards: 4,
                fraction: "3/4".into(),
                ratio: 0.75,
                percentage: 75.0,
                percentage_formatted: "75.00%".into(),
                covered_paths: 1,
                total_paths: 1,
                unique_guard_vectors: 3,
                rejected_observations: 0,
            },
            core_hours: 0.0,
            samples: 3,
        })
        .unwrap();
        sampler2.finish().unwrap();
        let lines2: Vec<serde_json::Value> =
            fs::read_to_string(&p_nonl).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect();
        assert_eq!(lines2.len(), 3);
        assert_eq!(lines2[0]["covered_guards"], 1);
        assert_eq!(lines2[1]["covered_guards"], 3);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn guard_arm_coverage_counts_active_arms_and_excludes_dead_subtrees() {
        let mut dead_child = DagGuardNode::child(2, 1, GuardArm::Then);
        dead_child.dead = true;
        let guards = vec![
            DagGuardNode::root(0),
            DagGuardNode::child(1, 0, GuardArm::Then),
            dead_child,
            DagGuardNode::child(3, 2, GuardArm::Else),
        ];
        // 可达非 dead 节点只有 coord 0 和 coord 1，共 4 条臂。
        let mut tracker = DagCoverageTracker::new([DagPathSpec::new("ARM", 7, guards)]).unwrap();
        let initial = tracker.report();
        assert_eq!(initial.covered_guard_arms(), 0);
        assert_eq!(initial.total_guard_arms(), 4);
        assert_eq!(initial.guard_arm_percentage_formatted(), "0.00%");

        // "0000" 仅激活 root=0（1 条臂）。
        assert_eq!(tracker.record_class(&DagClassKey::new("ARM", 7, "0000")), Some(1));
        assert_eq!(tracker.record_class(&DagClassKey::new("ARM", 7, "0000")), Some(0));
        assert_eq!(tracker.report().covered_guard_arms(), 1);
        assert_eq!(tracker.report().guard_arm_percentage_formatted(), "25.00%");

        // "1000" 激活 root=1 和 child=0（新增 2 条臂 -> 3/4）。
        assert_eq!(tracker.record_class(&DagClassKey::new("ARM", 7, "1000")), Some(2));
        assert_eq!(tracker.report().covered_guard_arms(), 3);
        assert_eq!(tracker.report().guard_arm_percentage_formatted(), "75.00%");

        // "1100" 激活 child=1（新增 1 条臂 -> 4/4 = 100.00%）。
        assert_eq!(tracker.record_class(&DagClassKey::new("ARM", 7, "1100")), Some(1));
        assert_eq!(tracker.report().covered_guard_arms(), 4);
        assert_eq!(tracker.report().guard_arm_percentage_formatted(), "100.00%");
    }
}
