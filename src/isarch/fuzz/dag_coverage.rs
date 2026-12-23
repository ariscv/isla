//! DAG Coverage（架构守卫类覆盖率）：
//! - 在 O(V + E) 迭代图遍历 / 树形 DP 内统计整个 DAG 的总 class guard 数（使用 `u128` 饱和算术防溢出）；
//! - 按 `(clause_id, path_signature, guard_vector)` 对单指令与多指令 payload 的每条 payload 指令严格去重并校验规范性；
//! - 输出分数覆盖率 (`<covered>/<total>`) 与安全百分比覆盖率（`total == 0` 时为 `0.0` / `"0.00%"`，禁止 `NaN`）。

use super::corpus::ClassIdentity;
use crate::isarch::resident::ResidentPath;
use isla_lib::{bitvector::BV, executor::RegionRecordOutcome};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// 守卫节点在父守卫下的条件分支臂。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GuardArm {
    Then,
    Else,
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

/// 单个架构守卫类的规范唯一键。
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

/// `u128` 的 JSON 序列化/反序列化适配器：`<= u64::MAX` 编码为 JSON 整数，更大值编码为十进制字符串，
/// 反序列化通过 `RawValue` 保留原始 JSON 文本按 `u128` 精确解析（不经过 `f64`），
/// 同时兼容任意宽度的裸 JSON 整数与十进制字符串。
mod u128_json {
    use serde::{de, Deserialize, Deserializer, Serializer};
    use serde_json::value::RawValue;

    pub fn serialize<S: Serializer>(value: &u128, serializer: S) -> Result<S::Ok, S::Error> {
        if let Ok(small) = u64::try_from(*value) {
            serializer.serialize_u64(small)
        } else {
            serializer.serialize_str(&value.to_string())
        }
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u128, D::Error> {
        let raw = Box::<RawValue>::deserialize(deserializer)?;
        let text = raw.get().trim();
        if text.starts_with('"') {
            let decoded: String = serde_json::from_str(text).map_err(de::Error::custom)?;
            decoded.parse::<u128>().map_err(de::Error::custom)
        } else {
            text.parse::<u128>().map_err(de::Error::custom)
        }
    }
}

/// DAG Coverage 只读快照报告。
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct DagCoverageReport {
    #[serde(with = "u128_json")]
    covered: u128,
    #[serde(with = "u128_json")]
    total: u128,
    fraction: String,
    percentage: f64,
    percentage_formatted: String,
    covered_paths: usize,
    total_paths: usize,
    #[serde(default)]
    covered_guard_arms: usize,
    #[serde(default)]
    total_guard_arms: usize,
    #[serde(default)]
    guard_arm_percentage: f64,
    #[serde(default)]
    guard_arm_percentage_formatted: String,
    rejected_observations: usize,
}

impl DagCoverageReport {
    pub fn covered(&self) -> u128 {
        self.covered
    }

    pub fn total(&self) -> u128 {
        self.total
    }

    pub fn fraction(&self) -> &str {
        &self.fraction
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

    pub fn rejected_observations(&self) -> usize {
        self.rejected_observations
    }

    pub fn covered_guard_arms(&self) -> usize {
        self.covered_guard_arms
    }

    pub fn total_guard_arms(&self) -> usize {
        self.total_guard_arms
    }

    pub fn guard_arm_percentage(&self) -> f64 {
        self.guard_arm_percentage
    }

    pub fn guard_arm_percentage_formatted(&self) -> &str {
        &self.guard_arm_percentage_formatted
    }

    pub fn to_json(&self) -> Value {
        serde_json::to_value(self).expect("DagCoverageReport 必须可序列化为 JSON")
    }
}

/// 单条路径预处理后的前序守卫树模型（严格 O(V + E) 构造与校验）。
#[derive(Clone, Debug)]
struct PathDagModel {
    /// 按规范 `guard_order`（与 `isla-lib` 完全一致）排列的父坐标与分支臂。
    /// 因前序遍历保证父节点必在子节点之前，对任意 `coord`，`parent_coord < coord`。
    parent_by_coord: Vec<Option<(usize, GuardArm)>>,
    dead_by_coord: Vec<bool>,
    reachable_by_coord: Vec<bool>,
    total_guard_arms: usize,
    total_classes: u128,
}

impl PathDagModel {
    fn build(spec: &DagPathSpec) -> Result<Self, String> {
        let n = spec.guards.len();
        if n == 0 {
            return Ok(Self {
                parent_by_coord: Vec::new(),
                dead_by_coord: Vec::new(),
                reachable_by_coord: Vec::new(),
                total_guard_arms: 0,
                total_classes: 1,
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
        let mut then_children: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut else_children: Vec<Vec<usize>> = vec![Vec::new(); n];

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
                    match arm {
                        GuardArm::Then => then_children[parent_idx].push(idx),
                        GuardArm::Else => else_children[parent_idx].push(idx),
                    }
                }
            }
        }

        // 3. 显式栈前序遍历：生成与 `guard_order` 完全一致的坐标映射并检测环/不可达节点。
        let mut parent_by_coord = Vec::with_capacity(n);
        let mut dead_by_coord = Vec::with_capacity(n);
        let mut visited = vec![false; n];
        // 栈元素：(node_idx, parent_coord_and_arm)
        let mut preorder_stack: Vec<(usize, Option<(usize, GuardArm)>)> = Vec::with_capacity(n);
        for &root_idx in roots.iter().rev() {
            preorder_stack.push((root_idx, None));
        }
        while let Some((idx, parent_coord)) = preorder_stack.pop() {
            if visited[idx] {
                return Err(format!(
                    "路径 ({}, {}) 的守卫图存在环或重复父边（record_id={}）",
                    spec.clause_id, spec.path_signature, spec.guards[idx].record_id
                ));
            }
            visited[idx] = true;
            let coord = parent_by_coord.len();
            parent_by_coord.push(parent_coord);
            dead_by_coord.push(spec.guards[idx].dead);
            // 逆序入栈，保证按原切片索引升序出栈访问子节点。
            for &(child_idx, arm) in all_children[idx].iter().rev() {
                preorder_stack.push((child_idx, Some((coord, arm))));
            }
        }
        if parent_by_coord.len() != n {
            return Err(format!(
                "路径 ({}, {}) 存在无法从根节点到达的守卫（可能存在环）",
                spec.clause_id, spec.path_signature
            ));
        }

        // 4. 显式栈后序树形 DP：O(V + E) 统计总 class guard 数（饱和 `u128` 防溢出）。
        //    对非 dead 节点 u：dp[u] = prod(dp[c] for live c in then(u)) + prod(dp[c] for live c in else(u))。
        //    dead 节点不产生分叉（贡献因子为 1，且其子树均不可激活）。
        let mut dp = vec![1u128; n];
        let mut postorder_stack: Vec<(usize, bool)> = Vec::with_capacity(n);
        for &root_idx in roots.iter().rev() {
            if !spec.guards[root_idx].dead {
                postorder_stack.push((root_idx, false));
            }
        }
        while let Some((idx, expanded)) = postorder_stack.pop() {
            if expanded {
                let then_prod = then_children[idx]
                    .iter()
                    .filter(|&&c| !spec.guards[c].dead)
                    .fold(1u128, |acc, &c| acc.saturating_mul(dp[c]));
                let else_prod = else_children[idx]
                    .iter()
                    .filter(|&&c| !spec.guards[c].dead)
                    .fold(1u128, |acc, &c| acc.saturating_mul(dp[c]));
                dp[idx] = then_prod.saturating_add(else_prod);
            } else {
                postorder_stack.push((idx, true));
                for &c in else_children[idx].iter().rev() {
                    if !spec.guards[c].dead {
                        postorder_stack.push((c, false));
                    }
                }
                for &c in then_children[idx].iter().rev() {
                    if !spec.guards[c].dead {
                        postorder_stack.push((c, false));
                    }
                }
            }
        }

        let total_classes =
            roots.iter().filter(|&&r| !spec.guards[r].dead).fold(1u128, |acc, &r| acc.saturating_mul(dp[r]));

        let mut reachable_by_coord = Vec::with_capacity(n);
        let mut total_guard_arms = 0usize;
        for coord in 0..n {
            let parent_reachable = match parent_by_coord[coord] {
                None => true,
                Some((parent_coord, _)) => reachable_by_coord[parent_coord],
            };
            let reachable = parent_reachable && !dead_by_coord[coord];
            reachable_by_coord.push(reachable);
            if reachable {
                total_guard_arms += 2;
            }
        }
        Ok(Self { parent_by_coord, dead_by_coord, reachable_by_coord, total_guard_arms, total_classes })
    }

    /// 校验 `guard_vector` 是否符合路径守卫树规范，并可选地记录命中的激活 guard 臂（bit 0=false/'0', bit 1=true/'1'）。
    /// - 长度等于守卫数，字符仅含 `'0'`/`'1'`；
    /// - 非激活节点（祖先未走向其所在臂）与 `dead` 节点的位必须为 `'0'`。
    fn validate_and_collect_arms(&self, guard_vector: &str, mut arms_out: Option<&mut Vec<u8>>) -> Option<usize> {
        let n = self.parent_by_coord.len();
        if guard_vector.len() != n {
            return None;
        }
        let bytes = guard_vector.as_bytes();
        let mut active_nodes = vec![false; n];
        let mut values = vec![false; n];
        let mut pending = if arms_out.is_some() { Vec::new() } else { Vec::new() };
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
            if self.dead_by_coord[coord] || !parent_active {
                if val {
                    return None;
                }
                active_nodes[coord] = false;
                values[coord] = false;
            } else {
                active_nodes[coord] = true;
                values[coord] = val;
                if arms_out.is_some() && self.reachable_by_coord[coord] {
                    pending.push((coord, if val { 2u8 } else { 1u8 }));
                }
            }
        }
        let mut newly_hit = 0usize;
        if let Some(arms) = arms_out.as_deref_mut() {
            for (coord, bit) in pending {
                if arms[coord] & bit == 0 {
                    arms[coord] |= bit;
                    newly_hit += 1;
                }
            }
        }
        Some(newly_hit)
    }

    #[cfg(test)]
    fn is_valid_guard_vector(&self, guard_vector: &str) -> bool {
        self.validate_and_collect_arms(guard_vector, None).is_some()
    }
}

/// DAG Coverage 追踪器：封装只读 DAG 拓扑模型与去重覆盖集合。
#[derive(Clone, Debug, Default)]
pub struct DagCoverageTracker {
    paths: BTreeMap<(String, u64), PathDagModel>,
    total_classes: u128,
    total_guard_arms: usize,
    covered_guard_arms: BTreeMap<(String, u64), Vec<u8>>,
    covered_guard_arms_count: usize,
    covered: BTreeSet<DagClassKey>,
    covered_paths: BTreeSet<(String, u64)>,
    rejected_observations: usize,
}

impl DagCoverageTracker {
    /// 从抽象路径规格集合构造追踪器。拒绝重复 `(clause_id, path_signature)` 与非法守卫图。
    pub fn new(specs: impl IntoIterator<Item = DagPathSpec>) -> Result<Self, String> {
        let mut paths = BTreeMap::new();
        let mut total_classes = 0u128;
        let mut total_guard_arms = 0usize;
        let mut covered_guard_arms = BTreeMap::new();
        for spec in specs {
            let key = (spec.clause_id.clone(), spec.path_signature);
            if paths.contains_key(&key) {
                return Err(format!("DAG 中存在重复的路径键 ({}, {})", key.0, key.1));
            }
            let model = PathDagModel::build(&spec)?;
            total_classes = total_classes.saturating_add(model.total_classes);
            total_guard_arms += model.total_guard_arms;
            covered_guard_arms.insert(key.clone(), vec![0u8; model.parent_by_coord.len()]);
            paths.insert(key, model);
        }
        Ok(Self {
            paths,
            total_classes,
            total_guard_arms,
            covered_guard_arms,
            covered_guard_arms_count: 0,
            covered: BTreeSet::new(),
            covered_paths: BTreeSet::new(),
            rejected_observations: 0,
        })
    }

    /// 从生产 `ResidentPath` 列表构造追踪器。
    pub fn from_resident_paths<B: BV>(resident_paths: &[ResidentPath<B>]) -> Result<Self, String> {
        Self::new(resident_paths.iter().map(DagPathSpec::from_resident_path))
    }

    /// 整个 DAG 的总 class guard 数。
    pub fn total_classes(&self) -> u128 {
        self.total_classes
    }

    /// 已去重点亮的合法 class guard 数。
    pub fn covered_classes(&self) -> u128 {
        self.covered.len() as u128
    }

    /// 查询单条路径的总 class guard 数。
    pub fn path_total_classes(&self, clause_id: &str, path_signature: u64) -> Option<u128> {
        self.paths.get(&(clause_id.to_owned(), path_signature)).map(|model| model.total_classes)
    }

    /// 点亮单个架构守卫类。
    /// - 合法且首次命中：返回 `true`；
    /// - 合法但已命中（去重）：返回 `false`；
    /// - 不在 DAG 范围内或 `guard_vector` 非规范：拒绝并递增 `rejected_observations`，返回 `false`。
    pub fn record_class(&mut self, class: &DagClassKey) -> bool {
        let path_key = (class.clause_id.clone(), class.path_signature);
        let Some(model) = self.paths.get(&path_key) else {
            self.rejected_observations += 1;
            return false;
        };
        let arms = self.covered_guard_arms.get_mut(&path_key).expect("路径臂位图必须已初始化");
        let Some(new_arms) = model.validate_and_collect_arms(&class.guard_vector, Some(arms)) else {
            self.rejected_observations += 1;
            return false;
        };
        self.covered_guard_arms_count += new_arms;
        let newly_covered = self.covered.insert(class.clone());
        if newly_covered {
            self.covered_paths.insert(path_key);
        }
        newly_covered
    }

    /// 点亮一个测试用例的所有 payload 指令对应的 class（单指令传 1 项，多指令传全部 payload 指令）。
    /// 返回本次新点亮的 class 数量；非法项被拒绝而不影响其余合法 payload 指令。
    pub fn record_testcase(&mut self, payload_classes: &[DagClassKey]) -> usize {
        let mut newly_covered = 0usize;
        for class in payload_classes {
            if self.record_class(class) {
                newly_covered += 1;
            }
        }
        newly_covered
    }

    /// 生成当前覆盖率只读报告快照。
    pub fn report(&self) -> DagCoverageReport {
        let covered = self.covered_classes();
        let total = self.total_classes;
        let percentage = if total == 0 {
            0.0
        } else if covered >= total {
            100.0
        } else {
            ((covered as f64) * 100.0 / (total as f64)).clamp(0.0, 100.0)
        };
        let covered_guard_arms = self.covered_guard_arms_count;
        let total_guard_arms = self.total_guard_arms;
        let guard_arm_percentage = if total_guard_arms == 0 {
            0.0
        } else if covered_guard_arms >= total_guard_arms {
            100.0
        } else {
            ((covered_guard_arms as f64) * 100.0 / (total_guard_arms as f64)).clamp(0.0, 100.0)
        };
        DagCoverageReport {
            covered,
            total,
            fraction: format!("{covered}/{total}"),
            percentage,
            percentage_formatted: format!("{percentage:.2}%"),
            covered_paths: self.covered_paths.len(),
            total_paths: self.paths.len(),
            covered_guard_arms,
            total_guard_arms,
            guard_arm_percentage,
            guard_arm_percentage_formatted: format!("{guard_arm_percentage:.2}%"),
            rejected_observations: self.rejected_observations,
        }
    }

    /// 导出结构化 JSON 摘要。
    pub fn to_json(&self) -> Value {
        self.report().to_json()
    }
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
        // 子节点在输入中位于父节点之前：验证 PathDagModel 与 MergeHistory 的规范守卫顺序一致。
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
        assert_eq!(model.total_classes, 4);
        // root=0 激活 else (coord 1)，禁用 then (coord 2) => "010" 合法，"001" 非法。
        assert!(model.is_valid_guard_vector("010"));
        assert!(!model.is_valid_guard_vector("001"));
        // root=1 激活 then (coord 2)，禁用 else (coord 1) => "101" 合法，"110" 非法。
        assert!(model.is_valid_guard_vector("101"));
        assert!(!model.is_valid_guard_vector("110"));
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
        assert!(tracker.record_class(&DagClassKey::new("ARM", 7, "0000")));
        assert!(!tracker.record_class(&DagClassKey::new("ARM", 7, "0000")));
        assert_eq!(tracker.report().covered_guard_arms(), 1);
        assert_eq!(tracker.report().guard_arm_percentage_formatted(), "25.00%");

        // "1000" 激活 root=1 和 child=0（新增 2 条臂 -> 3/4）。
        assert!(tracker.record_class(&DagClassKey::new("ARM", 7, "1000")));
        assert_eq!(tracker.report().covered_guard_arms(), 3);
        assert_eq!(tracker.report().guard_arm_percentage_formatted(), "75.00%");

        // "1100" 激活 child=1（新增 1 条臂 -> 4/4 = 100.00%）。
        assert!(tracker.record_class(&DagClassKey::new("ARM", 7, "1100")));
        assert_eq!(tracker.report().covered_guard_arms(), 4);
        assert_eq!(tracker.report().guard_arm_percentage_formatted(), "100.00%");
    }
}
