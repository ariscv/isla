//! 全量已求解 Sail 语义路径 DAG 主动跳转调度（`75% Near / 25% Far`）与兼容阴影继承。
use super::{corpus::ClassIdentity, options::TargetScope};
use crate::isarch::{isa::Isa, resident::ResidentPath};
use isla_lib::{
    bitvector::BV,
    executor::samples::{Sample, ShadowSpec, Terminal},
};
use rand::RngCore;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    str::FromStr,
};

/// 主动语义路径跳转模式。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PathJumpMode {
    /// 关闭：保持与旧版无主动路径跳转一致的行为。
    Off,
    /// 解锁全部已求解 `ResidentPath`，按 `75% Near / 25% Far` 在语义路径 DAG 上主动变异并动态接纳新类。
    Near75Far25,
    /// `75% Near / 25% Far` + FineGrainedFuzz (DATE'26) Sail-DAG 稀有度/未探索邻域加权 + HScheduler (C&S'25) 历史节流（默认）。
    #[default]
    Near75Far25Guided,
}

impl PathJumpMode {
    pub fn is_enabled(self) -> bool {
        !matches!(self, Self::Off)
    }

    pub fn is_dag_guided(self) -> bool {
        matches!(self, Self::Near75Far25Guided)
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Near75Far25 => "near75_far25",
            Self::Near75Far25Guided => "near75_far25_guided",
        }
    }
}

impl FromStr for PathJumpMode {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "off" => Ok(Self::Off),
            "near75_far25" => Ok(Self::Near75Far25),
            "near75_far25_guided" | "guided" => Ok(Self::Near75Far25Guided),
            other => {
                Err(format!("--fuzz-path-jump-mode 必须为 off、near75_far25 或 near75_far25_guided，收到 {other:?}"))
            }
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct DagPathMeta {
    pub(super) path_index: usize,
    pub(super) clause_id: String,
    pub(super) signature: u64,
    pub(super) num_guards: usize,
    pub(super) is_normal_terminal: bool,
    pub(super) executable: bool,
    pub(super) family: String,
}

/// 从子句标识提取结构相近前缀（仅作跨子句邻近度决胜，不硬编码具体指令语义）。
fn clause_family(clause_id: &str) -> String {
    let stripped = clause_id.strip_prefix('z').unwrap_or(clause_id);
    if let Some((head, _)) = stripped.split_once('_') {
        head.to_owned()
    } else if stripped.len() > 2 && stripped.ends_with('W') {
        stripped[..stripped.len() - 1].to_owned()
    } else {
        stripped.to_owned()
    }
}

pub(super) struct DagCatalog {
    pub(super) paths: Vec<DagPathMeta>,
    pub(super) by_key: BTreeMap<(String, u64), usize>,
    pub(super) by_clause: BTreeMap<String, Vec<usize>>,
    pub(super) executable_indices: Vec<usize>,
}

impl DagCatalog {
    pub fn from_paths<B: BV>(paths: &[ResidentPath<B>]) -> Self {
        Self::from_paths_with_scope(paths, &TargetScope::default())
    }

    /// 构造带目标范围过滤的 DAG 目录：
    /// - `paths` / `by_key` 与全量已加载 `ResidentPath` 切片保持严格 1:1 下标映射；
    /// - `by_clause` 与 `executable_indices` 仅收录 `target_scope` 内的可执行路径，
    ///   保证 `plan_near_jump` / `plan_far_jump` 绝不会跳转到辅助上下文路径。
    pub fn from_paths_with_scope<B: BV>(paths: &[ResidentPath<B>], target_scope: &TargetScope) -> Self {
        let mut metas = Vec::with_capacity(paths.len());
        let mut by_key = BTreeMap::new();
        let mut by_clause: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut executable_indices = Vec::new();
        for (idx, p) in paths.iter().enumerate() {
            let in_scope = target_scope.matches_clause(&p.clause_id);
            let executable = in_scope && !matches!(p.path.terminal, Terminal::ExecutionError { .. });
            let is_normal_terminal = matches!(p.path.terminal, Terminal::Normal);
            let meta = DagPathMeta {
                path_index: idx,
                clause_id: p.clause_id.clone(),
                signature: p.signature,
                num_guards: p.records.len(),
                is_normal_terminal,
                executable,
                family: clause_family(&p.clause_id),
            };
            by_key.insert((p.clause_id.clone(), p.signature), idx);
            if executable {
                by_clause.entry(p.clause_id.clone()).or_default().push(idx);
                executable_indices.push(idx);
            }
            metas.push(meta);
        }
        Self { paths: metas, by_key, by_clause, executable_indices }
    }

    pub fn path_index(&self, clause_id: &str, signature: u64) -> Option<usize> {
        self.by_key.get(&(clause_id.to_owned(), signature)).copied()
    }

    pub fn has_unexhausted_paths(&self, path_exhausted: &[bool]) -> bool {
        self.executable_indices.iter().any(|&idx| !path_exhausted[idx])
    }

    /// 构造 `75% Near` 语义路径跳转优先级队列：
    /// 1. 在当前 `ResidentPath` 上翻转 1–2 个守卫以合成未访问新 `guard_vector`；
    /// 2. 跳转至同一 `clause_id` 中结构最接近的兄弟 `ResidentPath`（优先未命中路径）；
    /// 3. 重访当前 `ResidentPath` 上已发现的 1–2 守卫邻近类并做软父态继承变异；
    /// 4. 若当前子句无兄弟路径或全部耗尽，跳转至同族/结构最接近的未耗尽 `ResidentPath`。
    pub fn plan_near_jump(
        &self,
        parent: &ClassIdentity,
        path_hits: &[usize],
        path_exhausted: &[bool],
        unvisited_near_exhausted: &BTreeSet<(usize, String)>,
        all_near_exhausted: &BTreeSet<(usize, String)>,
        rng: &mut impl RngCore,
    ) -> Vec<PathJumpStep> {
        let mut plan = Vec::with_capacity(6);
        let parent_pidx = self.path_index(&parent.clause_id, parent.path_signature);
        let fallback_family = clause_family(&parent.clause_id);
        let (parent_guards, parent_normal, parent_family) = parent_pidx
            .map(|idx| {
                let m = &self.paths[idx];
                (m.num_guards, m.is_normal_terminal, m.family.as_str())
            })
            .unwrap_or((parent.guard_vector.len(), true, fallback_family.as_str()));

        // 高守卫合并路径（> 24）放宽至全守卫上限以触发 gv != reference 短路，允许耦合守卫联合跃迁。
        let near_max_dist = if parent_guards > 24 { parent_guards } else { 2 };

        // 1. 同 ResidentPath 上翻转守卫发现全新 guard_vector。
        if let Some(pidx) = parent_pidx {
            if self.paths[pidx].executable
                && parent_guards >= 1
                && !path_exhausted[pidx]
                && !unvisited_near_exhausted.contains(&(pidx, parent.guard_vector.clone()))
            {
                plan.push(PathJumpStep::SamePathGuardFlip {
                    path_index: pidx,
                    min_dist: 1,
                    max_dist: near_max_dist,
                    only_unvisited: true,
                    kind: "same_path_guard_flip_1_2_new",
                });
            }
        }

        // 2. 同一 clause_id 内结构最接近的未访问兄弟 ResidentPath。
        let mut best_visited_sibling: Option<(bool, usize, usize, u64, usize)> = None;
        if let Some(siblings) = self.by_clause.get(&parent.clause_id) {
            let mut unvisited_siblings: Top2<(bool, usize, u64, usize)> = Top2::new();
            for &idx in siblings {
                if Some(idx) == parent_pidx || path_exhausted[idx] {
                    continue;
                }
                let m = &self.paths[idx];
                if path_hits[idx] == 0 {
                    unvisited_siblings.push((
                        m.is_normal_terminal != parent_normal,
                        m.num_guards.abs_diff(parent_guards),
                        rng.next_u64(),
                        idx,
                    ));
                } else {
                    update_min(
                        &mut best_visited_sibling,
                        (
                            m.is_normal_terminal != parent_normal,
                            m.num_guards.abs_diff(parent_guards),
                            path_hits[idx],
                            rng.next_u64(),
                            idx,
                        ),
                    );
                }
            }
            for (_, _, _, idx) in unvisited_siblings.into_iter() {
                plan.push(PathJumpStep::CrossResidentPath { path_index: idx, kind: "same_clause_near_sibling_path" });
            }
        }

        // 3. 同指令族（family）尚未访问的邻近 ResidentPath。
        let mut best_visited_cross: Option<(bool, bool, usize, usize, u64, usize)> = None;
        let mut best_unvisited_same_family: Option<(bool, usize, u64, usize)> = None;
        let mut best_unvisited_other_family: Option<(bool, usize, u64, usize)> = None;
        for &idx in &self.executable_indices {
            if self.paths[idx].clause_id == parent.clause_id || path_exhausted[idx] {
                continue;
            }
            let m = &self.paths[idx];
            if path_hits[idx] == 0 {
                let entry =
                    (m.is_normal_terminal != parent_normal, m.num_guards.abs_diff(parent_guards), rng.next_u64(), idx);
                if m.family == parent_family {
                    update_min(&mut best_unvisited_same_family, entry);
                } else {
                    update_min(&mut best_unvisited_other_family, entry);
                }
            } else {
                update_min(
                    &mut best_visited_cross,
                    (
                        m.family != parent_family,
                        m.is_normal_terminal != parent_normal,
                        m.num_guards.abs_diff(parent_guards),
                        path_hits[idx],
                        rng.next_u64(),
                        idx,
                    ),
                );
            }
        }
        if let Some((_, _, _, idx)) = best_unvisited_same_family {
            plan.push(PathJumpStep::CrossResidentPath { path_index: idx, kind: "related_family_unvisited_near_path" });
        }

        // 4. 当前 ResidentPath 上已发现的 1..=2 邻近守卫类重访，以及同子句已访问兄弟路径轮转。
        let sibling_before_flip = rng.next_u64() & 1 == 0;
        if sibling_before_flip {
            if let Some((_, _, _, _, idx)) = best_visited_sibling {
                plan.push(PathJumpStep::CrossResidentPath { path_index: idx, kind: "same_clause_near_sibling_path" });
            }
        }
        if let Some(pidx) = parent_pidx {
            if self.paths[pidx].executable
                && parent_guards >= 1
                && !path_exhausted[pidx]
                && !all_near_exhausted.contains(&(pidx, parent.guard_vector.clone()))
            {
                plan.push(PathJumpStep::SamePathGuardFlip {
                    path_index: pidx,
                    min_dist: 1,
                    max_dist: near_max_dist,
                    only_unvisited: false,
                    kind: "same_path_guard_flip_1_2",
                });
            }
        }
        if !sibling_before_flip {
            if let Some((_, _, _, _, idx)) = best_visited_sibling {
                plan.push(PathJumpStep::CrossResidentPath { path_index: idx, kind: "same_clause_near_sibling_path" });
            }
        }

        // 5. 若当前子句无邻近分支，回退到其他未访问或低命中邻近路径。
        if let Some((_, _, _, idx)) = best_unvisited_other_family {
            plan.push(PathJumpStep::CrossResidentPath { path_index: idx, kind: "related_clause_near_path" });
        }
        if let Some((_, _, _, _, _, idx)) = best_visited_cross {
            plan.push(PathJumpStep::CrossResidentPath { path_index: idx, kind: "related_clause_near_path" });
        }

        plan
    }

    /// 构造 `25% Far` 语义路径跳转优先级队列：
    /// 1. 同一 `clause_id` 内尚未访问的远端 `ResidentPath`（优先异型终态如 retire<->trap、大守卫差）；
    /// 2. 富守卫合并路径上尚未访问的 `>= 3` 守卫远端翻转；
    /// 3. 全量已求解 `paths` 中尚未访问的跨子句远端 `ResidentPath`（解锁零初始种子的数百条路径）；
    /// 4. 低命中已访问远端兄弟路径 / `>= 3` 守卫子树 / 跨子句低命中路径（继承父本架构态与兼容阴影）。
    pub fn plan_far_jump(
        &self,
        parent: &ClassIdentity,
        path_hits: &[usize],
        path_exhausted: &[bool],
        all_far_exhausted: &BTreeSet<(usize, String)>,
        rng: &mut impl RngCore,
    ) -> Vec<PathJumpStep> {
        let mut plan = Vec::with_capacity(8);
        let parent_pidx = self.path_index(&parent.clause_id, parent.path_signature);
        let (parent_guards, parent_normal) = parent_pidx
            .map(|idx| (self.paths[idx].num_guards, self.paths[idx].is_normal_terminal))
            .unwrap_or((parent.guard_vector.len(), true));

        let far_guard_flip = parent_pidx.filter(|&pidx| {
            self.paths[pidx].executable
                && parent_guards >= 3
                && !path_exhausted[pidx]
                && !all_far_exhausted.contains(&(pidx, parent.guard_vector.clone()))
        });

        let mut unvisited_same_clause: Top2<(bool, usize, u64, usize)> = Top2::new();
        let mut best_visited_same_clause: Option<(usize, bool, usize, u64, usize)> = None;
        for &idx in self.by_clause.get(&parent.clause_id).into_iter().flatten() {
            if Some(idx) == parent_pidx || path_exhausted[idx] {
                continue;
            }
            let m = &self.paths[idx];
            if path_hits[idx] == 0 {
                unvisited_same_clause.push((
                    m.is_normal_terminal == parent_normal,
                    usize::MAX - m.num_guards.abs_diff(parent_guards),
                    rng.next_u64(),
                    idx,
                ));
            } else {
                update_min(
                    &mut best_visited_same_clause,
                    (
                        path_hits[idx],
                        m.is_normal_terminal == parent_normal,
                        usize::MAX - m.num_guards.abs_diff(parent_guards),
                        rng.next_u64(),
                        idx,
                    ),
                );
            }
        }

        // 1. 同子句尚未访问的远端 ResidentPath。
        for (_, _, _, idx) in unvisited_same_clause.into_iter() {
            plan.push(PathJumpStep::CrossResidentPath { path_index: idx, kind: "same_clause_unvisited_far_path" });
        }

        // 2. 同路径尚未访问的 >= 3 守卫远端翻转。
        if let Some(pidx) = far_guard_flip {
            plan.push(PathJumpStep::SamePathGuardFlip {
                path_index: pidx,
                min_dist: 3,
                max_dist: parent_guards,
                only_unvisited: true,
                kind: "same_path_guard_flip_ge3_new",
            });
        }

        // 3. 全量 DAG 中尚未访问的跨子句远端 ResidentPath（均匀铺开各子句，优先适中复杂度路径避免单条重路径垄断）。
        let mut unvisited_cross: Top2<(usize, u64, usize)> = Top2::new();
        let mut best_visited_cross: Option<(usize, usize, u64, usize)> = None;
        for &idx in &self.executable_indices {
            if self.paths[idx].clause_id == parent.clause_id || path_exhausted[idx] {
                continue;
            }
            let m = &self.paths[idx];
            let heavy_bucket = usize::from(m.num_guards > 128);
            if path_hits[idx] == 0 {
                unvisited_cross.push((heavy_bucket, rng.next_u64(), idx));
            } else {
                update_min(&mut best_visited_cross, (path_hits[idx], heavy_bucket, rng.next_u64(), idx));
            }
        }
        for (_, _, idx) in unvisited_cross.into_iter() {
            plan.push(PathJumpStep::CrossResidentPath { path_index: idx, kind: "cross_clause_unvisited_far_path" });
        }

        // 4. 已访问的远端路径与 >= 3 守卫子树轮转（按最低命中优先）。
        let cross_turn = rng.next_u64() % 3 == 0;
        if !cross_turn {
            if let Some((_, _, _, _, idx)) = best_visited_same_clause {
                plan.push(PathJumpStep::CrossResidentPath { path_index: idx, kind: "same_clause_far_path" });
            }
        }
        if let Some(pidx) = far_guard_flip {
            plan.push(PathJumpStep::SamePathGuardFlip {
                path_index: pidx,
                min_dist: 3,
                max_dist: parent_guards,
                only_unvisited: false,
                kind: "same_path_guard_flip_ge3",
            });
        }
        if let Some((_, _, _, idx)) = best_visited_cross {
            plan.push(PathJumpStep::CrossResidentPath { path_index: idx, kind: "cross_clause_far_path" });
        }
        if cross_turn {
            if let Some((_, _, _, _, idx)) = best_visited_same_clause {
                plan.push(PathJumpStep::CrossResidentPath { path_index: idx, kind: "same_clause_far_path" });
            }
        }

        plan
    }
}

#[inline]
fn update_min<T: Ord>(slot: &mut Option<T>, cand: T) {
    if slot.as_ref().is_none_or(|cur| cand < *cur) {
        *slot = Some(cand);
    }
}

struct Top2<T> {
    first: Option<T>,
    second: Option<T>,
}

impl<T: Ord> Top2<T> {
    fn new() -> Self {
        Self { first: None, second: None }
    }

    #[inline]
    fn push(&mut self, cand: T) {
        match &self.first {
            None => self.first = Some(cand),
            Some(first) if cand < *first => {
                self.second = self.first.replace(cand);
            }
            Some(_) => update_min(&mut self.second, cand),
        }
    }

    fn into_iter(self) -> impl Iterator<Item = T> {
        self.first.into_iter().chain(self.second)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PathJumpStep {
    SamePathGuardFlip { path_index: usize, min_dist: usize, max_dist: usize, only_unvisited: bool, kind: &'static str },
    CrossResidentPath { path_index: usize, kind: &'static str },
}

impl PathJumpStep {
    pub fn path_index(&self) -> usize {
        match *self {
            Self::SamePathGuardFlip { path_index, .. } | Self::CrossResidentPath { path_index, .. } => path_index,
        }
    }

    pub fn kind(&self) -> &'static str {
        match *self {
            Self::SamePathGuardFlip { kind, .. } | Self::CrossResidentPath { kind, .. } => kind,
        }
    }
}

/// 在跨路径跳转后，将父样本已演化的 `ShadowSpec`（前导序列化屏障 + 投机冲刷死路径指令列）
/// 适配并继承到新语义路径子样本上，并用 `isa.generate_case` 校验 100% 可重放。
pub fn inherit_compatible_shadow(parent: &Sample, child: &mut Sample, isa: Option<&dyn Isa>) -> bool {
    if child.shadow.as_ref().is_some_and(|s| s.is_chained()) {
        child.shadow = None;
    }
    if child.shadow.is_some() || parent.shadow.as_ref().is_some_and(|s| s.is_chained()) {
        return false;
    }
    let Some(prev) = parent.shadow.as_ref() else {
        return false;
    };

    let filter_seq = |seq: &[Vec<u8>]| -> Vec<Vec<u8>> {
        let Some(isa) = isa else { return seq.to_vec() };
        seq.iter().filter(|insn| isa.shadow_encoding_allowed(child, insn)).cloned().collect()
    };
    let mut prelude = prev.prelude.clone();
    if let Some(isa) = isa {
        let candidates = isa.serialization_prelude_candidates(child);
        prelude.retain(|insn| candidates.contains(insn));
    }

    let (fallthrough, untaken_target) = if isa.is_none() {
        (filter_seq(&prev.fallthrough), filter_seq(&prev.untaken_target))
    } else if let super::campaign::ShadowSlots::FlushSlots(slots) = super::campaign::ShadowSlots::inspect(child, isa) {
        let (want_ft, want_ut) = (slots.fallthrough, slots.untaken_target);
        let prev_ft = filter_seq(&prev.fallthrough);
        let prev_ut = filter_seq(&prev.untaken_target);
        let ft = if want_ft {
            if !prev_ft.is_empty() {
                prev_ft.clone()
            } else {
                prev_ut.clone()
            }
        } else {
            Vec::new()
        };
        let ut = if want_ut {
            if !prev_ut.is_empty() {
                prev_ut
            } else {
                prev_ft
            }
        } else {
            Vec::new()
        };
        (ft, ut)
    } else {
        (Vec::new(), Vec::new())
    };

    if prelude.is_empty() && fallthrough.is_empty() && untaken_target.is_empty() {
        return false;
    }

    // 跨路径过滤和槽位迁移会丢失原节点的可验证依赖编号；绝不沿用 linear/diamond 等失真的标签。
    child.shadow = Some(ShadowSpec {
        topology: "unverified_inherited".to_owned(),
        prelude,
        fallthrough,
        untaken_target,
        ..Default::default()
    });
    if let Some(isa) = isa {
        if isa.generate_case(child).is_err() {
            child.shadow = None;
            return false;
        }
    }
    true
}

/// 回放需要完整的执行结局和后态。校验通过后再同步提交输入与两档判定。
pub(super) fn inherit_judged_shadow(
    parent: &Sample,
    input: &mut Sample,
    judged: &mut Option<Value>,
    certificate: &mut Option<Value>,
    isa: Option<&dyn Isa>,
) -> bool {
    if parent.shadow.as_ref().is_some_and(|spec| spec.is_chained()) {
        if input.shadow.as_ref().is_some_and(|spec| spec.is_chained()) {
            input.shadow = None;
        }
        for row in [judged, certificate].into_iter().flatten() {
            if row["sample"]["shadow"]["chained_suffix"].as_array().is_some_and(|bytes| !bytes.is_empty()) {
                row["sample"].as_object_mut().unwrap().remove("shadow");
            }
        }
        return false;
    }
    let row = certificate.as_ref().or(judged.as_ref()).expect("路径变异必须已判定");
    let mut child: Sample = serde_json::from_value(row["sample"].clone()).unwrap();
    if !inherit_compatible_shadow(parent, &mut child, isa) {
        return false;
    }
    input.shadow = child.shadow;
    for row in [judged, certificate].into_iter().flatten() {
        row["sample"]["shadow"] = serde_json::to_value(&input.shadow).unwrap();
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isarch::fuzz::TargetScope;
    use crate::isarch::resident::ResidentPath;
    use isla_lib::{
        bitvector::b64::B64,
        executor::{
            samples::{SamplePath, Terminal},
            RegionMergeRecord, RegionRecordOutcome,
        },
        ir::{regions::RegionPoint, Name, Val},
        smt::{checkpoint, Config, Context, Solver},
        source_loc::SourceLoc,
    };
    use std::{
        collections::{BTreeMap, HashSet},
        sync::Arc,
    };

    fn make_path(clause_id: &str, signature: u64, terminal: Terminal, num_guards: usize) -> ResidentPath<B64> {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let records: Vec<RegionMergeRecord<B64>> = (0..num_guards)
            .map(|i| {
                let cond = solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, SourceLoc::unknown());
                RegionMergeRecord {
                    record_id: i,
                    parent_record: None,
                    arm: "root",
                    function: Name::from_u32(0),
                    branch_pc: i,
                    join: RegionPoint::Instruction(i + 1),
                    condition: cond,
                    source_loc: SourceLoc::unknown(),
                    depth: 0,
                    outcome: RegionRecordOutcome::Merged,
                    value_symbols: Arc::new(HashSet::new()),
                    input_symbols: Arc::new(HashSet::new()),
                    single_arm_reads: Arc::from([]),
                    memory_reads: Arc::from([]),
                }
            })
            .collect();
        ResidentPath {
            coverage: Default::default(),
            clause_id: clause_id.into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal,
                pre: BTreeMap::new(),
                post: BTreeMap::new(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
            },
            signature,
            records: records.into(),
            pure_definitions: Vec::new(),
        }
    }

    #[test]
    fn dag_catalog_plan_near_and_far_priorities_and_128_129_guard_boundary() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        // 使用真实 DagCatalog::from_paths_with_scope 构造目录（不手工复制 family_of）。
        let paths = vec![
            // 0: 父路径 zLOAD Normal (sig=101, 4 guards)
            make_path("zLOAD", 101, Terminal::Normal, 4),
            // 1: 同子句异终态近邻兄弟 zLOAD SailException (sig=102, 5 guards -> |5-4|=1，异终态在同子句远跳中应击败守卫差更大的 Normal)
            make_path("zLOAD", 102, Terminal::SailException { throw_location: "trap:1".into() }, 5),
            // 2: 同子句同终态远邻兄弟 zLOAD Normal (sig=103, 12 guards -> |12-4|=8)
            make_path("zLOAD", 103, Terminal::Normal, 12),
            // 3: 同子句同终态中邻兄弟 zLOAD Normal (sig=104, 6 guards -> |6-4|=2)
            make_path("zLOAD", 104, Terminal::Normal, 6),
            // 4: 同家族 zLOADW Normal (sig=200, 4 guards) — 验证末尾 W 家族归一
            make_path("zLOADW", 200, Terminal::Normal, 4),
            // 5: 异家族重路径 zMUL Normal (sig=300, 129 guards -> heavy > 128)
            make_path("zMUL", 300, Terminal::Normal, 129),
            // 6: 异家族轻路径 zDIV Normal (sig=301, 128 guards -> light <= 128)
            make_path("zDIV", 301, Terminal::Normal, 128),
        ];
        let catalog = DagCatalog::from_paths_with_scope(&paths, &TargetScope::default());
        assert_eq!(catalog.paths[0].family, "LOAD");
        assert_eq!(catalog.paths[4].family, "LOAD", "末尾 W 必须归入同一家族 LOAD");
        assert_eq!(catalog.paths[5].num_guards, 129);
        assert_eq!(catalog.paths[6].num_guards, 128);

        let parent = ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "zLOAD".into(),
            path_signature: 101,
            guard_vector: "0000".into(),
        };
        let path_hits = vec![1, 0, 0, 0, 0, 0, 0];
        let mut path_exhausted = vec![false; paths.len()];
        let empty = BTreeSet::new();
        let mut rng = crate::isarch::fuzz::random_stream(42, "path-jump-unit", 0);

        // Near jump:
        // Tier 1: 同路径翻守卫 (idx=0)
        // Tier 2 (Top2): 同子句未访问兄弟优先同终态 (Normal) 且按守卫差升序 ->
        //                idx=3 (Normal, |6-4|=2) 排在 idx=2 (Normal, |12-4|=8) 之前，两者均在计划中并优于异终态 idx=1。
        let near = catalog.plan_near_jump(&parent, &path_hits, &path_exhausted, &empty, &empty, &mut rng);
        assert!(matches!(near[0], PathJumpStep::SamePathGuardFlip { path_index: 0, only_unvisited: true, .. }));
        assert!(
            matches!(near[1], PathJumpStep::CrossResidentPath { path_index: 3, .. }),
            "近跳同子句兄弟 Top1 应为同终态且守卫差更小的 idx=3，实际：{near:?}"
        );
        assert!(
            matches!(near[2], PathJumpStep::CrossResidentPath { path_index: 2, .. }),
            "近跳同子句兄弟 Top2 应包含同终态次近兄弟 idx=2，实际：{near:?}"
        );

        // Far jump:
        // Tier 1 (Top2): 同子句未访问远端路径 — 异终态 SailException (idx=1, 守卫差仅 1) 必须严格击败
        //                同终态但守卫差更大的 Normal (idx=2, 守卫差 8) 与 (idx=3, 守卫差 2)！
        //                且 Top2 为守卫差更大的同终态 idx=2。
        // Tier 2: 同路径 >=3 守卫远端翻转 (idx=0)
        let far = catalog.plan_far_jump(&parent, &path_hits, &path_exhausted, &empty, &mut rng);
        assert!(
            matches!(far[0], PathJumpStep::CrossResidentPath { path_index: 1, .. }),
            "同子句异终态兄弟 idx=1 (SailException, |5-4|=1) 必须严格优先于同终态 idx=2 (Normal, |12-4|=8)：{far:?}"
        );
        assert!(
            matches!(far[1], PathJumpStep::CrossResidentPath { path_index: 2, .. }),
            "同子句同终态兄弟中守卫差更大的 idx=2 (|12-4|=8) 必须排在 idx=3 (|6-4|=2) 之前：{far:?}"
        );
        assert!(
            matches!(far[2], PathJumpStep::SamePathGuardFlip { path_index: 0, min_dist: 3, .. }),
            "Tier 2 应为同路径 >=3 守卫远端翻转：{far:?}"
        );

        // 128 vs 129 守卫轻重临界值：仅剩 idx=5 (129) 与 idx=6 (128) 可跨子句选择时，必须优先选中 128 守卫轻路径。
        let mut only_128_129_exhausted = vec![true; paths.len()];
        only_128_129_exhausted[5] = false;
        only_128_129_exhausted[6] = false;
        let far_boundary = catalog.plan_far_jump(&parent, &path_hits, &only_128_129_exhausted, &empty, &mut rng);
        assert!(
            matches!(far_boundary[0], PathJumpStep::CrossResidentPath { path_index: 6, .. }),
            "128 守卫轻路径 (idx=6) 必须严格优先于 129 守卫重路径 (idx=5)：{far_boundary:?}"
        );

        // 耗尽过滤：标记 idx=3 耗尽且 unvisited_near_exhausted 含 (0, "0000")，两者均不得出现在计划中。
        path_exhausted[3] = true;
        let unvisited_exhausted = BTreeSet::from([(0usize, "0000".to_owned())]);
        let near_filtered =
            catalog.plan_near_jump(&parent, &path_hits, &path_exhausted, &unvisited_exhausted, &empty, &mut rng);
        assert!(!near_filtered
            .iter()
            .any(|s| matches!(s, PathJumpStep::SamePathGuardFlip { path_index: 0, only_unvisited: true, .. })));
        assert!(!near_filtered.iter().any(|s| matches!(s, PathJumpStep::CrossResidentPath { path_index: 3, .. })));
    }

    #[test]
    fn plan_near_jump_24与25守卫边界切换同路径翻守卫max_dist() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let paths = vec![make_path("zSMALL", 1, Terminal::Normal, 24), make_path("zLARGE", 2, Terminal::Normal, 25)];
        let catalog = DagCatalog::from_paths_with_scope(&paths, &TargetScope::default());
        let path_hits = vec![1, 1];
        let path_exhausted = vec![false, false];
        let empty = BTreeSet::new();
        let mut rng = crate::isarch::fuzz::random_stream(7, "path-jump-max-dist", 0);

        let small_parent = ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "zSMALL".into(),
            path_signature: 1,
            guard_vector: "0".repeat(24),
        };
        let near_small = catalog.plan_near_jump(&small_parent, &path_hits, &path_exhausted, &empty, &empty, &mut rng);
        let small_flips: Vec<(usize, usize, bool)> = near_small
            .iter()
            .filter_map(|step| match *step {
                PathJumpStep::SamePathGuardFlip { min_dist, max_dist, only_unvisited, .. } => {
                    Some((min_dist, max_dist, only_unvisited))
                }
                _ => None,
            })
            .collect();
        assert_eq!(small_flips, vec![(1, 2, true), (1, 2, false)]);

        let large_parent = ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "zLARGE".into(),
            path_signature: 2,
            guard_vector: "0".repeat(25),
        };
        let near_large = catalog.plan_near_jump(&large_parent, &path_hits, &path_exhausted, &empty, &empty, &mut rng);
        let large_flips: Vec<(usize, usize, bool)> = near_large
            .iter()
            .filter_map(|step| match *step {
                PathJumpStep::SamePathGuardFlip { min_dist, max_dist, only_unvisited, .. } => {
                    Some((min_dist, max_dist, only_unvisited))
                }
                _ => None,
            })
            .collect();
        assert_eq!(large_flips, vec![(1, 25, true), (1, 25, false)]);
    }
}
