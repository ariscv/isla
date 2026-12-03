//! 可选执行统计；所有线程共享，拒绝统一使用推演原因标签。
pub(crate) mod call_census;
pub(crate) mod loop_observations;
pub mod memory_stats;
pub mod merge_diagnostics;
pub(crate) mod merge_scan;
pub(crate) mod merge_timing;
#[cfg(test)]
mod merge_timing_tests;
pub(crate) mod path_account;
pub(crate) mod region_cost;
pub(crate) mod region_progress;
pub mod solver_failures;
use super::speculation::reason_category_counts;
use super::{ForkSink, SpeculativeRejectReason, Task};
use crate::bitvector::BV;
use crate::config::RegionOptions;
use crate::ir::{Instr, Name, Symtab};
use crate::smt::Event;
use crate::source_loc::SourceLoc;
use crate::zencode;
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

/// 取得 IR 指令携带的 Sail 源码位置，供执行统计与异常诊断共用。
pub fn instr_source_loc<B>(instr: &Instr<Name, B>) -> Option<SourceLoc> {
    match instr {
        Instr::Decl(_, _, info)
        | Instr::Init(_, _, _, info)
        | Instr::Copy(_, _, info)
        | Instr::Jump(_, _, info)
        | Instr::Monomorphize(_, _, info)
        | Instr::Call(_, _, _, _, info)
        | Instr::PrimopUnary(_, _, _, info)
        | Instr::PrimopBinary(_, _, _, _, info)
        | Instr::PrimopVariadic(_, _, _, info)
        | Instr::PrimopReset(.., info)
        | Instr::Exit(_, info) => Some(*info),
        Instr::Goto(_) | Instr::Arbitrary | Instr::End => None,
    }
}

thread_local! {
    pub(super) static THREAD_MERGES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[derive(Default, Serialize)]
struct RuleStats {
    attempts: usize,
    successes: usize,
    failures: usize,
    failure_reasons: BTreeMap<SpeculativeRejectReason, usize>,
}

#[derive(Default, Serialize)]
struct MergeStats {
    folded_true_conditions: usize,
    folded_false_conditions: usize,
    attempts: usize,
    successes: usize,
    failures: usize,
    candidate_attempts: usize,
    negative_cache_hits: usize,
    rules: BTreeMap<usize, RuleStats>,
    failure_reasons: BTreeMap<SpeculativeRejectReason, usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    merge_enumeration: Option<EnumerationCountStats>,
    #[serde(skip_serializing_if = "Option::is_none")]
    runtime: Option<RuntimeStats>,
    #[serde(skip_serializing_if = "Option::is_none")]
    rejected_arm_feasibility: Option<RejectedArmFeasibilityStats>,
}

#[derive(Default, Serialize)]
struct RejectedArmFeasibilityStats {
    checks: usize,
    reclaimed: usize,
    seconds: f64,
}

#[derive(Default, Serialize)]
struct RuntimeStats {
    submitted_tasks: usize,
    completed_tasks: usize,
    queued_tasks: usize,
    queued_tasks_peak: usize,
    retained_terminal_paths: usize,
    retained_merge_records: usize,
}

#[derive(Default, Serialize)]
struct EnumerationCountStats {
    completed_paths: usize,
    sample_stride: usize,
    exported_samples: usize,
    counted_classes: usize,
    counted_paths: usize,
    truncated_classes: usize,
    truncated_paths: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct RejectSite {
    reason: SpeculativeRejectReason,
    function: Name,
    branch_pc: usize,
    rejected_function: Name,
    rejected_pc: usize,
    location: SourceLoc,
}

#[derive(Default)]
struct FilterCounts {
    arms: AtomicUsize,
    paths: AtomicUsize,
}

impl FilterCounts {
    fn record(&self, in_region: bool) {
        let counter = if in_region { &self.arms } else { &self.paths };
        counter.fetch_add(1, Ordering::Relaxed);
    }

    fn json(&self, arm_key: &str, path_key: &str) -> Option<Value> {
        let arms = self.arms.load(Ordering::Relaxed);
        let paths = self.paths.load(Ordering::Relaxed);
        (arms != 0 || paths != 0).then(|| json!({arm_key: arms, path_key: paths}))
    }

    fn reset(&self) {
        self.arms.store(0, Ordering::Relaxed);
        self.paths.store(0, Ordering::Relaxed);
    }
}

#[derive(Clone, Copy, Default)]
pub struct ModelExceptionFilterCounts {
    pub arms: usize,
    pub paths: usize,
    pub unproven_arms: usize,
}

pub struct ExecutionStats {
    solver_path_drops: Mutex<Vec<solver_failures::SolverPathDrop>>,
    enabled: bool,
    filtered_model_exceptions: Mutex<BTreeMap<String, ModelExceptionFilterCounts>>,
    filtered_match_failures: FilterCounts,
    snapshot_symbols: Mutex<Option<(Vec<String>, Vec<String>)>>,
    merge: Mutex<MergeStats>,
    merge_scans: merge_scan::Scans,
    forks: Mutex<HashMap<(Name, SourceLoc), usize>>,
    rejections: Mutex<HashMap<RejectSite, usize>>,
}
impl Default for ExecutionStats {
    fn default() -> Self {
        Self::new(std::env::var_os("ISLA_STATS").as_deref() == Some(std::ffi::OsStr::new("1")))
    }
}
impl ExecutionStats {
    pub fn new(enabled: bool) -> Self {
        Self {
            solver_path_drops: Mutex::default(),
            enabled,
            filtered_model_exceptions: Mutex::default(),
            filtered_match_failures: FilterCounts::default(),
            snapshot_symbols: Mutex::new(None),
            merge: Mutex::new(MergeStats::default()),
            merge_scans: merge_scan::Scans::default(),
            forks: Mutex::new(HashMap::new()),
            rejections: Mutex::new(HashMap::new()),
        }
    }
    pub(super) fn folded_condition(&self, value: bool) {
        if self.enabled {
            let mut merge = self.merge.lock().unwrap();
            if value {
                merge.folded_true_conditions += 1;
            } else {
                merge.folded_false_conditions += 1;
            }
        }
    }
    pub fn enabled(&self) -> bool {
        self.enabled
    }
    pub(super) fn task_submitted(&self) {
        if self.enabled {
            self.merge.lock().unwrap().runtime.get_or_insert_with(RuntimeStats::default).submitted_tasks += 1;
        }
    }
    pub(super) fn task_completed(&self) {
        if self.enabled {
            self.merge.lock().unwrap().runtime.get_or_insert_with(RuntimeStats::default).completed_tasks += 1;
        }
    }
    pub(super) fn task_queue_changed(&self, queued: usize) {
        if self.enabled {
            let mut merge = self.merge.lock().unwrap();
            let runtime = merge.runtime.get_or_insert_with(RuntimeStats::default);
            runtime.queued_tasks = queued;
            runtime.queued_tasks_peak = runtime.queued_tasks_peak.max(queued);
        }
    }
    /// 完成路径在探索阶段为后续缓存输出保留；计数不改变路径或取值。
    pub fn terminal_path_retained(&self, records: usize) {
        if self.enabled {
            let mut merge = self.merge.lock().unwrap();
            let runtime = merge.runtime.get_or_insert_with(RuntimeStats::default);
            runtime.retained_terminal_paths += 1;
            runtime.retained_merge_records += records;
        }
    }
    pub(super) fn enumeration_counted(
        &self,
        classes: usize,
        paths: usize,
        truncated_classes: usize,
        path_truncated: bool,
        sample_stride: usize,
        exported_samples: usize,
    ) {
        if self.enabled {
            let mut merge = self.merge.lock().unwrap();
            let stats = merge.merge_enumeration.get_or_insert_with(EnumerationCountStats::default);
            if stats.completed_paths > 0 {
                assert_eq!(stats.sample_stride, sample_stride, "同一次执行的采样步长必须一致");
            }
            stats.sample_stride = sample_stride;
            stats.exported_samples += exported_samples;
            stats.completed_paths += 1;
            stats.counted_classes += classes;
            stats.counted_paths += paths;
            stats.truncated_classes += truncated_classes;
            stats.truncated_paths += usize::from(path_truncated);
        }
    }
    pub fn prepare_snapshot(&self, symtab: &Symtab<'_>) {
        *self.snapshot_symbols.lock().unwrap() = Some(symtab.to_raw_table());
    }
    pub fn snapshot_json(&self) -> (Value, Value, Value) {
        let symbols = self.snapshot_symbols.lock().unwrap();
        let (raw, files) = symbols.as_ref().expect("统计快照必须先准备符号表");
        // from_raw_table 会合并同名符号；逐项复用 intern/gensym，保持重复 gensym 后的 Name 编号。
        let mut symtab = Symtab::from_raw_table(&[], files);
        for (index, symbol) in raw.iter().enumerate() {
            let name = if symtab.get(symbol).is_some() { symtab.gensym() } else { symtab.intern(symbol) };
            assert_eq!(name, Name::from_u32(u32::try_from(index).expect("快照符号编号超过 u32 范围")));
            assert_eq!(symtab.to_str(name), symbol, "重复的 IR 符号必须来自 gensym");
        }
        (self.merge_json(), self.fork_json(&symtab), self.arm_unsupported_json(&symtab))
    }
    /// 加载时登记全部规则，包括从未尝试及显式 Off 的规则。
    pub fn prepare_merge_rules(&self, count: usize) {
        if self.enabled {
            let mut merge = self.merge.lock().unwrap();
            for index in 0..count {
                merge.rules.entry(index).or_default();
            }
        }
    }
    /// 正常收尾与 Force 强退共用，确保强退不依赖析构或 worker panic。
    pub fn print<B>(&self, shared: &crate::ir::SharedState<B>) {
        merge_diagnostics::print(self);
        eprintln!("[PARTIAL_COMMIT_CATEGORIES] {}", json!(RegionOptions::current().partial_commit_categories()));
        if let Some(counts) = self.model_exception_filter_counts() {
            eprintln!("[MODEL_EXCEPTION_THROW_FILTER] {counts}");
        }
        if let Some(counts) = self.match_failure_filter_counts() {
            eprintln!("[MATCH_FAILURE_FILTER] {counts}");
        }
        if self.enabled {
            eprintln!("[MERGE_STATS] {}", self.merge_json());
            eprintln!("[FORK_STATS] {}", self.fork_json(&shared.symtab));
        }
        if self.enabled || !self.rejections.lock().unwrap().is_empty() {
            eprintln!("[SPECULATION_REJECT_STATS] {}", self.arm_unsupported_json(&shared.symtab));
        }
    }
    pub(super) fn record_filtered_model_exception(&self, in_region: bool, site: String, unproven: bool) {
        let mut sites = self.filtered_model_exceptions.lock().unwrap();
        let counts = sites.entry(site).or_default();
        if in_region {
            counts.arms += 1;
            counts.unproven_arms += usize::from(unproven);
        } else {
            counts.paths += 1;
        }
    }
    pub(super) fn record_filtered_match_failure(&self, in_region: bool) {
        self.filtered_match_failures.record(in_region);
    }
    /// 按构造子和载荷累计普通路径与已提交区域的过滤。
    pub fn filtered_model_exception_sites(&self) -> BTreeMap<String, ModelExceptionFilterCounts> {
        self.filtered_model_exceptions.lock().unwrap().clone()
    }
    pub(super) fn model_exception_filter_counts(&self) -> Option<Value> {
        let sites = self.filtered_model_exceptions.lock().unwrap();
        let (arms, paths, unproven) = sites.values().fold((0, 0, 0), |(arms, paths, unproven), counts| {
            (arms + counts.arms, paths + counts.paths, unproven + counts.unproven_arms)
        });
        (!sites.is_empty()).then(|| {
            json!({
                "filtered_model_exception_arms": arms,
                "filtered_model_exception_unproven_arms": unproven,
                "filtered_model_exception_paths_at_throw": paths,
            })
        })
    }
    pub(super) fn match_failure_filter_counts(&self) -> Option<Value> {
        self.filtered_match_failures.json("filtered_match_failure_arms", "filtered_match_failure_paths")
    }
    pub fn reset(&self) {
        self.filtered_model_exceptions.lock().unwrap().clear();
        self.filtered_match_failures.reset();
        let mut merge = self.merge.lock().unwrap();
        let rules = merge.rules.keys().map(|index| (*index, RuleStats::default())).collect();
        *merge = MergeStats { rules, ..MergeStats::default() };
        self.merge_scans.reset();
        self.forks.lock().unwrap().clear();
        self.rejections.lock().unwrap().clear();
    }
    pub(super) fn rule_attempt(&self, rule: Option<usize>) {
        if self.enabled {
            if let Some(rule) = rule {
                self.merge.lock().unwrap().rules.entry(rule).or_default().attempts += 1;
            }
        }
    }
    pub(super) fn rule_finished(&self, rule: Option<usize>, rejection: Option<SpeculativeRejectReason>) {
        if self.enabled {
            if let Some(rule) = rule {
                let mut merge = self.merge.lock().unwrap();
                let stats = merge.rules.get_mut(&rule).expect("规则完成前必须记尝试");
                match rejection {
                    Some(reason) => {
                        stats.failures += 1;
                        *stats.failure_reasons.entry(reason).or_default() += 1;
                    }
                    None => stats.successes += 1,
                }
            }
        }
    }
    pub(super) fn merge_attempt(&self) {
        if self.enabled {
            THREAD_MERGES.set(THREAD_MERGES.get() + 1);
            self.merge.lock().unwrap().attempts += 1;
        }
    }
    pub(super) fn merge_candidate(&self) {
        if self.enabled {
            self.merge.lock().unwrap().candidate_attempts += 1;
        }
    }
    pub(super) fn merge_cache_hit(&self) {
        if self.enabled {
            self.merge.lock().unwrap().negative_cache_hits += 1;
        }
    }
    pub(crate) fn measure_merge_scan(&self, kind: merge_scan::Kind) -> merge_scan::Measurement<'_> {
        self.merge_scans.measure(self.enabled, kind)
    }
    pub(super) fn record_merge_scan(&self, kind: merge_scan::Kind, items: usize) {
        if self.enabled {
            self.merge_scans.record(kind, items);
        }
    }
    pub(super) fn merge_rejected(&self, function: Name, branch_pc: usize, error: &crate::error::ExecError) {
        let crate::error::ExecError::SpeculativeReject { reason, function: rejected_function, pc, location, .. } =
            error
        else {
            panic!("统计必须记录推演拒绝");
        };
        // 启用部分提交时，即使关闭性能统计，收尾仍须保留未判定的原因和位置。
        if self.enabled
            || (reason.is_indeterminate() && reason.verified_prefix(crate::config::RegionOptions::current()))
        {
            *self.merge.lock().unwrap().failure_reasons.entry(*reason).or_default() += 1;
            *self
                .rejections
                .lock()
                .unwrap()
                .entry(RejectSite {
                    reason: *reason,
                    function,
                    branch_pc,
                    rejected_function: *rejected_function,
                    rejected_pc: *pc,
                    location: *location,
                })
                .or_default() += 1;
        }
    }
    pub(super) fn merge_finished(&self, success: bool) {
        if self.enabled {
            let mut merge = self.merge.lock().unwrap();
            if success {
                merge.successes += 1;
            } else {
                merge.failures += 1;
            }
        }
    }
    pub(super) fn record_rejected_arm_check(&self, dead: bool, seconds: f64) {
        let mut merge = self.merge.lock().unwrap();
        let stats = merge.rejected_arm_feasibility.get_or_insert_with(Default::default);
        stats.checks += 1;
        stats.reclaimed += usize::from(dead);
        stats.seconds += seconds;
    }
    fn record_fork(&self, function: Name, location: SourceLoc) {
        if self.enabled {
            *self.forks.lock().unwrap().entry((function, location)).or_default() += 1;
        }
    }
    #[cfg(test)]
    pub(super) fn fork_count(&self) -> usize {
        self.forks.lock().unwrap().values().sum()
    }
    pub fn merge_json(&self) -> Value {
        let mut stats = {
            let merge = self.merge.lock().unwrap();
            let mut stats = serde_json::to_value(&*merge).unwrap();
            stats["category_counts"] = json!(reason_category_counts(&merge.failure_reasons));
            for (index, rule) in &merge.rules {
                stats["rules"][index.to_string()]["category_counts"] =
                    json!(reason_category_counts(&rule.failure_reasons));
            }
            stats
        };
        let drops = self.solver_path_drops_since(0);
        if drops.count > 0 {
            stats["solver_timeout_dropped_paths"] = json!(drops.count);
            stats["solver_timeout_drop_locations"] = json!(drops.first_locations);
        }
        for counts in [self.model_exception_filter_counts(), self.match_failure_filter_counts()] {
            if let Some(Value::Object(counts)) = counts {
                stats.as_object_mut().unwrap().extend(counts);
            }
        }
        if self.enabled {
            stats["full_scans"] = self.merge_scans.json();
        }
        stats["concrete_values"] = super::concrete_values::snapshot();
        stats
    }
    pub fn fork_json(&self, symtab: &Symtab<'_>) -> Value {
        let forks = self.forks.lock().unwrap();
        let total: usize = forks.values().sum();
        let mut entries: Vec<_> = forks
            .iter()
            .map(|((function, info), count)| {
                (zencode::decode(symtab.to_str(*function)), info.location_string(symtab.files()), *count, *info)
            })
            .collect();
        entries.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)).then_with(|| a.1.cmp(&b.1)));
        let top: Vec<_> = entries.into_iter().take(30).map(|(function, location, count, source_loc)| json!({"function":function,"location":location,"source_loc":source_loc,"count":count})).collect();
        json!({"total":total,"unique_locations":forks.len(),"top":top})
    }
    /// 保留现有统计消费者的 API；内容已迁移为区域推演拒绝（不再含 arm_unsupported 标签）。
    pub fn arm_unsupported_json(&self, symtab: &Symtab<'_>) -> Value {
        let rejections = self.rejections.lock().unwrap();
        let total: usize = rejections.values().sum();
        let mut counts = BTreeMap::new();
        let mut entries: Vec<_> = rejections
            .iter()
            .map(|(site, count)| {
                *counts.entry(site.reason).or_insert(0) += count;
                (site, *count, zencode::decode(symtab.to_str(site.function)))
            })
            .collect();
        entries.sort_by(|a, b| {
            b.1.cmp(&a.1)
                .then_with(|| a.2.cmp(&b.2))
                .then_with(|| a.0.branch_pc.cmp(&b.0.branch_pc))
                .then_with(|| a.0.reason.cmp(&b.0.reason))
        });
        let top: Vec<_> = entries.into_iter().take(30).map(|(site,count,function)| json!({"reason":site.reason,"function":function,"branch_pc":site.branch_pc,"rejected_function":zencode::decode(symtab.to_str(site.rejected_function)),"target_pc":site.rejected_pc,"source_loc":site.location,"location":site.location.location_string(symtab.files()),"count":count})).collect();
        json!({
            "total": total, "unique_locations": rejections.len(), "top": top,
            "reason_counts": counts, "category_counts": reason_category_counts(&counts)
        })
    }
}
/// 复用实际的 fork 提交入口，覆盖 Jump、Monomorphize 和操作数重试。
/// 不计初始任务、合并事件以及被限制拒绝的 fork。
pub(super) struct StatsForkSink<'a, S: ?Sized> {
    pub inner: &'a S,
    pub stats: &'a ExecutionStats,
}

impl<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized> ForkSink<'ir, 'task, B> for StatsForkSink<'_, S> {
    fn submit(&self, task: Task<'ir, 'task, B>) {
        if self.stats.enabled {
            let Some((_, Event::Fork(_, _, _, info))) = &task.fork_cond else {
                panic!("分叉子任务必须携带 Fork 事件及源码位置")
            };
            self.stats.record_fork(task.frame.function_name, *info);
        }
        self.inner.submit(task);
    }

    fn arm_scheduler(&self) -> Option<super::region_arm::Scheduler<'_, 'ir, B>> {
        self.inner.arm_scheduler()
    }

    fn submit_entry_continuation(&self, task: Task<'ir, 'task, B>) {
        self.inner.submit_entry_continuation(task);
    }

    fn submit_consumer_error(&self, task: Task<'ir, 'task, B>) {
        self.inner.submit_consumer_error(task);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn count枚举汇总与重置() {
        let disabled = ExecutionStats::new(false);
        disabled.enumeration_counted(2, 3, 1, false, 7, 1);
        assert!(disabled.merge_json().get("merge_enumeration").is_none());
        let stats = ExecutionStats::new(true);
        stats.enumeration_counted(2, 3, 1, false, 7, 1);
        stats.enumeration_counted(1, 2, 1, true, 7, 1);
        assert_eq!(
            stats.merge_json()["merge_enumeration"],
            json!({"completed_paths":2, "sample_stride":7, "exported_samples":2,
            "counted_classes":3, "counted_paths":5, "truncated_classes":2, "truncated_paths":1})
        );
        stats.reset();
        assert!(stats.merge_json().get("merge_enumeration").is_none());
    }
    fn rejection(function: Name, pc: usize) -> crate::error::ExecError {
        crate::error::ExecError::SpeculativeReject {
            cause: None,
            provenance: Default::default(),
            reason: SpeculativeRejectReason::StateEffect,
            function,
            pc,
            location: SourceLoc::unknown(),
        }
    }
    #[test]
    fn stats_disabled_has_no_side_effects() {
        let stats = ExecutionStats::new(false);
        stats.merge_attempt();
        stats.merge_candidate();
        stats.merge_cache_hit();
        stats.merge_rejected(Name::from_u32(0), 1, &rejection(Name::from_u32(0), 2));
        stats.merge_finished(false);
        assert_eq!(stats.merge_json()["attempts"], 0);
        assert_eq!(stats.arm_unsupported_json(&Symtab::new())["total"], 0);
    }
    #[test]
    fn stats_threads_rejections_cache_and_reset() {
        let stats = ExecutionStats::new(true);
        let symtab = Symtab::new();
        std::thread::scope(|scope| {
            for _ in 0..4 {
                let stats = &stats;
                scope.spawn(move || {
                    for _ in 0..10 {
                        stats.merge_attempt();
                        stats.merge_candidate();
                        stats.merge_cache_hit();
                        stats.merge_rejected(Name::from_u32(0), 1, &rejection(Name::from_u32(0), 2));
                        stats.merge_finished(false);
                    }
                });
            }
        });
        assert_eq!(stats.merge_json()["attempts"], 40);
        assert_eq!(stats.merge_json()["negative_cache_hits"], 40);
        assert_eq!(stats.merge_json()["failure_reasons"]["SpeculativeRejectReason::StateEffect"], 40);
        assert_eq!(stats.arm_unsupported_json(&symtab)["top"][0]["target_pc"], 2);
        stats.reset();
        assert_eq!(stats.merge_json()["attempts"], 0);
        assert_eq!(stats.arm_unsupported_json(&symtab)["total"], 0);
    }
    #[test]
    fn stats_snapshot_groups_rejection_counts_by_category() {
        use SpeculativeRejectReason::*;
        let stats = ExecutionStats::new(true);
        let mut symtab = Symtab::new();
        let name = symtab.intern("zfunction");
        stats.prepare_merge_rules(2);
        for (reason, count) in [(UnknownFiniteDomain, 2), (UnknownZ3, 3), (Z3Timeout, 4)] {
            let rejection = crate::error::ExecError::SpeculativeReject {
                cause: None,
                provenance: Default::default(),
                reason,
                function: name,
                pc: 2,
                location: SourceLoc::unknown(),
            };
            for _ in 0..count {
                stats.merge_rejected(name, 1, &rejection);
                stats.rule_attempt(Some(0));
                stats.rule_finished(Some(0), Some(reason));
            }
        }
        stats.prepare_snapshot(&symtab);

        let (merge, _, arms) = stats.snapshot_json();
        let reasons = json!({
            "SpeculativeRejectReason::UnknownFiniteDomain": 2,
            "SpeculativeRejectReason::UnknownZ3": 3,
            "SpeculativeRejectReason::Z3Timeout": 4
        });
        let categories = json!({"Indeterminate": 5, "Limit": 4});
        assert_eq!(merge["failure_reasons"], reasons);
        assert_eq!(merge["category_counts"], categories);
        assert_eq!(merge["rules"]["0"]["failure_reasons"], reasons);
        assert_eq!(merge["rules"]["0"]["category_counts"], categories);
        assert_eq!(merge["rules"]["1"]["category_counts"], json!({}));
        assert_eq!(arms["reason_counts"], reasons);
        assert_eq!(arms["category_counts"], categories);
        assert_eq!(arms["total"], 9);
    }

    #[test]
    fn stats_snapshot_owns_names_and_locations() {
        let stats = std::sync::Arc::new(ExecutionStats::new(true));
        {
            let function = String::from("zfunction");
            let mut symtab = Symtab::new();
            symtab.gensym();
            symtab.gensym();
            symtab.set_files(vec!["区域.sail"]);
            let name = symtab.intern(&function);
            let location = SourceLoc::new(0, 12, 1, 12, 8);
            stats.record_fork(name, location);
            let rejection = crate::error::ExecError::SpeculativeReject {
                cause: None,
                provenance: Default::default(),
                reason: SpeculativeRejectReason::StateEffect,
                function: name,
                pc: 2,
                location,
            };
            stats.merge_rejected(name, 1, &rejection);
            stats.prepare_snapshot(&symtab);
        }
        let snapshot = std::thread::spawn(move || stats.snapshot_json()).join().unwrap();
        assert_eq!(snapshot.1["top"][0]["function"], "function");
        assert_eq!(snapshot.2["top"][0]["reason"], "SpeculativeRejectReason::StateEffect");
        assert_eq!(snapshot.1["top"][0]["location"], "区域.sail 12:1 - 12:8");
        assert_eq!(snapshot.2["top"][0]["rejected_function"], "function");
    }
    #[test]
    fn stats_top_is_sorted_and_limited() {
        let stats = ExecutionStats::new(true);
        let symtab = Symtab::new();
        for pc in 0..40 {
            for _ in 0..=pc {
                stats.merge_rejected(Name::from_u32(0), pc, &rejection(Name::from_u32(0), pc));
            }
        }
        let report = stats.arm_unsupported_json(&symtab);
        assert_eq!(report["top"].as_array().unwrap().len(), 30);
        assert_eq!(report["top"][0]["count"], 40);
    }
}

#[cfg(test)]
mod merge_rule_tests {
    use super::*;

    #[test]
    fn stats_include_unattempted_rules_after_reset() {
        let stats = ExecutionStats::new(true);
        stats.prepare_merge_rules(3);
        stats.rule_attempt(Some(1));
        stats.rule_finished(Some(1), None);
        assert_eq!(stats.merge_json()["rules"]["0"]["attempts"], 0);
        assert_eq!(stats.merge_json()["rules"]["1"]["successes"], 1);
        stats.reset();
        for index in 0..3 {
            assert_eq!(stats.merge_json()["rules"][index.to_string()]["attempts"], 0);
        }
    }
}

#[cfg(test)]
#[path = "stats/merge_diagnostics_tests.rs"]
mod merge_diagnostics_tests;
