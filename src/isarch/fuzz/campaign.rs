//! 生产者并行制备，消费线程按提交记录单次入账。
#[cfg(test)]
use super::mutator::solve_attempt;
use super::{
    balance::{AcquireOutcome, CoreLease, DutCpuParallelismGuard, Phase, SharedCorePool},
    classifier::Solvers,
    corpus::{self, ClassIdentity, Directory},
    data_diversity::DataObservation,
    difftest::{self, DifftestExecutor, ExecutionResult, Selection},
    feedback::{Feature, FeedbackMode, FeedbackSelection, FeedbackState, CORE_SUBSPACE_COUNT},
    generation::Job,
    mutator::{solve_mutation, Attempt, MutationMiss},
    prior::{SemanticPriorClass, SemanticPriorTracker},
    random_stream,
    shadow::ShadowCatalog,
    solver_cache::SolverCache,
    FlushSlots, Mode, Options, ReplayScheduler, Scheduler,
};
use crate::isarch::{resident::ResidentPath, target::Target};
use crossbeam::channel::{Receiver, Select, Sender, TryRecvError};
use isla_lib::{
    bitvector::BV,
    error::{ExecError, SmtError},
    executor::{
        program_control,
        samples::{fast::FastFacts, mutation::ExhaustionReason, CertifyFatal, CertifyOutcome, Sample, UnknownReason},
    },
    ir::SharedState,
    log,
    smt::{Config, Context, ManagedContext, ScopeAction},
};
use rand::RngCore;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

mod certify;
mod lazy;
mod output;
mod timing;
#[cfg(test)]
use super::Executor;
use certify::CandidateCertifier;
pub(super) use output::recover_history;
use output::CampaignOutput;
use timing::Stage;

pub(super) enum RematerializeCertifyOutcome {
    Certified(Value, Sample),
    Rejected(&'static str),
    Unknown,
    Cancelled,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn certify_rematerialized_on_path<'a, 'ctx, 'ir, B: BV>(
    resident: &'a ResidentPath<B>,
    facts: Option<&'a FastFacts>,
    candidate: &Sample,
    shared: &'a SharedState<'ir, B>,
    target: &'a dyn Target<B>,
    mutators: &mut super::mutator::HotMutators<'a, 'ctx, 'ir, B>,
    context: &'ctx Context,
    smt_timeout: Duration,
) -> RematerializeCertifyOutcome {
    if smt_timeout.is_zero() {
        return RematerializeCertifyOutcome::Unknown;
    }
    // 与 prove_chain / solve_next_step 一致：以重求解后的 $encoding 为准，去掉 $instruction 由 judge 重新物化。
    let mut judge_input = super::classifier::installed_input(candidate, mutators.isa.or_else(|| target.sample_isa()));
    judge_input.pre_registers.remove("$instruction");
    let query = isla_lib::smt::with_interruptible_query(smt_timeout, || {
        mutators.with_path_solver(resident, facts, context, shared, target, |solver| {
            let consume = |sample: &mut Sample, model: &mut isla_lib::smt::Model<B>| {
                sample.clause_id.clone_from(&resident.clause_id);
                sample.shadow.clone_from(&candidate.shadow);
                sample.isa_state = crate::isarch::samples::isa_state(target, sample, model, shared)?;
                Ok(())
            };
            resident
                .path
                .judge_typed(solver, shared, &judge_input, &resident.records, resident.signature, facts, consume)
                .map(Some)
        })
    });
    match query {
        Ok(Some(CertifyOutcome::Accepted(mut row))) => {
            if let Some(isa) = mutators.isa.or_else(|| target.sample_isa()) {
                isa.restore_replay_inputs(candidate, &mut row.sample);
            }
            let sample = row.sample.clone();
            let mut row_json = serde_json::to_value(row).unwrap();
            row_json["clause_id"] = json!(resident.clause_id);
            super::io::canonical_coordinates(&mut row_json);
            RematerializeCertifyOutcome::Certified(row_json, sample)
        }
        Ok(Some(CertifyOutcome::Rejected(isla_lib::executor::samples::JudgeReject::NoMatch))) => {
            RematerializeCertifyOutcome::Rejected("path_unsat")
        }
        Ok(Some(CertifyOutcome::Rejected(_))) => RematerializeCertifyOutcome::Rejected("path_rejected"),
        Ok(Some(CertifyOutcome::Unknown(_)))
        | Ok(None)
        | Err(
            ExecError::Smt(
                SmtError::DeferredQuery { .. }
                | SmtError::Z3ResourceExhausted(_)
                | SmtError::Z3Timeout(_)
                | SmtError::Z3Unknown(_),
            )
            | ExecError::Unproven(
                SmtError::DeferredQuery { .. }
                | SmtError::Z3ResourceExhausted(_)
                | SmtError::Z3Timeout(_)
                | SmtError::Z3Unknown(_),
            ),
        ) => RematerializeCertifyOutcome::Unknown,
        Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => {
            RematerializeCertifyOutcome::Cancelled
        }
        Err(err) => panic!("早陷入重求解原地单路径认证失败：{err}"),
    }
}

/// 任何类（含初始冷门类与动态新类）享受紧凑 `overdue` 保底窗口的最大有效探底次数。
/// 完成前 2 次有效探底后自动退回常规低频窗口 `2 * counts.len()`，防止零增益冷类在长跑中反复插队抢占热点预算。
const MIN_PROBE_COUNT: usize = 2;

/// 单个类在探底保底窗口内允许的总派发上限（含 `deferred_smt` / `shadow_unknown` 失败退还的尝试），
/// 防止极重路径反复超时永久霸占紧凑 `overdue` 窗口。
const MAX_PROBE_DISPATCHES: usize = 2 * MIN_PROBE_COUNT;

/// 在 `path_jump_active` 下决定是否选择 `Shadow`：
/// - 仅一侧可用或显式关闭阴影时直接走唯一可用侧；
/// - 双方均可用且该类仍在探底期内（`probe_dispatches < MIN_PROBE_COUNT`）时，
///   按派发奇偶交替选择 `path_jump`（偶）与 `shadow`（奇），确保每个新类至少各探底一次；
/// - 探底完成后按 `shadow_pct` 随机选择。
fn pick_shadow_for_path_jump(
    can_shadow: bool,
    has_path_move: bool,
    shadow_pct: u8,
    probe_dispatches: Option<usize>,
    mut next_u64: impl FnMut() -> u64,
) -> bool {
    if !can_shadow || shadow_pct == 0 {
        return false;
    }
    if !has_path_move {
        return true;
    }
    if let Some(d) = probe_dispatches.filter(|&d| d < MIN_PROBE_COUNT) {
        return d % 2 == 1;
    }
    (next_u64() % 100) < u64::from(shadow_pct)
}

pub(super) struct FeedbackScheduler {
    initial_len: usize,
    counts: Vec<usize>,
    dispatches: Vec<usize>,
    scores: Vec<f64>,
    last_served: Vec<usize>,
    position: usize,
    cached_order: Vec<usize>,
}
impl FeedbackScheduler {
    pub(super) fn new(scores: Vec<f64>) -> Self {
        assert!(scores.iter().all(|s| s.is_finite() && *s > 0.0));
        let len = scores.len();
        let mut sched = Self {
            initial_len: len,
            counts: vec![0; len],
            dispatches: vec![0; len],
            last_served: vec![0; len],
            scores,
            position: 0,
            cached_order: (0..len).collect(),
        };
        sched.resort();
        sched
    }

    /// 锚定初始类数的紧凑探底保底窗口，仅用于尚未完成 `MIN_PROBE_COUNT` 次有效探底
    /// 且总派发未超 `MAX_PROBE_DISPATCHES` 的类，防止动态 `grow()` 稀释冷门类探底也防重路径死循环。
    #[inline]
    pub(super) fn initial_overdue_window(&self) -> usize {
        (2 * self.initial_len).max(64).min(2 * self.counts.len().max(1))
    }

    #[inline]
    fn overdue_threshold(&self, class: usize) -> usize {
        if self.counts[class] < MIN_PROBE_COUNT && self.dispatches[class] < MAX_PROBE_DISPATCHES {
            self.initial_overdue_window()
        } else {
            2 * self.counts.len()
        }
    }

    #[inline]
    fn dispatch_count(&self, class: usize) -> usize {
        self.dispatches[class]
    }

    #[inline]
    fn is_overdue(&self, class: usize) -> bool {
        self.position.saturating_sub(self.last_served[class]) >= self.overdue_threshold(class)
    }

    /// 判断某类是否正处于紧凑探底保底窗口（未完成 `MIN_PROBE_COUNT` 次有效探底、
    /// 未超 `MAX_PROBE_DISPATCHES` 且已触发 `overdue`）。
    #[inline]
    fn in_compact_probe_overdue(&self, class: usize) -> bool {
        self.counts[class] < MIN_PROBE_COUNT && self.dispatches[class] < MAX_PROBE_DISPATCHES && self.is_overdue(class)
    }

    #[cfg(test)]
    #[inline]
    fn count(&self, class: usize) -> usize {
        self.counts[class]
    }

    #[cfg(test)]
    #[inline]
    fn len(&self) -> usize {
        self.counts.len()
    }

    #[inline]
    fn cmp_classes(&self, a: usize, b: usize) -> std::cmp::Ordering {
        let overdue_a = self.is_overdue(a);
        let overdue_b = self.is_overdue(b);
        overdue_b
            .cmp(&overdue_a)
            .then_with(|| {
                if overdue_a && overdue_b {
                    self.last_served[a]
                        .cmp(&self.last_served[b])
                        .then_with(|| (self.counts[a] > 0).cmp(&(self.counts[b] > 0)))
                } else {
                    ((self.counts[a] + 1) as f64 / self.scores[a])
                        .total_cmp(&((self.counts[b] + 1) as f64 / self.scores[b]))
                }
            })
            .then(a.cmp(&b))
    }

    fn resort(&mut self) {
        let mut order = std::mem::take(&mut self.cached_order);
        order.sort_by(|&a, &b| self.cmp_classes(a, b));
        self.cached_order = order;
    }

    fn reposition(&mut self, class: usize) {
        if let Some(pos) = self.cached_order.iter().position(|&c| c == class) {
            self.cached_order.remove(pos);
        }
        let insert_at = self.cached_order.partition_point(|&other| self.cmp_classes(other, class).is_lt());
        self.cached_order.insert(insert_at, class);
    }

    pub(super) fn set_scores(&mut self, scores: Vec<f64>) {
        assert_eq!(scores.len(), self.scores.len());
        assert!(scores.iter().all(|s| s.is_finite() && *s > 0.0));
        self.scores = scores;
        self.resort();
    }

    fn set_score(&mut self, class: usize, score: f64) {
        assert!(score.is_finite() && score > 0.0);
        if (self.scores[class] - score).abs() == 0.0 {
            return;
        }
        self.scores[class] = score;
        self.reposition(class);
    }

    pub(super) fn order_slice(&self) -> &[usize] {
        &self.cached_order
    }

    #[cfg(test)]
    pub(super) fn order(&self) -> Vec<usize> {
        self.cached_order.clone()
    }

    pub(super) fn scheduled(&mut self, class: usize) {
        self.position += 1;
        self.counts[class] += 1;
        self.dispatches[class] += 1;
        self.last_served[class] = self.position;
        let win_init = self.initial_overdue_window();
        let win_dyn = 2 * self.counts.len();
        if self.position == win_init || self.position == win_dyn {
            // 首次跨过过期阈值时可能有多个初始类同时过期，一次性重排。
            self.resort();
            return;
        }
        // grow() 可能让多个类共享同一个 last_served；先收集全部新晋过期类并连同 class 一并移出，
        // 确保剩余 cached_order 严格有序后再逐个用 partition_point 插回。
        let newly_overdue: Vec<usize> = (0..self.counts.len())
            .filter(|&c| {
                c != class && self.position.checked_sub(self.overdue_threshold(c)) == Some(self.last_served[c])
            })
            .collect();
        if !newly_overdue.is_empty() {
            if newly_overdue.len() > 8 {
                self.resort();
                return;
            }
            self.cached_order.retain(|&c| c != class && !newly_overdue.contains(&c));
            for c in newly_overdue.into_iter().chain(std::iter::once(class)) {
                let insert_at = self.cached_order.partition_point(|&other| self.cmp_classes(other, c).is_lt());
                self.cached_order.insert(insert_at, c);
            }
            return;
        }
        self.reposition(class);
    }

    /// 当某类的派发因 `deferred_smt` / `shadow_unknown` 未产出有效样本时退还 1 次探底计数，
    /// 保留 `dispatches` 与 `last_served` 不变，确保重路径不会因一两次超时永久失去保底，也不致死循环霸占队首。
    pub(super) fn refund_unproductive_probe(&mut self, class: usize) {
        if self.dispatches[class] <= MAX_PROBE_DISPATCHES && self.counts[class] <= MIN_PROBE_COUNT {
            self.counts[class] = self.counts[class].saturating_sub(1);
            self.reposition(class);
        }
    }

    pub(super) fn grow(&mut self, initial_score: f64) {
        assert!(initial_score.is_finite() && initial_score > 0.0);
        let new_idx = self.counts.len();
        self.counts.push(0);
        self.dispatches.push(0);
        self.scores.push(initial_score);
        self.last_served.push(self.position);
        // 类别总数变化会改变过期阈值，同步重排一次。
        self.cached_order.push(new_idx);
        self.resort();
    }
}

const COMBINED_FEEDBACK_MULT_MIN: f64 = 0.25;
const COMBINED_FEEDBACK_MULT_MAX: f64 = 32.0;

/// 按 `(clause_id, path_signature)` 统计活跃类数 `N`，将同路径下每个类的调度权重除以 `sqrt(N)`，
/// 以次线性阻尼打破单个 `ResidentPath` 因 `guard_vector` 组合爆炸导致的 `N:1` 滚雪球垄断，
/// 兼顾同子句其他路径广度与复杂路径 `sqrt(N)` 倍深度探索空间，同时保留同路径内不同类之间的相对反馈权重。
fn normalize_scores_by_path(classes: &[ClassIdentity], scores: &mut [f64]) {
    assert_eq!(classes.len(), scores.len());
    let mut path_class_counts = BTreeMap::<(&str, u64), usize>::new();
    for class in classes {
        *path_class_counts.entry(class.path_key()).or_insert(0) += 1;
    }
    for (class, score) in classes.iter().zip(scores.iter_mut()) {
        let count = path_class_counts[&class.path_key()];
        *score /= (count as f64).sqrt();
    }
}

/// 向量反馈模式下的统一三要素类得分与停滞衰减计算：
/// 1. 单一动态反馈：`vec_mult * decay`（per-class 能量对数增益 × 停滞衰减）
/// 2. 轻量拓扑引导：`dag_boost`（DAG 稀有度/邻近度引导）
/// 3. 静态语义先验：`prior_boost`（模型无关 7 级先验权重，不再叠加滑窗动态乘子与重复 `flush_boost`）
/// 返回 `(final_score, decay)`。
fn compute_vector_feedback_score(
    base_score: f64,
    scheduled_count: usize,
    completed_rounds: usize,
    last_gain_round: usize,
    combined_energy: f64,
    dag_boost: f64,
    prior_boost: f64,
) -> (f64, f64) {
    let safe_energy = if combined_energy.is_finite() { combined_energy.max(0.0) } else { 0.0 };
    let vec_mult = 1.0 + (1.0 + safe_energy).ln();
    let decay = if scheduled_count == 0 {
        // 从未被调度过的冷门类绝不施加停滞衰减，避免未跑即被 4x 误罚。
        1.0
    } else {
        let stagnant_rounds = completed_rounds.saturating_sub(last_gain_round);
        if stagnant_rounds >= 1 {
            (-0.25 * (stagnant_rounds as f64)).exp().max(0.25)
        } else {
            1.0
        }
    };
    let combined_mult =
        (vec_mult * decay * dag_boost * prior_boost).clamp(COMBINED_FEEDBACK_MULT_MIN, COMBINED_FEEDBACK_MULT_MAX);
    (base_score * combined_mult, decay)
}

const SHADOW_EXHAUST_LIMIT: usize = 16;
#[allow(dead_code)]
const HW_MUTATION_DUPLICATE_LIMIT: usize = 32;

#[derive(Clone, Copy, Debug)]
pub(super) enum ShadowSlots {
    Unreplayable,
    ChainedOnly,
    FlushSlots(FlushSlots),
}

impl ShadowSlots {
    pub(super) fn inspect(sample: &Sample, isa: Option<&dyn crate::isarch::isa::Isa>) -> Self {
        let Some(isa) = isa else { return Self::Unreplayable };
        if is_hardware_only_sample(sample) {
            return Self::Unreplayable;
        }
        let Ok(case) = isa.generate_case(sample) else { return Self::Unreplayable };
        if cfg!(feature = "fuzz-shadow") {
            let (fallthrough, untaken_target, is_sync_trap) = isa.flush_slots_for_case(&case);
            if fallthrough || untaken_target {
                return Self::FlushSlots(FlushSlots { fallthrough, untaken_target, is_sync_trap });
            }
        }
        if cfg!(feature = "fuzz-shadow")
            && isa.chain_start_pc(sample).is_some()
            && sample.shadow.as_ref().is_none_or(|spec| spec.prelude.is_empty())
        {
            Self::ChainedOnly
        } else {
            Self::Unreplayable
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum ShadowAttempt {
    Dead(FlushSlots),
    Chained,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum MutationOperator {
    Smt,
    #[cfg(feature = "fuzz-ablation")]
    GenericMut,
    #[cfg(feature = "fuzz-drvfuzz")]
    DrvFuzz,
    #[cfg(feature = "fuzz-simfuzz")]
    SimFuzz,
}

impl MutationOperator {
    fn requires_smt_parent(self) -> bool {
        matches!(self, Self::Smt)
    }
}

#[cfg_attr(test, derive(Clone))]
pub struct CorpusEntry {
    pub sample: Arc<Sample>,
    input_id: String,
    origin: &'static str,
    slots: ShadowSlots,
    smt_parent_eligible: bool,
    born_from_near: bool,
    last_jump_near: bool,
    stale_near_streak: usize,
    seed_direct_sent: bool,
    shadow_failures: usize,
    forward_chain_failures: usize,
    prepend_chain_failures: usize,
    chain_available: bool,
    forward_chain_available: bool,
    forward_chain_probed: bool,
    chain_credit: usize,
    pub chain_step_classes: Vec<super::dag_coverage::DagClassKey>,
    pub(super) context: crate::isarch::isa::ContextBucketKey,
    #[allow(dead_code)]
    hw_mut_failures: BTreeMap<MutationOperator, usize>,
    selections: usize,
    children_executed: usize,
    children_novel_buckets: usize,
    children_vector_gain: [f64; CORE_SUBSPACE_COUNT],
    children_known_bugs: usize,
    children_new_disagreements: usize,
}

pub(super) fn is_hardware_only_sample(sample: &Sample) -> bool {
    matches!(
        &sample.terminal,
        isla_lib::executor::samples::Terminal::SailException { throw_location }
            if throw_location == "hardware_only"
    )
}

#[cfg(feature = "fuzz-shadow")]
impl<B: BV> super::shadow::ChainQuery<'_, '_, B> {
    /// 从已认证的单指令父样本前向追加，在完整路径池中认证整链。
    pub fn synthesize_chained_sequence(
        &mut self,
        parent: isla_lib::executor::samples::JudgedSample,
        rng: &mut impl RngCore,
        smt_timeout: Duration,
    ) -> Result<
        (isla_lib::executor::samples::JudgedSample, Vec<super::DagClassKey>),
        super::shadow::ShadowSynthesizeOutcome,
    > {
        assert!(parent.sample.shadow.is_none() && parent.guard_unique && parent.post_unique);
        if let Some(error) = &self.facts_error {
            return Err(match CertifyOutcome::<()>::from_error(error.clone()) {
                Err(CertifyFatal::Stopped) => ShadowSynthesizeOutcome::Cancelled,
                Err(error) => ShadowSynthesizeOutcome::SolverError(format!("{error:?}")),
                Ok(CertifyOutcome::Unknown(_)) => ShadowSynthesizeOutcome::Unknown,
                _ => unreachable!(),
            });
        }
        let outcome = self.catalog.synthesize_chained_sequence(
            &parent.sample,
            0,
            Default::default(),
            self.target,
            self.shared,
            self.isa,
            rng,
            &self.paths,
            Solvers::Scan(&mut self.context),
            &mut Default::default(),
            smt_timeout,
        );
        let super::shadow::ShadowSynthesizeOutcome::Synthesized(mut candidate, spec, false, _) = outcome else {
            return Err(outcome);
        };
        candidate.shadow = Some(spec);
        use super::shadow::ShadowSynthesizeOutcome;
        match self.certify_with_steps(&candidate, super::Classification::Certified) {
            Ok(CertifyOutcome::Accepted(row)) => Ok(row),
            Ok(CertifyOutcome::Rejected(_)) => Err(ShadowSynthesizeOutcome::NoCandidate),
            Ok(CertifyOutcome::Unknown(_)) => Err(ShadowSynthesizeOutcome::Unknown),
            Err(CertifyFatal::Stopped) => Err(ShadowSynthesizeOutcome::Cancelled),
            Err(error) => Err(ShadowSynthesizeOutcome::SolverError(format!("{error:?}"))),
        }
    }

    /// 与提交线程共用已认证样本的类号绑定、后缀解析与语料条目构造。
    pub fn corpus_entry(
        &self,
        judged: &isla_lib::executor::samples::JudgedSample,
        classes: &[super::DagClassKey],
    ) -> (ClassIdentity, CorpusEntry) {
        let mut sample = judged.sample.clone();
        let mut row = super::classifier::classification_row(judged, &sample.clause_id, classes);
        let identity = bind_class(self.directory, self.scenario, &mut sample, &mut row);
        let steps = super::dag_coverage::parse_chain_step_classes(&row);
        (identity, CorpusEntry::admitted(sample, format!("mutant:{}", judged.sample_id), "shadow", true, 0, &steps))
    }
}

/// 提交线程实际使用的认证结果。主路径与后缀都来自同一份整链证明。
pub struct ChainSubmission {
    pub identity: ClassIdentity,
    pub sample: Sample,
    pub certificate: Value,
    pub payload_chain_classes: Vec<super::DagClassKey>,
}

#[cfg(feature = "fuzz-shadow")]
impl ChainSubmission {
    pub fn payload_classes(&self) -> Vec<super::DagClassKey> {
        super::dag_coverage::collect_payload_classes(Some(&self.identity), &self.payload_chain_classes)
    }
}

/// 消费整链判定及有序后缀类。认领与提交共用绑定后的样本和主路径签名。
pub fn prepare_chain_submission(
    directory: &Directory,
    scenario: &str,
    judged: &isla_lib::executor::samples::JudgedSample,
    classes: &[super::DagClassKey],
    claim: impl FnOnce(&Sample, u64) -> bool,
) -> Option<ChainSubmission> {
    let mut sample = judged.sample.clone();
    assert!(judged.guard_unique && judged.post_unique, "整链证明缺少唯一性");
    assert_eq!(judged.path_signature, sample.path_signature, "整链主路径签名不一致");
    let spec = sample.shadow.as_ref().expect("整链证明缺少后缀");
    assert!(spec.chain_is_certified(), "提交的整链必须已认证并可安装");
    assert_eq!(spec.chained_suffix.len(), classes.len(), "整链后缀和载荷类数量不同");
    let mut certificate = super::classifier::classification_row(judged, &sample.clause_id, classes);
    let identity = bind_class(directory, scenario, &mut sample, &mut certificate);
    if !claim(&sample, identity.path_signature) {
        return None;
    }
    Some(ChainSubmission { identity, sample, certificate, payload_chain_classes: classes.to_vec() })
}

fn bind_class(directory: &Directory, scenario: &str, sample: &mut Sample, row: &mut Value) -> ClassIdentity {
    let identity = directory.identity(scenario, row);
    sample.class_id = directory.classes.get(&identity).map(|(id, _)| *id);
    row["sample"]["class_id"] = json!(sample.class_id);
    super::io::canonical_coordinates(row);
    identity
}

impl CorpusEntry {
    pub fn payload_classes(&self, identity: &ClassIdentity) -> Vec<super::DagClassKey> {
        super::dag_coverage::collect_payload_classes(Some(identity), &self.chain_step_classes)
    }

    fn admitted(
        sample: Sample,
        input_id: String,
        origin: &'static str,
        eligible: bool,
        credit: usize,
        steps: &[super::DagClassKey],
    ) -> Self {
        let mut entry = Self::new(sample, input_id, origin, ShadowSlots::Unreplayable, eligible);
        if entry.sample.shadow.as_ref().is_some_and(|spec| spec.chain_is_certified()) {
            entry.chain_credit = credit;
            entry.chain_step_classes = steps.to_vec();
        }
        entry
    }

    fn configure_shadow(&mut self, dead_enabled: bool, limit: usize, isa: Option<&dyn crate::isarch::isa::Isa>) {
        if !dead_enabled && matches!(self.slots, ShadowSlots::FlushSlots(_)) {
            self.slots = ShadowSlots::ChainedOnly;
        }
        #[cfg(feature = "fuzz-shadow")]
        {
            self.chain_available = isa.is_some_and(|isa| {
                super::shadow::can_prepend_anchor(&self.sample, limit, true, self.chain_credit, isa)
            });
            self.forward_chain_available = isa
                .is_some_and(|isa| super::shadow::can_extend_chain(&self.sample, limit, true, self.chain_credit, isa));
        }
        #[cfg(not(feature = "fuzz-shadow"))]
        {
            let _ = (limit, isa);
            self.chain_available = false;
            self.forward_chain_available = false;
        }
    }

    fn forward_chain_eligible(&self) -> bool {
        self.smt_parent_eligible
            && !matches!(self.slots, ShadowSlots::Unreplayable)
            && self.forward_chain_available
            && self.forward_chain_failures < SHADOW_EXHAUST_LIMIT
    }

    fn prepend_chain_eligible(&self) -> bool {
        self.smt_parent_eligible
            && !matches!(self.slots, ShadowSlots::Unreplayable)
            && self.chain_available
            && self.prepend_chain_failures < SHADOW_EXHAUST_LIMIT
    }

    fn shadow_choices(&self) -> (bool, bool) {
        if !self.smt_parent_eligible || matches!(self.slots, ShadowSlots::Unreplayable) {
            return (false, false);
        }
        (
            matches!(self.slots, ShadowSlots::FlushSlots(_)) && self.shadow_failures < SHADOW_EXHAUST_LIMIT,
            self.prepend_chain_eligible() || self.forward_chain_eligible(),
        )
    }

    fn choose_shadow_with(slots: ShadowSlots, choices: (bool, bool), rng: &mut impl RngCore) -> ShadowAttempt {
        match (slots, choices) {
            (ShadowSlots::FlushSlots(slots), (true, chained)) if !chained || rng.next_u64() % 2 == 0 => {
                ShadowAttempt::Dead(slots)
            }
            (_, (_, true)) => ShadowAttempt::Chained,
            _ => panic!("没有可用阴影算子"),
        }
    }

    #[cfg(test)]
    fn choose_shadow(&self, rng: &mut impl RngCore) -> ShadowAttempt {
        Self::choose_shadow_with(self.slots, self.shadow_choices(), rng)
    }

    fn failures(&mut self, attempt: ShadowAttempt, prepend: bool) -> &mut usize {
        match attempt {
            ShadowAttempt::Dead(_) => &mut self.shadow_failures,
            ShadowAttempt::Chained if prepend => &mut self.prepend_chain_failures,
            ShadowAttempt::Chained => &mut self.forward_chain_failures,
        }
    }

    fn new(
        sample: Sample,
        input_id: String,
        origin: &'static str,
        slots: ShadowSlots,
        smt_parent_eligible: bool,
    ) -> Self {
        Self {
            sample: Arc::new(sample),
            input_id,
            origin,
            slots,
            smt_parent_eligible,
            born_from_near: false,
            last_jump_near: false,
            stale_near_streak: 0,
            seed_direct_sent: false,
            shadow_failures: 0,
            forward_chain_failures: 0,
            prepend_chain_failures: 0,
            chain_available: false,
            forward_chain_available: false,
            forward_chain_probed: false,
            chain_credit: 0,
            chain_step_classes: Vec::new(),
            context: crate::isarch::isa::ContextBucketKey::default(),
            hw_mut_failures: BTreeMap::new(),
            selections: 0,
            children_executed: 0,
            children_novel_buckets: 0,
            children_vector_gain: [0.0; CORE_SUBSPACE_COUNT],
            children_known_bugs: 0,
            children_new_disagreements: 0,
        }
    }
}

#[derive(Default)]
struct CorpusLineage {
    entries: usize,
    entries_selected: usize,
    total_selections: usize,
    children_executed: usize,
    children_novel_buckets: usize,
    children_known_bugs: usize,
    children_new_disagreements: usize,
}

fn write_corpus_lineage(output: &Path, entries: &[Vec<CorpusEntry>]) {
    let mut origins = BTreeMap::<&str, CorpusLineage>::new();
    for entry in entries.iter().flatten() {
        let lineage = origins.entry(entry.origin).or_default();
        lineage.entries += 1;
        lineage.entries_selected += usize::from(entry.selections > 0);
        lineage.total_selections += entry.selections;
        lineage.children_executed += entry.children_executed;
        lineage.children_novel_buckets += entry.children_novel_buckets;
        lineage.children_known_bugs += entry.children_known_bugs;
        lineage.children_new_disagreements += entry.children_new_disagreements;
    }
    super::io::write_json(
        &output.join("corpus-lineage.json"),
        &json!({"origins":origins.into_iter().map(|(origin, lineage)| json!({
            "origin":origin,
            "entries":lineage.entries,
            "entries_selected":lineage.entries_selected,
            "total_selections":lineage.total_selections,
            "children_executed":lineage.children_executed,
            "children_novel_buckets":lineage.children_novel_buckets,
            "children_known_bugs":lineage.children_known_bugs,
            "children_new_disagreements":lineage.children_new_disagreements,
        })).collect::<Vec<_>>() }),
    );
}

fn neighbors_in_targets(
    parent: &ClassIdentity,
    targets: &[usize],
    classes: &[ClassIdentity],
    hits: &[usize],
) -> Vec<usize> {
    assert_eq!(classes.len(), hits.len());
    let mut candidates = targets
        .iter()
        .copied()
        .filter(|&index| &classes[index] != parent)
        .map(|index| {
            let key = &classes[index];
            assert_eq!(parent.guard_vector.len(), key.guard_vector.len());
            (
                parent.guard_vector.bytes().zip(key.guard_vector.bytes()).filter(|(a, b)| a != b).count(),
                hits[index],
                index,
            )
        })
        .collect::<Vec<_>>();
    candidates.sort();
    candidates.into_iter().map(|(_, _, index)| index).collect()
}

#[cfg(test)]
pub(super) fn neighbors(parent: &ClassIdentity, classes: &[ClassIdentity], hits: &[usize]) -> Vec<usize> {
    let targets: Vec<usize> =
        classes.iter().enumerate().filter_map(|(i, key)| (key.path_key() == parent.path_key()).then_some(i)).collect();
    neighbors_in_targets(parent, &targets, classes, hits)
}

#[cfg(test)]
fn targets_by_path(classes: &[ClassIdentity]) -> BTreeMap<(&str, u64), Vec<usize>> {
    let mut targets = BTreeMap::<_, Vec<_>>::new();
    for (index, class) in classes.iter().enumerate() {
        targets.entry(class.path_key()).or_default().push(index);
    }
    targets
}

struct RoundEligibility<'a> {
    options: &'a Options,
    control_classes: &'a BTreeSet<usize>,
    quota: Option<usize>,
    enabled_ops: &'a [MutationOperator],
}

struct RoundProgress {
    active: Vec<bool>,
    in_flight: Vec<usize>,
    served: Vec<bool>,
    completed: usize,
    needs_refresh: bool,
}

impl RoundProgress {
    fn new(classes: usize) -> Self {
        Self {
            active: vec![true; classes],
            in_flight: vec![0; classes],
            served: vec![false; classes],
            completed: 0,
            needs_refresh: true,
        }
    }

    fn complete(&mut self, class: usize) {
        self.served[class] = true;
        self.advance();
    }

    fn advance(&mut self) {
        if self.served.iter().any(|served| *served)
            && self
                .served
                .iter()
                .enumerate()
                .all(|(class, &served)| served || (!self.active[class] && self.in_flight[class] == 0))
        {
            self.completed += 1;
            self.served.fill(false);
        }
    }
}

struct StopProgress {
    completed: usize,
    bugs: usize,
    stalled: usize,
    consecutive_invalid: usize,
    last_progress: Instant,
}

impl StopProgress {
    fn new(now: Instant) -> Self {
        Self { completed: 0, bugs: 0, stalled: 0, consecutive_invalid: 0, last_progress: now }
    }
    fn invalid_attempt(&mut self) {
        self.consecutive_invalid += 1;
    }
    fn record(&mut self, covered: bool, bug: bool, now: Instant) {
        self.consecutive_invalid = 0;
        self.completed += 1;
        self.bugs += usize::from(bug);
        if covered || bug {
            self.stalled = 0;
            self.last_progress = now;
        } else {
            self.stalled += 1;
        }
    }
    fn reason(
        &self,
        max_rounds: Option<usize>,
        stop_on_bugs: Option<usize>,
        stall_samples: Option<usize>,
        stall_seconds: Option<usize>,
        rounds: usize,
        now: Instant,
    ) -> Option<&'static str> {
        // 只限制连续无效的差分尝试，避免全不可回放的对照流永不结束。
        if self.consecutive_invalid >= 1024 {
            Some("consecutive-invalid-attempts")
        } else if max_rounds.is_some_and(|limit| rounds >= limit) {
            Some("max-rounds")
        } else if stop_on_bugs.is_some_and(|limit| self.bugs >= limit) {
            Some("stop-on-bugs")
        } else if stall_samples.is_some_and(|limit| self.stalled >= limit) {
            Some("stall-samples")
        } else if stall_seconds
            .is_some_and(|limit| now.duration_since(self.last_progress) >= Duration::from_secs(limit as u64))
        {
            Some("stall-seconds")
        } else {
            None
        }
    }
}

type MutationKey = (usize, usize, usize, MutationOperator);

const LAZY_RETRY_BASE_IN_FLIGHT: usize = 2;

#[cfg(test)]
fn test_lazy_deferred_modes() -> &'static Mutex<BTreeMap<String, u8>> {
    static MODES: std::sync::OnceLock<Mutex<BTreeMap<String, u8>>> = std::sync::OnceLock::new();
    MODES.get_or_init(|| Mutex::new(BTreeMap::new()))
}

#[cfg(test)]
fn test_certify_timeouts() -> &'static Mutex<BTreeMap<String, Vec<Duration>>> {
    static TIMEOUTS: std::sync::OnceLock<Mutex<BTreeMap<String, Vec<Duration>>>> = std::sync::OnceLock::new();
    TIMEOUTS.get_or_init(|| Mutex::new(BTreeMap::new()))
}

struct Schedule {
    classes: Vec<ClassIdentity>,
    initial_classes_len: usize,
    class_index: BTreeMap<ClassIdentity, usize>,
    class_ids: Vec<usize>,
    targets_by_path: BTreeMap<(String, u64), Vec<usize>>,
    guard_vectors_by_path: BTreeMap<(String, u64), Vec<String>>,
    path_key_to_idx: BTreeMap<(String, u64), usize>,
    clause_to_paths: BTreeMap<String, Vec<usize>>,
    path_num_guards: Vec<usize>,
    executable_paths: Vec<usize>,
    total_solved_paths: usize,
    seeded_paths_count: usize,
    path_hits: Vec<usize>,
    path_mutant_hits: Vec<usize>,
    path_exhausted: Vec<bool>,
    unexhausted_paths_count: usize,
    lazy_prestate: bool,
    lazy_seed_queue: VecDeque<usize>,
    lazy_retry_queue: VecDeque<usize>,
    lazy_retry_enqueued: BTreeSet<usize>,
    lazy_in_flight: usize,
    lazy_retry_in_flight: usize,
    lazy_round_progressed: bool,
    path_priors: Vec<SemanticPriorClass>,
    class_priors: Vec<SemanticPriorClass>,
    prior_tracker: SemanticPriorTracker,
    unvisited_near_exhausted: BTreeSet<(usize, String)>,
    all_near_exhausted: BTreeSet<(usize, String)>,
    all_far_exhausted: BTreeSet<(usize, String)>,
    dag_guided_sched: bool,
    within_class_dispatches: usize,
    near_jump_dispatches: usize,
    far_jump_dispatches: usize,
    hscheduler_throttled_pulls: usize,
    shadow_inherits: usize,
    dynamic_classes_admitted: BTreeSet<usize>,
    entries: Vec<Vec<CorpusEntry>>,
    keys: BTreeSet<u128>,
    candidates: BTreeSet<u128>,
    feedback: FeedbackState,
    hits: Vec<usize>,
    class_vector_gain: Vec<[f64; CORE_SUBSPACE_COUNT]>,
    last_vector_gain_round: Vec<usize>,
    /// 每个类实际完成回传的变异尝试次数（用于停滞衰减判定；在途未完成不计入）。
    class_completed_attempts: Vec<usize>,
    findings: Vec<(bool, bool)>,
    weighted: Option<FeedbackScheduler>,
    baseline: ReplayScheduler,
    attempts: u64,
    pending: usize,
    generating: BTreeSet<MutationKey>,
    exhausted: BTreeSet<MutationKey>,
    rounds: RoundProgress,
    progress: StopProgress,
    /// 正式认证并进入 SMT 语料（corpus.jsonl）的接纳计数。
    admitted: usize,
    /// 硬件专用归档语料（hardware-only-corpus.jsonl）的接纳计数（不进入正式恢复）。
    hw_only_admitted: usize,
    dag_coverage: super::dag_coverage::DagCoverageTracker,
    shadow_enabled: bool,
    dead_enabled: bool,
    chain_limit: usize,
    prepend_enabled: bool,
    #[cfg(feature = "fuzz-shadow")]
    prefix_chain_percent: u64,
    #[cfg(feature = "fuzz-shadow")]
    prepend_attempts: usize,
    #[cfg(feature = "fuzz-shadow")]
    prepend_successes: usize,
    #[cfg(feature = "fuzz-shadow")]
    forward_attempts: usize,
    #[cfg(feature = "fuzz-shadow")]
    forward_successes: usize,
    #[cfg(feature = "fuzz-drvfuzz")]
    drvfuzz_mode: super::drvfuzz::DrvFuzzMode,
    #[cfg(feature = "fuzz-drvfuzz")]
    drvfuzz_transitions: super::drvfuzz::TransitionTracker,
    #[cfg(feature = "fuzz-divefuzz")]
    divefuzz_mode: super::divefuzz::DiveFuzzMode,
    #[cfg(feature = "fuzz-divefuzz")]
    divefuzz_cache: super::divefuzz::StatefulXORCache,
    #[cfg(feature = "fuzz-mab")]
    mab: super::mab::MabScheduler,
    #[cfg(feature = "fuzz-simfuzz")]
    simfuzz_mode: super::simfuzz::SimFuzzMode,
    #[cfg(feature = "fuzz-simfuzz")]
    simfuzz_tracker: super::simfuzz::SimFuzzTracker,
}

impl Schedule {
    fn new(entries: Vec<Vec<CorpusEntry>>, feedback: FeedbackState, weighted: bool, now: Instant) -> Self {
        let classes = entries.len();
        let keys = entries.iter().flatten().map(|entry| corpus::input_key(&entry.sample)).collect();
        Self {
            classes: Vec::new(),
            initial_classes_len: classes,
            class_index: BTreeMap::new(),
            class_ids: Vec::new(),
            targets_by_path: BTreeMap::new(),
            guard_vectors_by_path: BTreeMap::new(),
            path_key_to_idx: BTreeMap::new(),
            clause_to_paths: BTreeMap::new(),
            path_num_guards: Vec::new(),
            executable_paths: Vec::new(),
            total_solved_paths: 0,
            seeded_paths_count: 0,
            path_hits: Vec::new(),
            path_mutant_hits: Vec::new(),
            path_exhausted: Vec::new(),
            unexhausted_paths_count: 0,
            lazy_prestate: false,
            lazy_seed_queue: VecDeque::new(),
            lazy_retry_queue: VecDeque::new(),
            lazy_retry_enqueued: BTreeSet::new(),
            lazy_in_flight: 0,
            lazy_retry_in_flight: 0,
            lazy_round_progressed: false,
            path_priors: Vec::new(),
            class_priors: vec![SemanticPriorClass::PlainAlu; classes],
            prior_tracker: SemanticPriorTracker::new(false),
            unvisited_near_exhausted: BTreeSet::new(),
            all_near_exhausted: BTreeSet::new(),
            all_far_exhausted: BTreeSet::new(),
            dag_guided_sched: false,
            within_class_dispatches: 0,
            near_jump_dispatches: 0,
            far_jump_dispatches: 0,
            hscheduler_throttled_pulls: 0,
            shadow_inherits: 0,
            dynamic_classes_admitted: BTreeSet::new(),
            entries,
            candidates: BTreeSet::new(),
            keys,
            feedback,
            hits: vec![0; classes],
            class_vector_gain: vec![[0.0; CORE_SUBSPACE_COUNT]; classes],
            last_vector_gain_round: vec![0; classes],
            class_completed_attempts: vec![0; classes],
            findings: vec![(false, false); classes],
            weighted: weighted.then(|| FeedbackScheduler::new(vec![1.0; classes])),
            baseline: ReplayScheduler::round_robin(classes),
            attempts: 0,
            pending: 0,
            generating: BTreeSet::new(),
            exhausted: BTreeSet::new(),
            rounds: RoundProgress::new(classes),
            progress: StopProgress::new(now),
            admitted: 0,
            hw_only_admitted: 0,
            dag_coverage: super::dag_coverage::DagCoverageTracker::default(),
            shadow_enabled: false,
            dead_enabled: false,
            chain_limit: 0,
            prepend_enabled: false,
            #[cfg(feature = "fuzz-shadow")]
            prefix_chain_percent: 0,
            #[cfg(feature = "fuzz-shadow")]
            prepend_attempts: 0,
            #[cfg(feature = "fuzz-shadow")]
            prepend_successes: 0,
            #[cfg(feature = "fuzz-shadow")]
            forward_attempts: 0,
            #[cfg(feature = "fuzz-shadow")]
            forward_successes: 0,
            #[cfg(feature = "fuzz-drvfuzz")]
            drvfuzz_mode: super::drvfuzz::DrvFuzzMode::Off,
            #[cfg(feature = "fuzz-drvfuzz")]
            drvfuzz_transitions: super::drvfuzz::TransitionTracker::new(),
            #[cfg(feature = "fuzz-divefuzz")]
            divefuzz_mode: super::divefuzz::DiveFuzzMode::Off,
            #[cfg(feature = "fuzz-divefuzz")]
            divefuzz_cache: super::divefuzz::StatefulXORCache::new(),
            #[cfg(feature = "fuzz-mab")]
            mab: super::mab::MabScheduler::new(super::mab::MabMode::Off, 0),
            #[cfg(feature = "fuzz-simfuzz")]
            simfuzz_mode: super::simfuzz::SimFuzzMode::Off,
            #[cfg(feature = "fuzz-simfuzz")]
            simfuzz_tracker: super::simfuzz::SimFuzzTracker::default(),
        }
    }

    pub(super) fn init_classes(&mut self, initial: &[ClassIdentity], directory: &Directory) {
        self.classes = initial.to_vec();
        self.initial_classes_len = initial.len();
        self.class_index.clear();
        self.class_ids.clear();
        self.targets_by_path.clear();
        self.guard_vectors_by_path.clear();
        for (idx, class) in initial.iter().enumerate() {
            self.class_index.insert(class.clone(), idx);
            let pkey = (class.clause_id.clone(), class.path_signature);
            self.class_ids.push(directory.classes[class].0);
            self.targets_by_path.entry(pkey.clone()).or_default().push(idx);
            let gvs = self.guard_vectors_by_path.entry(pkey.clone()).or_default();
            if !gvs.contains(&class.guard_vector) {
                gvs.push(class.guard_vector.clone());
            }
        }
    }

    pub(super) fn init_dag(&mut self, dag: &super::path_jump::DagCatalog, directory: &Directory) {
        self.total_solved_paths = dag.paths.len();
        self.path_key_to_idx = dag.by_key.clone();
        self.clause_to_paths = dag.by_clause.clone();
        self.path_num_guards = dag.paths.iter().map(|m| m.num_guards).collect();
        self.executable_paths = dag.executable_indices.clone();
        self.path_hits = vec![0; dag.paths.len()];
        self.path_mutant_hits = vec![0; dag.paths.len()];
        self.path_exhausted = dag.paths.iter().map(|m| !m.executable).collect();
        self.unexhausted_paths_count = dag.executable_indices.len();
        let mut seeded_paths = BTreeSet::new();
        for class in directory.classes.keys() {
            if let Some(&pidx) = dag.by_key.get(&(class.clause_id.clone(), class.path_signature)) {
                self.path_hits[pidx] += 1;
                seeded_paths.insert(pidx);
            }
        }
        self.seeded_paths_count = seeded_paths.len();
    }

    pub(super) fn init_path_priors<B: BV>(
        &mut self,
        paths: &[ResidentPath<B>],
        isa: Option<&dyn crate::isarch::isa::Isa>,
    ) {
        self.path_priors = paths.iter().map(|p| SemanticPriorClass::classify_path(p, isa)).collect();
        for (idx, class) in self.classes.iter().enumerate() {
            if let Some(&pidx) = self.path_key_to_idx.get(&(class.clause_id.clone(), class.path_signature)) {
                if let Some(&p_prior) = self.path_priors.get(pidx) {
                    self.class_priors[idx] = self.class_priors[idx].combine(p_prior);
                }
            }
        }
    }

    pub(super) fn ensure_class(&mut self, identity: &ClassIdentity) -> (usize, bool) {
        if let Some(&idx) = self.class_index.get(identity) {
            return (idx, false);
        }
        let new_idx = self.classes.len();
        self.classes.push(identity.clone());
        self.class_index.insert(identity.clone(), new_idx);
        let pkey = (identity.clause_id.clone(), identity.path_signature);
        let targets = self.targets_by_path.entry(pkey.clone()).or_default();
        let next = targets
            .iter()
            .map(|&idx| self.class_ids[idx])
            .max()
            .map_or(0, |id| id.checked_add(1).expect("路径内类号耗尽"));
        self.class_ids.push(next);
        targets.push(new_idx);
        let path_class_count = targets.len();
        let gvs = self.guard_vectors_by_path.entry(pkey.clone()).or_default();
        if !gvs.contains(&identity.guard_vector) {
            gvs.push(identity.guard_vector.clone());
        }
        self.entries.push(Vec::new());
        self.hits.push(0);
        let init_prior =
            self.path_key_to_idx.get(&pkey).and_then(|&pidx| self.path_priors.get(pidx).copied()).unwrap_or_default();
        self.class_priors.push(init_prior);
        self.class_vector_gain.push([0.0; CORE_SUBSPACE_COUNT]);
        self.last_vector_gain_round.push(self.rounds.completed);
        self.class_completed_attempts.push(0);
        self.findings.push((false, false));
        self.rounds.active.push(false);
        self.rounds.in_flight.push(0);
        self.rounds.served.push(false);
        if let Some(weighted) = &mut self.weighted {
            weighted.grow(2.0 / (path_class_count as f64).sqrt());
        }
        self.baseline.grow_round_robin(self.classes.len());
        (new_idx, true)
    }

    fn pop_lazy_seed(&mut self) -> Option<usize> {
        while let Some(pidx) = self.lazy_seed_queue.pop_front() {
            if self.path_hits.get(pidx).copied().unwrap_or(0) == 0
                && !self.path_exhausted.get(pidx).copied().unwrap_or(false)
            {
                return Some(pidx);
            }
        }
        None
    }

    fn pop_lazy_retry(&mut self) -> Option<usize> {
        while let Some(pidx) = self.lazy_retry_queue.pop_front() {
            if self.path_hits.get(pidx).copied().unwrap_or(0) == 0
                && !self.path_exhausted.get(pidx).copied().unwrap_or(false)
            {
                return Some(pidx);
            }
        }
        None
    }

    fn has_lazy_pending(&self) -> bool {
        !self.lazy_seed_queue.is_empty() || !self.lazy_retry_queue.is_empty() || self.lazy_in_flight != 0
    }

    pub(super) fn targets_for_class(&self, class_idx: usize) -> Vec<usize> {
        let Some(base) = self.classes.get(class_idx) else {
            return vec![class_idx];
        };
        self.targets_by_path
            .get(&(base.clause_id.clone(), base.path_signature))
            .cloned()
            .unwrap_or_else(|| vec![class_idx])
    }

    fn class_context_rarity_boost(&self, index: usize, class: &ClassIdentity) -> f64 {
        let Some(model) = self.feedback.model.as_ref() else {
            return 1.0;
        };
        let path_key = class.path_key();
        self.entries[index]
            .iter()
            .map(|entry| model.context_rarity_boost(path_key, &entry.context))
            .fold(1.0f64, f64::max)
    }

    fn entry_context_rarity_boost(&self, parent: usize, entry: usize) -> f64 {
        let Some(model) = self.feedback.model.as_ref() else {
            return 1.0;
        };
        let entry_ctx = &self.entries[parent][entry].context;
        if entry_ctx.is_empty() {
            return 1.0;
        }
        let class = self.classes.get(parent).expect("调度父类索引必须存在于类表中");
        model.context_rarity_boost(class.path_key(), entry_ctx)
    }

    fn schedule_mutation(
        &mut self,
        key: MutationKey,
        attempt: u64,
        rng: &rand_chacha::ChaCha8Rng,
        #[cfg(feature = "fuzz-mab")] mab_arm: Option<super::mab::MutationArm>,
    ) -> (Scheduled, Option<usize>, Option<MutationKey>) {
        let (parent, entry, target, operator) = key;
        let base = &self.classes[parent];
        let target_identity = self.classes[target].clone();
        let item = &mut self.entries[parent][entry];
        item.selections += 1;
        let sample = &item.sample;
        let (op, form) = if target == parent { ("A", "within_class") } else { ("B", "neighbor") };
        #[allow(unused_mut)]
        let mut record = json!({
            "sample_id": attempt, "operator": op, "form": form,
            "parent_sample_id": sample.sample_id, "parent_clause_id": base.clause_id,
            "parent_path_signature": base.path_signature, "parent_class_id": sample.class_id,
            "parent_corpus_entry": {"identity": base, "input_id": item.input_id},
            "target_identity": target_identity,
        });
        #[cfg(feature = "fuzz-mab")]
        if let Some(arm) = mab_arm {
            record["mab_arm"] = json!(arm.as_str());
        }
        let scheduled = Scheduled::Mutation {
            job: Job { parent: sample.clone(), record, rng: rng.clone() },
            parent_entry: (parent, entry),
            target_index: target,
            target_identity,
            operator,
            #[cfg(feature = "fuzz-mab")]
            mab_arm,
        };
        (scheduled, Some(parent), Some(key))
    }

    fn select_path_jump_entry(&self, parent: usize, feedback_none: bool, dag_available: bool) -> Option<usize> {
        let candidates: Vec<usize> = (0..self.entries[parent].len())
            .filter(|&entry| {
                let key = (parent, entry, parent, MutationOperator::Smt);
                self.entries[parent][entry].smt_parent_eligible
                    && (dag_available
                        || self.shadow_eligible(parent, entry, self.shadow_enabled)
                        || !self.exhausted.contains(&key) && !self.generating.contains(&key))
            })
            .collect();
        self.rank_parent_candidates(parent, candidates, feedback_none, true)
    }

    /// FineGrainedFuzz (DATE'26) 启发式：零 RTL 插桩下的 Sail-DAG 逆命中稀有度（$H_{\text{freq}}$）
    /// 与未探索邻近守卫/兄弟路径边界密度（$H_{\text{dep}}$）联合能量乘子。
    fn dag_rarity_proximity_multiplier(&self, index: usize, class: &ClassIdentity) -> f64 {
        if !self.dag_guided_sched {
            return 1.0;
        }
        let pkey = (class.clause_id.clone(), class.path_signature);
        let pidx = self.path_key_to_idx.get(&pkey).copied();
        let class_hits = self.hits.get(index).copied().unwrap_or(0) as f64;
        let path_hits = pidx.and_then(|i| self.path_mutant_hits.get(i).copied()).unwrap_or(0) as f64;
        let h_freq = 0.5 / (1.0 + class_hits) + 0.5 / (1.0 + path_hits);

        let unhit_siblings = self.clause_to_paths.get(&class.clause_id).map_or(0, |sibs| {
            sibs.iter()
                .copied()
                .filter(|&s| Some(s) != pidx && !self.path_exhausted[s] && self.path_hits[s] == 0)
                .count()
        });
        let unexplored_guards = pidx.map_or(0, |i| {
            if self.unvisited_near_exhausted.contains(&(i, class.guard_vector.clone())) {
                0
            } else {
                let discovered = self.guard_vectors_by_path.get(&pkey).map_or(0, Vec::len);
                self.path_num_guards[i].saturating_sub(discovered.saturating_sub(1))
            }
        });
        let frontier = (unhit_siblings + unexplored_guards).min(16);
        let h_dep = (frontier as f64) / 8.0 / (1.0 + path_hits);
        1.0 + 1.5 * h_freq + h_dep
    }

    pub(super) fn record_class_vector_gain(&mut self, class: usize, gain: &[f64; CORE_SUBSPACE_COUNT], new_bug: bool) {
        let mut any = new_bug;
        for (dst, &g) in self.class_vector_gain[class].iter_mut().zip(gain) {
            if g > 0.0 {
                *dst += g;
                any = true;
            }
        }
        if any {
            self.last_vector_gain_round[class] = self.rounds.completed;
        }
    }

    /// 在某父类的变异结果实际完成回传时调用：
    /// 首次完成（`0 -> 1`）时以当前 `rounds.completed` 锚定停滞起点，避免首次在途期间被提前衰减。
    pub(super) fn record_class_attempt_completed(&mut self, class: usize) {
        if let Some(slot) = self.class_completed_attempts.get_mut(class) {
            if *slot == 0 {
                self.last_vector_gain_round[class] = self.rounds.completed;
            }
            *slot = slot.saturating_add(1);
        }
    }

    fn compute_class_score(&self, index: usize, class: &ClassIdentity) -> f64 {
        #[cfg(feature = "fuzz-drvfuzz")]
        let drvfuzz_only = self.drvfuzz_mode.is_only();
        #[cfg(not(feature = "fuzz-drvfuzz"))]
        let drvfuzz_only = false;
        #[cfg(feature = "fuzz-divefuzz")]
        let divefuzz_only = self.divefuzz_mode.is_only();
        #[cfg(not(feature = "fuzz-divefuzz"))]
        let divefuzz_only = false;
        #[cfg(feature = "fuzz-simfuzz")]
        let simfuzz_only = self.simfuzz_mode.is_only();
        #[cfg(not(feature = "fuzz-simfuzz"))]
        let simfuzz_only = false;
        let (known, unknown) = self.findings[index];
        let score = if simfuzz_only {
            #[cfg(feature = "fuzz-simfuzz")]
            {
                self.simfuzz_tracker.class_energy(index)
            }
            #[cfg(not(feature = "fuzz-simfuzz"))]
            {
                1.0
            }
        } else if divefuzz_only {
            #[cfg(feature = "fuzz-divefuzz")]
            {
                self.divefuzz_cache.class_energy(index)
            }
            #[cfg(not(feature = "fuzz-divefuzz"))]
            {
                1.0
            }
        } else if drvfuzz_only {
            1.0
        } else {
            let base = self.feedback.model.as_ref().map_or(1.0, |model| model.score(class, known, unknown));
            let context_boost = self.class_context_rarity_boost(index, class);
            #[cfg(feature = "fuzz-divefuzz")]
            let mult =
                if self.divefuzz_mode.is_hybrid() { self.divefuzz_cache.class_energy_multiplier(index) } else { 1.0 };
            #[cfg(not(feature = "fuzz-divefuzz"))]
            let mult = 1.0;
            #[cfg(feature = "fuzz-simfuzz")]
            let sim_mult =
                if self.simfuzz_mode.is_hybrid() { self.simfuzz_tracker.class_energy_multiplier(index) } else { 1.0 };
            #[cfg(not(feature = "fuzz-simfuzz"))]
            let sim_mult = 1.0;
            base * context_boost * mult * sim_mult
        };
        let dag_boost = self.dag_rarity_proximity_multiplier(index, class);
        if self.feedback.mode.is_vector() && !simfuzz_only && !divefuzz_only && !drvfuzz_only {
            // 向量模式收口为清晰三要素：
            // 1. 单一动态反馈 vec_mult * decay；
            // 2. 轻量拓扑引导 dag_boost；
            // 3. 动态滑窗语义先验 prior_tracker.weight(cat)（零增益饱和异常在 64 例滑窗内自然退权，有新收益异常保持高权）。
            let prior_boost = if self.prior_tracker.is_enabled() {
                self.prior_tracker.weight(self.class_priors.get(index).copied().unwrap_or_default())
            } else {
                1.0
            };
            let w = self.feedback.dim_weights();
            let direct_energy: f64 = w.iter().zip(&self.class_vector_gain[index]).map(|(wd, gd)| wd * gd).sum();
            let entry_energy: f64 = self.entries[index]
                .iter()
                .map(|entry| {
                    w.iter().zip(&entry.children_vector_gain).map(|(wd, gd)| wd * gd).sum::<f64>()
                        + (entry.children_new_disagreements as f64) * 2.0
                })
                .sum();
            let combined_energy = 0.5 * (direct_energy + entry_energy);
            let (final_score, _decay) = compute_vector_feedback_score(
                score,
                self.class_completed_attempts[index],
                self.rounds.completed,
                self.last_vector_gain_round[index],
                combined_energy,
                dag_boost,
                prior_boost,
            );
            final_score
        } else {
            let flush_boost = if !simfuzz_only
                && !drvfuzz_only
                && !divefuzz_only
                && self.shadow_enabled
                && self.entries[index].iter().any(|e| self.entry_shadow_choices(e) != (false, false))
            {
                2.5
            } else {
                1.0
            };
            let prior_boost = if !simfuzz_only && !divefuzz_only && !drvfuzz_only {
                let cat = self.class_priors.get(index).copied().unwrap_or_default();
                self.prior_tracker.weight(cat)
            } else {
                1.0
            };
            let reward = self.entries[index]
                .iter()
                .map(|entry| entry.children_novel_buckets + entry.children_new_disagreements)
                .sum::<usize>();
            let reward_mult = 1.0 + (reward.min(8) as f64) / 8.0;
            let combined_mult = (reward_mult * flush_boost * dag_boost * prior_boost)
                .clamp(COMBINED_FEEDBACK_MULT_MIN, COMBINED_FEEDBACK_MULT_MAX);
            score * combined_mult
        }
    }

    fn path_class_count(&self, class: &ClassIdentity, active_classes: &[ClassIdentity]) -> usize {
        if !self.targets_by_path.is_empty() {
            self.targets_by_path
                .get(&(class.clause_id.clone(), class.path_signature))
                .map_or(1, |targets| targets.len().max(1))
        } else {
            active_classes.iter().filter(|other| other.path_key() == class.path_key()).count().max(1)
        }
    }

    fn update_class_score(&mut self, index: usize, classes: &[ClassIdentity]) {
        if let Some(model) = self.feedback.model.as_mut() {
            model.round = self.rounds.completed;
        }
        if self.weighted.is_some() {
            let active_classes = if self.classes.is_empty() { classes } else { self.classes.as_slice() };
            let class = &active_classes[index];
            let path_class_count = self.path_class_count(class, active_classes);
            let score = self.compute_class_score(index, class) / (path_class_count as f64).sqrt();
            self.weighted.as_mut().unwrap().set_score(index, score);
        }
    }

    fn update_scores(&mut self, classes: &[ClassIdentity]) {
        if let Some(model) = self.feedback.model.as_mut() {
            model.round = self.rounds.completed;
        }
        if self.weighted.is_some() {
            let active_classes = if self.classes.is_empty() { classes } else { self.classes.as_slice() };
            let mut scores: Vec<f64> = active_classes
                .iter()
                .enumerate()
                .map(|(index, class)| self.compute_class_score(index, class))
                .collect();
            normalize_scores_by_path(active_classes, &mut scores);
            self.weighted.as_mut().unwrap().set_scores(scores);
        }
    }

    fn eligible(&self, parent: usize, entry: usize, target: usize, op: MutationOperator, quota: Option<usize>) -> bool {
        !self.exhausted.contains(&(parent, entry, target, op))
            && (target == parent || quota.is_none_or(|quota| self.hits[target] < quota))
    }

    fn entry_shadow_choices(&self, entry: &CorpusEntry) -> (bool, bool) {
        if !entry.smt_parent_eligible || matches!(entry.slots, ShadowSlots::Unreplayable) {
            return (false, false);
        }
        let dead = matches!(entry.slots, ShadowSlots::FlushSlots(_)) && entry.shadow_failures < SHADOW_EXHAUST_LIMIT;
        let chained = if self.prepend_enabled {
            entry.prepend_chain_eligible() || entry.forward_chain_eligible()
        } else {
            entry.forward_chain_eligible()
        };
        (dead, chained)
    }

    fn shadow_eligible(&self, parent: usize, entry: usize, shadow_enabled: bool) -> bool {
        shadow_enabled && self.entry_shadow_choices(&self.entries[parent][entry]) != (false, false)
    }

    fn rank_parent_candidates(
        &self,
        parent: usize,
        candidates: Vec<usize>,
        feedback_none: bool,
        path_jump: bool,
    ) -> Option<usize> {
        let plain_cost = if path_jump { feedback_none && !self.dag_guided_sched } else { feedback_none };
        if plain_cost {
            return candidates.into_iter().min_by_key(|&idx| (self.entries[parent][idx].selections, idx));
        }
        // 未探条目（selections == 0）始终优先于已探条目；不再用 `0.0 / rarity == 0.0` 抹零退化为盲目 FIFO，
        // 而是按 (同 path_signature 类内已选次数最小, 上下文稀有度最高, 同 path_signature 条目数最小, idx 最小) 排序。
        let unprobed: Vec<usize> =
            candidates.iter().copied().filter(|&idx| self.entries[parent][idx].selections == 0).collect();
        if unprobed.len() == 1 {
            return Some(unprobed[0]);
        }
        if !unprobed.is_empty() {
            let mut path_stats: BTreeMap<u64, (usize, usize)> = BTreeMap::new();
            for entry in &self.entries[parent] {
                let (sel_sum, count) = path_stats.entry(entry.sample.path_signature).or_insert((0, 0));
                *sel_sum = sel_sum.saturating_add(entry.selections);
                *count += 1;
            }
            return unprobed.into_iter().min_by(|&a, &b| {
                let (a_sel, a_cnt) = path_stats[&self.entries[parent][a].sample.path_signature];
                let (b_sel, b_cnt) = path_stats[&self.entries[parent][b].sample.path_signature];
                let a_rarity = self.entry_context_rarity_boost(parent, a);
                let b_rarity = self.entry_context_rarity_boost(parent, b);
                a_sel
                    .cmp(&b_sel)
                    .then_with(|| b_rarity.total_cmp(&a_rarity))
                    .then_with(|| a_cnt.cmp(&b_cnt))
                    .then_with(|| a.cmp(&b))
            });
        }
        let stale_penalty = |item: &CorpusEntry| {
            if path_jump && self.dag_guided_sched {
                item.stale_near_streak.min(4)
            } else {
                0
            }
        };
        if self.feedback.mode.is_vector() {
            let w = self.feedback.dim_weights();
            candidates.into_iter().min_by(|&a, &b| {
                let cost = |idx: usize| {
                    let item = &self.entries[parent][idx];
                    let vec_energy: f64 = w.iter().zip(&item.children_vector_gain).map(|(wd, gd)| wd * gd).sum();
                    let dominance = 1.0 + vec_energy + (item.children_new_disagreements as f64) * 2.0;
                    let rarity = self.entry_context_rarity_boost(parent, idx);
                    (item.selections.saturating_add(stale_penalty(item)) as f64) / (dominance * rarity)
                };
                cost(a).total_cmp(&cost(b)).then_with(|| a.cmp(&b))
            })
        } else if candidates.iter().any(|&idx| self.entry_context_rarity_boost(parent, idx) != 1.0) {
            candidates.into_iter().min_by(|&a, &b| {
                let cost = |idx: usize| {
                    let item = &self.entries[parent][idx];
                    let credit = item.children_novel_buckets + item.children_new_disagreements;
                    let rarity = self.entry_context_rarity_boost(parent, idx);
                    (item.selections.saturating_add(stale_penalty(item)) as f64) * 8.0
                        / ((8 + credit.min(8)) as f64 * rarity)
                };
                cost(a).total_cmp(&cost(b)).then_with(|| a.cmp(&b))
            })
        } else {
            candidates.into_iter().min_by_key(|&entry| {
                let item = &self.entries[parent][entry];
                let credit = item.children_novel_buckets + item.children_new_disagreements;
                item.selections.saturating_add(stale_penalty(item)).saturating_mul(8) / (8 + credit.min(8))
            })
        }
    }

    /// 仅从满足顺序退休条件（`forward_chain_eligible`）的条目中择优选择前向链父本。
    fn select_forward_chain_entry(&self, parent: usize, feedback_none: bool) -> Option<usize> {
        let candidates: Vec<usize> = (0..self.entries[parent].len())
            .filter(|&entry| self.entries[parent][entry].forward_chain_eligible())
            .collect();
        self.rank_parent_candidates(parent, candidates, feedback_none, false)
    }

    /// 沿现有类调度顺序（`weighted.order_slice()`，无加权时按 `fallback_order` 或 `0..classes.len()`）
    /// 跨类寻找第一个具备 `forward_chain_eligible()` 资格且未达上限的类及其最优前向链条目。
    fn select_cross_class_forward_chain(
        &self,
        exclude_parent: usize,
        fallback_order: &[usize],
        feedback_none: bool,
    ) -> Option<(usize, usize)> {
        if let Some(weighted) = &self.weighted {
            weighted
                .order_slice()
                .iter()
                .copied()
                .filter(|&c| c != exclude_parent)
                .find_map(|c| self.select_forward_chain_entry(c, feedback_none).map(|entry| (c, entry)))
        } else if !fallback_order.is_empty() {
            fallback_order
                .iter()
                .copied()
                .filter(|&c| c != exclude_parent)
                .find_map(|c| self.select_forward_chain_entry(c, feedback_none).map(|entry| (c, entry)))
        } else {
            (0..self.classes.len())
                .filter(|&c| c != exclude_parent)
                .find_map(|c| self.select_forward_chain_entry(c, feedback_none).map(|entry| (c, entry)))
        }
    }

    /// 记录一次链式合成尝试（倒接或前向）的完成结果，用于自适应调整链方向配比。
    #[cfg(feature = "fuzz-shadow")]
    fn record_chain_direction_outcome(&mut self, prepend: bool, succeeded: bool) {
        if prepend {
            self.prepend_attempts += 1;
            if succeeded {
                self.prepend_successes += 1;
            }
        } else {
            self.forward_attempts += 1;
            if succeeded {
                self.forward_successes += 1;
            }
        }
    }

    /// 倒接具体态单次求解预算：取 `smt_timeout / 4`（下限 2s，上限 `smt_timeout`），
    /// 避免单次重倒接长时间空转挤占前向链预算。
    #[cfg(feature = "fuzz-shadow")]
    fn prepend_concrete_timeout(smt_timeout: Duration) -> Duration {
        (smt_timeout / 4).max(Duration::from_secs(2)).min(smt_timeout)
    }

    #[allow(clippy::too_many_arguments)]
    fn build_shadow_scheduled(
        &mut self,
        parent: usize,
        chosen_entry: usize,
        slots: ShadowAttempt,
        prepend: bool,
        attempt: u64,
        rng: &rand_chacha::ChaCha8Rng,
        use_vec_credit: bool,
        #[cfg(feature = "fuzz-mab")] mab_arm: Option<super::mab::MutationArm>,
    ) -> (Scheduled, Option<usize>, Option<MutationKey>) {
        let vec_credit = (use_vec_credit && self.feedback.mode.is_vector()).then(|| {
            let w = self.feedback.dim_weights();
            let e_ref = &self.entries[parent][chosen_entry];
            let vec_e: f64 = w.iter().zip(&e_ref.children_vector_gain).map(|(wd, gd)| wd * gd).sum();
            vec_e.round() as usize
        });
        let base = self.classes[parent].clone();
        let item = &mut self.entries[parent][chosen_entry];
        item.selections += 1;
        if matches!(slots, ShadowAttempt::Chained) && !prepend {
            item.forward_chain_probed = true;
        }
        let novelty_credit = match slots {
            ShadowAttempt::Chained => item.chain_credit,
            ShadowAttempt::Dead(_) => {
                vec_credit.unwrap_or(item.children_novel_buckets) + item.children_new_disagreements
            }
        };
        let sample = &item.sample;
        #[allow(unused_mut)]
        let mut record = json!({
            "sample_id": attempt, "operator": "S", "form": "shadow_within_class",
            "parent_sample_id": sample.sample_id, "parent_clause_id": base.clause_id,
            "parent_path_signature": base.path_signature, "parent_class_id": sample.class_id,
            "parent_corpus_entry": {"identity": base, "input_id": item.input_id},
            "target_identity": base,
        });
        #[cfg(feature = "fuzz-mab")]
        if let Some(arm) = mab_arm {
            record["mab_arm"] = json!(arm.as_str());
        }
        let job = Job { parent: sample.clone(), record, rng: rng.clone() };
        #[cfg(not(feature = "fuzz-shadow"))]
        let _ = prepend;
        (
            Scheduled::Shadow {
                job,
                slots,
                #[cfg(feature = "fuzz-shadow")]
                prepend,
                novelty_credit,
                parent_entry: (parent, chosen_entry),
                identity: base,
                #[cfg(feature = "fuzz-mab")]
                mab_arm,
            },
            Some(parent),
            None,
        )
    }

    /// `schedule_shadow` 因未命中倒接配额返回 `None` 后，决定是否必须直接 `continue` 跳过当前父本：
    /// 无可用 SMT 目标时避免落入 `neighbor.expect(...)` panic；MAB 选中 `Shadow` 臂时避免落入 SMT 路径造成错账。
    fn should_continue_after_shadow_skip(
        has_smt_target: bool,
        #[cfg(feature = "fuzz-mab")] mab_chosen: Option<super::mab::MutationArm>,
    ) -> bool {
        let mab_shadow_only = {
            #[cfg(feature = "fuzz-mab")]
            {
                mab_chosen == Some(super::mab::MutationArm::Shadow)
            }
            #[cfg(not(feature = "fuzz-mab"))]
            {
                false
            }
        };
        !has_smt_target || mab_shadow_only
    }

    /// 整轮扫描无其他可调度目标时，回退调度首个因倒接配额跳过的可倒接任务，避免误判 `candidates-exhausted`。
    fn schedule_skipped_prepend(
        &mut self,
        parent: usize,
        entry: usize,
        attempt: u64,
        rng: &rand_chacha::ChaCha8Rng,
        use_vec_credit: bool,
        #[cfg(feature = "fuzz-mab")] mab_arm: Option<super::mab::MutationArm>,
    ) -> (Scheduled, Option<usize>, Option<MutationKey>) {
        self.build_shadow_scheduled(
            parent,
            entry,
            ShadowAttempt::Chained,
            true,
            attempt,
            rng,
            use_vec_credit,
            #[cfg(feature = "fuzz-mab")]
            mab_arm,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn schedule_shadow(
        &mut self,
        parent: usize,
        entry: usize,
        attempt: u64,
        rng: &mut rand_chacha::ChaCha8Rng,
        feedback_none: bool,
        use_vec_credit: bool,
        fallback_order: &[usize],
        #[cfg(feature = "fuzz-mab")] mab_arm: Option<super::mab::MutationArm>,
    ) -> Option<(Scheduled, Option<usize>, Option<MutationKey>)> {
        let choices = self.entry_shadow_choices(&self.entries[parent][entry]);
        let slots = CorpusEntry::choose_shadow_with(self.entries[parent][entry].slots, choices, rng);
        let (chosen_parent, chosen_entry, slots, prepend) = match slots {
            ShadowAttempt::Dead(slots) => (parent, entry, ShadowAttempt::Dead(slots), false),
            ShadowAttempt::Chained => {
                // 可前向延伸新条目在未显式锁死 100% 倒接时，首次 Chained 保底走前向链，
                // 避免重退休父本在初始探底窗口被 70% prepend 连续劫持导致 children=0。
                #[cfg(feature = "fuzz-shadow")]
                let prefix_locked_100 = self.prefix_chain_percent >= 100;
                #[cfg(not(feature = "fuzz-shadow"))]
                let prefix_locked_100 = false;
                let force_forward_probe = !prefix_locked_100
                    && self.entries[parent][entry].forward_chain_eligible()
                    && !self.entries[parent][entry].forward_chain_probed;
                if force_forward_probe {
                    (parent, entry, ShadowAttempt::Chained, false)
                } else {
                    #[cfg(feature = "fuzz-shadow")]
                    let can_prepend = self.prepend_enabled && self.entries[parent][entry].prepend_chain_eligible();
                    #[cfg(feature = "fuzz-shadow")]
                    let want_prepend = super::shadow::choose_chain_is_prepend(
                        rng.next_u64(),
                        can_prepend,
                        super::shadow::adaptive_prefix_chain_percent(
                            self.prefix_chain_percent,
                            self.prepend_attempts,
                            self.prepend_successes,
                            self.forward_attempts,
                            self.forward_successes,
                        ),
                    );
                    #[cfg(not(feature = "fuzz-shadow"))]
                    let want_prepend = false;
                    let in_compact_probe_overdue =
                        self.weighted.as_ref().is_some_and(|w| w.in_compact_probe_overdue(parent));
                    if want_prepend {
                        (parent, entry, ShadowAttempt::Chained, true)
                    } else if let Some(chain_entry) = self.select_forward_chain_entry(parent, feedback_none) {
                        (parent, chain_entry, ShadowAttempt::Chained, false)
                    } else if let (ShadowSlots::FlushSlots(slots), (true, _)) =
                        (self.entries[parent][entry].slots, choices)
                    {
                        (parent, entry, ShadowAttempt::Dead(slots), false)
                    } else if !in_compact_probe_overdue {
                        if let Some((fwd_parent, fwd_entry)) =
                            self.select_cross_class_forward_chain(parent, fallback_order, feedback_none)
                        {
                            (fwd_parent, fwd_entry, ShadowAttempt::Chained, false)
                        } else {
                            // 未命中倒接配额且全池均无可前向延伸父本时，不强行兜底切回倒接，把配额留给其他调度分支。
                            return None;
                        }
                    } else {
                        // 队首类正处于紧凑探底保底窗口时不跨类劫持，留给当前类原地完成探底。
                        return None;
                    }
                }
            }
        };
        Some(self.build_shadow_scheduled(
            chosen_parent,
            chosen_entry,
            slots,
            prepend,
            attempt,
            rng,
            use_vec_credit,
            #[cfg(feature = "fuzz-mab")]
            mab_arm,
        ))
    }

    fn select_parent_entry(
        &self,
        parent: usize,
        targets: &[usize],
        op: MutationOperator,
        quota: Option<usize>,
        shadow_enabled: bool,
        feedback_none: bool,
    ) -> Option<usize> {
        let require_smt_eligible = op.requires_smt_parent();
        let candidates: Vec<usize> = (0..self.entries[parent].len())
            .filter(|&entry| {
                let item = &self.entries[parent][entry];
                if require_smt_eligible && !item.smt_parent_eligible {
                    return false;
                }
                (require_smt_eligible && self.shadow_eligible(parent, entry, shadow_enabled))
                    || targets.iter().any(|&target| {
                        self.eligible(parent, entry, target, op, quota)
                            && !self.generating.contains(&(parent, entry, target, op))
                    })
            })
            .collect();
        self.rank_parent_candidates(parent, candidates, feedback_none, false)
    }

    fn class_active(&self, parent: usize, eligibility: &RoundEligibility) -> bool {
        if eligibility.control_classes.contains(&parent) {
            return true;
        }
        if eligibility.options.control_percent >= 100 {
            return false;
        }
        // 类内或阴影变异耗尽后，父本仍可通过 DAG 跳转探索其他守卫向量和路径。
        if eligibility.options.effective_path_jump_mode().is_enabled()
            && self.unexhausted_paths_count > 0
            && self.entries[parent].iter().any(|entry| entry.smt_parent_eligible)
        {
            return true;
        }
        let targets = self.targets_for_class(parent);
        self.entries[parent].iter().enumerate().any(|(entry, item)| {
            self.shadow_eligible(parent, entry, self.shadow_enabled)
                || eligibility.enabled_ops.iter().copied().any(|op| {
                    (!op.requires_smt_parent() || item.smt_parent_eligible)
                        && targets.iter().any(|&target| self.eligible(parent, entry, target, op, eligibility.quota))
                })
        })
    }
}

struct ProducerStop {
    reason: Mutex<Option<&'static str>>,
    sender: Mutex<Option<Sender<()>>>,
    cancelled: Receiver<()>,
    core_pool: Option<Arc<SharedCorePool>>,
}

impl Default for ProducerStop {
    fn default() -> Self {
        Self::with_pool(None)
    }
}

impl ProducerStop {
    fn with_pool(core_pool: Option<Arc<SharedCorePool>>) -> Self {
        let (sender, cancelled) = crossbeam::channel::bounded(0);
        Self { reason: Mutex::new(None), sender: Mutex::new(Some(sender)), cancelled, core_pool }
    }

    fn stop(&self, changed: &Condvar, reason: &'static str) {
        self.reason.lock().unwrap().get_or_insert(reason);
        drop(self.sender.lock().unwrap().take());
        if let Some(pool) = &self.core_pool {
            pool.close_solve();
        }
        changed.notify_all();
    }

    fn requested(&self) -> bool {
        self.cancelled.try_recv() == Err(TryRecvError::Disconnected)
    }

    fn reason(&self) -> Option<&'static str> {
        *self.reason.lock().unwrap()
    }
}

struct CampaignSchedule {
    state: Mutex<Schedule>,
    changed: Condvar,
    producer_stop: ProducerStop,
    deadline_reached: std::sync::atomic::AtomicBool,
    campaign_started: Instant,
}

impl CampaignSchedule {
    fn deadline_exceeded(&self, options: &Options) -> bool {
        if self.deadline_reached.load(std::sync::atomic::Ordering::Acquire) {
            return true;
        }
        if options
            .time_limit_seconds
            .is_some_and(|limit| self.campaign_started.elapsed() >= Duration::from_secs(limit as u64))
        {
            self.trigger_deadline();
            return true;
        }
        false
    }

    fn trigger_deadline(&self) {
        if !self.deadline_reached.swap(true, std::sync::atomic::Ordering::AcqRel) {
            self.producer_stop.stop(&self.changed, "time-limit");
            // 通过 campaign 独立软停止与求解中断打断在途 Z3 求解，不调用 cancel_internal() 污染全局停止原因。
            program_control::request_soft_stop();
        }
    }

    fn claim_seed(&self, sample: &Sample, signature: u64, (class, entry): (usize, usize)) -> bool {
        let key = corpus::input_key_on_path(sample, signature);
        let mut state = self.state.lock().unwrap();
        if state.entries[class][entry].seed_direct_sent || !state.candidates.insert(key) {
            return false;
        }
        state.entries[class][entry].seed_direct_sent = true;
        true
    }

    fn release_seed(&self, sample: &Sample, signature: u64, (class, entry): (usize, usize)) {
        let key = corpus::input_key_on_path(sample, signature);
        let mut state = self.state.lock().unwrap();
        state.candidates.remove(&key);
        state.entries[class][entry].seed_direct_sent = false;
    }

    fn claim_candidate(&self, sample: &Sample, signature: u64) -> bool {
        // 变异器清除了未认证样本的路径签名，键仍须按目标路径隔离。哈希计算留在锁外。
        let key = corpus::input_key_on_path(sample, signature);
        let mut state = self.state.lock().unwrap();
        !state.keys.contains(&key) && state.candidates.insert(key)
    }

    fn stop(&self, reason: &'static str) {
        // 异常发生在持锁区时，守卫仍然必须唤醒其余线程。
        let state = self.state.lock();
        self.producer_stop.stop(&self.changed, reason);
        drop(state);
    }

    fn stop_if_ready(&self, state: &Schedule, options: &Options, classes: &[ClassIdentity]) {
        let feedback_enabled = options.feedback != FeedbackSelection::None;
        if options
            .time_limit_seconds
            .is_some_and(|limit| self.campaign_started.elapsed() >= Duration::from_secs(limit as u64))
        {
            self.trigger_deadline();
        }
        let lazy_pending = state.has_lazy_pending();
        let reason = if options.budget.is_some_and(|budget| state.progress.completed >= budget) {
            Some("budget-exhausted")
        } else if self.deadline_reached.load(std::sync::atomic::Ordering::Acquire) {
            Some("time-limit")
        } else {
            state
                .progress
                .reason(
                    options.max_rounds.filter(|_| !lazy_pending),
                    options.stop_on_bugs,
                    options.stall_samples.filter(|_| feedback_enabled),
                    options.stall_seconds.filter(|_| feedback_enabled),
                    state.rounds.completed,
                    Instant::now(),
                )
                .or_else(|| {
                    let active_classes = if state.classes.is_empty() { classes } else { state.classes.as_slice() };
                    let all_paths_visited = !lazy_pending
                        && (!options.effective_path_jump_mode().is_enabled()
                            || state
                                .executable_paths
                                .iter()
                                .all(|&idx| state.path_hits[idx] > 0 || state.path_exhausted[idx]));
                    state
                        .feedback
                        .model
                        .as_ref()
                        .is_some_and(|model| {
                            !active_classes.is_empty() && all_paths_visited && model.full(active_classes)
                        })
                        .then_some("semantic-full")
                })
        };
        if let Some(reason) = reason {
            self.producer_stop.stop(&self.changed, reason);
        }
    }

    fn complete(&self, class: Option<usize>, is_lazy_retry: bool) {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        state.pending = state.pending.checked_sub(1).expect("已完成结果必须先经过调度");
        if let Some(class) = class {
            let rounds = &mut state.rounds;
            rounds.in_flight[class] = rounds.in_flight[class].checked_sub(1).expect("类结果必须先经过调度");
            if !rounds.active[class] && rounds.in_flight[class] == 0 {
                let previous = rounds.completed;
                rounds.advance();
                rounds.needs_refresh |= rounds.completed != previous;
            }
        } else {
            state.lazy_in_flight = state.lazy_in_flight.checked_sub(1).expect("按需前态结果必须先经过调度");
            if is_lazy_retry {
                state.lazy_retry_in_flight =
                    state.lazy_retry_in_flight.checked_sub(1).expect("按需前态重试结果必须先经过调度");
            }
        }
        self.changed.notify_all();
    }
}

struct Reservation {
    schedule: Arc<CampaignSchedule>,
    class: Option<usize>,
    is_lazy_retry: bool,
    mutation: Option<MutationKey>,
}

impl Reservation {
    fn refund_unproductive_probe(&self) {
        if let Some(class) = self.class {
            let mut state = self.schedule.state.lock().unwrap_or_else(|poison| poison.into_inner());
            if let Some(weighted) = &mut state.weighted {
                weighted.refund_unproductive_probe(class);
            }
        }
    }

    fn generated(&mut self, exhausted: Option<&RoundEligibility>) {
        if let Some(key) = self.mutation.take() {
            let mut state = self.schedule.state.lock().unwrap_or_else(|poison| poison.into_inner());
            assert!(state.generating.remove(&key));
            if let Some(eligibility) = exhausted {
                assert!(state.exhausted.insert(key));
                let parent = key.0;
                state.rounds.active[parent] = state.class_active(parent, eligibility);
                state.rounds.advance();
            }
            self.schedule.changed.notify_all();
        }
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        self.generated(None);
        self.schedule.complete(self.class, self.is_lazy_retry);
    }
}

#[derive(Default)]
struct LazyPrestateStats {
    solve: Stage,
    succeeded: usize,
    unsat: usize,
    deferred: usize,
    duplicates: usize,
    retried: usize,
    retry_succeeded: usize,
    retry_deferred: usize,
}

impl LazyPrestateStats {
    fn merge(&mut self, other: Self) {
        self.solve.merge(other.solve);
        self.succeeded += other.succeeded;
        self.unsat += other.unsat;
        self.deferred += other.deferred;
        self.duplicates += other.duplicates;
        self.retried += other.retried;
        self.retry_succeeded += other.retry_succeeded;
        self.retry_deferred += other.retry_deferred;
    }
}

#[derive(Default)]
struct Preparation {
    duplicates: usize,
    exhausted: usize,
    deferred_smt: usize,
    // 仅统计竞争认证返回的原因。变异阶段的 Attempt::Deferred 只计入总数。
    deferred_smt_reasons: BTreeMap<UnknownReason, usize>,
    shadow_unknown: usize,
    shadow_uninstallable: usize,
    chain_certify_rejected: usize,
    chain_metrics: super::shadow::ChainMetrics,
    mutate: Stage,
    fast_seconds: f64,
    certify: Stage,
    lazy_prestate: LazyPrestateStats,
}

impl Preparation {
    fn defer_certification(
        &mut self,
        reason: UnknownReason,
        schedule: &CampaignSchedule,
        lazy_retry: Option<(usize, bool)>,
    ) {
        self.deferred_smt += 1;
        *self.deferred_smt_reasons.entry(reason).or_default() += 1;
        if let Some((path_index, is_retry)) = lazy_retry {
            self.defer_lazy_prestate(schedule, path_index, is_retry);
        }
    }

    fn defer_lazy_prestate(&mut self, schedule: &CampaignSchedule, path_index: usize, is_retry: bool) {
        self.lazy_prestate.deferred += 1;
        if is_retry {
            self.lazy_prestate.retry_deferred += 1;
            return;
        }
        // 生成和竞争认证共用每条路径唯一的一次后台重试。
        let mut state = schedule.state.lock().unwrap();
        if state.lazy_retry_enqueued.insert(path_index) {
            state.lazy_retry_queue.push_back(path_index);
            schedule.changed.notify_all();
        }
    }
}

struct Prepared {
    sample: Sample,
    judged_sample: Option<Sample>,
    record: Value,
    judged: Option<Value>,
    certificate: Option<Value>,
    payload_chain_classes: Vec<super::dag_coverage::DagClassKey>,
    hardware_only: bool,
    feature: Option<Feature>,
    extraction: Duration,
    parent_entry: Option<(usize, usize)>,
    #[cfg(feature = "fuzz-mab")]
    mab_arm: Option<super::mab::MutationArm>,
}

impl Prepared {
    fn assign_sample_id(&mut self, sample_id: u64) {
        self.sample.sample_id = sample_id;
        if let Some(judged_sample) = &mut self.judged_sample {
            judged_sample.sample_id = sample_id;
        }
        self.record["sample_id"] = json!(sample_id);
        for row in [&mut self.judged, &mut self.certificate].into_iter().flatten() {
            row["sample_id"] = json!(sample_id);
            row["sample"]["sample_id"] = json!(sample_id);
        }
    }
}

struct Submission {
    input: Prepared,
    cluster_id: Option<usize>,
    reservation: Reservation,
}

enum Scheduled {
    LazyPrestate {
        path_index: usize,
        sample_id_hint: u64,
        is_retry: bool,
    },
    Control(Sample, Value, (usize, usize)),
    Mutation {
        job: Job,
        parent_entry: (usize, usize),
        target_index: usize,
        target_identity: ClassIdentity,
        #[allow(dead_code)]
        operator: MutationOperator,
        #[cfg(feature = "fuzz-mab")]
        mab_arm: Option<super::mab::MutationArm>,
    },
    PathJump {
        job: Job,
        plan: Vec<super::path_jump::PathJumpStep>,
        fallback_within: Option<ClassIdentity>,
        parent_entry: (usize, usize),
    },
    Shadow {
        job: Job,
        slots: ShadowAttempt,
        #[cfg(feature = "fuzz-shadow")]
        prepend: bool,
        novelty_credit: usize,
        parent_entry: (usize, usize),
        identity: ClassIdentity,
        #[cfg(feature = "fuzz-mab")]
        mab_arm: Option<super::mab::MutationArm>,
    },
}

struct CampaignStopGuard<'a> {
    schedule: &'a CampaignSchedule,
    reason: &'static str,
    armed: bool,
}

impl<'a> CampaignStopGuard<'a> {
    fn new(schedule: &'a CampaignSchedule, reason: &'static str) -> Self {
        Self { schedule, reason, armed: true }
    }
    fn disarm(mut self) {
        self.armed = false;
    }
}

impl Drop for CampaignStopGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            self.schedule.stop(self.reason);
            program_control::cancel_internal();
        }
    }
}

fn prepared_capacity(workers: usize, producers: usize) -> usize {
    workers.max(producers).max(1)
}

/// 同一跳转计划的各目标、重复候选重试和类内回退共用截止时间。
fn solve_jump_target<T, E>(
    deadline: Instant,
    now: Instant,
    solve: impl FnOnce() -> Result<Result<T, MutationMiss<E>>, ExecError>,
) -> Attempt<T, E> {
    if now >= deadline {
        return Attempt::Deferred;
    }
    solve_mutation(deadline, || {
        isla_lib::smt::check_interruptible_query()?;
        solve()
    })
}

fn until_program_stop<T>(result: Result<T, ExecError>, operation: &str) -> Option<T> {
    match result {
        Ok(value) => Some(value),
        Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => None,
        Err(error) => panic!("{operation}：{error}"),
    }
}

enum ClassifyStep<T> {
    Ready(T),
    Deferred(UnknownReason),
    Stopped,
}

fn classify_until_stop<T>(result: Result<T, ExecError>, operation: &str) -> ClassifyStep<T> {
    match result {
        Ok(value) => ClassifyStep::Ready(value),
        Err(error) => match CertifyOutcome::<()>::from_error(error) {
            Ok(CertifyOutcome::Unknown(reason)) => ClassifyStep::Deferred(reason),
            Ok(_) => unreachable!(),
            Err(CertifyFatal::Stopped) => ClassifyStep::Stopped,
            Err(CertifyFatal::Internal(error)) => panic!("{operation}：{error}"),
            Err(CertifyFatal::InvalidCorpus(_)) => unreachable!(),
        },
    }
}

fn send_prepared<T>(sender: &Sender<T>, prepared: T, schedule: &CampaignSchedule) -> bool {
    if schedule.producer_stop.requested() {
        return false;
    }
    crossbeam::channel::select! {
        recv(schedule.producer_stop.cancelled) -> _ => false,
        send(sender, prepared) -> result => {
            if result.is_err() { schedule.stop("prepared-disconnected"); }
            result.is_ok()
        }
    }
}

fn consume(
    options: &Options,
    classes: &[ClassIdentity],
    schedule: &CampaignSchedule,
    writer: &mut CampaignOutput,
    hardware: &mut Option<DifftestExecutor>,
    prepared: Receiver<Submission>,
    workers: usize,
    core_pool: Option<&SharedCorePool>,
    min_cpu_percent: Option<f64>,
    mut next_id: usize,
) -> (f64, Option<Box<dyn std::any::Any + Send>>, Option<String>) {
    let mut prepared = Some(prepared);
    let mut in_flight = BTreeMap::new();
    let mut busy_since = None::<Instant>;
    let mut hardware_seconds = 0.0;
    let mut panic = None;
    let mut fatal_error: Option<String> = None;
    let mut cpu_guard = min_cpu_percent.map(DutCpuParallelismGuard::new);
    loop {
        if let Some(pool) = core_pool {
            while pool.worker_wakeup_rx().try_recv().is_ok() {}
            pool.poll_control_file(false);
        }
        if schedule.producer_stop.requested() {
            drop(prepared.take());
            if let Some(pool) = core_pool {
                pool.refresh_ready_prepared(|| 0);
            }
        }
        let mut progressed = false;
        let mut completed_batch = Vec::new();
        if let Some(hardware) = hardware.as_mut() {
            if difftest::cancelled_requested() || schedule.deadline_exceeded(options) || fatal_error.is_some() {
                hardware.cancel();
            }
            // 先把所有已就绪硬件结果一次收完，立即腾出全部 in_flight 槽位。
            while let Some((index, result)) = hardware.try_recv() {
                let submission = in_flight.remove(&index).expect("收到未派发或重复的硬件结果");
                if hardware.pending() == 0 {
                    hardware_seconds += busy_since.take().unwrap().elapsed().as_secs_f64();
                }
                match &result {
                    Ok(res) => {
                        assert_eq!(res.submit_index, index);
                        let completed = res.observation.status == super::platform::observation::RunStatus::Completed;
                        if completed {
                            if let Some(pool) = core_pool {
                                pool.record_execute(res.execution_time, res.dut_cpu_cores());
                            }
                            if let Some(guard) = cpu_guard.as_mut() {
                                let wall_secs = res.dut_wall_secs.unwrap_or_else(|| res.execution_time.as_secs_f64());
                                if let Err(err) = guard.observe(wall_secs, res.dut_cpu_percent()) {
                                    eprintln!("[FUZZ_DUT_CPU_GUARD] {err}");
                                    fatal_error.get_or_insert(err);
                                    schedule.stop("dut-cpu-underutilized");
                                    hardware.cancel();
                                }
                            }
                        }
                    }
                    Err(_) => {
                        schedule.stop("worker-panic");
                        hardware.cancel();
                    }
                }
                completed_batch.push((index, submission, result));
                progressed = true;
            }
        }
        let (needed_build, needed_sim, max_in_flight) = match core_pool {
            Some(pool) => {
                let (_, build, sim) = pool.initial_pool_sizes();
                (build, sim, (build + sim).max(sim * 2).max(2))
            }
            None => (workers.clamp(1, 8), workers, workers),
        };
        if let Some(hardware) = hardware.as_mut() {
            hardware.ensure_worker_pool(needed_build, needed_sim);
        }
        // 生产长跑（无强序停机截断且本批全为有效完成结果）先立刻补发满硬件队列，消除多 worker 同时完成时的派发空洞；
        // 含强序停机截断（stop_on_bugs / stall_samples / stall_seconds / max_rounds）、非完成结果（consecutive_invalid）
        // 或单测无核池时先结算本批结果，避免多派发超出停机边界。
        let batch_all_completed = completed_batch.iter().all(|(_, _, r)| {
            r.as_ref().is_ok_and(|res| res.observation.status == super::platform::observation::RunStatus::Completed)
        });
        let dispatch_before_record = core_pool.is_some()
            && batch_all_completed
            && options.stop_on_bugs.is_none()
            && options.stall_samples.is_none()
            && options.stall_seconds.is_none()
            && options.max_rounds.is_none()
            && fatal_error.is_none();
        let record_batch = |batch: Vec<(usize, Submission, std::thread::Result<ExecutionResult>)>,
                            writer: &mut CampaignOutput,
                            panic_slot: &mut Option<Box<dyn std::any::Any + Send>>| {
            let had_records = !batch.is_empty();
            for (index, submission, result) in batch {
                match result {
                    Ok(result) => {
                        writer.record(options, classes, schedule, submission, Some(result));
                    }
                    Err(payload) => {
                        panic_slot.get_or_insert(payload);
                        let reason = "硬件 worker 异常退出".to_owned();
                        let observation = super::platform::DifftestObservation::from_sides(
                            submission.input.sample.sample_id,
                            "worker-error".into(),
                            None,
                            super::platform::SideObservation::unobserved("DUT", "worker", &reason),
                            super::platform::SideObservation::unobserved("REF", "worker", &reason),
                            super::platform::observation::RunStatus::InfraError(reason),
                        );
                        writer.record(
                            options,
                            classes,
                            schedule,
                            submission,
                            Some(ExecutionResult::new(index, observation)),
                        );
                    }
                }
            }
            if had_records {
                writer.flush_streams();
            }
        };
        if !dispatch_before_record {
            record_batch(std::mem::take(&mut completed_batch), writer, &mut panic);
            if schedule.producer_stop.requested() {
                drop(prepared.take());
                if let Some(pool) = core_pool {
                    pool.refresh_ready_prepared(|| 0);
                }
            }
        }
        if fatal_error.is_none() {
            loop {
                let Some(queue) =
                    prepared.as_ref().filter(|_| hardware.as_ref().is_none_or(|hw| hw.pending() < max_in_flight))
                else {
                    break;
                };
                match queue.try_recv() {
                    Ok(mut submission) => {
                        if let Some(pool) = core_pool {
                            pool.refresh_ready_prepared(|| queue.len());
                        }
                        if !schedule.producer_stop.requested() && !difftest::cancelled_requested() {
                            let index = next_id;
                            submission.input.assign_sample_id(index as u64);
                            match (hardware.as_mut(), &submission.input.judged, submission.input.hardware_only) {
                                (Some(hardware), Some(row), false) => {
                                    assert!(submission.input.certificate.is_some(), "正式 SMT 样本上硬件前必须认证");
                                    let mut sample: Sample = submission
                                        .input
                                        .judged_sample
                                        .clone()
                                        .unwrap_or_else(|| serde_json::from_value(row["sample"].clone()).unwrap());
                                    if sample.shadow.as_ref().is_some_and(|s| s.is_chained()) {
                                        assert!(submission
                                            .input
                                            .sample
                                            .shadow
                                            .as_ref()
                                            .is_some_and(|s| s.chain_is_certified()));
                                        sample.shadow.clone_from(&submission.input.sample.shadow);
                                    }
                                    let started = Instant::now();
                                    if hardware.submit_one(index, sample) {
                                        busy_since.get_or_insert(started);
                                        assert!(in_flight.insert(index, submission).is_none());
                                        next_id = next_id.checked_add(1).expect("样本编号耗尽");
                                    }
                                }
                                (Some(hardware), None, true) => {
                                    let sample = submission.input.sample.clone();
                                    let started = Instant::now();
                                    if hardware.submit_one(index, sample) {
                                        busy_since.get_or_insert(started);
                                        assert!(in_flight.insert(index, submission).is_none());
                                        next_id = next_id.checked_add(1).expect("样本编号耗尽");
                                    }
                                }
                                _ => {
                                    // 遇到无需上硬件、需直接 record 的样本时，先按序结算已有硬件结果，绝不逆转反馈顺序。
                                    if !completed_batch.is_empty() {
                                        record_batch(std::mem::take(&mut completed_batch), writer, &mut panic);
                                    }
                                    writer.record(options, classes, schedule, submission, None);
                                    writer.flush_streams();
                                    next_id = next_id.checked_add(1).expect("样本编号耗尽");
                                }
                            }
                        }
                        progressed = true;
                        if hardware.is_none() {
                            break;
                        }
                    }
                    Err(TryRecvError::Disconnected) => {
                        drop(prepared.take());
                        if let Some(pool) = core_pool {
                            pool.refresh_ready_prepared(|| 0);
                        }
                        break;
                    }
                    Err(TryRecvError::Empty) => break,
                }
            }
        }
        if !completed_batch.is_empty() {
            record_batch(completed_batch, writer, &mut panic);
        }
        if prepared.is_none() && in_flight.is_empty() {
            break;
        }
        if progressed {
            continue;
        }
        let mut select = Select::new();
        if let Some(hardware) = hardware.as_ref().filter(|hw| hw.pending() != 0) {
            hardware.register_completion(&mut select);
        }
        if let Some(queue) = prepared.as_ref() {
            select.recv(&schedule.producer_stop.cancelled);
            if hardware.as_ref().is_none_or(|hw| hw.pending() < max_in_flight) {
                select.recv(queue);
            } else if let Some(pool) = core_pool {
                select.recv(pool.worker_wakeup_rx());
            }
        }
        let stall_seconds =
            options.stall_seconds.filter(|_| prepared.is_some() && options.feedback != FeedbackSelection::None);
        // 即使其他停止原因（如 stop-on-bugs）先触发并清空 prepared，仍持续执行 --fuzz-time-limit 硬截止检查。
        let time_limit = options
            .time_limit_seconds
            .filter(|_| !schedule.deadline_reached.load(std::sync::atomic::Ordering::Acquire));
        let timeout = match (stall_seconds, time_limit) {
            (Some(s), Some(t)) => {
                let state = schedule.state.lock().unwrap();
                let stall_rem = Duration::from_secs(s as u64).saturating_sub(state.progress.last_progress.elapsed());
                drop(state);
                let time_rem = Duration::from_secs(t as u64).saturating_sub(schedule.campaign_started.elapsed());
                Some(stall_rem.min(time_rem))
            }
            (Some(s), None) => {
                let state = schedule.state.lock().unwrap();
                let stall_rem = Duration::from_secs(s as u64).saturating_sub(state.progress.last_progress.elapsed());
                drop(state);
                Some(stall_rem)
            }
            (None, Some(t)) => Some(Duration::from_secs(t as u64).saturating_sub(schedule.campaign_started.elapsed())),
            (None, None) => None,
        };
        let timeout = if core_pool.is_some() && prepared.is_some() {
            Some(timeout.map_or(Duration::from_secs(1), |t| t.min(Duration::from_secs(1))))
        } else {
            timeout
        };
        if let Some(remaining) = timeout {
            if select.ready_timeout(remaining).is_err() {
                if let Some(pool) = core_pool {
                    pool.poll_control_file(false);
                }
                let state = schedule.state.lock().unwrap();
                schedule.stop_if_ready(&state, options, classes);
            }
        } else {
            select.ready();
        }
    }
    (hardware_seconds, panic, fatal_error)
}

fn budget_warning(budget: Option<usize>, initial_corpus_len: usize) -> Option<String> {
    let budget = budget.filter(|&budget| budget < initial_corpus_len)?;
    Some(format!(
        "[FUZZ_WARNING] 警告：初始 corpus 共 {initial_corpus_len} 条，当前 --fuzz-budget {budget} 不足以完整覆盖初始 corpus；\
         建议常规测试的预算至少从 {initial_corpus_len} 或 10,000 起步。"
    ))
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct FeedbackChannelDiagnostics {
    dropped_explicit: Vec<String>,
    missing_dut_native_perf: bool,
    warnings: Vec<String>,
}

impl FeedbackChannelDiagnostics {
    fn is_empty(&self) -> bool {
        self.warnings.is_empty()
    }

    fn metadata_json(&self, feedback_mode: FeedbackMode, runner_name: Option<&str>, supported: &[&str]) -> Value {
        let mut unique_supported = Vec::with_capacity(supported.len());
        for &channel in supported {
            if !unique_supported.contains(&channel) {
                unique_supported.push(channel);
            }
        }
        json!({
            "runner": runner_name,
            "feedback_mode": feedback_mode,
            "supported": unique_supported,
            "dropped_explicit": self.dropped_explicit,
            "missing_dut_native_perf": self.missing_dut_native_perf,
            "warnings": self.warnings,
        })
    }
}

fn feedback_channel_diagnostics(
    requested: &FeedbackSelection,
    feedback_mode: FeedbackMode,
    runner_name: Option<&str>,
    supported: &[&str],
) -> FeedbackChannelDiagnostics {
    let mut unique_supported = Vec::with_capacity(supported.len());
    for &channel in supported {
        if !unique_supported.contains(&channel) {
            unique_supported.push(channel);
        }
    }
    let supported_label = if unique_supported.is_empty() { "无".to_owned() } else { unique_supported.join(", ") };
    let target_label = runner_name.unwrap_or("纯模型模式");
    let dropped_explicit = requested.unsupported_explicit(&unique_supported);
    let has_dut_native_perf = unique_supported.contains(&"dut_native_perf");
    let mode_needs_dut_native_perf = runner_name.is_some()
        && requested.enabled("dut_native_perf")
        && feedback_mode.uses_dut_native_perf()
        && !has_dut_native_perf;
    let missing_dut_native_perf =
        !has_dut_native_perf && (requested.explicitly_mentions("dut_native_perf") || mode_needs_dut_native_perf);
    let mut warnings = Vec::new();
    if !dropped_explicit.is_empty() {
        warnings.push(format!(
            "[FUZZ_WARNING] 反馈通道裁剪告警：当前执行器（{target_label}）不支持用户显式请求的反馈通道 [{}]（当前支持：[{supported_label}]），已从本次运行中移除。",
            dropped_explicit.join(", ")
        ));
    }
    if mode_needs_dut_native_perf {
        warnings.push(format!(
            "[FUZZ_WARNING] 反馈通道降级告警：当前反馈模式 {} 依赖 dut_native_perf，但当前执行器（{target_label}）的 supported_feedback() 不包含 dut_native_perf（当前支持：[{supported_label}]）；dut_native_perf 已被裁剪，Δcycle/原生性能反馈在本次运行中不会生效。",
            feedback_mode.as_str()
        ));
    }
    FeedbackChannelDiagnostics { dropped_explicit, missing_dut_native_perf, warnings }
}

fn retire_unobserved_stop_warning(outcome_execution: &Value) -> Option<String> {
    let retire = &outcome_execution["retire"];
    let generated = retire["generated"].as_u64().unwrap();
    let hardware_executed = retire["hardware_executed"].as_u64().unwrap();
    let unobserved = retire["unobserved"].as_u64().unwrap();
    let count = retire["top_rejection_count"].as_u64().unwrap();
    let reason_text = match &retire["top_rejection_reason"] {
        Value::Null => "无".to_owned(),
        Value::String(reason) => format!("{reason}（{count} 条）"),
        _ => panic!("拦截原因必须是字符串或 null"),
    };
    if generated > 0 && hardware_executed == 0 {
        Some(format!(
            "[FUZZ_WARNING] 停机警告：本次共生成 {generated} 条可退休结果样本，但实际进入硬件执行为 0 条\
             （{unobserved} 条 unobserved/unreplayable）；Top 1 拦截原因：{reason_text}。"
        ))
    } else if generated >= output::RETIRE_UNOBSERVED_WARN_THRESHOLD as u64
        && hardware_executed.saturating_mul(10) < generated
    {
        Some(format!(
            "[FUZZ_WARNING] 停机警告：本次共生成 {generated} 条可退休结果样本，但实际进入硬件执行仅 {hardware_executed} 条\
             （{unobserved} 条 unobserved/unreplayable，执行率低于 10%）；Top 1 拦截原因：{reason_text}。"
        ))
    } else {
        None
    }
}

fn write_stop(options: &Options, timing: &Value) {
    let mut manifest = options.difftest.as_ref().map_or_else(|| json!({"schema_version":1}), Selection::manifest);
    manifest["stages"] = timing["stages"].clone();
    if let Some(diag) = timing.get("feedback_diagnostics") {
        manifest["feedback_diagnostics"] = diag.clone();
    }
    super::io::write_json(&options.output.join("run-manifest.json"), &manifest);
    super::io::write_json(&options.output.join("campaign-stop.json"), timing);
    if let Some(warning) = retire_unobserved_stop_warning(&timing["outcome_execution"]) {
        eprintln!("{warning}");
    }
    eprintln!("[FUZZ_CAMPAIGN_STOP] {timing}");
}

/// 校验在线 `--fuzz-dag-cov-output` 不与 campaign 保留文件或任何跨目录输入文件发生路径碰撞（含符号链接与 `..`）。
fn validate_dag_cov_output_path(options: &Options, dag_cov_output: &Path) -> Result<(), String> {
    const RESERVED_FILES: &[&str] = &[
        "feedback-state.jsonl",
        "coverage-points.dict.jsonl",
        "corpus.jsonl",
        "hardware-only-corpus.jsonl",
        "corpus-added.jsonl",
        "corpus-judged.jsonl",
        "corpus-lineage.json",
        "initial-corpus.jsonl",
        "initial-corpus-enumeration.json",
        "feedback-observations.jsonl",
        "feedback-summary.json",
        "difftest-results.jsonl",
        "findings.jsonl",
        "findings-summary.json",
        "hardware-timing.jsonl",
        "schedule-scores.jsonl",
        "run-manifest.json",
        "dag-manifest.json",
        "dag-coverage.json",
        "campaign-stop.json",
        "summary.json",
        "report.json",
        "ledger.json",
        "statistics.json",
        "transitions.json",
        "coverage.json",
        "rejected-chained-sequence.json",
        "provenance.json",
        "path-index.json",
        "reconfirm.json",
        "seed-map.json",
        "path-cache-timing.json",
        "path-cache-stages.jsonl",
        "runtime-control.toml",
        "timing.json",
        "control-input-audit.json",
        "input-audit.json",
        "judge-batches.json",
        "done.json",
        "samples.manifest.json",
        "difftest",
        "dag",
    ];
    super::replay_dag_cov::reject_multi_hardlink_output(dag_cov_output, "--fuzz-dag-cov-output")?;
    let mut dirs_to_protect: Vec<&Path> = vec![options.output.as_path()];
    if let Some(corpus_dir) = options.corpus.as_deref().and_then(Path::parent) {
        if !corpus_dir.as_os_str().is_empty() {
            dirs_to_protect.push(corpus_dir);
        }
    }
    for dir in dirs_to_protect {
        for name in RESERVED_FILES.iter().chain(super::report::STREAMS.iter()) {
            let reserved = dir.join(name);
            let tmp_reserved = super::io::temporary_path(&reserved);
            if super::replay_dag_cov::path_collides_or_descends(dag_cov_output, &reserved)
                || super::replay_dag_cov::path_collides_or_descends(dag_cov_output, &tmp_reserved)
            {
                return Err(format!(
                    "--fuzz-dag-cov-output（{}）不得与 campaign 保留文件/目录或其临时文件 {} 冲突",
                    dag_cov_output.display(),
                    reserved.display()
                ));
            }
        }
    }
    for (label, input_path) in [
        ("--fuzz-corpus", options.corpus.as_deref()),
        ("--fuzz-inputs", options.inputs.as_deref()),
        ("--fuzz-mutations", options.mutations.as_deref()),
        ("--fuzz-control-file", options.fuzz_control_file.as_deref()),
    ] {
        if let Some(p) = input_path {
            if super::replay_dag_cov::path_collides_or_descends(dag_cov_output, p) {
                return Err(format!(
                    "--fuzz-dag-cov-output（{}）不得与输入文件 {label}（{}）冲突",
                    dag_cov_output.display(),
                    p.display()
                ));
            }
        }
    }
    for protected in &options.dag_cov_protected_paths {
        if super::replay_dag_cov::path_collides_or_descends(dag_cov_output, protected) {
            return Err(format!(
                "--fuzz-dag-cov-output（{}）不得与受保护的输入/缓存路径 {} 冲突",
                dag_cov_output.display(),
                protected.display()
            ));
        }
    }
    Ok(())
}

/// 在创建父目录前与创建父目录后、打开采样输出文件前均校验路径身份（防止通过新建子目录 + 符号链接 + `..` 污染 campaign 保留文件或输入文件）。
fn prepare_and_validate_dag_cov_output_path(options: &Options, dag_cov_output: &Path) -> Result<(), String> {
    validate_dag_cov_output_path(options, dag_cov_output)?;
    if let Some(parent) = dag_cov_output.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("创建在线 DAG 覆盖率采样目录 {} 失败：{e}", parent.display()))?;
        }
    }
    validate_dag_cov_output_path(options, dag_cov_output)
}

pub(super) fn finish_empty<B: BV>(
    options: &Options,
    summary: &crate::isarch::solve_summary::SolveSummary,
    paths: &[ResidentPath<B>],
    reason: &str,
    initial_solve: Duration,
) -> Result<(), String> {
    // status 同时检查程序中止、未完成路径、求解器丢路径和其他不完整状态。
    if !matches!(summary.status(), "finished" | "not-applicable")
        || summary.execution_timeouts != 0
        || summary.smt_timeouts != 0
    {
        return Err(format!("探索未正常完成，不能按 {reason} 结束 fuzz：{}", summary.json()));
    }
    if let Some(stop) = program_control::reason() {
        return Err(format!("fuzz 因 {stop} 停止"));
    }
    let mut stages = timing::Stages::default();
    stages.initial_corpus_solve.total = initial_solve;
    let min_cpu_percent = options.difftest.as_ref().and_then(|sel| sel.platform.config().dut.min_cpu_percent);
    let tracker =
        super::dag_coverage::DagCoverageTracker::from_resident_paths(paths).expect("常驻路径 DAG 守卫结构非法");
    if options.dag_cov_enabled {
        prepare_and_validate_dag_cov_output_path(options, &options.dag_cov_output_path())?;
        let report = tracker.report();
        let sampler = super::dag_coverage::DagCovTimeseriesSampler::start(
            options.dag_cov_output_path(),
            Duration::from_secs(options.dag_cov_interval_secs),
            move || super::dag_coverage::DagCovLiveSnapshot { report: report.clone(), samples: 0, core_hours: 0.0 },
        )?;
        sampler.finish()?;
    }
    let dag_coverage = tracker.to_json();
    write_stop(
        options,
        &json!({
            "campaign_seconds":0.0,"producers":0,"prepared_capacity":0,"stages":stages.snapshot(),
            "auto_balance":options.fuzz_core_budget.map(|budget| SharedCorePool::new_auto(budget, min_cpu_percent, options.fuzz_producers, options.fuzz_init_workers, None).summary_json()),
            "generate_seconds":0.0,"fast_seconds":0.0,"hardware_seconds":0.0,"certify_seconds":0.0,
            "solver_attempts":0,"duplicate_candidates":0,"exhausted_requests":0,"certified":0,"corpus_added":0,
            "deferred_smt":0,"deferred_smt_reasons":{},
            "completed_samples":0,"stalled":0,"consecutive_invalid":0,"attempts":0,"rounds":0,"mutants":0,
            "dag_coverage":dag_coverage,
            "outcome_execution":output::OutcomeExecutionStats::default().summary_json(),
            "cancelled":false,"stop_reason":reason,"stop_signal":null,"panic":null
        }),
    );
    Ok(())
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(super) fn run<B: BV>(
    options: &Options,
    history: (Option<&Path>, bool),
    corpus: &[Sample],
    source_corpus: &[Sample],
    directory: &Directory,
    paths: &[ResidentPath<B>],
    facts: &[FastFacts],
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    lazy_seed_paths: &[usize],
    #[cfg(test)] executor: &mut (impl Executor<Input = super::classifier::Job, Output = super::classifier::Outcome> + Send),
    threads: usize,
    initial_solve: Duration,
) -> Result<Value, String> {
    let empty_chain_classes = BTreeMap::new();
    let clauses = super::classifier::live_clauses(paths, shared, target);
    run_with_chain_classes(
        options,
        history,
        corpus,
        source_corpus,
        directory,
        &empty_chain_classes,
        super::classifier::ResidentView { paths, facts, clauses: &clauses, decode_env: None },
        shared,
        target,
        lazy_seed_paths,
        #[cfg(test)]
        executor,
        threads,
        initial_solve,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run_with_chain_classes<B: BV>(
    options: &Options,
    history: (Option<&Path>, bool),
    corpus: &[Sample],
    source_corpus: &[Sample],
    directory: &Directory,
    initial_chain_classes: &BTreeMap<u64, Vec<super::dag_coverage::DagClassKey>>,
    view: super::classifier::ResidentView<'_, B>,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    lazy_seed_paths: &[usize],
    #[cfg(test)] executor: &mut (impl Executor<Input = super::classifier::Job, Output = super::classifier::Outcome> + Send),
    threads: usize,
    initial_solve: Duration,
) -> Result<Value, String> {
    let super::classifier::ResidentView { paths, facts, .. } = view;
    options.target_scope.validate_against_paths(paths)?;
    if let Some(warning) = budget_warning(options.budget, corpus.len()) {
        eprintln!("{warning}");
    }
    let path_jump_active = options.effective_path_jump_mode().is_enabled();
    let lazy_prestate = !lazy_seed_paths.is_empty();
    let dynamic_classes_enabled = path_jump_active || lazy_prestate;
    let replay_isa = options.difftest.as_ref().map(|selection| selection.platform.isa());
    let isa = replay_isa.or_else(|| target.sample_isa());
    let classes = directory.classes.keys().cloned().collect::<Vec<_>>();
    let dag_catalog = super::path_jump::DagCatalog::from_paths_with_scope(paths, &options.target_scope);
    let paths_by_key =
        paths.iter().map(|path| ((path.clause_id.as_str(), path.signature), path)).collect::<BTreeMap<_, _>>();
    assert_eq!(paths_by_key.len(), paths.len(), "子句内路径签名重复");
    #[cfg(feature = "fuzz-ablation")]
    let ablation_shadow = options.ablation.shadow_enabled && !options.ablation.generic_mut;
    #[cfg(not(feature = "fuzz-ablation"))]
    let ablation_shadow = true;
    #[cfg(feature = "fuzz-drvfuzz")]
    let drvfuzz_allow_shadow = !options.drvfuzz_mode.is_only();
    #[cfg(not(feature = "fuzz-drvfuzz"))]
    let drvfuzz_allow_shadow = true;
    #[cfg(feature = "fuzz-simfuzz")]
    let simfuzz_allow_shadow = !options.simfuzz_mode.is_only();
    #[cfg(not(feature = "fuzz-simfuzz"))]
    let simfuzz_allow_shadow = true;
    #[cfg(feature = "fuzz-divefuzz")]
    let divefuzz_allow_shadow = !options.divefuzz_mode.is_only();
    #[cfg(not(feature = "fuzz-divefuzz"))]
    let divefuzz_allow_shadow = true;
    let want_shadow = ablation_shadow
        && options.shadow_prob != Some(0)
        && drvfuzz_allow_shadow
        && simfuzz_allow_shadow
        && divefuzz_allow_shadow
        && options.difftest.is_some()
        && isa.is_some();
    let shadow_catalog = if want_shadow {
        ShadowCatalog::from_paths(paths, shared, threads, isa.expect("Shadow 需要 ISA 能力实现"))
    } else {
        ShadowCatalog::empty()
    };
    #[cfg(feature = "fuzz-ablation")]
    let shadow_growth = {
        let mut g = options
            .difftest
            .as_ref()
            .map(|d| super::shadow::ShadowGrowthConfig::from_harness(&d.platform.config().harness))
            .unwrap_or_default();
        if !options.ablation.auto_grow {
            g = g.frozen_initial();
        }
        g
    };
    #[cfg(not(feature = "fuzz-ablation"))]
    let shadow_growth = options
        .difftest
        .as_ref()
        .map(|d| super::shadow::ShadowGrowthConfig::from_harness(&d.platform.config().harness))
        .unwrap_or_default();

    #[cfg(feature = "fuzz-shadow")]
    let chain_limit =
        if want_shadow && !shadow_catalog.chain_candidates.is_empty() { shadow_growth.max_chain_len } else { 0 };
    #[cfg(not(feature = "fuzz-shadow"))]
    let chain_limit = 0;
    #[cfg(feature = "fuzz-shadow")]
    let leading_clauses = shadow_catalog
        .by_clause
        .iter()
        .filter_map(|(name, indices)| {
            // 前导倒接候选覆盖所有可退休子句（目标指令集 + 辅助指令集），不再受 target_scope 限制。
            indices.iter().any(|&index| shadow_catalog.signatures[index].can_retire).then_some(name.as_str())
        })
        .collect::<Vec<_>>();
    let shadow_enabled = want_shadow && (shadow_catalog.has_candidates() || chain_limit > 0);

    let mut supported = options.difftest.as_ref().map_or_else(Vec::new, Selection::supported_feedback);
    if isa.is_some() {
        supported.push("model_semantic");
    }
    if options.feedback_mode.uses_data_diversity() || options.feedback.explicitly_mentions("data_diversity") {
        supported.push("data_diversity");
    }
    let runner_name = options.difftest.as_ref().map(|sel| sel.platform.config().runner.as_str());
    let feedback_diag = feedback_channel_diagnostics(&options.feedback, options.feedback_mode, runner_name, &supported);
    for warning in &feedback_diag.warnings {
        eprintln!("{warning}");
    }
    let feedback_diag_json = (!feedback_diag.is_empty())
        .then(|| feedback_diag.metadata_json(options.feedback_mode, runner_name, &supported));
    let selection = options.feedback.supported(&supported);
    let feedback = FeedbackState::with_mode(&selection, options.feedback_mode);
    let difftest_path = options.output.join("difftest");
    let dag_coverage =
        super::dag_coverage::DagCoverageTracker::from_resident_paths(paths).expect("常驻路径 DAG 守卫结构非法");
    let (mut writer, mut state, history_max) = CampaignOutput::open_with_dag_coverage(
        options,
        isa,
        directory,
        corpus,
        &classes,
        feedback,
        &selection,
        history,
        Instant::now(),
        shadow_enabled,
        dag_coverage,
        initial_chain_classes,
    );
    if let Some(diag) = &feedback_diag_json {
        writer.set_feedback_diagnostics(diag.clone());
        let mut manifest = options.difftest.as_ref().map_or_else(|| json!({"schema_version":1}), Selection::manifest);
        manifest["feedback_diagnostics"] = diag.clone();
        super::io::write_json(&options.output.join("run-manifest.json"), &manifest);
    }
    if history.1 && path_jump_active {
        // 原目录追加时沿用磁盘类号，包括曾注册但未接纳的空缺。
        for sample in source_corpus {
            let idx = state.class_index[directory.entry_identity(sample.sample_id)];
            state.class_ids[idx] = sample.class_id.expect("已复核的语料必须有类号");
        }
    }
    state.init_dag(&dag_catalog, directory);
    state.init_path_priors(paths, isa);
    state.lazy_prestate = lazy_prestate;
    state.lazy_seed_queue = lazy_seed_paths.iter().copied().collect();
    state.shadow_enabled = shadow_enabled;
    let dead_enabled = shadow_catalog.has_candidates();
    state.dead_enabled = dead_enabled;
    state.chain_limit = chain_limit;
    #[cfg(feature = "fuzz-shadow")]
    {
        state.prepend_enabled = !leading_clauses.is_empty() && shadow_growth.prefix_chain_percent > 0;
        state.prefix_chain_percent = shadow_growth.prefix_chain_percent;
    }
    for entry in state.entries.iter_mut().flatten() {
        entry.configure_shadow(dead_enabled, chain_limit, replay_isa);
    }
    let next_id = usize::try_from(super::report::next_sample_id(&options.output, &difftest_path, corpus, history_max))
        .expect("样本编号超出平台范围");
    let initial_coverage = state.feedback.snapshot();
    let (controls, control_records) = if options.control_percent > 0 {
        let mut replay_options = options.clone();
        replay_options.mode = Mode::ReplayLog;
        let (samples, records, audit) = super::replay::prepare(&replay_options, corpus, source_corpus, isa);
        super::io::write_json(&options.output.join("control-input-audit.json"), &audit);
        (samples, records)
    } else {
        (Vec::new(), Vec::new())
    };
    let control_parents = control_records
        .iter()
        .map(|record| {
            let id = record["parent_sample_id"].as_u64().expect("对照样本缺少父本编号");
            let parent = classes.binary_search(directory.entry_identity(id)).unwrap();
            let entry = state.entries[parent]
                .iter()
                .position(|entry| entry.sample.sample_id == id)
                .expect("对照样本缺少父本语料");
            (parent, entry)
        })
        .collect::<Vec<_>>();
    let control_classes = control_parents.iter().map(|&(parent, _)| parent).collect::<BTreeSet<_>>();
    state.update_scores(&classes);
    #[cfg(feature = "fuzz-ablation")]
    let concrete_only_mode = options.ablation.generic_mut;

    #[cfg(feature = "fuzz-drvfuzz")]
    let drvfuzz_only_mode = options.drvfuzz_mode.is_only();
    #[cfg(not(feature = "fuzz-drvfuzz"))]
    let drvfuzz_only_mode = false;
    #[cfg(feature = "fuzz-drvfuzz")]
    let drvfuzz_hybrid_possible = options.drvfuzz_mode.is_hybrid() && options.difftest.is_some();
    #[cfg(all(feature = "fuzz-simfuzz", not(feature = "fuzz-drvfuzz")))]
    let drvfuzz_hybrid_possible = false;
    #[cfg(feature = "fuzz-divefuzz")]
    let divefuzz_only_mode = options.divefuzz_mode.is_only();
    #[cfg(not(feature = "fuzz-divefuzz"))]
    let divefuzz_only_mode = false;
    #[cfg(feature = "fuzz-simfuzz")]
    let simfuzz_only_mode = options.simfuzz_mode.is_only();
    #[cfg(not(feature = "fuzz-simfuzz"))]
    let simfuzz_only_mode = false;
    #[cfg(feature = "fuzz-simfuzz")]
    let simfuzz_hybrid_possible = options.simfuzz_mode.is_hybrid() && options.difftest.is_some();
    let external_only = drvfuzz_only_mode || divefuzz_only_mode || simfuzz_only_mode;
    let enabled_ops: Vec<MutationOperator> = {
        let mut ops = Vec::new();
        #[cfg(feature = "fuzz-ablation")]
        if concrete_only_mode {
            ops.push(MutationOperator::GenericMut);
        }
        #[cfg(feature = "fuzz-drvfuzz")]
        if drvfuzz_only_mode {
            ops.push(MutationOperator::DrvFuzz);
        }
        #[cfg(feature = "fuzz-simfuzz")]
        if simfuzz_only_mode {
            ops.push(MutationOperator::SimFuzz);
        }
        if ops.is_empty() {
            ops.push(MutationOperator::Smt);
            #[cfg(feature = "fuzz-drvfuzz")]
            if drvfuzz_hybrid_possible {
                ops.push(MutationOperator::DrvFuzz);
            }
            #[cfg(feature = "fuzz-simfuzz")]
            if simfuzz_hybrid_possible {
                ops.push(MutationOperator::SimFuzz);
            }
        }
        ops
    };
    let enabled_ops = &enabled_ops[..];
    let quota = options
        .budget
        .filter(|_| selection == FeedbackSelection::None && !external_only && !path_jump_active && !classes.is_empty())
        .map(|budget| budget.div_ceil(classes.len()));
    let eligibility = RoundEligibility { options, control_classes: &control_classes, quota, enabled_ops };
    let refresh_round = |state: &mut Schedule| {
        if state.rounds.needs_refresh {
            for parent in 0..state.classes.len() {
                state.rounds.active[parent] = state.class_active(parent, &eligibility);
            }
            state.rounds.needs_refresh = false;
            state.rounds.advance();
            state.update_scores(&classes);
        }
    };
    let guided_budget =
        options.budget.map(|budget| budget - ((budget as u128 * options.control_percent as u128) / 100) as usize);
    let fixed_producers =
        options.fuzz_producers.unwrap_or_else(|| threads.max(1).min(options.budget.unwrap_or(threads.max(1)).max(1)));
    let fixed_workers = options.difftest.as_ref().map_or(threads, Selection::workers);
    let min_cpu_percent = options.difftest.as_ref().and_then(|sel| sel.platform.config().dut.min_cpu_percent);
    let control_file = options.fuzz_control_file.clone().unwrap_or_else(|| options.output.join("runtime-control.toml"));
    let is_local_difftest = options.difftest.as_ref().is_some_and(|sel| sel.platform.is_local_host());
    let core_pool = if let Some(core_budget) = options.fuzz_core_budget {
        Some(SharedCorePool::new_auto(
            core_budget,
            min_cpu_percent,
            options.fuzz_producers,
            options.fuzz_init_workers,
            Some(control_file),
        ))
    } else if options.fuzz_control_file.is_some() {
        Some(SharedCorePool::new_manual(
            fixed_producers.max(1),
            fixed_workers.max(1),
            min_cpu_percent,
            Some(control_file),
        ))
    } else if !options.fuzz_core_budget_disabled
        && is_local_difftest
        && options.fuzz_producers.is_none()
        && options.fuzz_init_workers.is_none()
        && threads >= 2
    {
        Some(SharedCorePool::new_auto(threads, min_cpu_percent, None, None, Some(control_file)))
    } else {
        None
    };
    let (producer_threads, workers) = if let Some(pool) = &core_pool {
        let (solve_threads, _build_threads, sim_slots) = pool.initial_pool_sizes();
        (solve_threads, sim_slots)
    } else {
        (fixed_producers, fixed_workers)
    };
    let model_cancellation = options.difftest.is_none().then(difftest::CampaignCancellation::new);
    let mut hardware =
        options.difftest.clone().map(|settings| settings.start(&options.output, selection.clone(), core_pool.clone()));
    let _soft_stop_guard = program_control::SoftStopGuard::new();
    let program_checks = program_control::active() || options.time_limit_seconds.is_some();
    let capacity = if options.fuzz_core_budget.is_some() {
        let hw = core_pool.as_ref().map_or(16, |p| p.high_water());
        prepared_capacity(workers, producer_threads).max(hw).max(16)
    } else {
        prepared_capacity(workers, producer_threads)
    };
    // 先完成在线采样输出路径的目录准备、二次碰撞校验与历史尾行修复，避免文件校验/修复消耗 campaign 执行预算或导致 t=0 核时漂移。
    let dag_cov_out_opt = if options.dag_cov_enabled {
        let dag_cov_out = options.dag_cov_output_path();
        prepare_and_validate_dag_cov_output_path(options, &dag_cov_out)?;
        super::dag_coverage::repair_timeseries_jsonl(&dag_cov_out)?;
        Some(dag_cov_out)
    } else {
        None
    };
    // RAII 记录常驻 DAG / ShadowCatalog 加载完毕后的基线 RSS，退出或 panic 展开时自动恢复旧基线。
    let _baseline_rss_guard = isla_lib::smt::memory_reclaim::enter_baseline_rss();
    // Start the campaign timer right before the producer/consumer fuzzing loop so every arm
    // receives its full `--fuzz-time-limit` budget regardless of ShadowCatalog/corpus startup.
    let started = Instant::now();
    if let Some(pool) = &core_pool {
        pool.reset_core_hours_clock(started);
    }
    writer.reset_campaign_started(started);
    state.progress.last_progress = started;
    let dag_cov_live = options
        .dag_cov_enabled
        .then(|| Arc::new(Mutex::new((state.dag_coverage.report(), state.progress.completed as u64))));
    let dag_cov_sampler = if let (Some(live), Some(dag_cov_out)) = (&dag_cov_live, dag_cov_out_opt) {
        writer.attach_dag_cov_live(Arc::clone(live));
        let is_difftest = options.difftest.is_some();
        let static_active_cores =
            if is_difftest { options.fuzz_core_budget.unwrap_or(producer_threads + workers) } else { producer_threads }
                .max(1) as f64;
        let pool_for_sampler = core_pool.clone();
        let live_reader = Arc::clone(live);
        let sampler = super::dag_coverage::DagCovTimeseriesSampler::start_with_origin(
            dag_cov_out,
            Duration::from_secs(options.dag_cov_interval_secs),
            started,
            false,
            move || {
                let (report, samples) = live_reader.lock().unwrap_or_else(|e| e.into_inner()).clone();
                let core_hours = pool_for_sampler.as_ref().map_or_else(
                    || started.elapsed().as_secs_f64() * static_active_cores / 3600.0,
                    |p| if is_difftest { p.elapsed_core_hours() } else { p.elapsed_producer_core_hours() },
                );
                super::dag_coverage::DagCovLiveSnapshot { report, samples, core_hours }
            },
        )?;
        Some(sampler)
    } else {
        None
    };
    let schedule = Arc::new(CampaignSchedule {
        state: Mutex::new(state),
        changed: Condvar::new(),
        producer_stop: ProducerStop::with_pool(core_pool.clone()),
        deadline_reached: std::sync::atomic::AtomicBool::new(false),
        campaign_started: started,
    });
    let stop_listener = program_control::StopListener::new({
        let schedule = schedule.clone();
        move || schedule.stop("cancelled")
    });
    schedule.stop_if_ready(&schedule.state.lock().unwrap(), options, &classes);

    let (prepared_tx, prepared_rx) = crossbeam::channel::bounded(capacity);
    #[cfg(test)]
    let test_executor = Mutex::new(executor);
    let histories = paths_by_key.keys().map(|&key| (key, Default::default())).collect::<BTreeMap<_, _>>();
    let schemas = paths_by_key.keys().map(|&key| (key, super::mutator::SchemaSlot::new())).collect::<BTreeMap<_, _>>();
    let facts_by_key = paths
        .iter()
        .zip(facts)
        .map(|(path, fact)| ((path.clause_id.as_str(), path.signature), fact))
        .collect::<BTreeMap<_, _>>();
    let certifier = &CandidateCertifier::new(view, shared, target, replay_isa);
    let (preparation, hardware_seconds, panic, fatal_error) = std::thread::scope(|scope| {
        let classes = &classes;
        let dag_catalog = &dag_catalog;
        let facts_by_key = &facts_by_key;
        let schemas = &schemas;
        let shadow_catalog = &shadow_catalog;
        #[cfg(feature = "fuzz-shadow")]
        let leading_clauses = leading_clauses.as_slice();
        let selection = &selection;
        let schedule = &schedule;
        let controls = &controls;
        let control_records = &control_records;
        let control_parents = &control_parents;
        let eligibility = &eligibility;
        let refresh_round = &refresh_round;
        let writer = &mut writer;
        let core_pool = core_pool.as_ref();
        let hw_stop = hardware.as_ref().map(DifftestExecutor::stop_flag);
        let hardware = &mut hardware;
        #[cfg(test)]
        let test_executor = &test_executor;
        let (watchdog_stop_tx, watchdog_stop_rx) = crossbeam::channel::bounded::<()>(0);
        let deadline_watchdog = options.time_limit_seconds.map(|limit_secs| {
            let hw_stop = hw_stop.clone();
            scope.spawn(move || {
                let limit = Duration::from_secs(limit_secs as u64);
                loop {
                    let remaining = limit.saturating_sub(schedule.campaign_started.elapsed());
                    if remaining.is_zero() {
                        schedule.trigger_deadline();
                        if let Some(stop) = hw_stop.as_ref() {
                            stop.store(true, std::sync::atomic::Ordering::SeqCst);
                        }
                        program_control::interrupt_solves();
                        if watchdog_stop_rx.recv_timeout(Duration::from_millis(20))
                            != Err(crossbeam::channel::RecvTimeoutError::Timeout)
                        {
                            return;
                        }
                    } else if watchdog_stop_rx.recv_timeout(remaining)
                        != Err(crossbeam::channel::RecvTimeoutError::Timeout)
                    {
                        return;
                    }
                }
            })
        });
        let consumer = scope.spawn(move || {
            let guard = CampaignStopGuard::new(schedule, "consumer-panic");
            let result = consume(
                options,
                classes,
                schedule,
                writer,
                hardware,
                prepared_rx,
                workers,
                core_pool.map(Arc::as_ref),
                min_cpu_percent,
                next_id,
            );
            guard.disarm();
            result
        });
        let histories = &histories;
        let paths_by_key = &paths_by_key;
        enum ProduceExit {
            Done,
            WaitLease(Box<(Scheduled, Option<usize>, Reservation)>),
        }
        let produce = move |prepared_tx: Sender<Submission>| {
            let guard = CampaignStopGuard::new(schedule, "producer-panic");
            let _checks = program_control::CheckScope::enter(program_checks);
            let mut preparation = Preparation::default();
            let mut deferred_task: Option<(Scheduled, Option<usize>, Reservation, Option<CoreLease>)> = None;
            loop {
                if schedule.producer_stop.requested() || difftest::cancelled_requested() {
                    break;
                }
                let mut managed = ManagedContext::new(Config::for_model());
                let exit = managed.run_scopes(|ctx, budget| {
                    let classify = |sample: &Sample, certified, solvers: Solvers<'_, '_, B>| {
                        #[cfg(test)]
                        if paths.is_empty() {
                            let mut executor = test_executor.lock().unwrap();
                            executor.submit(vec![(sample.sample_id as usize, sample.clone(), certified)]);
                            return Ok(executor.drain().pop().unwrap().1);
                        }
                        let mode = super::classifier::Classification::for_mutant(certified);
                        super::classifier::classify_with(sample, mode, view, solvers, shared, target, replay_isa)
                    };
                    let submit_prepared =
                        |submission: Submission, solve_lease: Option<CoreLease>, solve_started: Instant| -> bool {
                            let elapsed = solve_started.elapsed();
                            // 阻塞写入 prepared_tx 之前立刻释放 Solve 核租约。
                            drop(solve_lease);
                            if !send_prepared(&prepared_tx, submission, schedule) {
                                return false;
                            }
                            if let Some(pool) = core_pool {
                                pool.refresh_ready_prepared(|| prepared_tx.len());
                                pool.record_produce(elapsed);
                            }
                            true
                        };
                    let smt_timeout = Duration::from_secs(options.mut_smt_timeout_secs.unwrap_or(3));
                    let mut lazy_solvers = SolverCache::new(4);
                    let mut certification = SolverCache::for_scan();
                    let mut mutators = super::mutator::HotMutators::new(histories, schemas);
                    mutators.isa = isa;
                    #[cfg(feature = "fuzz-ablation")]
                    mutators.set_structured_bitvec(options.ablation.structured_mut);
                    let mut did_smt_job = false;
                    'produce: loop {
                        // 仅在真正执行过 SMT 求解的任务后记账，避免去重/耗尽/空转白白消耗 cache_jobs。
                        if did_smt_job {
                            did_smt_job = false;
                            if budget.record_job() {
                                return ScopeAction::Recycle;
                            }
                        }
                        let (scheduled, cluster_id, mut reservation, pre_lease) =
                            if let Some((s, c, r, lease)) = deferred_task.take() {
                                (s, c, r, lease)
                            } else {
                                let (s, c, r) = {
                                    let mut state = schedule.state.lock().unwrap();
                                    loop {
                                if schedule.producer_stop.requested() || difftest::cancelled_requested() {
                                    break 'produce;
                                }
                                refresh_round(&mut state);
                                if options.max_rounds.is_some_and(|limit| state.rounds.completed >= limit) {
                                    schedule.stop_if_ready(&state, options, classes);
                                }
                                if schedule.producer_stop.requested() {
                                    break 'produce;
                                }
                                // 最后一圈只等待已经可能结算该圈的在途结果。
                                let lazy_pending = state.has_lazy_pending();
                                let awaiting_final_round = options.max_rounds == Some(state.rounds.completed + 1)
                                    && state.pending != 0
                                    && !state.rounds.active.is_empty()
                                    && !lazy_pending
                                    && state.rounds.active.iter().enumerate().all(|(class, &active)| {
                                        !active || state.rounds.served[class] || state.rounds.in_flight[class] != 0
                                    });
                                // 单生产者的模型跳转按提交顺序消费反馈，避免同一种子随线程时序改变调度。
                                let awaiting_feedback = path_jump_active
                                    && core_pool.map_or(producer_threads, |p| p.final_producers()) == 1
                                    && options.difftest.is_none()
                                    && state.pending != 0;
                                if awaiting_final_round
                                    || awaiting_feedback
                                    || options
                                        .budget
                                        .is_some_and(|budget| state.progress.completed + state.pending >= budget)
                                {
                                    state = schedule.changed.wait(state).unwrap();
                                    continue;
                                }
                                let attempt = state.attempts;
                                let mut rng = random_stream(options.random_seed, &options.scenario, attempt);
                                let use_control = !controls.is_empty()
                                    && guided_budget
                                        .map_or(attempt % 100 >= (100 - options.control_percent) as u64, |guided| {
                                            state.progress.completed + state.pending >= guided
                                        });
                                let baseline_order = if state.classes.is_empty() || state.weighted.is_some() {
                                    Vec::new()
                                } else {
                                    state.baseline.next_batch(state.classes.len())
                                };
                                let order_len = if state.classes.is_empty() {
                                    0
                                } else {
                                    state.weighted.as_ref().map_or(baseline_order.len(), |w| w.order_slice().len())
                                };
                                let mut selected: Option<(Scheduled, Option<usize>, Option<MutationKey>)> = None;
                                let dynamic_lazy_retry_cap = core_pool
                                    .map_or(producer_threads, |p| p.budget_cores())
                                    .saturating_div(2)
                                    .clamp(LAZY_RETRY_BASE_IN_FLIGHT, 16);
                                if !use_control && options.control_percent < 100 {
                                    let prefer_lazy = state.classes.is_empty()
                                        || (!state.lazy_seed_queue.is_empty() && attempt % 2 == 0);
                                    if prefer_lazy {
                                        if let Some(path_index) = state.pop_lazy_seed() {
                                            selected = Some((
                                                Scheduled::LazyPrestate {
                                                    path_index,
                                                    sample_id_hint: attempt,
                                                    is_retry: false,
                                                },
                                                None,
                                                None,
                                            ));
                                        }
                                    }
                                    let lazy_retry_cap = if state.classes.is_empty() {
                                        dynamic_lazy_retry_cap
                                    } else {
                                        LAZY_RETRY_BASE_IN_FLIGHT
                                    };
                                    if selected.is_none()
                                        && state.lazy_seed_queue.is_empty()
                                        && !state.lazy_retry_queue.is_empty()
                                        && state.lazy_retry_in_flight < lazy_retry_cap
                                        && (state.classes.is_empty() || attempt % 4 == 0)
                                    {
                                        if let Some(path_index) = state.pop_lazy_retry() {
                                            selected = Some((
                                                Scheduled::LazyPrestate {
                                                    path_index,
                                                    sample_id_hint: attempt,
                                                    is_retry: true,
                                                },
                                                None,
                                                None,
                                            ));
                                        }
                                    }
                                    let feedback_none = selection == &FeedbackSelection::None && !external_only;
                                    #[cfg(feature = "fuzz-mab")]
                                    let mut skipped_prepend: Option<(
                                        usize,
                                        usize,
                                        bool,
                                        Option<super::mab::MutationArm>,
                                    )> = None;
                                    #[cfg(not(feature = "fuzz-mab"))]
                                    let mut skipped_prepend: Option<(usize, usize, bool)> = None;
                                    if selected.is_none() && path_jump_active {
                                        let dag_avail = state.unexhausted_paths_count > 0;
                                        for pos in 0..order_len {
                                            let parent = state
                                                .weighted
                                                .as_ref()
                                                .map_or_else(|| baseline_order[pos], |w| w.order_slice()[pos]);
                                            let Some(entry) =
                                                state.select_path_jump_entry(parent, feedback_none, dag_avail)
                                            else {
                                                continue;
                                            };
                                            let base = state.classes[parent].clone();
                                            let can_shadow = state.shadow_eligible(parent, entry, shadow_enabled);
                                            let within_key = (parent, entry, parent, MutationOperator::Smt);
                                            let within_avail =
                                                state.eligible(parent, entry, parent, MutationOperator::Smt, quota)
                                                    && !state.generating.contains(&within_key);
                                            let has_path_move = dag_avail || within_avail;
                                            if !can_shadow && !has_path_move {
                                                continue;
                                            }
                                            let shadow_pct = options.shadow_prob.unwrap_or(35);
                                            let probe_dispatches =
                                                state.weighted.as_ref().map(|w| w.dispatch_count(parent));
                                            let pick_shadow = pick_shadow_for_path_jump(
                                                can_shadow,
                                                has_path_move,
                                                shadow_pct,
                                                probe_dispatches,
                                                || rng.next_u64(),
                                            );
                                            if pick_shadow {
                                                if let Some(sched) = state.schedule_shadow(
                                                    parent,
                                                    entry,
                                                    attempt,
                                                    &mut rng,
                                                    feedback_none,
                                                    false,
                                                    &baseline_order,
                                                    #[cfg(feature = "fuzz-mab")]
                                                    None,
                                                ) {
                                                    selected = Some(sched);
                                                    break;
                                                }
                                                #[cfg(feature = "fuzz-mab")]
                                                skipped_prepend.get_or_insert((parent, entry, false, None));
                                                #[cfg(not(feature = "fuzz-mab"))]
                                                skipped_prepend.get_or_insert((parent, entry, false));
                                                if !has_path_move {
                                                    continue;
                                                }
                                            }
                                            // 无普通冲刷槽位的单指令父本在剩余调度中留出 1/2 做类内变异。
                                            // 仅能追加链时也可命中；已有阴影仍由跳转分支在认证后检查继承。
                                            let item = &state.entries[parent][entry];
                                            if within_avail
                                                && item.sample.shadow.is_none()
                                                && !item.shadow_choices().0
                                                && (!dag_avail || rng.next_u64() % 2 == 0)
                                            {
                                                state.within_class_dispatches += 1;
                                                selected = Some(state.schedule_mutation(
                                                    within_key,
                                                    attempt,
                                                    &rng,
                                                    #[cfg(feature = "fuzz-mab")]
                                                    None,
                                                ));
                                                break;
                                            }
                                            let near_threshold = if state.dag_guided_sched {
                                                let item_ref = &state.entries[parent][entry];
                                                let near_stalled = (item_ref.last_jump_near
                                                    && item_ref.stale_near_streak >= 1)
                                                    || (item_ref.born_from_near
                                                        && item_ref.selections > 0
                                                        && item_ref.children_novel_buckets == 0
                                                        && item_ref.children_new_disagreements == 0);
                                                if near_stalled {
                                                    state.hscheduler_throttled_pulls += 1;
                                                    50
                                                } else {
                                                    75
                                                }
                                            } else {
                                                75
                                            };
                                            let mut is_near = (rng.next_u64() % 100) < near_threshold;
                                            let mut plan_for = |near| {
                                                if near {
                                                    dag_catalog.plan_near_jump(
                                                        &base,
                                                        &state.path_hits,
                                                        &state.path_exhausted,
                                                        &state.unvisited_near_exhausted,
                                                        &state.all_near_exhausted,
                                                        &mut rng,
                                                    )
                                                } else {
                                                    dag_catalog.plan_far_jump(
                                                        &base,
                                                        &state.path_hits,
                                                        &state.path_exhausted,
                                                        &state.all_far_exhausted,
                                                        &mut rng,
                                                    )
                                                }
                                            };
                                            let mut plan = plan_for(is_near);
                                            // 本类耗尽后，抽到空计划不能跳过另一种仍可求解的守卫距离。
                                            if plan.is_empty() && !within_avail {
                                                is_near = !is_near;
                                                plan = plan_for(is_near);
                                            }
                                            let fallback_within = within_avail.then(|| base.clone());
                                            if plan.is_empty() && fallback_within.is_none() {
                                                continue;
                                            }
                                            let mutation_reservation =
                                                within_avail.then_some(within_key);
                                            if is_near {
                                                state.near_jump_dispatches += 1;
                                            } else {
                                                state.far_jump_dispatches += 1;
                                            }
                                            let item = &mut state.entries[parent][entry];
                                            item.selections += 1;
                                            item.last_jump_near = is_near;
                                            let sample = &item.sample;
                                            let op = if is_near { "near_jump" } else { "far_jump" };
                                            let record = json!({"sample_id":attempt,"operator":op,"form":op,
                                            "parent_sample_id":sample.sample_id,"parent_clause_id":base.clause_id,
                                            "parent_path_signature":base.path_signature,"parent_class_id":sample.class_id,
                                            "parent_corpus_entry":{"identity":base,"input_id":item.input_id},
                                            "target_identity":Value::Null});
                                            let job = Job { parent: sample.clone(), record, rng: rng.clone() };
                                            selected = Some((
                                                Scheduled::PathJump {
                                                    job,
                                                    plan,
                                                    fallback_within,
                                                    parent_entry: (parent, entry),
                                                },
                                                Some(parent),
                                                mutation_reservation,
                                            ));
                                            break;
                                        }
                                    } else if selected.is_none() {
                                        #[cfg(feature = "fuzz-drvfuzz")]
                                        let drvfuzz_hybrid_sdmodel_slot = drvfuzz_hybrid_possible && attempt % 3 == 0;
                                        #[cfg(feature = "fuzz-simfuzz")]
                                        let simfuzz_slot_rem = if drvfuzz_hybrid_possible { 1 } else { 0 };
                                        #[cfg(feature = "fuzz-simfuzz")]
                                        let simfuzz_hybrid_block_slot =
                                            simfuzz_hybrid_possible && attempt % 3 == simfuzz_slot_rem;
                                        for pos in 0..order_len {
                                            let parent = state
                                                .weighted
                                                .as_ref()
                                                .map_or_else(|| baseline_order[pos], |w| w.order_slice()[pos]);
                                            let base = state.classes[parent].clone();
                                            let targets = state.targets_for_class(parent);
                                            let is_available =
                                                |state: &Schedule, entry, target, op: MutationOperator| {
                                                    state.eligible(parent, entry, target, op, quota)
                                                        && !state.generating.contains(&(parent, entry, target, op))
                                                };
                                            let neighbor_list =
                                                neighbors_in_targets(&base, &targets, &state.classes, &state.hits);

                                            let smt_entry = if enabled_ops.contains(&MutationOperator::Smt) {
                                                state.select_parent_entry(
                                                    parent,
                                                    &targets,
                                                    MutationOperator::Smt,
                                                    quota,
                                                    shadow_enabled,
                                                    feedback_none,
                                                )
                                            } else {
                                                None
                                            };
                                            #[cfg(feature = "fuzz-ablation")]
                                            let generic_entry = if concrete_only_mode {
                                                state.select_parent_entry(
                                                    parent,
                                                    &targets,
                                                    MutationOperator::GenericMut,
                                                    quota,
                                                    false,
                                                    feedback_none,
                                                )
                                            } else {
                                                None
                                            };
                                            #[cfg(feature = "fuzz-drvfuzz")]
                                            let drv_entry = if drvfuzz_only_mode || drvfuzz_hybrid_possible {
                                                state.select_parent_entry(
                                                    parent,
                                                    &targets,
                                                    MutationOperator::DrvFuzz,
                                                    quota,
                                                    false,
                                                    feedback_none,
                                                )
                                            } else {
                                                None
                                            };
                                            #[cfg(feature = "fuzz-simfuzz")]
                                            let sim_entry = if simfuzz_only_mode || simfuzz_hybrid_possible {
                                                state.select_parent_entry(
                                                    parent,
                                                    &targets,
                                                    MutationOperator::SimFuzz,
                                                    quota,
                                                    false,
                                                    feedback_none,
                                                )
                                            } else {
                                                None
                                            };

                                            #[cfg(feature = "fuzz-mab")]
                                            let mab_selection = if options.mab_mode.is_enabled() {
                                                #[cfg(feature = "fuzz-prelude")]
                                                let allow_prelude = {
                                                    #[cfg(feature = "fuzz-ablation")]
                                                    {
                                                        options.ablation.prelude_enabled
                                                    }
                                                    #[cfg(not(feature = "fuzz-ablation"))]
                                                    {
                                                        true
                                                    }
                                                };
                                                #[cfg(not(feature = "fuzz-prelude"))]
                                                let allow_prelude = false;

                                                let mut eligible = Vec::with_capacity(super::mab::MutationArm::COUNT);
                                                if let Some(se) = smt_entry {
                                                    let se_within =
                                                        is_available(&state, se, parent, MutationOperator::Smt);
                                                    let se_neighbor = neighbor_list
                                                        .iter()
                                                        .copied()
                                                        .find(|&t| is_available(&state, se, t, MutationOperator::Smt));
                                                    let se_shadow = state.shadow_eligible(parent, se, shadow_enabled);
                                                    if se_within {
                                                        eligible.push(super::mab::MutationArm::WithinClass);
                                                    }
                                                    if se_neighbor.is_some() {
                                                        eligible.push(super::mab::MutationArm::Neighbor);
                                                    }
                                                    if se_shadow {
                                                        eligible.push(super::mab::MutationArm::Shadow);
                                                    }
                                                    if allow_prelude && options.difftest.is_some() && se_within {
                                                        eligible.push(super::mab::MutationArm::PreludeWithinClass);
                                                    }
                                                }
                                                #[cfg(feature = "fuzz-drvfuzz")]
                                                if drvfuzz_hybrid_possible {
                                                    if let Some(ae) = drv_entry {
                                                        if is_available(&state, ae, parent, MutationOperator::DrvFuzz)
                                                            || neighbor_list.iter().any(|&t| {
                                                                is_available(&state, ae, t, MutationOperator::DrvFuzz)
                                                            })
                                                        {
                                                            eligible.push(super::mab::MutationArm::SdModel);
                                                        }
                                                    }
                                                }
                                                #[cfg(feature = "fuzz-simfuzz")]
                                                if simfuzz_hybrid_possible {
                                                    if let Some(ae) = sim_entry {
                                                        if is_available(&state, ae, parent, MutationOperator::SimFuzz)
                                                            || neighbor_list.iter().any(|&t| {
                                                                is_available(&state, ae, t, MutationOperator::SimFuzz)
                                                            })
                                                        {
                                                            eligible.push(super::mab::MutationArm::SimFuzz);
                                                        }
                                                    }
                                                }
                                                if eligible.is_empty() {
                                                    None
                                                } else {
                                                    let arm = state.mab.select(&eligible);
                                                    let (chosen_entry, chosen_op) = match arm {
                                                        #[cfg(feature = "fuzz-drvfuzz")]
                                                        super::mab::MutationArm::SdModel => (
                                                            drv_entry.expect("MAB SdModel 臂必须有可用父本"),
                                                            MutationOperator::DrvFuzz,
                                                        ),
                                                        #[cfg(feature = "fuzz-simfuzz")]
                                                        super::mab::MutationArm::SimFuzz => (
                                                            sim_entry.expect("MAB SimFuzz 臂必须有可用父本"),
                                                            MutationOperator::SimFuzz,
                                                        ),
                                                        _ => (
                                                            smt_entry.expect("MAB SMT/Shadow 臂必须有 SMT 可用父本"),
                                                            MutationOperator::Smt,
                                                        ),
                                                    };
                                                    Some((chosen_entry, chosen_op, Some(arm)))
                                                }
                                            } else {
                                                None
                                            };

                                            let non_mab_pick = || -> Option<(usize, MutationOperator)> {
                                                #[cfg(feature = "fuzz-ablation")]
                                                if concrete_only_mode {
                                                    return generic_entry.map(|e| (e, MutationOperator::GenericMut));
                                                }
                                                #[cfg(feature = "fuzz-drvfuzz")]
                                                if drvfuzz_only_mode {
                                                    return drv_entry.map(|e| (e, MutationOperator::DrvFuzz));
                                                }
                                                #[cfg(feature = "fuzz-simfuzz")]
                                                if simfuzz_only_mode {
                                                    return sim_entry.map(|e| (e, MutationOperator::SimFuzz));
                                                }
                                                #[cfg(feature = "fuzz-drvfuzz")]
                                                if drvfuzz_hybrid_sdmodel_slot {
                                                    if let Some(e) = drv_entry {
                                                        return Some((e, MutationOperator::DrvFuzz));
                                                    }
                                                }
                                                #[cfg(feature = "fuzz-simfuzz")]
                                                if simfuzz_hybrid_block_slot {
                                                    if let Some(e) = sim_entry {
                                                        return Some((e, MutationOperator::SimFuzz));
                                                    }
                                                }
                                                if let Some(e) = smt_entry {
                                                    return Some((e, MutationOperator::Smt));
                                                }
                                                #[cfg(feature = "fuzz-drvfuzz")]
                                                if drvfuzz_hybrid_possible {
                                                    if let Some(e) = drv_entry {
                                                        return Some((e, MutationOperator::DrvFuzz));
                                                    }
                                                }
                                                #[cfg(feature = "fuzz-simfuzz")]
                                                if simfuzz_hybrid_possible {
                                                    if let Some(e) = sim_entry {
                                                        return Some((e, MutationOperator::SimFuzz));
                                                    }
                                                }
                                                None
                                            };

                                            #[cfg(feature = "fuzz-mab")]
                                            let picked = if options.mab_mode.is_enabled() {
                                                mab_selection
                                            } else {
                                                non_mab_pick().map(|(e, op)| (e, op, None))
                                            };
                                            #[cfg(not(feature = "fuzz-mab"))]
                                            let picked: Option<(
                                                usize,
                                                MutationOperator,
                                                Option<()>,
                                            )> = non_mab_pick().map(|(e, op)| (e, op, None));

                                            if let Some((entry, operator, mab_chosen)) = picked {
                                                #[cfg(not(feature = "fuzz-mab"))]
                                                let _ = mab_chosen;
                                                let can_shadow = operator == MutationOperator::Smt
                                                    && state.shadow_eligible(parent, entry, shadow_enabled);
                                                let has_smt_target = operator == MutationOperator::Smt
                                                    && targets.iter().any(|target| {
                                                        is_available(&state, entry, *target, MutationOperator::Smt)
                                                    });

                                                let pick_shadow = if let Some(prob) = options.shadow_prob {
                                                    can_shadow
                                                        && prob > 0
                                                        && (!has_smt_target || (rng.next_u64() % 100) < u64::from(prob))
                                                } else {
                                                    #[cfg(feature = "fuzz-mab")]
                                                    {
                                                        if let Some(arm) = mab_chosen {
                                                            arm == super::mab::MutationArm::Shadow
                                                        } else {
                                                            let entry_ref = &state.entries[parent][entry];
                                                            let shadow_boosted = entry_ref.chain_credit > 0
                                                                || entry_ref.children_novel_buckets > 0
                                                                || entry_ref.children_new_disagreements > 0;
                                                            can_shadow
                                                                && (!has_smt_target
                                                                    || if shadow_boosted {
                                                                        rng.next_u64() % 4 != 0
                                                                    } else {
                                                                        rng.next_u64() % 3 != 0
                                                                    })
                                                        }
                                                    }
                                                    #[cfg(not(feature = "fuzz-mab"))]
                                                    {
                                                        let entry_ref = &state.entries[parent][entry];
                                                        let shadow_boosted = entry_ref.chain_credit > 0
                                                            || entry_ref.children_novel_buckets > 0
                                                            || entry_ref.children_new_disagreements > 0;
                                                        can_shadow
                                                            && (!has_smt_target
                                                                || if shadow_boosted {
                                                                    rng.next_u64() % 4 != 0
                                                                } else {
                                                                    rng.next_u64() % 3 != 0
                                                                })
                                                    }
                                                };
                                                if pick_shadow {
                                                    if let Some(sched) = state.schedule_shadow(
                                                        parent,
                                                        entry,
                                                        attempt,
                                                        &mut rng,
                                                        feedback_none,
                                                        true,
                                                        &baseline_order,
                                                        #[cfg(feature = "fuzz-mab")]
                                                        mab_chosen,
                                                    ) {
                                                        selected = Some(sched);
                                                        break;
                                                    }
                                                    #[cfg(feature = "fuzz-mab")]
                                                    skipped_prepend.get_or_insert((parent, entry, true, mab_chosen));
                                                    #[cfg(not(feature = "fuzz-mab"))]
                                                    skipped_prepend.get_or_insert((parent, entry, true));
                                                    if Schedule::should_continue_after_shadow_skip(
                                                        has_smt_target,
                                                        #[cfg(feature = "fuzz-mab")]
                                                        mab_chosen,
                                                    ) {
                                                        continue;
                                                    }
                                                }
                                                let within = is_available(&state, entry, parent, operator);
                                                let neighbor = neighbor_list
                                                    .into_iter()
                                                    .find(|&target| is_available(&state, entry, target, operator));
                                                let target = {
                                                    #[cfg(feature = "fuzz-mab")]
                                                    {
                                                        match mab_chosen {
                                                            Some(super::mab::MutationArm::WithinClass)
                                                            | Some(super::mab::MutationArm::PreludeWithinClass) => {
                                                                parent
                                                            }
                                                            Some(super::mab::MutationArm::Neighbor) => {
                                                                neighbor.expect("MAB 选中邻近臂时必须存在可用邻近目标")
                                                            }
                                                            Some(super::mab::MutationArm::SdModel)
                                                            | Some(super::mab::MutationArm::SimFuzz) => {
                                                                if within {
                                                                    parent
                                                                } else {
                                                                    neighbor.expect("选中的父本必须有可调度目标")
                                                                }
                                                            }
                                                            _ => {
                                                                if within
                                                                    && (neighbor.is_none() || rng.next_u64() & 1 == 0)
                                                                {
                                                                    parent
                                                                } else {
                                                                    neighbor.expect("选中的父本必须有可调度目标")
                                                                }
                                                            }
                                                        }
                                                    }
                                                    #[cfg(not(feature = "fuzz-mab"))]
                                                    {
                                                        if within && (neighbor.is_none() || rng.next_u64() & 1 == 0) {
                                                            parent
                                                        } else {
                                                            neighbor.expect("选中的父本必须有可调度目标")
                                                        }
                                                    }
                                                };
                                                selected = Some(state.schedule_mutation(
                                                    (parent, entry, target, operator),
                                                    attempt,
                                                    &rng,
                                                    #[cfg(feature = "fuzz-mab")]
                                                    mab_chosen,
                                                ));
                                                break;
                                            }
                                        }
                                    }
                                    if selected.is_none() {
                                        if let Some(path_index) = state.pop_lazy_seed() {
                                            selected = Some((
                                                Scheduled::LazyPrestate {
                                                    path_index,
                                                    sample_id_hint: attempt,
                                                    is_retry: false,
                                                },
                                                None,
                                                None,
                                            ));
                                        } else if state.lazy_seed_queue.is_empty()
                                            && state.lazy_retry_in_flight < dynamic_lazy_retry_cap
                                        {
                                            if let Some(path_index) = state.pop_lazy_retry() {
                                                selected = Some((
                                                    Scheduled::LazyPrestate {
                                                        path_index,
                                                        sample_id_hint: attempt,
                                                        is_retry: true,
                                                    },
                                                    None,
                                                    None,
                                                ));
                                            }
                                        }
                                    }
                                    if selected.is_none() {
                                        #[cfg(feature = "fuzz-mab")]
                                        if let Some((parent, entry, use_vec_credit, mab_arm)) = skipped_prepend {
                                            selected = Some(state.schedule_skipped_prepend(
                                                parent,
                                                entry,
                                                attempt,
                                                &rng,
                                                use_vec_credit,
                                                mab_arm,
                                            ));
                                        }
                                        #[cfg(not(feature = "fuzz-mab"))]
                                        if let Some((parent, entry, use_vec_credit)) = skipped_prepend {
                                            selected = Some(state.schedule_skipped_prepend(
                                                parent,
                                                entry,
                                                attempt,
                                                &rng,
                                                use_vec_credit,
                                            ));
                                        }
                                    }
                                }
                                if selected.is_none() && !controls.is_empty() {
                                    let index = (rng.next_u64() % controls.len() as u64) as usize;
                                    let mut sample = controls[index].clone();
                                    sample.sample_id = attempt;
                                    let mut record = control_records[index].clone();
                                    record["control_source_sample_id"] = record["sample_id"].clone();
                                    record["sample_id"] = json!(attempt);
                                    record["form"] = json!("recorded_control");
                                    let (parent, entry) = control_parents[index];
                                    let item = &mut state.entries[parent][entry];
                                    item.selections += 1;
                                    record["parent_corpus_entry"] =
                                        json!({"identity":classes[parent],"input_id":item.input_id});
                                    selected =
                                        Some((Scheduled::Control(sample, record, (parent, entry)), Some(parent), None));
                                }
                                if let Some((scheduled, parent, mutation)) = selected {
                                    if let Some(key) = mutation {
                                        assert!(state.generating.insert(key));
                                    }
                                    let is_lazy_retry =
                                        matches!(scheduled, Scheduled::LazyPrestate { is_retry: true, .. });
                                    if let Some(parent) = parent {
                                        if let Some(weighted) = &mut state.weighted {
                                            weighted.scheduled(parent);
                                        }
                                        state.baseline.advance_round_robin(parent);
                                        state.rounds.in_flight[parent] += 1;
                                    } else {
                                        state.lazy_in_flight += 1;
                                        if is_lazy_retry {
                                            state.lazy_retry_in_flight += 1;
                                        }
                                    }
                                    state.attempts += 1;
                                    state.pending += 1;
                                    break (
                                        scheduled,
                                        parent,
                                        Reservation {
                                            schedule: schedule.clone(),
                                            class: parent,
                                            is_lazy_retry,
                                            mutation,
                                        },
                                    );
                                }
                                if state.pending == 0 {
                                    if state.lazy_prestate
                                        && options.control_percent < 100
                                        && state.entries.iter().all(Vec::is_empty)
                                        && state.lazy_round_progressed
                                    {
                                        let refill: Vec<usize> = lazy_seed_paths
                                            .iter()
                                            .copied()
                                            .filter(|&pidx| {
                                                state.path_hits.get(pidx).copied().unwrap_or(0) == 0
                                                    && !state.path_exhausted.get(pidx).copied().unwrap_or(false)
                                                    && !state.lazy_retry_enqueued.contains(&pidx)
                                            })
                                            .collect();
                                        if !refill.is_empty() {
                                            state.lazy_round_progressed = false;
                                            state.lazy_seed_queue.extend(refill);
                                            schedule.changed.notify_all();
                                            continue;
                                        }
                                    }
                                    schedule.producer_stop.stop(&schedule.changed, "candidates-exhausted");
                                    break 'produce;
                                }
                                state = schedule.changed.wait(state).unwrap();
                            }
                        };
                        (s, c, r, None)
                    };
                        let solve_lease = match pre_lease {
                            Some(lease) => Some(lease),
                            None => match core_pool {
                                Some(pool) => match pool.acquire_timeout(Phase::Solve, Duration::from_secs(5)) {
                                    AcquireOutcome::Acquired(lease) => Some(lease),
                                    AcquireOutcome::Closed => break 'produce,
                                    AcquireOutcome::TimedOut => {
                                        return ScopeAction::Done(ProduceExit::WaitLease(Box::new((
                                            scheduled,
                                            cluster_id,
                                            reservation,
                                        ))));
                                    }
                                },
                                None => None,
                            },
                        };
                        let solve_started = Instant::now();
                        if let Scheduled::Shadow {
                            mut job,
                            slots,
                            #[cfg(feature = "fuzz-shadow")]
                            prepend,
                            novelty_credit,
                            parent_entry,
                            identity,
                            #[cfg(feature = "fuzz-mab")]
                            mab_arm,
                        } = scheduled
                        {
                            let generate_started = Instant::now();
                            let mut claimed = None;
                            let mut synth_unknown = false;
                            let mut synth_cancelled = false;
                            // 前后多指令堆叠机制对称，前缀链占比由 [harness.shadow].prefix_chain_percent 配置（默认 70）。
                            #[cfg(feature = "fuzz-shadow")]
                            let prepend = matches!(slots, ShadowAttempt::Chained) && prepend;
                            #[cfg(not(feature = "fuzz-shadow"))]
                            let prepend = false;
                            if prepend {
                                did_smt_job = true;
                                #[cfg(feature = "fuzz-shadow")]
                                {
                                    let prepend_strategy = if job.rng.next_u64() & 1 == 0 {
                                        super::shadow::WindowStrategy::SameClusterBurst
                                    } else {
                                        super::shadow::WindowStrategy::CrossClusterMix
                                    };
                                    let ranked_prepend = shadow_catalog.ranked_leading_clauses(
                                        &job.parent,
                                        leading_clauses,
                                        prepend_strategy,
                                        isa.unwrap(),
                                        &mut job.rng,
                                    );
                                    const PREPEND_PATH_BUDGET: usize = 4;
                                    let concrete_timeout = Schedule::prepend_concrete_timeout(smt_timeout);
                                    let prepend_wall_origin = Instant::now();
                                    let uninstallable = &mut preparation.shadow_uninstallable;
                                    let loop_res = super::shadow::execute_prepend_attempts(
                                        &ranked_prepend,
                                        4,
                                        shadow_growth.effective_chain_fast_fallback_cpu(),
                                        concrete_timeout,
                                        &mut certification,
                                        &mut preparation.chain_metrics,
                                        |clause| shadow_catalog.clause_cost_tier(clause),
                                        super::shadow::thread_cpu_time,
                                        || prepend_wall_origin.elapsed(),
                                        |clause, cert_cache| {
                                            isla_lib::smt::with_interruptible_timeout(concrete_timeout, || {
                                                shadow_catalog.prepend(
                                                    clause,
                                                    &job.parent,
                                                    Some(PREPEND_PATH_BUDGET),
                                                    view,
                                                    shared,
                                                    target,
                                                    isa.unwrap(),
                                                    directory,
                                                    &options.scenario,
                                                    Solvers::Cached(ctx, cert_cache),
                                                    None,
                                                )
                                            })
                                        },
                                        |clause, cert_cache| {
                                            isla_lib::smt::with_interruptible_timeout(smt_timeout, || {
                                                shadow_catalog.prepend_with_symbolic(
                                                    clause,
                                                    &job.parent,
                                                    Some(PREPEND_PATH_BUDGET),
                                                    view,
                                                    shared,
                                                    target,
                                                    isa.unwrap(),
                                                    directory,
                                                    &options.scenario,
                                                    Solvers::Cached(ctx, cert_cache),
                                                )
                                            })
                                        },
                                        |proof| {
                                            let spec = proof.judged.sample.shadow.clone().unwrap();
                                            if isa.unwrap().generate_case(&proof.judged.sample).is_err() {
                                                *uninstallable += 1;
                                                return None;
                                            }
                                            let submission = prepare_chain_submission(
                                                directory,
                                                &options.scenario,
                                                &proof.judged,
                                                &proof.chain_step_classes,
                                                |sample, sig| schedule.claim_candidate(sample, sig),
                                            )?;
                                            Some((submission, spec, proof.steps.len(), proof.chain_step_classes))
                                        },
                                        program_control::stopping,
                                    );
                                    synth_cancelled = loop_res.cancelled;
                                    if let Some((
                                        (submission, spec, chain_len, chain_step_classes),
                                        used_symbolic,
                                        downgraded_fast_only,
                                    )) = loop_res.accepted
                                    {
                                        preparation.chain_metrics.synthesized += 1;
                                        *preparation.chain_metrics.length_hist.entry(chain_len).or_default() += 1;
                                        job.record["target_identity"] = json!(&submission.identity);
                                        job.record["form"] = json!(if used_symbolic {
                                            "chain_prepend_symbolic"
                                        } else {
                                            "chain_prepend"
                                        });
                                        let window = json!({
                                            "direction": "prepend",
                                            "symbolic": used_symbolic,
                                            "strategy": prepend_strategy,
                                            "downgraded_fast_only": downgraded_fast_only,
                                            "chain_len": chain_len,
                                            "steps": chain_step_classes,
                                        });
                                        claimed = Some((submission, spec, false, window));
                                        synth_unknown = false;
                                    } else {
                                        synth_unknown = loop_res.saw_unknown;
                                    }
                                }
                            } else {
                                for _ in 0..4 {
                                let synthesized = match slots {
                                    ShadowAttempt::Chained => {
                                        #[cfg(feature = "fuzz-shadow")]
                                        {
                                            let res = shadow_catalog.synthesize_chained_sequence(
                                                &job.parent,
                                                novelty_credit,
                                                shadow_growth,
                                                target,
                                                shared,
                                                isa.unwrap(),
                                                &mut job.rng,
                                                paths,
                                                Solvers::Cached(ctx, &mut certification),
                                                &mut preparation.chain_metrics,
                                                smt_timeout,
                                            );
                                            if !matches!(res, super::shadow::ShadowSynthesizeOutcome::NoCandidate) {
                                                did_smt_job = true;
                                            }
                                            res
                                        }
                                        #[cfg(not(feature = "fuzz-shadow"))]
                                        {
                                            unreachable!("未启用前向链式序列")
                                        }
                                    }
                                    ShadowAttempt::Dead(slots) => {
                                        #[cfg(feature = "fuzz-ablation")]
                                        let synthesized = match options.ablation.shadow_mode {
                                            super::options::ShadowMode::Native => shadow_catalog.synthesize_or_grow(
                                                &job.parent,
                                                slots,
                                                novelty_credit,
                                                shadow_growth,
                                                isa.expect("Shadow 需要 ISA 能力实现"),
                                                &mut job.rng,
                                                paths,
                                                ctx,
                                                smt_timeout,
                                            ),
                                            super::options::ShadowMode::Random => shadow_catalog.synthesize_random(
                                                &job.parent,
                                                slots,
                                                novelty_credit,
                                                shadow_growth,
                                                isa.expect("Shadow 需要 ISA 能力实现"),
                                                &mut job.rng,
                                                paths,
                                                ctx,
                                                smt_timeout,
                                            ),
                                        };
                                        #[cfg(not(feature = "fuzz-ablation"))]
                                        let synthesized = shadow_catalog.synthesize_or_grow(
                                            &job.parent,
                                            slots,
                                            novelty_credit,
                                            shadow_growth,
                                            isa.expect("Shadow 需要 ISA 能力实现"),
                                            &mut job.rng,
                                            paths,
                                            ctx,
                                            smt_timeout,
                                        );
                                        did_smt_job = true;
                                        synthesized
                                    }
                                };
                                let (mut candidate, spec, rematerialized, window) = match synthesized {
                                    super::shadow::ShadowSynthesizeOutcome::Synthesized(
                                        candidate,
                                        spec,
                                        rematerialized,
                                        window,
                                    ) => (candidate, spec, rematerialized, window),
                                    super::shadow::ShadowSynthesizeOutcome::NoCandidate => break,
                                    super::shadow::ShadowSynthesizeOutcome::Unknown => {
                                        synth_unknown = true;
                                        break;
                                    }
                                    super::shadow::ShadowSynthesizeOutcome::Cancelled => {
                                        synth_cancelled = true;
                                        break;
                                    }
                                    super::shadow::ShadowSynthesizeOutcome::SolverError(err) => {
                                        panic!("Shadow 求解执行失败：{err}");
                                    }
                                };
                                candidate.shadow = Some(spec.clone());
                                // 前向生成的局部见证必须在包含空子句的完整目录上重验。
                                let expected_guard = if matches!(slots, ShadowAttempt::Chained) {
                                    #[cfg(feature = "fuzz-shadow")]
                                    {
                                        did_smt_job = true;
                                        let result = isla_lib::smt::with_interruptible_timeout(smt_timeout, || {
                                            super::shadow::prove_chain_with_steps_and_context(
                                                &candidate,
                                                false,
                                                view,
                                                shared,
                                                target,
                                                isa.unwrap(),
                                                replay_isa,
                                                Solvers::Cached(ctx, &mut certification),
                                            )
                                        });
                                        let result = match result {
                                            Ok(r) => Ok(r),
                                            Err(e) => CertifyOutcome::from_error(e),
                                        };
                                        let chain = match result {
                                            Ok(CertifyOutcome::Accepted(chain)) => chain,
                                            Ok(CertifyOutcome::Rejected(_)) => {
                                                preparation.chain_certify_rejected += 1;
                                                continue;
                                            }
                                            Ok(CertifyOutcome::Unknown(_)) => {
                                                synth_unknown = true;
                                                break;
                                            }
                                            Err(CertifyFatal::Stopped) => {
                                                if program_control::stopping() {
                                                    synth_cancelled = true;
                                                } else {
                                                    synth_unknown = true;
                                                }
                                                break;
                                            }
                                            Err(error) => panic!("整链认证失败 {error:?}"),
                                        };
                                        if isa.unwrap().generate_case(&chain.judged.sample).is_err() {
                                            preparation.shadow_uninstallable += 1;
                                            continue;
                                        }
                                        let Some(submission) = prepare_chain_submission(
                                            directory,
                                            &options.scenario,
                                            &chain.judged,
                                            &chain.chain_step_classes,
                                            |sample, sig| schedule.claim_candidate(sample, sig),
                                        ) else {
                                            continue;
                                        };
                                        let mut window = window;
                                        for (step, class) in window["steps"]
                                            .as_array_mut()
                                            .unwrap()
                                            .iter_mut()
                                            .rev()
                                            .zip(chain.chain_step_classes.iter().rev())
                                        {
                                            step["guard_vector"] = json!(class.guard_vector());
                                            step["clause_id"] = json!(class.clause_id());
                                            step["path_signature"] = json!(class.path_signature());
                                        }
                                        claimed = Some((submission, spec, rematerialized, window));
                                        break;
                                    }
                                    #[cfg(not(feature = "fuzz-shadow"))]
                                    unreachable!("未启用链式序列")
                                } else if rematerialized {
                                    let started = Instant::now();
                                    let key = (identity.clause_id.as_str(), identity.path_signature);
                                    let resident = paths_by_key.get(&key).expect("早陷入重求解父本必须对应常驻路径");
                                    let certified = certify_rematerialized_on_path(
                                        resident,
                                        facts_by_key.get(&key).copied(),
                                        &candidate,
                                        shared,
                                        target,
                                        &mut mutators,
                                        ctx,
                                        smt_timeout,
                                    );
                                    preparation.certify.record(started.elapsed());
                                    match certified {
                                        RematerializeCertifyOutcome::Certified(witness, sample) => {
                                            candidate = sample;
                                            witness["guard_vector"].as_str().unwrap().to_owned()
                                        }
                                        RematerializeCertifyOutcome::Rejected(reason) => {
                                            preparation.chain_certify_rejected += 1;
                                            isla_lib::log!(
                                                isla_lib::log::SYM_EXEC,
                                                &format!(
                                                    "fuzz discard: chain_certify_rejected clause={} sig={} reason={reason}",
                                                    identity.clause_id, identity.path_signature
                                                )
                                            );
                                            continue;
                                        }
                                        RematerializeCertifyOutcome::Unknown => {
                                            synth_unknown = true;
                                            break;
                                        }
                                        RematerializeCertifyOutcome::Cancelled => {
                                            synth_cancelled = true;
                                            break;
                                        }
                                    }
                                } else {
                                    identity.guard_vector.clone()
                                };
                                // 更换阴影窗口后也核对实际安装入口，不能从父本手工拼出证书。
                                let started = Instant::now();
                                did_smt_job = true;
                                let checked = certifier.certify_candidate(
                                    &candidate,
                                    &mut job.record,
                                    Solvers::Cached(ctx, &mut certification),
                                    smt_timeout,
                                );
                                preparation.certify.record(started.elapsed());
                                let Some(proof) = until_program_stop(checked, "阴影候选竞争认证失败") else {
                                    synth_cancelled = true;
                                    break;
                                };
                                let (mut row, actual) = match proof {
                                    CertifyOutcome::Accepted(proof) => proof,
                                    CertifyOutcome::Rejected(_) => {
                                        preparation.chain_certify_rejected += 1;
                                        continue;
                                    }
                                    CertifyOutcome::Unknown(reason) => {
                                        preparation.defer_certification(reason, schedule, None);
                                        synth_unknown = true;
                                        break;
                                    }
                                };
                                if row["guard_vector"] != expected_guard
                                    || actual.path_signature != identity.path_signature
                                    || actual.clause_id != identity.clause_id
                                {
                                    continue;
                                }
                                candidate = actual;
                                // 只有完整可安装的窗口才参与去重、调度和反馈。
                                if isa.unwrap().generate_case(&candidate).is_err() {
                                    preparation.shadow_uninstallable += 1;
                                    isla_lib::log!(
                                        isla_lib::log::SYM_EXEC,
                                        &format!(
                                            "fuzz discard: shadow_uninstallable clause={} sig={}",
                                            identity.clause_id, identity.path_signature
                                        )
                                    );
                                    continue;
                                }
                                let submission = {
                                    if !schedule.claim_candidate(&candidate, identity.path_signature) {
                                        continue;
                                    }
                                    let actual_identity =
                                        bind_class(directory, &options.scenario, &mut candidate, &mut row);
                                    ChainSubmission {
                                        identity: actual_identity,
                                        sample: candidate,
                                        certificate: row,
                                        payload_chain_classes: Vec::new(),
                                    }
                                };
                                claimed = Some((submission, spec, rematerialized, window));
                                break;
                                }
                            }
                            preparation.mutate.record(generate_started.elapsed());
                            if synth_cancelled {
                                break 'produce;
                            }
                            if claimed.is_none() && synth_unknown {
                                #[cfg(feature = "fuzz-shadow")]
                                if matches!(slots, ShadowAttempt::Chained) {
                                    schedule.state.lock().unwrap().record_chain_direction_outcome(prepend, false);
                                }
                                // UNKNOWN 为暂时性求解未决，不计入确定耗尽或重复。
                                preparation.shadow_unknown += 1;
                                reservation.refund_unproductive_probe();
                                isla_lib::log!(
                                    isla_lib::log::SYM_EXEC,
                                    &format!(
                                        "fuzz discard: shadow_unknown clause={} sig={}",
                                        identity.clause_id, identity.path_signature
                                    )
                                );
                                continue;
                            }
                            let Some((submission, spec, rematerialized, window)) = claimed else {
                                {
                                    let mut state = schedule.state.lock().unwrap();
                                    #[cfg(feature = "fuzz-shadow")]
                                    if matches!(slots, ShadowAttempt::Chained) {
                                        state.record_chain_direction_outcome(prepend, false);
                                    }
                                    let (p_idx, e_idx) = parent_entry;
                                    let failures = state.entries[p_idx][e_idx].failures(slots, prepend);
                                    *failures += 1;
                                    if *failures >= SHADOW_EXHAUST_LIMIT {
                                        state.rounds.active[p_idx] = state.class_active(p_idx, eligibility);
                                        state.rounds.advance();
                                    }
                                }
                                preparation.duplicates += 1;
                                continue;
                            };
                            {
                                let mut state = schedule.state.lock().unwrap();
                                #[cfg(feature = "fuzz-shadow")]
                                if matches!(slots, ShadowAttempt::Chained) {
                                    state.record_chain_direction_outcome(prepend, true);
                                }
                                *state.entries[parent_entry.0][parent_entry.1].failures(slots, prepend) = 0;
                            }
                            let ChainSubmission {
                                identity: actual_identity,
                                sample: candidate,
                                certificate: row,
                                payload_chain_classes,
                            } = submission;
                            job.record["main_certified"] = json!(true);
                            job.record["chain_certified"] = json!(spec.is_chained());
                            job.record["installed"] = json!(true);
                            job.record["changes"] = json!([{"chained_suffix":spec.chained_suffix.len(),"shadow_topology": spec.topology, "window": window, "fallthrough": spec.fallthrough.len(), "untaken_target": spec.untaken_target.len(), "rematerialized_dst": rematerialized}]);
                            job.record["actual_identity"] = json!(&actual_identity);
                            job.record["actual_certified"] = json!(true);
                            let extraction_started = Instant::now();
                            let feature = selection.enabled("model_semantic").then(|| {
                                super::feedback::extract(
                                    &candidate,
                                    &actual_identity,
                                    isa.expect("模型覆盖需要指令集实现"),
                                )
                            });
                            let extraction = extraction_started.elapsed();
                            let input = Prepared {
                                judged_sample: Some(candidate.clone()),
                                sample: candidate,
                                record: job.record,
                                judged: Some(row.clone()),
                                certificate: Some(row),
                                payload_chain_classes,
                                hardware_only: false,
                                feature,
                                extraction,
                                parent_entry: Some(parent_entry),
                                #[cfg(feature = "fuzz-mab")]
                                mab_arm,
                            };
                            if !submit_prepared(Submission { input, cluster_id, reservation }, solve_lease, solve_started) {
                                break;
                            }
                            continue;
                        }
                        #[cfg(feature = "fuzz-ablation")]
                        if matches!(scheduled, Scheduled::Mutation { operator: MutationOperator::GenericMut, .. }) {
                            if let Scheduled::Mutation {
                                mut job,
                                parent_entry,
                                target_index: _,
                                target_identity,
                                operator,
                                #[cfg(feature = "fuzz-mab")]
                                    mab_arm: _,
                            } = scheduled
                            {
                                let generate_started = Instant::now();
                                let outcome = super::generic_mut::mutate_generic_concrete(
                                    &job.parent,
                                    isa.expect("通用黑盒变异需要 ISA 能力实现"),
                                    &mut job.rng,
                                );
                                preparation.mutate.record(generate_started.elapsed());
                                let (mut candidate, changes) = match outcome {
                                    super::generic_mut::GenericMutationResult::Mutated(c, ops) => (c, ops),
                                    super::generic_mut::GenericMutationResult::Unmutable => {
                                        reservation.generated(Some(eligibility));
                                        preparation.exhausted += 1;
                                        continue;
                                    }
                                };
                                if !schedule.claim_candidate(&candidate, target_identity.path_signature) {
                                    let exhausted_now = {
                                        let mut state = schedule.state.lock().unwrap();
                                        let e = &mut state.entries[parent_entry.0][parent_entry.1];
                                        let count = e.hw_mut_failures.entry(operator).or_insert(0);
                                        *count += 1;
                                        *count >= HW_MUTATION_DUPLICATE_LIMIT
                                    };
                                    reservation.generated(exhausted_now.then_some(eligibility));
                                    preparation.duplicates += 1;
                                    continue;
                                }
                                {
                                    let mut state = schedule.state.lock().unwrap();
                                    state.entries[parent_entry.0][parent_entry.1].hw_mut_failures.insert(operator, 0);
                                }
                                reservation.generated(None);
                                let identity = target_identity;
                                candidate.class_id = None;
                                job.record["changes"] = changes;
                                job.record["target_identity"] = json!(&identity);
                                job.record["actual_identity"] = Value::Null;
                                job.record["proven_identity"] = Value::Null;
                                job.record["actual_certified"] = json!(false);
                                job.record["sample_provenance"] = json!("hardware_only");
                                let input = Prepared {
                                    sample: candidate,
                                    judged_sample: None,
                                    record: job.record,
                                    judged: None,
                                    certificate: None,
                                    payload_chain_classes: Vec::new(),
                                    hardware_only: true,
                                    feature: None,
                                    extraction: std::time::Duration::ZERO,
                                    parent_entry: Some(parent_entry),
                                    #[cfg(feature = "fuzz-mab")]
                                    mab_arm: None,
                                };
                                if !submit_prepared(Submission { input, cluster_id, reservation }, solve_lease, solve_started) {
                                    break;
                                }
                                continue;
                            }
                        }
                        #[cfg(feature = "fuzz-drvfuzz")]
                        if matches!(scheduled, Scheduled::Mutation { operator: MutationOperator::DrvFuzz, .. }) {
                            if let Scheduled::Mutation {
                                mut job,
                                parent_entry,
                                target_index: _,
                                target_identity,
                                operator,
                                #[cfg(feature = "fuzz-mab")]
                                mab_arm,
                            } = scheduled
                            {
                                let generate_started = Instant::now();
                                let mut claimed = None;
                                let mut unmutable = true;
                                for _ in 0..4 {
                                    let mut candidate = (*job.parent).clone();
                                    let changes = super::drvfuzz::apply_sdmodel_mutation(
                                        &mut candidate,
                                        isa.expect("DRVFuzz 需要 ISA 能力实现"),
                                        &mut job.rng,
                                        true,
                                    );
                                    if changes.as_array().is_some_and(|a| !a.is_empty()) {
                                        unmutable = false;
                                    }
                                    if schedule.claim_candidate(&candidate, target_identity.path_signature) {
                                        claimed = Some((candidate, changes));
                                        break;
                                    }
                                }
                                preparation.mutate.record(generate_started.elapsed());
                                let Some((mut candidate, changes)) = claimed else {
                                    let exhausted_now = unmutable || {
                                        let mut state = schedule.state.lock().unwrap();
                                        let e = &mut state.entries[parent_entry.0][parent_entry.1];
                                        let count = e.hw_mut_failures.entry(operator).or_insert(0);
                                        *count += 1;
                                        *count >= HW_MUTATION_DUPLICATE_LIMIT
                                    };
                                    reservation.generated(exhausted_now.then_some(eligibility));
                                    if unmutable {
                                        preparation.exhausted += 1;
                                    } else {
                                        preparation.duplicates += 1;
                                    }
                                    continue;
                                };
                                {
                                    let mut state = schedule.state.lock().unwrap();
                                    state.entries[parent_entry.0][parent_entry.1].hw_mut_failures.insert(operator, 0);
                                }
                                reservation.generated(None);
                                let identity = target_identity;
                                candidate.class_id = None;
                                job.record["changes"] = changes;
                                job.record["target_identity"] = json!(&identity);
                                job.record["actual_identity"] = Value::Null;
                                job.record["proven_identity"] = Value::Null;
                                job.record["actual_certified"] = json!(false);
                                job.record["sample_provenance"] = json!("hardware_only");
                                #[cfg(feature = "fuzz-mab")]
                                let attributed_arm = mab_arm.filter(|&a| a == super::mab::MutationArm::SdModel);
                                let input = Prepared {
                                    sample: candidate,
                                    judged_sample: None,
                                    record: job.record,
                                    judged: None,
                                    certificate: None,
                                    payload_chain_classes: Vec::new(),
                                    hardware_only: true,
                                    feature: None,
                                    extraction: std::time::Duration::ZERO,
                                    parent_entry: Some(parent_entry),
                                    #[cfg(feature = "fuzz-mab")]
                                    mab_arm: attributed_arm,
                                };
                                if !submit_prepared(Submission { input, cluster_id, reservation }, solve_lease, solve_started) {
                                    break;
                                }
                                continue;
                            }
                        }
                        #[cfg(feature = "fuzz-simfuzz")]
                        if matches!(scheduled, Scheduled::Mutation { operator: MutationOperator::SimFuzz, .. }) {
                            if let Scheduled::Mutation {
                                mut job,
                                parent_entry,
                                target_index: _,
                                target_identity,
                                operator,
                                #[cfg(feature = "fuzz-mab")]
                                mab_arm,
                            } = scheduled
                            {
                                let isa = isa.expect("SimFuzz 需要 ISA 能力实现");
                                let generate_started = Instant::now();
                                let mut claimed = None;
                                let mut unmutable = true;
                                for _ in 0..4 {
                                    let mut candidate = (*job.parent).clone();
                                    let (changes, mut_stats) = super::simfuzz::apply_simfuzz_block_mutation(
                                        &mut candidate,
                                        isa,
                                        &mut job.rng,
                                        super::simfuzz::DEFAULT_SIMILARITY_THRESHOLD,
                                        super::simfuzz::DEFAULT_BLOCK_RETRIES,
                                        true,
                                    );
                                    if changes.as_array().is_some_and(|a| !a.is_empty()) || mut_stats.blocks_mutated > 0
                                    {
                                        unmutable = false;
                                    }
                                    // 进入去重表前完成回放兼容性预检，硬件专用样本不能等到消费者才变成 unreplayable。
                                    if isa.generate_case(&candidate).is_err() {
                                        continue;
                                    }
                                    if schedule.claim_candidate(&candidate, target_identity.path_signature) {
                                        claimed = Some((candidate, changes, mut_stats));
                                        break;
                                    }
                                }
                                preparation.mutate.record(generate_started.elapsed());
                                let Some((mut candidate, changes, mut_stats)) = claimed else {
                                    let exhausted_now = unmutable || {
                                        let mut state = schedule.state.lock().unwrap();
                                        let e = &mut state.entries[parent_entry.0][parent_entry.1];
                                        let count = e.hw_mut_failures.entry(operator).or_insert(0);
                                        *count += 1;
                                        *count >= HW_MUTATION_DUPLICATE_LIMIT
                                    };
                                    reservation.generated(exhausted_now.then_some(eligibility));
                                    if unmutable {
                                        preparation.exhausted += 1;
                                    } else {
                                        preparation.duplicates += 1;
                                    }
                                    continue;
                                };
                                {
                                    let mut state = schedule.state.lock().unwrap();
                                    state.entries[parent_entry.0][parent_entry.1].hw_mut_failures.insert(operator, 0);
                                    state.simfuzz_tracker.record_mutation_stats(mut_stats);
                                }
                                reservation.generated(None);
                                let identity = target_identity;
                                candidate.class_id = None;
                                job.record["changes"] = changes;
                                job.record["target_identity"] = json!(&identity);
                                job.record["actual_identity"] = Value::Null;
                                job.record["proven_identity"] = Value::Null;
                                job.record["actual_certified"] = json!(false);
                                job.record["sample_provenance"] = json!("hardware_only");
                                #[cfg(feature = "fuzz-mab")]
                                let attributed_arm = mab_arm.filter(|&a| a == super::mab::MutationArm::SimFuzz);
                                let input = Prepared {
                                    sample: candidate,
                                    judged_sample: None,
                                    record: job.record,
                                    judged: None,
                                    certificate: None,
                                    payload_chain_classes: Vec::new(),
                                    hardware_only: true,
                                    feature: None,
                                    extraction: std::time::Duration::ZERO,
                                    parent_entry: Some(parent_entry),
                                    #[cfg(feature = "fuzz-mab")]
                                    mab_arm: attributed_arm,
                                };
                                if !submit_prepared(Submission { input, cluster_id, reservation }, solve_lease, solve_started) {
                                    break;
                                }
                                continue;
                            }
                        }
                        #[cfg(feature = "fuzz-mab")]
                        let mut chosen_mab_arm: Option<super::mab::MutationArm> = None;
                        let mut shadow_parent = None;
                        let mut direct_seed_claim = None;
                        let lazy_retry = match &scheduled {
                            Scheduled::LazyPrestate { path_index, is_retry, .. } => Some((*path_index, *is_retry)),
                            _ => None,
                        };
                        let mut candidate_smt_timeout = smt_timeout;
                        let (mut sample, mut record, parent_entry, in_place_judged) = match scheduled {
                            Scheduled::Shadow { .. } => unreachable!("Shadow 分支已提前处理"),
                            Scheduled::LazyPrestate { path_index, sample_id_hint, is_retry } => {
                                let resident = &paths[path_index];
                                if is_retry {
                                    candidate_smt_timeout = smt_timeout.saturating_mul(6).max(Duration::from_secs(30));
                                }
                                let witness_seed = isla_lib::smt::sample_witness_seed(
                                    options.random_seed,
                                    resident.signature,
                                    0,
                                    sample_id_hint as usize,
                                );
                                let solve_started = Instant::now();
                                #[cfg(test)]
                                let force_deferred = match test_lazy_deferred_modes()
                                    .lock()
                                    .unwrap()
                                    .get(&options.scenario)
                                    .copied()
                                    .unwrap_or(0)
                                {
                                    1 => !is_retry,
                                    2 => true,
                                    _ => false,
                                };
                                #[cfg(not(test))]
                                let force_deferred = false;
                                let attempt = if force_deferred {
                                    Attempt::Deferred
                                } else {
                                    did_smt_job = true;
                                    lazy::lazy_prestate(
                                        &mut lazy_solvers,
                                        ctx,
                                        resident,
                                        shared,
                                        target,
                                        isa,
                                        witness_seed,
                                        sample_id_hint,
                                        candidate_smt_timeout,
                                        is_retry,
                                    )
                                };
                                preparation.lazy_prestate.solve.record(solve_started.elapsed());
                                if is_retry && !matches!(attempt, Attempt::Stopped) {
                                    preparation.lazy_prestate.retried += 1;
                                }
                                match attempt {
                                    Attempt::Stopped => break 'produce,
                                    Attempt::Deferred => {
                                        preparation.defer_lazy_prestate(schedule, path_index, is_retry);
                                        continue;
                                    }
                                    Attempt::ProvenExhausted(()) => {
                                        preparation.lazy_prestate.unsat += 1;
                                        preparation.exhausted += 1;
                                        let mut st = schedule.state.lock().unwrap();
                                        if !st.path_exhausted[path_index] {
                                            st.path_exhausted[path_index] = true;
                                            st.unexhausted_paths_count = st.unexhausted_paths_count.saturating_sub(1);
                                        }
                                        continue;
                                    }
                                    Attempt::Generated(sample) => {
                                        if !schedule.claim_candidate(&sample, resident.signature) {
                                            preparation.lazy_prestate.duplicates += 1;
                                            preparation.duplicates += 1;
                                            continue;
                                        }
                                        let record = json!({
                                            "sample_id": sample_id_hint,
                                            "operator": "lazy_prestate",
                                            "form": "lazy_prestate",
                                            "clause_id": resident.clause_id,
                                            "path_signature": resident.signature,
                                            "parent_sample_id": Value::Null,
                                            "parent_corpus_entry": Value::Null,
                                            "target_identity": Value::Null,
                                            "changes": [{"lazy_prestate": true}],
                                        });
                                        (sample, record, None, None)
                                    }
                                }
                            }
                            Scheduled::Control(sample, record, parent_entry) => {
                                (sample, record, Some(parent_entry), None)
                            }
                            Scheduled::PathJump { mut job, plan, fallback_within, parent_entry } => {
                                use isla_lib::executor::samples::mutation::GuardTarget;
                                assert!(
                                    !is_hardware_only_sample(&job.parent),
                                    "非 SMT 认证样本不得进入 Isla SMT 路径变异"
                                );
                                let parent_gv = job.record["parent_corpus_entry"]["identity"]["guard_vector"]
                                    .as_str()
                                    .expect("路径跳转需要父本守卫向量")
                                    .to_owned();
                                let sample_id_hint = job.record["sample_id"].as_u64().unwrap();
                                let generate_started = Instant::now();
                                let deadline = generate_started.checked_add(smt_timeout).expect("跳转计划截止时间溢出");
                                let mut jumped = None;
                                let mut stopped = false;
                                let mut path_jump_deferred = false;

                                'plan: for step in &plan {
                                    if schedule.producer_stop.requested() || difftest::cancelled_requested() {
                                        stopped = true;
                                        break 'plan;
                                    }
                                    let pidx = step.path_index();
                                    let resident = &paths[pidx];
                                    let avoid_gvs = {
                                        let state = schedule.state.lock().unwrap();
                                        state
                                            .guard_vectors_by_path
                                            .get(&(resident.clause_id.clone(), resident.signature))
                                            .cloned()
                                            .unwrap_or_default()
                                    };
                                    for _ in 0..2 {
                                        let guard_target = match *step {
                                            super::path_jump::PathJumpStep::SamePathGuardFlip {
                                                min_dist,
                                                max_dist,
                                                only_unvisited,
                                                ..
                                            } => GuardTarget::HammingRange {
                                                reference: &parent_gv,
                                                min_dist,
                                                max_dist,
                                                avoid: &avoid_gvs,
                                                only_unvisited,
                                            },
                                            super::path_jump::PathJumpStep::CrossResidentPath { .. } => {
                                                GuardTarget::Any { avoid: &avoid_gvs }
                                            }
                                        };
                                        let cross_res = solve_jump_target(deadline, Instant::now(), || {
                                            did_smt_job = true;
                                            let mutator =
                                                mutators.for_path(resident, facts.get(pidx), ctx, shared, target)?;
                                            mutator.generate_cross_path(
                                                &job.parent,
                                                &options.scenario,
                                                sample_id_hint,
                                                guard_target,
                                                &mut job.rng,
                                            )
                                        });
                                        match cross_res {
                                            Attempt::Stopped => {
                                                stopped = true;
                                                break 'plan;
                                            }
                                            Attempt::Deferred => {
                                                preparation.deferred_smt += 1;
                                                path_jump_deferred = true;
                                                isla_lib::log!(
                                                    isla_lib::log::SYM_EXEC,
                                                    &format!(
                                                        "fuzz discard: deferred_smt(path_jump) clause={} sig={}",
                                                        resident.clause_id, resident.signature
                                                    )
                                                );
                                                if Instant::now() >= deadline {
                                                    preparation.mutate.record(generate_started.elapsed());
                                                    reservation.refund_unproductive_probe();
                                                    continue 'produce;
                                                }
                                                break;
                                            }
                                            Attempt::ProvenExhausted(()) => {
                                                let mut state = schedule.state.lock().unwrap();
                                                match *step {
                                                    super::path_jump::PathJumpStep::SamePathGuardFlip {
                                                        path_index,
                                                        min_dist: 1,
                                                        only_unvisited: true,
                                                        ..
                                                    } => {
                                                        state
                                                            .unvisited_near_exhausted
                                                            .insert((path_index, parent_gv.clone()));
                                                    }
                                                    super::path_jump::PathJumpStep::SamePathGuardFlip {
                                                        path_index,
                                                        min_dist: 1,
                                                        only_unvisited: false,
                                                        ..
                                                    } => {
                                                        state
                                                            .unvisited_near_exhausted
                                                            .insert((path_index, parent_gv.clone()));
                                                        state
                                                            .all_near_exhausted
                                                            .insert((path_index, parent_gv.clone()));
                                                    }
                                                    super::path_jump::PathJumpStep::SamePathGuardFlip {
                                                        path_index,
                                                        min_dist: 3,
                                                        only_unvisited: false,
                                                        ..
                                                    } => {
                                                        state
                                                            .all_far_exhausted
                                                            .insert((path_index, parent_gv.clone()));
                                                    }
                                                    super::path_jump::PathJumpStep::CrossResidentPath {
                                                        path_index,
                                                        ..
                                                    } => {
                                                        if !state.path_exhausted[path_index] {
                                                            state.path_exhausted[path_index] = true;
                                                            state.unexhausted_paths_count =
                                                                state.unexhausted_paths_count.saturating_sub(1);
                                                        }
                                                    }
                                                    _ => (),
                                                }
                                                break;
                                            }
                                            #[allow(unused_mut)]
                                            Attempt::Generated((mut sample, realized_identity, mut judged, changes)) => {
                                                #[cfg(feature = "fuzz-prelude")]
                                                if job.parent.shadow.is_none() && sample.shadow.is_none() {
                                                    #[cfg(feature = "fuzz-ablation")]
                                                    let allow_prelude = options.ablation.prelude_enabled;
                                                    #[cfg(not(feature = "fuzz-ablation"))]
                                                    let allow_prelude = true;
                                                    if allow_prelude
                                                        && options.difftest.is_some()
                                                        && job.rng.next_u64() % 5 == 0
                                                    {
                                                        super::prelude::attach_transparent_prelude(
                                                            &mut sample,
                                                            isa.expect("前导指令需要 ISA 能力实现"),
                                                            &mut job.rng,
                                                        );
                                                        judged.sample.shadow.clone_from(&sample.shadow);
                                                    }
                                                }
                                                if job.parent.shadow.is_none()
                                                    && !schedule
                                                        .claim_candidate(&sample, realized_identity.path_signature)
                                                {
                                                    continue;
                                                }
                                                job.record["target_identity"] = json!(&realized_identity);
                                                job.record["jump_kind"] = json!(step.kind());
                                                job.record["inherited_shadow"] = json!(false);
                                                job.record["changes"] = Value::Array(changes);
                                                jumped = Some((sample, judged));
                                                break 'plan;
                                            }
                                        }
                                    }
                                }

                                if stopped {
                                    preparation.mutate.record(generate_started.elapsed());
                                    break 'produce;
                                }

                                if let Some((sample, judged)) = jumped {
                                    preparation.mutate.record(generate_started.elapsed());
                                    reservation.generated(None);
                                    if job.parent.shadow.is_some() {
                                        shadow_parent = Some(job.parent);
                                    }
                                    (sample, job.record, Some(parent_entry), Some(judged))
                                } else if let Some(within_id) = fallback_within {
                                    let pidx = dag_catalog
                                        .path_index(&within_id.clause_id, within_id.path_signature)
                                        .expect("回退类路径必须存在");
                                    let resident = &paths[pidx];
                                    job.record["target_identity"] = json!(&within_id);
                                    job.record["jump_kind"] = json!("fallback_within_class");
                                    let within_record = json!({
                                        "sample_id": sample_id_hint,
                                        "operator": "A",
                                        "target_identity": &within_id,
                                    });
                                    let candidate = solve_jump_target(deadline, Instant::now(), || {
                                        did_smt_job = true;
                                        let mutator =
                                            mutators.for_path(resident, facts.get(pidx), ctx, shared, target)?;
                                        mutator.generate_with_reason(&job.parent, &within_record, &mut job.rng)
                                    });
                                    preparation.mutate.record(generate_started.elapsed());
                                    match candidate {
                                        Attempt::Stopped => break 'produce,
                                        Attempt::Deferred => {
                                            preparation.deferred_smt += 1;
                                            reservation.refund_unproductive_probe();
                                            isla_lib::log!(
                                                isla_lib::log::SYM_EXEC,
                                                &format!(
                                                    "fuzz discard: deferred_smt(fallback_within) clause={} sig={}",
                                                    resident.clause_id, resident.signature
                                                )
                                            );
                                            continue;
                                        }
                                        _ => (),
                                    }
                                    if let Attempt::Generated((sample, judged, changes)) = candidate {
                                        reservation.generated(None);
                                        if job.parent.shadow.is_some() {
                                            shadow_parent = Some(job.parent);
                                        } else if !schedule.claim_candidate(&sample, within_id.path_signature) {
                                            preparation.duplicates += 1;
                                            continue;
                                        }
                                        job.record["inherited_shadow"] = json!(false);
                                        job.record["changes"] = Value::Array(changes);
                                        (sample, job.record, Some(parent_entry), Some(judged))
                                    } else {
                                        let direct_seed = options.difftest.is_some()
                                            && matches!(
                                                candidate,
                                                Attempt::ProvenExhausted(ExhaustionReason::ZeroDegreesOfFreedom)
                                            )
                                            && schedule.claim_seed(&job.parent, within_id.path_signature, parent_entry);
                                        if direct_seed {
                                            // 认证取得确定结果后再提交耗尽状态，避免未决认证永久消耗唯一一次直送机会。
                                            direct_seed_claim = Some((parent_entry, within_id.path_signature));
                                            let mut direct = (*job.parent).clone();
                                            direct.sample_id = 0;
                                            job.record["changes"] = json!([{"seed_direct": true}]);
                                            (direct, job.record, Some(parent_entry), None)
                                        } else {
                                            reservation.generated(Some(eligibility));
                                            preparation.exhausted += 1;
                                            continue;
                                        }
                                    }
                                } else {
                                    preparation.mutate.record(generate_started.elapsed());
                                    if path_jump_deferred {
                                        reservation.refund_unproductive_probe();
                                    }
                                    reservation.generated(None);
                                    continue;
                                }
                            }
                            Scheduled::Mutation {
                                mut job,
                                parent_entry,
                                target_index,
                                target_identity,
                                operator: _,
                                #[cfg(feature = "fuzz-mab")]
                                mab_arm,
                            } => {
                                #[cfg(feature = "fuzz-mab")]
                                {
                                    chosen_mab_arm = mab_arm;
                                }
                                let generate_started = Instant::now();
                                let pidx = dag_catalog
                                    .path_index(&target_identity.clause_id, target_identity.path_signature)
                                    .expect("目标类路径必须存在");
                                let resident = &paths[pidx];
                                let key = (resident.clause_id.as_str(), resident.signature);
                                assert!(
                                    !is_hardware_only_sample(&job.parent),
                                    "非 SMT 认证样本不得进入 Isla SMT 路径变异"
                                );
                                let attempt = solve_mutation(Instant::now() + smt_timeout, || {
                                    let mutator = mutators.for_path(
                                        resident,
                                        facts_by_key.get(&key).copied(),
                                        ctx,
                                        shared,
                                        target,
                                    )?;
                                    did_smt_job = true;
                                    mutator.generate_with_reason(&job.parent, &job.record, &mut job.rng)
                                });
                                preparation.mutate.record(generate_started.elapsed());
                                let candidate = match attempt {
                                    Attempt::Stopped => break 'produce,
                                    Attempt::Deferred => {
                                        preparation.deferred_smt += 1;
                                        reservation.refund_unproductive_probe();
                                        isla_lib::log!(
                                            isla_lib::log::SYM_EXEC,
                                            &format!(
                                                "fuzz discard: deferred_smt(mutation) clause={} sig={}",
                                                key.0, key.1
                                            )
                                        );
                                        continue;
                                    }
                                    Attempt::Generated(generated) => Ok(generated),
                                    Attempt::ProvenExhausted(reason) => Err(reason),
                                };
                                #[allow(unused_mut)]
                                match candidate {
                                    Ok((mut sample, mut judged, changes)) => {
                                        reservation.generated(None);
                                        #[cfg(feature = "fuzz-prelude")]
                                        {
                                            #[cfg(feature = "fuzz-ablation")]
                                            let allow_prelude = options.ablation.prelude_enabled;
                                            #[cfg(not(feature = "fuzz-ablation"))]
                                            let allow_prelude = true;
                                            #[cfg(feature = "fuzz-mab")]
                                            let attach_prelude = if options.mab_mode.is_enabled() {
                                                allow_prelude
                                                    && options.difftest.is_some()
                                                    && mab_arm == Some(super::mab::MutationArm::PreludeWithinClass)
                                            } else {
                                                allow_prelude
                                                    && options.difftest.is_some()
                                                    && job.rng.next_u64() % 5 == 0
                                            };
                                            #[cfg(not(feature = "fuzz-mab"))]
                                            let attach_prelude = allow_prelude
                                                && options.difftest.is_some()
                                                && job.rng.next_u64() % 5 == 0;
                                            if attach_prelude {
                                                if let Some(prelude_isa) = isa {
                                                    super::prelude::attach_transparent_prelude(
                                                        &mut sample,
                                                        prelude_isa,
                                                        &mut job.rng,
                                                    );
                                                    judged.sample.shadow.clone_from(&sample.shadow);
                                                }
                                            }
                                        }
                                        if !schedule.claim_candidate(&sample, target_identity.path_signature) {
                                            preparation.duplicates += 1;
                                            continue;
                                        }
                                        job.record["changes"] = Value::Array(changes);
                                        (sample, job.record, Some(parent_entry), Some(judged))
                                    }
                                    Err(exhaustion_reason) => {
                                        // 仅在求解器证明类内无替代输入（ZeroDegreesOfFreedom，如 FENCE.I / EBREAK）时
                                        // 才允许通过独立一次性状态送入硬件对拍一次；历史耗尽（HistoryExhausted）绝不直送。
                                        let is_zero_dof = exhaustion_reason == ExhaustionReason::ZeroDegreesOfFreedom;
                                        let direct_seed = is_zero_dof
                                            && options.difftest.is_some()
                                            && target_index == parent_entry.0
                                            && schedule.claim_seed(
                                                &job.parent,
                                                target_identity.path_signature,
                                                parent_entry,
                                            );
                                        if direct_seed {
                                            // 认证取得确定结果后再提交耗尽状态，避免未决认证永久消耗唯一一次直送机会。
                                            direct_seed_claim = Some((parent_entry, target_identity.path_signature));
                                            let mut direct = (*job.parent).clone();
                                            direct.sample_id = 0;
                                            job.record["changes"] = json!([{"seed_direct": true}]);
                                            (direct, job.record, Some(parent_entry), None)
                                        } else {
                                            reservation.generated(Some(eligibility));
                                            preparation.exhausted += 1;
                                            continue;
                                        }
                                    }
                                }
                            }
                        };
                        if schedule.producer_stop.requested() || difftest::cancelled_requested() {
                            break;
                        }
                        let (mut judged, mut judged_sample, pool_certified) = if lazy_retry.is_some()
                            || in_place_judged.is_some()
                        {
                            #[cfg(test)]
                            if let Some(recorded) =
                                test_certify_timeouts().lock().unwrap().get_mut(&options.scenario)
                            {
                                recorded.push(candidate_smt_timeout);
                            }
                            let started = Instant::now();
                            did_smt_job = true;
                            let result = certifier.certify_candidate(
                                &sample,
                                &mut record,
                                Solvers::Cached(ctx, &mut certification),
                                candidate_smt_timeout,
                            );
                            preparation.certify.record(started.elapsed());
                            let Some(proof) = until_program_stop(result, "候选竞争认证失败") else { break };
                            let (row, typed_sample) = match proof {
                                CertifyOutcome::Accepted(proof) => proof,
                                CertifyOutcome::Rejected(_) => continue,
                                CertifyOutcome::Unknown(reason) => {
                                    reservation.refund_unproductive_probe();
                                    preparation.defer_certification(reason, schedule, lazy_retry);
                                    continue;
                                }
                            };
                            // 单路径见证遭到竞争拒绝时，本轮没有进展，不再填充相同的懒生成队列。
                            if let Some((_, is_retry)) = lazy_retry {
                                schedule.state.lock().unwrap().lazy_round_progressed = true;
                                preparation.lazy_prestate.succeeded += 1;
                                if is_retry {
                                    preparation.lazy_prestate.retry_succeeded += 1;
                                }
                            }
                            if let Some(witness) = in_place_judged {
                                if witness.path_signature != typed_sample.path_signature
                                    || witness.sample.clause_id != typed_sample.clause_id
                                    || row["guard_vector"] != witness.guard_vector
                                {
                                    continue;
                                }
                            }
                            (Some(row), Some(typed_sample), true)
                        } else {
                            let certified = options.difftest.is_some() && !options.certify_all;
                            let classification_started = Instant::now();
                            did_smt_job = true;
                            let judged = classify_until_stop(
                                classify(&sample, certified, Solvers::Cached(ctx, &mut certification)),
                                "fuzz 判定失败",
                            );
                            if certified {
                                preparation.certify.record(classification_started.elapsed());
                            } else {
                                preparation.fast_seconds += classification_started.elapsed().as_secs_f64();
                            }
                            let judged = match judged {
                                ClassifyStep::Ready(judged) => judged,
                                ClassifyStep::Deferred(reason) => {
                                    if let Some((entry_ref, sig)) = direct_seed_claim {
                                        schedule.release_seed(&sample, sig, entry_ref);
                                    }
                                    reservation.refund_unproductive_probe();
                                    preparation.defer_certification(reason, schedule, None);
                                    continue;
                                }
                                ClassifyStep::Stopped => break,
                            };
                            let typed_sample =
                                judged.as_ref().map(|j| serde_json::from_value::<Sample>(j["sample"].clone()).unwrap());
                            (judged, typed_sample, certified)
                        };
                        let actual = judged.as_ref().map(|row| directory.identity(&options.scenario, row));
                        record["actual_identity"] = json!(actual);
                        if !record["target_identity"].is_null() {
                            assert_eq!(record["target_identity"], json!(actual), "求解器 mutant 未命中目标类");
                        }
                        let extraction = Instant::now();
                        let feature = actual.as_ref().filter(|_| selection.enabled("model_semantic")).map(|identity| {
                            super::feedback::extract(
                                judged_sample.as_ref().unwrap(),
                                identity,
                                isa.expect("模型覆盖需要指令集实现"),
                            )
                        });
                        let data_obs = selection
                            .enabled("data_diversity")
                            .then(|| judged_sample.as_ref().map(DataObservation::from_sample))
                            .flatten();
                        let novel = {
                            let guard = schedule.state.lock().unwrap();
                            feature.as_ref().is_some_and(|feature| guard.feedback.is_model_novel(feature))
                                || data_obs.as_ref().is_some_and(|obs| guard.feedback.is_data_novel(obs))
                        };
                        let extraction = extraction.elapsed();
                        #[cfg(feature = "fuzz-drvfuzz")]
                        let drvfuzz_needs_cert = options.drvfuzz_mode.is_enabled();
                        #[cfg(not(feature = "fuzz-drvfuzz"))]
                        let drvfuzz_needs_cert = false;
                        #[cfg(feature = "fuzz-divefuzz")]
                        let divefuzz_needs_cert = options.divefuzz_mode.is_enabled();
                        #[cfg(not(feature = "fuzz-divefuzz"))]
                        let divefuzz_needs_cert = false;
                        #[cfg(feature = "fuzz-simfuzz")]
                        let simfuzz_needs_cert = options.simfuzz_mode.is_enabled();
                        #[cfg(not(feature = "fuzz-simfuzz"))]
                        let simfuzz_needs_cert = false;
                        let is_new_dynamic_class = dynamic_classes_enabled
                            && actual
                                .as_ref()
                                .is_some_and(|id| !schedule.state.lock().unwrap().class_index.contains_key(id));
                        let needs_certificate = judged.is_some()
                            && (options.certify_all
                                || options.difftest.is_some()
                                || novel
                                || is_new_dynamic_class
                                || drvfuzz_needs_cert
                                || divefuzz_needs_cert
                                || simfuzz_needs_cert);
                        let mut certificate = if pool_certified {
                            judged.clone()
                        } else if needs_certificate {
                            let started = Instant::now();
                            did_smt_job = true;
                            let certified = classify_until_stop(
                                classify(&sample, true, Solvers::Cached(ctx, &mut certification)),
                                "fuzz 认证判定失败",
                            );
                            preparation.certify.record(started.elapsed());
                            let certified = match certified {
                                ClassifyStep::Ready(certified) => certified,
                                ClassifyStep::Deferred(reason) => {
                                    if let Some((entry_ref, sig)) = direct_seed_claim {
                                        schedule.release_seed(&sample, sig, entry_ref);
                                    }
                                    reservation.refund_unproductive_probe();
                                    preparation.defer_certification(reason, schedule, None);
                                    continue;
                                }
                                ClassifyStep::Stopped => break,
                            };
                            if let (Some(fast), Some(proof)) = (&mut judged, &certified) {
                                assert!(
                                    corpus::align_nondeterministic_registers(&mut fast["sample"], &proof["sample"]),
                                    "快档与认证档结果不同"
                                );
                            }
                            assert_eq!(judged, certified, "快档与认证档结果不同");
                            certified
                        } else {
                            None
                        };
                        if direct_seed_claim.is_some() {
                            reservation.generated(Some(eligibility));
                        }
                        record["actual_certified"] = json!(certificate.is_some());
                        if certificate.is_some() {
                            super::classifier::record_chain_proof(&mut sample, replay_isa.is_some());
                        }
                        if let Some(parent) = shadow_parent {
                            let identity = actual.as_ref().expect("路径变异必须命中目标类");
                            let inherited = super::path_jump::inherit_judged_shadow(
                                &parent,
                                &mut sample,
                                &mut judged,
                                &mut certificate,
                                replay_isa,
                            );
                            if inherited {
                                if let Some(js) = &mut judged_sample {
                                    js.shadow.clone_from(&sample.shadow);
                                }
                            }
                            if !schedule.claim_candidate(&sample, identity.path_signature) {
                                preparation.duplicates += 1;
                                continue;
                            }
                            record["inherited_shadow"] = json!(inherited);
                            if inherited {
                                schedule.state.lock().unwrap().shadow_inherits += 1;
                            }
                        }
                        if let Some(identity) = &actual {
                            let class_id = directory.classes.get(identity).map(|(id, _)| *id);
                            if let Some(js) = &mut judged_sample {
                                js.class_id = class_id;
                            }
                            for row in [&mut judged, &mut certificate].into_iter().flatten() {
                                row["sample"]["class_id"] = json!(class_id);
                            }
                        }
                        let payload_chain_classes =
                            judged.as_ref().map(super::dag_coverage::parse_chain_step_classes).unwrap_or_default();
                        let input = Prepared {
                            sample,
                            judged_sample,
                            record,
                            judged,
                            certificate,
                            payload_chain_classes,
                            hardware_only: false,
                            feature,
                            extraction,
                            parent_entry,
                            #[cfg(feature = "fuzz-mab")]
                            mab_arm: chosen_mab_arm,
                        };
                        if !submit_prepared(Submission { input, cluster_id, reservation }, solve_lease, solve_started) {
                            break;
                        }
                    }
                    ScopeAction::Done(ProduceExit::Done)
                });
                drop(managed);
                match exit {
                    Some(ProduceExit::WaitLease(boxed)) => {
                        let (scheduled, cluster_id, reservation) = *boxed;
                        let Some(pool) = core_pool else { break };
                        let Some(lease) = pool.acquire(Phase::Solve) else { break };
                        deferred_task = Some((scheduled, cluster_id, reservation, Some(lease)));
                    }
                    _ => break,
                }
            }
            guard.disarm();
            preparation
        };
        let mut producers = Vec::with_capacity(producer_threads);
        for _ in 0..producer_threads {
            let prepared_tx = prepared_tx.clone();
            producers.push(scope.spawn(move || produce(prepared_tx)));
        }
        if let Some(pool) = core_pool {
            let mut keep_tx = Some(prepared_tx);
            loop {
                if schedule.producer_stop.requested() {
                    break;
                }
                crossbeam::channel::select! {
                    recv(schedule.producer_stop.cancelled) -> _ => break,
                    recv(pool.producer_spawn_rx()) -> needed => {
                        let Ok(needed) = needed else { break };
                        if let Some(tx) = keep_tx.as_ref() {
                            while producers.len() < needed && !schedule.producer_stop.requested() {
                                let prepared_tx = tx.clone();
                                producers.push(scope.spawn(move || produce(prepared_tx)));
                            }
                        }
                    }
                }
            }
            drop(keep_tx.take());
        } else {
            drop(prepared_tx);
        }
        let mut preparation = Preparation::default();
        let mut panic = None;
        for producer in producers {
            match producer.join() {
                Ok(local) => {
                    preparation.duplicates += local.duplicates;
                    preparation.exhausted += local.exhausted;
                    preparation.deferred_smt += local.deferred_smt;
                    for (reason, count) in local.deferred_smt_reasons {
                        *preparation.deferred_smt_reasons.entry(reason).or_default() += count;
                    }
                    preparation.shadow_unknown += local.shadow_unknown;
                    preparation.shadow_uninstallable += local.shadow_uninstallable;
                    preparation.chain_certify_rejected += local.chain_certify_rejected;
                    preparation.chain_metrics.merge(&local.chain_metrics);
                    preparation.mutate.merge(local.mutate);
                    preparation.fast_seconds += local.fast_seconds;
                    preparation.certify.merge(local.certify);
                    preparation.lazy_prestate.merge(local.lazy_prestate);
                }
                Err(payload) => {
                    panic.get_or_insert(payload);
                }
            }
        }
        let (hardware_seconds, fatal_error) = match consumer.join() {
            Ok((seconds, worker_panic, fatal_err)) => {
                if let Some(payload) = worker_panic {
                    panic.get_or_insert(payload);
                }
                (seconds, fatal_err)
            }
            Err(payload) => {
                panic.get_or_insert(payload);
                (0.0, None)
            }
        };
        drop(watchdog_stop_tx);
        if let Some(watchdog) = deadline_watchdog {
            if let Err(payload) = watchdog.join() {
                panic.get_or_insert(payload);
            }
        }
        (preparation, hardware_seconds, panic, fatal_error)
    });
    drop(stop_listener);
    let cancelled = model_cancellation
        .as_ref()
        .and_then(difftest::CampaignCancellation::reason)
        .or_else(|| hardware.as_ref().and_then(DifftestExecutor::stop_reason));
    drop(hardware);
    let (stop_reason, stop_signal) = match cancelled {
        Some("SIGINT") => ("signal", Some("SIGINT")),
        Some("SIGTERM") => ("signal", Some("SIGTERM")),
        Some(reason) => (reason, None),
        None => (schedule.producer_stop.reason().expect("正常停止必须有明确原因"), None),
    };
    let mut state = schedule.state.lock().unwrap_or_else(|poison| poison.into_inner());
    assert_eq!(state.pending, 0, "停机后仍有已调度样本");
    refresh_round(&mut state);
    write_corpus_lineage(&options.output, &state.entries);
    writer.stages.initial_corpus_solve = Stage { count: corpus.len(), total: initial_solve };
    writer.stages.mutate = preparation.mutate;
    writer.stages.certify = preparation.certify;
    let stages = writer.finish(options, &selection, &initial_coverage, &state);
    let panic_message = panic.as_ref().map(|payload| {
        payload
            .downcast_ref::<String>()
            .map(String::as_str)
            .or(payload.downcast_ref::<&str>().copied())
            .unwrap_or("非字符串线程异常")
    });
    let lazy_solve_seconds = preparation.lazy_prestate.solve.total.as_secs_f64();
    let lazy_mean_ms = if preparation.lazy_prestate.solve.count == 0 {
        0.0
    } else {
        (lazy_solve_seconds * 1000.0) / preparation.lazy_prestate.solve.count as f64
    };
    let lazy_prestate_summary = json!({
        "enabled": lazy_prestate,
        "skipped_pre_enumeration": lazy_prestate,
        "symbolic_seed_paths": lazy_seed_paths.len(),
        "remaining_symbolic_paths": state.lazy_seed_queue.len(),
        "remaining_retry_paths": state.lazy_retry_queue.len(),
        "attempts": preparation.lazy_prestate.solve.count,
        "succeeded": preparation.lazy_prestate.succeeded,
        "unsat": preparation.lazy_prestate.unsat,
        "deferred": preparation.lazy_prestate.deferred,
        "retried": preparation.lazy_prestate.retried,
        "retry_succeeded": preparation.lazy_prestate.retry_succeeded,
        "retry_deferred": preparation.lazy_prestate.retry_deferred,
        "duplicates": preparation.lazy_prestate.duplicates,
        "solve_seconds": lazy_solve_seconds,
        "mean_solve_ms": lazy_mean_ms,
    });
    let auto_balance_summary = core_pool.as_ref().map(|pool| pool.summary_json());
    let reported_producers = core_pool.as_ref().map_or(producer_threads, |pool| pool.final_producers());
    let mut timing = json!({
        "campaign_seconds":started.elapsed().as_secs_f64(),"producers":reported_producers,"prepared_capacity":capacity,
        "stages":stages,"lazy_prestate":lazy_prestate_summary,"auto_balance":auto_balance_summary,
        "generate_seconds":preparation.mutate.total.as_secs_f64(),
        "fast_seconds":preparation.fast_seconds,"hardware_seconds":hardware_seconds,
        "certify_seconds":preparation.certify.total.as_secs_f64(),"solver_attempts":preparation.mutate.count,
        "duplicate_candidates":preparation.duplicates,"exhausted_requests":preparation.exhausted,
        "deferred_smt":preparation.deferred_smt,"deferred_smt_reasons":preparation.deferred_smt_reasons,
        "shadow_unknown":preparation.shadow_unknown,
        "shadow_uninstallable":preparation.shadow_uninstallable,"chain_certify_rejected":preparation.chain_certify_rejected,
        "chained_sequence":preparation.chain_metrics,
        "certified":writer.certified,"corpus_added":state.admitted,"hardware_only_corpus_added":state.hw_only_admitted,
        "completed_samples":state.progress.completed,
        "stalled":state.progress.stalled,"consecutive_invalid":state.progress.consecutive_invalid,
        "attempts":writer.attempts,"rounds":state.rounds.completed,"mutants":writer.attempts,
        "dag_coverage":state.dag_coverage.to_json(),
        "outcome_execution":writer.outcome_execution_summary(),
        "cancelled":cancelled.is_some(),"stop_reason":stop_reason,"stop_signal":stop_signal,"panic":panic_message
    });
    if let Some(diag) = &feedback_diag_json {
        timing["feedback_diagnostics"] = diag.clone();
    }
    if let Some(err) = &fatal_error {
        timing["fatal_error"] = json!(err);
    }
    if let Some(live) = &dag_cov_live {
        *live.lock().unwrap_or_else(|e| e.into_inner()) =
            (state.dag_coverage.report(), state.progress.completed as u64);
    }
    let mut sampler_err: Option<String> = None;
    if let Some(sampler) = dag_cov_sampler {
        if let Err(err) = sampler.finish() {
            eprintln!("警告：结束在线 DAG 覆盖率采样器失败：{err}");
            sampler_err = Some(err);
        }
    }
    write_stop(options, &timing);
    if let Some(payload) = panic {
        std::panic::resume_unwind(payload);
    }
    if let Some(err) = fatal_error {
        return Err(err);
    }
    if let Some(err) = sampler_err {
        return Err(err);
    }
    Ok(timing)
}

#[cfg(test)]
#[path = "campaign/tests.rs"]
pub(super) mod tests;
