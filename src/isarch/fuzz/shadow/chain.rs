//! 基于具体状态的前向链式多指令序列（Forward-Chained Multi-Instruction Sequence）：
//! 从已认证样本的终态 S_1（或已有链的末态 S_j）出发，沿 `ResidentPath` 池逐条推进
//! $S_0 \xrightarrow{I_1} S_1 \xrightarrow{I_2} \dots \xrightarrow{I_k} S_k$，
//! 全程保持模型无关、寄存器衔接与内存一致性（含真实 Store-to-Load 前递与 Store-to-Store 合并）。
use super::*;
mod prepend;
use crate::isarch::target::Target;
#[cfg(test)]
use isla_lib::executor::samples::JudgedSample;
use isla_lib::{
    error::{ExecError, SmtError},
    executor::samples::{equal, MemoryCell},
    log,
    smt::smtlib::Exp,
};
use serde_json::json;

use super::super::classifier::{classify_step, installation_matches, installed_input, Classification, Solvers};
use super::super::{
    backward::{BackwardChainOutcome, ChainProof, SlotOutcome},
    classifier::ResidentView,
    Directory,
};
use crate::isarch::{path_cache::ResidentCache, resident::ClausePositionCoverage};
use isla_lib::executor::samples::{fast::FastFacts, CertifyFatal, CertifyOutcome, JudgeReject, UnknownReason};

/// 目录下标、静态证明和求解器使用同一批驻留路径。
pub struct ChainQuery<'a, 'ir, B: BV> {
    pub paths: Vec<ResidentPath<B>>,
    pub facts: Vec<FastFacts>,
    pub(in crate::isarch::fuzz) facts_error: Option<ExecError>,
    pub clauses: BTreeMap<String, ClausePositionCoverage<B>>,
    pub catalog: ShadowCatalog<B>,
    pub(in crate::isarch::fuzz) shared: &'a SharedState<'ir, B>,
    pub(in crate::isarch::fuzz) target: &'a dyn Target<B>,
    pub(in crate::isarch::fuzz) isa: &'a dyn Isa,
    pub(in crate::isarch::fuzz) context: ManagedContext,
    pub(in crate::isarch::fuzz) directory: &'a Directory,
    pub(in crate::isarch::fuzz) scenario: &'a str,
}

impl<'a, 'ir, B: BV> ChainQuery<'a, 'ir, B> {
    pub fn new(
        cache: ResidentCache<B>,
        shared: &'a SharedState<'ir, B>,
        target: &'a dyn Target<B>,
        isa: &'a dyn Isa,
        directory: &'a Directory,
        scenario: &'a str,
    ) -> Self {
        let ResidentCache { paths, facts, clauses } = cache;
        let catalog = ShadowCatalog::from_paths(&paths, shared, 1, isa);
        // 构造接口不返回求解结果。保留恢复错误，由每个类型化查询在使用路径池前报告。
        let (facts, facts_error) = match crate::isarch::path_cache::restored_facts(&paths, &facts) {
            Ok(facts) => (facts, None),
            Err(error) => (Vec::new(), Some(error)),
        };
        Self {
            paths,
            facts,
            facts_error,
            clauses,
            catalog,
            shared,
            target,
            isa,
            directory,
            scenario,
            context: ManagedContext::new(isla_lib::smt::Config::for_model()),
        }
    }

    /// 合法搜索域限整链最多六条且锚点无前导序列，越界为 ProvenUnsat。
    /// 预算只计静态预筛后实际尝试的候选数，缺省不限制。
    pub fn prepend(
        &mut self,
        clause: &str,
        anchor: &Sample,
        budget: Option<usize>,
    ) -> BackwardChainOutcome<ChainProof> {
        self.search_predecessors(clause, anchor, budget, false)
    }

    fn search_predecessors(
        &mut self,
        clause: &str,
        anchor: &Sample,
        budget: Option<usize>,
        symbolic: bool,
    ) -> BackwardChainOutcome<ChainProof> {
        if let Some(error) = &self.facts_error {
            return match CertifyOutcome::<()>::from_error(error.clone()) {
                Err(error) => BackwardChainOutcome::CancelledOrError(error),
                Ok(CertifyOutcome::Unknown(reason)) => BackwardChainOutcome::Unknown(reason),
                _ => unreachable!(),
            };
        }
        let search = |ctx: &mut ManagedContext, joint: Option<(&ResidentPath<B>, &mut Solver<B>)>| {
            self.catalog.prepend(
                clause,
                anchor,
                budget,
                ResidentView { paths: &self.paths, facts: &self.facts, clauses: &self.clauses, decode_env: None },
                self.shared,
                self.target,
                self.isa,
                self.directory,
                self.scenario,
                Solvers::Scan(ctx),
                joint,
            )
        };
        if !symbolic {
            return search(&mut self.context, None);
        }
        self.catalog.prepend_with_symbolic(
            clause,
            anchor,
            budget,
            ResidentView { paths: &self.paths, facts: &self.facts, clauses: &self.clauses, decode_env: None },
            self.shared,
            self.target,
            self.isa,
            self.directory,
            self.scenario,
            Solvers::Scan(&mut self.context),
        )
    }

    /// 模式 B 固定锚点路径、编码和入口位置，重新求解寄存器、内存和标签。
    /// 只有调用本入口才会联合求解，预算仍按前导路径计数。
    pub fn prepend_symbolic(
        &mut self,
        clause: &str,
        anchor: &Sample,
        budget: Option<usize>,
    ) -> BackwardChainOutcome<ChainProof> {
        self.search_predecessors(clause, anchor, budget, true)
    }

    /// 按槽位检查路径重定位和所有编码相容子句的覆盖，包括零路径子句。
    pub fn bind_slot(&mut self, input: &Sample, pc: u64) -> Result<SlotOutcome, CertifyFatal> {
        if let Some(error) = &self.facts_error {
            return match CertifyOutcome::<()>::from_error(error.clone())? {
                CertifyOutcome::Unknown(reason) => Ok(SlotOutcome::Unknown(reason)),
                _ => unreachable!(),
            };
        }
        let Some((name, next)) = self.isa.chain_entry_registers() else {
            return Ok(SlotOutcome::Unknown(UnknownReason::Relocation));
        };
        if self.isa.chain_start_pc(input).is_none() {
            return Ok(SlotOutcome::Unsat);
        };
        let (_, width) = json_bits_u64(&input.pre_registers[name]).unwrap();
        let bytes = encoding_bytes_from_sample(input, self.isa).unwrap();
        let Some(end) = pc.checked_add(bytes.len() as u64) else {
            return Ok(SlotOutcome::Unsat);
        };
        if width < 64 && end >> width != 0 {
            return Ok(SlotOutcome::Unsat);
        }
        let mut step = installed_input(input, Some(self.isa));
        step.pre_registers.insert(name.into(), u64_to_json_bits(pc, width));
        step.pre_registers.insert(next.into(), u64_to_json_bits(end, width));
        let view = ResidentView { paths: &self.paths, facts: &self.facts, clauses: &self.clauses, decode_env: None };
        let result = match classify_step(
            &step,
            Classification::Certified,
            view,
            Solvers::Scan(&mut self.context),
            self.shared,
            self.target,
            Some(self.isa),
            None,
        ) {
            Ok(r) => r,
            Err(e) => CertifyOutcome::from_error(e)?,
        };
        Ok(match result {
            CertifyOutcome::Accepted((_, row, _)) => SlotOutcome::Sat(row),
            CertifyOutcome::Rejected(JudgeReject::NoMatch) => SlotOutcome::Unsat,
            CertifyOutcome::Rejected(_) => SlotOutcome::Unknown(UnknownReason::StateConflict),
            CertifyOutcome::Unknown(r) => SlotOutcome::Unknown(r),
        })
    }
}

/// 链式序列合成统计（写入 `log::SYM_EXEC`、`timing.json` 与 `campaign-stop.json`）。
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct ChainMetrics {
    pub attempts: usize,
    pub synthesized: usize,
    pub length_hist: BTreeMap<usize, usize>,
    pub raw_dep_hits: usize,
    pub stl_forward_hits: usize,
    pub sts_coalesce_hits: usize,
    pub trap_terminations: usize,
    pub redirect_terminations: usize,
    pub parent_ineligible_skips: usize,
    pub step_timeout_skips: usize,
    pub step_unsat_truncations: usize,
    pub step_unknown_truncations: usize,
    pub addr_conflict_rejects: usize,
    pub prepend_concrete_attempts: usize,
    pub prepend_symbolic_attempts: usize,
}

impl ChainMetrics {
    pub fn merge(&mut self, other: &Self) {
        self.attempts += other.attempts;
        self.synthesized += other.synthesized;
        for (&len, &count) in &other.length_hist {
            *self.length_hist.entry(len).or_default() += count;
        }
        self.raw_dep_hits += other.raw_dep_hits;
        self.stl_forward_hits += other.stl_forward_hits;
        self.sts_coalesce_hits += other.sts_coalesce_hits;
        self.trap_terminations += other.trap_terminations;
        self.redirect_terminations += other.redirect_terminations;
        self.parent_ineligible_skips += other.parent_ineligible_skips;
        self.step_timeout_skips += other.step_timeout_skips;
        self.step_unsat_truncations += other.step_unsat_truncations;
        self.step_unknown_truncations += other.step_unknown_truncations;
        self.addr_conflict_rejects += other.addr_conflict_rejects;
        self.prepend_concrete_attempts += other.prepend_concrete_attempts;
        self.prepend_symbolic_attempts += other.prepend_symbolic_attempts;
    }
}

/// 倒接执行与回退策略：先尝试快速具体态倒接，在 `ProvenUnsat` 或 `BudgetExhausted` 时回退到
/// 联合符号倒接（模式 B），并分别精确记账 `prepend_concrete_attempts` / `prepend_symbolic_attempts`。
pub(in crate::isarch::fuzz) fn try_prepend_with_fallback<C, T>(
    ctx: &mut C,
    metrics: &mut ChainMetrics,
    concrete: impl FnOnce(&mut C) -> BackwardChainOutcome<T>,
    symbolic: impl FnOnce(&mut C) -> BackwardChainOutcome<T>,
) -> (BackwardChainOutcome<T>, bool) {
    metrics.prepend_concrete_attempts += 1;
    match concrete(ctx) {
        BackwardChainOutcome::ProvenUnsat | BackwardChainOutcome::BudgetExhausted { .. } => {
            metrics.prepend_symbolic_attempts += 1;
            (symbolic(ctx), true)
        }
        other => (other, false),
    }
}

pub(in crate::isarch::fuzz) use crate::isarch::fuzz::thread_cpu_time;

/// 前后多指令堆叠共用同一套对称机制（簇策略 + 线程 CPU 限时降级到 Fast/Medium），
/// 方向上偏向触发前缀问题（70% 前缀 / 30% 后缀）。
pub(in crate::isarch::fuzz) const DEFAULT_PREFIX_CHAIN_PERCENT: u64 = 70;

pub(in crate::isarch::fuzz) fn choose_chain_is_prepend(
    rng_u64: u64,
    has_leading_clauses: bool,
    prepend_percent: u64,
) -> bool {
    has_leading_clauses && (rng_u64 % 100) < prepend_percent.min(100)
}

/// 基于当前 campaign 实测的前向链/倒接成功与尝试计数自适应调整前缀链占比（100% 模型无关）：
/// - `base_percent == 0` / `>= 100` 严格尊重显式开关；
/// - 累计尝试不足 8 次（冷启动）时维持 `base_percent` 初始先验；
/// - 样本充足后按 Laplace 平滑成功率与先验加权计算份额，并钳制在 `[5, 95]` 防止任一方向完全饿死。
pub(in crate::isarch::fuzz) fn adaptive_prefix_chain_percent(
    base_percent: u64,
    prepend_attempts: usize,
    prepend_successes: usize,
    forward_attempts: usize,
    forward_successes: usize,
) -> u64 {
    if base_percent == 0 {
        return 0;
    }
    if base_percent >= 100 {
        return 100;
    }
    if prepend_attempts.saturating_add(forward_attempts) < 8 {
        return base_percent;
    }
    let p_pre = (prepend_successes as f64 + 1.0) / (prepend_attempts as f64 + 2.0);
    let p_fwd = (forward_successes as f64 + 1.0) / (forward_attempts as f64 + 2.0);
    let prior_pre = base_percent as f64 / 100.0;
    let prior_fwd = 1.0 - prior_pre;
    let w_pre = prior_pre * p_pre;
    let w_fwd = prior_fwd * p_fwd;
    let pct = (100.0 * w_pre / (w_pre + w_fwd)).round() as u64;
    pct.clamp(5, 95)
}

/// 当倒接候选因线程实际 CPU 时间耗尽返回 `Unknown`，或明确返回 `BudgetExhausted` 时，
/// 后续重试降级为仅尝试 Fast/Medium 子句（`clause_cost_tier <= 1`）。
/// 若 `budget_cpu` 为 `None`（TOML 配置 `chain_fast_fallback_cpu_ms = 0`），则禁用自动降级。
pub(in crate::isarch::fuzz) fn should_downgrade_prepend_to_fast<T>(
    outcome: &BackwardChainOutcome<T>,
    elapsed_cpu: Duration,
    budget_cpu: Option<Duration>,
) -> bool {
    let Some(budget) = budget_cpu else {
        return false;
    };
    match outcome {
        BackwardChainOutcome::BudgetExhausted { .. } => true,
        BackwardChainOutcome::Unknown(_) => elapsed_cpu >= budget,
        _ => false,
    }
}

/// 计算前向链初始墙钟上限：至少为 `2 * smt_timeout`；启用线程 CPU 降级预算时，
/// 在 `cpu_budget` 之上预留一个 `smt_timeout` 余量（上限 `5 * smt_timeout`），
/// 避免单线程 `accumulated_cpu <= total_wall` 导致 `chain_wall == cpu_budget` 时降级不可达，
/// 同时保持 `smt_timeout == Duration::ZERO` 时严格返回 `Duration::ZERO`。
pub(in crate::isarch::fuzz) fn forward_chain_wall_budget(
    smt_timeout: Duration,
    fallback_cpu: Option<Duration>,
) -> Duration {
    let base_wall = smt_timeout.saturating_mul(2);
    match fallback_cpu {
        Some(cpu_budget) => base_wall.max(cpu_budget.saturating_add(smt_timeout).min(smt_timeout.saturating_mul(5))),
        None => base_wall,
    }
}

/// 前向链单候选路径求解预算：取 `smt_timeout / 3`（下限 5s，上限 `smt_timeout`），
/// 对称于倒接具体态预算切分，避免单个难候选独占整链预算（60s 下单候选上限 20s，
/// 10s 下保底 5s，小超时 `<= 5s` 原样返回）。
pub(in crate::isarch::fuzz) fn forward_step_candidate_timeout(smt_timeout: Duration) -> Duration {
    (smt_timeout / 3).max(Duration::from_secs(5)).min(smt_timeout)
}

/// 前向链单次候选调用的实际预算：取整链剩余时间 `remaining` 与单候选上限的较小值。
pub(in crate::isarch::fuzz) fn forward_step_budget(remaining: Duration, smt_timeout: Duration) -> Duration {
    remaining.min(forward_step_candidate_timeout(smt_timeout))
}

/// 前向链超时降级状态机：仅在首次达到累计线程 CPU 预算时置 `fast_only = true` 并授予一次 `smt_timeout` 宽限窗口。
pub(in crate::isarch::fuzz) fn maybe_downgrade_forward_to_fast(
    fast_only: &mut bool,
    accumulated_cpu: Duration,
    fallback_cpu: Option<Duration>,
    chain_deadline: &mut Instant,
    now: Instant,
    smt_timeout: Duration,
) -> bool {
    if !*fast_only && fallback_cpu.is_some_and(|budget| accumulated_cpu >= budget) {
        *fast_only = true;
        *chain_deadline = (*chain_deadline).max(now + smt_timeout);
        true
    } else {
        false
    }
}

pub(in crate::isarch::fuzz) struct PrependLoopResult<T> {
    pub accepted: Option<(T, bool, bool)>,
    pub saw_unknown: bool,
    pub cancelled: bool,
}

/// 在排好序的前缀倒接候选队列上执行最多 `max_attempts` 次实际求解尝试：
/// - 每次先试具体态，在 `ProvenUnsat` 或 `BudgetExhausted` 时回退到符号联合倒接；
/// - 若某候选具体态倒接直接返回 `Unknown` 且本步墙钟耗时已占满 `concrete_timeout`，立即止损返回；
/// - 跨候选累计当前线程真实 CPU 时间，仅在 `Unknown` 且累计 CPU 达到独立预算（或显式 `BudgetExhausted`
///   且未禁用降级）时置 `fast_only = true`；
/// - 降级后跳过 `clause_cost_tier > 1` 的慢子句且不消耗求解配额，确保能扫描到队列中的 Fast/Medium 子句；
/// - 一旦某个候选被 `try_accept` 接受，即使此前曾遇到 `Unknown`，也会返回 `accepted: Some(...)` 且清零 `saw_unknown`。
#[allow(clippy::too_many_arguments)]
pub(in crate::isarch::fuzz) fn execute_prepend_attempts<'a, C, P, T>(
    ranked_clauses: &[&'a str],
    max_attempts: usize,
    fallback_cpu: Option<Duration>,
    concrete_timeout: Duration,
    ctx: &mut C,
    metrics: &mut ChainMetrics,
    mut cost_tier: impl FnMut(&str) -> u8,
    mut measure_cpu: impl FnMut() -> Option<Duration>,
    mut measure_wall: impl FnMut() -> Duration,
    mut try_concrete: impl FnMut(&str, &mut C) -> BackwardChainOutcome<P>,
    mut try_symbolic: impl FnMut(&str, &mut C) -> BackwardChainOutcome<P>,
    mut try_accept: impl FnMut(P) -> Option<T>,
    is_stopping: impl Fn() -> bool,
) -> PrependLoopResult<T> {
    let mut attempts = 0usize;
    let mut fast_only = false;
    let mut accumulated_cpu = Duration::ZERO;
    let mut saw_unknown = false;
    for &clause in ranked_clauses {
        if attempts >= max_attempts {
            break;
        }
        if fast_only && cost_tier(clause) > 1 {
            continue;
        }
        attempts += 1;
        metrics.attempts += 1;
        let wall_start = measure_wall();
        let cpu_start = measure_cpu();
        let (outcome, used_symbolic) =
            try_prepend_with_fallback(ctx, metrics, |c| try_concrete(clause, c), |c| try_symbolic(clause, c));
        let step_wall = measure_wall().saturating_sub(wall_start);
        let step_cpu = cpu_start.zip(measure_cpu()).map_or(Duration::ZERO, |(start, end)| end.saturating_sub(start));
        accumulated_cpu = accumulated_cpu.saturating_add(step_cpu);
        if !used_symbolic
            && matches!(outcome, BackwardChainOutcome::Unknown(_))
            && !concrete_timeout.is_zero()
            && step_wall >= concrete_timeout
        {
            saw_unknown = true;
            break;
        }
        if should_downgrade_prepend_to_fast(&outcome, accumulated_cpu, fallback_cpu) {
            saw_unknown = true;
            fast_only = true;
            continue;
        }
        match outcome {
            BackwardChainOutcome::Sat(proof) => {
                if let Some(item) = try_accept(proof) {
                    return PrependLoopResult {
                        accepted: Some((item, used_symbolic, fast_only)),
                        saw_unknown: false,
                        cancelled: false,
                    };
                }
            }
            BackwardChainOutcome::Unknown(_) | BackwardChainOutcome::BudgetExhausted { .. } => {
                saw_unknown = true;
            }
            BackwardChainOutcome::CancelledOrError(CertifyFatal::Stopped) => {
                if is_stopping() {
                    return PrependLoopResult { accepted: None, saw_unknown, cancelled: true };
                }
                saw_unknown = true;
                break;
            }
            BackwardChainOutcome::CancelledOrError(error) => panic!("倒接求解失败 {error:?}"),
            BackwardChainOutcome::ProvenUnsat => {}
        }
    }
    PrependLoopResult { accepted: None, saw_unknown, cancelled: false }
}

/// 路径参与前向链式推进的静态摘要（完全模型无关）。
#[derive(Clone, Debug)]
pub(super) struct ChainStepProfile {
    pub pc_independent: bool,
    pub has_mem_read: bool,
    pub has_mem_write: bool,
}

impl ChainStepProfile {
    pub(super) fn new<B: BV>(resident: &ResidentPath<B>, shared: &SharedState<B>, isa: &dyn Isa) -> Self {
        let path = &resident.path;
        let pc_independent = resident.pc_independent(shared, isa);
        let has_mem_read = path.memory.iter().enumerate().any(|(idx, ev)| {
            matches!(ev, Event::ReadMem { .. }) && path.memory_guards.get(&idx) != Some(&Exp::Bool(false))
        });
        let has_mem_write = path.memory.iter().enumerate().any(|(idx, ev)| {
            matches!(ev, Event::WriteMem { .. }) && path.memory_guards.get(&idx) != Some(&Exp::Bool(false))
        });
        Self { pc_independent, has_mem_read, has_mem_write }
    }
}

fn json_value_same_shape(a: &Value, b: &Value) -> bool {
    let (Some(oa), Some(ob)) = (a.as_object(), b.as_object()) else {
        return false;
    };
    if oa.len() != ob.len() {
        return false;
    }
    if let (Some(ba), Some(bb)) = (oa.get("bits").and_then(Value::as_str), ob.get("bits").and_then(Value::as_str)) {
        return ba.len() == bb.len() && ba.bytes().all(|c| c == b'0' || c == b'1');
    }
    if let (Some(sa), Some(sb)) =
        (oa.get("struct").and_then(Value::as_object), ob.get("struct").and_then(Value::as_object))
    {
        return sa.len() == sb.len()
            && sa.iter().all(|(k, va)| sb.get(k).is_some_and(|vb| json_value_same_shape(va, vb)));
    }
    for key in ["vector", "list"] {
        if let (Some(va), Some(vb)) = (oa.get(key).and_then(Value::as_array), ob.get(key).and_then(Value::as_array)) {
            return va.len() == vb.len() && va.iter().zip(vb).all(|(x, y)| json_value_same_shape(x, y));
        }
    }
    if oa.get("ctor").is_some() && ob.get("ctor").is_some() {
        return oa.get("ctor").and_then(Value::as_str).is_some()
            && oa.get("value").is_some()
            && ob.get("value").is_some();
    }
    for key in ["unit", "bool", "i64", "i128", "string", "enum"] {
        if oa.contains_key(key) && ob.contains_key(key) {
            return true;
        }
    }
    false
}

pub(super) fn json_bits_u64(val: &Value) -> Option<(u64, u32)> {
    let s = val.get("bits")?.as_str()?;
    let w = u32::try_from(s.len()).ok()?;
    if w == 0 || w > 64 || !s.bytes().all(|b| b == b'0' || b == b'1') {
        return None;
    }
    let v = u64::from_str_radix(s, 2).ok()?;
    Some((v, w))
}

pub(super) fn u64_to_json_bits(val: u64, width: u32) -> Value {
    assert!(width > 0 && width <= 64);
    let mask = if width == 64 { u64::MAX } else { (1u64 << width) - 1 };
    let masked = val & mask;
    json!({"bits": format!("{masked:0width$b}", width = width as usize)})
}

fn result_is_retire(result: &Value, isa: &dyn Isa) -> bool {
    if let Some(ctor) = result.get("ctor").and_then(Value::as_str) {
        isa.outcome_ctor_can_retire(ctor)
    } else {
        result.get("unit") == Some(&Value::Bool(true)) || result.get("bool") == Some(&Value::Bool(true))
    }
}

fn encoding_bytes_from_sample(sample: &Sample, isa: &dyn Isa) -> Option<Vec<u8>> {
    let (word, width) = json_bits_u64(sample.pre_registers.get("$encoding")?)?;
    isa.encoding_word_to_le_bytes(word, width)
}

#[derive(Clone, Copy, Debug)]
enum PcMode {
    Exact,
    Translate { width: u32, step_pc: u64, step_next: u64 },
    Incompatible,
}

fn resolve_pc_mode<B: BV>(
    path: &SamplePath<B>,
    pc_name: &str,
    next_name: &str,
    step_pc: u64,
    insn_len: u64,
    pc_width: u32,
    pc_independent: bool,
) -> PcMode {
    let Some(step_next) = step_pc.checked_add(insn_len) else { return PcMode::Incompatible };
    if pc_width < 64 && (step_pc >> pc_width != 0 || step_next >> pc_width != 0) {
        return PcMode::Incompatible;
    }
    match (path.pre.get(pc_name), path.pre.get(next_name)) {
        (Some(Val::Bits(old_pc)), Some(Val::Bits(old_next))) => {
            if old_pc.len() != old_next.len() || old_pc.len() != pc_width {
                return PcMode::Incompatible;
            }
            let old_pc_u64 = old_pc.lower_u64();
            let old_next_u64 = old_next.lower_u64();
            if old_next_u64.checked_sub(old_pc_u64) != Some(insn_len) {
                return PcMode::Incompatible;
            }
            if old_pc_u64 == step_pc {
                PcMode::Exact
            } else if pc_independent {
                PcMode::Translate { width: pc_width, step_pc, step_next }
            } else {
                PcMode::Incompatible
            }
        }
        (Some(_), Some(_)) => PcMode::Exact,
        _ => PcMode::Incompatible,
    }
}

fn apply_pc_translation(sample: &mut Sample, pc_name: &str, next_name: &str, mode: PcMode) {
    if let PcMode::Translate { width, step_pc, step_next } = mode {
        let pc_val = u64_to_json_bits(step_pc, width);
        let next_val = u64_to_json_bits(step_next, width);
        sample.pre_registers.insert(pc_name.to_owned(), pc_val.clone());
        sample.pre_registers.insert(next_name.to_owned(), next_val.clone());
        sample.post_registers.insert(pc_name.to_owned(), pc_val);
        sample.post_registers.insert(next_name.to_owned(), next_val);
    }
}

fn sample_step_sequential_next(
    sample: &Sample,
    next_name: &str,
    step_pc: u64,
    insn_len: u64,
    pc_width: u32,
    isa: &dyn Isa,
) -> Option<u64> {
    if sample.terminal != Terminal::Normal
        || !result_is_retire(&sample.result, isa)
        || sample.checks.nondeterministic_registers.contains(next_name)
    {
        return None;
    }
    let (post_next, w) = json_bits_u64(sample.post_registers.get(next_name)?)?;
    if w != pc_width {
        return None;
    }
    let expected = step_pc.checked_add(insn_len)?;
    (post_next == expected).then_some(expected)
}

#[derive(Clone, Debug)]
struct ChainState {
    initial_regs: BTreeMap<String, Value>,
    initial_mem: BTreeMap<u64, Option<u8>>,
    current_regs: BTreeMap<String, Value>,
    current_mem: BTreeMap<u64, u8>,
    initial_tags: BTreeMap<u64, bool>,
    current_tags: BTreeMap<u64, bool>,
    written_addrs: BTreeSet<u64>,
    step_writes: Vec<BTreeMap<u64, u8>>,
    written_registers: BTreeSet<String>,
    nondeterministic_registers: BTreeSet<String>,
    start_pc: u64,
    pc_width: u32,
    current_pc: u64,
    suffix: Vec<Vec<u8>>,
    terminal: Terminal,
    result: Value,
    ret_val: String,
    last_written_regs: Vec<(RegBank, String)>,
    recent_written_addrs: Vec<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MergeReject {
    AddrConflict,
    StateConflict,
}

fn is_untraced_register<B: BV>(shared: &SharedState<B>, name: &str) -> bool {
    shared.symtab.get(&zencode::encode(name)).is_some_and(|n| shared.untraced_registers.contains(&n))
}

pub(in crate::isarch::fuzz) const MAX_CHAIN_LEN: usize = 6;

/// 共享的链式样本规格前置条件：无透明前导，且总长严格小于 `max_chain_len`；
/// `require_incremental_grow` 为真时，已成链样本还必须通过整链认证并具有正向信用。
fn chain_spec_allows_growth(
    sample: &Sample,
    max_chain_len: usize,
    require_incremental_grow: bool,
    allow_incremental_grow: bool,
    credit: usize,
) -> bool {
    let limit = max_chain_len.min(MAX_CHAIN_LEN);
    limit > 1
        && sample.shadow.as_ref().is_none_or(|spec| {
            spec.prelude.is_empty()
                && spec.chain_len() < limit
                && (!require_incremental_grow
                    || !spec.is_chained()
                    || (spec.chain_is_certified() && allow_incremental_grow && credit > 0))
        })
}

/// 判断样本是否可作为倒接（`prepend`）的锚点（允许末步为异常/trap，仅需合法起始 PC 与规格约束）。
pub(in crate::isarch::fuzz) fn can_prepend_anchor(
    anchor: &Sample,
    max_chain_len: usize,
    require_certified_credit: bool,
    credit: usize,
    isa: &dyn Isa,
) -> bool {
    chain_spec_allows_growth(anchor, max_chain_len, require_certified_credit, true, credit)
        && isa.chain_start_pc(anchor).is_some()
        && encoding_bytes_from_sample(anchor, isa).is_some()
}

/// 判断样本是否可作为前向链式追加（`synthesize_chained_sequence`）的父本（复用 `ChainState::from_parent`）。
pub(in crate::isarch::fuzz) fn can_extend_chain(
    parent: &Sample,
    max_chain_len: usize,
    allow_incremental_grow: bool,
    credit: usize,
    isa: &dyn Isa,
) -> bool {
    if !chain_spec_allows_growth(parent, max_chain_len, true, allow_incremental_grow, credit) {
        return false;
    }
    let Some((pc_name, next_name)) = isa.chain_entry_registers() else {
        return false;
    };
    ChainState::from_parent(parent, pc_name, next_name, isa).is_some()
}

impl ChainState {
    fn from_parent(parent: &Sample, pc_name: &str, next_name: &str, isa: &dyn Isa) -> Option<Self> {
        let start_pc = isa.chain_start_pc(parent)?;
        let (pre_pc, pc_width) = json_bits_u64(parent.pre_registers.get(pc_name)?)?;
        if pre_pc != start_pc {
            return None;
        }
        let main_bytes = encoding_bytes_from_sample(parent, isa)?;
        let existing_suffix = parent.shadow.as_ref().map(|s| s.chained_suffix.clone()).unwrap_or_default();
        let existing_len: u64 = main_bytes.len() as u64 + existing_suffix.iter().map(|b| b.len() as u64).sum::<u64>();
        // 只有当前末态顺序退休（未 trap、未跳转）时才允许继续前向追加指令。
        let current_pc = sample_step_sequential_next(parent, next_name, start_pc, existing_len, pc_width, isa)?;

        let mut initial_mem = BTreeMap::new();
        let mut current_mem = BTreeMap::new();
        for cell in &parent.pre_memory {
            initial_mem.insert(cell.address, cell.value);
            if let Some(b) = cell.value {
                current_mem.insert(cell.address, b);
            }
        }
        for cell in &parent.post_memory {
            let b = cell.value?;
            initial_mem.entry(cell.address).or_insert(None);
            current_mem.insert(cell.address, b);
        }
        let written_addrs = parent.checks.written_memory.clone();
        let recent_written_addrs: Vec<u64> = written_addrs.iter().copied().collect();
        let last_written_regs: Vec<(RegBank, String)> = parent
            .checks
            .written_registers
            .iter()
            .filter_map(|r| {
                (!isa.is_zero_register(r))
                    .then(|| isa.classify_register(r).map(|(bank, _)| (bank, r.clone())))
                    .flatten()
            })
            .collect();

        Some(Self {
            initial_regs: parent.pre_registers.clone(),
            initial_tags: parent.pre_tags.clone(),
            current_tags: parent.pre_tags.iter().chain(&parent.post_tags).map(|(&a, &v)| (a, v)).collect(),
            initial_mem,
            current_regs: parent
                .pre_registers
                .iter()
                .chain(parent.post_registers.iter().filter(|(name, _)| {
                    (parent.checks.written_registers.contains(*name)
                        || name.as_str() == pc_name
                        || name.as_str() == next_name)
                        && !matches!(name.as_str(), "$encoding" | "$instruction")
                }))
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect(),
            current_mem,
            step_writes: if existing_suffix.is_empty() {
                vec![parent.committed_bytes()]
            } else {
                parent.shadow.as_ref().unwrap().step_writes.clone()
            },
            written_addrs,
            written_registers: parent.checks.written_registers.clone(),
            nondeterministic_registers: parent.checks.nondeterministic_registers.clone(),
            start_pc,
            pc_width,
            current_pc,
            suffix: existing_suffix,
            terminal: parent.terminal.clone(),
            result: parent.result.clone(),
            ret_val: parent.ret_val.clone(),
            last_written_regs,
            recent_written_addrs,
        })
    }

    /// 从随机抽中的已写字节地址 `byte_addr` 向两侧扫描 `written_addrs`，
    /// 求出极大连续已写区间 `(span_lo, m)`（`m = span_hi - span_lo >= 1`，零 ISA 假设）。
    pub(super) fn contiguous_written_span(&self, byte_addr: u64) -> (u64, u64) {
        let mut lo = byte_addr;
        for &addr in self.written_addrs.range(..byte_addr).rev() {
            if lo.checked_sub(1) == Some(addr) {
                lo = addr;
            } else {
                break;
            }
        }
        let mut hi = byte_addr;
        if let Some(start) = byte_addr.checked_add(1) {
            for &addr in self.written_addrs.range(start..) {
                if hi.checked_add(1) == Some(addr) {
                    hi = addr;
                } else {
                    break;
                }
            }
        }
        (lo, (hi - lo).saturating_add(1))
    }

    /// 将一步物化后的 `step_sample` 合并到链式状态中。
    /// 先完成全部前置校验再写入状态，失败时绝不破坏原状态。
    #[allow(clippy::too_many_arguments)]
    fn try_merge_step<B: BV>(
        &mut self,
        base_sample: &Sample,
        step_sample: &Sample,
        step_bytes: Vec<u8>,
        pc_name: &str,
        next_name: &str,
        shared: &SharedState<B>,
        isa: &dyn Isa,
    ) -> Result<(), MergeReject> {
        let Some(new_payload_end) = self.current_pc.checked_add(step_bytes.len() as u64) else {
            return Err(MergeReject::AddrConflict);
        };
        // 既有内存地址不能被新追加的指令字节覆盖。
        if self
            .initial_mem
            .keys()
            .any(|&a| !isa.chain_memory_addr_allowed(base_sample, a, self.start_pc, new_payload_end))
        {
            return Err(MergeReject::AddrConflict);
        }
        for cell in step_sample.pre_memory.iter().chain(&step_sample.post_memory) {
            if !isa.chain_memory_addr_allowed(base_sample, cell.address, self.start_pc, new_payload_end) {
                return Err(MergeReject::AddrConflict);
            }
        }
        if step_sample.post_memory.iter().any(|cell| cell.value.is_none()) {
            return Err(MergeReject::StateConflict);
        }
        // 校验本步读到的字节与 current_mem 严格一致。
        for cell in &step_sample.pre_memory {
            if let Some(read_byte) = cell.value {
                if let Some(&expected) = self.current_mem.get(&cell.address) {
                    if read_byte != expected {
                        return Err(MergeReject::StateConflict);
                    }
                }
            }
        }
        // 禁读由驻留事件验证。校验前态寄存器与 current_regs 严格一致。
        for (name, val) in &step_sample.pre_registers {
            if matches!(name.as_str(), "$instruction" | "$encoding")
                || name == pc_name
                || name == next_name
                || self.nondeterministic_registers.contains(name)
                || is_untraced_register(shared, name)
            {
                continue;
            }
            if let Some(cur) = self.current_regs.get(name) {
                if cur != val {
                    return Err(MergeReject::StateConflict);
                }
            }
        }

        for (&a, &v) in &step_sample.pre_tags {
            if self.current_tags.get(&a).is_some_and(|&old| old != v) {
                return Err(MergeReject::StateConflict);
            }
        }
        for (&a, &v) in &step_sample.pre_tags {
            if !self.current_tags.contains_key(&a) {
                self.initial_tags.insert(a, v);
            }
        }
        self.current_tags.extend(&step_sample.post_tags);
        // 合并内存：未写过的新读地址回填到 initial_mem，写地址更新 current_mem 与 written_addrs。
        for cell in &step_sample.pre_memory {
            if let Some(read_byte) = cell.value {
                if !self.current_mem.contains_key(&cell.address) {
                    self.initial_mem.insert(cell.address, Some(read_byte));
                    self.current_mem.insert(cell.address, read_byte);
                }
            } else {
                self.initial_mem.entry(cell.address).or_insert(None);
            }
        }
        let mut new_written_addrs = Vec::new();
        for cell in &step_sample.post_memory {
            let post_byte = cell.value.expect("前置校验已确保 post_memory 字节非空");
            self.initial_mem.entry(cell.address).or_insert(None);
            self.current_mem.insert(cell.address, post_byte);
            if step_sample.checks.written_memory.contains(&cell.address) {
                self.written_addrs.insert(cell.address);
                new_written_addrs.push(cell.address);
            }
        }
        if !new_written_addrs.is_empty() {
            // 将最新写入地址置于队首，便于下一步优先引导 Store-to-Load / Store-to-Store。
            new_written_addrs.extend(self.recent_written_addrs.iter().copied());
            new_written_addrs.truncate(16);
            self.recent_written_addrs = new_written_addrs;
        }

        // 合并寄存器：前态缺失但被本步读取的寄存器回填到 initial_regs；post 更新 current_regs。
        for (name, val) in &step_sample.pre_registers {
            if matches!(name.as_str(), "$instruction" | "$encoding") || name == pc_name || name == next_name {
                continue;
            }
            if !self.current_regs.contains_key(name) {
                self.initial_regs.entry(name.clone()).or_insert_with(|| val.clone());
                self.current_regs.insert(name.clone(), val.clone());
            }
        }
        for (name, val) in &step_sample.post_registers {
            if (name != pc_name && name != next_name && !step_sample.checks.written_registers.contains(name))
                || matches!(name.as_str(), "$instruction" | "$encoding")
            {
                continue;
            }
            self.current_regs.insert(name.clone(), val.clone());
        }
        for name in &step_sample.checks.written_registers {
            if !step_sample.checks.nondeterministic_registers.contains(name) {
                self.nondeterministic_registers.remove(name);
            }
        }
        self.written_registers.extend(step_sample.checks.written_registers.iter().cloned());
        self.nondeterministic_registers.extend(step_sample.checks.nondeterministic_registers.iter().cloned());

        let step_written_arch: Vec<(RegBank, String)> = step_sample
            .checks
            .written_registers
            .iter()
            .filter_map(|r| {
                (!isa.is_zero_register(r))
                    .then(|| isa.classify_register(r).map(|(bank, _)| (bank, r.clone())))
                    .flatten()
            })
            .collect();
        if !step_written_arch.is_empty() {
            self.last_written_regs = step_written_arch;
        }

        if !self.step_writes.is_empty() {
            self.step_writes.push(step_sample.committed_bytes());
        }
        self.suffix.push(step_bytes);
        self.terminal = step_sample.terminal.clone();
        self.result = step_sample.result.clone();
        self.ret_val = step_sample.ret_val.clone();
        Ok(())
    }

    fn finalize(self, base: &Sample, pc_name: &str, next_name: &str) -> Sample {
        let mut preserved_registers = BTreeSet::new();
        for (name, pre_val) in &self.initial_regs {
            if matches!(name.as_str(), "$instruction" | "$encoding")
                || name == pc_name
                || name == next_name
                || self.written_registers.contains(name)
                || self.nondeterministic_registers.contains(name)
            {
                continue;
            }
            if self.current_regs.get(name) == Some(pre_val) {
                preserved_registers.insert(name.clone());
            }
        }
        let pre_memory =
            self.initial_mem.iter().map(|(&address, &value)| MemoryCell { address, value, bytes: 1 }).collect();
        let post_memory = self
            .initial_mem
            .keys()
            .map(|&address| MemoryCell { address, value: self.current_mem.get(&address).copied(), bytes: 1 })
            .collect();
        Sample {
            terminal: self.terminal,
            schema_version: base.schema_version,
            sample_id: base.sample_id,
            mode: base.mode.clone(),
            path_signature: base.path_signature,
            clause_id: base.clause_id.clone(),
            class_id: base.class_id,
            truncated: false,
            pre_registers: self.initial_regs,
            post_registers: self.current_regs,
            checks: isla_lib::executor::samples::ExpectedStateChecks {
                written_registers: self.written_registers,
                preserved_registers,
                written_memory: self.written_addrs,
                nondeterministic_registers: self.nondeterministic_registers,
            },
            isa_state: base.isa_state.clone(),
            pre_tags: self.initial_tags,
            post_tags: self.current_tags,
            pre_memory,
            post_memory,
            result: self.result,
            ret_val: self.ret_val,
            shadow: None,
        }
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static TEST_STEP_BUDGETS: std::cell::RefCell<Vec<Duration>> = const { std::cell::RefCell::new(Vec::new()) };
    pub(super) static TEST_RECORDED_STEP_TIMEOUTS: std::cell::RefCell<Option<Vec<Duration>>> =
        const { std::cell::RefCell::new(None) };
    pub(super) static TEST_HINT_GROUP_BUDGETS: std::cell::RefCell<std::collections::VecDeque<Duration>> =
        const { std::cell::RefCell::new(std::collections::VecDeque::new()) };
}

/// 前置加权的子组超时预算：最后一组（无引导基础组）用尽剩余时间；
/// 前置高价值软引导组（如精确 STL/STS 同址）直接分配 `remaining / 2`，避免均分导致首组必超时。
pub(in crate::isarch::fuzz) fn hint_group_budget(remaining: Duration, remaining_groups: usize) -> Duration {
    if remaining_groups <= 1 {
        return remaining;
    }
    let half = remaining / 2;
    if half.is_zero() {
        remaining
    } else {
        half
    }
}

enum StepSolveOutcome {
    Solved { sample: Sample, bytes: Vec<u8>, raw_hit: bool, stl_hit: bool, sts_hit: bool },
    Unsat,
    Timeout,
    Cancelled,
    SolverError(String),
}

fn classify_step_exec_error(err: ExecError) -> StepSolveOutcome {
    match err {
        ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped) => StepSolveOutcome::Cancelled,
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
        ) => StepSolveOutcome::Timeout,
        e => StepSolveOutcome::SolverError(e.to_string()),
    }
}

/// 写后访存地址引导模式：基于极大连续已写区间 `[span_lo, span_lo + m)` 与候选访问长度 `n`，
/// 在真·区间重叠（`bvult(bvsub(bvadd(a, n - 1), span_lo), m + n - 1)`）、同 32B 真·零字节重叠
/// 与同 64B 真·零字节重叠间按 50% / 25% / 25% 均衡配比，天然覆盖精确同址、前向/反向部分重叠、
/// 子字前递、非对齐跨边界以及同缓存行真不重叠的相邻 LSU 窗口。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::isarch::fuzz) enum MemAddrHintMode {
    SpanOverlap,
    Same32BDisjoint,
    Same64BDisjoint,
}

impl MemAddrHintMode {
    pub(in crate::isarch::fuzz) fn pick(rng_u64: u64) -> Self {
        match rng_u64 % 4 {
            0 | 1 => Self::SpanOverlap,
            2 => Self::Same32BDisjoint,
            _ => Self::Same64BDisjoint,
        }
    }

    pub(in crate::isarch::fuzz) fn secondary(self) -> Self {
        match self {
            Self::SpanOverlap => Self::Same64BDisjoint,
            Self::Same32BDisjoint | Self::Same64BDisjoint => Self::SpanOverlap,
        }
    }

    pub(in crate::isarch::fuzz) fn constraint(
        self,
        addr_exp: &Exp<Sym>,
        span_lo: u64,
        span_len: u64,
        access_bytes: u32,
    ) -> Exp<Sym> {
        let n = u64::from(access_bytes);
        if n == 0 || span_len == 0 {
            return Exp::Bool(false);
        }
        let Some(window) = span_len.checked_add(n - 1) else {
            return match self {
                Self::SpanOverlap => Exp::Bool(true),
                Self::Same32BDisjoint | Self::Same64BDisjoint => Exp::Bool(false),
            };
        };
        let end_addr = Exp::Bvadd(Box::new(addr_exp.clone()), Box::new(Exp::Bits64(B64::new(n - 1, 64))));
        let diff = Exp::Bvsub(Box::new(end_addr), Box::new(Exp::Bits64(B64::new(span_lo, 64))));
        let window_bv = Exp::Bits64(B64::new(window, 64));
        match self {
            Self::SpanOverlap => Exp::Bvult(Box::new(diff), Box::new(window_bv)).eval(),
            Self::Same32BDisjoint => {
                let mask = Exp::Bits64(B64::new(!31u64, 64));
                let same_32b = Exp::Eq(
                    Box::new(Exp::Bvand(Box::new(addr_exp.clone()), Box::new(mask))),
                    Box::new(Exp::Bits64(B64::new(span_lo & !31, 64))),
                );
                let disjoint = Exp::Bvuge(Box::new(diff), Box::new(window_bv));
                Exp::And(Box::new(same_32b), Box::new(disjoint)).eval()
            }
            Self::Same64BDisjoint => {
                let mask = Exp::Bits64(B64::new(!63u64, 64));
                let same_64b = Exp::Eq(
                    Box::new(Exp::Bvand(Box::new(addr_exp.clone()), Box::new(mask))),
                    Box::new(Exp::Bits64(B64::new(span_lo & !63, 64))),
                );
                let disjoint = Exp::Bvuge(Box::new(diff), Box::new(window_bv));
                Exp::And(Box::new(same_64b), Box::new(disjoint)).eval()
            }
        }
    }
}

/// 前向链单步是否优先选择可退休候选：非末步 100% 优先 `can_retire`，末步 75% 优先、25% 不区分。
pub(in crate::isarch::fuzz) fn chain_step_prefer_retire(is_final_step: bool, rng_u64: u64) -> bool {
    !is_final_step || (rng_u64 % 4) != 0
}

/// 前向链候选统一排序键（100% 模型无关）：
/// 1. `retire_priority`：非末步 100% / 末步 75% 优先可退休候选；
/// 2. `mem_priority`：`prefer_mem_hazard` 时排在 `cluster_priority` 之前，确保 `STORE -> LOAD` 退休读不被异簇压到底；
/// 3. `cluster_priority` -> `raw_priority` -> `clause_used`。
#[allow(clippy::too_many_arguments)]
pub(in crate::isarch::fuzz) fn chain_candidate_sort_key(
    can_retire: bool,
    prefer_retire: bool,
    prefer_mem_hazard: bool,
    has_mem_read: bool,
    has_mem_write: bool,
    cluster_priority: u8,
    raw_priority: u8,
    clause_used: u8,
) -> (u8, u8, u8, u8, u8) {
    let retire_priority = if prefer_retire { u8::from(!can_retire) } else { 0u8 };
    let mem_priority = if prefer_mem_hazard {
        if has_mem_read && !has_mem_write {
            0u8
        } else if has_mem_write {
            1u8
        } else {
            2u8
        }
    } else {
        0u8
    };
    (retire_priority, mem_priority, cluster_priority, raw_priority, clause_used)
}

#[allow(clippy::too_many_arguments)]
fn solve_next_step<B: BV>(
    paths: &[ResidentPath<B>],
    path_index: usize,
    sig: &ClauseIoSignature,
    profiles: &[ChainStepProfile],
    target: &dyn Target<B>,
    state: &ChainState,
    base_sample: &Sample,
    pc_name: &str,
    next_name: &str,
    prefer_retire: bool,
    desired_raw_reg: Option<&str>,
    target_mem_addr: Option<(u64, u64, MemAddrHintMode)>,
    max_chain_bytes: u64,
    shared: &SharedState<B>,
    isa: &dyn Isa,
    mut solvers: Solvers<'_, '_, B>,
    step_timeout: Duration,
    chain_deadline: Instant,
) -> StepSolveOutcome {
    let resident = &paths[path_index];
    let profile = &profiles[path_index];

    let Some(enc_bits) = sig.encoding_bits else { return StepSolveOutcome::Unsat };
    if enc_bits % 8 != 0 {
        return StepSolveOutcome::Unsat;
    }
    let insn_len = u64::from(enc_bits / 8);
    let pc_mode = resolve_pc_mode(
        &resident.path,
        pc_name,
        next_name,
        state.current_pc,
        insn_len,
        state.pc_width,
        profile.pc_independent,
    );
    if matches!(pc_mode, PcMode::Incompatible) {
        return StepSolveOutcome::Unsat;
    }

    #[cfg(test)]
    TEST_RECORDED_STEP_TIMEOUTS.with_borrow_mut(|log| {
        if let Some(entries) = log.as_mut() {
            entries.push(step_timeout);
        }
    });
    #[cfg(test)]
    let step_timeout = TEST_STEP_BUDGETS.with_borrow_mut(Vec::pop).unwrap_or(step_timeout);
    let step_budget = chain_deadline.saturating_duration_since(Instant::now()).min(step_timeout);
    if step_budget.is_zero() {
        return StepSolveOutcome::Timeout;
    }
    let step_deadline = Instant::now() + step_budget;
    let outcome = isla_lib::smt::with_interruptible_query_until(step_deadline, || {
        solvers
            .with_checkpoint_solver(
                resident,
                |solver| {
                    let mut saw_interruption = false;
                    let outcome = (|| -> StepSolveOutcome {
                        let (conflict, partial) =
                            resident.register_access_conditions(shared, &state.nondeterministic_registers);
                        if conflict != Exp::Bool(false) {
                            solver.assert(Exp::Not(Box::new(conflict)));
                        }
                        // 1. 绑定入口 PC / nextPC（符号 PC 直接约束，常量 PC 在 pc_independent 下后置平移）。
                        if matches!(pc_mode, PcMode::Exact) {
                            let pc_val = u64_to_json_bits(state.current_pc, state.pc_width);
                            let next_val = u64_to_json_bits(state.current_pc + insn_len, state.pc_width);
                            for (name, val) in [(pc_name, &pc_val), (next_name, &next_val)] {
                                if let Some(reg_val) = resident.path.pre.get(name) {
                                    match equal(reg_val, val, shared, solver) {
                                        Ok(Exp::Bool(true)) => (),
                                        Ok(Exp::Bool(false)) => return StepSolveOutcome::Unsat,
                                        Ok(expr) => solver.assert(expr),
                                        Err(e) => return classify_step_exec_error(e),
                                    }
                                }
                            }
                        }

                        // 2. 绑定当前具体寄存器表 current_regs 到候选路径 pre。
                        for (name, reg_val) in &resident.path.pre {
                            if matches!(name.as_str(), "$instruction" | "$encoding")
                                || name == pc_name
                                || name == next_name
                                || state.nondeterministic_registers.contains(name)
                                || is_untraced_register(shared, name)
                            {
                                continue;
                            }
                            let Some(cur_val) = state.current_regs.get(name) else { continue };
                            if !super::super::corpus::value_shape(cur_val, Some(reg_val), shared) {
                                return StepSolveOutcome::Unsat;
                            }
                            match equal(reg_val, cur_val, shared, solver) {
                                Ok(Exp::Bool(true)) => (),
                                Ok(Exp::Bool(false)) => return StepSolveOutcome::Unsat,
                                Ok(expr) => solver.assert(expr),
                                Err(e) => return classify_step_exec_error(e),
                            }
                        }

                        // 3. 绑定已知内存快照 current_mem 到读事件（支持真实 Store-to-Load 前递）。
                        if let Err(error) =
                            resident.path.bind_step_memory(solver, &state.current_mem, &state.current_tags, None)
                        {
                            return classify_step_exec_error(error);
                        }

                        // 4. 约束活跃访存事件落在平台共同 RAM 内，且禁止覆盖保留区与整条链载荷代码区。
                        let mem_events = resident.path.active_memory_events();
                        let code_end = state.start_pc.saturating_add(max_chain_bytes);
                        let mut layout = isa.memory_layout_constraint().unwrap_or_default();
                        if state.start_pc < code_end {
                            layout.read_only_ranges.push((state.start_pc, code_end));
                        }
                        if !layout.allowed_ram_ranges.is_empty()
                            || !layout.read_only_ranges.is_empty()
                            || !layout.excluded_ranges.is_empty()
                        {
                            for (addr_exp, commit, count, is_write) in &mem_events {
                                solver.assert(crate::isarch::path_cache::memory_layout_assertions(
                                    addr_exp, commit, *count, *is_write, &layout,
                                ));
                            }
                        }

                        let mut prefix = state.clone().finalize(base_sample, pc_name, next_name);
                        prefix.shadow = Some(ShadowSpec {
                            chained_suffix: state.suffix.clone(),
                            step_writes: state.step_writes.clone(),
                            ..Default::default()
                        });
                        let replay = match target.bind_replay(
                            &[&resident.path],
                            crate::isarch::samples::ReplayContext { prefix: Some(&prefix), suffix: None },
                            shared,
                            solver,
                        ) {
                            Ok(plan) => plan,
                            Err(e) => return classify_step_exec_error(e),
                        };
                        let retire_hint = if prefer_retire {
                            match crate::isarch::samples::retirement(&resident.path.result, shared, isa, solver) {
                                Ok(Exp::Bool(_)) => None,
                                Ok(cond) => Some(cond),
                                Err(e) => return classify_step_exec_error(e),
                            }
                        } else {
                            None
                        };
                        let sparse_mem_prefs =
                            match crate::isarch::samples::sparse_memory_preferences(&[&resident.path], &replay, solver)
                            {
                                Ok(prefs) => prefs,
                                Err(e) => return classify_step_exec_error(e),
                            };
                        // 5. 软冒险引导：在子事务内尝试 RAW 寄存器绑定、访存前递/合并地址约束与软退休偏好，UNSAT 或单组超时均回滚继续下一组。
                        let mut try_solve_with_hints =
                            |extra: &[Exp<Sym>],
                             group_budget: Duration,
                             saw_interruption: &mut bool|
                             -> Result<Option<Sample>, StepSolveOutcome> {
                                if group_budget.is_zero() {
                                    return Err(StepSolveOutcome::Timeout);
                                }
                                let group_deadline = Instant::now() + group_budget;
                                let sub = solver.start_transaction();
                                for e in extra {
                                    solver.assert(e.clone());
                                }
                                let query = isla_lib::smt::with_interruptible_query_until(group_deadline, || {
                                    let idle = crate::isarch::target::idle_register_preference(
                                        target.symbolic_csrs(),
                                        &shared.symtab,
                                        solver,
                                        |name| resident.path.pre.get(name),
                                    );
                                    let sparse = crate::isarch::samples::check_sat_with_sparse_preference_checked(
                                        solver,
                                        &idle,
                                        &sparse_mem_prefs,
                                        Some(group_deadline),
                                    )?;
                                    if sparse.pref_interrupted {
                                        *saw_interruption = true;
                                    }
                                    if !sparse.sat {
                                        return Ok(Some(Err(())));
                                    }
                                    let mode = if resident.records.is_empty() { "fork" } else { "merge" };
                                    let mut model = Model::new(solver);
                                    let mut sample = resident.path.materialize(
                                        &mut model,
                                        shared,
                                        mode,
                                        resident.signature,
                                        None,
                                    )?;
                                    replay.concretize(&mut sample, &mut model)?;
                                    Ok(Some(Ok(sample)))
                                });
                                solver.rollback_transaction(sub);
                                match query {
                                    Ok(Some(Ok(sample))) => Ok(Some(sample)),
                                    Ok(Some(Err(()))) => Ok(None),
                                    Ok(None) => Err(StepSolveOutcome::Timeout),
                                    Err(e) => Err(classify_step_exec_error(e)),
                                }
                            };

                        let mut raw_exprs = Vec::new();
                        let mut raw_guided = false;
                        if let Some(reg) = desired_raw_reg {
                            if let Some(role) = sig.srcs.iter().find(|r| r.domain.contains_key(reg)) {
                                let bits = &role.domain[reg];
                                raw_exprs.push(Exp::Eq(
                                    Box::new(Exp::Var(role.sym)),
                                    Box::new(Exp::Bits64(B64::new(parse_msb_bits(bits), role.width))),
                                ));
                                raw_guided = true;
                            } else if sig.implicit_srcs.contains(reg) {
                                raw_guided = true;
                            }
                        }

                        // 优先尝试（最多 3 组）：
                        // - 有写内存前序时：首组按 primary_mode（真·区间重叠 / 同 32B 真不重叠 / 同 64B 真不重叠等权轮换）(+RAW+retire)
                        //   -> 次组按 secondary_mode (+RAW+retire) -> 无引导基础组；
                        // - 无写内存前序时：RAW (+retire) 或 retire -> 无引导基础组。
                        let mut candidate_attempts: Vec<(Vec<Exp<Sym>>, bool)> = Vec::new();
                        let mut added_mem_hints = false;
                        if let Some((span_lo, span_len, primary_mode)) = target_mem_addr {
                            let has_write = mem_events.iter().any(|(_, _, _, is_write)| *is_write);
                            let matched_events: Vec<_> = mem_events
                                .iter()
                                .filter(|(_, _, _, is_write)| if has_write { *is_write } else { !*is_write })
                                .collect();
                            if !matched_events.is_empty() {
                                for mode in [primary_mode, primary_mode.secondary()] {
                                    let Some(disj) = matched_events
                                        .iter()
                                        .filter(|(_, _, count, _)| *count > 0)
                                        .map(|(addr_exp, commit, count, _)| {
                                            Exp::And(
                                                Box::new(commit.clone()),
                                                Box::new(mode.constraint(addr_exp, span_lo, span_len, *count)),
                                            )
                                            .eval()
                                        })
                                        .reduce(|a, b| Exp::Or(Box::new(a), Box::new(b)))
                                        .map(Exp::eval)
                                    else {
                                        continue;
                                    };
                                    let mut attempt_hints = raw_exprs.clone();
                                    attempt_hints.push(disj);
                                    if let Some(retire) = &retire_hint {
                                        attempt_hints.push(retire.clone());
                                    }
                                    candidate_attempts.push((attempt_hints, raw_guided));
                                    added_mem_hints = true;
                                }
                            }
                        }
                        if !added_mem_hints {
                            if !raw_exprs.is_empty() {
                                let mut raw_attempt = raw_exprs;
                                if let Some(retire) = &retire_hint {
                                    raw_attempt.push(retire.clone());
                                }
                                candidate_attempts.push((raw_attempt, true));
                            } else if let Some(retire) = retire_hint {
                                candidate_attempts.push((vec![retire], false));
                            }
                        }
                        candidate_attempts.push((Vec::new(), false));

                        let total_groups = candidate_attempts.len();
                        for (group_idx, (hints, raw_hit)) in candidate_attempts.into_iter().enumerate() {
                            if isla_lib::executor::program_control::stopping() {
                                return StepSolveOutcome::Cancelled;
                            }
                            let remaining = step_deadline.saturating_duration_since(Instant::now());
                            if remaining.is_zero() {
                                return StepSolveOutcome::Timeout;
                            }
                            let remaining_groups = total_groups - group_idx;
                            let is_base_group = group_idx + 1 == total_groups;
                            let group_budget = {
                                let default_budget = hint_group_budget(remaining, remaining_groups);
                                #[cfg(test)]
                                {
                                    TEST_HINT_GROUP_BUDGETS.with_borrow_mut(|q| q.pop_front()).unwrap_or(default_budget)
                                }
                                #[cfg(not(test))]
                                default_budget
                            };
                            match try_solve_with_hints(&hints, group_budget, &mut saw_interruption) {
                                Ok(Some(sample)) => {
                                    let Some(bytes) = encoding_bytes_from_sample(&sample, isa) else { continue };
                                    if bytes.len() as u64 != insn_len
                                        || !isa.chain_encoding_allowed(base_sample, &bytes)
                                    {
                                        continue;
                                    }
                                    let mut sample = sample;
                                    for (name, fields) in &partial {
                                        if fields.values().any(|uncovered| *uncovered != Exp::Bool(false))
                                            && sample.checks.written_registers.contains(name)
                                        {
                                            sample.checks.nondeterministic_registers.insert(name.clone());
                                        }
                                    }
                                    apply_pc_translation(&mut sample, pc_name, next_name, pc_mode);
                                    let stl_hit = sample.pre_memory.iter().any(|cell| {
                                        cell.value.is_some() && state.written_addrs.contains(&cell.address)
                                    });
                                    let sts_hit = sample
                                        .checks
                                        .written_memory
                                        .iter()
                                        .any(|addr| state.written_addrs.contains(addr));
                                    return StepSolveOutcome::Solved { sample, bytes, raw_hit, stl_hit, sts_hit };
                                }
                                Ok(None) => continue,
                                // 软引导子组超时仅回滚并继续下一组；但标记中断以防污染缓存，无引导基础组超时或整场停止才退出。
                                Err(StepSolveOutcome::Timeout) if !is_base_group => {
                                    saw_interruption = true;
                                    continue;
                                }
                                Err(other) => return other,
                            }
                        }
                        StepSolveOutcome::Unsat
                    })();
                    let reusable = !saw_interruption
                        && !isla_lib::executor::program_control::stopping()
                        && matches!(outcome, StepSolveOutcome::Solved { .. } | StepSolveOutcome::Unsat);
                    // 此处只生成见证。完整路径池使用整链最终安装入口统一认证。
                    Ok((outcome, reusable))
                },
                |(_, reusable)| *reusable,
            )
            .map(|(outcome, _)| Some(outcome))
    });
    match outcome {
        Ok(Some(outcome)) => outcome,
        Ok(None) => StepSolveOutcome::Timeout,
        Err(e) => classify_step_exec_error(e),
    }
}

fn register_origins<B: BV>(value: &Val<B>, step: usize) -> BTreeMap<Vec<Name>, (usize, &Val<B>)> {
    crate::isarch::resident::register_fields(value).map(|(path, field)| (path, (step, field))).collect()
}

/// 独立重放认证整条前向链式序列 $S_0 \xrightarrow{I_1} S_1 \xrightarrow{I_2} \dots \xrightarrow{I_k} S_k$，
/// 同时返回后缀每条 payload 指令对应的 `DagClassKey` 供 DAG Coverage 点亮。
#[allow(clippy::too_many_arguments)]
pub(in crate::isarch::fuzz) fn prove_chain_with_steps_and_context<B: BV>(
    input: &Sample,
    external_corpus: bool,
    view: ResidentView<'_, B>,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    isa: &dyn Isa,
    replay: Option<&dyn Isa>,
    mut solvers: Solvers<'_, '_, B>,
) -> Result<CertifyOutcome<ChainProof>, ExecError> {
    use CertifyOutcome::*;
    let paths = view.paths;
    let Some(spec) = input
        .shadow
        .as_ref()
        .filter(|s| s.is_chained() && s.prelude.is_empty() && (1..=5).contains(&s.chained_suffix.len()))
    else {
        return Ok(Rejected(JudgeReject::NoMatch));
    };
    let Some((pc_name, next_name)) = isa.chain_entry_registers() else {
        return Ok(Rejected(JudgeReject::NoMatch));
    };
    if isa.chain_start_pc(input).is_none() {
        return Ok(Rejected(JudgeReject::NoMatch));
    };
    if !spec.chained_suffix.iter().all(|b| isa.chain_encoding_allowed(input, b)) {
        return Ok(Rejected(JudgeReject::NoMatch));
    }
    let mut installed = installed_input(input, Some(isa));
    installed.shadow = None;
    let (first, mut step1_judged, _) = match classify_step(
        &installed,
        Classification::Certified,
        view,
        solvers.reborrow(),
        shared,
        target,
        Some(isa),
        None,
    )? {
        Accepted(row) => row,
        Rejected(r) => return Ok(Rejected(r)),
        Unknown(r) => return Ok(Unknown(r)),
    };
    let mut steps = vec![step1_judged.sample.clone()];
    let mut base = step1_judged.sample.clone();
    base.class_id = input.class_id;
    for (name, value) in &input.pre_registers {
        base.pre_registers.entry(name.clone()).or_insert_with(|| value.clone());
    }
    base.pre_memory.clone_from(&input.pre_memory);
    for cell in &step1_judged.sample.pre_memory {
        if !base.pre_memory.iter().any(|other| other.address == cell.address) {
            base.pre_memory.push(cell.clone());
        }
    }
    base.pre_tags.extend(&input.pre_tags);
    let Some(mut state) = ChainState::from_parent(&base, pc_name, next_name, isa) else {
        return Ok(Rejected(JudgeReject::NoMatch));
    };
    let mut step_classes = Vec::new();
    let mut nondet_steps = vec![(first, installed.clone())];
    let mut nondet_origins = BTreeMap::new();
    if external_corpus {
        for name in &state.nondeterministic_registers {
            nondet_origins.insert(name.clone(), register_origins(&paths[first].path.post[name], 0));
        }
    }
    let mut memory: BTreeMap<_, _> =
        installed.pre_memory.iter().filter_map(|c| c.value.map(|b| (c.address, b))).collect();
    for (index, bytes) in spec.chained_suffix.iter().enumerate() {
        let Some(bits) = isa.encoding_le_bytes_to_bitstring(bytes) else {
            return Ok(Rejected(JudgeReject::NoMatch));
        };
        let Some(next) = state.current_pc.checked_add(bytes.len() as u64) else {
            return Ok(Unknown(UnknownReason::AddressConflict));
        };
        let mut step = installed.clone();
        step.pre_registers = state.current_regs.clone();
        step.pre_registers.remove("$instruction");
        step.pre_registers.insert("$encoding".into(), json!({"bits":bits}));
        step.pre_registers.insert(pc_name.into(), u64_to_json_bits(state.current_pc, state.pc_width));
        step.pre_registers.insert(next_name.into(), u64_to_json_bits(next, state.pc_width));
        memory.extend(&state.current_mem);
        step.pre_memory =
            memory.iter().map(|(&address, &b)| MemoryCell { address, bytes: 1, value: Some(b) }).collect();
        step.pre_tags = state.current_tags.clone();
        let (path_idx, row, preserved) = match classify_step(
            &step,
            Classification::Certified,
            view,
            solvers.reborrow(),
            shared,
            target,
            Some(isa),
            Some(&state.nondeterministic_registers),
        )? {
            Accepted(row) => row,
            Rejected(r) => return Ok(Rejected(r)),
            Unknown(r) => return Ok(Unknown(r)),
        };
        let mut sample = row.sample;
        // 保留实际槽位入口，即使该路径没有读取某个锚点寄存器。
        for (name, value) in &step.pre_registers {
            if state.nondeterministic_registers.contains(name) {
                sample.pre_registers.insert(name.clone(), value.clone());
            } else {
                sample.pre_registers.entry(name.clone()).or_insert_with(|| value.clone());
            }
        }
        step_classes.push(super::super::DagClassKey::new(&sample.clause_id, sample.path_signature, row.guard_vector));
        match state.try_merge_step(input, &sample, bytes.clone(), pc_name, next_name, shared, isa) {
            Ok(()) => (),
            Err(MergeReject::AddrConflict) => return Ok(Unknown(UnknownReason::AddressConflict)),
            Err(MergeReject::StateConflict) => return Ok(Unknown(UnknownReason::StateConflict)),
        }
        if external_corpus {
            nondet_origins.retain(|name, _| state.nondeterministic_registers.contains(name));
            for name in &sample.checks.nondeterministic_registers {
                // 未覆盖字段继续引用原检查点里的表达式，避免在本步入口将其固定为任意见证。
                let mut origins = register_origins(&paths[path_idx].path.post[name], nondet_steps.len());
                if let Some(fields) = preserved.get(name) {
                    for field in fields {
                        let Some(previous) = nondet_origins.get(name).and_then(|old| old.get(field)) else {
                            return Ok(Unknown(UnknownReason::StateConflict));
                        };
                        let Some(slot) = origins.get_mut(field) else {
                            return Ok(Unknown(UnknownReason::StateConflict));
                        };
                        *slot = *previous;
                    }
                }
                nondet_origins.insert(name.clone(), origins);
            }
            nondet_steps.push((path_idx, step));
        }
        if index + 1 < spec.chained_suffix.len()
            && sample_step_sequential_next(
                &sample,
                next_name,
                state.current_pc,
                bytes.len() as u64,
                state.pc_width,
                isa,
            )
            .is_none()
        {
            return Ok(Rejected(JudgeReject::NoMatch));
        }
        state.current_pc = next;
        steps.push(sample);
    }
    let mut final_sample = state.finalize(&base, pc_name, next_name);
    final_sample.shadow = input.shadow.clone();
    // 空初值字节按最终写入值取反。后缀平移可能使认证时排除的竞争路径重新可达。
    if !installation_matches(&installed, &final_sample, Some(isa)) {
        return Ok(Unknown(UnknownReason::StateConflict));
    }
    if external_corpus {
        if input.terminal != final_sample.terminal
            || input.result != final_sample.result
            || input.checks.nondeterministic_registers != final_sample.checks.nondeterministic_registers
        {
            return Ok(CertifyOutcome::Rejected(JudgeReject::PostStateMismatch));
        }
        let mut by_step = BTreeMap::<usize, Vec<_>>::new();
        for name in &input.checks.nondeterministic_registers {
            let (Some(witness), Some(expected), Some(origins)) =
                (input.post_registers.get(name), final_sample.post_registers.get(name), nondet_origins.get(name))
            else {
                return Ok(Rejected(JudgeReject::PostStateMismatch));
            };
            if !json_value_same_shape(witness, expected) {
                return Ok(Rejected(JudgeReject::PostStateMismatch));
            }
            for (field, &(step_id, reg)) in origins {
                let path: Vec<_> =
                    field.iter().map(|id| FieldStep::Struct(zencode::decode(shared.symtab.to_str(*id)))).collect();
                let Some(value) = extract_json_node(witness, &path) else {
                    return Ok(Rejected(JudgeReject::PostStateMismatch));
                };
                if !super::super::corpus::value_shape(value, Some(reg), shared) {
                    return Ok(Rejected(JudgeReject::PostStateMismatch));
                }
                by_step.entry(step_id).or_default().push((reg, value));
            }
        }
        for (step_id, values) in by_step {
            let (path_idx, base_step_input) = &nondet_steps[step_id];
            let resident = &paths[*path_idx];
            let valid = solvers.with_path_solver(
                resident,
                |solver| resident.path.check_witness_values(solver, shared, base_step_input, &values),
                |_| true,
            )?;
            if !valid {
                return Ok(CertifyOutcome::Rejected(JudgeReject::PostStateMismatch));
            }
        }
        for name in &input.checks.nondeterministic_registers {
            let Some(witness) = input.post_registers.get(name) else {
                return Ok(CertifyOutcome::Rejected(JudgeReject::PostStateMismatch));
            };
            let Some(slot) = final_sample.post_registers.get_mut(name) else {
                return Ok(CertifyOutcome::Rejected(JudgeReject::PostStateMismatch));
            };
            slot.clone_from(witness);
        }
    }

    let spec_mut = final_sample.shadow.as_mut().unwrap();
    spec_mut.step_writes = steps.iter().map(Sample::committed_bytes).collect();
    spec_mut.main_certified = true;
    spec_mut.chain_certified = true;
    spec_mut.actual_certified = false;
    spec_mut.installed = false;
    if !isa.layout_allowed(&final_sample) || replay.is_some_and(|isa| !isa.chain_installable(&final_sample)) {
        return Ok(CertifyOutcome::Rejected(JudgeReject::UninstallableLayout));
    }
    super::super::classifier::record_chain_proof(&mut final_sample, replay.is_some());
    step1_judged.sample = final_sample;
    Ok(CertifyOutcome::Accepted(ChainProof { judged: step1_judged, steps, chain_step_classes: step_classes }))
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(in crate::isarch::fuzz) fn prove_chain_with_context<B: BV>(
    input: &Sample,
    external_corpus: bool,
    paths: &[ResidentPath<B>],
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    isa: &dyn Isa,
    replay: Option<&dyn Isa>,
    ctx: &mut ManagedContext,
) -> Result<Option<(JudgedSample, String)>, ExecError> {
    let clauses = super::super::classifier::live_clauses(paths, shared, target);
    let facts = crate::isarch::path_cache::analyze(paths, &mut Default::default())?;
    let view = ResidentView { paths, facts: &facts, clauses: &clauses, decode_env: None };
    match prove_chain_with_steps_and_context(
        input,
        external_corpus,
        view,
        shared,
        target,
        isa,
        replay,
        Solvers::Scan(ctx),
    )? {
        CertifyOutcome::Accepted(proof) => {
            let clause = proof.judged.sample.clause_id.clone();
            Ok(Some((proof.judged, clause)))
        }
        CertifyOutcome::Rejected(JudgeReject::AmbiguousCrossPath) => {
            Err(ExecError::Type("链式输入被多条路径接纳".into(), SourceLoc::unknown()))
        }
        _ => Ok(None),
    }
}

#[cfg(test)]
pub(in crate::isarch::fuzz) fn prove_chain<B: BV>(
    input: &Sample,
    paths: &[ResidentPath<B>],
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    isa: &dyn Isa,
    replay: Option<&dyn Isa>,
) -> Result<Option<(JudgedSample, String)>, ExecError> {
    let mut ctx = ManagedContext::new(isla_lib::smt::Config::for_model());
    prove_chain_with_context(input, false, paths, shared, target, isa, replay, &mut ctx)
}

impl<B: BV> ShadowCatalog<B> {
    /// 模式 B 联合符号倒接公共入口：在隔离求解器上持有锚点路径 `Q`，联合重新求解前导与锚点状态，
    /// 随后通过 `solvers` 完成整链认证。供 `ChainQuery` 与 `campaign` 主循环共同复用。
    #[allow(clippy::too_many_arguments)]
    pub(in crate::isarch::fuzz) fn prepend_with_symbolic(
        &self,
        clause: &str,
        anchor: &Sample,
        budget: Option<usize>,
        view: ResidentView<'_, B>,
        shared: &SharedState<B>,
        target: &dyn Target<B>,
        isa: &dyn Isa,
        directory: &Directory,
        scenario: &str,
        solvers: Solvers<'_, '_, B>,
    ) -> BackwardChainOutcome<ChainProof> {
        if isla_lib::executor::program_control::stopping() {
            return BackwardChainOutcome::CancelledOrError(CertifyFatal::Stopped);
        }
        let Some(sig) = self.signature_for(&anchor.clause_id, anchor.path_signature) else {
            return BackwardChainOutcome::Unknown(UnknownReason::IncompleteCoverage);
        };
        let q = &view.paths[sig.path_index];
        let generation = ManagedContext::new(isla_lib::smt::Config::for_model());
        generation.with_ephemeral_context(|ctx| {
            let mut solver = match Solver::try_from_checkpoint_for_scan(ctx, q.checkpoint.clone()) {
                Ok(solver) => solver,
                Err(err) => {
                    return match CertifyOutcome::<()>::from_error(err) {
                        Ok(CertifyOutcome::Unknown(reason)) => BackwardChainOutcome::Unknown(reason),
                        Ok(CertifyOutcome::Rejected(_)) => BackwardChainOutcome::ProvenUnsat,
                        Ok(CertifyOutcome::Accepted(())) => unreachable!(),
                        Err(fatal) => BackwardChainOutcome::CancelledOrError(fatal),
                    };
                }
            };
            self.prepend(
                clause,
                anchor,
                budget,
                view,
                shared,
                target,
                isa,
                directory,
                scenario,
                solvers,
                Some((q, &mut solver)),
            )
        })
    }

    /// 前向链候选池是否存在可承接 `fast_only` 降级的 Fast/Medium（tier <= 1）候选。
    pub(super) fn has_fast_chain_candidate(&self) -> bool {
        self.chain_candidates
            .iter()
            .any(|&idx| self.signatures[idx].solve_cost_tier(self.chain_profiles[idx].has_mem_write) <= 1)
    }

    /// 从已认证父样本（单指令或已有链）出发，前向追加 1..=(target-len) 条真实指令并维护精确状态推进。
    #[allow(clippy::too_many_arguments)]
    pub(in crate::isarch::fuzz) fn synthesize_chained_sequence(
        &self,
        parent: &Sample,
        credit: usize,
        config: ShadowGrowthConfig,
        target: &dyn Target<B>,
        shared: &SharedState<B>,
        isa: &dyn Isa,
        rng: &mut (impl RngCore + ?Sized),
        paths: &[ResidentPath<B>],
        mut solvers: Solvers<'_, '_, B>,
        metrics: &mut ChainMetrics,
        smt_timeout: Duration,
    ) -> ShadowSynthesizeOutcome {
        metrics.attempts += 1;
        let Some((pc_name, next_name)) = isa.chain_entry_registers() else {
            metrics.parent_ineligible_skips += 1;
            return ShadowSynthesizeOutcome::NoCandidate;
        };
        if self.chain_candidates.is_empty() {
            metrics.parent_ineligible_skips += 1;
            return ShadowSynthesizeOutcome::NoCandidate;
        }
        if !chain_spec_allows_growth(parent, config.max_chain_len, true, config.allow_incremental_grow, credit) {
            metrics.parent_ineligible_skips += 1;
            return ShadowSynthesizeOutcome::NoCandidate;
        }
        let Some(mut state) = ChainState::from_parent(parent, pc_name, next_name, isa) else {
            metrics.parent_ineligible_skips += 1;
            return ShadowSynthesizeOutcome::NoCandidate;
        };
        let inherited_len = 1 + state.suffix.len();
        let target_len = if inherited_len == 1 {
            config.initial_chain_len.clamp(2, config.max_chain_len)
        } else {
            (inherited_len + 1 + (rng.next_u64() & 1) as usize).min(config.max_chain_len)
        };
        if target_len <= inherited_len || !(2..=6).contains(&target_len) {
            return ShadowSynthesizeOutcome::NoCandidate;
        }

        let max_step_bytes = self
            .chain_candidates
            .iter()
            .filter_map(|&idx| self.signatures[idx].encoding_bits)
            .map(|bits| u64::from(bits.div_ceil(8)))
            .max()
            .unwrap_or(0);
        let remaining_steps = (target_len - inherited_len) as u64;
        let existing_bytes = state.current_pc.saturating_sub(state.start_pc);
        let max_chain_bytes = existing_bytes.saturating_add(remaining_steps.saturating_mul(max_step_bytes));
        let io = self.extract_main_io(parent, isa);
        let mut added_steps = 0usize;
        let mut used_clauses: Vec<String> = vec![parent.clause_id.clone()];
        let mut step_records: Vec<Value> = Vec::new();
        let mut raw_hits = 0usize;
        let mut stl_hits = 0usize;
        let mut sts_hits = 0usize;
        let mut terminated_reason: Option<&'static str> = None;
        let mut saw_unknown = false;
        let mut fast_only = false;
        let mut accumulated_cpu = Duration::ZERO;
        let has_fast_candidate = self.has_fast_chain_candidate();
        let fallback_cpu = has_fast_candidate.then(|| config.effective_chain_fast_fallback_cpu()).flatten();
        let chain_wall = forward_chain_wall_budget(smt_timeout, fallback_cpu);
        let mut chain_deadline = Instant::now() + chain_wall;
        let strategy =
            if rng.next_u64() & 1 == 0 { WindowStrategy::SameClusterBurst } else { WindowStrategy::CrossClusterMix };
        let main_cluster = self.main_cluster(parent, isa);

        let mut order = self.chain_candidates.clone();
        while 1 + state.suffix.len() < target_len {
            if Instant::now() >= chain_deadline {
                saw_unknown = true;
                metrics.step_timeout_skips += 1;
                metrics.step_unknown_truncations += 1;
                terminated_reason = Some("step_unknown");
                break;
            }
            let is_final_step = 2 + state.suffix.len() >= target_len;
            let prefer_retire = chain_step_prefer_retire(is_final_step, rng.next_u64());
            let prefer_mem_hazard = !state.recent_written_addrs.is_empty();
            let raw_target = state.last_written_regs.choose(rng).map(|(_, r)| r.clone());
            let target_mem_addr = state.recent_written_addrs.choose(rng).copied().map(|addr| {
                let (span_lo, span_len) = state.contiguous_written_span(addr);
                (span_lo, span_len, MemAddrHintMode::pick(rng.next_u64()))
            });

            order.shuffle(rng);
            order.sort_by_key(|&idx| {
                let sig = &self.signatures[idx];
                let prof = &self.chain_profiles[idx];
                let raw_priority = if let Some(ref reg) = raw_target {
                    if sig.srcs.iter().any(|r| r.domain.contains_key(reg)) || sig.implicit_srcs.contains(reg) {
                        0u8
                    } else {
                        1u8
                    }
                } else {
                    0u8
                };
                let clause_used = u8::from(used_clauses.contains(&sig.clause_id));
                let cluster_key = sig.cluster_key(isa);
                let cluster_priority = match (strategy, main_cluster) {
                    (WindowStrategy::SameClusterBurst, Some(mc)) => {
                        if cluster_key == mc && clause_used == 0 {
                            0u8
                        } else if cluster_key == mc {
                            1u8
                        } else {
                            2u8
                        }
                    }
                    (WindowStrategy::CrossClusterMix, Some(mc)) => {
                        if cluster_key != mc && cluster_key.primary_dst_bank != mc.primary_dst_bank {
                            0u8
                        } else if cluster_key != mc {
                            1u8
                        } else {
                            2u8
                        }
                    }
                    _ => 0u8,
                };
                chain_candidate_sort_key(
                    sig.can_retire,
                    prefer_retire,
                    prefer_mem_hazard,
                    prof.has_mem_read,
                    prof.has_mem_write,
                    cluster_priority,
                    raw_priority,
                    clause_used,
                )
            });

            let mut step_done = false;
            let mut step_unknown = false;
            for &idx in &order {
                if isla_lib::executor::program_control::stopping() {
                    return ShadowSynthesizeOutcome::Cancelled;
                }
                let sig = &self.signatures[idx];
                if !self.node_allowed(sig, &io, isa) {
                    continue;
                }
                if fast_only && sig.solve_cost_tier(self.chain_profiles[idx].has_mem_write) > 1 {
                    continue;
                }
                let remaining = chain_deadline.saturating_duration_since(Instant::now());
                if remaining.is_zero() {
                    step_unknown = true;
                    saw_unknown = true;
                    metrics.step_timeout_skips += 1;
                    break;
                }

                let cpu_start = thread_cpu_time();
                let solved = solve_next_step(
                    paths,
                    sig.path_index,
                    sig,
                    &self.chain_profiles,
                    target,
                    &state,
                    parent,
                    pc_name,
                    next_name,
                    prefer_retire,
                    raw_target.as_deref(),
                    target_mem_addr,
                    max_chain_bytes,
                    shared,
                    isa,
                    solvers.reborrow(),
                    forward_step_budget(remaining, smt_timeout),
                    chain_deadline,
                );
                let step_cpu =
                    cpu_start.zip(thread_cpu_time()).map_or(Duration::ZERO, |(start, end)| end.saturating_sub(start));
                accumulated_cpu = accumulated_cpu.saturating_add(step_cpu);
                match solved {
                    StepSolveOutcome::Solved { sample: step_sample, bytes, raw_hit, stl_hit, sts_hit } => {
                        let step_pc = state.current_pc;
                        let step_len = bytes.len() as u64;
                        match state.try_merge_step(parent, &step_sample, bytes, pc_name, next_name, shared, isa) {
                            Ok(()) => (),
                            Err(MergeReject::AddrConflict) => {
                                metrics.addr_conflict_rejects += 1;
                                continue;
                            }
                            Err(MergeReject::StateConflict) => continue,
                        }
                        added_steps += 1;
                        used_clauses.push(sig.clause_id.clone());
                        if raw_hit {
                            raw_hits += 1;
                            metrics.raw_dep_hits += 1;
                        }
                        if stl_hit {
                            stl_hits += 1;
                            metrics.stl_forward_hits += 1;
                        }
                        if sts_hit {
                            sts_hits += 1;
                            metrics.sts_coalesce_hits += 1;
                        }
                        step_records.push(json!({
                            "clause_id": sig.clause_id,
                            "path_signature": sig.path_signature,
                            "pc": format!("{step_pc:#x}"),
                            "raw_hit": raw_hit,
                            "stl_hit": stl_hit,
                            "sts_hit": sts_hit,
                        }));
                        step_done = true;

                        // 判断是否顺序退休：若发生 trap 或重定向，自然收口。
                        if let Some(next_pc) =
                            sample_step_sequential_next(&step_sample, next_name, step_pc, step_len, state.pc_width, isa)
                        {
                            state.current_pc = next_pc;
                        } else {
                            if step_sample.terminal != Terminal::Normal || !result_is_retire(&step_sample.result, isa) {
                                metrics.trap_terminations += 1;
                                terminated_reason = Some("trap");
                            } else {
                                metrics.redirect_terminations += 1;
                                terminated_reason = Some("redirect");
                            }
                            break;
                        }
                        break;
                    }
                    StepSolveOutcome::Unsat => continue,
                    StepSolveOutcome::Timeout => {
                        metrics.step_timeout_skips += 1;
                        step_unknown = true;
                        saw_unknown = true;
                        // 与前缀对称：仅在线程累计实际 CPU 时间耗尽独立预算时降级为 Fast/Medium，避免 OS 调度抖动误触发。
                        let now = Instant::now();
                        maybe_downgrade_forward_to_fast(
                            &mut fast_only,
                            accumulated_cpu,
                            fallback_cpu,
                            &mut chain_deadline,
                            now,
                            smt_timeout,
                        );
                        if now >= chain_deadline {
                            break;
                        }
                        continue;
                    }
                    StepSolveOutcome::Cancelled => return ShadowSynthesizeOutcome::Cancelled,
                    StepSolveOutcome::SolverError(err) => return ShadowSynthesizeOutcome::SolverError(err),
                }
            }
            if terminated_reason.is_some() {
                break;
            }
            if !step_done {
                if step_unknown {
                    metrics.step_unknown_truncations += 1;
                    terminated_reason = Some("step_unknown");
                } else {
                    metrics.step_unsat_truncations += 1;
                    terminated_reason = Some("step_unsat");
                }
                break;
            }
        }

        if added_steps == 0 {
            isla_lib::log!(
                isla_lib::log::SYM_EXEC,
                &format!(
                    "chain_synth_truncated clause={} sig={} reason={} inherited_len={}",
                    parent.clause_id,
                    parent.path_signature,
                    terminated_reason.unwrap_or("no_candidate"),
                    inherited_len
                )
            );
            return if saw_unknown { ShadowSynthesizeOutcome::Unknown } else { ShadowSynthesizeOutcome::NoCandidate };
        }

        let suffix = state.suffix.clone();
        let total_len = 1 + suffix.len();
        metrics.synthesized += 1;
        *metrics.length_hist.entry(total_len).or_default() += 1;

        let child = state.finalize(parent, pc_name, next_name);
        let spec = ShadowSpec { topology: "chained_sequence".into(), chained_suffix: suffix, ..Default::default() };
        let stats = json!({
            "strategy": strategy,
            "downgraded_fast_only": fast_only,
            "chain_len": total_len,
            "inherited_len": inherited_len,
            "added_steps": added_steps,
            "raw_dep_hits": raw_hits,
            "stl_forward_hits": stl_hits,
            "sts_coalesce_hits": sts_hits,
            "terminated_reason": terminated_reason,
            "novelty_credit": credit,
            "steps": step_records,
        });
        isla_lib::log!(
            isla_lib::log::SYM_EXEC,
            &format!(
                "chain_synth_ok clause={} sig={} len={} added={} raw={} stl={} sts={} term={:?}",
                parent.clause_id,
                parent.path_signature,
                total_len,
                added_steps,
                raw_hits,
                stl_hits,
                sts_hits,
                terminated_reason
            )
        );
        ShadowSynthesizeOutcome::Synthesized(child, spec, false, stats)
    }
}

#[cfg(test)]
mod timeout_mapping_tests {
    use super::*;
    use isla_lib::error::{Z3QueryFailure, Z3Timeout};

    #[test]
    fn classify_step_exec_error_maps_interruptible_timeout_and_limits_to_timeout() {
        let loc = SourceLoc::unknown();
        let failure = || Z3QueryFailure {
            reason: "rlimit".into(),
            source_loc: loc,
            purpose: "test",
            wall: Duration::ZERO,
            limit: None,
        };
        for err in [
            ExecError::Unproven(SmtError::DeferredQuery { source_loc: loc, purpose: "interruptible_timeout" }),
            ExecError::Smt(SmtError::DeferredQuery { source_loc: loc, purpose: "interruptible_timeout" }),
            ExecError::Unproven(SmtError::Z3ResourceExhausted(failure())),
            ExecError::Smt(SmtError::Z3ResourceExhausted(failure())),
            ExecError::Unproven(SmtError::Z3Timeout(Z3Timeout::Native(failure()))),
            ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Native(failure()))),
            ExecError::Unproven(SmtError::Z3Unknown(failure())),
            ExecError::Smt(SmtError::Z3Unknown(failure())),
        ] {
            assert!(matches!(classify_step_exec_error(err), StepSolveOutcome::Timeout));
        }
        assert!(matches!(classify_step_exec_error(ExecError::ProgramStopped), StepSolveOutcome::Cancelled));
        assert!(matches!(
            classify_step_exec_error(ExecError::Smt(SmtError::ProgramStopped)),
            StepSolveOutcome::Cancelled
        ));
        assert!(matches!(
            classify_step_exec_error(ExecError::Type("unexpected".into(), loc)),
            StepSolveOutcome::SolverError(_)
        ));
    }

    #[test]
    fn sparse_memory_preferences_链式子事务回滚后不污染顶层trace() {
        use crate::isarch::samples::{check_sat_with_sparse_preference, sparse_memory_preferences, ReplayPlan};
        use isla_lib::{
            bitvector::b64::B64,
            executor::samples::{SamplePath, Terminal},
            ir::Val,
            smt::{
                checkpoint,
                smtlib::{bits64, Exp, Ty},
                Config, Context, Event, ReadOpts, Solver,
            },
        };
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::for_model());
        let loc = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let g1 = solver.declare_const(Ty::Bool, loc);
        let g2 = solver.declare_const(Ty::Bool, loc);
        let addr1 = solver.declare_bitvector(64, loc);
        let addr2 = solver.declare_bitvector(64, loc);
        let val1 = solver.declare_bitvector(8, loc);
        let val2 = solver.declare_bitvector(8, loc);

        let path = SamplePath::<B64> {
            terminal: Terminal::Normal,
            pre: BTreeMap::new(),
            post: BTreeMap::new(),
            result: Val::Unit,
            memory: vec![
                Event::ReadMem {
                    value: Val::Symbolic(val1),
                    read_kind: Val::Unit,
                    address: Val::Symbolic(addr1),
                    bytes: 1,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                },
                Event::ReadMem {
                    value: Val::Symbolic(val2),
                    read_kind: Val::Unit,
                    address: Val::Symbolic(addr2),
                    bytes: 1,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                },
            ],
            memory_guards: BTreeMap::from([
                (0, Exp::And(Box::new(Exp::Var(g1)), Box::new(Exp::Var(g2)))),
                (1, Exp::And(Box::new(Exp::Not(Box::new(Exp::Var(g1)))), Box::new(Exp::Var(g2)))),
            ]),
            register_write_guards: BTreeMap::new(),
        };
        let replay = ReplayPlan {
            slots: vec![(
                Exp::Or(Box::new(Exp::Var(g1)), Box::new(Exp::Var(g2))),
                bits64(0x8000_2000, 64),
                bits64(0, 64),
            )],
            vectors: BTreeMap::new(),
        };

        let trace_len_before = checkpoint(&mut solver).trace().as_ref().map_or(0, |t| t.to_vec().len());
        let tx = solver.start_transaction();
        let prefs = sparse_memory_preferences(&[&path], &replay, &mut solver).unwrap();
        assert_eq!(prefs.len(), 3);
        assert!(prefs.iter().all(|p| matches!(p, Exp::Var(_))));
        assert!(check_sat_with_sparse_preference(&mut solver, &None, &prefs, None).unwrap());
        assert_eq!(solver.trace().to_vec().len(), trace_len_before);
        solver.rollback_transaction(tx);

        assert_eq!(solver.transaction_depth(), 0);
        let trace_len_after = checkpoint(&mut solver).trace().as_ref().map_or(0, |t| t.to_vec().len());
        assert_eq!(trace_len_after, trace_len_before);
        // 回滚后 g1、g2 均保持完全自由，无残留约束。
        assert!(solver
            .check_sat_with(&Exp::And(Box::new(Exp::Var(g1)), Box::new(Exp::Var(g2))), loc)
            .is_sat()
            .unwrap());
        assert!(solver
            .check_sat_with(&Exp::And(Box::new(Exp::Not(Box::new(Exp::Var(g1)))), Box::new(Exp::Var(g2))), loc)
            .is_sat()
            .unwrap());
    }

    #[test]
    fn solve_next_step_首组exact超时回滚后继续命中same_line与无引导组() {
        use crate::isarch::{
            isa::riscv::Riscv64Isa,
            resident::{ClauseCoverage, ResidentPath},
            target::riscv::RV64,
        };
        use isla_lib::{
            bitvector::b64::B64,
            executor::samples::{MemoryCell, SamplePath, Terminal},
            ir::{Symtab, Val},
            smt::{checkpoint, smtlib::Exp, Config, Context, Event, ReadOpts, Solver},
            zencode,
        };
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let intern = |symtab: &mut Symtab<'static>, raw: &str| {
            let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
            symtab.intern(encoded)
        };
        let ctor_retire = intern(&mut symtab, "Retire_Success");
        intern(&mut symtab, "PC");
        intern(&mut symtab, "nextPC");
        let shared = SharedState::<B64>::empty(symtab);
        let isa = Riscv64Isa::new();
        let target = RV64::<B64>::default();
        let ctx = Context::new(Config::for_model());
        let loc = SourceLoc::unknown();

        let target_addr: u64 = 0x8000_2000;
        let same_line_addr: u64 = 0x8000_2008;
        let load_path = {
            let mut solver = Solver::<B64>::new(&ctx);
            let addr = solver.declare_bitvector(64, loc);
            let val = solver.declare_bitvector(8, loc);
            // 允许 addr 落在同 64B 缓存行的 target_addr 或 same_line_addr，或远端 0x8000_3000。
            solver.assert(Exp::Or(
                Box::new(Exp::Eq(Box::new(Exp::Var(addr)), Box::new(Exp::Bits64(B64::new(same_line_addr, 64))))),
                Box::new(Exp::Eq(Box::new(Exp::Var(addr)), Box::new(Exp::Bits64(B64::new(0x8000_3000, 64))))),
            ));
            let pre = BTreeMap::from([
                ("$encoding".into(), Val::Bits(B64::new(0x0002_8303, 32))), // lb x6, 0(x5)
                ("PC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
                ("nextPC".into(), Val::Bits(B64::new(0x8000_1008, 64))),
            ]);
            let post = pre.clone();
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "zLOAD_HINT_BUDGET".into(),
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre,
                    post,
                    result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                    memory: vec![Event::ReadMem {
                        value: Val::Symbolic(val),
                        read_kind: Val::Unit,
                        address: Val::Symbolic(addr),
                        bytes: 1,
                        tag_value: None,
                        opts: ReadOpts::default(),
                        region: "ram",
                    }],
                    memory_guards: BTreeMap::new(),
                    register_write_guards: BTreeMap::new(),
                },
                records: Vec::new().into(),
                signature: 701,
                pure_definitions: Vec::new(),
            }
        };

        let paths = vec![load_path];
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
        let sig = &catalog.signatures[0];
        let base_sample = Sample {
            schema_version: 1,
            sample_id: 1,
            clause_id: "zSTORE_BASE".into(),
            mode: "fork".into(),
            path_signature: 700,
            class_id: None,
            terminal: Terminal::Normal,
            truncated: false,
            pre_registers: BTreeMap::from([
                ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0062_8023u32)})),
                ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ]),
            post_registers: BTreeMap::from([
                ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ]),
            pre_memory: Vec::new(),
            post_memory: vec![MemoryCell { address: target_addr, value: Some(0xab), bytes: 1 }],
            pre_tags: BTreeMap::new(),
            post_tags: BTreeMap::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: String::new(),
            isa_state: BTreeMap::new(),
            checks: Default::default(),
            shadow: None,
        };
        let mut state = ChainState::from_parent(&base_sample, "PC", "nextPC", &isa).unwrap();
        state.written_addrs.insert(target_addr);
        state.recent_written_addrs.push(target_addr);
        state.current_mem.insert(target_addr, 0xab);

        let mut managed = ManagedContext::new(Config::for_model());
        // 1. 首组 exact 子预算为 0（确定性超时），第 2 组 same_line 正常求解并命中同 64B 缓存行。
        TEST_HINT_GROUP_BUDGETS.replace(std::collections::VecDeque::from([Duration::ZERO, Duration::from_secs(5)]));
        let out_same_line = solve_next_step(
            &paths,
            0,
            sig,
            &catalog.chain_profiles,
            &target,
            &state,
            &base_sample,
            "PC",
            "nextPC",
            true,
            None,
            Some((target_addr, 1, MemAddrHintMode::SpanOverlap)),
            16,
            &shared,
            &isa,
            Solvers::Scan(&mut managed),
            Duration::from_secs(5),
            Instant::now() + Duration::from_secs(5),
        );
        assert!(TEST_HINT_GROUP_BUDGETS.with_borrow(|q| q.is_empty()));
        match out_same_line {
            StepSolveOutcome::Solved { sample, stl_hit, sts_hit, .. } => {
                assert!(!stl_hit);
                assert!(!sts_hit);
                assert_eq!(sample.pre_memory.len(), 1);
                assert_eq!(sample.pre_memory[0].address, same_line_addr);
            }
            _ => panic!("首组 exact 超时后必须回滚并命中 same_line 组"),
        }

        // 2. 前两组（exact + same_line）均超时，第 3 组无引导基础组正常命中。
        TEST_HINT_GROUP_BUDGETS.replace(std::collections::VecDeque::from([
            Duration::ZERO,
            Duration::ZERO,
            Duration::from_secs(5),
        ]));
        let out_base = solve_next_step(
            &paths,
            0,
            sig,
            &catalog.chain_profiles,
            &target,
            &state,
            &base_sample,
            "PC",
            "nextPC",
            true,
            None,
            Some((target_addr, 1, MemAddrHintMode::SpanOverlap)),
            16,
            &shared,
            &isa,
            Solvers::Scan(&mut managed),
            Duration::from_secs(5),
            Instant::now() + Duration::from_secs(5),
        );
        assert!(TEST_HINT_GROUP_BUDGETS.with_borrow(|q| q.is_empty()));
        assert!(matches!(out_base, StepSolveOutcome::Solved { .. }));
    }

    #[test]
    fn solve_next_step_多访存事件析取命中第二个读事件合成stl链() {
        use crate::isarch::{
            isa::riscv::Riscv64Isa,
            resident::{ClauseCoverage, ResidentPath},
            target::riscv::RV64,
        };
        use isla_lib::{
            bitvector::b64::B64,
            executor::samples::{MemoryCell, SamplePath, Terminal},
            ir::{Symtab, Val},
            smt::{checkpoint, smtlib::Exp, Config, Context, Event, ReadOpts, Solver},
            zencode,
        };
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let intern = |symtab: &mut Symtab<'static>, raw: &str| {
            let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
            symtab.intern(encoded)
        };
        let ctor_retire = intern(&mut symtab, "Retire_Success");
        intern(&mut symtab, "PC");
        intern(&mut symtab, "nextPC");
        let shared = SharedState::<B64>::empty(symtab);
        let isa = Riscv64Isa::new();
        let target = RV64::<B64>::default();
        let ctx = Context::new(Config::for_model());
        let loc = SourceLoc::unknown();

        let target_addr: u64 = 0x8000_2000;
        let unreachable_addr: u64 = 0x8000_3000;
        let multi_read_path = {
            let mut solver = Solver::<B64>::new(&ctx);
            let sel = solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, loc);
            let addr0 = solver.declare_bitvector(64, loc);
            let addr1 = solver.declare_bitvector(64, loc);
            let val0 = solver.declare_bitvector(8, loc);
            let val1 = solver.declare_bitvector(8, loc);
            // mem_events[0] 固定指向不可匹配的 0x8000_3000；mem_events[1] 可自由命中 target_addr。
            solver.assert(Exp::Eq(Box::new(Exp::Var(addr0)), Box::new(Exp::Bits64(B64::new(unreachable_addr, 64)))));
            let pre = BTreeMap::from([
                ("$encoding".into(), Val::Bits(B64::new(0x0002_8303, 32))), // lb x6, 0(x5)
                ("PC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
                ("nextPC".into(), Val::Bits(B64::new(0x8000_1008, 64))),
            ]);
            let post = pre.clone();
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "zLOAD_MULTI_EVENT".into(),
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre,
                    post,
                    result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                    memory: vec![
                        Event::ReadMem {
                            value: Val::Symbolic(val0),
                            read_kind: Val::Unit,
                            address: Val::Symbolic(addr0),
                            bytes: 1,
                            tag_value: None,
                            opts: ReadOpts::default(),
                            region: "ram",
                        },
                        Event::ReadMem {
                            value: Val::Symbolic(val1),
                            read_kind: Val::Unit,
                            address: Val::Symbolic(addr1),
                            bytes: 1,
                            tag_value: None,
                            opts: ReadOpts::default(),
                            region: "ram",
                        },
                    ],
                    memory_guards: BTreeMap::from([(0, Exp::Not(Box::new(Exp::Var(sel)))), (1, Exp::Var(sel))]),
                    register_write_guards: BTreeMap::new(),
                },
                records: Vec::new().into(),
                signature: 702,
                pure_definitions: Vec::new(),
            }
        };

        let paths = vec![multi_read_path];
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
        let sig = &catalog.signatures[0];
        let base_sample = Sample {
            schema_version: 1,
            sample_id: 2,
            clause_id: "zSTORE_BASE".into(),
            mode: "fork".into(),
            path_signature: 700,
            class_id: None,
            terminal: Terminal::Normal,
            truncated: false,
            pre_registers: BTreeMap::from([
                ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0062_8023u32)})),
                ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ]),
            post_registers: BTreeMap::from([
                ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ]),
            pre_memory: Vec::new(),
            post_memory: vec![MemoryCell { address: target_addr, value: Some(0x5a), bytes: 1 }],
            pre_tags: BTreeMap::new(),
            post_tags: BTreeMap::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: String::new(),
            isa_state: BTreeMap::new(),
            checks: Default::default(),
            shadow: None,
        };
        let mut state = ChainState::from_parent(&base_sample, "PC", "nextPC", &isa).unwrap();
        state.written_addrs.insert(target_addr);
        state.recent_written_addrs.push(target_addr);
        state.current_mem.insert(target_addr, 0x5a);

        let mut managed = ManagedContext::new(Config::for_model());
        let out = solve_next_step(
            &paths,
            0,
            sig,
            &catalog.chain_profiles,
            &target,
            &state,
            &base_sample,
            "PC",
            "nextPC",
            true,
            None,
            Some((target_addr, 1, MemAddrHintMode::SpanOverlap)),
            16,
            &shared,
            &isa,
            Solvers::Scan(&mut managed),
            Duration::from_secs(5),
            Instant::now() + Duration::from_secs(5),
        );
        match out {
            StepSolveOutcome::Solved { sample, stl_hit, sts_hit, .. } => {
                assert!(stl_hit);
                assert!(!sts_hit);
                assert_eq!(sample.pre_memory.len(), 1);
                assert_eq!(sample.pre_memory[0].address, target_addr);
                assert_eq!(sample.pre_memory[0].value, Some(0x5a));
                assert_eq!(sample.pre_memory[0].bytes, 1);
            }
            _ => panic!("多访存事件析取必须命中 mem_events[1] 并合成 STL 链"),
        }
    }

    #[test]
    fn solve_next_step_虚存ptw读加数据写路径精准引导write_mem地址() {
        use crate::isarch::{
            isa::riscv::Riscv64Isa,
            resident::{ClauseCoverage, ResidentPath},
            target::riscv::RV64,
        };
        use isla_lib::{
            bitvector::b64::B64,
            executor::samples::{MemoryCell, SamplePath, Terminal},
            ir::{Symtab, Val},
            smt::{checkpoint, smtlib::Exp, Config, Context, Event, ReadOpts, Solver, WriteOpts},
            zencode,
        };
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let intern = |symtab: &mut Symtab<'static>, raw: &str| {
            let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
            symtab.intern(encoded)
        };
        let ctor_retire = intern(&mut symtab, "Retire_Success");
        intern(&mut symtab, "PC");
        intern(&mut symtab, "nextPC");
        let shared = SharedState::<B64>::empty(symtab);
        let isa = Riscv64Isa::new();
        let target = RV64::<B64>::default();
        let ctx = Context::new(Config::for_model());
        let loc = SourceLoc::unknown();

        let target_addr: u64 = 0x8000_2000;
        let ptw_store_path = {
            let mut solver = Solver::<B64>::new(&ctx);
            let pte_addr = solver.declare_bitvector(64, loc);
            let pte_val = solver.declare_bitvector(8, loc);
            let data_addr = solver.declare_bitvector(64, loc);
            let data_val = solver.declare_bitvector(8, loc);
            let write_ok = solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, loc);
            solver.assert(Exp::Var(write_ok));
            // 虚存下页表项 PTE 物理地址与数据物理地址互异。
            solver.assert(Exp::Neq(Box::new(Exp::Var(pte_addr)), Box::new(Exp::Var(data_addr))));
            let pre = BTreeMap::from([
                ("$encoding".into(), Val::Bits(B64::new(0x0062_8023, 32))), // sb x6, 0(x5)
                ("PC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
                ("nextPC".into(), Val::Bits(B64::new(0x8000_1008, 64))),
            ]);
            let post = pre.clone();
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "zSTORE_PTW_READ_AND_WRITE".into(),
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre,
                    post,
                    result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                    memory: vec![
                        Event::ReadMem {
                            value: Val::Symbolic(pte_val),
                            read_kind: Val::Unit,
                            address: Val::Symbolic(pte_addr),
                            bytes: 1,
                            tag_value: None,
                            opts: ReadOpts::default(),
                            region: "ram",
                        },
                        Event::WriteMem {
                            value: write_ok,
                            write_kind: Val::Unit,
                            address: Val::Symbolic(data_addr),
                            data: Val::Symbolic(data_val),
                            bytes: 1,
                            tag_value: None,
                            opts: WriteOpts::default(),
                            region: "ram",
                        },
                    ],
                    memory_guards: BTreeMap::new(),
                    register_write_guards: BTreeMap::new(),
                },
                records: Vec::new().into(),
                signature: 703,
                pure_definitions: Vec::new(),
            }
        };

        let paths = vec![ptw_store_path];
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
        assert!(catalog.chain_profiles[0].has_mem_read);
        assert!(catalog.chain_profiles[0].has_mem_write);
        let sig = &catalog.signatures[0];
        let base_sample = Sample {
            schema_version: 1,
            sample_id: 3,
            clause_id: "zSTORE_BASE".into(),
            mode: "fork".into(),
            path_signature: 700,
            class_id: None,
            terminal: Terminal::Normal,
            truncated: false,
            pre_registers: BTreeMap::from([
                ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0062_8023u32)})),
                ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ]),
            post_registers: BTreeMap::from([
                ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ]),
            pre_memory: Vec::new(),
            post_memory: vec![MemoryCell { address: target_addr, value: Some(0x5a), bytes: 1 }],
            pre_tags: BTreeMap::new(),
            post_tags: BTreeMap::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: String::new(),
            isa_state: BTreeMap::new(),
            checks: Default::default(),
            shadow: None,
        };
        let mut state = ChainState::from_parent(&base_sample, "PC", "nextPC", &isa).unwrap();
        state.written_addrs.insert(target_addr);
        state.recent_written_addrs.push(target_addr);
        state.current_mem.insert(target_addr, 0x5a);

        let mut managed = ManagedContext::new(Config::for_model());
        let out = solve_next_step(
            &paths,
            0,
            sig,
            &catalog.chain_profiles,
            &target,
            &state,
            &base_sample,
            "PC",
            "nextPC",
            true,
            None,
            Some((target_addr, 1, MemAddrHintMode::SpanOverlap)),
            16,
            &shared,
            &isa,
            Solvers::Scan(&mut managed),
            Duration::from_secs(5),
            Instant::now() + Duration::from_secs(5),
        );
        match out {
            StepSolveOutcome::Solved { sample, stl_hit, sts_hit, .. } => {
                assert!(sts_hit);
                assert!(!stl_hit);
                assert_eq!(sample.checks.written_memory, std::collections::BTreeSet::from([target_addr]));
                assert_eq!(sample.post_memory.len(), 2);
                let read_addrs: Vec<u64> =
                    sample.pre_memory.iter().filter(|cell| cell.value.is_some()).map(|cell| cell.address).collect();
                assert_eq!(read_addrs.len(), 1);
                assert_ne!(read_addrs[0], target_addr);
            }
            _ => panic!("含 PTW ReadMem + 数据 WriteMem 的路径必须精准引导 WriteMem 命中 target_addr"),
        }
    }

    #[test]
    fn solve_next_step_末步不优先退休时不注入retire_hint() {
        use crate::isarch::{
            isa::riscv::Riscv64Isa,
            resident::{ClauseCoverage, ResidentPath},
            target::riscv::RV64,
        };
        use isla_lib::{
            bitvector::b64::B64,
            executor::samples::{MemoryCell, SamplePath, Terminal},
            ir::{Symtab, Val},
            smt::{
                checkpoint,
                smtlib::{Exp, Ty},
                Config, Context, Event, ReadOpts, Solver,
            },
            zencode,
        };
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let intern = |symtab: &mut Symtab<'static>, raw: &str| {
            let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
            symtab.intern(encoded)
        };
        let ctor_retire = intern(&mut symtab, "Retire_Success");
        let ctor_fail = intern(&mut symtab, "Retire_Fail");
        intern(&mut symtab, "PC");
        intern(&mut symtab, "nextPC");
        let shared = SharedState::<B64>::empty(symtab);
        let isa = Riscv64Isa::new();
        let target = RV64::<B64>::default();
        let ctx = Context::new(Config::for_model());
        let loc = SourceLoc::unknown();

        let target_addr: u64 = 0x8000_2000;
        let same_line_addr: u64 = 0x8000_2008;
        let mixed_path = {
            let mut solver = Solver::<B64>::new(&ctx);
            let g_retire = solver.declare_const(Ty::Bool, loc);
            let addr = solver.declare_bitvector(64, loc);
            let val = solver.declare_bitvector(8, loc);
            // 退休分支落在同 64B 非重叠地址 0x8000_2008，异常分支落在精确重叠地址 0x8000_2000。
            solver.assert(Exp::Eq(
                Box::new(Exp::Var(addr)),
                Box::new(Exp::Ite(
                    Box::new(Exp::Var(g_retire)),
                    Box::new(Exp::Bits64(B64::new(same_line_addr, 64))),
                    Box::new(Exp::Bits64(B64::new(target_addr, 64))),
                )),
            ));
            let pre = BTreeMap::from([
                ("$encoding".into(), Val::Bits(B64::new(0x0002_8303, 32))), // lb x6, 0(x5)
                ("PC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
                ("nextPC".into(), Val::Bits(B64::new(0x8000_1008, 64))),
            ]);
            let post = pre.clone();
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "zLOAD_MIXED_RETIRE_TRAP".into(),
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre,
                    post,
                    result: Val::Guarded(
                        g_retire,
                        Box::new((
                            Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                            Val::Ctor(ctor_fail, Box::new(Val::Unit)),
                        )),
                    ),
                    memory: vec![Event::ReadMem {
                        value: Val::Symbolic(val),
                        read_kind: Val::Unit,
                        address: Val::Symbolic(addr),
                        bytes: 1,
                        tag_value: None,
                        opts: ReadOpts::default(),
                        region: "ram",
                    }],
                    memory_guards: BTreeMap::new(),
                    register_write_guards: BTreeMap::new(),
                },
                records: Vec::new().into(),
                signature: 703,
                pure_definitions: Vec::new(),
            }
        };

        let paths = vec![mixed_path];
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
        let sig = &catalog.signatures[0];
        let base_sample = Sample {
            schema_version: 1,
            sample_id: 3,
            clause_id: "zSTORE_BASE".into(),
            mode: "fork".into(),
            path_signature: 700,
            class_id: None,
            terminal: Terminal::Normal,
            truncated: false,
            pre_registers: BTreeMap::from([
                ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0062_8023u32)})),
                ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ]),
            post_registers: BTreeMap::from([
                ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ]),
            pre_memory: Vec::new(),
            post_memory: vec![MemoryCell { address: target_addr, value: Some(0x3c), bytes: 1 }],
            pre_tags: BTreeMap::new(),
            post_tags: BTreeMap::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: String::new(),
            isa_state: BTreeMap::new(),
            checks: Default::default(),
            shadow: None,
        };
        let mut state = ChainState::from_parent(&base_sample, "PC", "nextPC", &isa).unwrap();
        state.written_addrs.insert(target_addr);
        state.recent_written_addrs.push(target_addr);
        state.current_mem.insert(target_addr, 0x3c);

        let mut managed = ManagedContext::new(Config::for_model());
        // 1. prefer_retire=true：注入 retire_hint，首组 ByteOverlap 与 g_retire 冲突回滚，
        //    次组 Same64BNonExact 命中退休分支（0x8000_2008, Retire_Success）。
        let out_retire = solve_next_step(
            &paths,
            0,
            sig,
            &catalog.chain_profiles,
            &target,
            &state,
            &base_sample,
            "PC",
            "nextPC",
            true,
            None,
            Some((target_addr, 1, MemAddrHintMode::SpanOverlap)),
            16,
            &shared,
            &isa,
            Solvers::Scan(&mut managed),
            Duration::from_secs(5),
            Instant::now() + Duration::from_secs(5),
        );
        match out_retire {
            StepSolveOutcome::Solved { sample, stl_hit, .. } => {
                assert!(!stl_hit);
                assert_eq!(sample.pre_memory[0].address, same_line_addr);
                assert_eq!(sample.result, json!({"ctor": "Retire_Success", "value": {"unit": true}}));
            }
            _ => panic!("prefer_retire=true 必须由次组命中退休分支"),
        }

        // 2. prefer_retire=false：不注入 retire_hint，首组 ByteOverlap 直接命中异常分支（0x8000_2000, Retire_Fail）。
        let out_trap = solve_next_step(
            &paths,
            0,
            sig,
            &catalog.chain_profiles,
            &target,
            &state,
            &base_sample,
            "PC",
            "nextPC",
            false,
            None,
            Some((target_addr, 1, MemAddrHintMode::SpanOverlap)),
            16,
            &shared,
            &isa,
            Solvers::Scan(&mut managed),
            Duration::from_secs(5),
            Instant::now() + Duration::from_secs(5),
        );
        match out_trap {
            StepSolveOutcome::Solved { sample, stl_hit, .. } => {
                assert!(stl_hit);
                assert_eq!(sample.pre_memory[0].address, target_addr);
                assert_eq!(sample.result, json!({"ctor": "Retire_Fail", "value": {"unit": true}}));
            }
            _ => panic!("prefer_retire=false 时不得注入 retire_hint，必须自然产出异常见证"),
        }
    }

    #[test]
    fn solve_next_step_复用缓存求解器交替绑定不同前态与冷求解完全一致() {
        use crate::isarch::{
            fuzz::{classifier::TEST_SCAN, solver_cache::SolverCache},
            isa::riscv::Riscv64Isa,
            resident::{ClauseCoverage, ResidentPath},
            target::riscv::RV64,
        };
        use isla_lib::{
            bitvector::b64::B64,
            executor::samples::{MemoryCell, SamplePath, Terminal},
            ir::{Symtab, Val},
            smt::{checkpoint, smtlib::Exp, Config, Context, Event, ReadOpts, Solver},
            zencode,
        };
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let intern = |symtab: &mut Symtab<'static>, raw: &str| {
            let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
            symtab.intern(encoded)
        };
        let ctor_retire = intern(&mut symtab, "Retire_Success");
        intern(&mut symtab, "PC");
        intern(&mut symtab, "nextPC");
        intern(&mut symtab, "x5");
        intern(&mut symtab, "x6");
        let shared = SharedState::<B64>::empty(symtab);
        let isa = Riscv64Isa::new();
        let target = RV64::<B64>::default();
        let build_ctx = Context::new(Config::for_model());
        let loc = SourceLoc::unknown();

        // 构造一条 lb x6, 0(x5)：addr == x5，x6_post == zero_extend(56, mem[addr])。
        let load_path = {
            let mut solver = Solver::<B64>::new(&build_ctx);
            let x5 = solver.declare_bitvector(64, loc);
            let val = solver.declare_bitvector(8, loc);
            let x6_post = solver.declare_bitvector(64, loc);
            solver.assert(Exp::Eq(Box::new(Exp::Var(x6_post)), Box::new(Exp::ZeroExtend(56, Box::new(Exp::Var(val))))));
            let pre = BTreeMap::from([
                ("$encoding".into(), Val::Bits(B64::new(0x0002_8303, 32))), // lb x6, 0(x5)
                ("PC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
                ("nextPC".into(), Val::Bits(B64::new(0x8000_1008, 64))),
                ("x5".into(), Val::Symbolic(x5)),
            ]);
            let mut post = pre.clone();
            post.insert("x6".into(), Val::Symbolic(x6_post));
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "zLOAD_CACHE_REUSE".into(),
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre,
                    post,
                    result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                    memory: vec![Event::ReadMem {
                        value: Val::Symbolic(val),
                        read_kind: Val::Unit,
                        address: Val::Symbolic(x5),
                        bytes: 1,
                        tag_value: None,
                        opts: ReadOpts::default(),
                        region: "ram",
                    }],
                    memory_guards: BTreeMap::new(),
                    register_write_guards: BTreeMap::new(),
                },
                records: Vec::new().into(),
                signature: 801,
                pure_definitions: Vec::new(),
            }
        };

        let paths = vec![load_path];
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
        let sig = &catalog.signatures[0];
        let mk_base_and_state = |addr: u64, byte: u8| {
            let base = Sample {
                schema_version: 1,
                sample_id: 10,
                clause_id: "zSTORE_BASE".into(),
                mode: "fork".into(),
                path_signature: 800,
                class_id: None,
                terminal: Terminal::Normal,
                truncated: false,
                pre_registers: BTreeMap::from([
                    ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0062_8023u32)})),
                    ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                    ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
                    ("x5".into(), json!({"bits": format!("{addr:064b}")})),
                ]),
                post_registers: BTreeMap::from([
                    ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                    ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
                    ("x5".into(), json!({"bits": format!("{addr:064b}")})),
                ]),
                pre_memory: Vec::new(),
                post_memory: vec![MemoryCell { address: addr, value: Some(byte), bytes: 1 }],
                pre_tags: BTreeMap::new(),
                post_tags: BTreeMap::new(),
                result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
                ret_val: String::new(),
                isa_state: BTreeMap::new(),
                checks: Default::default(),
                shadow: None,
            };
            let mut state = ChainState::from_parent(&base, "PC", "nextPC", &isa).unwrap();
            state.written_addrs.insert(addr);
            state.recent_written_addrs.push(addr);
            state.current_mem.insert(addr, byte);
            (base, state)
        };

        let (base_a, state_a) = mk_base_and_state(0x8000_2000, 0x11);
        let (base_b, state_b) = mk_base_and_state(0x8000_2040, 0x22);

        let cache_ctx = Context::new(Config::for_model());
        let mut cache = SolverCache::for_scan();
        let mut cold_ctx = ManagedContext::new(Config::for_model());
        TEST_SCAN.set((0, 0, 0));

        for (base, state, expected_addr, expected_byte) in [
            (&base_a, &state_a, 0x8000_2000u64, 0x11u8),
            (&base_b, &state_b, 0x8000_2040u64, 0x22u8),
            (&base_a, &state_a, 0x8000_2000u64, 0x11u8),
            (&base_b, &state_b, 0x8000_2040u64, 0x22u8),
        ] {
            let cached_out = solve_next_step(
                &paths,
                0,
                sig,
                &catalog.chain_profiles,
                &target,
                state,
                base,
                "PC",
                "nextPC",
                true,
                None,
                Some((expected_addr, 1, MemAddrHintMode::SpanOverlap)),
                16,
                &shared,
                &isa,
                Solvers::Cached(&cache_ctx, &mut cache),
                Duration::from_secs(5),
                Instant::now() + Duration::from_secs(5),
            );
            assert_eq!(cache.len(), 1);
            let depth = Solvers::Cached(&cache_ctx, &mut cache)
                .with_path_solver(&paths[0], |solver| Ok(solver.transaction_depth()), |_| true)
                .unwrap();
            assert_eq!(depth, 0);

            let cold_out = solve_next_step(
                &paths,
                0,
                sig,
                &catalog.chain_profiles,
                &target,
                state,
                base,
                "PC",
                "nextPC",
                true,
                None,
                Some((expected_addr, 1, MemAddrHintMode::SpanOverlap)),
                16,
                &shared,
                &isa,
                Solvers::Scan(&mut cold_ctx),
                Duration::from_secs(5),
                Instant::now() + Duration::from_secs(5),
            );
            match (cached_out, cold_out) {
                (
                    StepSolveOutcome::Solved { sample: cs, bytes: cb, raw_hit: cr, stl_hit: cl, sts_hit: ct },
                    StepSolveOutcome::Solved { sample: ks, bytes: kb, raw_hit: kr, stl_hit: kl, sts_hit: kt },
                ) => {
                    assert_eq!(cb, kb);
                    assert_eq!(cr, kr);
                    assert_eq!(cl, kl);
                    assert_eq!(ct, kt);
                    assert!(cl);
                    assert_eq!(cs.pre_registers, ks.pre_registers);
                    assert_eq!(cs.post_registers, ks.post_registers);
                    let mem_tuples =
                        |cells: &[MemoryCell]| cells.iter().map(|c| (c.address, c.value, c.bytes)).collect::<Vec<_>>();
                    assert_eq!(mem_tuples(&cs.pre_memory), mem_tuples(&ks.pre_memory));
                    assert_eq!(mem_tuples(&cs.pre_memory), vec![(expected_addr, Some(expected_byte), 1)]);
                    assert_eq!(cs.post_registers.get("x6"), Some(&json!({"bits": format!("{expected_byte:064b}")})));
                }
                _ => panic!("缓存复用与冷求解均必须成功求解"),
            }
        }
        // 4 次缓存复用 + 4 次冷求解 = 总共仅打开 5 次（其中缓存实例只冷打开 1 次）。
        assert_eq!(TEST_SCAN.get(), (1, 2, 5));
        drop(cache);
        assert_eq!(TEST_SCAN.get(), (0, 2, 5));
    }

    #[test]
    fn solve_next_step_引导子组或步骤或软偏好超时未决时准确驱逐缓存() {
        use crate::isarch::{
            fuzz::{classifier::TEST_SCAN, solver_cache::SolverCache},
            isa::riscv::Riscv64Isa,
            resident::{ClauseCoverage, ResidentPath},
            target::riscv::RV64,
        };
        use isla_lib::{
            bitvector::b64::B64,
            executor::samples::{MemoryCell, SamplePath, Terminal},
            ir::{Symtab, Val},
            smt::{
                checkpoint,
                smtlib::{Exp, Ty},
                Config, Context, Event, ReadOpts, Solver,
            },
            zencode,
        };
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let intern = |symtab: &mut Symtab<'static>, raw: &str| {
            let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
            symtab.intern(encoded)
        };
        let ctor_retire = intern(&mut symtab, "Retire_Success");
        intern(&mut symtab, "PC");
        intern(&mut symtab, "nextPC");
        let shared = SharedState::<B64>::empty(symtab);
        let isa = Riscv64Isa::new();
        let target = RV64::<B64>::default();
        let build_ctx = Context::new(Config::for_model());
        let loc = SourceLoc::unknown();

        let target_addr: u64 = 0x8000_2000;
        let same_line_addr: u64 = 0x8000_2008;
        let load_path = {
            let mut solver = Solver::<B64>::new(&build_ctx);
            let addr = solver.declare_bitvector(64, loc);
            let val = solver.declare_bitvector(8, loc);
            solver.assert(Exp::Or(
                Box::new(Exp::Eq(Box::new(Exp::Var(addr)), Box::new(Exp::Bits64(B64::new(same_line_addr, 64))))),
                Box::new(Exp::Eq(Box::new(Exp::Var(addr)), Box::new(Exp::Bits64(B64::new(0x8000_3000, 64))))),
            ));
            let pre = BTreeMap::from([
                ("$encoding".into(), Val::Bits(B64::new(0x0002_8303, 32))),
                ("PC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
                ("nextPC".into(), Val::Bits(B64::new(0x8000_1008, 64))),
            ]);
            let post = pre.clone();
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "zLOAD_EVICT".into(),
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre,
                    post,
                    result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                    memory: vec![Event::ReadMem {
                        value: Val::Symbolic(val),
                        read_kind: Val::Unit,
                        address: Val::Symbolic(addr),
                        bytes: 1,
                        tag_value: None,
                        opts: ReadOpts::default(),
                        region: "ram",
                    }],
                    memory_guards: BTreeMap::new(),
                    register_write_guards: BTreeMap::new(),
                },
                records: Vec::new().into(),
                signature: 802,
                pure_definitions: Vec::new(),
            }
        };

        let paths = vec![load_path];
        let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
        let sig = &catalog.signatures[0];
        let base_sample = Sample {
            schema_version: 1,
            sample_id: 11,
            clause_id: "zSTORE_BASE".into(),
            mode: "fork".into(),
            path_signature: 800,
            class_id: None,
            terminal: Terminal::Normal,
            truncated: false,
            pre_registers: BTreeMap::from([
                ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0062_8023u32)})),
                ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ]),
            post_registers: BTreeMap::from([
                ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
                ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ]),
            pre_memory: Vec::new(),
            post_memory: vec![MemoryCell { address: target_addr, value: Some(0xab), bytes: 1 }],
            pre_tags: BTreeMap::new(),
            post_tags: BTreeMap::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: String::new(),
            isa_state: BTreeMap::new(),
            checks: Default::default(),
            shadow: None,
        };
        let mut state = ChainState::from_parent(&base_sample, "PC", "nextPC", &isa).unwrap();
        state.written_addrs.insert(target_addr);
        state.recent_written_addrs.push(target_addr);
        state.current_mem.insert(target_addr, 0xab);

        let cache_ctx = Context::new(Config::for_model());
        let mut cache = SolverCache::for_scan();
        TEST_SCAN.set((0, 0, 0));

        // 1. 正常求解预热缓存。
        let warm = solve_next_step(
            &paths,
            0,
            sig,
            &catalog.chain_profiles,
            &target,
            &state,
            &base_sample,
            "PC",
            "nextPC",
            true,
            None,
            Some((target_addr, 1, MemAddrHintMode::SpanOverlap)),
            16,
            &shared,
            &isa,
            Solvers::Cached(&cache_ctx, &mut cache),
            Duration::from_secs(5),
            Instant::now() + Duration::from_secs(5),
        );
        assert!(matches!(warm, StepSolveOutcome::Solved { .. }));
        assert_eq!(cache.len(), 1);
        assert_eq!(TEST_SCAN.get(), (1, 1, 1));

        // 2. 引导首组超时，即使次组成功求解，也必须驱逐该实例不回池。
        TEST_HINT_GROUP_BUDGETS.replace(std::collections::VecDeque::from([Duration::ZERO, Duration::from_secs(5)]));
        let hint_timeout_solved = solve_next_step(
            &paths,
            0,
            sig,
            &catalog.chain_profiles,
            &target,
            &state,
            &base_sample,
            "PC",
            "nextPC",
            true,
            None,
            Some((target_addr, 1, MemAddrHintMode::SpanOverlap)),
            16,
            &shared,
            &isa,
            Solvers::Cached(&cache_ctx, &mut cache),
            Duration::from_secs(5),
            Instant::now() + Duration::from_secs(5),
        );
        assert!(TEST_HINT_GROUP_BUDGETS.with_borrow(|q| q.is_empty()));
        assert!(matches!(hint_timeout_solved, StepSolveOutcome::Solved { .. }));
        assert_eq!(cache.len(), 0);
        assert_eq!(TEST_SCAN.get(), (0, 1, 1));

        // 3. 再次正常求解触发重新冷恢复（opens == 2）并入池，随后基础组超时必须驱逐。
        let rewarm = solve_next_step(
            &paths,
            0,
            sig,
            &catalog.chain_profiles,
            &target,
            &state,
            &base_sample,
            "PC",
            "nextPC",
            true,
            None,
            Some((target_addr, 1, MemAddrHintMode::SpanOverlap)),
            16,
            &shared,
            &isa,
            Solvers::Cached(&cache_ctx, &mut cache),
            Duration::from_secs(5),
            Instant::now() + Duration::from_secs(5),
        );
        assert!(matches!(rewarm, StepSolveOutcome::Solved { .. }));
        assert_eq!(cache.len(), 1);
        assert_eq!(TEST_SCAN.get(), (1, 1, 2));

        TEST_HINT_GROUP_BUDGETS.replace(std::collections::VecDeque::from([
            Duration::ZERO,
            Duration::ZERO,
            Duration::ZERO,
        ]));
        let step_timeout = solve_next_step(
            &paths,
            0,
            sig,
            &catalog.chain_profiles,
            &target,
            &state,
            &base_sample,
            "PC",
            "nextPC",
            true,
            None,
            Some((target_addr, 1, MemAddrHintMode::SpanOverlap)),
            16,
            &shared,
            &isa,
            Solvers::Cached(&cache_ctx, &mut cache),
            Duration::from_secs(5),
            Instant::now() + Duration::from_secs(5),
        );
        assert!(TEST_HINT_GROUP_BUDGETS.with_borrow(|q| q.is_empty()));
        assert!(matches!(step_timeout, StepSolveOutcome::Timeout));
        assert_eq!(cache.len(), 0);
        assert_eq!(TEST_SCAN.get(), (0, 1, 2));

        // 4. 软偏好阶段未决（33 个必真条件访存守卫超出 MAX_SPARSE_CORE_ROUNDS=32，确定性回退裸求解成功），
        //    仍必须判定 can_reuse == false 不回池。
        let sparse_path = {
            let mut solver = Solver::<B64>::new(&build_ctx);
            let mut memory = Vec::new();
            let mut memory_guards = BTreeMap::new();
            for i in 0..33usize {
                let g = solver.declare_const(Ty::Bool, loc);
                solver.assert(Exp::Var(g));
                let val = solver.declare_bitvector(8, loc);
                memory.push(Event::ReadMem {
                    value: Val::Symbolic(val),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x8000_3000 + i as u64, 64)),
                    bytes: 1,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                });
                memory_guards.insert(i, Exp::Var(g));
            }
            let pre = BTreeMap::from([
                ("$encoding".into(), Val::Bits(B64::new(0x0002_8303, 32))),
                ("PC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
                ("nextPC".into(), Val::Bits(B64::new(0x8000_1008, 64))),
            ]);
            let post = pre.clone();
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "zLOAD_SPARSE_INCONCLUSIVE".into(),
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre,
                    post,
                    result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                    memory,
                    memory_guards,
                    register_write_guards: BTreeMap::new(),
                },
                records: Vec::new().into(),
                signature: 803,
                pure_definitions: Vec::new(),
            }
        };
        let sparse_paths = vec![sparse_path];
        let sparse_catalog = ShadowCatalog::from_paths(&sparse_paths, &shared, 1, &isa);
        let sparse_sig = &sparse_catalog.signatures[0];
        let sparse_out = solve_next_step(
            &sparse_paths,
            0,
            sparse_sig,
            &sparse_catalog.chain_profiles,
            &target,
            &state,
            &base_sample,
            "PC",
            "nextPC",
            true,
            None,
            None,
            16,
            &shared,
            &isa,
            Solvers::Cached(&cache_ctx, &mut cache),
            Duration::from_secs(5),
            Instant::now() + Duration::from_secs(5),
        );
        assert!(matches!(sparse_out, StepSolveOutcome::Solved { .. }));
        assert_eq!(cache.len(), 0);
        assert_eq!(TEST_SCAN.get(), (0, 1, 3));
    }

    #[test]
    fn contiguous_written_span_scans_maximal_adjacent_bytes_without_overflow() {
        let mut written_addrs = BTreeSet::new();
        for addr in 0x1008u64..0x1010u64 {
            written_addrs.insert(addr);
        }
        for addr in 0x1020u64..0x1024u64 {
            written_addrs.insert(addr);
        }
        written_addrs.insert(0x2000);
        written_addrs.insert(0);
        written_addrs.insert(1);
        written_addrs.insert(u64::MAX - 1);
        written_addrs.insert(u64::MAX);

        let state = ChainState {
            initial_regs: BTreeMap::new(),
            initial_mem: BTreeMap::new(),
            current_regs: BTreeMap::new(),
            current_mem: BTreeMap::new(),
            initial_tags: BTreeMap::new(),
            current_tags: BTreeMap::new(),
            written_addrs,
            step_writes: Vec::new(),
            written_registers: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::new(),
            start_pc: 0x8000_1000,
            pc_width: 64,
            current_pc: 0x8000_1004,
            suffix: Vec::new(),
            terminal: Terminal::Normal,
            result: Value::Null,
            ret_val: String::new(),
            last_written_regs: Vec::new(),
            recent_written_addrs: Vec::new(),
        };

        assert_eq!(state.contiguous_written_span(0x1008), (0x1008, 8));
        assert_eq!(state.contiguous_written_span(0x100c), (0x1008, 8));
        assert_eq!(state.contiguous_written_span(0x100f), (0x1008, 8));
        assert_eq!(state.contiguous_written_span(0x1022), (0x1020, 4));
        assert_eq!(state.contiguous_written_span(0x2000), (0x2000, 1));
        assert_eq!(state.contiguous_written_span(0), (0, 2));
        assert_eq!(state.contiguous_written_span(u64::MAX), (u64::MAX - 1, 2));
    }
}
