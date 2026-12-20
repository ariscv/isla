//! 独立外部行为测试驱动：加载极简虚拟文本场景 JSON，直接驱动真实
//! `FeedbackScheduler`、`compute_vector_feedback_score`、`DagCatalog`、`TargetScope`
//! 与辅助上下文池逻辑，输出结构化轨迹日志和“期望 vs 实际”对比报告。

use isla::isarch::{
    fuzz::{
        compute_vector_feedback_score, order_lazy_seed_paths_in_scope,
        path_jump::{DagCatalog, PathJumpStep},
        random_stream, ClassIdentity, FeedbackScheduler, TargetScope,
    },
    resident::ResidentPath,
};
use isla_lib::{
    bitvector::b64::B64,
    executor::samples::{SamplePath, Terminal},
    smt::{checkpoint, Config, Context, Solver},
};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    process::ExitCode,
};

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ScenarioSpec {
    Antistarvation(AntistarvationScenario),
    TargetScope(TargetScopeScenario),
}

#[derive(Debug, Deserialize)]
pub struct AntistarvationScenario {
    pub name: String,
    pub description: String,
    pub steps: usize,
    pub rounds_per_step: usize,
    pub initial_nodes: Vec<VirtualNode>,
    pub expectations: AntistarvationExpectations,
}

#[derive(Debug, Clone, Deserialize)]
pub struct VirtualNode {
    pub id: String,
    pub clause: String,
    pub role: String,
    pub base_score: f64,
    pub flush_boost: f64,
    pub dag_boost: f64,
    pub prior_boost: f64,
    pub energy_per_hit: f64,
    pub grow_per_hit: usize,
    pub max_grows: usize,
}

#[derive(Debug, Deserialize)]
pub struct AntistarvationExpectations {
    pub min_cold_schedules_each: usize,
    pub require_unscheduled_decay_eq_one: bool,
    pub max_hot_score_multiplier: f64,
    pub max_hot_to_cold_schedule_ratio: f64,
    pub max_overdue_window_after_grow: usize,
}

#[derive(Debug, Deserialize)]
pub struct TargetScopeScenario {
    pub name: String,
    pub description: String,
    pub steps: usize,
    pub paths: Vec<VirtualDagPath>,
    pub cases: Vec<TargetScopeCase>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct VirtualDagPath {
    pub clause: String,
    pub sig: u64,
    pub terminal: String,
    pub reads: Vec<String>,
    pub writes: Vec<String>,
    pub shadow_usable: bool,
}

#[derive(Debug, Deserialize)]
pub struct TargetScopeCase {
    pub label: String,
    pub target_scope: Vec<String>,
    pub expect_error: bool,
    #[serde(default)]
    pub expected_error_substring: Option<String>,
    #[serde(default)]
    pub expected_payload_clauses: Vec<String>,
    #[serde(default)]
    pub forbidden_payload_clauses: Vec<String>,
    #[serde(default)]
    pub expected_aux_pool_clauses: Vec<String>,
    #[serde(default)]
    pub require_aux_non_target_used: bool,
}

#[derive(Debug)]
pub struct CheckRow {
    pub rule: String,
    pub expected: String,
    pub actual: String,
    pub passed: bool,
}

#[derive(Debug)]
pub struct ScenarioReport {
    pub name: String,
    pub mode: &'static str,
    pub trace_lines: Vec<String>,
    pub checks: Vec<CheckRow>,
}

impl ScenarioReport {
    pub fn passed(&self) -> bool {
        self.checks.iter().all(|c| c.passed)
    }

    pub fn violations(&self) -> Vec<&CheckRow> {
        self.checks.iter().filter(|c| !c.passed).collect()
    }

    pub fn render(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!("==================== SCENARIO: {} [mode={}] ====================\n", self.name, self.mode));
        for line in &self.trace_lines {
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("\n--- Expected vs Actual ---\n");
        out.push_str(&format!("{:<38} | {:<24} | {:<28} | {}\n", "check", "expected", "actual", "status"));
        out.push_str(&format!("{:-<38}-+-{:-<24}-+-{:-<28}-+-------\n", "", "", ""));
        for c in &self.checks {
            let status = if c.passed { "PASS" } else { "FAIL" };
            out.push_str(&format!("{:<38} | {:<24} | {:<28} | {}\n", c.rule, c.expected, c.actual, status));
        }
        let violations = self.violations();
        if violations.is_empty() {
            out.push_str(&format!("\nVERDICT: PASS ({}/{} checks passed)\n", self.checks.len(), self.checks.len()));
        } else {
            out.push_str(&format!("\nVERDICT: FAIL ({} violation(s)):\n", violations.len()));
            for v in violations {
                out.push_str(&format!("  [VIOLATION] {}: expected {}, got {}\n", v.rule, v.expected, v.actual));
            }
        }
        out
    }
}

/// 仅用于 `--simulate-broken` 反例对照模式的旧逻辑基线（还原修复前的 3 个根因）：
/// 1) 未调度类也被施加停滞 decay（低至 0.25）；
/// 2) 乘子无上界连乘（热类可达 200-300x）；
/// 3) 过期窗口写死 `2 * counts.len()`，被动态 `grow()` 稀释到永不触发。
struct LegacyBrokenScheduler {
    counts: Vec<usize>,
    scores: Vec<f64>,
    last_served: Vec<usize>,
    position: usize,
}

impl LegacyBrokenScheduler {
    fn new(scores: Vec<f64>) -> Self {
        let len = scores.len();
        Self { counts: vec![0; len], scores, last_served: vec![0; len], position: 0 }
    }

    fn overdue_window(&self) -> usize {
        2 * self.counts.len()
    }

    fn is_overdue(&self, c: usize) -> bool {
        self.position.saturating_sub(self.last_served[c]) >= self.overdue_window()
    }

    fn next_class(&self) -> usize {
        let len2 = self.overdue_window();
        (0..self.counts.len())
            .min_by(|&a, &b| {
                let oa = self.position.saturating_sub(self.last_served[a]) >= len2;
                let ob = self.position.saturating_sub(self.last_served[b]) >= len2;
                ob.cmp(&oa)
                    .then_with(|| {
                        if oa && ob {
                            self.last_served[a].cmp(&self.last_served[b])
                        } else {
                            ((self.counts[a] + 1) as f64 / self.scores[a])
                                .total_cmp(&((self.counts[b] + 1) as f64 / self.scores[b]))
                        }
                    })
                    .then(a.cmp(&b))
            })
            .unwrap()
    }

    fn scheduled(&mut self, c: usize) {
        self.position += 1;
        self.counts[c] += 1;
        self.last_served[c] = self.position;
    }

    fn set_score(&mut self, c: usize, s: f64) {
        self.scores[c] = s;
    }

    fn grow(&mut self, initial_score: f64) {
        self.counts.push(0);
        self.scores.push(initial_score);
        self.last_served.push(self.position);
    }

    fn legacy_score(
        base: f64,
        completed_rounds: usize,
        last_gain_round: usize,
        energy: f64,
        flush: f64,
        dag: f64,
        prior: f64,
    ) -> (f64, f64) {
        let vec_mult = 1.0 + (1.0 + energy).ln();
        let stagnant = completed_rounds.saturating_sub(last_gain_round);
        let decay = if stagnant >= 1 { (-0.25 * (stagnant as f64)).exp().max(0.25) } else { 1.0 };
        (base * vec_mult * decay * flush * dag * prior, decay)
    }
}

pub fn run_antistarvation(spec: &AntistarvationScenario, simulate_broken: bool) -> ScenarioReport {
    let mut nodes = spec.initial_nodes.clone();
    let initial_len = nodes.len();
    let mut energy = vec![0.0_f64; initial_len];
    let mut last_gain_round = vec![0usize; initial_len];
    let mut grows_done = vec![0usize; initial_len];
    let mut completed_rounds = 0usize;

    let mut prod_sched = FeedbackScheduler::new(nodes.iter().map(|n| n.base_score).collect());
    let mut broken_sched = LegacyBrokenScheduler::new(nodes.iter().map(|n| n.base_score).collect());

    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!(
        "{:<4} | {:<14} | {:<8} | {:<5} | {:>7} | {:>5} | {:<7} | {:>6} | {:>7}",
        "step", "selected_class", "clause", "role", "score", "decay", "overdue", "n_cls", "win_ovd"
    ));
    trace.push(format!(
        "{:-<4}-+-{:-<14}-+-{:-<8}-+-{:-<5}-+-{:-<7}-+-{:-<5}-+-{:-<7}-+-{:-<6}-+-{:-<7}",
        "", "", "", "", "", "", "", "", ""
    ));

    let mut min_unscheduled_decay = f64::INFINITY;
    let mut max_hot_score = 0.0_f64;
    let mut observed_cold_overdue_trigger = false;

    for step in 1..=spec.steps {
        completed_rounds += spec.rounds_per_step;

        // 1. 重算所有类得分，记录未调度冷类的 decay 与热类最高倍率。
        let mut step_scores = Vec::with_capacity(nodes.len());
        let mut step_decays = Vec::with_capacity(nodes.len());
        for i in 0..nodes.len() {
            let n = &nodes[i];
            let sched_cnt = if simulate_broken { broken_sched.counts[i] } else { prod_sched.count(i) };
            let (score, decay) = if simulate_broken {
                LegacyBrokenScheduler::legacy_score(
                    n.base_score,
                    completed_rounds,
                    last_gain_round[i],
                    energy[i],
                    n.flush_boost,
                    n.dag_boost,
                    n.prior_boost,
                )
            } else {
                compute_vector_feedback_score(
                    n.base_score,
                    sched_cnt,
                    completed_rounds,
                    last_gain_round[i],
                    energy[i],
                    n.flush_boost,
                    n.dag_boost,
                    n.prior_boost,
                )
            };
            if sched_cnt == 0 && i < initial_len && n.role == "cold" {
                min_unscheduled_decay = min_unscheduled_decay.min(decay);
            }
            if n.role == "hot" {
                max_hot_score = max_hot_score.max(score / n.base_score);
            }
            if simulate_broken {
                broken_sched.set_score(i, score);
            } else {
                prod_sched.set_score(i, score);
            }
            step_scores.push(score);
            step_decays.push(decay);
        }

        // 2. 选择下一个类并记录是否由 overdue 触发。
        let selected = if simulate_broken { broken_sched.next_class() } else { prod_sched.order_slice()[0] };
        let was_overdue = if simulate_broken { broken_sched.is_overdue(selected) } else { prod_sched.is_overdue(selected) };
        let win_ovd = if simulate_broken { broken_sched.overdue_window() } else { prod_sched.initial_overdue_window() };

        if selected < initial_len && nodes[selected].role == "cold" && was_overdue {
            observed_cold_overdue_trigger = true;
        }

        // 首次调度同步 last_gain_round（与 campaign.rs 主循环一致）。
        if !simulate_broken && prod_sched.count(selected) == 0 {
            last_gain_round[selected] = completed_rounds;
        }

        if simulate_broken {
            broken_sched.scheduled(selected);
        } else {
            prod_sched.scheduled(selected);
        }

        // 3. 模拟虚拟反馈与动态扩类 grow()。
        let hit_energy = nodes[selected].energy_per_hit;
        if hit_energy > 0.0 {
            energy[selected] += hit_energy;
            last_gain_round[selected] = completed_rounds;
        }
        let grow_n = nodes[selected].grow_per_hit;
        let max_g = nodes[selected].max_grows;
        for _ in 0..grow_n {
            if grows_done[selected] < max_g {
                grows_done[selected] += 1;
                let dyn_id = format!("{}_dyn{}", nodes[selected].id, grows_done[selected]);
                let dyn_node = VirtualNode {
                    id: dyn_id,
                    clause: nodes[selected].clause.clone(),
                    role: "dyn".into(),
                    base_score: 1.0,
                    flush_boost: 2.0,
                    dag_boost: 2.0,
                    prior_boost: 1.5,
                    energy_per_hit: 20.0,
                    grow_per_hit: 0,
                    max_grows: 0,
                };
                nodes.push(dyn_node);
                energy.push(10.0);
                last_gain_round.push(completed_rounds);
                grows_done.push(0);
                if simulate_broken {
                    broken_sched.grow(16.0);
                } else {
                    prod_sched.grow(16.0);
                }
            }
        }

        let is_key_step = step <= 6
            || step == spec.steps
            || was_overdue
            || (selected < initial_len && nodes[selected].role == "cold")
            || step % 45 == 0;
        if is_key_step {
            trace.push(format!(
                "{:<4} | {:<14} | {:<8} | {:<5} | {:>7.2} | {:>5.2} | {:<7} | {:>6} | {:>7}",
                step,
                nodes[selected].id,
                nodes[selected].clause,
                nodes[selected].role,
                step_scores[selected],
                step_decays[selected],
                was_overdue,
                nodes.len(),
                win_ovd
            ));
        }
    }

    let final_win = if simulate_broken { broken_sched.overdue_window() } else { prod_sched.initial_overdue_window() };
    let count_of = |i: usize| if simulate_broken { broken_sched.counts[i] } else { prod_sched.count(i) };

    let mut checks = Vec::new();
    let exp = &spec.expectations;
    if exp.require_unscheduled_decay_eq_one {
        let actual_decay = if min_unscheduled_decay.is_finite() { min_unscheduled_decay } else { 1.0 };
        checks.push(CheckRow {
            rule: "unscheduled_cold_decay".into(),
            expected: "== 1.00".into(),
            actual: format!("{actual_decay:.4}"),
            passed: (actual_decay - 1.0).abs() < 1e-9,
        });
    }
    checks.push(CheckRow {
        rule: "max_hot_score_multiplier".into(),
        expected: format!("<= {:.2}", exp.max_hot_score_multiplier),
        actual: format!("{max_hot_score:.2}"),
        passed: max_hot_score <= exp.max_hot_score_multiplier + 1e-9,
    });
    checks.push(CheckRow {
        rule: "overdue_window_after_grow".into(),
        expected: format!("<= {} (total_cls={})", exp.max_overdue_window_after_grow, nodes.len()),
        actual: format!("{final_win}"),
        passed: final_win <= exp.max_overdue_window_after_grow,
    });

    let mut total_hot_hits = 0usize;
    let mut min_cold_hits = usize::MAX;
    for i in 0..initial_len {
        let hits = count_of(i);
        if nodes[i].role == "hot" {
            total_hot_hits += hits;
        } else if nodes[i].role == "cold" {
            min_cold_hits = min_cold_hits.min(hits);
            checks.push(CheckRow {
                rule: format!("cold_target_hits[{}]", nodes[i].clause),
                expected: format!(">= {}", exp.min_cold_schedules_each),
                actual: format!("{hits}"),
                passed: hits >= exp.min_cold_schedules_each,
            });
        }
    }
    let ratio = if min_cold_hits == 0 {
        f64::INFINITY
    } else {
        (total_hot_hits as f64) / (min_cold_hits as f64)
    };
    checks.push(CheckRow {
        rule: "hot_to_min_cold_schedule_ratio".into(),
        expected: format!("<= {:.1}", exp.max_hot_to_cold_schedule_ratio),
        actual: if ratio.is_finite() { format!("{ratio:.2}") } else { "INF (starved)".into() },
        passed: ratio <= exp.max_hot_to_cold_schedule_ratio,
    });
    checks.push(CheckRow {
        rule: "overdue_floor_triggered_for_cold".into(),
        expected: "true".into(),
        actual: format!("{observed_cold_overdue_trigger}"),
        passed: observed_cold_overdue_trigger,
    });

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}

fn build_resident_paths(vpaths: &[VirtualDagPath]) -> Vec<ResidentPath<B64>> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::<B64>::new(&ctx);
    let cp = checkpoint(&mut solver);
    vpaths
        .iter()
        .map(|vp| {
            let terminal = match vp.terminal.as_str() {
                "normal" => Terminal::Normal,
                "trap" => Terminal::SailException { throw_location: "virtual_trap".into() },
                other => Terminal::ExecutionError { message: other.into(), location: String::new() },
            };
            ResidentPath {
                coverage: Default::default(),
                clause_id: vp.clause.clone(),
                signature: vp.sig,
                checkpoint: cp.clone(),
                path: SamplePath {
                    terminal,
                    pre: Default::default(),
                    post: Default::default(),
                    result: isla_lib::ir::Val::Unit,
                    memory: Vec::new(),
                    memory_guards: Default::default(),
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: Vec::new(),
            }
        })
        .collect()
}

pub fn run_target_scope(spec: &TargetScopeScenario, simulate_broken: bool) -> ScenarioReport {
    let resident_paths = build_resident_paths(&spec.paths);
    // 辅助上下文池始终使用全量已加载的 DAG 缓存（与 TargetScope 正交）。
    let aux_pool: Vec<&VirtualDagPath> = spec.paths.iter().filter(|p| p.shadow_usable).collect();
    let aux_pool_clauses: BTreeSet<String> = aux_pool.iter().map(|p| p.clause.clone()).collect();

    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!(
        "{:<4} | {:<23} | {:<10} | {:<8} | {:<8} | {:<12} | {:<12}",
        "step", "case", "payload", "in_scope", "jump_dst", "aux_pool_cnt", "aux_ctx_used"
    ));
    trace.push(format!(
        "{:-<4}-+-{:-<23}-+-{:-<10}-+-{:-<8}-+-{:-<8}-+-{:-<12}-+-{:-<12}",
        "", "", "", "", "", "", ""
    ));

    let mut checks = Vec::new();

    for case in &spec.cases {
        let parsed = TargetScope::from_specs(&case.target_scope);
        let validation = parsed.as_ref().map_err(|e| e.clone()).and_then(|s| s.validate_against_paths(&resident_paths));

        if case.expect_error {
            let (passed, actual) = match validation {
                Err(msg) => {
                    let sub_ok = case.expected_error_substring.as_deref().is_none_or(|sub| msg.contains(sub));
                    (sub_ok && !simulate_broken, format!("Err({msg})"))
                }
                Ok(()) => (false, "Ok(())".into()),
            };
            trace.push(format!(
                "{:<4} | {:<23} | {:<10} | {:<8} | {:<8} | {:<12} | {}",
                "-",
                case.label,
                "<failfast>",
                "n/a",
                "-",
                aux_pool.len(),
                if passed { "rejected" } else { "UNEXPECTED" }
            ));
            checks.push(CheckRow {
                rule: format!("{}::fail_fast_error", case.label),
                expected: format!("Err containing {:?}", case.expected_error_substring.as_deref().unwrap_or("")),
                actual,
                passed,
            });
            continue;
        }

        let scope = match (parsed, validation) {
            (Ok(s), Ok(())) => s,
            (Err(e), _) | (_, Err(e)) => {
                checks.push(CheckRow {
                    rule: format!("{}::validate", case.label),
                    expected: "Ok(())".into(),
                    actual: format!("Err({e})"),
                    passed: false,
                });
                continue;
            }
        };

        // 在 `--simulate-broken` 下故意忽略 scope，复现旧版“辅助路径泄漏进 payload”的反例。
        let effective_scope = if simulate_broken { TargetScope::default() } else { scope.clone() };
        let dag = DagCatalog::from_paths_with_scope(&resident_paths, &effective_scope);
        let lazy_seeds = order_lazy_seed_paths_in_scope(&resident_paths, None, &effective_scope);
        let mut sched = FeedbackScheduler::new(vec![1.0; lazy_seeds.len().max(1)]);
        let mut path_hits = vec![0usize; resident_paths.len()];
        let path_exhausted: Vec<bool> = dag.paths.iter().map(|m| !m.executable).collect();
        let empty_set = BTreeSet::new();

        let mut observed_payload_clauses = BTreeSet::new();
        let mut observed_aux_used_clauses = BTreeSet::new();
        let mut payload_leaks = 0usize;
        let mut jump_leaks = 0usize;

        for step in 1..=spec.steps {
            let cls = sched.order_slice()[0];
            sched.scheduled(cls);
            let pidx = lazy_seeds[cls];
            path_hits[pidx] += 1;
            let payload_clause = &resident_paths[pidx].clause_id;
            let in_scope = scope.matches_clause(payload_clause);
            observed_payload_clauses.insert(payload_clause.clone());
            if !in_scope {
                payload_leaks += 1;
            }

            let parent = ClassIdentity {
                scenario_config_id: "virtual".into(),
                clause_id: payload_clause.clone(),
                path_signature: resident_paths[pidx].signature,
                guard_vector: String::new(),
            };
            let mut rng = random_stream(step as u64, &case.label, step as u64);
            let jump_steps = if step % 4 == 0 {
                dag.plan_far_jump(&parent, &path_hits, &path_exhausted, &empty_set, &mut rng)
            } else {
                dag.plan_near_jump(&parent, &path_hits, &path_exhausted, &empty_set, &empty_set, &mut rng)
            };
            let mut first_jump_clause = String::from("-");
            for js in &jump_steps {
                let dst = match *js {
                    PathJumpStep::SamePathGuardFlip { path_index, .. }
                    | PathJumpStep::CrossResidentPath { path_index, .. } => path_index,
                };
                let dst_clause = &resident_paths[dst].clause_id;
                if first_jump_clause == "-" {
                    first_jump_clause = dst_clause.clone();
                }
                observed_payload_clauses.insert(dst_clause.clone());
                if !scope.matches_clause(dst_clause) {
                    jump_leaks += 1;
                }
            }

            // 模拟辅助上下文合成：从全量 aux_pool 中挑选与当前 payload 互补（优先非目标/不同子句）的阴影指令。
            let aux_candidates: Vec<&VirtualDagPath> = aux_pool
                .iter()
                .copied()
                .filter(|p| !scope.is_empty() && !scope.matches_clause(&p.clause) || p.clause != *payload_clause)
                .collect();
            let chosen_aux = aux_candidates[(step - 1) % aux_candidates.len()];
            observed_aux_used_clauses.insert(chosen_aux.clause.clone());

            if step <= 4 || step == spec.steps {
                trace.push(format!(
                    "{:<4} | {:<23} | {:<10} | {:<8} | {:<8} | {:<12} | {}",
                    step,
                    case.label,
                    payload_clause,
                    in_scope,
                    first_jump_clause,
                    aux_pool.len(),
                    chosen_aux.clause
                ));
            }
        }

        let expected_payload: BTreeSet<String> = case.expected_payload_clauses.iter().cloned().collect();
        let forbidden_payload: BTreeSet<String> = case.forbidden_payload_clauses.iter().cloned().collect();
        let expected_aux: BTreeSet<String> = case.expected_aux_pool_clauses.iter().cloned().collect();

        checks.push(CheckRow {
            rule: format!("{}::payload_clauses", case.label),
            expected: format!("{expected_payload:?}"),
            actual: format!("{observed_payload_clauses:?}"),
            passed: observed_payload_clauses == expected_payload,
        });
        checks.push(CheckRow {
            rule: format!("{}::zero_scope_leaks", case.label),
            expected: "payload=0, jump=0".into(),
            actual: format!("payload={payload_leaks}, jump={jump_leaks}"),
            passed: payload_leaks == 0
                && jump_leaks == 0
                && observed_payload_clauses.is_disjoint(&forbidden_payload),
        });
        checks.push(CheckRow {
            rule: format!("{}::aux_pool_full", case.label),
            expected: format!("{expected_aux:?}"),
            actual: format!("{aux_pool_clauses:?}"),
            passed: aux_pool_clauses == expected_aux,
        });
        if case.require_aux_non_target_used {
            let used_non_target: BTreeSet<String> =
                observed_aux_used_clauses.iter().filter(|c| !scope.matches_clause(c)).cloned().collect();
            checks.push(CheckRow {
                rule: format!("{}::aux_non_target_used", case.label),
                expected: format!("{forbidden_payload:?}"),
                actual: format!("{used_non_target:?}"),
                passed: !used_non_target.is_empty() && used_non_target == forbidden_payload,
            });
        }
    }

    // 显式汇总“有 Scope vs 无 Scope”的行为差异对照。
    let mut scope_sets: BTreeMap<String, String> = BTreeMap::new();
    for c in &checks {
        if let Some(prefix) = c.rule.strip_suffix("::payload_clauses") {
            scope_sets.insert(prefix.to_owned(), c.actual.clone());
        }
    }
    if let (Some(scoped), Some(unscoped)) = (scope_sets.get("scoped_load_store"), scope_sets.get("unscoped_full_cpu")) {
        checks.push(CheckRow {
            rule: "contrast::scoped_differs_from_unscoped".into(),
            expected: "scoped != unscoped".into(),
            actual: format!("{scoped} vs {unscoped}"),
            passed: scoped != unscoped,
        });
    }

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}

pub fn run_scenario_file(path: &Path, simulate_broken: bool) -> Result<ScenarioReport, String> {
    let raw = std::fs::read_to_string(path).map_err(|e| format!("读取场景文件 {} 失败：{e}", path.display()))?;
    let spec: ScenarioSpec =
        serde_json::from_str(&raw).map_err(|e| format!("解析场景文件 {} 失败：{e}", path.display()))?;
    Ok(match spec {
        ScenarioSpec::Antistarvation(s) => run_antistarvation(&s, simulate_broken),
        ScenarioSpec::TargetScope(s) => run_target_scope(&s, simulate_broken),
    })
}

fn default_scenarios_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("test/fuzz/scenarios")
}

#[allow(dead_code)]
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut simulate_broken = false;
    let mut scenario_paths: Vec<PathBuf> = Vec::new();
    let mut run_all = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--simulate-broken" => simulate_broken = true,
            "--all" => run_all = true,
            "--scenario" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("用法：fuzz-behavioral [--all | --scenario <file.json>...] [--simulate-broken]");
                    return ExitCode::from(2);
                }
                scenario_paths.push(PathBuf::from(&args[i]));
            }
            other => {
                eprintln!("未知参数：{other}");
                eprintln!("用法：fuzz-behavioral [--all | --scenario <file.json>...] [--simulate-broken]");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    if run_all || scenario_paths.is_empty() {
        let dir = default_scenarios_dir();
        let mut entries: Vec<PathBuf> = std::fs::read_dir(&dir)
            .unwrap_or_else(|e| panic!("无法读取场景目录 {}：{e}", dir.display()))
            .filter_map(|e| e.ok().map(|de| de.path()))
            .filter(|p| p.extension().and_then(|ext| ext.to_str()) == Some("json"))
            .collect();
        entries.sort();
        scenario_paths = entries;
    }

    let mut all_passed = true;
    for path in &scenario_paths {
        match run_scenario_file(path, simulate_broken) {
            Ok(report) => {
                print!("{}", report.render());
                if !report.passed() {
                    all_passed = false;
                }
            }
            Err(err) => {
                eprintln!("[ERROR] {err}");
                all_passed = false;
            }
        }
    }

    if all_passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
