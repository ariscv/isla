use super::super::{CheckRow, ScenarioReport};
use isla::isarch::fuzz::{
    path_jump::{DagCatalog, DagPathMeta, PathJumpStep},
    prior::{SemanticPriorClass, SemanticPriorTracker},
    random_stream, ClassIdentity,
};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Deserialize)]
pub struct DagJumpPathSpec {
    pub clause: String,
    pub sig: u64,
    pub num_guards: usize,
    pub terminal: String,
    pub hits: usize,
    pub exhausted: bool,
}

#[derive(Debug, Deserialize)]
pub struct DagJumpPlanScenario {
    pub name: String,
    pub description: String,
    pub rng_seed: u64,
    pub parent_clause: String,
    pub parent_sig: u64,
    pub parent_guard_vector: String,
    pub paths: Vec<DagJumpPathSpec>,
}

fn family_of(clause: &str) -> String {
    let stripped = clause.strip_prefix('z').unwrap_or(clause);
    if let Some((head, _)) = stripped.split_once('_') {
        head.to_owned()
    } else {
        stripped.to_owned()
    }
}

fn build_catalog(paths: &[DagJumpPathSpec]) -> DagCatalog {
    let mut metas = Vec::with_capacity(paths.len());
    let mut by_key = BTreeMap::new();
    let mut by_clause: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut executable_indices = Vec::new();
    for (idx, p) in paths.iter().enumerate() {
        let executable = p.terminal != "exec_error";
        let is_normal_terminal = p.terminal == "normal";
        let meta = DagPathMeta {
            path_index: idx,
            clause_id: p.clause.clone(),
            signature: p.sig,
            num_guards: p.num_guards,
            is_normal_terminal,
            executable,
            family: family_of(&p.clause),
        };
        by_key.insert((p.clause.clone(), p.sig), idx);
        if executable {
            by_clause.entry(p.clause.clone()).or_default().push(idx);
            executable_indices.push(idx);
        }
        metas.push(meta);
    }
    DagCatalog { paths: metas, by_key, by_clause, executable_indices }
}

pub fn run_dag_path_jump_plan(spec: &DagJumpPlanScenario, simulate_broken: bool) -> ScenarioReport {
    let dag = build_catalog(&spec.paths);
    let path_hits: Vec<usize> = spec.paths.iter().map(|p| p.hits).collect();
    let path_exhausted: Vec<bool> = if simulate_broken {
        vec![false; spec.paths.len()]
    } else {
        spec.paths.iter().map(|p| p.exhausted || p.terminal == "exec_error").collect()
    };

    let parent = ClassIdentity {
        scenario_config_id: "virtual".into(),
        clause_id: spec.parent_clause.clone(),
        path_signature: spec.parent_sig,
        guard_vector: spec.parent_guard_vector.clone(),
    };
    let parent_idx = dag.path_index(&spec.parent_clause, spec.parent_sig).expect("parent path must exist");

    let empty = BTreeSet::new();
    let mut rng_near = random_stream(spec.rng_seed, "near", 1);
    let mut near_plan = dag.plan_near_jump(&parent, &path_hits, &path_exhausted, &empty, &empty, &mut rng_near);
    if simulate_broken {
        near_plan.reverse();
    }

    let mut unvisited_exh = BTreeSet::new();
    unvisited_exh.insert((parent_idx, spec.parent_guard_vector.clone()));
    let mut rng_near_exh = random_stream(spec.rng_seed, "near_exh", 2);
    let near_plan_exh = if simulate_broken {
        dag.plan_near_jump(&parent, &path_hits, &path_exhausted, &empty, &empty, &mut rng_near_exh)
    } else {
        dag.plan_near_jump(&parent, &path_hits, &path_exhausted, &unvisited_exh, &empty, &mut rng_near_exh)
    };

    let mut rng_far = random_stream(spec.rng_seed, "far", 3);
    let mut far_plan = dag.plan_far_jump(&parent, &path_hits, &path_exhausted, &empty, &mut rng_far);
    if simulate_broken {
        far_plan.reverse();
    }

    // Isolate cross-clause light (<=128) vs heavy (>128) by marking op_b visited.
    let mut hits_cross = path_hits.clone();
    if let Some(op_b_idx) = dag.path_index("op_b", 200) {
        hits_cross[op_b_idx] = 1;
    }
    let mut rng_cross = random_stream(spec.rng_seed, "far_cross", 4);
    let mut far_cross_plan = dag.plan_far_jump(&parent, &hits_cross, &path_exhausted, &empty, &mut rng_cross);
    if simulate_broken {
        far_cross_plan.reverse();
    }

    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!("{:<10} | {:<4} | {:<36} | {:<10} | {:>5}", "phase", "rank", "step_kind", "clause", "sig"));
    trace.push(format!("{:-<10}-+-{:-<4}-+-{:-<36}-+-{:-<10}-+-{:-<5}", "", "", "", "", ""));
    for (phase, plan) in [("near", &near_plan), ("far", &far_plan), ("far_cross", &far_cross_plan)] {
        for (i, st) in plan.iter().enumerate() {
            let m = &dag.paths[st.path_index()];
            trace.push(format!("{:<10} | {:<4} | {:<36} | {:<10} | {:>5}", phase, i + 1, st.kind(), m.clause_id, m.signature));
        }
    }

    let sig_of = |step: &PathJumpStep| dag.paths[step.path_index()].signature;
    let mut checks = Vec::new();

    // 1. Near tier 1: same-path 1..2 guard flip first
    let near_first_ok = matches!(
        near_plan.first(),
        Some(PathJumpStep::SamePathGuardFlip {
            path_index,
            min_dist: 1,
            max_dist: 2,
            only_unvisited: true,
            ..
        }) if *path_index == parent_idx
    );
    checks.push(CheckRow {
        rule: "near_tier1_same_path_flip".into(),
        expected: "SamePathGuardFlip(1..=2, unvisited)".into(),
        actual: format!("{:?}", near_plan.first().map(|s| (s.kind(), sig_of(s)))),
        passed: near_first_ok,
    });

    // 2. Near tier 2: same-clause same-terminal smaller guard diff (101 before 102)
    let pos_101 = near_plan.iter().position(|s| sig_of(s) == 101 && s.kind() == "same_clause_near_sibling_path");
    let pos_102 = near_plan.iter().position(|s| sig_of(s) == 102 && s.kind() == "same_clause_near_sibling_path");
    let near_sib_ok = matches!((pos_101, pos_102), (Some(a), Some(b)) if a < b);
    checks.push(CheckRow {
        rule: "near_tier2_closest_sibling_first".into(),
        expected: "pos(sig=101) < pos(sig=102)".into(),
        actual: format!("pos(101)={pos_101:?}, pos(102)={pos_102:?}"),
        passed: near_sib_ok,
    });

    // 3. Near tier 3: same-family unvisited (op_b sig=200) before visited sibling (sig=104)
    let pos_200 = near_plan.iter().position(|s| sig_of(s) == 200 && s.kind() == "related_family_unvisited_near_path");
    let pos_104 = near_plan.iter().position(|s| sig_of(s) == 104);
    let near_fam_ok = matches!((pos_102, pos_200, pos_104), (Some(a), Some(b), Some(c)) if a < b && b < c);
    checks.push(CheckRow {
        rule: "near_tier3_family_before_visited".into(),
        expected: "pos(102) < pos(200) < pos(104)".into(),
        actual: format!("102={pos_102:?}, 200={pos_200:?}, 104={pos_104:?}"),
        passed: near_fam_ok,
    });

    // 4. Exhausted & unvisited_near_exhausted strictly filtered
    let has_exhausted = near_plan.iter().chain(&far_plan).any(|s| matches!(sig_of(s), 105 | 400));
    let has_suppressed_flip = near_plan_exh.iter().any(|s| s.kind() == "same_path_guard_flip_1_2_new");
    checks.push(CheckRow {
        rule: "exhausted_and_unvisited_flip_filtered".into(),
        expected: "has_exhausted=false, suppressed=false".into(),
        actual: format!("has_exhausted={has_exhausted}, suppressed={has_suppressed_flip}"),
        passed: !has_exhausted && !has_suppressed_flip,
    });

    // 5. Far tier 1: diff-terminal (sig=103 trap) before same-terminal (sig=102)
    let far_pos_103 = far_plan.iter().position(|s| sig_of(s) == 103 && s.kind() == "same_clause_unvisited_far_path");
    let far_pos_102 = far_plan.iter().position(|s| sig_of(s) == 102 && s.kind() == "same_clause_unvisited_far_path");
    let far_t1_ok = matches!((far_pos_103, far_pos_102), (Some(0), Some(1)));
    checks.push(CheckRow {
        rule: "far_tier1_diff_terminal_first".into(),
        expected: "pos(103)=0, pos(102)=1".into(),
        actual: format!("pos(103)={far_pos_103:?}, pos(102)={far_pos_102:?}"),
        passed: far_t1_ok,
    });

    // 6. Far tier 2: >=3 guard flip after tier 1
    let far_pos_ge3 = far_plan.iter().position(|s| {
        matches!(s, PathJumpStep::SamePathGuardFlip { min_dist: 3, only_unvisited: true, .. })
    });
    let far_t2_ok = matches!((far_pos_102, far_pos_ge3), (Some(a), Some(b)) if b > a);
    checks.push(CheckRow {
        rule: "far_tier2_ge3_guard_flip".into(),
        expected: "pos(ge3_flip) > pos(102)".into(),
        actual: format!("pos(102)={far_pos_102:?}, pos(ge3)={far_pos_ge3:?}"),
        passed: far_t2_ok,
    });

    // 7. Far tier 3: cross-clause light path (<=128, sig=300) strictly before heavy (>128, sig=301)
    let pos_light = far_cross_plan.iter().position(|s| sig_of(s) == 300 && s.kind() == "cross_clause_unvisited_far_path");
    let pos_heavy = far_cross_plan.iter().position(|s| sig_of(s) == 301 && s.kind() == "cross_clause_unvisited_far_path");
    let light_before_heavy = matches!((pos_light, pos_heavy), (Some(a), Some(b)) if a < b);
    checks.push(CheckRow {
        rule: "far_tier3_light_before_heavy".into(),
        expected: "pos(300)<=128 < pos(301)>128".into(),
        actual: format!("pos(300)={pos_light:?}, pos(301)={pos_heavy:?}"),
        passed: light_before_heavy,
    });

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}

#[derive(Debug, Deserialize)]
pub struct SemanticPriorScenario {
    pub name: String,
    pub description: String,
    pub window_size: usize,
    pub alpha: f64,
    pub beta: f64,
    pub high_class: String,
    pub low_class: String,
    pub productive_gains: Vec<f64>,
    pub stagnant_gains: Vec<f64>,
    pub recovery_gains: Vec<f64>,
}

fn parse_prior_class(name: &str) -> SemanticPriorClass {
    match name {
        "exception_trap" => SemanticPriorClass::ExceptionTrap,
        "privilege_csr" => SemanticPriorClass::PrivilegeCsr,
        "atomic_rmw" => SemanticPriorClass::AtomicRmw,
        "memory_ptw" => SemanticPriorClass::MemoryPtw,
        "float_vector" => SemanticPriorClass::FloatVector,
        "control_flow" => SemanticPriorClass::ControlFlow,
        _ => SemanticPriorClass::PlainAlu,
    }
}

pub fn run_semantic_prior(spec: &SemanticPriorScenario, simulate_broken: bool) -> ScenarioReport {
    let high = parse_prior_class(&spec.high_class);
    let low = parse_prior_class(&spec.low_class);

    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!("{:<24} | {:<15} | {:>8} | {:>8} | {:>8}", "phase", "class", "prior", "eff", "weight"));
    trace.push(format!("{:-<24}-+-{:-<15}-+-{:-<8}-+-{:-<8}-+-{:-<8}", "", "", "", "", ""));

    let mut checks = Vec::new();

    // 1. 7-tier strict static ordering
    let weights: Vec<f64> = SemanticPriorClass::ALL.iter().map(|c| c.prior_weight()).collect();
    let strict_mono = weights.windows(2).all(|w| w[0] > w[1]);
    checks.push(CheckRow {
        rule: "static_7tier_strict_monotonic".into(),
        expected: "3.0 > 2.5 > ... > 1.0".into(),
        actual: format!("{weights:?}"),
        passed: strict_mono,
    });

    let mut tracker = SemanticPriorTracker::with_params(true, spec.window_size, spec.alpha, spec.beta);
    let cold_eff_all_one = SemanticPriorClass::ALL
        .iter()
        .all(|&c| (tracker.efficiency_multiplier(c) - 1.0).abs() < 1e-12);
    trace.push(format!(
        "{:<24} | {:<15} | {:>8.2} | {:>8.3} | {:>8.3}",
        "cold_start",
        high.as_str(),
        high.prior_weight(),
        tracker.efficiency_multiplier(high),
        tracker.weight(high)
    ));
    checks.push(CheckRow {
        rule: "cold_start_eff_eq_one".into(),
        expected: "all 7 classes eff == 1.0".into(),
        actual: format!("{cold_eff_all_one}"),
        passed: cold_eff_all_one,
    });

    // 2. Productive low-prior vs stagnant high-prior
    for &g in &spec.productive_gains {
        tracker.record(low, g);
    }
    for &g in &spec.stagnant_gains {
        tracker.record(high, g);
    }
    let (low_w, high_eff, high_w) = if simulate_broken {
        // Broken baseline: no Laplace smoothing -> 0 gain drops eff to 0.0; static-only ignores overtake
        (low.prior_weight(), 0.0, high.prior_weight())
    } else {
        (tracker.weight(low), tracker.efficiency_multiplier(high), tracker.weight(high))
    };
    trace.push(format!(
        "{:<24} | {:<15} | {:>8.2} | {:>8.3} | {:>8.3}",
        "after_saturation",
        low.as_str(),
        low.prior_weight(),
        tracker.efficiency_multiplier(low),
        low_w
    ));
    trace.push(format!(
        "{:<24} | {:<15} | {:>8.2} | {:>8.3} | {:>8.3}",
        "after_saturation",
        high.as_str(),
        high.prior_weight(),
        high_eff,
        high_w
    ));

    checks.push(CheckRow {
        rule: "stagnant_floor_strictly_positive".into(),
        expected: "eff(high) > 0.0 && < 1.0".into(),
        actual: format!("{high_eff:.4}"),
        passed: high_eff > 0.0 && high_eff < 1.0,
    });
    checks.push(CheckRow {
        rule: "dynamic_overtake_low_over_high".into(),
        expected: "weight(low) > weight(high)".into(),
        actual: format!("{low_w:.3} vs {high_w:.3}"),
        passed: low_w > high_w,
    });

    // 3. Recovery via FIFO eviction
    for &g in &spec.recovery_gains {
        tracker.record(high, g);
    }
    let (win_len, win_delta) = tracker.window_stats(high);
    let rebound_w = if simulate_broken { high_w } else { tracker.weight(high) };
    trace.push(format!(
        "{:<24} | {:<15} | {:>8.2} | {:>8.3} | {:>8.3}",
        "after_fifo_recovery",
        high.as_str(),
        high.prior_weight(),
        tracker.efficiency_multiplier(high),
        rebound_w
    ));
    checks.push(CheckRow {
        rule: "fifo_window_rebound".into(),
        expected: format!("win_len=={} && weight > {:.2}", spec.window_size, low_w),
        actual: format!("win=({win_len}, {win_delta:.1}), weight={rebound_w:.3}"),
        passed: win_len == spec.window_size && rebound_w > low_w,
    });

    // 4. Disabled returns exact 1.0 (in simulate_broken, leave enabled=true so weights diverge from 1.0)
    let mut disabled = SemanticPriorTracker::new(simulate_broken);
    disabled.record(high, 5.0);
    disabled.record(low, 0.0);
    let all_unit = SemanticPriorClass::ALL.iter().all(|&c| (disabled.weight(c) - 1.0).abs() < 1e-12);
    checks.push(CheckRow {
        rule: "disabled_returns_unit_weight".into(),
        expected: "all 7 classes weight == 1.0".into(),
        actual: format!("{all_unit}"),
        passed: all_unit,
    });

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}
