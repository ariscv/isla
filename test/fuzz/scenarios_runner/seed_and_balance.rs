use super::{build_resident_paths_simple, unique_temp_dir};
use super::super::{CheckRow, ScenarioReport};
use isla::isarch::fuzz::{
    balance::{AutoBalancer, BalancerCore, DutCpuParallelismGuard, DynamicConcurrencyGate},
    order_lazy_seed_paths_in_scope, TargetScope,
};
use serde::Deserialize;
use std::{
    sync::{Arc, Barrier},
    thread,
};

#[derive(Debug, Deserialize)]
pub struct LazySeedPathSpec {
    pub clause: String,
    pub sig: u64,
    pub terminal: String,
}

#[derive(Debug, Deserialize)]
pub struct LazySeedScenario {
    pub name: String,
    pub description: String,
    pub target_scope: Vec<String>,
    pub class_limit: usize,
    pub paths: Vec<LazySeedPathSpec>,
    pub expected_full_sigs: Vec<u64>,
    pub expected_limited_sigs: Vec<u64>,
}

pub fn run_lazy_seed_ordering(spec: &LazySeedScenario, simulate_broken: bool) -> ScenarioReport {
    let simple: Vec<(String, u64, String)> =
        spec.paths.iter().map(|p| (p.clause.clone(), p.sig, p.terminal.clone())).collect();
    let resident_paths = build_resident_paths_simple(&simple);
    let scope = TargetScope::from_specs(&spec.target_scope).unwrap();

    let (full_sigs, limited_sigs) = if simulate_broken {
        // Broken: insertion order without ascending clause size or Normal-first layering
        let naive: Vec<u64> = spec
            .paths
            .iter()
            .filter(|p| scope.matches_clause(&p.clause) && p.terminal != "exec_error")
            .map(|p| p.sig)
            .collect();
        let lim: Vec<u64> = naive.iter().copied().take(spec.class_limit).collect();
        (naive, lim)
    } else {
        let full_idx = order_lazy_seed_paths_in_scope(&resident_paths, None, &scope);
        let lim_idx = order_lazy_seed_paths_in_scope(&resident_paths, Some(spec.class_limit), &scope);
        (
            full_idx.into_iter().map(|i| resident_paths[i].signature).collect(),
            lim_idx.into_iter().map(|i| resident_paths[i].signature).collect(),
        )
    };

    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!("full_order_sigs    = {full_sigs:?}"));
    trace.push(format!("limited_order_sigs = {limited_sigs:?}"));

    let mut checks = Vec::new();
    let exec_err_sigs: Vec<u64> =
        spec.paths.iter().filter(|p| p.terminal == "exec_error").map(|p| p.sig).collect();
    let no_exec_err = exec_err_sigs.iter().all(|s| !full_sigs.contains(s));
    checks.push(CheckRow {
        rule: "exec_error_paths_excluded".into(),
        expected: "none in output".into(),
        actual: format!("excluded={no_exec_err}"),
        passed: no_exec_err,
    });

    checks.push(CheckRow {
        rule: "ascending_clause_size_and_normal_first".into(),
        expected: format!("{:?}", spec.expected_full_sigs),
        actual: format!("{full_sigs:?}"),
        passed: full_sigs == spec.expected_full_sigs,
    });

    checks.push(CheckRow {
        rule: "class_limit_fair_truncation".into(),
        expected: format!("{:?}", spec.expected_limited_sigs),
        actual: format!("{limited_sigs:?}"),
        passed: limited_sigs == spec.expected_limited_sigs,
    });

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}

#[derive(Debug, Deserialize)]
pub struct AutobalanceScenario {
    pub name: String,
    pub description: String,
    pub core_budget: usize,
    pub host_total_cpus: usize,
    pub host_busy_cores: f64,
    pub self_busy_cores: f64,
    pub min_cpu_percent_floor: f64,
    pub preempted_obs_cores: f64,
    pub waste_budget: usize,
    pub gate_initial_limit: usize,
    pub gate_shrink_limit: usize,
    pub guard_min_cpu_percent: f64,
}

pub fn run_autobalance_and_gates(spec: &AutobalanceScenario, simulate_broken: bool) -> ScenarioReport {
    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!("{:<26} | {:<44}", "phase", "detail"));
    trace.push(format!("{:-<26}-+-{:-<44}", "", ""));

    let mut checks = Vec::new();

    // 1. Budget conservation & non-yielding under external host contention
    let mut core = BalancerCore::new_auto(spec.core_budget, None, None, None);
    core.record_host_sample(spec.host_total_cpus, spec.host_busy_cores, spec.self_busy_cores);
    let eff_budget = if simulate_broken { spec.core_budget / 2 } else { core.effective_budget() };
    let conserved = core.target_producers() + core.target_workers() <= spec.core_budget;
    trace.push(format!(
        "non_yielding_budget        | user={}, effective={}, p={}, w={}",
        spec.core_budget,
        eff_budget,
        core.target_producers(),
        core.target_workers()
    ));
    checks.push(CheckRow {
        rule: "budget_conserved_and_non_yielding".into(),
        expected: format!("eff=={}, p+w<={}", spec.core_budget, spec.core_budget),
        actual: format!("eff={eff_budget}, conserved={conserved}"),
        passed: eff_budget == spec.core_budget && conserved,
    });

    // 2. Nominal core floor protection (min_cpu_percent = 350% -> >= 4 cores/worker)
    let mut floor_core = BalancerCore::new_auto(spec.core_budget, Some(spec.min_cpu_percent_floor), None, None);
    for _ in 0..16 {
        floor_core.record_produce_with_cores(0.1, Some(0.2), 4, 0);
        floor_core.record_execute_with_cores(1.0, Some(spec.preempted_obs_cores), 4, 0);
    }
    let min_w_cores = (spec.min_cpu_percent_floor / 100.0).ceil();
    let nominal_load = if simulate_broken {
        (spec.core_budget as f64) * 2.0
    } else {
        (floor_core.target_producers() as f64) + (floor_core.target_workers() as f64) * min_w_cores
    };
    trace.push(format!(
        "nominal_core_floor         | p={}, w={}, min_w_cores={min_w_cores}, load={nominal_load:.1}",
        floor_core.target_producers(),
        floor_core.target_workers()
    ));
    checks.push(CheckRow {
        rule: "nominal_core_floor_no_oversubscribe".into(),
        expected: format!("load <= {:.1}", spec.core_budget as f64),
        actual: format!("{nominal_load:.1}"),
        passed: nominal_load <= (spec.core_budget as f64) + 1e-9,
    });

    // 3. Waste accounting & smooth step size (max_step = (budget/8).clamp(1, 4))
    let mut waste_core = BalancerCore::new_auto(spec.waste_budget, None, Some(2), Some(spec.waste_budget - 2));
    let mut max_observed_step = 0usize;
    let mut prev_p = waste_core.target_producers();
    for _ in 0..24 {
        waste_core.record_produce_waste(4.0);
        if let Some((np, _)) = waste_core.record_produce_with_cores(0.1, None, 0, 8) {
            max_observed_step = max_observed_step.max(np.abs_diff(prev_p));
            prev_p = np;
        }
        if let Some((np, _)) = waste_core.record_execute_with_cores(0.2, None, 0, 8) {
            max_observed_step = max_observed_step.max(np.abs_diff(prev_p));
            prev_p = np;
        }
    }
    let max_allowed_step = (spec.waste_budget / 8).clamp(1, 4);
    let final_p = waste_core.target_producers();
    let final_w = waste_core.target_workers();
    trace.push(format!(
        "waste_and_smooth_step      | p: 2 -> {final_p}, w={final_w}, max_step={max_observed_step} (cap={max_allowed_step})"
    ));
    checks.push(CheckRow {
        rule: "waste_accounting_and_smooth_step".into(),
        expected: format!("p>2, step<={max_allowed_step}, p+w=={}", spec.waste_budget),
        actual: format!("p={final_p}, step={max_observed_step}, sum={}", final_p + final_w),
        passed: final_p > 2 && max_observed_step <= max_allowed_step && final_p + final_w == spec.waste_budget,
    });

    // 4. DynamicConcurrencyGate excess-only shrink + close() wakeup
    let gate = DynamicConcurrencyGate::new(spec.gate_initial_limit);
    let mut p1 = gate.acquire().unwrap();
    let mut p2 = gate.acquire().unwrap();
    let mut p3 = gate.acquire().unwrap();
    gate.set_limit(spec.gate_shrink_limit);
    let r1 = p1.release_if_excess();
    let r2 = p2.release_if_excess();
    let r3 = if simulate_broken { true } else { p3.release_if_excess() };
    let active_after_shrink = gate.active();

    let barrier = Arc::new(Barrier::new(2));
    let gate_bg = Arc::clone(&gate);
    let barrier_bg = Arc::clone(&barrier);
    let handle = thread::spawn(move || {
        barrier_bg.wait();
        gate_bg.acquire().is_none()
    });
    barrier.wait();
    thread::sleep(std::time::Duration::from_millis(15));
    gate.close();
    let woke_none = handle.join().unwrap();
    drop(p3);
    trace.push(format!(
        "gate_shrink_and_close      | rel=({r1},{r2},{r3}), active={active_after_shrink}, close_woke_none={woke_none}"
    ));
    checks.push(CheckRow {
        rule: "gate_excess_only_shrink_and_close".into(),
        expected: format!("rel=(true,true,false), active={}, close=true", spec.gate_shrink_limit),
        actual: format!("rel=({r1},{r2},{r3}), active={active_after_shrink}, close={woke_none}"),
        passed: r1 && r2 && !r3 && active_after_shrink == spec.gate_shrink_limit && woke_none,
    });

    // 5. DutCpuParallelismGuard 3-long-run rule
    let mut g_fail = DutCpuParallelismGuard::new(spec.guard_min_cpu_percent);
    let short_ok = g_fail.observe(1.0, Some(50.0)).is_ok();
    let long1_ok = g_fail.observe(4.0, Some(100.0)).is_ok();
    let long2_ok = g_fail.observe(4.0, Some(100.0)).is_ok();
    // In simulate_broken, misclassify 3rd run as short (wall=1.0s) so guard fails to trip
    let long3_wall = if simulate_broken { 1.0 } else { 4.0 };
    let long3_err = g_fail.observe(long3_wall, Some(100.0)).is_err();

    let mut g_pass = DutCpuParallelismGuard::new(spec.guard_min_cpu_percent);
    let pass_first = g_pass.observe(4.0, Some(spec.guard_min_cpu_percent + 50.0)).is_ok();
    let pass_later = (0..4).all(|_| g_pass.observe(4.0, Some(50.0)).is_ok());
    trace.push(format!("parallelism_guard          | 3rd_err={long3_err}, latched_pass={}", pass_first && pass_later));
    checks.push(CheckRow {
        rule: "parallelism_guard_3_long_runs_rule".into(),
        expected: "short/1/2=Ok, 3rd=Err, latched=true".into(),
        actual: format!("s={short_ok},1={long1_ok},2={long2_ok},3err={long3_err},latched={}", pass_first && pass_later),
        passed: short_ok && long1_ok && long2_ok && long3_err && pass_first && pass_later,
    });

    // 6. Control file hot reload + invalid TOML preserves old config
    let dir = unique_temp_dir("balance-ctrl");
    let ctrl = dir.join("control.toml");
    let ab = AutoBalancer::new_auto(spec.core_budget, None, None, None, Some(ctrl.clone()));
    std::fs::write(&ctrl, "producers = 3\nworkers = 5\n").unwrap();
    let reload1 = ab.poll_control_file(true);
    let t1 = (ab.target_producers(), ab.target_workers());
    // Write invalid TOML (mutually exclusive core_budget + producers); in simulate_broken, overwrite with valid (1,1)
    let second_toml = if simulate_broken {
        "# broken\nproducers = 1\nworkers = 1\n"
    } else {
        "core_budget = 16\nproducers = 2\n"
    };
    std::fs::write(&ctrl, second_toml).unwrap();
    let reload_bad = ab.poll_control_file(true);
    let t_after_bad = (ab.target_producers(), ab.target_workers());
    trace.push(format!("hot_reload_toml            | valid={reload1}->{t1:?}, bad={reload_bad}->{t_after_bad:?}"));
    checks.push(CheckRow {
        rule: "hot_reload_invalid_toml_preserves_old".into(),
        expected: "valid=true->(3,5), bad=false->(3,5)".into(),
        actual: format!("valid={reload1}->{t1:?}, bad={reload_bad}->{t_after_bad:?}"),
        passed: reload1 && t1 == (3, 5) && !reload_bad && t_after_bad == (3, 5),
    });

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}
