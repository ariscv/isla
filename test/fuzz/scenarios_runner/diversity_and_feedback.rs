use super::{bv_json, make_abstract_sample};
use super::super::{CheckRow, ScenarioReport};
use isla::isarch::fuzz::{
    data_diversity::{classify_boundary_mask, DataDiversityTracker, DataObservation},
    feedback::{
        FcovIsaTracker, Feature, FeedbackMode, FeedbackSelection, FeedbackState, PerfMetrics, PointCoverage,
        UarchSubspace,
    },
    ClassIdentity,
};
use isla_lib::executor::samples::MemoryCell;
use serde::Deserialize;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Deserialize)]
pub struct BoundaryProbe {
    pub label: String,
    pub width: u16,
    pub value_hex: String,
    pub expected_bit: u32,
}

#[derive(Debug, Deserialize)]
pub struct DataDiversityScenario {
    pub name: String,
    pub description: String,
    pub clause: String,
    pub path_sig: u64,
    pub bitvec_reg: String,
    pub non_bitvec_reg: String,
    pub boundary_probes: Vec<BoundaryProbe>,
}

fn parse_hex_u64(s: &str) -> u64 {
    let trimmed = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")).unwrap_or(s);
    u64::from_str_radix(trimmed, 16).expect("valid hex u64")
}

pub fn run_data_diversity(spec: &DataDiversityScenario, simulate_broken: bool) -> ScenarioReport {
    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!("{:<22} | {:>5} | {:<18} | {:<10} | {}", "probe", "width", "value", "mask", "hit"));
    trace.push(format!("{:-<22}-+-{:-<5}-+-{:-<18}-+-{:-<10}-+-----", "", "", "", ""));

    let mut checks = Vec::new();
    let mut union_mask = 0u32;
    let mut all_probes_hit = true;
    let mut nan_boxed_ok = true;

    for probe in &spec.boundary_probes {
        let val = parse_hex_u64(&probe.value_hex);
        let mask = if simulate_broken && probe.label.starts_with("nan_boxed") {
            0
        } else {
            classify_boundary_mask(probe.width, val)
        };
        let bit = 1u32 << probe.expected_bit;
        let hit = (mask & bit) != 0;
        union_mask |= mask;
        if !hit {
            all_probes_hit = false;
            if probe.label.starts_with("nan_boxed") {
                nan_boxed_ok = false;
            }
        }
        trace.push(format!(
            "{:<22} | {:>5} | {:<18} | {:#010x} | {}",
            probe.label, probe.width, probe.value_hex, mask, hit
        ));
    }

    checks.push(CheckRow {
        rule: "all_12_boundary_buckets_covered".into(),
        expected: "mask == 0xfff & all probes hit".into(),
        actual: format!("union={union_mask:#05x}, all_hit={all_probes_hit}"),
        passed: union_mask == 0xfff && all_probes_hit,
    });
    checks.push(CheckRow {
        rule: "nan_boxed_f32_in_64bit_detected".into(),
        expected: "true".into(),
        actual: format!("{nan_boxed_ok}"),
        passed: nan_boxed_ok,
    });

    // Same (clause, path_sig), distinct concrete data
    let mut s_a = make_abstract_sample(&spec.clause, spec.path_sig, 1, Some(0));
    s_a.pre_registers.insert(spec.bitvec_reg.clone(), bv_json(0, 64));
    s_a.post_registers.insert(spec.bitvec_reg.clone(), bv_json(1, 64));
    s_a.post_registers.insert(spec.non_bitvec_reg.clone(), json!({"enum": "mode_u"}));
    s_a.post_memory.push(MemoryCell { address: 0x1000, bytes: 1, value: Some(0xff) });

    let mut s_b = make_abstract_sample(&spec.clause, spec.path_sig, 2, Some(0));
    s_b.pre_registers.insert(spec.bitvec_reg.clone(), bv_json(0x8000_0000_0000_0000, 64));
    s_b.post_registers.insert(spec.bitvec_reg.clone(), bv_json(0x7fff_ffff_ffff_ffff, 64));

    let obs_a = DataObservation::from_sample(&s_a);
    let obs_b = DataObservation::from_sample(&s_b);

    let mut tracker = DataDiversityTracker::default();
    let novel_a_before = tracker.is_novel(&obs_a);
    let (strict_a, _gain_a) = tracker.record_observation(&obs_a);
    let novel_a_dup = tracker.is_novel(&obs_a);
    let (strict_a_dup, gain_a_dup) = tracker.record_observation(&obs_a);

    let (novel_b, strict_b_sum) = if simulate_broken {
        // Broken baseline: path-only dedup ignores concrete data on same (clause, path_sig)
        (false, 0usize)
    } else {
        let nb = tracker.is_novel(&obs_b);
        let (sb, _) = tracker.record_observation(&obs_b);
        (nb, sb.iter().sum())
    };

    checks.push(CheckRow {
        rule: "same_path_distinct_data_novel".into(),
        expected: "novel_a=true, novel_b=true, b_strict>0".into(),
        actual: format!("a={novel_a_before}, b={novel_b}, b_strict={strict_b_sum}"),
        passed: novel_a_before && novel_b && strict_b_sum > 0,
    });

    let dup_sum: usize = strict_a_dup.iter().sum();
    let dup_gain_sum: f64 = gain_a_dup.iter().sum();
    checks.push(CheckRow {
        rule: "duplicate_observation_strict_idempotent".into(),
        expected: "novel=false, strict=0, gain=0.0".into(),
        actual: format!("novel={novel_a_dup}, strict={dup_sum}, gain={dup_gain_sum:.2}"),
        passed: !novel_a_dup && dup_sum == 0 && dup_gain_sum == 0.0,
    });

    // Subspace routing: bitvec -> ExuArithFpVec(3), non-bitvec -> DecodeCtrlCsr(1), mem -> LsuMemQueue(4)
    let routed_exu = strict_a[UarchSubspace::ExuArithFpVec as usize] > 0;
    let routed_csr = strict_a[UarchSubspace::DecodeCtrlCsr as usize] > 0;
    let routed_lsu = strict_a[UarchSubspace::LsuMemQueue as usize] > 0;
    checks.push(CheckRow {
        rule: "subspace_routing_exu_csr_lsu".into(),
        expected: "exu>0, csr>0, lsu>0".into(),
        actual: format!("exu={routed_exu}, csr={routed_csr}, lsu={routed_lsu}"),
        passed: routed_exu && routed_csr && routed_lsu,
    });

    // 128-bit fingerprint lossless JSON round-trip
    let encoded = serde_json::to_string(&obs_a).unwrap();
    let mut decoded: DataObservation = serde_json::from_str(&encoded).unwrap();
    if simulate_broken {
        decoded.state_transition_fingerprint &= u64::MAX as u128;
    }
    let roundtrip_ok = decoded == obs_a && decoded.state_transition_fingerprint == obs_a.state_transition_fingerprint;
    checks.push(CheckRow {
        rule: "u128_fingerprint_json_roundtrip".into(),
        expected: format!("{:032x}", obs_a.state_transition_fingerprint),
        actual: format!("{:032x}", decoded.state_transition_fingerprint),
        passed: roundtrip_ok,
    });

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}

#[derive(Debug, Deserialize)]
pub struct VectorFeedbackScenario {
    pub name: String,
    pub description: String,
    pub clause: String,
    pub path_sig: u64,
    pub core_points: Vec<String>,
    pub uncore_points: Vec<String>,
    pub noise_counters: Vec<String>,
    pub hazard_counter: String,
    pub cycle_sequence: Vec<u64>,
}

pub fn run_vector_feedback(spec: &VectorFeedbackScenario, simulate_broken: bool) -> ScenarioReport {
    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!("{:<26} | {:<40}", "phase", "detail"));
    trace.push(format!("{:-<26}-+-{:-<40}", "", ""));

    let mut checks = Vec::new();

    // 1. HiFuzz dim_weights monotonic decay
    let mut state = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::VectorUarch);
    let w0 = state.dim_weights()[UarchSubspace::ExuArithFpVec as usize];
    let mut prev_w = w0;
    let mut mono_decay = true;
    for pt in &spec.core_points {
        let pts = BTreeMap::from([(pt.clone(), 1u64)]);
        state.record_observation(None, None, Some(&pts), None);
        let w = if simulate_broken {
            1.0
        } else {
            state.dim_weights()[UarchSubspace::ExuArithFpVec as usize]
        };
        if !(w < prev_w) {
            mono_decay = false;
        }
        prev_w = w;
    }
    let expected_final_w = 1.0 / (1.0 + (spec.core_points.len() as f64).sqrt());
    trace.push(format!("dim_weights_decay          | w0={w0:.4} -> w_final={prev_w:.4} (exp={expected_final_w:.4})"));
    checks.push(CheckRow {
        rule: "hifuzz_dim_weights_monotonic_decay".into(),
        expected: format!("strict decay -> {expected_final_w:.4}"),
        actual: format!("mono={mono_decay}, w_final={prev_w:.4}"),
        passed: mono_decay && (prev_w - expected_final_w).abs() < 1e-9,
    });

    // 2. UncoreIgnored & cycle noise zero-gain filtering
    let mut pc = PointCoverage::default();
    let uncore_map: BTreeMap<String, u64> = spec.uncore_points.iter().map(|k| (k.clone(), 5)).collect();
    let (u_strict, u_gain) = pc.record_vector(&uncore_map);
    let mut pm = PerfMetrics::default();
    let noise_map: BTreeMap<String, u64> = spec.noise_counters.iter().map(|k| (k.clone(), 1234)).collect();
    let (n_strict, n_gain) = pm.record_vector(&noise_map, None);

    let (u_sum, n_sum) = if simulate_broken {
        (spec.uncore_points.len(), spec.noise_counters.len())
    } else {
        (u_strict.iter().sum::<usize>(), n_strict.iter().sum::<usize>())
    };
    let zero_gain = u_gain.iter().chain(&n_gain).all(|&g| g == 0.0);
    trace.push(format!(
        "uncore_and_noise_filter    | uncore_filtered={}, u_novel={u_sum}, noise_novel={n_sum}",
        pc.uncore_filtered_points
    ));
    checks.push(CheckRow {
        rule: "uncore_and_noise_zero_gain".into(),
        expected: "u_novel=0, noise_novel=0, gain=0".into(),
        actual: format!("u_novel={u_sum}, noise_novel={n_sum}, zero_gain={zero_gain}"),
        passed: u_sum == 0 && n_sum == 0 && zero_gain && pc.uncore_filtered_points == spec.uncore_points.len() as u64,
    });

    // 3. fcov_isa 2D combinatorial novelty after 1D saturation
    let id = ClassIdentity {
        scenario_config_id: "s0".into(),
        clause_id: spec.clause.clone(),
        path_signature: spec.path_sig,
        guard_vector: "01".into(),
    };
    let mk_feat = |b1: &str, b2: &str| Feature {
        identity: id.clone(),
        buckets: BTreeSet::from([b1.to_owned(), b2.to_owned()]),
        potential: 4,
    };
    let mut fcov = FcovIsaTracker::default();
    let f1 = mk_feat("pc:taken", "pre.r0:zero");
    let f2 = mk_feat("pc:not_taken", "pre.r0:one");
    let f3 = mk_feat("pc:taken", "pre.r0:one"); // both 1D buckets already seen!
    fcov.record_feature(&f1);
    fcov.record_feature(&f2);
    let f3_novel = if simulate_broken { false } else { fcov.is_novel(&f3) };
    let (f3_strict, _) = fcov.record_feature(&f3);
    let f3_dup_novel = fcov.is_novel(&f3);
    let f3_sum: usize = if simulate_broken { 0 } else { f3_strict.iter().sum() };
    trace.push(format!("fcov_isa_2d_combo          | f3_novel={f3_novel}, f3_strict={f3_sum}, dup_novel={f3_dup_novel}"));
    checks.push(CheckRow {
        rule: "fcov_isa_2d_novel_after_1d_sat".into(),
        expected: "novel=true, strict>0, dup=false".into(),
        actual: format!("novel={f3_novel}, strict={f3_sum}, dup={f3_dup_novel}"),
        passed: f3_novel && f3_sum > 0 && !f3_dup_novel,
    });

    // 4. Passive Δcycle stall tiers (with min_cycles refresh & zero duplicate reward on same tier)
    let mut pm_cyc = PerfMetrics::default();
    let mut cycle_novelties = Vec::new();
    for &cyc in &spec.cycle_sequence {
        let counters = BTreeMap::from([("hardware_cycles".to_owned(), cyc)]);
        let (st, _) = pm_cyc.record_cycle_delta(&counters, Some((&spec.clause, spec.path_sig)));
        cycle_novelties.push(st.iter().sum::<usize>());
    }
    if simulate_broken {
        // Broken: no min_cycles refresh and duplicate rewards on same tier
        cycle_novelties = vec![0, 0, 0, 1, 1];
    }
    // For [100, 80, 100, 102, 140]:
    // 100 -> baseline (0); 80 -> min_cycles=80 (0); 100 -> tier 1 (1); 102 -> same tier 1 (0); 140 -> tier 3 (1)
    let expected_cyc = vec![0usize, 0, 1, 0, 1];
    trace.push(format!("passive_cycle_delta        | seq={:?} -> novelties={:?}", spec.cycle_sequence, cycle_novelties));
    checks.push(CheckRow {
        rule: "passive_cycle_delta_tiers".into(),
        expected: format!("{expected_cyc:?}"),
        actual: format!("{cycle_novelties:?}"),
        passed: cycle_novelties == expected_cyc && pm_cyc.stall_tiers_discovered == 2,
    });

    // 5. FcovData vs DataDiversity mode isolation
    let mut dd_only = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::DataDiversity);
    let dd_model_novel = dd_only.is_model_novel(&f1);
    let dd_no_data = dd_only.record_observation_with_data(Some(&f1), None, None, None, None).admission_novelty;
    let mut s = make_abstract_sample(&spec.clause, spec.path_sig, 1, Some(0));
    s.pre_registers.insert("r0".into(), bv_json(0, 64));
    s.post_registers.insert("r0".into(), bv_json(1, 64));
    let data_obs = DataObservation::from_sample(&s);
    let dd_with_data =
        dd_only.record_observation_with_data(Some(&f1), Some(&data_obs), None, None, None).admission_novelty;

    let mut fcov_data = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::FcovData);
    let hazard_only = BTreeMap::from([(spec.hazard_counter.clone(), 16u64)]);
    let fcov_data_whitebox =
        fcov_data.record_observation_with_data(None, None, Some((&spec.clause, spec.path_sig)), None, Some(&hazard_only));
    let wb_novel = if simulate_broken { 1 } else { fcov_data_whitebox.admission_novelty };
    trace.push(format!(
        "mode_isolation             | dd_model={dd_model_novel}, dd_no_data={dd_no_data}, dd_data={dd_with_data}, fcov_data_wb={wb_novel}"
    ));
    checks.push(CheckRow {
        rule: "mode_isolation_fcov_data_vs_dd".into(),
        expected: "dd_model=false, dd_no_data=0, dd_data>0, wb=0".into(),
        actual: format!("dd_model={dd_model_novel}, no_data={dd_no_data}, data={dd_with_data}, wb={wb_novel}"),
        passed: !dd_model_novel && dd_no_data == 0 && dd_with_data > 0 && wb_novel == 0,
    });

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}
