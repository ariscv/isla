use super::super::{CheckRow, ScenarioReport};
use isla::isarch::{
    fuzz::{
        feedback::FeedbackSelection,
        platform::observation::{
            compare, ComparisonScope, DifftestObservation, MismatchCategory, ObservedSideOutcome, RunStatus,
            SideObservation, SideStatus,
        },
        KnownBugPolicy, Oracle, ReplayScheduler, RoundProgress, Scheduler, StopProgress, ThreeWayOracle,
    },
    isa::{ExpectedOutcome, Privilege},
};
use serde::Deserialize;
use serde_json::json;
use std::time::{Duration, Instant};

#[derive(Debug, Deserialize)]
pub struct ThreeWayOracleScenario {
    pub name: String,
    pub description: String,
    pub dut_name: String,
    pub ref_name: String,
    pub trap_cause: u64,
    pub trap_tval: u64,
    pub unmodeled_location: String,
}

pub fn run_three_way_oracle(spec: &ThreeWayOracleScenario, simulate_broken: bool) -> ScenarioReport {
    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!("{:<30} | {:<42}", "case", "verdict"));
    trace.push(format!("{:-<30}-+-{:-<42}", "", ""));

    let mut checks = Vec::new();
    let oracle = ThreeWayOracle;

    // 1. Three-way Retired agreement
    let exp_ret = ExpectedOutcome::Retired {
        next_pc: 0x1004,
        post_privilege: Privilege::Machine,
        checks: Default::default(),
    };
    let dut_ret = SideObservation::new(&spec.dut_name, ObservedSideOutcome::Retired);
    let ref_ret = SideObservation::new(&spec.ref_name, ObservedSideOutcome::Retired);
    let cmp_ret = compare(&exp_ret, &dut_ret, &ref_ret);
    let obs_ret = DifftestObservation::from_sides(1, "agree".into(), Some(&exp_ret), dut_ret, ref_ret, RunStatus::Completed);
    let finding_ret = oracle.compare(&obs_ret);
    trace.push(format!("three_way_retired_agree        | cmp={cmp_ret:?}, finding={}", finding_ret.is_some()));
    checks.push(CheckRow {
        rule: "three_way_retired_agreement".into(),
        expected: "(ThreeWay, Both, true), finding=None".into(),
        actual: format!("{cmp_ret:?}, finding={}", finding_ret.is_some()),
        passed: cmp_ret == (ComparisonScope::ThreeWay, SideStatus::Both, true) && finding_ret.is_none(),
    });

    // 2. source_priv mismatch disagrees even when cause & tval match
    let exp_trap = ExpectedOutcome::SyncTrap {
        cause: spec.trap_cause,
        tval: Some(spec.trap_tval),
        partial_checks: Default::default(),
    };
    let mk_trap = |name: &str, src: Privilege| {
        SideObservation::new(
            name,
            ObservedSideOutcome::SyncTrap {
                cause: spec.trap_cause,
                tval: Some(spec.trap_tval),
                trap_priv: Some(Privilege::Machine),
                source_priv: Some(src),
            },
        )
    };
    let dut_priv = mk_trap(&spec.dut_name, Privilege::User);
    let ref_priv = mk_trap(&spec.ref_name, Privilege::Machine);
    let cmp_priv = if simulate_broken {
        (ComparisonScope::ThreeWay, SideStatus::Both, true)
    } else {
        compare(&exp_trap, &dut_priv, &ref_priv)
    };
    let mut obs_priv =
        DifftestObservation::from_sides(2, "priv".into(), Some(&exp_trap), dut_priv, ref_priv, RunStatus::Completed);
    obs_priv.evidence.insert("phase".into(), json!("execute"));
    let finding_priv = oracle.compare(&obs_priv);
    trace.push(format!("source_priv_mismatch           | cmp={cmp_priv:?}, finding={}", finding_priv.is_some()));
    checks.push(CheckRow {
        rule: "source_priv_mismatch_disagrees".into(),
        expected: "(ThreeWay, Neither, false), finding=Some".into(),
        actual: format!("{cmp_priv:?}, finding={}", finding_priv.is_some()),
        passed: cmp_priv == (ComparisonScope::ThreeWay, SideStatus::Neither, false) && finding_priv.is_some(),
    });

    // 3. Asymmetric Hang & AssertionCrash
    let mut asym_ok = true;
    for outcome in [
        ObservedSideOutcome::Hang,
        ObservedSideOutcome::AssertionCrash { reason: "abstract_assert_fail".into() },
    ] {
        let dut = SideObservation::new(&spec.dut_name, outcome);
        let reference = SideObservation::new(&spec.ref_name, ObservedSideOutcome::Retired);
        let cmp = compare(&exp_ret, &dut, &reference);
        let mut obs =
            DifftestObservation::from_sides(3, "asym".into(), Some(&exp_ret), dut, reference, RunStatus::Completed);
        obs.evidence.insert("phase".into(), json!("execute"));
        let f = oracle.compare(&obs);
        if cmp != (ComparisonScope::ThreeWay, SideStatus::Ref, false)
            || f.as_ref().is_none_or(|v| v["filtered"] != false)
        {
            asym_ok = false;
        }
    }
    trace.push(format!("hang_and_assertion_crash       | asym_ok={asym_ok}"));
    checks.push(CheckRow {
        rule: "hang_and_assertion_crash_disagree".into(),
        expected: "(ThreeWay, Ref, false) & unfiltered".into(),
        actual: format!("ok={asym_ok}"),
        passed: asym_ok,
    });

    // 4. UnmodeledSailException hardware-only diff (empty retired_poststate rejected)
    let exp_unmod = ExpectedOutcome::UnmodeledSailException { location: spec.unmodeled_location.clone() };
    let mut dut_ps = SideObservation::new(&spec.dut_name, ObservedSideOutcome::Retired);
    dut_ps.evidence.insert("retired_poststate".into(), json!([1, 2]));
    let mut ref_ps = SideObservation::new(&spec.ref_name, ObservedSideOutcome::Retired);
    ref_ps.evidence.insert("retired_poststate".into(), json!([1, 2]));
    let cmp_nonempty = compare(&exp_unmod, &dut_ps, &ref_ps);

    let mut dut_empty = SideObservation::new(&spec.dut_name, ObservedSideOutcome::Retired);
    dut_empty.evidence.insert("retired_poststate".into(), json!([]));
    let mut ref_empty = SideObservation::new(&spec.ref_name, ObservedSideOutcome::Retired);
    ref_empty.evidence.insert("retired_poststate".into(), json!([]));
    let cmp_empty = if simulate_broken {
        (ComparisonScope::HardwareOnlyDiff, SideStatus::Neither, true)
    } else {
        compare(&exp_unmod, &dut_empty, &ref_empty)
    };
    trace.push(format!("unmodeled_hw_only_diff         | nonempty={cmp_nonempty:?}, empty={cmp_empty:?}"));
    checks.push(CheckRow {
        rule: "unmodeled_empty_poststate_rejected".into(),
        expected: "nonempty=true, empty=false".into(),
        actual: format!("nonempty={}, empty={}", cmp_nonempty.2, cmp_empty.2),
        passed: cmp_nonempty == (ComparisonScope::HardwareOnlyDiff, SideStatus::Neither, true)
            && cmp_empty == (ComparisonScope::HardwareOnlyDiff, SideStatus::Neither, false),
    });

    // 5. KnownBugPolicy::Filter / Guide / Seed differentiation
    let mut policy_results = Vec::new();
    for policy in [KnownBugPolicy::Filter, KnownBugPolicy::Guide, KnownBugPolicy::Seed] {
        let dut = SideObservation::new(&spec.dut_name, ObservedSideOutcome::Hang);
        let reference = SideObservation::new(&spec.ref_name, ObservedSideOutcome::Retired);
        let mut obs =
            DifftestObservation::from_sides(5, "kb".into(), Some(&exp_ret), dut, reference, RunStatus::Completed);
        obs.evidence.insert("phase".into(), json!("execute"));
        obs.mismatch.category = MismatchCategory::KnownBug;
        obs.mismatch.filtered = policy == KnownBugPolicy::Filter;
        obs.mismatch.details.insert("policy".into(), json!(policy));
        let f = oracle.compare(&obs).unwrap();
        let filtered = if simulate_broken && policy != KnownBugPolicy::Filter {
            true
        } else {
            f["filtered"].as_bool().unwrap()
        };
        let cls = f["classification"].as_str().unwrap().to_owned();
        let pol = f["known_bug_policy"].as_str().unwrap().to_owned();
        policy_results.push((pol, filtered, cls));
    }
    let expected_policies = vec![
        ("filter".to_owned(), true, "suspected-known".to_owned()),
        ("guide".to_owned(), false, "suspected-known".to_owned()),
        ("seed".to_owned(), false, "suspected-known".to_owned()),
    ];
    trace.push(format!("known_bug_policies             | {policy_results:?}"));
    checks.push(CheckRow {
        rule: "known_bug_policy_filter_guide_seed".into(),
        expected: "filter=true, guide=false, seed=false".into(),
        actual: format!("{policy_results:?}"),
        passed: policy_results == expected_policies,
    });

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}

#[derive(Debug, Deserialize)]
pub struct RoundAndStopScenario {
    pub name: String,
    pub description: String,
    pub initial_active_classes: usize,
    pub invalid_fuse_threshold: usize,
    pub stall_samples_limit: usize,
    pub stall_seconds_limit: usize,
    pub linear_total: usize,
    pub linear_batch_size: usize,
    pub rr_initial_classes: usize,
    pub rr_grown_classes: usize,
}

pub fn run_round_and_stop(spec: &RoundAndStopScenario, simulate_broken: bool) -> ScenarioReport {
    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!("{:<30} | {:<42}", "phase", "detail"));
    trace.push(format!("{:-<30}-+-{:-<42}", "", ""));

    let mut checks = Vec::new();

    // 1. RoundProgress: dynamically added inactive class does not block current round
    let mut rp = RoundProgress::new(spec.initial_active_classes);
    rp.active.push(false);
    rp.in_flight.push(0);
    rp.served.push(false);
    for c in 0..spec.initial_active_classes {
        rp.complete(c);
    }
    let round_after_inactive = if simulate_broken { 0 } else { rp.completed };
    // Now mark inactive class as in_flight=1 -> must block until in_flight returns to 0
    rp.in_flight[spec.initial_active_classes] = 1;
    for c in 0..spec.initial_active_classes {
        rp.complete(c);
    }
    let blocked_while_inflight = rp.completed == round_after_inactive;
    rp.in_flight[spec.initial_active_classes] = 0;
    rp.advance();
    let advanced_after_drain = rp.completed == round_after_inactive + 1;
    trace.push(format!(
        "round_progress_inactive        | round={round_after_inactive}, blocked_inflight={blocked_while_inflight}, drained={advanced_after_drain}"
    ));
    checks.push(CheckRow {
        rule: "round_inactive_class_non_blocking".into(),
        expected: "round=1, blocked_inflight=true, drained=true".into(),
        actual: format!("round={round_after_inactive}, blocked={blocked_while_inflight}, drained={advanced_after_drain}"),
        passed: round_after_inactive == 1 && blocked_while_inflight && advanced_after_drain,
    });

    // 2. StopProgress: consecutive_invalid resets on valid record & trips 1024 fuse
    let t0 = Instant::now();
    let mut sp = StopProgress::new(t0);
    for _ in 0..(spec.invalid_fuse_threshold - 1) {
        sp.invalid_attempt();
    }
    let before_reset_none = sp.reason(None, None, None, None, 0, t0).is_none();
    sp.record(false, false, t0);
    let after_reset_zero = if simulate_broken { false } else { sp.consecutive_invalid == 0 };
    for _ in 0..spec.invalid_fuse_threshold {
        sp.invalid_attempt();
    }
    let fuse_reason = sp.reason(None, None, None, None, 0, t0);
    trace.push(format!(
        "stop_consecutive_invalid       | before_none={before_reset_none}, reset_zero={after_reset_zero}, fuse={fuse_reason:?}"
    ));
    checks.push(CheckRow {
        rule: "stop_consecutive_invalid_reset_and_fuse".into(),
        expected: "before=None, reset=0, fuse=consecutive-invalid-attempts".into(),
        actual: format!("before={before_reset_none}, reset={after_reset_zero}, fuse={fuse_reason:?}"),
        passed: before_reset_none && after_reset_zero && fuse_reason == Some("consecutive-invalid-attempts"),
    });

    // 3. feedback=none suppresses stall_samples / stall_seconds stops
    let mut sp_stall = StopProgress::new(t0);
    for _ in 0..(spec.stall_samples_limit + 5) {
        sp_stall.record(false, false, t0);
    }
    let t_later = t0 + Duration::from_secs((spec.stall_seconds_limit as u64) + 10);
    let fb_none_enabled = FeedbackSelection::None != FeedbackSelection::None;
    let reason_none = if simulate_broken {
        sp_stall.reason(None, None, Some(spec.stall_samples_limit), Some(spec.stall_seconds_limit), 0, t_later)
    } else {
        sp_stall.reason(
            None,
            None,
            Some(spec.stall_samples_limit).filter(|_| fb_none_enabled),
            Some(spec.stall_seconds_limit).filter(|_| fb_none_enabled),
            0,
            t_later,
        )
    };
    let fb_all_enabled = FeedbackSelection::All != FeedbackSelection::None;
    let reason_all_samples = sp_stall.reason(
        None,
        None,
        Some(spec.stall_samples_limit).filter(|_| fb_all_enabled),
        None,
        0,
        t0,
    );
    let reason_all_secs = sp_stall.reason(
        None,
        None,
        None,
        Some(spec.stall_seconds_limit).filter(|_| fb_all_enabled),
        0,
        t_later,
    );
    trace.push(format!(
        "feedback_none_suppresses_stall | none={reason_none:?}, samples={reason_all_samples:?}, secs={reason_all_secs:?}"
    ));
    checks.push(CheckRow {
        rule: "feedback_none_suppresses_stall_stop".into(),
        expected: "none=None, samples=stall-samples, secs=stall-seconds".into(),
        actual: format!("none={reason_none:?}, samples={reason_all_samples:?}, secs={reason_all_secs:?}"),
        passed: reason_none.is_none()
            && reason_all_samples == Some("stall-samples")
            && reason_all_secs == Some("stall-seconds"),
    });

    // 4. ReplayScheduler linear batch + round-robin + grow
    let mut lin = ReplayScheduler::new(spec.linear_total);
    let b1 = lin.next_batch(spec.linear_batch_size);
    lin.on_batch_end(b1.len());
    let b2 = lin.next_batch(spec.linear_batch_size);
    lin.on_batch_end(b2.len());
    let b3 = lin.next_batch(spec.linear_batch_size);

    let mut rr = ReplayScheduler::round_robin(spec.rr_initial_classes);
    let rr1 = rr.next_batch(spec.rr_initial_classes + 1);
    rr.advance_round_robin(1);
    let rr2 = rr.next_batch(spec.rr_initial_classes);
    rr.grow_round_robin(spec.rr_grown_classes);
    let rr3 = if simulate_broken { vec![0, 1, 2, 0] } else { rr.next_batch(4) };

    let sched_ok = b1 == vec![0, 1]
        && b2 == vec![2, 3]
        && b3 == vec![4]
        && rr1 == vec![0, 1, 2, 0]
        && rr2 == vec![2, 0, 1]
        && rr3 == vec![2, 3, 4, 0];
    trace.push(format!("replay_scheduler               | lin=({b1:?},{b2:?},{b3:?}), rr3={rr3:?}"));
    checks.push(CheckRow {
        rule: "replay_scheduler_batch_and_rr".into(),
        expected: "lin=[0,1],[2,3],[4]; rr3=[2,3,4,0]".into(),
        actual: format!("ok={sched_ok}, rr3={rr3:?}"),
        passed: sched_ok,
    });

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}
