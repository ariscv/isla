use super::*;
use crate::bitvector::b64::B64;

#[test]
fn witness_randomization_is_reproducible_and_respects_path() {
    configure_tastic(Tactic::Qfaufbv);
    let run = |seed| {
        let mut config = Config::new();
        config.set_param_value("model", "true");
        let context = Context::new(config);
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let free = solver.declare_bitvector(16, info);
        let fixed = solver.declare_bitvector(16, info);
        solver.assert(Exp::Eq(Box::new(Exp::Var(fixed)), Box::new(smtlib::bits64(0xfedc, 16))));
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        let randomized = solver.randomize_witness(&[free, fixed, free], seed, 89);
        let mut model = solver.take_stashed_model().unwrap();
        model.set_complete_model(true);
        let value = model.get_var(free).unwrap().unwrap_exp();
        assert_eq!(model.get_var(fixed).unwrap().unwrap_exp(), smtlib::bits64(0xfedc, 16));
        drop(model);
        // 随机偏好从未成为路径断言。
        assert_eq!(
            solver.check_sat_with(&Exp::Neq(Box::new(Exp::Var(free)), Box::new(value.clone())), info),
            SmtResult::Sat
        );
        (value, randomized)
    };
    let witnesses: Vec<_> = (0..24).map(run).collect();
    assert_eq!(witnesses[13], run(13));
    assert!(witnesses.iter().any(|(_, record)| record.injected == 1 && record.attempted == 2));
    assert!(witnesses.iter().any(|(_, record)| record.injected == 0 && record.attempted == 2));
    assert!(witnesses.iter().any(|(value, _)| *value != witnesses[0].0));
}

#[test]
fn randomized_sample_preserves_constraints_and_fills_wide_inputs() {
    configure_tastic(Tactic::Qfaufbv);
    let run = |seed| {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new_for_randomized_witness(&context, seed);
        let info = SourceLoc::unknown();
        let fixed = solver.declare_bitvector(8, info);
        let wide = solver.declare_bitvector(129, info);
        let alias = solver.define_const(Exp::Extract(71, 64, Box::new(Exp::Var(wide))), info);
        solver.assert(Exp::Eq(Box::new(Exp::Var(fixed)), Box::new(smtlib::bits64(0xa5, 8))));
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        solver.fill_unassigned_witness(seed).unwrap();
        let mut model = Model::new(&solver);
        assert_eq!(model.get_var(fixed).unwrap().unwrap_exp(), smtlib::bits64(0xa5, 8));
        let Exp::Bits(ref mut bits) = model.get_var(wide).unwrap().unwrap_exp() else {
            panic!("129 位输入必须具体化为完整的位向量");
        };
        let byte = bits[64..72].iter().enumerate().fold(0, |value, (index, bit)| value | (u64::from(*bit) << index));
        assert_eq!(model.get_var(alias).unwrap().unwrap_exp(), smtlib::bits64(byte, 8));
        assert!(bits[64..].iter().any(|bit| *bit));
        std::mem::take(bits)
    };
    assert_eq!(run(42), run(42));
    assert_ne!(run(42), run(43));
}

#[test]
fn witness_preference_rolls_back_unproven_and_error() {
    configure_tastic(Tactic::Qfaufbv);
    for no_smt in [false, true] {
        let mut config = Config::new();
        config.solver_options.no_smt = no_smt;
        let context = Context::new(config);
        let mut solver = Solver::<B64>::new(&context);
        let loc = SourceLoc::unknown();
        let flag = solver.declare_const(Ty::Bool, loc);
        let original = solver.trace().to_vec().len();
        let result = solver.with_deferred_region_queries(|solver| solver.check_sat_for_witness(Some(Exp::Var(flag))));
        if no_smt {
            assert!(matches!(result, Err(ExecError::Smt(SmtError::NoSmt { .. }))));
        } else {
            assert!(matches!(
                result,
                Err(ExecError::Unproven(SmtError::DeferredQuery { purpose: "model_or_general", .. }))
            ));
            assert_eq!(solver.check_sat_with(&Exp::Not(Box::new(Exp::Var(flag))), loc), SmtResult::Sat);
        }
        assert_eq!(solver.transaction_depth(), 0);
        assert_eq!(solver.trace().to_vec().len(), original);
    }
}

#[test]
fn idle_preference_preserves_unproven_in_interruptible_query() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::for_model());
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let flag = solver.declare_const(Ty::Bool, loc);
    for limit in [Duration::from_secs(60), Duration::ZERO] {
        let result = with_interruptible_query(limit, || {
            solver.with_deferred_region_queries(|solver| solver.check_sat_for_witness(Some(Exp::Var(flag))).map(Some))
        });
        assert_eq!(solver.transaction_depth(), 0);
        assert_eq!(solver.check_sat_with(&Exp::Not(Box::new(Exp::Var(flag))), loc), SmtResult::Sat);
        assert!(
            matches!(
                result,
                Err(ExecError::Unproven(SmtError::DeferredQuery { source_loc, purpose: "model_or_general" })) if source_loc == loc
            ),
            "{result:?}"
        );
    }
}

#[test]
fn witness_preference_rolls_back_cancellation() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let flag = solver.declare_const(Ty::Bool, loc);
    let result =
        crate::executor::program_control::stop_after_checks(0, || solver.check_sat_for_witness(Some(Exp::Var(flag))));
    assert!(matches!(result, Err(ExecError::Smt(SmtError::ProgramStopped))));
    assert_eq!(solver.transaction_depth(), 0);
    assert_eq!(solver.check_sat_with(&Exp::Not(Box::new(Exp::Var(flag))), loc), SmtResult::Sat);
}

#[test]
fn 重设见证种子保留基础约束并撤销本轮偏好() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::<B64>::new_for_randomized_witness(&ctx, 1);
    let loc = SourceLoc::unknown();
    let x = solver.declare_const(Ty::Bool, loc);
    let y = solver.declare_const(Ty::Bool, loc);
    solver.assert_eq(Exp::Var(x), Exp::Not(Box::new(Exp::Var(y))));
    for (seed, expected) in [(3, false), (7, true), (11, false)] {
        solver.reseed_randomized_witness(seed);
        assert_eq!(solver.seed.value(), Some(seed as u32));
        let tx = solver.start_transaction();
        let pref = Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bool(expected)));
        assert!(solver.check_sat_for_witness(Some(pref)).unwrap());
        assert_eq!(Model::new(&solver).get_var(y).unwrap().unwrap_exp(), Exp::Bool(!expected));
        solver.rollback_transaction(tx);
        assert_eq!(solver.transaction_depth(), 0);
        assert!(!solver.has_stashed_model());
    }
}

fn check_preferences_core_scenarios() {
    let ctx = Context::new(Config::for_model());
    let loc = SourceLoc::unknown();

    // 1. 必激活主条件 (req1, req2) 被不可满足核剥离，可选重型分支 (!opt) 保持生效以剪掉 64-bit 素数分解，
    //    且与 !opt 冲突的次级偏好 sec 自动退让而不挤掉 !opt。
    let mut solver = Solver::<B64>::new_for_randomized_witness(&ctx, 19);
    let req1 = solver.declare_const(Ty::Bool, loc);
    let req2 = solver.declare_const(Ty::Bool, loc);
    let opt = solver.declare_const(Ty::Bool, loc);
    let sec = solver.declare_const(Ty::Bool, loc);
    let a = solver.declare_bitvector(64, loc);
    let b = solver.declare_bitvector(64, loc);
    let one = smtlib::bits64(1, 64);
    let prime = smtlib::bits64(0xffff_ffff_ffff_ffc5, 64);
    let hard = Exp::And(
        Box::new(Exp::Bvugt(Box::new(Exp::Var(a)), Box::new(one.clone()))),
        Box::new(Exp::And(
            Box::new(Exp::Bvugt(Box::new(Exp::Var(b)), Box::new(one))),
            Box::new(Exp::Eq(Box::new(Exp::Bvmul(Box::new(Exp::Var(a)), Box::new(Exp::Var(b)))), Box::new(prime))),
        )),
    );
    solver.assert(Exp::Var(req1));
    solver.assert(Exp::Or(Box::new(Exp::Not(Box::new(Exp::Var(req1)))), Box::new(Exp::Var(req2))));
    solver.assert(Exp::Or(Box::new(Exp::Not(Box::new(Exp::Var(opt)))), Box::new(hard)));
    solver.assert(Exp::Or(Box::new(Exp::Var(opt)), Box::new(Exp::Not(Box::new(Exp::Var(sec))))));

    let prefs =
        [Exp::Not(Box::new(Exp::Var(req1))), Exp::Not(Box::new(Exp::Var(req2))), Exp::Not(Box::new(Exp::Var(opt)))];
    let sec_exp = Exp::Var(sec);
    let outcome = solver.try_witness_preferences_core(&prefs, Some(&sec_exp), 8).unwrap();
    assert_eq!(outcome, WitnessPreferenceOutcome::Sat);
    let mut model = Model::new(&solver);
    model.set_complete_model(true);
    assert_eq!(model.get_var(req1).unwrap().unwrap_exp(), Exp::Bool(true));
    assert_eq!(model.get_var(req2).unwrap().unwrap_exp(), Exp::Bool(true));
    assert_eq!(model.get_var(opt).unwrap().unwrap_exp(), Exp::Bool(false));
    assert_eq!(model.get_var(sec).unwrap().unwrap_exp(), Exp::Bool(false));
    drop(model);

    // 2. 全部主偏好均与基础公式冲突时返回 Inconclusive，且不污染求解器断言集。
    let all_req_prefs = [Exp::Not(Box::new(Exp::Var(req1))), Exp::Not(Box::new(Exp::Var(req2)))];
    assert_eq!(
        solver.try_witness_preferences_core(&all_req_prefs, None, 8).unwrap(),
        WitnessPreferenceOutcome::Inconclusive
    );
    assert_eq!(solver.transaction_depth(), 0);

    // 3. 基础公式在当前事务内本身不可满足时，空核直接返回 BaseUnsat，回滚后恢复可满足。
    let tx = solver.start_transaction();
    solver.assert(Exp::Not(Box::new(Exp::Var(req2))));
    assert_eq!(
        solver.try_witness_preferences_core(&[Exp::Not(Box::new(Exp::Var(opt)))], None, 4).unwrap(),
        WitnessPreferenceOutcome::BaseUnsat,
    );
    solver.rollback_transaction(tx);
    assert_eq!(
        solver.try_witness_preferences_core(&[Exp::Not(Box::new(Exp::Var(opt)))], None, 4).unwrap(),
        WitnessPreferenceOutcome::Sat,
    );
}

#[test]
fn 不可满足核引导软偏好在_z3_与_bitwuzla_后端一致剪除可选重型分支() {
    const CHILD_ENV: &str = "ISLA_WITNESS_CORE_BACKEND";
    if let Ok(mode) = std::env::var(CHILD_ENV) {
        match mode.as_str() {
            "z3_default" => configure_solver(Tactic::Default, Z3Backend::Z3),
            #[cfg(has_bitwuzla)]
            "bitwuzla" => configure_solver(Tactic::Default, Z3Backend::Bitwuzla),
            other => panic!("未知测试后端 {other}"),
        }
        check_preferences_core_scenarios();
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    check_preferences_core_scenarios();

    let modes: &[&str] = if cfg!(has_bitwuzla) { &["z3_default", "bitwuzla"] } else { &["z3_default"] };
    for mode in modes {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "smt::witness::tests::不可满足核引导软偏好在_z3_与_bitwuzla_后端一致剪除可选重型分支",
                "--nocapture",
            ])
            .env(CHILD_ENV, mode)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "mode={mode}\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
