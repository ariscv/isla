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
