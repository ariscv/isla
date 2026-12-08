use super::*;
use crate::smt::rewrite_tests::equivalent;

fn variable<'ctx>(solver: &mut Solver<'ctx, B64>, width: u32) -> Ast<'ctx> {
    let symbol = solver.declare_bitvector(width, SourceLoc::unknown());
    solver.translate_exp(&Exp::Var(symbol))
}

fn infer<'ctx>(ctx: &'ctx Context, terms: &[&Ast<'ctx>]) -> Result<Vec<Ast<'ctx>>, ()> {
    match singleton::boolean_proof_assumptions(ctx, terms.iter().map(|term| term.z3_ast)) {
        singleton::SingletonOutcome::Assumptions(assumptions) => Ok(assumptions),
        singleton::SingletonOutcome::Contradiction => Err(()),
        singleton::SingletonOutcome::Stopped => panic!("测试未触发程序停止"),
    }
}

fn asts(terms: &[Ast<'_>]) -> Vec<Z3_ast> {
    terms.iter().map(|term| term.z3_ast).collect()
}

fn simplify_assumptions(terms: &mut [Ast<'_>]) {
    for term in terms {
        assert!(term.simplify_native());
    }
}

#[test]
fn singleton_domain_filters_nested_disjunction_and_conjunction() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let w = variable(&mut solver, 64);
    let eq = |value| w.mk_eq(&Ast::mk_bv_u64(&ctx, 64, value));
    let domain = eq(1).mk_or(&eq(2)).mk_or(&eq(4).mk_or(&eq(8)));
    let w_ext = w.sign_extend(64);
    let lower = |value| w_ext.mk_bvslt(&Ast::mk_bv_u64(&ctx, 128, value)).mk_not();
    let active = domain.mk_and(&lower(8));
    assert_eq!(asts(&infer(&ctx, &[&active]).unwrap()), [eq(8).z3_ast]);
    assert!(infer(&ctx, &[&domain, &lower(4)]).unwrap().is_empty());
    assert!(infer(&ctx, &[&domain, &lower(9)]).is_err());
    assert!(infer(&ctx, &[&eq(8), &eq(8).mk_not()]).is_err());
}

#[test]
fn singleton_domain_preserves_signed_and_unsigned_extension_semantics() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let w = variable(&mut solver, 4);
    let eight = Ast::mk_bv_u64(&ctx, 4, 8);
    let pos = w.mk_eq(&Ast::mk_bv_u64(&ctx, 4, 3));
    let neg = w.mk_eq(&eight);
    let domain = eight.mk_eq(&w).mk_or(&pos);
    let extended = w.sign_extend(126);
    let zero = Ast::mk_bv_u64(&ctx, 130, 0);
    let max = Ast::mk_bv(&ctx, 130, &[true; 130]);
    let eight_wide = Ast::mk_bv_u64(&ctx, 130, 8);
    for (comparison, expected) in [
        (extended.mk_bvslt(&zero), Some(&neg)),
        (zero.mk_bvsle(&extended), Some(&pos)),
        (zero.mk_bvsgt(&extended), Some(&neg)),
        (extended.mk_bvsge(&zero), Some(&pos)),
        (extended.mk_bvult(&max), None),
        (extended.mk_bvule(&eight_wide), Some(&pos)),
        (eight_wide.mk_bvugt(&extended), Some(&pos)),
        (w.zero_extend(126).mk_bvuge(&eight_wide), Some(&neg)),
        (w.zero_extend(126).mk_eq(&eight_wide).mk_not(), Some(&pos)),
    ] {
        assert_eq!(asts(&infer(&ctx, &[&domain, &comparison]).unwrap()), expected.map(|term| term.z3_ast).as_slice());
    }
    assert_eq!(asts(&infer(&ctx, &[&domain, &neg.mk_not()]).unwrap()), [pos.z3_ast]);
    assert!(infer(&ctx, &[&domain.mk_or(&pos.mk_not()), &neg.mk_not()]).unwrap().is_empty());
}

#[test]
fn singleton_domain_intersects_bounds_and_limits_disjunction_size() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let w = variable(&mut solver, 8);
    let eq = |value| w.mk_eq(&Ast::mk_bv_u64(&ctx, 8, value));
    let left = eq(1).mk_or(&eq(2)).mk_or(&eq(3));
    let right = eq(2).mk_or(&eq(4)).mk_or(&eq(2));
    assert_eq!(asts(&infer(&ctx, &[&left, &right]).unwrap()), [eq(2).z3_ast]);
    let sixteen = (2..=16).map(eq).fold(eq(1), |domain, next| domain.mk_or(&next));
    let seventeen = sixteen.mk_or(&eq(17));
    let lower = w.mk_bvuge(&Ast::mk_bv_u64(&ctx, 8, 16));
    assert_eq!(asts(&infer(&ctx, &[&sixteen, &lower]).unwrap()), [eq(16).z3_ast]);
    assert!(infer(&ctx, &[&seventeen, &lower, &eq(17).mk_not()]).unwrap().is_empty());
}

#[test]
fn singleton_domain_refutes_active_transaction_without_native_check() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let w = solver.declare_bitvector(8, info);
    let target = Var(solver.declare_const(Ty::Bool, info));
    let eq = |value| Eq(Box::new(Var(w)), Box::new(bits64(value, 8)));
    solver.assert(Or(Box::new(eq(1)), Box::new(eq(2))));
    let tx = solver.start_transaction_with_guard(Some(Bvuge(Box::new(Var(w)), Box::new(bits64(2, 8)))));
    solver.assert(Not(Box::new(eq(2))));
    let before = z3_timeout::test_query_count();
    assert_eq!(solver.check_sat_with_for_bool(&target, info), Unsat);
    assert_eq!(z3_timeout::test_query_count(), before);
    solver.rollback_transaction(tx);
    assert_eq!(solver.check_sat_with_for_bool(&target, info), Sat);
    assert_eq!(z3_timeout::test_query_count(), before + 1);
}

#[test]
fn singleton_domain_rewrites_nonnegative_remainder_zero_test() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let w = variable(&mut solver, 64);
    let x = variable(&mut solver, 64);
    let eight = Ast::mk_bv_u64(&ctx, 64, 8);
    let fixed = w.mk_eq(&eight);
    let dividend = x.zero_extend(64);
    let zero = Ast::mk_bv_u64(&ctx, 128, 0);
    let divisor = w.sign_extend(64);
    let remainder = dividend.mk_bvsrem(&divisor);
    let low_zero = dividend.extract(2, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 3, 0));
    let mut expected = [low_zero.clone()];
    simplify_assumptions(&mut expected);
    for rem_zero in [remainder.mk_eq(&zero), zero.mk_eq(&remainder)] {
        let mut assumptions = infer(&ctx, &[&fixed, &rem_zero]).unwrap();
        simplify_assumptions(&mut assumptions);
        assert_eq!(asts(&assumptions), asts(&expected));
        equivalent(&ctx, &fixed.mk_and(&rem_zero), &fixed.mk_and(&low_zero));
        // 析取中的余数等式只在分支成立时生效。
        assert!(infer(&ctx, &[&fixed, &rem_zero.mk_or(&low_zero.mk_not())]).unwrap().is_empty());
    }
    let maybe_negative = variable(&mut solver, 128);
    let unsafe_remainder = maybe_negative.mk_bvsrem(&divisor).mk_eq(&zero);
    assert!(infer(&ctx, &[&fixed, &unsafe_remainder]).unwrap().is_empty());
}

#[test]
fn singleton_domain_recognizes_native_simplified_extensions() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let w = variable(&mut solver, 8);
    let x = variable(&mut solver, 8);
    let four = w.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 4));
    let eight = w.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 8));
    let domain = four.mk_or(&eight);
    let mut lower = w.sign_extend(8).mk_bvslt(&Ast::mk_bv_u64(&ctx, 16, 8)).mk_not();
    assert!(lower.simplify_native());
    let mut dividend = x.zero_extend(8);
    assert!(dividend.simplify_native());
    let mut expected = [eight, dividend.extract(2, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 3, 0))];
    simplify_assumptions(&mut expected);
    for divisor in [w.sign_extend(8), w.zero_extend(8)] {
        let mut rem_zero = dividend.mk_bvsrem(&divisor).mk_eq(&Ast::mk_bv_u64(&ctx, 16, 0));
        assert!(rem_zero.simplify_native());
        let mut assumptions = infer(&ctx, &[&domain, &lower, &rem_zero]).unwrap();
        simplify_assumptions(&mut assumptions);
        assert_eq!(asts(&assumptions), asts(&expected));
    }
}

#[test]
fn singleton_domain_checks_divisor_sign_after_extension() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let w = variable(&mut solver, 4);
    let x = variable(&mut solver, 4);
    let dividend = x.zero_extend(1);
    let zero = Ast::mk_bv_u64(&ctx, 5, 0);
    let w_signed = w.sign_extend(1);
    let w_unsigned = w.zero_extend(1);
    let rem_signed = dividend.mk_bvsrem(&w_signed).mk_eq(&zero);
    let rem_unsigned = dividend.mk_bvsrem(&w_unsigned).mk_eq(&zero);
    let eight = w.mk_eq(&Ast::mk_bv_u64(&ctx, 4, 8));
    assert!(infer(&ctx, &[&eight, &rem_signed]).unwrap().is_empty());
    let low_zero = dividend.extract(2, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 3, 0));
    assert_eq!(asts(&infer(&ctx, &[&eight, &rem_unsigned]).unwrap()), [low_zero.z3_ast]);
    for value in [0, 1, 3, 6] {
        let fixed = w.mk_eq(&Ast::mk_bv_u64(&ctx, 4, value));
        assert!(infer(&ctx, &[&fixed, &rem_unsigned]).unwrap().is_empty());
    }
}
