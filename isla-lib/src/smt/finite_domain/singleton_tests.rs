use super::*;
use crate::smt::prefix_range::OverlapTarget;
use crate::smt::rewrite_tests::equivalent;

fn variable<'ctx>(solver: &mut Solver<'ctx, B64>, width: u32) -> Ast<'ctx> {
    let symbol = solver.declare_bitvector(width, SourceLoc::unknown());
    solver.translate_exp(&Exp::Var(symbol))
}

fn infer<'ctx>(ctx: &'ctx Context, terms: &[&Ast<'ctx>]) -> Result<Vec<Ast<'ctx>>, ()> {
    match singleton::boolean_proof_assumptions(ctx, terms.iter().map(|term| term.z3_ast), None) {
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

fn split_bound<'ctx>(word: &Ast<'ctx>, shift: u32, upper: u64, strict: bool) -> Ast<'ctx> {
    let width = word.bv_width().unwrap();
    let high = word.extract(width - 1, shift).mk_eq(&Ast::mk_bv_u64(word.ctx, width - shift, 0));
    let mut low = word.extract(shift - 1, 0);
    assert!(low.simplify_native());
    let bound = Ast::mk_bv_u64(word.ctx, shift, upper);
    high.mk_and(&if strict { low.mk_bvult(&bound) } else { low.mk_bvule(&bound) })
}

#[test]
fn refutes_negated_unsigned_bound_when_both_slices_are_asserted() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let address = variable(&mut solver, 8);
    let limit = variable(&mut solver, 6);
    let rotated = address.mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 0xd0));
    let high = rotated.extract(7, 6).mk_eq(&Ast::mk_bv_u64(&ctx, 2, 0));
    let low = rotated.extract(5, 0).mk_bvule(&limit);
    let counterexample = high.mk_and(&low).mk_not();
    let before = test_query_count();

    assert!(infer(&ctx, &[&high, &counterexample]).unwrap().is_empty());
    assert!(infer(&ctx, &[&low, &counterexample]).unwrap().is_empty());
    assert!(infer(&ctx, &[&high.mk_or(&low), &counterexample]).unwrap().is_empty());
    assert!(infer(&ctx, &[&high.mk_and(&low), &counterexample]).is_err());
    assert_eq!(test_query_count() - before, 0);
}

#[test]
fn refutes_unsigned_wrap_with_asserted_slice_and_conditional_step() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let address = variable(&mut solver, 8);
    let offset = variable(&mut solver, 8);
    let size = variable(&mut solver, 8);
    let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let guard = solver.translate_exp(&Exp::Var(guard));
    let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
    let origin = address.mk_bvadd(&bv(0xc0));
    let start = origin.mk_bvadd(&offset);
    let end = origin.mk_bvadd(&guard.ite(&offset.mk_bvadd(&size), &offset.mk_bvadd(&bv(1))));
    let high = start.extract(7, 6).mk_eq(&Ast::mk_bv_u64(&ctx, 2, 0));
    let size_low = size.sign_extend(8).extract(7, 0);
    let domain = size_low.mk_eq(&bv(2)).mk_or(&size_low.mk_eq(&bv(8)));
    let goal = start.mk_bvule(&end).mk_not();
    let overlap = OverlapTarget::new(&goal).unwrap();
    let infer = |terms: &[&Ast<'_>]| {
        singleton::boolean_proof_assumptions(&ctx, terms.iter().map(|term| term.z3_ast), Some(&overlap))
    };
    let before = test_query_count();
    assert!(matches!(infer(&[&high, &goal]), singleton::SingletonOutcome::Assumptions(_)));
    assert!(matches!(infer(&[&domain, &goal]), singleton::SingletonOutcome::Assumptions(_)));
    assert!(matches!(infer(&[&high, &domain, &goal]), singleton::SingletonOutcome::Contradiction));
    assert_eq!(test_query_count() - before, 0);
}

#[test]
fn refutes_unsigned_wrap_after_boolean_wrapper_is_simplified() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(16, info);
    solver.assert(Bvule(Box::new(Var(x)), Box::new(bits64(0x180, 16))));
    let sum = Bvadd(Box::new(Var(x)), Box::new(bits64(7, 16)));
    let ordered = Bvule(Box::new(Var(x)), Box::new(sum));
    let target = Not(Box::new(Ite(Box::new(ordered), Box::new(Bool(true)), Box::new(Bool(false)))));
    let before = test_query_count();
    assert_eq!(solver.check_sat_with_for_bool(&target, info), Unsat);
    assert_eq!(test_query_count() - before, 0);
}

#[test]
fn refutes_inconsistent_rotated_bounds_with_a_finite_step() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let word = variable(&mut solver, 16);
    let step = variable(&mut solver, 16);
    let bv = |value| Ast::mk_bv_u64(&ctx, 16, value);
    let before = test_query_count();
    let upper = word.zero_extend(0).mk_bvule(&bv(0x4000));
    let step_bound = step.mk_eq(&bv(1)).mk_or(&step.mk_eq(&bv(2)));
    let advanced = word.mk_bvadd(&step);
    let above_upper = split_bound(&advanced, 15, 0x4000, false).mk_not();
    let other_rotation = split_bound(&word.mk_bvadd(&bv(0xc001)), 5, 15, false).mk_not();
    assert!(infer(&ctx, &[&upper, &step_bound, &above_upper, &other_rotation]).is_err());
    assert!(infer(&ctx, &[&step_bound, &above_upper, &other_rotation]).is_ok());
    assert!(infer(&ctx, &[&upper, &above_upper, &other_rotation]).is_ok());
    assert!(infer(&ctx, &[&upper, &step_bound, &above_upper.mk_or(&upper), &other_rotation]).is_ok());

    // 同一组上界允许从模数末端绕到零，不能按整数区间排除。
    let at_end = word.mk_eq(&bv(0xffff));
    let wrapped = split_bound(&advanced, 2, 1, false);
    assert!(infer(&ctx, &[&at_end, &step_bound, &wrapped]).is_ok());
    assert_eq!(test_query_count() - before, 0);
}

#[test]
fn rotated_counterexample_is_refuted_by_a_high_slice_premise() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for boolean_proof in [true, false] {
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_bitvector(16, info);
        solver.assert(Eq(Box::new(Extract(15, 8, Box::new(Var(x)))), Box::new(bits64(0, 8))));
        let shifted = Bvadd(Box::new(Var(x)), Box::new(bits64(7, 16)));
        let within = Bvule(Box::new(shifted), Box::new(bits64(0x180, 16)));
        let counterexample = Not(Box::new(within));
        let before = test_query_count();
        let result = if boolean_proof {
            solver.check_sat_with_for_bool(&counterexample, info)
        } else {
            solver.check_sat_with_for_branch(&counterexample, info, false).unwrap()
        };
        assert_eq!(result, Unsat);
        assert_eq!(test_query_count() - before, 0, "布尔证明={boolean_proof}");
    }

    let mut wrapped = Solver::<B64>::new(&ctx);
    let y = wrapped.declare_bitvector(16, info);
    let shifted = Bvadd(Box::new(Var(y)), Box::new(bits64(7, 16)));
    wrapped.assert(Eq(Box::new(Var(y)), Box::new(bits64(0xffff, 16))));
    assert_eq!(wrapped.check_sat(info), Sat);
    let before = test_query_count();
    assert_eq!(wrapped.check_sat_with_for_bool(&Bvule(Box::new(shifted), Box::new(bits64(6, 16))), info), Sat);
    assert_eq!(test_query_count() - before, 0);
    assert_eq!(Model::new(&wrapped).get_var(y).unwrap().unwrap_exp(), bits64(0xffff, 16));
}

#[test]
fn rotated_bound_keeps_the_witness_on_the_zero_side_of_the_wrap() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let word_sym = solver.declare_bitvector(16, info);
    let word = solver.translate_exp(&Var(word_sym));
    let upper = Bvule(Box::new(Var(word_sym)), Box::new(bits64(1, 16)));
    let rotated = word.mk_bvadd(&Ast::mk_bv_u64(&ctx, 16, 0xffff));
    let goal = split_bound(&rotated, 2, 1, true);
    let before = test_query_count();

    assert!(infer(&ctx, &[&solver.translate_exp(&upper), &goal]).is_ok());
    assert_eq!(test_query_count() - before, 0);
    solver.assert(upper);
    let advanced = Bvadd(Box::new(Var(word_sym)), Box::new(bits64(0xffff, 16)));
    let target = Bvult(Box::new(advanced), Box::new(bits64(1, 16)));
    assert_eq!(solver.check_sat_with_for_bool(&target, info), Sat);
    assert_eq!(Model::new(&solver).get_var(word_sym).unwrap().unwrap_exp(), bits64(1, 16));
}

#[test]
fn rotated_bounds_refute_zero_and_all_ones_steps_without_native_check() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for value in [0, 0xffff] {
        let mut solver = Solver::<B64>::new(&ctx);
        let word_sym = solver.declare_bitvector(16, info);
        let step_sym = solver.declare_bitvector(16, info);
        let word = solver.translate_exp(&Var(word_sym));
        let step = solver.translate_exp(&Var(step_sym));
        let lower = Not(Box::new(Bvult(Box::new(Var(word_sym)), Box::new(bits64(0x8000, 16)))));
        let fixed_step = Eq(Box::new(Var(step_sym)), Box::new(bits64(value, 16)));
        let goal = split_bound(&word.mk_bvadd(&step), 15, 0x4000, false);
        let before = test_query_count();

        let premises = [&solver.translate_exp(&lower), &solver.translate_exp(&fixed_step)];
        assert!(infer(&ctx, &[premises[0], premises[1], &goal]).is_err(), "步长 {value:#06x}");
        solver.assert(lower);
        solver.assert(fixed_step);
        let advanced = Bvadd(Box::new(Var(word_sym)), Box::new(Var(step_sym)));
        let target = Bvule(Box::new(advanced), Box::new(bits64(0x4000, 16)));
        assert_eq!(solver.check_sat_with_for_bool(&target, info), Unsat, "步长 {value:#06x}");
        assert_eq!(test_query_count() - before, 0, "步长 {value:#06x}");
    }
}

#[test]
fn rotated_bounds_handle_a_128_bit_difference_across_the_sign_boundary() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let word_sym = solver.declare_bitvector(128, info);
    let step_sym = solver.declare_bitvector(128, info);
    let bits = |value: u128| Bits((0..128).map(|bit| value & (1 << bit) != 0).collect());
    let max = i128::MAX as u128;
    let step_is = |value| Box::new(Eq(Box::new(Var(step_sym)), Box::new(bits(value))));
    let extremes = Or(step_is(max), step_is(max + 1));
    let adjacent = Or(step_is(max + 1), step_is(max + 2));
    let upper = Bvule(Box::new(Var(word_sym)), Box::new(bits(max)));
    let rotated = Bvsub(Box::new(Var(word_sym)), Box::new(Var(step_sym)));
    let goal = split_bound(&solver.translate_exp(&rotated), 2, 1, true);
    let upper_ast = solver.translate_exp(&upper);
    let infer_step = |domain| infer(&ctx, &[&upper_ast, &solver.translate_exp(domain), &goal]);
    let before = test_query_count();

    // 跨越符号边界时，差值区间的跨度是 u128::MAX；word = step = i128::MAX 仍是见证。
    assert!(infer_step(&extremes).is_ok());
    // 两个候选都落在符号边界的高位一侧时，不可能令旋转值为零。
    assert!(infer_step(&adjacent).is_err());
    assert_eq!(test_query_count() - before, 0);

    solver.assert(upper);
    let transaction = solver.start_transaction();
    solver.assert(adjacent);
    let target = Bvule(Box::new(rotated.clone()), Box::new(bits64(0x4000, 128)));
    assert_eq!(solver.check_sat_with_for_bool(&target, info), Unsat);
    assert_eq!(test_query_count() - before, 0);
    solver.rollback_transaction(transaction);

    solver.assert(extremes);
    let target = Bvult(Box::new(rotated), Box::new(bits64(1, 128)));
    assert_eq!(solver.check_sat_with_for_bool(&target, info), Sat);
    assert_eq!(Model::new(&solver).get_var(word_sym).unwrap().unwrap_exp(), bits(max));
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
fn singleton_filter_handles_z3_extract_bound() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let d = variable(&mut solver, 8);
    let four = d.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 4));
    let high = d.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 128));
    let domain = four.mk_or(&high);
    let zero = Ast::mk_bv_u64(&ctx, 1, 0);
    let bound = d.extract(7, 7).mk_eq(&zero);
    let upper = d.mk_bvule(&Ast::mk_bv_u64(&ctx, 8, 127));
    equivalent(&ctx, &bound, &upper);
    assert_eq!(asts(&infer(&ctx, &[&domain, &bound]).unwrap()), [four.z3_ast]);
    assert_eq!(asts(&infer(&ctx, &[&domain, &bound.mk_not()]).unwrap()), [high.z3_ast]);

    let high_slice = d.sign_extend(8).extract(12, 10);
    let positive = Ast::mk_bv_u64(&ctx, 3, 0).mk_eq(&high_slice);
    equivalent(&ctx, &positive, &bound);
    assert_eq!(asts(&infer(&ctx, &[&domain, &positive]).unwrap()), [four.z3_ast]);
    let negative = high_slice.mk_eq(&Ast::mk_bv_u64(&ctx, 3, 7));
    equivalent(&ctx, &negative, &bound.mk_not());
    assert_eq!(asts(&infer(&ctx, &[&domain, &negative]).unwrap()), [high.z3_ast]);
    let zero_extended = d.zero_extend(8).extract(9, 6).mk_eq(&Ast::mk_bv_u64(&ctx, 4, 2));
    equivalent(&ctx, &domain.mk_and(&zero_extended), &high);
    assert_eq!(asts(&infer(&ctx, &[&domain, &zero_extended]).unwrap()), [high.z3_ast]);
}

#[test]
fn singleton_filter_extracts_narrow_slices_from_wide_extensions() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let word = variable(&mut solver, 8);
    let low = word.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 0x45));
    let high = word.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 0xa5));
    let domain = low.mk_or(&high);
    let width = 1 << 26;
    let signed = word.sign_extend(width - 8);
    let unsigned = word.zero_extend(width - 8);
    for (slice, bits, expected) in [
        (signed.extract(width - 1, width - 3), 0b111, &high),
        (signed.extract(9, 6), 0b0001, &low),
        (signed.extract(9, 6), 0b1110, &high),
        (unsigned.extract(9, 6), 0b0010, &high),
        (signed.extract(5, 2), 0b0001, &low),
    ] {
        let value = Ast::mk_bv_u64(&ctx, slice.bv_width().unwrap(), bits);
        let predicate = value.mk_eq(&slice);
        assert_eq!(asts(&infer(&ctx, &[&domain, &predicate]).unwrap()), [expected.z3_ast]);
    }
}

#[test]
fn budget_cleanup_singleton_domain_intersects_32_shared_candidates() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let w = variable(&mut solver, 8);
    let eq = |value| w.mk_eq(&Ast::mk_bv_u64(&ctx, 8, value));
    let left = eq(1).mk_or(&eq(2)).mk_or(&eq(3));
    let right = eq(2).mk_or(&eq(4)).mk_or(&eq(2));
    assert_eq!(asts(&infer(&ctx, &[&left, &right]).unwrap()), [eq(2).z3_ast]);
    let domain = (2..=32).map(eq).fold(eq(1), |domain, next| domain.mk_or(&next));
    let shared = (0..40).fold(domain, |domain, _| domain.mk_or(&domain));
    let lower = w.mk_bvuge(&Ast::mk_bv_u64(&ctx, 8, 32));
    let before = test_query_count();
    assert_eq!(asts(&infer(&ctx, &[&shared, &lower]).unwrap()), [eq(32).z3_ast]);
    assert!(infer(&ctx, &[&shared, &lower, &eq(32).mk_not()]).is_err());
    assert_eq!(test_query_count() - before, 0);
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
}

#[test]
fn native_remainder_mask_uses_the_largest_possible_power_as_its_width() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let d = variable(&mut solver, 8);
    let x = variable(&mut solver, 16);
    let eq = |value| d.mk_eq(&Ast::mk_bv_u64(&ctx, 8, value));
    let domain = eq(1).mk_or(&eq(2)).mk_or(&eq(8));
    let original = x.mk_bvsrem(&d.sign_extend(8)).mk_eq(&Ast::mk_bv_u64(&ctx, 16, 0)).mk_not();
    let before = z3_timeout::test_query_count();
    let roots = [domain.z3_ast, original.z3_ast];
    let rewritten = singleton::lower_zero_remainders(&ctx, &roots, []).unwrap();
    let zero = Ast::mk_bv_u64(&ctx, 3, 0);
    let mask = d.sign_extend(8).extract(2, 0).mk_bvsub(&Ast::mk_bv_u64(&ctx, 3, 1));
    let expected = x.extract(2, 0).mk_bvand(&mask).mk_eq(&zero).mk_not();
    assert_eq!(asts(&rewritten), [domain.z3_ast, expected.z3_ast]);
    for (divisor, dividend, expected) in [(1, 0xffff, false), (2, 0xfffd, true), (8, 0xfff8, false), (8, 9, true)] {
        let concrete = rewritten[1]
            .substitute_and_simplify(&[
                (d.clone(), Ast::mk_bv_u64(&ctx, 8, divisor)),
                (x.clone(), Ast::mk_bv_u64(&ctx, 16, dividend)),
            ])
            .unwrap();
        assert_eq!(concrete.get_bool_value(), Some(expected));
    }
    for excluded in [0, 3, 128] {
        let broader = domain.mk_or(&eq(excluded));
        assert!(singleton::lower_zero_remainders(&ctx, &[original.z3_ast], [broader.z3_ast]).is_none());
    }
    assert_eq!(z3_timeout::test_query_count() - before, 0);
}

#[test]
fn singleton_remainder_zero_covers_negative_signed_and_unsigned_and_multi_pow2() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let d = variable(&mut solver, 8);
    let x = variable(&mut solver, 8);
    let eq = |value| d.mk_eq(&Ast::mk_bv_u64(&ctx, 8, value));
    let fixed = eq(8);
    let domain = eq(1).mk_or(&eq(2)).mk_or(&eq(4)).mk_or(&fixed);
    let zero = Ast::mk_bv_u64(&ctx, 8, 0);
    let one = Ast::mk_bv_u64(&ctx, 8, 1);
    let low_zero = x.extract(2, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 3, 0));
    let masked_zero = x.mk_bvand(&d.mk_bvsub(&one)).mk_eq(&zero);
    for (signed, rem) in [(true, x.mk_bvsrem(&d)), (false, x.mk_bvurem(&d))] {
        let raw = rem.mk_eq(&zero);
        let mut simplified = raw.clone();
        assert!(simplified.simplify_native());
        for rem_zero in [&raw, &simplified] {
            for (premise, expected) in [(&fixed, &low_zero), (&domain, &masked_zero)] {
                assert_eq!(asts(&infer(&ctx, &[premise, rem_zero]).unwrap()), [expected.z3_ast]);
                equivalent(&ctx, &premise.mk_and(rem_zero), &premise.mk_and(expected));
            }
            for extra in [0, 3] {
                assert!(infer(&ctx, &[&domain.mk_or(&eq(extra)), rem_zero]).unwrap().is_empty());
            }
            let high_domain = domain.mk_or(&eq(128));
            let assumptions = infer(&ctx, &[&high_domain, rem_zero]).unwrap();
            if signed {
                assert!(assumptions.is_empty());
            } else {
                assert_eq!(asts(&assumptions), [masked_zero.z3_ast]);
                equivalent(&ctx, &high_domain.mk_and(rem_zero), &high_domain.mk_and(&masked_zero));
            }
        }
    }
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
