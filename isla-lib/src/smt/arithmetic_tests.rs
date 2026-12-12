//! 余数编码必须对完整位向量域恒等，包括零除数和符号位。
use super::*;

fn prove_equal(solver: &Solver<B64>, original: &Ast, rewritten: &Ast) {
    unsafe {
        let query = Z3_mk_solver(solver.ctx.z3_ctx);
        Z3_solver_inc_ref(solver.ctx.z3_ctx, query);
        let unequal = original.mk_eq(rewritten).mk_not();
        Z3_solver_assert(solver.ctx.z3_ctx, query, unequal.z3_ast);
        let result = Z3_solver_check(solver.ctx.z3_ctx, query);
        Z3_solver_dec_ref(solver.ctx.z3_ctx, query);
        assert_eq!(result, Z3_L_FALSE, "原始编码与改写必须在无额外前提下恒等");
    }
}

fn variable<'ctx>(solver: &mut Solver<'ctx, B64>, width: u32) -> Ast<'ctx> {
    let symbol = solver.declare_bitvector(width, SourceLoc::unknown());
    solver.translate_exp(&smtlib::Exp::Var(symbol))
}

#[test]
fn mk_bvmul_ite_power_of_two_rewrites_to_shifts() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let value = variable(&mut solver, 128);
    let [guard, inner_guard] = std::array::from_fn(|_| {
        let symbol = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.translate_exp(&Exp::Var(symbol))
    });
    let bv = |bits| Ast::mk_bv_u64(&context, 128, bits);
    let shift = |bits| value.mk_bvshl(&bv(bits));
    let wide_power = Ast::mk_bv(&context, 128, &(0..128).map(|bit| bit == 127).collect::<Vec<_>>());
    for (factor, on_left, expected) in [
        (guard.ite(&bv(2), &bv(8)), false, guard.ite(&shift(1), &shift(3))),
        (guard.ite(&bv(0), &bv(4)), true, guard.ite(&bv(0), &shift(2))),
        (
            guard.ite(&bv(1), &inner_guard.ite(&bv(4), &wide_power)),
            false,
            guard.ite(&value, &inner_guard.ite(&shift(2), &shift(127))),
        ),
    ] {
        let (left, right) = if on_left { (&factor, &value) } else { (&value, &factor) };
        let original = z3_binary_op!(Z3_mk_bvmul, left, right);
        let rewritten = left.mk_bvmul(right);
        assert_eq!(rewritten.z3_ast, expected.z3_ast);
        prove_equal(&solver, &original, &rewritten);
    }

    let mut factor = bv(4);
    let mut expected = shift(2);
    for _ in 0..7 {
        let symbol = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let guard = solver.translate_exp(&Exp::Var(symbol));
        factor = guard.ite(&bv(2), &factor);
        expected = guard.ite(&shift(1), &expected);
    }
    let original = z3_binary_op!(Z3_mk_bvmul, value, factor);
    let rewritten = value.mk_bvmul(&factor);
    assert_eq!(rewritten.z3_ast, expected.z3_ast);
    prove_equal(&solver, &original, &rewritten);

    for factor in [guard.ite(&bv(3), &bv(8)), guard.ite(&bv(2), &factor)] {
        let original = z3_binary_op!(Z3_mk_bvmul, value, factor);
        assert_eq!(value.mk_bvmul(&factor).z3_ast, original.z3_ast);
    }
}

#[test]
fn signed_remainder_symbolic_power_of_two_is_equivalent() {
    configure_tastic(Tactic::Qfaufbv);
    for width in [1, 4, 8] {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let value = variable(&mut solver, width);
        let shift = variable(&mut solver, width);
        let one = Ast::mk_bv_u64(&context, width, 1);
        let divisor = one.mk_bvshl(&shift);
        let original = z3_binary_op!(Z3_mk_bvsrem, value, divisor);
        let rewritten = value.mk_bvsrem(&divisor);
        assert!(
            !unsafe { Z3_is_eq_ast(context.z3_ctx, original.z3_ast, rewritten.z3_ast) },
            "应去掉符号幂除数的除余电路"
        );
        prove_equal(&solver, &original, &rewritten);
    }
}

#[test]
fn signed_remainder_128_bit_boundaries_are_equivalent() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let value = variable(&mut solver, 128);
    let one = Ast::mk_bv_u64(&context, 128, 1);
    for shift in [0, 1, 3, 63, 64, 126, 127, 128, 255] {
        let divisor = one.mk_bvshl(&Ast::mk_bv_u64(&context, 128, shift));
        let original = z3_binary_op!(Z3_mk_bvsrem, value, divisor);
        prove_equal(&solver, &original, &value.mk_bvsrem(&divisor));
    }
    let minus_one = one.mk_bvneg();
    let divisor = one.mk_bvshl(&minus_one);
    let original = z3_binary_op!(Z3_mk_bvsrem, value, divisor);
    prove_equal(&solver, &original, &value.mk_bvsrem(&divisor));
}

#[test]
fn signed_remainder_of_extended_operands_is_equivalent() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let value = variable(&mut solver, 8);
    let divisor = variable(&mut solver, 8).sign_extend(8);
    for (dividend, width) in [(value.zero_extend(8), 9), (value.sign_extend(8), 8)] {
        let original = z3_binary_op!(Z3_mk_bvsrem, dividend, divisor);
        let left = dividend.extract(width - 1, 0);
        let right = divisor.extract(width - 1, 0);
        let remainder = z3_binary_op!(Z3_mk_bvsrem, left, right);
        let expected = if width == 9 { remainder.zero_extend(16 - width) } else { remainder.sign_extend(16 - width) };
        let rewritten = dividend.mk_bvsrem(&divisor);
        assert_eq!(rewritten.z3_ast, expected.z3_ast, "有符号余数应缩窄为 {width} 位");
        prove_equal(&solver, &original, &rewritten);
    }
}

#[test]
fn signed_remainder_of_extended_operands_handles_fixed_boundaries() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    for (value, divisor, unsigned, expected) in [
        (0, 128, true, 0),
        (255, 0, true, 255),
        (255, 255, true, 0),
        (255, 128, true, 127),
        (128, 0, false, 0xff80),
        (128, 255, false, 0),
        (129, 128, false, 0xff81),
    ] {
        let value = Ast::mk_bv_u64(&context, 8, value);
        let dividend = if unsigned { value.zero_extend(8) } else { value.sign_extend(8) };
        let divisor = Ast::mk_bv_u64(&context, 8, divisor).sign_extend(8);
        let mut rewritten = dividend.mk_bvsrem(&divisor);
        rewritten.simplify_native();
        assert_eq!(rewritten.z3_ast, Ast::mk_bv_u64(&context, 16, expected).z3_ast);
    }
}

#[test]
fn signed_remainder_of_extended_64_bit_operands_uses_65_bits() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let value = variable(&mut solver, 64).zero_extend(64);
    let divisor = variable(&mut solver, 64).sign_extend(64);
    let left = value.extract(64, 0);
    let right = divisor.extract(64, 0);
    let expected = z3_binary_op!(Z3_mk_bvsrem, left, right).zero_extend(63);
    assert_eq!(value.mk_bvsrem(&divisor).z3_ast, expected.z3_ast);
}

#[test]
fn signed_remainder_keeps_full_width_when_either_operand_requires_it() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let wide = variable(&mut solver, 128);
    let other_wide = variable(&mut solver, 128);
    let nearly_wide = variable(&mut solver, 127).zero_extend(1);
    let narrow = variable(&mut solver, 64).sign_extend(64);
    for (value, divisor) in [(&wide, &other_wide), (&wide, &narrow), (&nearly_wide, &narrow), (&narrow, &nearly_wide)] {
        let original = z3_binary_op!(Z3_mk_bvsrem, value, divisor);
        assert_eq!(value.mk_bvsrem(divisor).z3_ast, original.z3_ast);
    }
}

#[test]
fn signed_remainder_of_constants_uses_their_effective_signed_widths() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let value = variable(&mut solver, 3).sign_extend(13);
    for (bits, width) in [(3, 3), (9, 5), (0xfffd, 3), (0xfff7, 5)] {
        let divisor = Ast::mk_bv_u64(&context, 16, bits);
        let left = value.extract(width - 1, 0);
        let right = divisor.extract(width - 1, 0);
        let expected = z3_binary_op!(Z3_mk_bvsrem, left, right).sign_extend(16 - width);
        let rewritten = value.mk_bvsrem(&divisor);
        assert_eq!(rewritten.z3_ast, expected.z3_ast);
        prove_equal(&solver, &z3_binary_op!(Z3_mk_bvsrem, value, divisor), &rewritten);
    }
    let divisor = variable(&mut solver, 3).sign_extend(13);
    for (bits, unsigned) in [(0, true), (3, true), (0xfffc, false), (0xffff, false)] {
        let value = Ast::mk_bv_u64(&context, 16, bits);
        let left = value.extract(2, 0);
        let right = divisor.extract(2, 0);
        let remainder = z3_binary_op!(Z3_mk_bvsrem, left, right);
        let expected = if unsigned { remainder.zero_extend(13) } else { remainder.sign_extend(13) };
        let rewritten = value.mk_bvsrem(&divisor);
        assert_eq!(rewritten.z3_ast, expected.z3_ast);
        prove_equal(&solver, &z3_binary_op!(Z3_mk_bvsrem, value, divisor), &rewritten);
    }
}

#[test]
fn signed_remainder_nested_ite_divisor_is_equivalent() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let value = variable(&mut solver, 8);
    let shift = variable(&mut solver, 8);
    let zero = Ast::mk_bv_u64(&context, 8, 0);
    let one = Ast::mk_bv_u64(&context, 8, 1);
    let condition = value.mk_bvslt(&zero);
    let divisor = condition.ite(&zero, &shift.mk_bvslt(&zero).ite(&one, &one.mk_bvshl(&shift)));
    let original = z3_binary_op!(Z3_mk_bvsrem, value, divisor);
    let rewritten = value.mk_bvsrem(&divisor);
    assert!(!unsafe { Z3_is_eq_ast(context.z3_ctx, original.z3_ast, rewritten.z3_ast) });
    prove_equal(&solver, &original, &rewritten);
}

#[test]
fn is_power_of_two_or_zero_recognizes_zero_concat_ite_and_extract() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let value = variable(&mut solver, 8);
    let bv = |width, bits| Ast::mk_bv_u64(&context, width, bits);
    let guard = value.mk_bvslt(&bv(8, 0));
    let choice = guard.ite(&bv(4, 2), &bv(4, 4));
    let concat = bv(4, 0).mk_concat(&choice);
    let mut shared = concat.clone();
    for _ in 0..8 {
        shared = guard.ite(&shared, &shared);
    }
    for divisor in [concat, choice.zero_extend(4), choice.extract(1, 1).zero_extend(7), shared] {
        let mask = divisor.mk_bvsub(&bv(8, 1));
        let expected = guard.ite(&value.mk_bvneg().mk_bvand(&mask).mk_bvneg(), &value.mk_bvand(&mask));
        let rewritten = value.mk_bvsrem(&divisor);
        assert_eq!(rewritten.z3_ast, expected.z3_ast);
        prove_equal(&solver, &z3_binary_op!(Z3_mk_bvsrem, value, divisor), &rewritten);
    }

    let multiple = choice.mk_concat(&bv(4, 1));
    let original = z3_binary_op!(Z3_mk_bvsrem, value, multiple);
    assert_eq!(value.mk_bvsrem(&multiple).z3_ast, original.z3_ast);
}

#[test]
fn mk_bvurem_and_mk_bvudiv_power_of_two_and_narrowing() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let value = variable(&mut solver, 8);
    let shift = variable(&mut solver, 8);
    let bv = |bits| Ast::mk_bv_u64(&context, 8, bits);
    let zero = bv(0);
    let one = bv(1);
    let ones = zero.mk_bvnot();
    let power = one.mk_bvshl(&shift);
    let guard = value.mk_bvslt(&zero);
    for (divisor, expected_quotient) in [
        (bv(8), value.mk_bvlshr(&bv(3))),
        (bv(128), value.mk_bvlshr(&bv(7))),
        (power.clone(), power.mk_eq(&zero).ite(&ones, &value.mk_bvlshr(&shift))),
        (guard.ite(&bv(2), &bv(8)), guard.ite(&value.mk_bvlshr(&one), &value.mk_bvlshr(&bv(3)))),
        (guard.ite(&zero, &bv(8)), guard.ite(&ones, &value.mk_bvlshr(&bv(3)))),
    ] {
        let remainder = value.mk_bvurem(&divisor);
        assert_eq!(remainder.z3_ast, value.mk_bvand(&divisor.mk_bvsub(&one)).z3_ast);
        prove_equal(&solver, &z3_binary_op!(Z3_mk_bvurem, value, divisor), &remainder);
        let quotient = value.mk_bvudiv(&divisor);
        assert_eq!(quotient.z3_ast, expected_quotient.z3_ast);
        prove_equal(&solver, &z3_binary_op!(Z3_mk_bvudiv, value, divisor), &quotient);
    }
    for shift in [7, 8, 255] {
        let divisor = one.mk_bvshl(&bv(shift));
        let mut quotient = bv(255).mk_bvudiv(&divisor);
        let mut remainder = bv(255).mk_bvurem(&divisor);
        assert!(quotient.simplify_native() && remainder.simplify_native());
        let (expected_quotient, expected_remainder) = if shift == 7 { (1, 127) } else { (255, 255) };
        assert_eq!(quotient.z3_ast, bv(expected_quotient).z3_ast);
        assert_eq!(remainder.z3_ast, bv(expected_remainder).z3_ast);
    }

    let mut left = variable(&mut solver, 3).zero_extend(5);
    let mut right = variable(&mut solver, 4).zero_extend(4);
    for simplify in [false, true] {
        if simplify {
            assert!(left.simplify_native() && right.simplify_native());
        }
        for (dividend, divisor) in [(&left, &right), (&left, &bv(9)), (&bv(13), &right)] {
            let left_narrow = dividend.extract(3, 0);
            let right_narrow = divisor.extract(3, 0);
            let expected_remainder = z3_binary_op!(Z3_mk_bvurem, left_narrow, right_narrow).zero_extend(4);
            let expected_quotient = right_narrow
                .mk_eq(&Ast::mk_bv_u64(&context, 4, 0))
                .ite(&ones, &z3_binary_op!(Z3_mk_bvudiv, left_narrow, right_narrow).zero_extend(4));
            let remainder = dividend.mk_bvurem(divisor);
            let quotient = dividend.mk_bvudiv(divisor);
            assert_eq!(remainder.z3_ast, expected_remainder.z3_ast);
            assert_eq!(quotient.z3_ast, expected_quotient.z3_ast);
            prove_equal(&solver, &z3_binary_op!(Z3_mk_bvurem, dividend, divisor), &remainder);
            prove_equal(&solver, &z3_binary_op!(Z3_mk_bvudiv, dividend, divisor), &quotient);
        }
    }
    let bit = variable(&mut solver, 1).zero_extend(7);
    let other_bit = variable(&mut solver, 1).zero_extend(7);
    let quotient = bit.mk_bvudiv(&other_bit);
    assert!(quotient.rewrite_kind(decl_kind::ITE));
    prove_equal(&solver, &z3_binary_op!(Z3_mk_bvudiv, bit, other_bit), &quotient);

    let extended_zero = Ast::mk_bv_u64(&context, 4, 0).zero_extend(4);
    let mut quotient = extended_zero.mk_bvudiv(&extended_zero);
    assert!(quotient.simplify_native());
    assert_eq!(quotient.z3_ast, bv(255).z3_ast);
    let general = guard.ite(&bv(2), &bv(3));
    assert_eq!(value.mk_bvudiv(&general).z3_ast, z3_binary_op!(Z3_mk_bvudiv, value, general).z3_ast);
}

#[test]
fn mk_bvsmod_positive_power_of_two_uses_mask() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let bv = |bits| Ast::mk_bv_u64(&context, 8, bits);
    let value = variable(&mut solver, 8);
    for divisor in [bv(1), bv(8), bv(64)] {
        let rewritten = value.mk_bvsmod(&divisor);
        assert_eq!(rewritten.z3_ast, value.mk_bvand(&divisor.mk_bvsub(&bv(1))).z3_ast);
        prove_equal(&solver, &z3_binary_op!(Z3_mk_bvsmod, value, divisor), &rewritten);
    }
    let mut negative = bv(249).mk_bvsmod(&bv(8));
    assert!(negative.simplify_native());
    assert_eq!(negative.z3_ast, bv(1).z3_ast);
    for divisor in [bv(0), bv(3), bv(128), bv(248)] {
        assert_eq!(value.mk_bvsmod(&divisor).z3_ast, z3_binary_op!(Z3_mk_bvsmod, value, divisor).z3_ast);
    }
}

#[test]
fn general_divisors_keep_original_encoding() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let value = variable(&mut solver, 8);
    let arbitrary = variable(&mut solver, 8);
    let zero = Ast::mk_bv_u64(&context, 8, 0);
    let one = Ast::mk_bv_u64(&context, 8, 1);
    let three = Ast::mk_bv_u64(&context, 8, 3);
    for divisor in
        [arbitrary.clone(), three.clone(), three.mk_bvshl(&arbitrary), value.mk_bvslt(&zero).ite(&one, &three)]
    {
        let original = z3_binary_op!(Z3_mk_bvsrem, value, divisor);
        let result = value.mk_bvsrem(&divisor);
        assert!(unsafe { Z3_is_eq_ast(context.z3_ctx, original.z3_ast, result.z3_ast) });
    }
}

#[test]
fn operator_named_uninterpreted_function_is_not_rewritten() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let value = variable(&mut solver, 8);
    let one = Ast::mk_bv_u64(&context, 8, 1);
    unsafe {
        let ctx = context.z3_ctx;
        let name = CString::new("bvshl").unwrap();
        let symbol = Z3_mk_string_symbol(ctx, name.as_ptr());
        let sort = Z3_get_sort(ctx, value.z3_ast);
        let declaration = Z3_mk_func_decl(ctx, symbol, 2, [sort, sort].as_ptr(), sort);
        Z3_inc_ref(ctx, Z3_func_decl_to_ast(ctx, declaration));
        let node = Z3_mk_app(ctx, declaration, 2, [one.z3_ast, value.z3_ast].as_ptr());
        Z3_inc_ref(ctx, node);
        let divisor = Ast { z3_ast: node, ctx: &context };
        let original = z3_binary_op!(Z3_mk_bvsrem, value, divisor);
        assert!(Z3_is_eq_ast(ctx, original.z3_ast, value.mk_bvsrem(&divisor).z3_ast));
        Z3_dec_ref(ctx, Z3_func_decl_to_ast(ctx, declaration));
    }
}

#[test]
fn syntax_recognition_budget_keeps_original_encoding() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let value = variable(&mut solver, 8);
    let shift = variable(&mut solver, 8);
    let mut divisor = Ast::mk_bv_u64(&context, 8, 1);
    for _ in 0..40 {
        divisor = divisor.mk_bvshl(&shift);
    }
    let original = z3_binary_op!(Z3_mk_bvsrem, value, divisor);
    assert!(unsafe { Z3_is_eq_ast(context.z3_ctx, original.z3_ast, value.mk_bvsrem(&divisor).z3_ast) });
}
