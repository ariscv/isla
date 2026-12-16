//! 每条改写都在无路径前提下证明差异不可满足。
use super::*;
use rewrite::{apply, BvRewrite};

mod range;

fn variable<'ctx>(solver: &mut Solver<'ctx, B64>, width: u32) -> Ast<'ctx> {
    let sym = solver.declare_bitvector(width, SourceLoc::unknown());
    solver.translate_exp(&Exp::Var(sym))
}

fn raw_product<'ctx>(a: &Ast<'ctx>, b: &Ast<'ctx>) -> Ast<'ctx> {
    z3_binary_op!(Z3_mk_bvmul, a, b)
}

pub(super) fn equivalent(context: &Context, a: &Ast, b: &Ast) {
    unsafe {
        let solver = Z3_mk_solver(context.z3_ctx);
        Z3_solver_inc_ref(context.z3_ctx, solver);
        let different = a.mk_eq(b).mk_not();
        Z3_solver_assert(context.z3_ctx, solver, different.z3_ast);
        let result = match Z3_solver_check(context.z3_ctx, solver) {
            Z3_L_FALSE => SmtResult::Unsat,
            Z3_L_TRUE => SmtResult::Sat,
            _ => panic!("等价证明未得出结论：{}", z3_reason_unknown(context, solver)),
        };
        assert_eq!(result, SmtResult::Unsat);
        Z3_solver_dec_ref(context.z3_ctx, solver);
    }
}

fn narrow(ast: Ast<'_>) -> Ast<'_> {
    unsafe {
        let (app, kind) = rewrite::application(ast.ctx.z3_ctx, ast.z3_ast).unwrap();
        rewrite::narrow::Analysis::default().rewrite(ast.ctx, ast.z3_ast, app, kind).unwrap_or(ast)
    }
}

#[test]
fn signed_product_guard_requires_matching_low_factors_and_a_real_sign_extension() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let left = variable(&mut solver, 4);
    let right = variable(&mut solver, 4);
    let prefix = variable(&mut solver, 4);
    let wide_left = prefix.mk_concat(&left);
    let wide_right = right.sign_extend(4);
    let product = raw_product(&wide_left, &wide_right);
    let low = raw_product(&right, &left);
    let sign = low.extract(3, 3);
    let repeated = sign.mk_concat(&sign).mk_concat(&sign).mk_concat(&sign).mk_concat(&low);
    for original in [product.mk_eq(&low.sign_extend(4)), repeated.mk_eq(&product)] {
        let guarded = narrow(original.clone());
        assert!(guarded.rewrite_kind(decl_kind::OR));
        equivalent(&ctx, &guarded, &original);
        for (high, first, second, expected) in [(15, 14, 15, true), (0, 3, 2, true), (0, 7, 2, false), (1, 1, 1, false)]
        {
            let fixed = [(prefix.clone(), high), (left.clone(), first), (right.clone(), second)]
                .map(|(term, value)| (term, Ast::mk_bv_u64(&ctx, 4, value)));
            let mut result = guarded.substitute_and_simplify(&fixed).unwrap();
            assert_eq!(result.structural_bool(), Some(expected));
        }
    }
    for unrelated in [low.zero_extend(4), raw_product(&left, &left).sign_extend(4), prefix.mk_concat(&low)] {
        let original = product.mk_eq(&unrelated);
        assert_eq!(narrow(original.clone()).z3_ast, original.z3_ast);
    }
}

#[test]
fn effective_width_add_and_sub_keep_carry_and_borrow() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = variable(&mut solver, 64);
    let y = variable(&mut solver, 64);
    let zero_extended = [x.zero_extend(64), y.zero_extend(64)];
    let sign_extended = [x.sign_extend(64), y.sign_extend(64)];
    let top = 1u128 << 63;
    let max = u128::from(u64::MAX);
    let wide = |value: u128| Ast::mk_bv(&ctx, 128, &(0..128).map(|bit| value >> bit & 1 == 1).collect::<Vec<_>>());
    for (original, extension, width, left, right, expected) in [
        (zero_extended[0].mk_bvadd(&zero_extended[1]), decl_kind::ZERO_EXT, 65, max, max, max * 2),
        (zero_extended[0].mk_bvsub(&zero_extended[1]), decl_kind::SIGN_EXT, 65, 0, max, 0u128.wrapping_sub(max)),
        (sign_extended[0].mk_bvadd(&sign_extended[1]), decl_kind::SIGN_EXT, 65, top, top, 0u128.wrapping_sub(top * 2)),
        (sign_extended[0].mk_bvsub(&sign_extended[1]), decl_kind::SIGN_EXT, 65, top - 1, top, max),
        (zero_extended[0].mk_bvadd(&sign_extended[1]), decl_kind::SIGN_EXT, 66, max, top - 1, max + top - 1),
    ] {
        let result = narrow(original.clone());
        assert!(result.rewrite_kind(extension));
        assert_eq!(result.rewrite_args()[0].bv_width(), Some(width));
        equivalent(&ctx, &original, &result);
        let inputs =
            x.mk_eq(&Ast::mk_bv_u64(&ctx, 64, left as u64)).mk_and(&y.mk_eq(&Ast::mk_bv_u64(&ctx, 64, right as u64)));
        equivalent(&ctx, &inputs.mk_and(&result.mk_eq(&wide(expected))), &inputs);
    }
}

#[test]
fn effective_width_comparisons_keep_nested_choices_and_unsigned_negative_order() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = variable(&mut solver, 8);
    let y = variable(&mut solver, 8);
    let z = variable(&mut solver, 8);
    let bv = |n, v| Ast::mk_bv_u64(&ctx, n, v);
    let c = x.mk_eq(&bv(8, 0));
    let d = z.mk_eq(&bv(8, 255));
    let positive = c.ite(&y.zero_extend(120), &d.ite(&z.zero_extend(120), &bv(128, 255)));
    let negative = y.sign_extend(120);
    let difference = positive.mk_bvsub(&negative);
    for original in [
        difference.mk_bvsle(&positive),
        difference.mk_bvslt(&positive),
        difference.mk_bvsge(&positive),
        difference.mk_bvsgt(&positive),
        difference.mk_bvule(&positive),
        difference.mk_bvult(&positive),
        difference.mk_bvuge(&positive),
        difference.mk_bvugt(&positive),
        difference.mk_eq(&positive),
    ] {
        let result = narrow(original.clone());
        assert!(result.rewrite_args().iter().all(|arg| arg.bv_width() == Some(10)));
        equivalent(&ctx, &original, &result);
    }
    let inputs = c.mk_and(&y.mk_eq(&bv(8, 255)));
    let signed = narrow(negative.mk_bvslt(&positive));
    let unsigned = narrow(negative.mk_bvult(&positive));
    equivalent(&ctx, &inputs.mk_and(&signed), &inputs);
    equivalent(&ctx, &inputs.mk_and(&unsigned), &Ast::mk_bool(&ctx, false));
}

#[test]
fn effective_width_rejects_modular_overflow_and_false_sign_extension() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let a = variable(&mut solver, 7);
    let b = variable(&mut solver, 7);
    let c = variable(&mut solver, 1);
    let u = a.zero_extend(1);
    let v = b.zero_extend(1);
    let signed_a = a.sign_extend(1);
    let signed_b = b.sign_extend(1);
    let false_extension = c.mk_concat(&c).mk_concat(&a);
    let nine_bit_zero = Ast::mk_bv_u64(&ctx, 9, 0);
    for original in [
        u.mk_bvadd(&v).mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 2)),
        signed_a.mk_bvadd(&signed_b).mk_bvsub(&Ast::mk_bv_u64(&ctx, 8, 1)),
        false_extension.mk_bvugt(&nine_bit_zero),
    ] {
        assert_eq!(narrow(original.clone()).z3_ast, original.z3_ast);
    }
}

#[test]
fn effective_width_rejects_negation_overflow_at_signed_minimum() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let input = variable(&mut solver, 1);
    let zero = Ast::mk_bv_u64(&ctx, 8, 0);
    let minimum = Ast::mk_bv_u64(&ctx, 8, 128);
    let selected = input.mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
    let operand = selected.ite(&minimum, &zero);
    let negated = operand.mk_bvneg();
    let original = negated.mk_bvslt(&zero);
    let result = narrow(original.clone());
    assert_eq!(result.z3_ast, original.z3_ast);
    equivalent(&ctx, &result, &selected);
    let extended = negated.sign_extend(120).mk_bvslt(&zero.zero_extend(120));
    let result = narrow(extended.clone());
    assert!(result.rewrite_kind(decl_kind::SLT));
    assert!(result.rewrite_args().iter().all(|arg| arg.bv_width() == Some(8)));
    equivalent(&ctx, &extended, &result);
    equivalent(&ctx, &result, &selected);
}

#[test]
fn effective_width_translates_normalized_extensions_and_wide_nary_sum() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let a = solver.declare_bitvector(64, info);
    let b = solver.declare_bitvector(64, info);
    let ea = solver.define_const(Exp::ZeroExtend(65, Box::new(Exp::Var(a))), info);
    let eb = solver.define_const(Exp::SignExtend(65, Box::new(Exp::Var(b))), info);
    let left = solver.translate_exp(&Exp::Var(ea));
    let right = solver.translate_exp(&Exp::Var(eb));
    assert!(left.rewrite_kind(decl_kind::CONCAT) && right.rewrite_kind(decl_kind::CONCAT));
    let sum = narrow(solver.translate_exp(&Exp::Bvadd(Box::new(Exp::Var(ea)), Box::new(Exp::Var(eb)))));
    assert!(sum.rewrite_kind(decl_kind::SIGN_EXT));
    assert_eq!(sum.rewrite_args()[0].bv_width(), Some(66));
    equivalent(&ctx, &left.mk_bvadd(&right), &sum);

    let other = variable(&mut solver, 64).zero_extend(65);
    let mut nary = left.mk_bvadd(&other).mk_bvadd(&Ast::mk_bv_u64(&ctx, 129, 1));
    nary.simplify();
    assert_eq!(nary.rewrite_args().len(), 3);
    let comparison = nary.mk_bvsle(&Ast::mk_bv_u64(&ctx, 129, 100));
    let result = narrow(comparison.clone());
    assert!(result.rewrite_kind(decl_kind::ULEQ));
    assert!(result.rewrite_args().iter().all(|arg| arg.bv_width() == Some(65)));
    equivalent(&ctx, &comparison, &result);
}

#[test]
fn effective_width_handles_constant_multiples_in_normalized_arithmetic() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = variable(&mut solver, 8);
    let y = variable(&mut solver, 8);
    let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
    let negative = raw_product(&Ast::mk_bv(&ctx, 128, &[true; 128]), &y.zero_extend(120));
    let scaled = raw_product(&bv(128, 4), &x.zero_extend(120));
    let original = scaled.mk_bvadd(&negative);
    let result = narrow(original.clone());
    assert!(result.rewrite_kind(decl_kind::SIGN_EXT));
    assert_eq!(result.rewrite_args()[0].bv_width(), Some(11));
    equivalent(&ctx, &original, &result);
    for (a, b, expected) in [(0, 255, -255i128), (255, 0, 1020)] {
        let inputs = x.mk_eq(&bv(8, a)).mk_and(&y.mk_eq(&bv(8, b)));
        let expected = Ast::mk_bv(&ctx, 128, &(0..128).map(|bit| expected >> bit & 1 == 1).collect::<Vec<_>>());
        equivalent(&ctx, &inputs.mk_and(&result.mk_eq(&expected)), &inputs);
    }
}

#[test]
fn effective_width_uses_one_signed_bit_for_zero_and_minus_one() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let bit = variable(&mut solver, 1);
    let wide = bit.sign_extend(127);
    let zero = Ast::mk_bv_u64(&ctx, 128, 0);
    for (original, expected) in [
        (wide.mk_bvsgt(&zero), [false, false]),
        (wide.mk_bvuge(&zero), [true, true]),
        (wide.mk_eq(&zero), [true, false]),
    ] {
        let result = narrow(original.clone());
        assert!(result.rewrite_args().iter().all(|arg| arg.bv_width() == Some(1)));
        equivalent(&ctx, &original, &result);
        for (value, expected) in [0, 1].into_iter().zip(expected) {
            let input = bit.mk_eq(&Ast::mk_bv_u64(&ctx, 1, value));
            equivalent(&ctx, &input.mk_and(&result.mk_eq(&Ast::mk_bool(&ctx, expected))), &input);
        }
    }
}

#[test]
fn effective_width_reuses_shared_choice_arms_across_deep_dags() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = variable(&mut solver, 8);
    let y = variable(&mut solver, 8);
    let mut left = x.zero_extend(120);
    let mut right = y.zero_extend(120);
    let mut inputs = x.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 0)).mk_and(&y.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 255)));
    for i in 0..40 {
        let selector = variable(&mut solver, 8).mk_eq(&Ast::mk_bv_u64(&ctx, 8, i));
        (left, right) = (selector.ite(&left, &right), selector.ite(&right, &left));
        inputs = inputs.mk_and(&selector.mk_eq(&Ast::mk_bool(&ctx, i != 39)));
    }
    let original = left.mk_bvule(&right);
    let rewritten = narrow(original.clone());
    assert!(rewritten.rewrite_args().iter().all(|arg| arg.bv_width() == Some(8)));
    equivalent(&ctx, &original, &rewritten);
    let args = rewritten.rewrite_args();
    equivalent(&ctx, &inputs.mk_and(&args[0].mk_eq(&Ast::mk_bv_u64(&ctx, 8, 255))), &inputs);
    equivalent(&ctx, &inputs.mk_and(&args[1].mk_eq(&Ast::mk_bv_u64(&ctx, 8, 0))), &inputs);
    equivalent(&ctx, &inputs.mk_and(&rewritten.mk_not()), &inputs);
}

#[test]
fn native_effective_width_reuses_lowered_nodes_across_submissions() {
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::native_effective_width_reuses_lowered_nodes_across_submissions"
    )) {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = variable(&mut solver, 8).zero_extend(120);
    let y = variable(&mut solver, 8).zero_extend(120);
    let shared = x.mk_bvadd(&y).mk_bvule(&Ast::mk_bv_u64(&ctx, 128, 255));
    let negated = shared.mk_not();
    let lower = |ast: &Ast| unsafe { rewrite::narrow::lower(&ctx, &[ast.z3_ast]).unwrap().pop().unwrap() };
    let hits = || rewrite::diagnostics()["effective-width"].as_u64().unwrap();
    let before = hits();
    equivalent(&ctx, &shared, &lower(&shared));
    let after_first = hits();
    assert!(after_first > before);
    equivalent(&ctx, &negated, &lower(&negated));
    equivalent(&ctx, &shared, &lower(&shared));
    assert_eq!(hits(), after_first);
}

#[test]
fn native_effective_width_preserves_prefix_shape_and_submits_narrow_comparisons() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(64, info);
    let y = solver.declare_bitvector(64, info);
    let add = Exp::Bvadd(
        Box::new(Exp::ZeroExtend(64, Box::new(Exp::Var(x)))),
        Box::new(Exp::ZeroExtend(64, Box::new(Exp::Var(y)))),
    );
    let comparison = Exp::Bvsle(Box::new(add), Box::new(crate::primop_util::smt_i128(42)));
    let original = solver.translate_exp(&comparison);
    assert!(original.rewrite_kind(decl_kind::SLEQ));
    assert_eq!(original.rewrite_args()[0].bv_width(), Some(128));
    solver.assert(comparison);
    let logical_prefix = unsafe { witness_shadow::owned_ast(&ctx, solver.native_assertion_asts().next().unwrap()) };
    equivalent(&ctx, &original, &logical_prefix);
    assert_eq!(logical_prefix.rewrite_args()[0].bv_width(), Some(128));
    unsafe {
        let z3 = ctx.z3_ctx;
        let assertions = Z3_solver_get_assertions(z3, solver.z3_solver);
        let submitted = witness_shadow::owned_ast(&ctx, Z3_ast_vector_get(z3, assertions, 0));
        assert!(submitted.rewrite_kind(decl_kind::NOT));
        let comparison = submitted.mk_not();
        assert!(comparison.rewrite_kind(decl_kind::ULT));
        assert!(comparison.rewrite_args().iter().all(|arg| arg.bv_width() == Some(65)));
        equivalent(&ctx, &original, &submitted);
    }
}

#[test]
fn application_and_rewrite_args_cast_matches_z3_to_app() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let z3 = ctx.z3_ctx;
    let a = Ast::mk_bv_u64(&ctx, 8, 3);
    let b = Ast::mk_bv_u64(&ctx, 8, 5);
    let sum = a.mk_bvadd(&b);
    let eq = a.mk_eq(&b);
    let not = eq.mk_not();
    let cases: [(&Ast, u32, &[Z3_ast]); 4] = [
        (&a, decl_kind::BNUM, &[]),
        (&sum, decl_kind::BADD, &[a.z3_ast, b.z3_ast]),
        (&eq, decl_kind::EQ, &[a.z3_ast, b.z3_ast]),
        (&not, decl_kind::NOT, &[eq.z3_ast]),
    ];
    for (term, kind, expected_args) in cases {
        unsafe {
            assert_eq!(rewrite::application(z3, term.z3_ast), Some((Z3_to_app(z3, term.z3_ast), kind)));
        }
        let args = term.rewrite_args().into_iter().map(|arg| arg.z3_ast).collect::<Vec<_>>();
        assert_eq!(args, expected_args);
    }

    let mut solver = Solver::<B64>::new(&ctx);
    let local = variable(&mut solver, 8);
    let body = local.mk_eq(&a);
    unsafe {
        let bound = Z3_to_app(z3, local.z3_ast);
        let quantified = Z3_mk_forall_const(z3, 0, 1, &bound, 0, ptr::null(), body.z3_ast);
        assert_eq!(rewrite::application(z3, quantified), None);
    }
}

#[test]
fn mask_identity_all_symbolic_values_and_operand_orders() {
    configure_tastic(Tactic::Qfaufbv);
    for width in [1, 2, 3, 8, 64, 128] {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let a = variable(&mut solver, width);
        let b = variable(&mut solver, width);
        for xor in [a.mk_bvxor(&b), b.mk_bvxor(&a)] {
            for inner in [a.mk_bvnot().mk_bvor(&xor), xor.mk_bvor(&a.mk_bvnot())] {
                let original = inner.mk_bvnot();
                let rewritten = apply(original.clone(), BvRewrite::parse("mask-and").unwrap());
                assert!(unsafe { Z3_is_eq_ast(context.z3_ctx, rewritten.z3_ast, a.mk_bvand(&b).z3_ast) });
                equivalent(&context, &original, &rewritten);
                let unchanged = apply(original.clone(), BvRewrite::parse("false").unwrap());
                assert_eq!(original.z3_ast, unchanged.z3_ast);
            }
        }
    }
}

#[test]
fn sign_bound_exhaustive_small_widths_and_rejected_boundaries() {
    configure_tastic(Tactic::Qfaufbv);
    for m in 1..=4 {
        for n in m + 1..=6 {
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            let base = variable(&mut solver, m);
            for c in 0..1u64 << n {
                for mut extended in [base.sign_extend(n - m), base.sign_extend(n - m)] {
                    // 默认化简会把符号扩展变成重复符号位的 concat。
                    if c % 2 == 0 {
                        extended.simplify();
                    }
                    let original = extended.mk_bvule(&Ast::mk_bv_u64(&context, n, c));
                    let result = apply(original.clone(), BvRewrite::parse("sign-bound").unwrap());
                    let expected = c >= (1 << (m - 1)) - 1 && c < (1 << (n - 1));
                    assert_eq!(result.z3_ast != original.z3_ast, expected, "m={m} n={n} c={c}");
                    equivalent(&context, &original, &result);
                }
            }
        }
    }
}

#[test]
fn sign_bound_folds_non_negative_signed_comparisons() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = variable(&mut solver, 64);
    let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
    let zero = bv(128, 0);
    let negative = Ast::mk_bv(&ctx, 128, &[true; 128]);
    let extended = bv(64, 0).mk_concat(&x);
    let rules = BvRewrite::parse("sign-bound").unwrap();
    let disabled = BvRewrite::parse("false").unwrap();
    for (input, expected) in [
        (zero.mk_bvsle(&extended), true),
        (zero.mk_bvsle(&raw_product(&bv(128, 4), &extended)), true),
        (zero.mk_bvsle(&raw_product(&extended, &bv(128, 5))), true),
        (zero.mk_bvsle(&raw_product(&bv(128, 4), &x.zero_extend(64)).mk_bvadd(&bv(128, 8))), true),
        (extended.mk_bvslt(&zero), false),
        (extended.mk_bvsge(&negative), true),
        (negative.mk_bvsgt(&extended), false),
        (extended.mk_bvsle(&negative), false),
        (negative.mk_bvslt(&extended), true),
        (negative.mk_bvsge(&extended), false),
        (extended.mk_bvsgt(&negative), true),
    ] {
        let result = apply(input.clone(), rules);
        assert_eq!(result.z3_ast, Ast::mk_bool(&ctx, expected).z3_ast);
        assert_eq!(apply(input.clone(), disabled).z3_ast, input.z3_ast);
        equivalent(&ctx, &input, &result);
    }

    for input in [
        bv(64, 0).mk_bvsle(&x),
        bv(65, 0).mk_bvsle(&raw_product(&bv(65, 4), &bv(1, 0).mk_concat(&x))),
        bv(66, 0).mk_bvsle(&raw_product(&bv(66, 5), &bv(2, 0).mk_concat(&x))),
        bv(128, 1).mk_bvsle(&extended),
        extended.mk_bvsle(&zero),
        zero.mk_bvslt(&extended),
        zero.mk_bvsge(&extended),
        extended.mk_bvsgt(&zero),
    ] {
        assert_eq!(apply(input.clone(), rules).z3_ast, input.z3_ast);
    }
}

#[test]
fn leading_zeros_lower_bound_handles_nary_bvadd_and_folds_sign_bound() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
    let a = variable(&mut solver, 64);
    let b = variable(&mut solver, 64);
    let rules = BvRewrite::parse("sign-bound").unwrap();
    for (width, expected) in [(128, 63), (129, 64)] {
        let prefix = bv(width - 64, 0);
        let mut sum = bv(width, 1).mk_bvadd(&prefix.mk_concat(&a)).mk_bvadd(&prefix.mk_concat(&b));
        sum.simplify();
        assert!(sum.rewrite_kind(decl_kind::BADD));
        assert_eq!(sum.rewrite_args().len(), 3);
        assert_eq!(unsafe { rewrite::leading_zeros_lower_bound(ctx.z3_ctx, sum.z3_ast, 8) }, expected);
        equivalent(&ctx, &sum.extract(width - 1, width - expected), &bv(expected, 0));

        let original = bv(width, 0).mk_bvsle(&sum);
        let rewritten = apply(original.clone(), rules);
        assert_eq!(rewritten.z3_ast, Ast::mk_bool(&ctx, true).z3_ast);
        equivalent(&ctx, &original, &rewritten);
    }

    let width = 128;
    let a = bv(1, 0).mk_concat(&variable(&mut solver, width - 1));
    let b = bv(1, 0).mk_concat(&variable(&mut solver, width - 1));
    let mut sum = bv(width, 2).mk_bvadd(&a).mk_bvadd(&b);
    sum.simplify();
    assert_eq!(sum.rewrite_args().len(), 3);
    assert_eq!(unsafe { rewrite::leading_zeros_lower_bound(ctx.z3_ctx, sum.z3_ast, 8) }, 0);
    let original = bv(width, 0).mk_bvsle(&sum);
    assert_eq!(apply(original.clone(), rules).z3_ast, original.z3_ast);
}

#[test]
fn extract_in_leading_zero_region_of_concat_folds_to_zero() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let a = solver.declare_bitvector(64, info);
    let wide = solver.define_const(Exp::ZeroExtend(64, Box::new(Exp::Var(a))), info);
    let concat = solver.translate_exp(&Exp::Var(wide));
    assert!(concat.rewrite_kind(decl_kind::CONCAT));

    let calls = AST_SIMPLIFY_CALLS.get();
    let high = solver.define_const(Exp::Extract(127, 64, Box::new(Exp::Var(wide))), info);
    let rewritten = solver.translate_exp(&Exp::Var(high));
    assert_eq!(rewritten.z3_ast, Ast::mk_bv_u64(&ctx, 64, 0).z3_ast);
    assert_eq!(AST_SIMPLIFY_CALLS.get(), calls);
    equivalent(&ctx, &concat.extract(127, 64), &rewritten);
    assert!(concat.zero_extension_slice(127, 63).is_none());

    let shifted = concat.mk_bvlshr(&Ast::mk_bv_u64(&ctx, 128, 1));
    let rewritten = shifted.zero_extension_slice(127, 63).expect("切片完全落在前导零区间");
    assert_eq!(rewritten.z3_ast, Ast::mk_bv_u64(&ctx, 65, 0).z3_ast);
    equivalent(&ctx, &shifted.extract(127, 63), &rewritten);
}

#[test]
fn sign_bound_propagates_through_shifts_bitwise_operations_and_ite() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = variable(&mut solver, 128);
    let bv = |value| Ast::mk_bv_u64(&ctx, 128, value);
    let wide_shift = Ast::mk_bv(&ctx, 128, &(0..128).map(|i| i == 64).collect::<Vec<_>>());
    let term = x.mk_bvand(&bv(1));
    let guard = x.mk_eq(&bv(0));
    let rules = BvRewrite::parse("sign-bound").unwrap();
    for value in [
        x.mk_bvshl(&wide_shift),
        x.mk_bvlshr(&wide_shift),
        x.mk_bvlshr(&bv(1)),
        term.mk_bvshl(&bv(126)),
        term.mk_bvor(&bv(2)),
        term.mk_bvxor(&bv(2)),
        term.mk_bvadd(&bv(0)),
        guard.ite(&term, &bv(2)),
        raw_product(&x, &bv(0)),
        bv(0).mk_concat(&term).mk_concat(&x),
    ] {
        let zero = Ast::mk_bv_u64(&ctx, value.bv_width().unwrap(), 0);
        let input = zero.mk_bvsle(&value);
        let result = apply(input.clone(), rules);
        assert_eq!(result.z3_ast, Ast::mk_bool(&ctx, true).z3_ast);
        equivalent(&ctx, &input, &result);
    }

    for value in [
        x.mk_bvlshr(&x),
        term.mk_bvshl(&bv(127)),
        term.mk_bvor(&x),
        term.mk_bvxor(&x),
        guard.ite(&term, &x),
        (0..8).fold(term, |value, _| value.mk_bvor(&bv(0))),
    ] {
        let input = bv(0).mk_bvsle(&value);
        assert_eq!(apply(input.clone(), rules).z3_ast, input.z3_ast);
    }
}

#[test]
fn data_ite_nested_shared_dag_is_equivalent_and_linear() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let ty = solver.get_enum(crate::ir::Name::from_u32(900), 3);
    let first = Ast::mk_enum_member(&solver.enums, ty, 0);
    let second = Ast::mk_enum_member(&solver.enums, ty, 1);
    let mut a = first.clone();
    let mut b = second.clone();
    for _ in 0..80 {
        let c = solver.declare_const(Ty::Bool, info);
        let c = solver.translate_exp(&Exp::Var(c));
        let next_a = c.ite(&a, &b);
        b = c.ite(&b, &a);
        a = next_a;
    }
    for (original, expected_nodes) in [(a.mk_eq(&first), 241), (first.mk_eq(&a), 241), (a.mk_eq(&b), 401)] {
        let result = apply(original.clone(), BvRewrite::parse("data-ite-eq").unwrap());
        assert_ne!(result.z3_ast, original.z3_ast);
        equivalent(&context, &original, &result);
        let mut pending = vec![result.z3_ast];
        let mut seen = HashSet::new();
        while let Some(node) = pending.pop() {
            if !seen.insert(node) {
                continue;
            }
            unsafe {
                if Z3_get_ast_kind(context.z3_ctx, node) == AstKind::App {
                    let app = Z3_to_app(context.z3_ctx, node);
                    pending.extend(
                        (0..Z3_get_app_num_args(context.z3_ctx, app)).map(|i| Z3_get_app_arg(context.z3_ctx, app, i)),
                    );
                }
            }
        }
        assert_eq!(seen.len(), expected_nodes, "共享数据选择 DAG 的原生节点数");
    }
}

#[test]
fn data_ite_equality_survives_dropping_input() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let [mut matches, mut differs] = {
        let mut solver = Solver::<B64>::new(&ctx);
        let ty = solver.get_enum(crate::ir::Name::from_u32(901), 3);
        let first = Ast::mk_enum_member(&solver.enums, ty, 0);
        let second = Ast::mk_enum_member(&solver.enums, ty, 1);
        let third = Ast::mk_enum_member(&solver.enums, ty, 2);
        let false_guard = Ast::mk_bv_u64(&ctx, 8, 3).mk_eq(&Ast::mk_bv_u64(&ctx, 8, 5));
        let true_guard = false_guard.mk_not();
        let choice = false_guard.ite(&first, &true_guard.ite(&second, &third));
        let rules = BvRewrite::parse("data-ite-eq").unwrap();
        [apply(choice.mk_eq(&second), rules), apply(third.mk_eq(&choice), rules)]
    };
    assert!(matches.rewrite_kind(decl_kind::ITE));
    assert!(differs.rewrite_kind(decl_kind::ITE));
    assert!(matches.simplify());
    assert!(differs.simplify());
    assert_eq!(matches.get_bool_value(), Some(true));
    assert_eq!(differs.get_bool_value(), Some(false));
}

#[test]
fn sign_bound_wide_and_non_sign_extension_inputs() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = variable(&mut solver, 12);
    let mut extended = x.sign_extend(116);
    extended.simplify();
    let original = extended.mk_bvule(&Ast::mk_bv_u64(&context, 128, 0x10000000));
    let result = apply(original.clone(), BvRewrite::parse("sign-bound").unwrap());
    assert_ne!(original.z3_ast, result.z3_ast);
    equivalent(&context, &original, &result);
    let high = variable(&mut solver, 1);
    let wrong = high.mk_concat(&x);
    let original = wrong.mk_bvule(&Ast::mk_bv_u64(&context, 13, 4095));
    assert_eq!(apply(original.clone(), BvRewrite::parse("sign-bound").unwrap()).z3_ast, original.z3_ast);
    let limit = variable(&mut solver, 128);
    let original = extended.mk_bvule(&limit);
    assert_eq!(apply(original.clone(), BvRewrite::parse("sign-bound").unwrap()).z3_ast, original.z3_ast);
}

#[test]
fn rewrite_misses_preserve_ast_identity() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let [a, b, c] = std::array::from_fn(|_| variable(&mut solver, 8));
    let guard = a.mk_eq(&b);
    let id = solver.get_enum(Name::from_u32(902), 2);
    let first = Ast::mk_enum_member(&solver.enums, id, 0);
    let second = Ast::mk_enum_member(&solver.enums, id, 1);
    let extended = a.sign_extend(4);
    let limit = Ast::mk_bv_u64(&ctx, 12, 127);
    for input in [
        first.mk_eq(&second),
        guard.ite(&a, &b).mk_eq(&c),
        a.mk_bvnot().mk_bvor(&b).mk_bvnot(),
        a.mk_bvnot().mk_bvor(&b.mk_bvxor(&c)).mk_bvnot(),
        a.mk_bvnot().mk_bvand(&a.mk_bvxor(&b)).mk_bvnot(),
        extended.mk_bvult(&limit),
        extended.mk_bvsle(&limit),
        extended.mk_bvslt(&limit),
        limit.mk_bvule(&extended),
        a.sign_extend(0).mk_bvule(&Ast::mk_bv_u64(&ctx, 8, 127)),
    ] {
        assert_eq!(apply(input.clone(), BvRewrite::default()).z3_ast, input.z3_ast);
    }
}

#[test]
fn sign_bound_preserves_concat_leaf_order_and_exact_bounds() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let base = variable(&mut solver, 8);
    let sign = base.extract(7, 7);
    let other = variable(&mut solver, 1);
    let expected = sign.mk_eq(&Ast::mk_bv_u64(&ctx, 1, 0));
    for input in [base.sign_extend(3), sign.mk_concat(&sign).mk_concat(&sign.mk_concat(&base))] {
        for (bound, matches) in [(126, false), (127, true), (1023, true), (1024, false)] {
            let source = input.mk_bvule(&Ast::mk_bv_u64(&ctx, 11, bound));
            let result = apply(source.clone(), BvRewrite::default());
            assert_eq!(result.z3_ast, if matches { expected.z3_ast } else { source.z3_ast });
        }
    }
    let inverted = base.mk_bvnot();
    let inverted_sign = sign.mk_bvnot();
    let source = inverted_sign.mk_concat(&inverted).mk_bvule(&Ast::mk_bv_u64(&ctx, 9, 127));
    let expected = inverted_sign.mk_eq(&Ast::mk_bv_u64(&ctx, 1, 0));
    assert_eq!(apply(source, BvRewrite::default()).z3_ast, expected.z3_ast);
    for input in [
        other.mk_concat(&sign).mk_concat(&sign.mk_concat(&base)),
        sign.mk_concat(&base).mk_concat(&other),
        inverted.extract(7, 7).mk_concat(&inverted),
    ] {
        let source = input.mk_bvule(&Ast::mk_bv_u64(&ctx, input.bv_width().unwrap(), 127));
        assert_eq!(apply(source.clone(), BvRewrite::default()).z3_ast, source.z3_ast);
    }
}

#[test]
fn sign_extension_base_handles_shared_concat_and_stopping() {
    if !crate::run_in_test_process(concat!(module_path!(), "::sign_extension_base_handles_shared_concat_and_stopping"))
    {
        return;
    }
    use crate::executor::program_control::{CheckScope, ProgramControl};

    configure_tastic(Tactic::Default);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let base = variable(&mut solver, 8);
    let sign = base.extract(7, 7);
    let small = sign.mk_concat(&base);
    {
        let control = ProgramControl::install();
        let checks = CheckScope::enter(true);
        assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
        assert_eq!(unsafe { rewrite::sign_extension_base(ctx.z3_ctx, small.z3_ast) }, None);
        drop(checks);
        drop(control);
    }
    let shared = (0..26).fold(sign.clone(), |prefix, _| prefix.mk_concat(&prefix));
    let wide = shared.mk_concat(&base);
    assert_eq!(
        unsafe { rewrite::sign_extension_base(ctx.z3_ctx, wide.z3_ast) },
        Some((base.z3_ast, Some(sign.z3_ast)))
    );
}

#[test]
fn sign_bound_wide_exact_bounds_keep_the_same_sign_ast() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let base = variable(&mut solver, 130);
    let limit = |set: &dyn Fn(u32) -> bool| Ast::mk_bv(&ctx, 132, &(0..132).map(set).collect::<Vec<_>>());
    let expected = base.extract(129, 129).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 0));
    for (constant, matches) in [
        (limit(&|i| (1..129).contains(&i)), false),
        (limit(&|i| i < 129), true),
        (limit(&|i| i < 131), true),
        (limit(&|i| i == 131), false),
    ] {
        let input = base.sign_extend(2).mk_bvule(&constant);
        assert_eq!(
            apply(input.clone(), BvRewrite::default()).z3_ast,
            if matches { expected.z3_ast } else { input.z3_ast }
        );
    }
}

#[test]
fn definitions_published_buffered_guards_goals_and_no_smt_share_rewrite() {
    configure_tastic(Tactic::Qfaufbv);
    for no_smt in [false, true] {
        let mut config = Config::new();
        config.solver_options.no_smt = no_smt;
        let context = Context::new(config);
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let x = solver.declare_bitvector(12, info);
        let extended = solver.define_const(Exp::SignExtend(52, Box::new(Exp::Var(x))), info);
        let goal = Exp::Bvule(Box::new(Exp::Var(extended)), Box::new(smtlib::bits64(0x10000000, 64)));
        let value = solver.define_const(goal.clone(), info);
        let ast = solver.translate_exp(&Exp::Var(value));
        assert!(ast.rewrite_kind(decl_kind::EQ));
        solver.assert(goal.clone());
        let transaction = solver.start_transaction_with_guard(Some(goal.clone()));
        let other = solver.declare_bitvector(12, info);
        let other = solver.define_const(Exp::SignExtend(52, Box::new(Exp::Var(other))), info);
        solver.assert(Exp::Bvule(Box::new(Exp::Var(other)), Box::new(smtlib::bits64(0x10000000, 64))));
        let buffered = solver.transaction_assertions();
        assert_eq!(buffered.len(), 1, "事务缓冲的重写断言数");
        assert!(buffered.iter().all(|a| a.rewrite_kind(decl_kind::EQ)));
        let queried = solver.with_transaction_condition(&goal, |s| s.translate_exp(&goal));
        assert!(queried.rewrite_kind(decl_kind::EQ));
        let tautology = Exp::Or(Box::new(goal.clone()), Box::new(Exp::Not(Box::new(goal))));
        assert_eq!(solver.structural_bool(&tautology), Some(true));
        solver.rollback_transaction(transaction);
    }
}

#[test]
fn data_ite_equality_is_also_rewritten_inside_neq_translation() {
    configure_tastic(Tactic::Qfaufbv);
    let cfg = Config::new();
    let context = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let id = solver.get_enum(crate::ir::Name::from_u32(901), 3);
    let first = Exp::Enum(EnumMember { enum_id: id, member: 0 });
    let second = Exp::Enum(EnumMember { enum_id: id, member: 1 });
    let condition = solver.declare_const(Ty::Bool, info);
    let source = Exp::Ite(Box::new(Exp::Var(condition)), Box::new(first.clone()), Box::new(second));
    let defined = solver.define_const(source, info);
    let eq = solver.translate_exp(&Exp::Eq(Box::new(first.clone()), Box::new(Exp::Var(defined))));
    assert!(eq.rewrite_kind(decl_kind::ITE));
    let neq = solver.translate_exp(&Exp::Neq(Box::new(first), Box::new(Exp::Var(defined))));
    assert_eq!(neq.z3_ast, eq.mk_not().z3_ast, "neq 必须复用展开后的相等判断");
}

#[test]
fn repeated_first_binding_read_reuses_identical_small_input() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = variable(&mut solver, 8);
    let raw = x.mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 7));
    let mut expected = raw.clone();
    expected.simplify();
    AST_SIMPLIFY_CALLS.set(0);
    for _ in 0..16 {
        let binding = ConstBinding::new(raw.clone(), true, false);
        assert_eq!(binding.ast().z3_ast, expected.z3_ast);
    }
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 1);
}

#[test]
fn data_enum_leaf_equalities_match_original_constant_without_simplifying() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let id = solver.get_enum(Name::from_u32(17), 2);
    let first = Ast::mk_enum_member(&solver.enums, id, 0);
    let second = Ast::mk_enum_member(&solver.enums, id, 1);
    let guard = variable(&mut solver, 1).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
    let original = guard.ite(&first, &second).mk_eq(&first);
    let mut equal = first.mk_eq(&first);
    equal.simplify();
    let mut different = second.mk_eq(&first);
    different.simplify();
    let expected = guard.ite(&equal, &different);
    AST_SIMPLIFY_CALLS.set(0);
    assert_eq!(apply(original, BvRewrite::parse("data-ite-eq").unwrap()).z3_ast, expected.z3_ast);
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 0);
}

#[test]
fn multiplication_reuses_exact_implicit_extension_checks() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let a = variable(&mut solver, 8);
    let b = variable(&mut solver, 8);
    let mut a = a.zero_extend(24);
    let mut b = b.zero_extend(24);
    a.simplify();
    b.simplify();
    let expected = a.mk_bvmul(&b);
    AST_SIMPLIFY_CALLS.set(0);
    for _ in 0..16 {
        assert_eq!(a.mk_bvmul(&b).z3_ast, expected.z3_ast);
    }
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 0);
}

#[test]
fn multiplication_skips_extension_simplification_when_product_cannot_narrow() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = variable(&mut solver, 8);
    let y = variable(&mut solver, 8);
    let zero = Ast::mk_bv_u64(&ctx, 8, 0);
    let left = zero.mk_concat(&x);
    let calls = [Ast::mk_bv_u64(&ctx, 16, 3), zero.mk_concat(&y)].map(|right| {
        let expected = raw_product(&left, &right);
        let before = AST_SIMPLIFY_CALLS.get();
        assert_eq!(left.mk_bvmul(&right).z3_ast, expected.z3_ast);
        AST_SIMPLIFY_CALLS.get() - before
    });
    assert_eq!(calls, [0, 0]);
}

#[test]
fn multiplication_preserves_implicit_mixed_extensions_when_product_can_narrow() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = variable(&mut solver, 8);
    let y = variable(&mut solver, 8);
    let mut left = x.sign_extend(24);
    let mut right = y.zero_extend(24);
    assert!(left.simplify_native());
    assert!(right.simplify_native());
    assert!(left.rewrite_kind(decl_kind::CONCAT));
    assert!(right.rewrite_kind(decl_kind::CONCAT));

    let product = left.mk_bvmul(&right);
    let expected = raw_product(&left.extract(15, 0), &right.extract(15, 0)).sign_extend(16);
    assert_eq!(product.z3_ast, expected.z3_ast);
    let bindings = [(x, Ast::mk_bv_u64(&ctx, 8, 0x80)), (y, Ast::mk_bv_u64(&ctx, 8, 0x03))];
    let concrete = product.substitute_and_simplify(&bindings).expect("固定代入应能完成化简");
    assert_eq!(concrete.get_numeral_u64().unwrap(), 0xffff_fe80);
}

#[test]
fn verified_small_fixpoint_is_shared_by_plain_simplification() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let mut term = variable(&mut solver, 8);
    let raw = term.z3_ast;
    term.simplify_small();
    assert_eq!(term.z3_ast, raw);
    let mut independent = term.clone();
    AST_SIMPLIFY_CALLS.set(0);
    independent.simplify();
    assert_eq!(independent.z3_ast, raw);
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 1, "此前的原生输出必须复验一次");
    AST_SIMPLIFY_CALLS.set(0);
    term.simplify();
    assert_eq!(term.z3_ast, raw);
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 0);
}

#[test]
fn small_simplifications_evict_only_the_oldest() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let word = |n| Ast::mk_bv_u64(&ctx, 32, n);
    let input = |n| word(n).mk_bvadd(&word(if n == 1 { 9_999 } else { 10_000 }));

    for n in 0..8_192 {
        assert!(input(n).simplify_small());
    }
    // 最早两条输入共享同一个结果，先复验并登记它的恒等性。
    assert!(word(10_000).simplify());
    assert!(input(0).simplify_small());
    assert!(input(8_192).simplify_small());

    AST_SIMPLIFY_CALLS.set(0);
    assert!(word(10_000).simplify());
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 0, "第二条输入仍持有已复验的结果");
    for n in 1..=8_192 {
        let mut term = input(n);
        assert!(term.simplify_small());
        assert_eq!(term.get_numeral_u64().unwrap(), if n == 1 { 10_000 } else { n + 10_000 });
        assert_eq!(AST_SIMPLIFY_CALLS.get(), 0, "第 {} 条输入应命中缓存", n + 1);
    }
    assert!(input(0).simplify_small());
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 1, "第一条输入应重新化简");
    assert!(word(10_000).simplify());
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 1, "新插入的输入继续持有已复验的结果");
}

#[test]
#[ignore = "手工计时：同一表达式、同一线程比较登记开销"]
fn program_call_simplification_cost() {
    if !crate::run_in_test_process(concat!(module_path!(), "::program_call_simplification_cost")) {
        return;
    }
    use crate::executor::program_control::CheckScope;
    use std::time::Instant;
    configure_tastic(Tactic::Default);
    let ctx = Context::new(Config::new());
    let one = Ast::mk_bv_u64(&ctx, 64, 1);
    let sum = one.mk_bvadd(&one);
    for enabled in [false, true, true, false, false, true] {
        let _scope = CheckScope::enter(enabled);
        let start = Instant::now();
        for _ in 0..100_000 {
            assert!(std::hint::black_box(sum.clone()).simplify_native());
        }
        eprintln!("登记={enabled} 每次化简 {:.2} ns", start.elapsed().as_nanos() as f64 / 100_000.0);
    }
}

#[test]
fn data_choice_construction_defers_nested_native_simplification() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let base = solver.declare_bitvector(64, loc);
    let data = solver.declare_bitvector(64, loc);
    let mut tail = base;
    let mut expected = solver.translate_exp(&Exp::Var(base));
    let payload = solver.translate_exp(&Exp::Var(data));
    let before = AST_SIMPLIFY_CALLS.get();
    for _ in 0..32 {
        let guard = solver.declare_const(Ty::Bool, loc);
        expected = solver.translate_exp(&Exp::Var(guard)).ite(&payload, &expected);
        tail = solver.define_bitvector(
            Exp::Ite(Box::new(Exp::Var(guard)), Box::new(Exp::Var(data)), Box::new(Exp::Var(tail))),
            loc,
        );
    }
    let calls = AST_SIMPLIFY_CALLS.get() - before;
    equivalent(&ctx, &solver.translate_exp(&Exp::Var(tail)), &expected);
    assert_eq!(calls, 0, "构建数据选择链时的原生化简次数");
}

#[test]
fn first_read_reuses_terminal_choices_and_preserves_native_results() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let left = variable(&mut solver, 8);
    let right = variable(&mut solver, 8);
    let guard = variable(&mut solver, 32);
    let low = guard.extract(3, 1);
    let choices: Vec<_> = (0..8).map(|i| low.mk_eq(&Ast::mk_bv_u64(&ctx, 3, i))).collect();
    let mut rng = 0xf010_9c21_u32;
    let mut native_calls = 0;
    for _ in 0..768 {
        rng ^= rng << 13;
        rng ^= rng >> 17;
        rng ^= rng << 5;
        let condition = &choices[(rng & 7) as usize];
        let a = if rng & 8 == 0 { &left } else { &right };
        let b = Ast::mk_bv_u64(&ctx, 8, (rng >> 4 & 3) as u64);
        let input = condition.ite(a, &b);
        let mut native = input.clone();
        native.simplify_native();
        let before = AST_SIMPLIFY_CALLS.get();
        let binding = ConstBinding::new(input.clone(), true, true);
        let result = binding.ast();
        native_calls += AST_SIMPLIFY_CALLS.get() - before;
        assert_eq!(binding.raw_ast().z3_ast, input.z3_ast);
        assert_eq!(result.z3_ast, native.z3_ast);
        equivalent(&ctx, &input, &result);
    }
    assert_eq!(native_calls, 8, "768 次首次读只需化简八个不同选择条件");
}

#[test]
fn first_read_preserves_staged_literal_recognition() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let a = variable(&mut solver, 8);
    let b = variable(&mut solver, 8);
    let p = a.mk_bvsub(&b).mk_eq(&a.mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 3)));
    let mut q = p.clone();
    q.simplify_native();
    q.simplify_native();
    let binding = ConstBinding::new(p.clone(), true, false);
    let staged = ConstBinding::new(binding.ast().mk_eq(&q), true, false).ast();
    let mut reference = p.clone();
    reference.simplify_native();
    reference = reference.mk_eq(&q);
    reference.simplify_native();
    assert_eq!(staged.get_bool_value(), reference.get_bool_value());
    assert_eq!(staged.get_bool_value(), Some(true));
    equivalent(&ctx, &p.mk_eq(&q), &staged);
}

#[test]
fn first_read_terminal_choices_release_their_branches() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let [a, b, c] = std::array::from_fn(|_| {
        let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.translate_exp(&Exp::Var(sym))
    });
    let [x, y, z, w] = std::array::from_fn(|_| variable(&mut solver, 8));
    let [x_slice, y_slice, z_slice, w_slice] = [&x, &y, &z, &w].map(|leaf| leaf.extract(2, 0));
    let expected = c.ite(&a.ite(&x_slice, &y_slice), &b.ite(&z_slice, &w_slice));
    for release in [0, 1] {
        let mut arms = [Some(a.ite(&x, &y)), Some(b.ite(&z, &w))];
        let cut = c.ite(arms[0].as_ref().unwrap(), arms[1].as_ref().unwrap()).extract(2, 0);
        let kept = ConstBinding::new(cut.clone(), true, false);
        let freed = ConstBinding::new(cut.clone(), true, false);
        assert_eq!(kept.raw_ast().z3_ast, freed.raw_ast().z3_ast);

        let before = AST_SIMPLIFY_CALLS.get();
        assert_eq!(kept.ast().z3_ast, cut.z3_ast);
        assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 1);
        let before = AST_SIMPLIFY_CALLS.get();
        assert_eq!(kept.ast().z3_ast, cut.z3_ast);
        assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0);

        drop(arms[release].take());
        let before = AST_SIMPLIFY_CALLS.get();
        let actual = freed.ast();
        assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 1);
        assert_eq!(actual.z3_ast, expected.z3_ast);
        let before = AST_SIMPLIFY_CALLS.get();
        assert_eq!(freed.ast().z3_ast, expected.z3_ast);
        assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0);
        equivalent(&ctx, &cut, &actual);
    }
}

#[test]
fn definition_and_branch_consume_only_the_bits_they_need() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let a = solver.declare_bitvector(64, info);
    let b = solver.declare_bitvector(64, info);
    let data = solver.define_const(Exp::Bvadd(Box::new(Exp::Var(a)), Box::new(Exp::Var(b))), info);
    let wide = solver.define_const(Exp::ZeroExtend(128, Box::new(Exp::Var(data))), info);
    let mut calls = AST_SIMPLIFY_CALLS.get();
    let high = solver.define_const(Exp::Extract(191, 64, Box::new(Exp::Var(wide))), info);
    let value = solver.translate_exp(&Exp::Var(high));
    assert_eq!(value.get_numeral_u64().unwrap(), 0);
    assert_eq!(AST_SIMPLIFY_CALLS.get(), calls, "只取零扩展区，不需要化简低位");
    let raw = solver.decls[&wide].raw_ast().extract(191, 64);
    equivalent(&ctx, &value, &raw);

    let slice = Exp::Extract(19, 12, Box::new(Exp::Var(a)));
    let check = Exp::Eq(Box::new(slice), Box::new(smtlib::bits64(37, 8)));
    let predicate = solver.define_const(check, info);
    calls = AST_SIMPLIFY_CALLS.get();
    assert_eq!(solver.branch_structural_bool(&Exp::Var(predicate)), None);
    assert_eq!(AST_SIMPLIFY_CALLS.get(), calls, "切片等于常量既可真也可假");
    // 展开表达式的消费者仍取得原生残余。
    let mut expected = solver.decls[&predicate].raw_ast();
    expected.simplify_native();
    assert_eq!(solver.translate_exp(&Exp::Var(predicate)).z3_ast, expected.z3_ast);
}

#[test]
fn boolean_definitions_defer_operand_simplification_until_read() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let a = solver.declare_bitvector(8, loc);
    let b = solver.declare_bitvector(8, loc);
    let difference = Bvsub(Box::new(Var(a)), Box::new(Var(b)));
    let low = solver.define_const(Eq(Box::new(difference.clone()), Box::new(smtlib::bits64(7, 8))), loc);
    let high = solver.define_const(Eq(Box::new(difference), Box::new(smtlib::bits64(11, 8))), loc);
    let low_raw = solver.decls[&low].current_ast();
    let high_raw = solver.decls[&high].current_ast();

    let before = AST_SIMPLIFY_CALLS.get();
    let either = solver.define_const(Or(Box::new(Var(low)), Box::new(Var(high))), loc);
    let neither = solver.define_const(Not(Box::new(Var(either))), loc);
    let guard = solver.define_const(And(Box::new(Var(neither)), Box::new(Var(either))), loc);
    assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0, "构造布尔守卫不应遍历操作数的原生 AST");

    let raw_either = low_raw.mk_or(&high_raw);
    let raw = raw_either.mk_not().mk_and(&raw_either);
    let actual = solver.translate_exp(&Var(guard));
    assert_eq!(actual.get_bool_value(), Some(false));
    assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 1, "第一次消费时在完整表达式上化简一遍");
    equivalent(&ctx, &raw, &actual);

    let actual = solver.translate_exp(&Var(either));
    equivalent(&ctx, &raw_either, &actual);
}

#[test]
fn native_assert_consumes_boolean_binding_without_forcing_it() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let a = solver.declare_bitvector(8, loc);
    let b = solver.declare_bitvector(8, loc);
    let source =
        Exp::Eq(Box::new(Exp::Bvsub(Box::new(Exp::Var(a)), Box::new(Exp::Var(b)))), Box::new(smtlib::bits64(7, 8)));
    let p = solver.define_const(source, loc);
    let before = AST_SIMPLIFY_CALLS.get();
    solver.assert(Exp::Var(p));
    solver.assert(Exp::Not(Box::new(Exp::Var(p))));
    assert_eq!(AST_SIMPLIFY_CALLS.get(), before, "原生断言可直接消费绑定的布尔表达式");
    assert_eq!(unsafe { Z3_solver_check(ctx.z3_ctx, solver.z3_solver) }, Z3_L_FALSE);
}

#[test]
fn deep_enum_choice_equality_preserves_both_operand_orders() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let ty = solver.get_enum(crate::ir::Name::from_u32(901), 2);
    let first = Ast::mk_enum_member(&solver.enums, ty, 0);
    let second = Ast::mk_enum_member(&solver.enums, ty, 1);
    let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let guard = solver.translate_exp(&Exp::Var(guard));
    let mut choice = first.clone();
    for _ in 0..10_001 {
        choice = guard.ite(&choice, &second);
    }
    for equality in [choice.mk_eq(&first), first.mk_eq(&choice)] {
        let result = apply(equality, BvRewrite::parse("data-ite-eq").unwrap());
        equivalent(&ctx, &result, &guard);
    }
}

#[test]
fn leading_zeros_lower_bound_memoizes_shared_nary_add_dag() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let one = Ast::mk_bv_u64(&ctx, 128, 1);
    let mut layer = one.clone();
    for _ in 0..3 {
        let mut sum = Ast::mk_bv_u64(&ctx, 128, 0);
        for _ in 0..64 {
            let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            let guard = solver.translate_exp(&Exp::Var(guard));
            let term = guard.ite(&layer, &one);
            sum = sum.mk_bvadd(&term);
        }
        sum.simplify();
        layer = sum;
    }
    let zeros = unsafe { crate::smt::rewrite::leading_zeros_lower_bound(ctx.z3_ctx, layer.z3_ast, 8) };
    // 每层 64 项：第 1 层最大 64（7 位），第 2 层最大 64 * 127 = 8128（13 位），第 3 层最大 64 * 8191 = 524224（19 位），前导零精确为 128 - 19 = 109。
    assert_eq!(zeros, 109);
}
