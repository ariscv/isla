//! 符号扩展后的除法降宽必须保留正溢出和零除数的完整位向量语义。
use super::*;

fn variable<'ctx>(solver: &mut Solver<'ctx, B64>, width: u32) -> Ast<'ctx> {
    let symbol = solver.declare_bitvector(width, SourceLoc::unknown());
    solver.translate_exp(&smtlib::Exp::Var(symbol))
}

fn prove(context: &Context, premises: &[Ast], original: &Ast, rewritten: &Ast) {
    unsafe {
        let solver = Z3_mk_solver(context.z3_ctx);
        Z3_solver_inc_ref(context.z3_ctx, solver);
        for premise in premises {
            Z3_solver_assert(context.z3_ctx, solver, premise.z3_ast);
        }
        let unequal = original.mk_eq(rewritten).mk_not();
        Z3_solver_assert(context.z3_ctx, solver, unequal.z3_ast);
        let result = Z3_solver_check(context.z3_ctx, solver);
        Z3_solver_dec_ref(context.z3_ctx, solver);
        assert_eq!(result, Z3_L_FALSE, "必须由原生原式证明等价，不靠同一新编码自证");
    }
}

fn assert_division_free(ast: &Ast) {
    let mut pending = vec![ast.clone()];
    let mut visited = HashSet::new();
    while let Some(node) = pending.pop() {
        if visited.insert(node.z3_ast) && node.rewrite_decl_kind().is_some() {
            assert!(!node.rewrite_kind(decl_kind::BSDIV));
            unsafe {
                let z3 = node.ctx.z3_ctx;
                let decl = Z3_get_app_decl(z3, Z3_to_app(z3, node.z3_ast));
                let name = Z3_get_decl_name(z3, decl);
                if Z3_get_symbol_kind(z3, name) == SymbolKind::String {
                    assert_ne!(CStr::from_ptr(Z3_get_symbol_string(z3, name)).to_bytes(), b"bvsdiv_i");
                }
            }
            pending.extend(node.rewrite_args());
        }
    }
}

fn substitute<'ctx>(term: &Ast<'ctx>, from: &Ast<'ctx>, to: &Ast<'ctx>) -> Ast<'ctx> {
    unsafe {
        let ctx = term.ctx.z3_ctx;
        let z3_ast = Z3_substitute(ctx, term.z3_ast, 1, &from.z3_ast, &to.z3_ast);
        Z3_inc_ref(ctx, z3_ast);
        Ast { ctx: term.ctx, z3_ast }
    }
}

#[test]
fn signed_power_of_two_division_rewrites_translation_and_proves_all_shift_values() {
    const CHILD: &str = "ISLA_DIVISION_POW2_HITS_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "smt::division_tests::signed_power_of_two_division_rewrites_translation_and_proves_all_shift_values",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    for width in [1, 2, 8, 64, 128, 129] {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let (value, shift) = (solver.declare_bitvector(width, info), solver.declare_bitvector(width, info));
        let var = |symbol| Box::new(Exp::Var(symbol));
        let (x, k) = (solver.translate_exp(&var(value)), solver.translate_exp(&var(shift)));
        let bv = |value| Ast::mk_bv_u64(&context, width, value);
        let divisor = bv(1).mk_bvshl(&k);
        let original = z3_binary_op!(Z3_mk_bvsdiv, x, divisor);
        let exp = Exp::Bvsdiv(var(value), Box::new(Exp::Bvshl(Box::new(bits64(1, width)), var(shift))));
        let hits = || rewrite::diagnostics()["sdiv-pow2"].as_u64().unwrap();
        let before = hits();
        let rewritten = solver.translate_exp(&exp);
        assert_eq!(hits() - before, 1);
        let before = hits();
        let unchanged = solver.translate_exp(&Exp::Bvsdiv(var(value), var(shift)));
        assert_eq!(hits() - before, 0);
        assert_eq!(unchanged.z3_ast, z3_binary_op!(Z3_mk_bvsdiv, x, k).z3_ast);
        assert_division_free(&rewritten);
        let mut simplified_rewrite = rewritten.clone();
        assert!(simplified_rewrite.simplify_native());
        assert_division_free(&simplified_rewrite);

        if width <= 8 {
            prove(&context, &[], &original, &rewritten);
            let mut simplified = original.clone();
            assert!(simplified.simplify_native());
            if width == 8 {
                // 真实导出中可见的内部拼写由原生化简产生。
                let text = unsafe { CStr::from_ptr(Z3_ast_to_string(context.z3_ctx, simplified.z3_ast)) };
                assert!(text.to_bytes().starts_with(b"(bvsdiv_i "));
            }
            prove(&context, &[], &simplified, &rewritten);
        } else {
            // 逐个代入 k < W 的所有取值，保持 x 全域符号，包括 INT_MIN。
            for amount in 0..width {
                let amount = bv(u64::from(amount));
                prove(&context, &[], &substitute(&original, &k, &amount), &substitute(&rewritten, &k, &amount));
            }
            // 剩余 k >= W：先证明原除数恒为零，再用该等式代入原除法。
            let outside = k.mk_bvuge(&bv(u64::from(width)));
            let zero = bv(0);
            prove(&context, std::slice::from_ref(&outside), &divisor, &zero);
            prove(&context, &[outside], &substitute(&original, &divisor, &zero), &rewritten);
        }
    }
}

#[test]
fn signed_power_of_two_division_skips_native_simplification_with_rewriter_limit() {
    const CHILD: &str = "ISLA_DIVISION_POW2_REWRITER_LIMIT_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "smt::division_tests::signed_power_of_two_division_skips_native_simplification_with_rewriter_limit",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    global_set_param_value("rewriter.max_steps", "4");
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = variable(&mut solver, 8);
    let k = variable(&mut solver, 8);
    let bv = |value| Ast::mk_bv_u64(&context, 8, value);
    let one = bv(1);
    let dividend = x.mk_bvashr(&one).mk_bvadd(&one);
    let divisors = [bv(2), one.mk_bvshl(&k)];
    let before = AST_SIMPLIFY_CALLS.get();
    let rewritten = divisors.each_ref().map(|divisor| dividend.mk_bvsdiv(divisor));
    assert_eq!(AST_SIMPLIFY_CALLS.get(), before);

    // 限制仅作用于表达式构造，后续用 Z3 求解器做全域等价证明。
    global_set_param_value("rewriter.max_steps", &u32::MAX.to_string());
    for (divisor, rewritten) in divisors.iter().zip(&rewritten) {
        assert_division_free(rewritten);
        prove(&context, &[], &z3_binary_op!(Z3_mk_bvsdiv, dividend, divisor), rewritten);
    }
}

#[test]
fn signed_power_of_two_constant_divisors_and_structural_bounds() {
    configure_tastic(Tactic::Qfaufbv);
    for width in [8, 64, 128, 129] {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let x = variable(&mut solver, width);
        let low = variable(&mut solver, 2);
        let amount = variable(&mut solver, 2);
        let bv = |value| Ast::mk_bv_u64(&context, width, value);
        for amount in 0..width - 1 {
            let shift = bv(u64::from(amount));
            let mut divisor = bv(1).mk_bvshl(&shift);
            assert!(divisor.simplify_native());
            let rewritten = x.mk_bvsdiv(&divisor);
            assert_division_free(&rewritten);
            prove(&context, &[], &z3_binary_op!(Z3_mk_bvsdiv, x, divisor), &rewritten);
        }
        let mut zero_extension = amount.zero_extend(width - 2);
        assert!(zero_extension.simplify_native());
        for nonnegative in [
            bv(13),
            low.zero_extend(width - 2),
            Ast::mk_bv_u64(&context, width - 2, 0).mk_concat(&low),
            low.zero_extend(1).sign_extend(width - 3),
        ] {
            let shift = bv(1);
            assert_eq!(nonnegative.mk_bvsdiv(&bv(2)).z3_ast, nonnegative.mk_bvlshr(&shift).z3_ast);
            for k in [amount.zero_extend(width - 2), zero_extension.clone()] {
                let divisor = bv(1).mk_bvshl(&k);
                let rewritten = nonnegative.mk_bvsdiv(&divisor);
                assert_eq!(rewritten.z3_ast, nonnegative.mk_bvlshr(&k).z3_ast);
                let original = z3_binary_op!(Z3_mk_bvsdiv, nonnegative, divisor);
                for value in 0..4 {
                    let value = Ast::mk_bv_u64(&context, 2, value);
                    prove(
                        &context,
                        &[],
                        &substitute(&original, &amount, &value),
                        &substitute(&rewritten, &amount, &value),
                    );
                }
            }
        }

        let mut minimum = bv(1).mk_bvshl(&bv(u64::from(width - 1)));
        assert!(minimum.simplify_native());
        for divisor in [bv(0), minimum] {
            let rewritten = x.mk_bvsdiv(&divisor);
            assert_division_free(&rewritten);
            prove(&context, &[], &z3_binary_op!(Z3_mk_bvsdiv, x, divisor), &rewritten);
        }
        for divisor in [bv(3), bv(3).mk_bvshl(&x), x.clone()] {
            let original = z3_binary_op!(Z3_mk_bvsdiv, x, divisor);
            assert_eq!(x.mk_bvsdiv(&divisor).z3_ast, original.z3_ast);
        }
    }
}

#[test]
fn mk_bvsdiv_rewrites_ite_power_of_two_and_negative_power_of_two() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = variable(&mut solver, 8);
    let y = variable(&mut solver, 8);
    let bv = |bits| Ast::mk_bv_u64(&context, 8, bits);
    let guard = y.mk_eq(&bv(0));
    let mut shared = guard.ite(&bv(2), &bv(8));
    for _ in 0..8 {
        shared = guard.ite(&shared, &shared);
    }
    for divisor in [guard.ite(&bv(2), &bv(8)), guard.ite(&bv(0), &bv(248)), shared, bv(248), bv(128), bv(255)] {
        let rewritten = x.mk_bvsdiv(&divisor);
        assert_division_free(&rewritten);
        if divisor.rewrite_kind(decl_kind::ITE) {
            assert!(rewritten.rewrite_kind(decl_kind::ITE));
            assert_eq!(rewritten.rewrite_args()[0].z3_ast, guard.z3_ast);
        }
        prove(&context, &[], &z3_binary_op!(Z3_mk_bvsdiv, x, divisor), &rewritten);
    }
    let minimum = bv(128);
    let mut quotient = minimum.mk_bvsdiv(&bv(255));
    assert!(quotient.simplify_native());
    assert_eq!(quotient.z3_ast, minimum.z3_ast);

    for divisor in [bv(253), guard.ite(&bv(2), &bv(3))] {
        assert_eq!(x.mk_bvsdiv(&divisor).z3_ast, z3_binary_op!(Z3_mk_bvsdiv, x, divisor).z3_ast);
    }
}

#[test]
fn signed_extended_division_matches_original_for_all_small_inputs() {
    configure_tastic(Tactic::Qfaufbv);
    for (left_width, right_width) in [(2, 2), (4, 4), (4, 8), (8, 4), (8, 8)] {
        for canonical in [false, true] {
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            let mut left = variable(&mut solver, left_width).sign_extend(32 - left_width);
            let mut right = variable(&mut solver, right_width).sign_extend(32 - right_width);
            if canonical {
                left.simplify();
                right.simplify();
            }
            let original = z3_binary_op!(Z3_mk_bvsdiv, left, right);
            let rewritten = left.mk_bvsdiv(&right);
            assert!(
                !unsafe { Z3_is_eq_ast(context.z3_ctx, original.z3_ast, rewritten.z3_ast) },
                "符号扩展运算应被降宽"
            );
            prove(&context, &[], &original, &rewritten);
        }
    }
}

#[test]
fn signed_division_64_min_over_minus_one_stays_positive_128() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = variable(&mut solver, 64);
    let y = variable(&mut solver, 64);
    let left = x.sign_extend(64);
    let right = y.sign_extend(64);
    let original = z3_binary_op!(Z3_mk_bvsdiv, left, right);
    let rewritten = left.mk_bvsdiv(&right);
    let premises =
        [x.mk_eq(&Ast::mk_bv_u64(&context, 64, 1u64 << 63)), y.mk_eq(&Ast::mk_bv_u64(&context, 64, u64::MAX))];
    let expected = solver.translate_exp(&crate::primop_util::smt_i128(1i128 << 63));
    prove(&context, &premises, &original, &rewritten);
    prove(&context, &premises, &rewritten, &expected);
}

#[test]
fn signed_extended_division_preserves_zero_divisor_signs() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = variable(&mut solver, 8);
    let y = variable(&mut solver, 8);
    let zero = Ast::mk_bv_u64(&context, 8, 0);
    let left = x.sign_extend(24);
    let right = y.sign_extend(24);
    let expected =
        x.mk_bvslt(&zero).ite(&Ast::mk_bv_u64(&context, 32, 1), &Ast::mk_bv_u64(&context, 32, u32::MAX as u64));
    prove(&context, &[y.mk_eq(&zero)], &left.mk_bvsdiv(&right), &expected);
}

#[test]
fn signed_division_of_zero_extensions_reserves_a_sign_bit() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let left = variable(&mut solver, 5).zero_extend(11);
    let right = variable(&mut solver, 5).zero_extend(11);
    let lhs = left.extract(5, 0);
    let rhs = right.extract(5, 0);
    let expected = z3_binary_op!(Z3_mk_bvsdiv, lhs, rhs).sign_extend(10);
    let rewritten = left.mk_bvsdiv(&right);
    assert_eq!(rewritten.z3_ast, expected.z3_ast);
    prove(&context, &[], &z3_binary_op!(Z3_mk_bvsdiv, left, right), &rewritten);

    for (width, sign_extend) in [(1, true), (15, false), (16, false)] {
        let [left, right] = [variable(&mut solver, width), variable(&mut solver, width)].map(|term| {
            if width == 16 {
                term
            } else if sign_extend {
                term.sign_extend(16 - width)
            } else {
                term.zero_extend(16 - width)
            }
        });
        let original = z3_binary_op!(Z3_mk_bvsdiv, left, right);
        assert_eq!(left.mk_bvsdiv(&right).z3_ast, original.z3_ast);
    }
}

#[test]
fn mk_bvsdiv_narrows_mixed_zero_and_sign_extension() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    for (source, width) in [(4, 16), (64, 128)] {
        let a = variable(&mut solver, source);
        let b = variable(&mut solver, source);
        let left = a.zero_extend(width - source);
        let right = b.sign_extend(width - source);
        let x = left.extract(source, 0);
        let y = right.extract(source, 0);
        let expected = z3_binary_op!(Z3_mk_bvsdiv, x, y).sign_extend(width - source - 1);
        let original = z3_binary_op!(Z3_mk_bvsdiv, left, right);
        let rewritten = left.mk_bvsdiv(&right);
        assert_eq!(rewritten.z3_ast, expected.z3_ast);
        if source < 64 {
            prove(&context, &[], &original, &rewritten);
        } else {
            let bv = |bits| Ast::mk_bv_u64(&context, 64, bits);
            for (a_bits, b_bits, expected) in [
                (0, 0, -1),
                (u64::MAX, 0, -1),
                (u64::MAX, u64::MAX, -(u64::MAX as i128)),
                (u64::MAX, 1 << 63, -1),
                (u64::MAX, i64::MAX as u64, 2),
            ] {
                let specialize = |term| substitute(&substitute(term, &a, &bv(a_bits)), &b, &bv(b_bits));
                let actual = specialize(&rewritten);
                prove(&context, &[], &specialize(&original), &actual);
                prove(&context, &[], &actual, &solver.translate_exp(&crate::primop_util::smt_i128(expected)));
            }
        }
    }
}

#[test]
fn default_signed_extension_of_mux_is_recognized_structurally() {
    const CHILD: &str = "ISLA_DIVISION_DEFAULT_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "smt::division_tests::default_signed_extension_of_mux_is_recognized_structurally",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        return;
    }
    configure_tastic(Tactic::Default);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let a = variable(&mut solver, 8);
    let b = variable(&mut solver, 8);
    let c = variable(&mut solver, 8);
    let selected = a.mk_bvslt(&Ast::mk_bv_u64(&context, 8, 0)).ite(&a, &b);
    let mut left = selected.sign_extend(24);
    left.simplify();
    let mut right = c.sign_extend(24);
    right.simplify();
    let original = z3_binary_op!(Z3_mk_bvsdiv, left, right);
    let rewritten = left.mk_bvsdiv(&right);
    assert!(!unsafe { Z3_is_eq_ast(context.z3_ctx, original.z3_ast, rewritten.z3_ast) });
    prove(&context, &[], &original, &rewritten);
}

/// 直接构造原生算子，确认化简确实产生内部节点。
pub(super) fn simplified_div_rem<'ctx>(x: &Ast<'ctx>, y: &Ast<'ctx>) -> [Ast<'ctx>; 4] {
    let three = Ast::mk_bv_u64(x.ctx, 8, 3);
    [
        (z3_binary_op!(Z3_mk_bvudiv, x, three), "bvudiv_i"),
        (z3_binary_op!(Z3_mk_bvsdiv, y, three), "bvsdiv_i"),
        (z3_binary_op!(Z3_mk_bvsrem, y, three), "bvsrem_i"),
        (z3_binary_op!(Z3_mk_bvurem, x, three), "bvurem_i"),
    ]
    .map(|(mut term, expected)| {
        assert!(term.simplify_native());
        unsafe {
            let z3 = term.ctx.z3_ctx;
            let decl = Z3_get_app_decl(z3, Z3_to_app(z3, term.z3_ast));
            let name = Z3_get_decl_name(z3, decl);
            assert_eq!(CStr::from_ptr(Z3_get_symbol_string(z3, name)).to_bytes(), expected.as_bytes());
        }
        term
    })
}
