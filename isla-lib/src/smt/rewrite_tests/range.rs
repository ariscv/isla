//! 直接比较原式与降低结果，避免再次改写差异公式。
use super::*;

fn lower<'ctx>(term: &Ast<'ctx>) -> Ast<'ctx> {
    unsafe { rewrite::narrow::lower(term.ctx, &[term.z3_ast]).map_or_else(|| term.clone(), |mut v| v.pop().unwrap()) }
}

fn prove(original: Ast, expected: Ast) {
    let result = lower(&original);
    assert_eq!(result.z3_ast, expected.z3_ast);
    equivalent(original.ctx, &original, &result);
}

#[test]
fn comparison_directions_share_strict_order() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    for width in [1, 8, 32, 34, 64, 66, 129] {
        let x = variable(&mut solver, width);
        let y = variable(&mut solver, width);
        prove(x.mk_bvuge(&y), x.mk_bvult(&y).mk_not());
        prove(x.mk_bvugt(&y), y.mk_bvult(&x));
        prove(x.mk_bvule(&y), y.mk_bvult(&x).mk_not());
        prove(x.mk_bvsge(&y), x.mk_bvslt(&y).mk_not());
        prove(x.mk_bvsgt(&y), y.mk_bvslt(&x));
        prove(x.mk_bvsle(&y), y.mk_bvslt(&x).mk_not());
        prove(x.mk_bvule(&y).mk_not(), y.mk_bvult(&x));
    }
}

#[test]
fn aligned_order_drops_only_proven_zero_bits() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    for width in [8, 32, 34, 64, 66, 129] {
        let a = variable(&mut solver, width - 2);
        let b = variable(&mut solver, width - 2);
        let x = variable(&mut solver, width);
        let zero = Ast::mk_bv_u64(&ctx, 2, 0);
        let four = Ast::mk_bv_u64(&ctx, width, 4);
        let shift = Ast::mk_bv_u64(&ctx, width, 2);
        let bound = b.mk_concat(&zero);
        for scaled in [
            a.mk_concat(&zero),
            raw_product(&a.zero_extend(2), &four),
            raw_product(&four, &zero.mk_concat(&a)),
            a.zero_extend(2).mk_bvshl(&shift),
        ] {
            prove(scaled.mk_bvult(&bound), a.mk_bvult(&b));
            prove(scaled.mk_bvule(&bound), b.mk_bvult(&a).mk_not());
            prove(scaled.mk_bvule(&x), x.extract(width - 1, 2).mk_bvult(&a).mk_not());
            prove(x.mk_bvult(&scaled), x.extract(width - 1, 2).mk_bvult(&a));
        }
        let short = variable(&mut solver, width - 3);
        let shifted = short.mk_concat(&Ast::mk_bv_u64(&ctx, 3, 0));
        prove(shifted.mk_bvult(&bound), short.mk_concat(&Ast::mk_bv_u64(&ctx, 1, 0)).mk_bvult(&b));
        prove(bound.mk_bvult(&shifted), b.extract(width - 3, 1).mk_bvult(&short));
        prove(
            x.mk_bvult(&short.mk_concat(&zero).zero_extend(1)),
            x.extract(width - 1, 2).mk_bvult(&short.zero_extend(1)),
        );
        prove(
            x.mk_bvult(&raw_product(&short.zero_extend(3), &four)),
            x.extract(width - 1, 2).mk_bvult(&short.zero_extend(1)),
        );
        // 左侧对齐的严格小于不能丢弃右侧余数。高位可能截断时也不能还原乘数。
        for unchanged in [
            bound.mk_bvult(&x),
            x.mk_bvult(&x.mk_bvshl(&shift)),
            x.mk_bvult(&raw_product(&x, &four)),
            x.mk_bvult(&a.zero_extend(2).mk_bvshl(&Ast::mk_bv_u64(&ctx, width, width.into()))),
            x.mk_bvult(&raw_product(&a.zero_extend(2), &Ast::mk_bv_u64(&ctx, width, 3))),
        ] {
            assert_eq!(lower(&unchanged).z3_ast, unchanged.z3_ast);
        }
    }
}

#[test]
fn wide_power_of_two_keeps_all_high_bits() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = variable(&mut solver, 129);
    let a = variable(&mut solver, 1);
    let factor = Ast::mk_bv(&ctx, 129, &(0..129).map(|i| i == 128).collect::<Vec<_>>());
    prove(x.mk_bvult(&raw_product(&a.zero_extend(128), &factor)), x.extract(128, 128).mk_bvult(&a));
}

fn interval<'ctx>(x: &Ast<'ctx>, a: &Ast<'ctx>, mask: &Ast<'ctx>) -> Ast<'ctx> {
    let base = a.mk_bvand(&mask.mk_bvnot());
    let end = base.mk_bvadd(mask).mk_bvadd(&Ast::mk_bv_u64(x.ctx, x.bv_width().unwrap(), 1));
    base.mk_bvule(x).mk_and(&x.mk_bvult(&end))
}

#[test]
fn low_masks_preserve_last_block_and_full_width_wraparound() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    for width in [1, 8, 32, 34, 64, 66, 129] {
        let x = variable(&mut solver, width);
        let a = variable(&mut solver, width);
        let y = variable(&mut solver, width);
        let zero = Ast::mk_bv_u64(&ctx, width, 0);
        let one = Ast::mk_bv_u64(&ctx, width, 1);
        let full = Ast::mk_bv(&ctx, width, &vec![true; width as usize]);
        for mask in [zero.clone(), one.clone(), full, a.mk_bvxor(&a.mk_bvadd(&one)), y.mk_bvadd(&one).mk_bvxor(&y)] {
            let keep = mask.mk_bvnot();
            let same = x.mk_bvxor(&a).mk_bvand(&keep).mk_eq(&zero);
            let no_wrap = a.mk_bvor(&mask).mk_eq(&zero.mk_bvnot()).mk_not();
            prove(interval(&x, &a, &mask), same.mk_and(&no_wrap));
            let base = keep.mk_bvand(&a);
            let end = base.mk_bvadd(&one.mk_bvadd(&mask));
            prove(end.mk_bvugt(&x).mk_and(&x.mk_bvuge(&base)), same.mk_and(&no_wrap));
        }
        if width != 1 {
            let keep = Ast::mk_bv(&ctx, width, &(0..width).map(|i| i >= 2).collect::<Vec<_>>());
            let base = a.mk_bvand(&keep);
            let end = base.mk_bvadd(&Ast::mk_bv_u64(&ctx, width, 4));
            let original = base.mk_bvule(&x).mk_and(&x.mk_bvult(&end));
            let rewritten = lower(&original);
            assert_eq!(counts(&rewritten), [0, 0, 0]);
            equivalent(&ctx, &original, &rewritten);
            for mask in [y.clone(), Ast::mk_bv_u64(&ctx, width, 5), a.mk_bvxor(&y.mk_bvadd(&one))] {
                assert_eq!(counts(&lower(&interval(&x, &a, &mask))), [2, 0, 0]);
            }
            assert_eq!(counts(&lower(&base.mk_bvule(&x).mk_and(&y.mk_bvult(&end)))), [2, 0, 0]);
            assert_eq!(counts(&lower(&base.mk_bvule(&x).mk_and(&x.mk_bvult(&base.mk_bvadd(&one))))), [2, 0, 0]);
        }
    }
}

#[test]
fn extended_mask_sum_keeps_the_carry_bit() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    for width in [8, 32, 34, 64, 66, 129] {
        let x = variable(&mut solver, width + 1);
        let a = variable(&mut solver, width);
        let one = Ast::mk_bv_u64(&ctx, width, 1);
        let mask = a.mk_bvxor(&a.mk_bvadd(&one));
        let base = a.mk_bvand(&mask.mk_bvnot());
        let lo = base.zero_extend(1);
        let end = lo.mk_bvadd(&mask.zero_extend(1)).mk_bvadd(&Ast::mk_bv_u64(&ctx, width + 1, 1));
        let same = x.mk_bvxor(&a.zero_extend(1)).mk_bvand(&mask.zero_extend(1).mk_bvnot());
        prove(lo.mk_bvule(&x).mk_and(&x.mk_bvult(&end)), same.mk_eq(&Ast::mk_bv_u64(&ctx, width + 1, 0)));
        // 先加再扩展会丢掉进位，不能按扩宽后的无回绕区间处理。
        let wrapped = base.mk_bvadd(&mask).mk_bvadd(&one).zero_extend(1);
        assert_eq!(counts(&lower(&lo.mk_bvule(&x).mk_and(&x.mk_bvult(&wrapped)))), [2, 0, 0]);
    }
}

// 在共享 DAG 上各计一次，依次统计 bvult、bvule、bvmul。
fn counts(root: &Ast) -> [usize; 3] {
    let mut counts = [0; 3];
    let mut seen = HashSet::new();
    let mut pending = vec![root.clone()];
    while let Some(term) = pending.pop() {
        if seen.insert(term.z3_ast) {
            for (i, kind) in [decl_kind::ULT, decl_kind::ULEQ, decl_kind::BMUL].into_iter().enumerate() {
                counts[i] += usize::from(term.rewrite_kind(kind));
            }
            pending.extend(term.rewrite_args());
        }
    }
    counts
}

#[test]
fn range_dag_shares_boundaries_without_solver_checks() {
    if !crate::run_in_test_process(concat!(module_path!(), "::range_dag_shares_boundaries_without_solver_checks")) {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    enable_native_check_count();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let inputs: Vec<_> = (0..10).map(|_| variable(&mut solver, 34)).collect();
    let bounds: Vec<_> = (0..33).map(|_| variable(&mut solver, 34)).collect();
    let four = Ast::mk_bv_u64(&ctx, 34, 4);
    let scaled = bounds.iter().map(|v| raw_product(&v.extract(31, 0).zero_extend(2), &four)).collect();
    let a = &bounds[0];
    let masked = interval(&inputs[0], a, &a.mk_bvxor(&a.mk_bvadd(&Ast::mk_bv_u64(&ctx, 34, 1))));
    assert_eq!(counts(&masked), [1, 1, 0]);
    assert_eq!(counts(&lower(&masked)), [0, 0, 0]);
    for (edges, before) in [(bounds, [320, 320, 0]), (scaled, [320, 320, 33])] {
        let mut adjacent = Ast::mk_bool(&ctx, false);
        for x in &inputs {
            for pair in edges.windows(2) {
                adjacent = adjacent.mk_or(&pair[0].mk_bvule(x).mk_and(&x.mk_bvult(&pair[1])));
            }
        }
        assert_eq!(counts(&adjacent), before);
        assert_eq!(counts(&lower(&adjacent)), [330, 0, 0]);
    }
    assert_eq!(native_check_count(), 0);
}
