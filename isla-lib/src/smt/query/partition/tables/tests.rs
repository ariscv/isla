use super::*;
use crate::smt::query::tests::{default_tactic_child, parse_assertion};

unsafe fn cell<'ctx>(ctx: &'ctx Context, mask: &str, condition: &str) -> (Ast<'ctx>, Ast<'ctx>) {
    let input = CString::new(format!(
        "(declare-const a (_ BitVec 6)) (declare-const b (_ BitVec 3)) (declare-const c (_ BitVec 3))
         (define-fun x () (_ BitVec 4) ((_ extract 3 0) a))
         (define-fun m () (_ BitVec 4) (bvxor x (bvadd x {mask})))
         (define-fun test ((v (_ BitVec 4))) Bool (= (bvnot (bvor m (bvnot (bvxor x v)))) #x0))
         (define-fun split () Bool (= (bvnot (bvor m (concat
             (bvnot (bvxor b ((_ extract 3 1) a))) (bvnot ((_ extract 0 0) a))))) #x0))
         (define-fun low () (_ BitVec 3) ((_ extract 2 0) a))
         (define-fun wide () (_ BitVec 5) ((_ extract 4 0) a))
         (assert (and (bvule low b) (not (bvule low c)) split {condition}))"
    ))
    .unwrap();
    let root = parse_assertion(ctx, &input);
    let fragment = sat_lowering_fragment(ctx, &[root.z3_ast], true).unwrap().unwrap();
    let relaxed = relax(ctx, &fragment, &root, SourceLoc::unknown()).unwrap().unwrap();
    (root, relaxed)
}

unsafe fn check(formula: &Ast<'_>) -> Z3_lbool {
    let query = carry::certificate(formula.ctx);
    Z3_solver_assert(formula.ctx.z3_ctx, query.z3_solver, formula.z3_ast);
    query.check_probe(SmtOperation::CheckSat, SourceLoc::unknown(), &[]).unwrap()
}

#[test]
fn mask_requires_low_bit_certificate() {
    if !default_tactic_child("smt::query::partition::tables::tests::mask_requires_low_bit_certificate") {
        return;
    }
    configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
    let ctx = Context::new(Config::new());
    unsafe {
        let reads = |relaxed: &Ast<'_>| {
            let graph = guard_cut::graph(ctx.z3_ctx, relaxed.z3_ast).unwrap().unwrap();
            let mut widths: Vec<_> = graph
                .iter()
                .filter(|n| n.kind == decl_kind::SELECT)
                .map(|n| {
                    (
                        rewrite::bitvector_width(ctx.z3_ctx, graph[n.args[1]].term),
                        rewrite::bitvector_width(ctx.z3_ctx, n.term),
                    )
                })
                .collect();
            widths.sort_unstable();
            widths
        };
        for (mask, width, expected) in [("#x1", 3, Z3_L_FALSE), ("#x2", 4, Z3_L_TRUE)] {
            let (_, relaxed) = cell(&ctx, mask, "true");
            assert_eq!(reads(&relaxed), [(3, 1), (3, 1), (width, 1)]);
            // 整体异或与分片拼接只差最低位，第二种掩码下仍必须允许它们取不同值。
            let (root, relaxed) = cell(&ctx, mask, "(not (test (concat b #b1)))");
            assert_eq!(check(&root), expected);
            assert_eq!(check(&relaxed), expected);
        }
        // 第二列最低位为零。即使第一列恒为一，整张掩码表也必须保留四位键。
        let (_, mixed) =
            cell(&ctx, "#x1", "(= (bvnot (bvor (bvxor x (bvadd x #x2)) (bvnot (bvxor x (concat c #b1))))) #x0)");
        assert_eq!(reads(&mixed), [(3, 1), (3, 1), (4, 2), (4, 2)]);
    }
}

#[test]
fn comparison_keeps_high_bits_and_rechecks_candidate() {
    if !default_tactic_child("smt::query::partition::tables::tests::comparison_keeps_high_bits_and_rechecks_candidate")
    {
        return;
    }
    configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    unsafe {
        // 低位查表在 b 上为真，在 c 上为假。高位相等才沿用这两个结果。
        for (high, first, second) in [("#b00", true, true), ("#b01", true, false), ("#b10", false, false)] {
            let condition = format!(
                "(= ((_ extract 4 3) a) {high})
                (= (bvule wide (concat #b01 b)) {first}) (= (bvule wide (concat #b01 c)) {second})"
            );
            let (_, relaxed) = cell(&ctx, "#x1", &condition);
            assert_eq!(check(&relaxed), Z3_L_TRUE);
            let (_, wrong) = cell(
                &ctx,
                "#x1",
                &format!(
                    "(= ((_ extract 4 3) a) {high})
                (not (and (= (bvule wide (concat #b01 b)) {first}) (= (bvule wide (concat #b01 c)) {second})))"
                ),
            );
            assert_eq!(check(&wrong), Z3_L_FALSE);
        }
        // 若键内仍引用原比较，表中为真的条件可能在原式中为假。
        let (_, nested) = cell(&ctx, "#x1", "(not (test (concat (ite (bvule low b) b c) #b0)))");
        assert_eq!(check(&nested), Z3_L_FALSE);

        // 表没有单调性。放宽格有候选，但 low ≤ b < c 与 low > c 矛盾。
        let (root, relaxed) = cell(&ctx, "#x1", "(bvult b c)");
        assert_eq!(check(&root), Z3_L_FALSE);
        let outcome = bitwuzla::refute_grid(
            &ctx,
            &[relaxed],
            Instant::now() + Duration::from_secs(20),
            info,
            HEAVY_QUERIES.try_acquire().unwrap(),
        );
        let Outcome::Candidate(bindings) = outcome else { panic!("放宽格应产生候选") };
        assert_eq!(bindings.len(), 4, "两个自由位向量和两张新鲜表");
        let exact = carry::certificate(&ctx);
        Z3_solver_assert(ctx.z3_ctx, exact.z3_solver, root.z3_ast);
        for binding in bindings {
            Z3_solver_assert(ctx.z3_ctx, exact.z3_solver, binding.z3_ast);
        }
        assert_eq!(exact.check_probe(SmtOperation::CheckSat, info, &[]), Ok(Z3_L_FALSE));
        assert_eq!(HEAVY_QUERIES.active(), 0);
    }
}
