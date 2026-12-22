use super::ground::{eval_assertion, eval_projected, fold_shallow, AstEvaluator};
use super::*;
use std::rc::Rc;
use Exp::*;

#[test]
fn ground_projection_resolves_absorbing_booleans_and_equal_arms() {
    let p = Sym::from_u32(1);
    let x = Sym::from_u32(2);
    let before = AST_SIMPLIFY_CALLS.get();
    for (exp, expected, visits) in [
        (And(Box::new(Bool(false)), Box::new(Var(p))), Bool(false), 0),
        (Or(Box::new(Bool(true)), Box::new(Var(p))), Bool(true), 0),
        (And(Box::new(Var(p)), Box::new(Bool(false))), Bool(false), 1),
        (Or(Box::new(Var(p)), Box::new(Bool(true))), Bool(true), 1),
        (Ite(Box::new(Var(p)), Box::new(bits64(6, 8)), Box::new(bits64(6, 8))), bits64(6, 8), 1),
        (Ite(Box::new(Var(p)), Box::new(Bool(true)), Box::new(Bool(true))), Bool(true), 1),
        (Ite(Box::new(Bool(true)), Box::new(bits64(7, 8)), Box::new(Var(x))), bits64(7, 8), 0),
    ] {
        let accessed = Cell::new(0);
        let lookup = |sym| {
            assert!(sym == p || sym == x);
            accessed.set(accessed.get() + 1);
            None
        };
        assert_eq!(eval_projected(&exp, lookup), Some(expected), "{exp:?}");
        assert_eq!(accessed.get(), visits);
    }
    assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0);
}

#[test]
fn ground_projection_adds_with_exact_wide_widths() {
    let x = Sym::from_u32(1);
    let before = AST_SIMPLIFY_CALLS.get();
    for width in [65, 129] {
        let ones = Bits(vec![true; width]);
        let exp = Bvadd(Box::new(Var(x)), Box::new(Bits((0..width).map(|i| i == 1).collect())));
        let expected = Bits((0..width).map(|i| i == 0).collect());
        assert_eq!(eval_projected(&exp, |sym| (sym == x).then_some(&ones)), Some(expected));
    }
    assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0);
}

#[test]
fn ground_projection_uses_smt_signed_division_at_full_width() {
    let before = AST_SIMPLIFY_CALLS.get();
    let wide = |width, from| Bits((0..width).map(|i| i >= from).collect());
    for (lhs, rhs, expected) in [
        (bits64(0xf9, 8), bits64(2, 8), bits64(0xfd, 8)),
        (bits64(0xf9, 8), bits64(0, 8), bits64(1, 8)),
        (bits64(7, 8), bits64(0, 8), bits64(0xff, 8)),
        (wide(65, 64), wide(65, 0), wide(65, 64)),
        (wide(129, 128), bits64(2, 129), wide(129, 127)),
        (wide(129, 128), wide(129, 0), wide(129, 128)),
    ] {
        assert_eq!(eval_projected(&Bvsdiv(Box::new(lhs), Box::new(rhs)), |_| None), Some(expected));
    }
    assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0);
}

#[test]
fn ground_projection_uses_smt_unsigned_division_and_remainders_at_full_width() {
    let before = AST_SIMPLIFY_CALLS.get();
    let ones = |width| Bits(vec![true; width]);
    let top = |width| Bits((0..width).map(|i| i == width - 1).collect());
    for (lhs, rhs, quotient, unsigned_rem, signed_rem) in [
        (bits64(1, 1), bits64(0, 1), bits64(1, 1), bits64(1, 1), bits64(1, 1)),
        (bits64(1, 1), bits64(1, 1), bits64(1, 1), bits64(0, 1), bits64(0, 1)),
        (bits64(0xf9, 8), bits64(3, 8), bits64(83, 8), bits64(0, 8), bits64(0xff, 8)),
        (bits64(7, 8), bits64(0xfd, 8), bits64(0, 8), bits64(7, 8), bits64(1, 8)),
        (bits64(0xf9, 8), bits64(0xfd, 8), bits64(0, 8), bits64(0xf9, 8), bits64(0xff, 8)),
        (top(65), bits64(2, 65), Bits((0..65).map(|i| i == 63).collect()), bits64(0, 65), bits64(0, 65)),
        (ones(128), ones(128), bits64(1, 128), bits64(0, 128), bits64(0, 128)),
        (top(129), bits64(0, 129), ones(129), top(129), top(129)),
        (top(129), ones(129), bits64(0, 129), top(129), bits64(0, 129)),
        (ones(129), top(129), bits64(1, 129), Bits((0..129).map(|i| i < 128).collect()), ones(129)),
        (ones(129), bits64(2, 129), Bits((0..129).map(|i| i < 128).collect()), bits64(1, 129), ones(129)),
        (top(129), bits64(3, 129), Bits((0..129).map(|i| i < 128 && i % 2 == 0).collect()), bits64(1, 129), ones(129)),
    ] {
        for (op, expected) in [(Bvudiv as fn(_, _) -> _, quotient), (Bvurem, unsigned_rem), (Bvsrem, signed_rem)] {
            assert_eq!(eval_projected(&op(Box::new(lhs.clone()), Box::new(rhs.clone())), |_| None), Some(expected));
        }
    }
    assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0);
}

#[test]
fn shallow_fold_preserves_literal_widths_and_exact_ast_results() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let guard = solver.declare_const(Ty::Bool, loc);
    let guard = solver.translate_exp(&Var(guard));
    let symbol = solver.declare_bitvector(8, loc);
    let symbol = solver.translate_exp(&Var(symbol));
    let truth = Ast::mk_bool(&ctx, true);
    let falsity = Ast::mk_bool(&ctx, false);
    let one = Ast::mk_bv_u64(&ctx, 8, 1);
    let two = Ast::mk_bv_u64(&ctx, 8, 2);
    let three = Ast::mk_bv_u64(&ctx, 8, 3);
    let composite = one.mk_bvadd(&two);
    let id = solver.get_enum(Name::from_u32(903), 2);
    let member = Ast::mk_enum_member(&solver.enums, id, 0);
    let bits129 = Ast::mk_bv(&ctx, 129, &(0..129).map(|i| i == 128).collect::<Vec<_>>());
    let bits130 = Ast::mk_bv_u64(&ctx, 130, 0);
    for literal in [truth.clone(), falsity.clone(), one.clone(), bits129.clone()] {
        assert_eq!(fold_shallow(&literal).unwrap().z3_ast, literal.z3_ast);
    }
    for (input, expected) in [
        (truth.mk_not(), &falsity),
        (symbol.mk_eq(&symbol), &truth),
        (member.mk_eq(&member), &truth),
        (composite.clone(), &three),
        (three.extract(0, 0), &Ast::mk_bv_u64(&ctx, 1, 1)),
        (truth.ite(&one, &symbol), &one),
        (falsity.ite(&symbol, &two), &two),
        (guard.ite(&two, &two), &two),
        (guard.ite(&bits129, &bits129), &bits129),
    ] {
        assert_eq!(fold_shallow(&input).unwrap().z3_ast, expected.z3_ast);
    }
    for input in [
        symbol.clone(),
        member,
        bits130,
        guard.ite(&one, &two),
        truth.ite(&composite, &two),
        symbol.mk_bvadd(&one),
        composite.mk_bvadd(&one),
        two.mk_bvudiv(&Ast::mk_bv_u64(&ctx, 8, 3)),
    ] {
        assert!(fold_shallow(&input).is_none());
    }
}

#[test]
fn finite_domain_witness_short_circuit_skips_single_assertion_simplification() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let p = solver.declare_const(Ty::Bool, loc);
    let selected = Ite(Box::new(Var(p)), Box::new(bits64(1, 8)), Box::new(bits64(0, 8)));
    solver.assert(Eq(Box::new(Bvadd(Box::new(Var(x)), Box::new(selected))), Box::new(bits64(2, 8))));
    let anchor = solver.translate_exp(&Var(x));
    let one = Ast::mk_bv_u64(&ctx, 8, 1);
    let zero = Ast::mk_bv_u64(&ctx, 8, 0);
    let prefix = PathConditions::new(&solver).unwrap();

    let before = AST_SIMPLIFY_CALLS.get();
    assert!(!prefix.excludes_branch_candidate(&solver, &prefix.branch_anchor(&solver, &anchor), &one));
    assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0, "复杂断言有真值见证");
    assert!(
        prefix.excludes_branch_candidate(&solver, &prefix.branch_anchor(&solver, &anchor), &zero),
        "断言代入零后恒假"
    );
}

#[test]
fn finite_domain_witness_short_circuit_preserves_joint_contradictions() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let p = solver.declare_const(Ty::Bool, loc);
    let selected = Eq(Box::new(Var(x)), Box::new(bits64(1, 8)));
    solver.assert(And(Box::new(selected.clone()), Box::new(Var(p))));
    solver.assert(And(Box::new(selected), Box::new(Not(Box::new(Var(p))))));
    let anchor = solver.translate_exp(&Var(x));
    let one = Ast::mk_bv_u64(&ctx, 8, 1);
    let prefix = PathConditions::new(&solver).unwrap();

    let before = AST_SIMPLIFY_CALLS.get();
    assert!(!prefix.excludes_branch_candidate(&solver, &prefix.branch_anchor(&solver, &anchor), &one));
    assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0, "两条断言各自有真值见证");
    assert_eq!(
        solver.project_finite_values(&prefix, x, x, vec![bits64(1, 8)]),
        FiniteDomain::Known(Vec::new()),
        "同一候选的联合投影必须保留互相矛盾的两个残余"
    );
}

fn random(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn constant(width: u32, state: &mut u64) -> Exp<Sym> {
    Bits((0..width).map(|_| random(state) & 1 != 0).collect())
}

#[test]
fn anchor_projection_visits_each_native_node_once() {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let [anchor, other] = std::array::from_fn(|_| {
        let sym = solver.declare_const(Ty::Bool, loc);
        solver.translate_exp(&Var(sym))
    });
    let shared = anchor.mk_and(&other);
    let root = shared.mk_or(&shared.mk_not());
    let value = Ast::mk_bool(&ctx, false);
    let asts = prefix_index::ProjectionAsts::new(&ctx);
    let graph = Rc::new(RefCell::new(projection::AssertionGraph::default()));
    let mut projection = AnchorProjection::new(Rc::clone(&graph));

    let before = projection::AST_CHILDREN_VISITS.get();
    graph.borrow_mut().add_roots([root.z3_ast, other.z3_ast]);
    projection.index_dependencies(&anchor, &value).unwrap();
    assert!(projection.contains_indexed_anchor(root.z3_ast));
    assert!(!projection.contains_indexed_anchor(other.z3_ast));
    assert_eq!(projection::AST_CHILDREN_VISITS.get() - before, 5, "每个原生节点只读取一次子项");

    let fact = projection
        .project_assertion(&asts, root.z3_ast, &anchor, &value, &mut HashMap::new(), ProjectionPurpose::Exact)
        .unwrap();
    assert_eq!(fact.truth, Some(true));
    assert!(!fact.unchanged);
    let mut reference = root.substitute(&anchor, &value).unwrap();
    reference.simplify_native();
    assert_eq!(reference.get_bool_value(), Some(true));
}

#[test]
fn anchor_projection_preserves_both_parents_of_a_shared_subgraph() {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let [anchor, other, left_input, right_input] = std::array::from_fn(|_| {
        let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.translate_exp(&Var(sym))
    });
    let shared = anchor.mk_and(&other);
    let left = shared.mk_or(&left_input);
    let right = shared.mk_or(&right_input);
    let root = left.mk_and(&right);
    let asts = prefix_index::ProjectionAsts::new(&ctx);

    let before = projection::AST_CHILDREN_VISITS.get();
    assert_eq!(projection::may_contain_anchor(&root, &anchor), Some(true));
    assert_eq!(projection::AST_CHILDREN_VISITS.get() - before, 3, "首次命中锚点即结束遍历");
    assert_eq!(projection::may_contain_anchor(&left, &right_input), Some(false));

    let graph = Rc::new(RefCell::new(projection::AssertionGraph::default()));
    graph.borrow_mut().add_roots([root.z3_ast]);
    let before = projection::AST_CHILDREN_VISITS.get();
    let mut first = AnchorProjection::new(Rc::clone(&graph));
    first.index_dependencies(&anchor, &Ast::mk_bool(&ctx, false)).unwrap();
    assert_eq!(projection::AST_CHILDREN_VISITS.get() - before, 8, "共享子图只登记一次");
    for concrete_anchor in [false, true] {
        let value = Ast::mk_bool(&ctx, concrete_anchor);
        let mut projection = AnchorProjection::new(Rc::clone(&graph));
        let before = projection::AST_CHILDREN_VISITS.get();
        projection.index_dependencies(&anchor, &value).unwrap();
        assert!(projection.contains_indexed_anchor(root.z3_ast));
        assert!(projection.contains_indexed_anchor(left.z3_ast), "左父节点依赖锚点 {concrete_anchor}");
        assert!(projection.contains_indexed_anchor(right.z3_ast), "右父节点依赖锚点 {concrete_anchor}");
        assert_eq!(projection::AST_CHILDREN_VISITS.get() - before, 0, "查询父节点应复用反向边");

        let mut rebuilt = HashMap::new();
        let fact = projection
            .project_assertion(&asts, root.z3_ast, &anchor, &value, &mut rebuilt, ProjectionPurpose::Exact)
            .unwrap();
        assert_eq!(fact.truth, None, "锚点取 {concrete_anchor} 时投影仍含符号值");
        assert!(!fact.unchanged);
        for (name, original) in [("左父节点", &left), ("右父节点", &right), ("根节点", &root)] {
            let (residual, _) = &rebuilt[&original.z3_ast];
            let reference = original.substitute(&anchor, &value).unwrap();
            let difference = residual.mk_eq(&reference).mk_not();
            assert_eq!(
                unsafe { Z3_solver_check_assumptions(ctx.z3_ctx, solver.z3_solver, 1, &difference.z3_ast) },
                Z3_L_FALSE,
                "锚点取 {concrete_anchor} 时{name}的投影残余应与原生代入等价"
            );
        }
    }
}

#[test]
fn ground_assertions_match_z3_for_thousands_of_assignments() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let mut state = 0xcafe_9ad0_c6fe_bb01;
    for width in [1, 8, 32, 64, 65, 127, 128, 129] {
        let x = solver.declare_bitvector(width, info);
        let y = solver.declare_bitvector(width, info);
        let u = solver.declare_bitvector(width, info);
        let shifted = solver.define_const(Bvadd(Box::new(Var(x)), Box::new(bits64(1, width))), info);
        for case in 0..512 {
            let x_bits = if case % 17 == 0 { Bits(vec![true; width as usize]) } else { constant(width, &mut state) };
            let y_bits = if case % 7 == 0 { bits64(1, width) } else { constant(width, &mut state) };
            let u_bits = constant(width, &mut state);
            let variant = random(&mut state);
            let cmp = match variant % 8 {
                0 => Bvslt,
                1 => Bvsle,
                2 => Bvsgt,
                3 => Bvsge,
                4 => Bvult,
                5 => Bvule,
                6 => Bvugt,
                _ => Bvuge,
            };
            let op = match (variant >> 8) % 13 {
                0 => Bvadd,
                1 => Bvsub,
                2 => Bvmul,
                3 => Bvand,
                4 => Bvor,
                5 => Bvxor,
                6 => Bvshl,
                7 => Bvlshr,
                8 => Bvashr,
                9 => Bvnand,
                10 => Bvnor,
                11 => Bvxnor,
                _ => Bvadd,
            };
            let a = op(Box::new(Var(shifted)), Box::new(Var(y)));
            let b = if case % 13 == 12 { Bvneg(Box::new(Var(u))) } else { Var(u) };
            let middle = cmp(Box::new(Var(x)), Box::new(Var(y)));
            let expr = Ite(Box::new(middle), Box::new(a), Box::new(b));
            let expr = if width == 1 {
                expr
            } else {
                Concat(Box::new(Extract(width - 1, 1, Box::new(expr))), Box::new(Extract(0, 0, Box::new(Var(x)))))
            };
            let extension = u32::from(width < 129);
            let expr = if case % 3 == 0 {
                SignExtend(extension, Box::new(expr))
            } else {
                ZeroExtend(extension, Box::new(expr))
            };
            let other = if case % 3 == 0 {
                SignExtend(extension, Box::new(Var(u)))
            } else {
                ZeroExtend(extension, Box::new(Var(u)))
            };
            let first = cmp(Box::new(expr), Box::new(other));
            let second = Neq(Box::new(Var(x)), Box::new(Var(y)));
            let assertion = if variant >> 16 & 1 == 0 {
                And(Box::new(first), Box::new(second))
            } else {
                Or(Box::new(first), Box::new(Not(Box::new(second))))
            };
            let pairs = [(x, x_bits), (y, y_bits), (u, u_bits)];
            let source = pairs.iter().map(|(sym, _)| solver.translate_exp(&Var(*sym))).collect::<Vec<_>>();
            let concrete = pairs.iter().map(|(_, bits)| solver.translate_exp(bits)).collect::<Vec<_>>();
            let from = source.iter().map(|ast| ast.z3_ast).collect::<Vec<_>>();
            let to = concrete.iter().map(|ast| ast.z3_ast).collect::<Vec<_>>();
            let replacements = from.iter().copied().zip(to.iter().copied()).collect::<Vec<_>>();
            let ast = solver.translate_exp(&assertion);
            let expected = ast.substitute_many(&from, &to).unwrap().structural_bool().expect("具体断言应可判定");
            let assignments = pairs.into_iter().collect::<HashMap<_, _>>();
            let prefix = PathConditions::new(&solver).unwrap();
            assert_eq!(
                eval_assertion(&assertion, |sym| assignments.get(&sym), |sym| prefix.definition(sym)),
                Some(expected),
                "宽度 {width}，样本 {case}"
            );
            assert_eq!(
                AstEvaluator::new(&ctx).evaluate(ast.z3_ast, &replacements),
                Some((expected, true)),
                "宽度 {width}，样本 {case}"
            );
        }
    }
}

#[test]
fn evaluate_ite_short_circuits_unselected_symbolic_branch() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let c = solver.declare_const(Ty::Bool, loc);
    let x = solver.declare_bitvector(8, loc);
    let guard = solver.translate_exp(&Var(c));
    let free = solver.translate_exp(&Var(x));
    let four = Ast::mk_bv_u64(&ctx, 8, 4);
    let seven = Ast::mk_bv_u64(&ctx, 8, 7);
    let evaluator = AstEvaluator::new(&ctx);

    for (truth, value, chosen, unchosen) in [(true, 4, &four, &seven), (false, 7, &seven, &four)] {
        let literal = bits64(value, 8);
        let concrete_guard = Bool(truth);
        let (yes, no) = if truth { (literal.clone(), Var(x)) } else { (Var(x), literal.clone()) };
        let ite = Ite(Box::new(Var(c)), Box::new(yes), Box::new(no));
        assert_eq!(eval_projected(&ite, |sym| (sym == c).then_some(&concrete_guard)), Some(literal));

        let boolean = Ast::mk_bool(&ctx, truth);
        let original = if truth { guard.ite(chosen, &free) } else { guard.ite(&free, chosen) };
        let assertion = original.mk_eq(chosen);
        let replacements = [(guard.z3_ast, boolean.z3_ast)];
        let before = projection::AST_CHILDREN_VISITS.get();
        assert_eq!(evaluator.evaluate(assertion.z3_ast, &replacements), Some((true, true)));
        assert_eq!(evaluator.evaluate(original.mk_eq(unchosen).z3_ast, &replacements), Some((false, true)));
        assert_eq!(evaluator.evaluate(assertion.z3_ast, &[]), None);
        assert_eq!(projection::AST_CHILDREN_VISITS.get(), before, "守卫命中后无需检查未选臂的替换依赖");

        let rewrites = rewrites::Rewrites::new(&ctx);
        let mut dependencies = rewrites::InputDependencies::new(std::iter::once((0, guard.z3_ast)));
        let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
        let before = (SUBGRAPH_SUBSTITUTIONS.get(), SUBGRAPH_REBUILDS.get(), AST_SIMPLIFY_CALLS.get());
        let (unchanged, truth, residual) =
            rewrites.narrow(&replacements, &assertion, &mut dependencies, &mut subgraphs).unwrap();
        assert_eq!((unchanged, truth, residual.get_bool_value()), (false, Some(true), Some(true)));
        assert_eq!((SUBGRAPH_SUBSTITUTIONS.get(), SUBGRAPH_REBUILDS.get(), AST_SIMPLIFY_CALLS.get()), before);
    }

    let truth = Ast::mk_bool(&ctx, true);
    let unchosen = free.mk_bvadd(&seven);
    let assertion = truth.ite(&four, &unchosen).mk_eq(&four);
    assert_eq!(evaluator.evaluate(assertion.z3_ast, &[]), Some((true, false)));
    assert_eq!(evaluator.evaluate(assertion.z3_ast, &[(free.z3_ast, four.z3_ast)]), Some((true, true)));
    let blocked = [(unchosen.z3_ast, unchosen.z3_ast), (free.z3_ast, four.z3_ast)];
    assert_eq!(evaluator.evaluate(assertion.z3_ast, &blocked), Some((true, false)));
    let replaced = [(unchosen.z3_ast, seven.z3_ast), (free.z3_ast, four.z3_ast)];
    assert_eq!(evaluator.evaluate(assertion.z3_ast, &replaced), Some((true, true)));
}

#[test]
fn ground_assertions_decline_unknowns_and_keep_the_z3_result() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let condition = Eq(Box::new(Var(x)), Box::new(bits64(2, 8)));
    let modulo = Eq(Box::new(Bvsmod(Box::new(Var(x)), Box::new(bits64(3, 8)))), Box::new(bits64(2, 8)));
    assert_eq!(eval_assertion(&condition, |_| None, |_| None), None);
    let bits = bits64(2, 8);
    assert_eq!(eval_assertion(&modulo, |sym| (sym == x).then_some(&bits), |_| None), None);
    let anchor = solver.translate_exp(&Var(x));
    let value = Ast::mk_bv_u64(&ctx, 8, 2);
    // 构造原生有符号模运算，以覆盖求值器尚未处理的运算。
    let three = Ast::mk_bv_u64(&ctx, 8, 3);
    let two = Ast::mk_bv_u64(&ctx, 8, 2);
    let modulo = unsafe { witness_shadow::owned_ast(&ctx, Z3_mk_bvsmod(ctx.z3_ctx, anchor.z3_ast, three.z3_ast)) };
    let original = modulo.mk_eq(&two);
    assert_eq!(AstEvaluator::new(&ctx).evaluate(original.z3_ast, &[(anchor.z3_ast, value.z3_ast)]), None);
    assert_eq!(original.substitute(&anchor, &value).unwrap().structural_bool(), Some(true));
}

#[test]
fn checkpoint_refutation_preserves_unknowns_and_rebindings() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let flag = solver.declare_const(Ty::Bool, loc);
    let sum = solver.define_bitvector(Bvadd(Box::new(Var(x)), Box::new(bits64(1, 8))), loc);
    let test = Eq(Box::new(Var(sum)), Box::new(bits64(0, 8)));
    solver.assert(Or(Box::new(Var(flag)), Box::new(test)));
    let point = checkpoint(&mut solver);
    let bind = |value, active: Option<bool>| {
        move |sym, _: &Ty| {
            if sym == x {
                Some(bits64(value, 8))
            } else {
                active.map(Bool)
            }
        }
    };
    assert_eq!(point.refutes_input(bind(0, None)), Ok(false));
    assert_eq!(point.refutes_input(bind(0, Some(true))), Ok(false));
    assert_eq!(point.refutes_input(bind(0, Some(false))), Ok(true));
    assert_eq!(point.refutes_input(bind(255, Some(false))), Ok(false));
    solver.add(Def::DefineConst(x, bits64(0, 8)));
    let rebound = checkpoint(&mut solver);
    // 新的 x=0 不能代入旧断言。原绑定仍可取 255。
    assert_eq!(rebound.refutes_input(bind(0, Some(false))), Ok(false));
    assert_eq!(solver.check_sat_with(&Not(Box::new(Var(flag))), loc), SmtResult::Sat);
}

#[test]
fn checkpoint_refutation_propagates_stop_during_collection_and_evaluation() {
    use crate::executor::program_control::stop_after_checks;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    solver.assert(Var(x));
    solver.assert(Not(Box::new(Var(x))));
    let point = checkpoint(&mut solver);
    let events = point.trace().as_ref().unwrap().events_rev().count();
    // 分别在入口、逆序收集事件和首条断言求值中停止。后续的假断言不能覆盖停止错误。
    for (checks, expected_bindings) in [(0, 0), (events, 0), (events + 2, 1)] {
        let mut bindings = 0;
        let result = stop_after_checks(checks, || {
            point.refutes_input(|_, _| {
                bindings += 1;
                Some(Bool(true))
            })
        });
        assert_eq!(result, Err(SmtError::ProgramStopped));
        assert_eq!(bindings, expected_bindings);
    }
    assert_eq!(point.refutes_input(|_, _| Some(Bool(true))), Ok(true));
}

#[test]
fn ground_assertions_follow_deep_definition_chains() {
    let mut definitions = HashMap::new();
    for i in 1..=20_000 {
        definitions.insert(Sym::from_u32(i), Bvadd(Box::new(Var(Sym::from_u32(i - 1))), Box::new(bits64(1, 16))));
    }
    let assertion = Eq(Box::new(Var(Sym::from_u32(20_000))), Box::new(bits64(20_001, 16)));
    let assignments = HashMap::from([(Sym::from_u32(0), bits64(1, 16))]);
    assert_eq!(eval_assertion(&assertion, |sym| assignments.get(&sym), |sym| definitions.get(&sym)), Some(true));
}

fn candidate_fixture<T>(check: impl FnOnce(&mut Solver<'_, B64>, Sym, Sym, Sym) -> T) -> T {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let eq = |sym, n| Eq(Box::new(Var(sym)), Box::new(bits64(n, 8)));
    for sym in [x, y] {
        solver.assert(Or(Box::new(eq(sym, 1)), Box::new(eq(sym, 2))));
    }
    let add = Bvadd(Box::new(Var(x)), Box::new(bits64(1, 8)));
    solver.assert(Not(Box::new(Eq(Box::new(add), Box::new(bits64(3, 8))))));
    let target = solver.define_const(Bvshl(Box::new(Var(x)), Box::new(bits64(1, 8))), info);
    let joint = solver.define_const(Bvadd(Box::new(Var(x)), Box::new(Var(y))), info);
    check(&mut solver, x, target, joint)
}

#[test]
fn ground_branch_exclusions_preserve_candidate_order() {
    let result = candidate_fixture(|solver, x, _, _| {
        let prefix = PathConditions::new(solver).unwrap();
        let anchor = solver.translate_exp(&Var(x));
        let anchor = prefix.branch_anchor(solver, &anchor);
        let before = STRUCTURAL_BOOLS.get();
        let excluded = [1, 2].map(|n| {
            let value = Ast::mk_bv_u64(solver.ctx, 8, n);
            prefix.excludes_branch_candidate(solver, &anchor, &value)
        });
        (excluded, STRUCTURAL_BOOLS.get() - before)
    });
    assert_eq!(result, ([false, true], 0));
}

#[test]
fn ground_single_projection_preserves_candidates_and_certification() {
    let result = candidate_fixture(|solver, x, target, _| {
        let prefix = PathConditions::new(solver).unwrap();
        solver.project_finite_values(&prefix, target, x, vec![bits64(1, 8), bits64(2, 8)])
    });
    assert_eq!(result, FiniteDomain::Bounded(vec![bits64(2, 8)]));
}

#[test]
fn ground_joint_narrowing_preserves_candidates_and_certification() {
    let base = vec![(bits64(2, 8), true), (bits64(3, 8), true)];
    let guarded = vec![(bits64(3, 8), true)];
    let result = candidate_fixture(|solver, x, _, joint| {
        let collect = |solver: &Solver<'_, B64>| {
            let prefix = PathConditions::new(solver).unwrap();
            let mut combined = Vec::new();
            solver
                .combined_values(&prefix, &Var(joint), |mut ast, exact| {
                    combined.push((ast.finite_bits().unwrap(), exact));
                    true
                })
                .unwrap();
            combined
        };
        let mut results = vec![collect(solver), collect(solver)];
        let y_is_two = Eq(Box::new(Bvsub(Box::new(Var(joint)), Box::new(Var(x)))), Box::new(bits64(2, 8)));
        let tx = solver.start_transaction_with_guard(Some(y_is_two));
        results.extend([collect(solver), collect(solver)]);
        solver.rollback_transaction(tx);
        results.push(collect(solver));

        // 独立断言不改变候选的可行性。
        let loc = SourceLoc::unknown();
        let independent = solver.declare_const(Ty::Bool, loc);
        solver.assert(Var(independent));
        let impossible = Eq(Box::new(Var(x)), Box::new(bits64(2, 8)));
        (results, solver.check_sat_with(&impossible, loc))
    });
    let expected = (vec![base.clone(), base.clone(), guarded.clone(), guarded, base], Unsat);
    assert_eq!(result, expected);
}

#[test]
fn ground_assertions_respect_overlapping_ast_replacements() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let x = solver.translate_exp(&Var(x));
    let one = Ast::mk_bv_u64(&ctx, 8, 1);
    let two = Ast::mk_bv_u64(&ctx, 8, 2);
    let three = Ast::mk_bv_u64(&ctx, 8, 3);
    let sum = Ast::mk_bvadd(&x, &one);
    let assertion = Ast::mk_eq(&sum, &three);
    let identity = [(sum.z3_ast, sum.z3_ast), (x.z3_ast, two.z3_ast)];
    let replace = [(sum.z3_ast, three.z3_ast), (x.z3_ast, one.z3_ast)];
    for (replacements, expected) in [(identity, None), (replace, Some(true))] {
        let (from, to): (Vec<_>, Vec<_>) = replacements.into_iter().unzip();
        assert_eq!(assertion.substitute_many(&from, &to).unwrap().structural_bool(), expected);
        assert_eq!(
            AstEvaluator::new(&ctx).evaluate(assertion.z3_ast, &replacements),
            expected.map(|value| (value, true))
        );
    }
}

#[test]
fn projected_ground_bitvectors_preserve_width_without_native_simplification() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let mut rng = 0x67e1_047a_5d99_11f3;
    let mut native_calls = 0;
    for width in [8, 64, 65, 129] {
        let x = solver.declare_bitvector(width, info);
        let addend = constant(width, &mut rng);
        let formula = Bvadd(Box::new(Var(x)), Box::new(addend.clone()));
        let target = solver.define_const(formula, info);
        let prefix = PathConditions::new(&solver).unwrap();
        for _ in 0..32 {
            let value = constant(width, &mut rng);
            let mut expected = solver.translate_exp(&Bvadd(Box::new(value.clone()), Box::new(addend.clone())));
            expected.simplify_native();
            let expected = expected.finite_bits().unwrap();
            let mut projected = HashMap::from([(x, Some(value))]);
            let before = AST_SIMPLIFY_CALLS.get();
            assert_eq!(solver.project_finite_definition(target, &prefix, &mut projected), Some(expected));
            native_calls += AST_SIMPLIFY_CALLS.get() - before;
        }
    }
    assert_eq!(native_calls, 0, "操作数已知时可以直接计算投影的位向量");
}
