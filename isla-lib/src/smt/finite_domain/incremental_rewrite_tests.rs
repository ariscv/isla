use super::*;
use crate::bitvector::b64::B64;
use Exp::*;

fn eq(sym: Sym, n: u64) -> Exp<Sym> {
    Eq(Box::new(Var(sym)), Box::new(bits64(n, 8)))
}

fn allowed(sym: Sym) -> Exp<Sym> {
    Or(Box::new(eq(sym, 1)), Box::new(eq(sym, 2)))
}

fn native_config() -> Config {
    configure_tastic(Tactic::Qfaufbv);
    Config::new()
}

fn forall_eq<'ctx>(free: &Ast<'ctx>, local: &Ast<'ctx>) -> Ast<'ctx> {
    let ctx = free.ctx;
    let body = free.mk_eq(local);
    unsafe {
        let bound = Z3_to_app(ctx.z3_ctx, local.z3_ast);
        let term = Z3_mk_forall_const(ctx.z3_ctx, 0, 1, &bound, 0, ptr::null(), body.z3_ast);
        witness_shadow::owned_ast(ctx, term)
    }
}

#[test]
fn shared_overlay_substitute_handles_parent_optional_and_identity_anchors() {
    use crate::executor::program_control::CheckScope;
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let [x, y] = std::array::from_fn(|_| solver.declare_bitvector(8, SourceLoc::unknown()));
    let fun = solver.fresh();
    solver.add(Def::DeclareFun(fun, vec![Ty::BitVec(8); 2], Ty::BitVec(8)));
    let call = |left, right| solver.translate_exp(&App(fun, vec![left, right]));
    let add_y = |left| Bvadd(Box::new(left), Box::new(Var(y)));
    let parent = add_y(Var(x));
    let root = call(parent.clone(), Var(x));
    let parent_ast = solver.translate_exp(&parent);
    let x_ast = solver.translate_exp(&Var(x));
    let one = Ast::mk_bv_u64(&ctx, 8, 1);
    let two = Ast::mk_bv_u64(&ctx, 8, 2);
    let mut deps = rewrites::InputDependencies::with_required(
        [(0, parent_ast.z3_ast, false), (1, x_ast.z3_ast, true)].into_iter(),
        rewrites::RootLifetime::OutlivesCache,
    );
    assert_eq!(deps.mask(parent_ast.z3_ast, ctx.z3_ctx), Some(3));
    let shared = rewrites::SubgraphRewrites::new(&ctx);
    let _scope = CheckScope::enter(true);
    for (pairs, expected) in [
        (vec![(parent_ast.z3_ast, two.z3_ast), (x_ast.z3_ast, one.z3_ast)], call(bits64(2, 8), bits64(1, 8))),
        (vec![(x_ast.z3_ast, one.z3_ast)], call(add_y(bits64(1, 8)), bits64(1, 8))),
        (vec![(parent_ast.z3_ast, parent_ast.z3_ast), (x_ast.z3_ast, one.z3_ast)], call(parent, bits64(1, 8))),
    ] {
        let (from, to): (Vec<_>, Vec<_>) = pairs.iter().copied().unzip();
        let actual = root.substitute_many_with_shared(&from, &to, &pairs, &deps, &shared).unwrap();
        assert_eq!(actual.z3_ast, expected.z3_ast);
        assert!(deps.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));
    }
}

#[test]
fn shared_overlay_substitute_preserves_leaf_var_quantifier_and_cancel() {
    use crate::executor::program_control::{interrupted, CheckScope, ProgramControl};
    const NAME: &str = concat!(
        "smt::finite_domain::incremental_rewrite_tests::",
        "shared_overlay_substitute_preserves_leaf_var_quantifier_and_cancel"
    );
    // 程序中断处理器属于整个进程。
    if std::env::var_os("ISLA_TEST_SHARED_OVERLAY_INTERRUPT_CHILD").is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", NAME, "--nocapture"])
            .env("ISLA_TEST_SHARED_OVERLAY_INTERRUPT_CHILD", "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        return;
    }
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let [x, local] = std::array::from_fn(|_| {
        let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
        solver.translate_exp(&Var(symbol))
    });
    let z3 = ctx.z3_ctx;
    let bound = unsafe {
        let sort = Z3_get_sort(z3, x.z3_ast);
        witness_shadow::owned_ast(&ctx, Z3_mk_bound(z3, 0, sort))
    };
    let [one, seven, eight] = [1, 7, 8].map(|n| Ast::mk_bv_u64(&ctx, 8, n));
    let quantified = forall_eq(&x, &local);
    let replaced = forall_eq(&seven, &local);
    let nested = x.mk_bvadd(&one).mk_eq(&eight).mk_and(&quantified);
    let expected = seven.mk_bvadd(&one).mk_eq(&eight).mk_and(&replaced);
    let mut deps = rewrites::InputDependencies::new([(0, x.z3_ast)].into_iter());
    assert_eq!(deps.mask(quantified.z3_ast, z3), Some(u128::MAX));
    let shared = rewrites::SubgraphRewrites::new(&ctx);
    let from = [x.z3_ast];
    let to = [seven.z3_ast];
    let pairs = [(from[0], to[0])];
    let replace =
        |root: &Ast<'_>| root.substitute_many_with_shared(&from, &to, &pairs, &deps, &shared).map(|ast| ast.z3_ast);

    for checks in [false, true] {
        let _scope = CheckScope::enter(checks);
        for (root, wanted) in [(&x, &seven), (&bound, &bound), (&quantified, &replaced), (&nested, &expected)] {
            assert_eq!(replace(root), Some(wanted.z3_ast));
        }
    }
    {
        let _control = ProgramControl::install();
        let _scope = CheckScope::enter(true);
        SUBGRAPH_REBUILDS.set(0);
        rewrites::AFTER_SUBGRAPH_REBUILD.set(Some(|shared_deps| {
            assert!(shared_deps.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));
            assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
        }));
        assert!(replace(&nested).is_none());
        assert!(interrupted());
        assert_eq!(SUBGRAPH_REBUILDS.get(), 1);
        assert_eq!(nested.substitute_many_with_shared(&[], &[], &[], &deps, &shared).unwrap().z3_ast, nested.z3_ast);
    }
    assert!(deps.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));
    let _scope = CheckScope::enter(true);
    rewrites::AFTER_SUBGRAPH_REBUILD.set(Some(|_| panic!("共享子图重建后的测试 panic")));
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| replace(&nested)));
    let Err(payload) = panicked else { panic!("测试钩子必须触发 panic") };
    assert_eq!(payload.downcast_ref::<&str>(), Some(&"共享子图重建后的测试 panic"));
    assert!(deps.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));
    assert_eq!(replace(&nested), Some(expected.z3_ast));
    assert!(deps.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));
}

#[test]
fn shared_overlay_substitute_reuses_indexed_subgraph_with_zero_shared_growth() {
    use crate::executor::program_control::CheckScope;
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let [x, y, z] = std::array::from_fn(|_| solver.declare_bitvector(8, SourceLoc::unknown()));
    let p = solver.fresh();
    solver.add(Def::DeclareFun(p, vec![Ty::BitVec(8)], Ty::BitVec(8)));
    let outer = std::array::from_fn::<_, 2, _>(|_| {
        let g = solver.fresh();
        solver.add(Def::DeclareFun(g, vec![Ty::BitVec(8); 2], Ty::BitVec(8)));
        g
    });
    let p = |arg| App(p, vec![arg]);
    let px = solver.translate_exp(&p(Var(x)));
    let py = solver.translate_exp(&p(Var(y)));
    let x_ast = solver.translate_exp(&Var(x));
    let z_ast = solver.translate_exp(&Var(z));
    let seven = Ast::mk_bv_u64(&ctx, 8, 7);
    let two = Ast::mk_bv_u64(&ctx, 8, 2);
    let pairs = [(x_ast.z3_ast, seven.z3_ast), (z_ast.z3_ast, two.z3_ast)];
    let mut deps = rewrites::InputDependencies::new([(0, x_ast.z3_ast), (1, z_ast.z3_ast)].into_iter());
    assert_eq!(deps.mask(px.z3_ast, ctx.z3_ctx), Some(1));
    assert_eq!(deps.mask(py.z3_ast, ctx.z3_ctx), Some(0));
    let mut shared = rewrites::SubgraphRewrites::new(&ctx);
    let _scope = CheckScope::enter(true);
    for (i, arg, expected_arg, visits, rebuilds) in [(0, p(Var(y)), p(Var(y)), 1, 2), (1, Var(z), bits64(2, 8), 2, 1)] {
        if i == 1 {
            // 第二轮的共享子式只依赖 x，命中按有效代入项登记的改写。
            shared.substitute(&px, &pairs[..1], &mut deps, false).unwrap();
        }
        let pairs = &pairs[..=i];
        let (from, to): (Vec<_>, Vec<_>) = pairs.iter().copied().unzip();
        let gx = App(outer[i], vec![p(Var(x)), arg]);
        let root = solver.translate_exp(&gx);
        let expected = solver.translate_exp(&App(outer[i], vec![p(bits64(7, 8)), expected_arg]));
        let masks = deps.cached_mask_count();
        let sizes = deps.index_storage_sizes();
        let retained = shared.retained_ast_count();
        assert_eq!(retained, [0, 4][i]);
        projection::AST_CHILDREN_VISITS.set(0);
        SUBGRAPH_REBUILDS.set(0);
        let actual = root.substitute_many_with_shared(&from, &to, pairs, &deps, &shared).unwrap();
        assert_eq!(actual.z3_ast, expected.z3_ast);
        assert_eq!(deps.cached_mask_count() - masks, 0);
        assert_eq!(deps.index_storage_sizes(), sizes);
        assert_eq!(shared.retained_ast_count() - retained, 0);
        assert_eq!(projection::AST_CHILDREN_VISITS.get(), visits);
        assert_eq!(SUBGRAPH_REBUILDS.get(), rebuilds);
        assert!(deps.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));
    }
}

#[test]
fn shared_overlay_reuses_raw_terms_even_when_their_truth_was_folded() {
    use crate::executor::program_control::CheckScope;
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let [x, y] = std::array::from_fn(|_| {
        let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.translate_exp(&Var(sym))
    });
    let on = Ast::mk_bool(&ctx, true);
    let off = Ast::mk_bool(&ctx, false);
    let left = x.mk_not();
    let right = x.mk_or(&y);
    let root = left.mk_and(&right);
    let from = [x.z3_ast, y.z3_ast];
    let mut deps = rewrites::InputDependencies::new(from.into_iter().enumerate());
    let mut shared = rewrites::SubgraphRewrites::new(&ctx);
    let scope = CheckScope::enter(true);
    let pairs = [(x.z3_ast, off.z3_ast), (y.z3_ast, on.z3_ast)];
    assert_eq!(shared.substitute(&left, &pairs[..1], &mut deps, true).unwrap().1, Some(true));
    assert_eq!(shared.substitute(&right, &pairs, &mut deps, true).unwrap().1, Some(true));
    // 同一组代入项还可有不折叠的其它节点，不能只查询先找到的表。
    shared.substitute(&x.mk_and(&y), &pairs, &mut deps, false).unwrap();
    let retained = shared.retained_ast_count();
    for (value, rebuilds) in [(&off, 1), (&on, 3)] {
        let to = [value.z3_ast, on.z3_ast];
        let expected = root.substitute_many(&from, &to).unwrap();
        let replacements = [(from[0], to[0]), (from[1], to[1])];
        SUBGRAPH_REBUILDS.set(0);
        let actual = root.substitute_many_with_shared(&from, &to, &replacements, &deps, &shared).unwrap();
        assert_eq!(actual.z3_ast, expected.z3_ast);
        assert_eq!(SUBGRAPH_REBUILDS.get(), rebuilds);
        assert_eq!(shared.retained_ast_count(), retained);
    }
    drop(scope);
}

#[test]
fn ast_as_app_unchecked_matches_z3_to_app_for_apps() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let [x, y] = std::array::from_fn(|_| {
        let sym = solver.declare_bitvector(8, info);
        solver.translate_exp(&Var(sym))
    });
    let sum = x.mk_bvadd(&y);
    let quantified = forall_eq(&x, &y);
    let z3 = ctx.z3_ctx;
    unsafe {
        for (node, arity) in [(x.z3_ast, 0), (sum.z3_ast, 2)] {
            assert!(Z3_is_app(z3, node));
            let app = projection::ast_as_app_unchecked(z3, node);
            assert_eq!(app, Z3_to_app(z3, node));
            assert_eq!(Z3_get_app_num_args(z3, app), arity);
        }
        assert!(!Z3_is_app(z3, quantified.z3_ast));
        assert!(matches!(projection::ast_children(z3, quantified.z3_ast), projection::AstChildren::Opaque));
    }
}

fn reference_narrow<'ctx>(original: &Ast<'ctx>, replacements: &[(Z3_ast, Z3_ast)]) -> (bool, Option<bool>, Ast<'ctx>) {
    let (from, to): (Vec<_>, Vec<_>) = replacements.iter().copied().unzip();
    let mut residual = original.substitute_many(&from, &to).unwrap();
    let unchanged = residual.z3_ast == original.z3_ast;
    let truth = residual.reference_structural_bool();
    (unchanged, truth, residual)
}

#[test]
fn branch_sparse_rebuild_shares_neighbouring_assertions() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let mut shared = Var(y);
    for _ in 0..45 {
        shared = Bvmul(Box::new(shared), Box::new(bits64(3, 8)));
    }
    let diamond = Bvadd(Box::new(Var(x)), Box::new(shared.clone()));
    for i in 0..32 {
        let fact = Eq(Box::new(Bvadd(Box::new(diamond.clone()), Box::new(diamond.clone()))), Box::new(bits64(i, 8)));
        solver.assert(Or(Box::new(fact), Box::new(eq(x, 1))));
    }
    let prefix = PathConditions::new(&solver).unwrap();
    let anchor = solver.translate_exp(&Var(x));
    let candidate = Ast::mk_bv_u64(&ctx, 8, 2);
    PROJECT_SUBSTITUTIONS.set(0);
    let old = prefix.assertions().any(|exp| {
        let original = solver.translate_projection_assertion(exp);
        let mut residual = original.substitute(&anchor, &candidate).unwrap();
        original.z3_ast != residual.z3_ast && residual.reference_structural_bool() == Some(false)
    });
    assert_eq!(PROJECT_SUBSTITUTIONS.get(), 32);
    PROJECT_SUBSTITUTIONS.set(0);
    assert_eq!(prefix.excludes_branch_candidate(&solver, &prefix.branch_anchor(&solver, &anchor), &candidate), old);
    assert_eq!(PROJECT_SUBSTITUTIONS.get(), 0, "共享相邻断言的整式代入次数");
}

#[test]
fn joint_sparse_rebuild_preserves_simultaneous_pairs_and_binders() {
    let ctx = Context::new(native_config());
    let solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let mut solver = solver;
    let [x, y, z, local] = std::array::from_fn(|_| {
        let sym = solver.declare_bitvector(8, info);
        solver.translate_exp(&Var(sym))
    });
    let shared = (0..48).fold(x.clone(), |term, _| term.mk_bvadd(&term).mk_bvadd(&z));
    let quantified = forall_eq(&y, &local);
    let roots: Vec<_> = (0..24)
        .map(|i| {
            let k = Ast::mk_bv_u64(&ctx, 8, i);
            shared.mk_eq(&k).mk_and(&quantified.mk_or(&shared.mk_eq(&z)))
        })
        .collect();
    let pairs = [(x.z3_ast, y.z3_ast), (y.z3_ast, z.z3_ast)];
    assert!(matches!(
        unsafe { projection::ast_children(ctx.z3_ctx, quantified.z3_ast) },
        projection::AstChildren::Opaque
    ));
    assert_eq!(projection::may_contain_anchor(&quantified, &z), Some(true));
    let rewrites = rewrites::Rewrites::new(&ctx);
    PROJECT_SUBSTITUTIONS.set(0);
    let mut deps = rewrites::InputDependencies::new(pairs.iter().map(|&(from, _)| from).enumerate());
    let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
    let actual: Vec<_> =
        roots.iter().map(|root| rewrites.narrow(&pairs, root, &mut deps, &mut subgraphs).unwrap()).collect();
    let calls = PROJECT_SUBSTITUTIONS.get();
    PROJECT_SUBSTITUTIONS.set(0);
    for (root, (unchanged, truth, actual)) in roots.iter().zip(actual) {
        let (old_unchanged, old_truth, expected) = reference_narrow(root, &pairs);
        assert_eq!((unchanged, truth, actual.z3_ast), (old_unchanged, old_truth, expected.z3_ast));
    }
    assert_eq!(PROJECT_SUBSTITUTIONS.get(), 24);
    assert_eq!(calls, 1, "联合稀疏重写的原生代入次数");
    // 整场控制启用时也必须尊重同时代入、共享节点及量词绑定。
    let from = [x.z3_ast, y.z3_ast];
    let to = [y.z3_ast, z.z3_ast];
    for root in &roots {
        let expected = root.substitute_many(&from, &to).unwrap();
        let _scope = crate::executor::program_control::CheckScope::enter(true);
        assert_eq!(root.substitute_many(&from, &to).unwrap().z3_ast, expected.z3_ast);
    }
}

#[test]
fn input_dependencies_include_float_literal_children() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(23, SourceLoc::unknown());
    let input = solver.translate_exp(&Var(symbol));
    let sign = Ast::mk_bv_u64(&ctx, 1, 0);
    let exponent = Ast::mk_bv_u64(&ctx, 8, 127);
    let fraction = Ast::mk_bv_u64(&ctx, 23, 1);
    let z3 = ctx.z3_ctx;
    let float = |fraction: &Ast<'_>| unsafe {
        let z3_ast = Z3_mk_fpa_fp(z3, sign.z3_ast, exponent.z3_ast, fraction.z3_ast);
        Z3_inc_ref(z3, z3_ast);
        Ast { ctx: &ctx, z3_ast }
    };
    let literal = float(&fraction);
    let application = float(&input);
    unsafe {
        assert!(matches!(projection::ast_children(z3, literal.z3_ast), projection::AstChildren::Application(_, 3)));
        assert!(matches!(projection::ast_children(z3, application.z3_ast), projection::AstChildren::Application(_, 3)));
    }
    let mut dependencies = rewrites::InputDependencies::new([(0, fraction.z3_ast), (1, input.z3_ast)].into_iter());
    assert_eq!(dependencies.mask(fraction.z3_ast, z3), Some(1));
    assert_eq!(dependencies.mask(literal.z3_ast, z3), Some(1));
    assert_eq!(dependencies.mask(application.z3_ast, z3), Some(2));
}

#[test]
fn joint_substitution_replaces_a_float_literal_fraction() {
    let ctx = Context::new(native_config());
    let z3 = ctx.z3_ctx;
    let sign = Ast::mk_bv_u64(&ctx, 1, 0);
    let exponent = Ast::mk_bv_u64(&ctx, 8, 127);
    let fraction = Ast::mk_bv_u64(&ctx, 23, 1);
    let replacement = Ast::mk_bv_u64(&ctx, 23, 2);
    let float = |fraction: &Ast<'_>| unsafe {
        let z3_ast = Z3_mk_fpa_fp(z3, sign.z3_ast, exponent.z3_ast, fraction.z3_ast);
        Z3_inc_ref(z3, z3_ast);
        Ast { ctx: &ctx, z3_ast }
    };
    let root = float(&fraction).mk_eq(&float(&replacement));
    assert_eq!(root.clone().reference_structural_bool(), Some(false));

    let mut reference = unsafe {
        let z3_ast = Z3_substitute(z3, root.z3_ast, 1, &fraction.z3_ast, &replacement.z3_ast);
        Z3_inc_ref(z3, z3_ast);
        Ast { ctx: &ctx, z3_ast }
    };
    assert_eq!(reference.reference_structural_bool(), Some(true));

    let mut dependencies = rewrites::InputDependencies::new([(0, fraction.z3_ast)].into_iter());
    let pairs = [(fraction.z3_ast, replacement.z3_ast)];
    let mut rewrites = rewrites::SubgraphRewrites::new(&ctx);
    let (mut actual, _) = rewrites.substitute(&root, &pairs, &mut dependencies, false).unwrap();
    assert_eq!(actual.reference_structural_bool(), reference.get_bool_value());
}

#[test]
fn joint_substitution_reads_shared_nodes_once_at_both_arities() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let z3 = ctx.z3_ctx;
    let mut boolean = || {
        let symbol = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.translate_exp(&Var(symbol))
    };
    let x = boolean();
    let y = boolean();
    let shared = x.mk_or(&y);
    let others: Vec<_> = (0..9).map(|_| shared.mk_or(&boolean())).collect();
    let roots = [8, 9].map(|arity| {
        let args: Vec<_> = others[..arity].iter().map(|term| term.z3_ast).collect();
        unsafe {
            let z3_ast = Z3_mk_and(z3, arity as u32, args.as_ptr());
            Z3_inc_ref(z3, z3_ast);
            Ast { ctx: &ctx, z3_ast }
        }
    });
    let mut dependencies = rewrites::InputDependencies::new([(0, x.z3_ast), (1, y.z3_ast)].into_iter());
    let mut rewrites = rewrites::SubgraphRewrites::new(&ctx);
    let yes = Ast::mk_bool(&ctx, true);
    let no = Ast::mk_bool(&ctx, false);

    for (root, choices, mask_reads) in
        [(&roots[0], [&yes, &no], 20), (&roots[1], [&no, &yes], 3), (&roots[1], [&no, &yes], 0)]
    {
        let pairs = [(x.z3_ast, choices[0].z3_ast), (y.z3_ast, choices[1].z3_ast)];
        // 保活重建前的根，同时预热本证明共用的输入掩码。
        let before = projection::AST_CHILDREN_VISITS.get();
        assert_eq!(dependencies.mask(root.z3_ast, z3), Some(3));
        assert_eq!(projection::AST_CHILDREN_VISITS.get() - before, mask_reads);
        let before = projection::AST_CHILDREN_VISITS.get();
        let (actual, truth) = rewrites.substitute(root, &pairs, &mut dependencies, false).unwrap();
        let reads = projection::AST_CHILDREN_VISITS.get() - before;
        let expected = root.substitute_many(&[x.z3_ast, y.z3_ast], &[choices[0].z3_ast, choices[1].z3_ast]).unwrap();
        assert_eq!(truth, None);
        let difference = actual.mk_eq(&expected).mk_not();
        assert_eq!(unsafe { Z3_solver_check_assumptions(z3, solver.z3_solver, 1, &difference.z3_ast) }, Z3_L_FALSE);
        assert_eq!(reads, 0, "代入应复用依赖遍历记录的子项");
    }
}

#[test]
fn joint_substitution_stops_dependencies_at_a_shared_compound_anchor() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let [x, y] = std::array::from_fn(|_| {
        let symbol = solver.declare_bitvector(8, info);
        solver.translate_exp(&Var(symbol))
    });
    let shared = (0..128).fold(x.clone(), |term, _| term.mk_bvadd(&y));
    let root = shared.mk_eq(&y);
    let z3 = ctx.z3_ctx;
    let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);

    for (concrete_value, expected_rebuilds) in [(1, 1), (2, 1), (1, 0)] {
        let value = Ast::mk_bv_u64(&ctx, 8, concrete_value);
        let pairs = [(shared.z3_ast, value.z3_ast)];
        let mut dependencies = rewrites::InputDependencies::new([(0, shared.z3_ast)].into_iter());
        projection::AST_CHILDREN_VISITS.set(0);
        PROJECT_SUBSTITUTIONS.set(0);
        SUBGRAPH_REBUILDS.set(0);
        assert_eq!(dependencies.mask(root.z3_ast, z3), Some(1));
        let mask_reads = projection::AST_CHILDREN_VISITS.get();
        assert_eq!(dependencies.cached_mask_count(), 3, "只为根、锚点和根外侧的叶子构建掩码");
        let (actual, _) = subgraphs.substitute(&root, &pairs, &mut dependencies, false).unwrap();
        assert_eq!(dependencies.cached_mask_count(), 3, "重写复用已构建的掩码");
        assert_eq!(actual.z3_ast, value.mk_eq(&y).z3_ast);
        let rebuilds = SUBGRAPH_REBUILDS.get();
        assert_eq!(PROJECT_SUBSTITUTIONS.get(), 0, "稀疏改写不做原生整式代入");
        let expected = root.substitute(&shared, &value).unwrap();
        assert_eq!(PROJECT_SUBSTITUTIONS.get(), 1);
        unsafe {
            let checker = Z3_mk_solver(z3);
            Z3_solver_inc_ref(z3, checker);
            Z3_solver_assert(z3, checker, actual.mk_eq(&expected).mk_not().z3_ast);
            let result = Z3_solver_check(z3, checker);
            Z3_solver_dec_ref(z3, checker);
            assert_eq!(result, Z3_L_FALSE);
        }
        assert_eq!(mask_reads, 2, "只读取根和根外侧的叶子");
        assert_eq!(rebuilds, expected_rebuilds);
    }
}

#[test]
fn joint_substitution_keeps_descendants_of_optional_anchors() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let [x, y] = std::array::from_fn(|_| {
        let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
        solver.translate_exp(&Var(symbol))
    });
    let parent = x.mk_bvadd(&y);
    let root = parent.mk_eq(&y);
    let one = Ast::mk_bv_u64(&ctx, 8, 1);
    let two = Ast::mk_bv_u64(&ctx, 8, 2);
    let both = [(x.z3_ast, one.z3_ast), (parent.z3_ast, two.z3_ast)];
    let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);

    let mut required = rewrites::InputDependencies::with_required(
        [(0, x.z3_ast, true), (1, parent.z3_ast, true)].into_iter(),
        rewrites::RootLifetime::MayDropBeforeCache,
    );
    assert_eq!(required.mask(root.z3_ast, ctx.z3_ctx), Some(2));
    let (actual, _) = subgraphs.substitute(&root, &both, &mut required, false).unwrap();
    assert_eq!(actual.z3_ast, two.mk_eq(&y).z3_ast);

    let mut optional = rewrites::InputDependencies::with_required(
        [(0, x.z3_ast, true), (1, parent.z3_ast, false)].into_iter(),
        rewrites::RootLifetime::MayDropBeforeCache,
    );
    assert_eq!(optional.mask(root.z3_ast, ctx.z3_ctx), Some(3));
    let (actual, _) = subgraphs.substitute(&root, &both[..1], &mut optional, false).unwrap();
    assert_eq!(actual.z3_ast, root.substitute(&x, &one).unwrap().z3_ast);
}

#[test]
fn exact_boolean_simplification_reuses_input_not_assumed_output() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let ast = solver.translate_exp(&eq(x, 1)).mk_not().mk_not();
    AST_SIMPLIFY_CALLS.set(0);
    let mut expected = ast.clone();
    let truth = expected.reference_structural_bool();
    for _ in 0..8 {
        let mut next = ast.clone();
        assert_eq!(next.reference_structural_bool(), truth);
        assert_eq!(next.z3_ast, expected.z3_ast);
    }
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 9);
    AST_SIMPLIFY_CALLS.set(0);
    for _ in 0..9 {
        let mut next = ast.clone();
        assert_eq!(next.structural_bool(), truth);
        assert_eq!(next.z3_ast, expected.z3_ast);
    }
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 1);
}

#[test]
fn ordinary_prefix_survives_guards_and_rechecks_replaced_suffix() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let g = solver.declare_const(Ty::Bool, info);
    for n in 0..32 {
        solver.assert(Or(Box::new(eq(x, n)), Box::new(allowed(x))));
    }
    let check = |solver: &Solver<'_, B64>| {
        let prefix = PathConditions::new(solver).unwrap();
        let anchor = solver.translate_exp(&Var(x));
        let value = Ast::mk_bv_u64(&ctx, 8, 1);
        prefix.excludes_branch_candidate(solver, &prefix.branch_anchor(solver, &anchor), &value)
    };
    assert!(!check(&solver));
    PROJECT_TRANSLATIONS.set(0);
    STRUCTURAL_BOOLS.set(0);
    let inner = solver.start_transaction_with_guard(Some(Var(g)));
    assert!(!check(&solver));
    assert_eq!(PROJECT_TRANSLATIONS.get(), 0, "独立的新增守卫无需翻译");
    assert_eq!(STRUCTURAL_BOOLS.get(), 0, "守卫切换不重新检查普通断言");
    let prefix = PathConditions::new(&solver).unwrap();
    let anchor = solver.translate_exp(&Var(x));
    let value = Ast::mk_bv_u64(&ctx, 8, 1);
    PROJECT_SUBSTITUTIONS.set(0);
    assert!(!prefix.ordinary_suffix(0).any(|exp| {
        let (unchanged, truth, _) = reference_narrow(&solver.translate_exp(exp), &[(anchor.z3_ast, value.z3_ast)]);
        !unchanged && truth == Some(false)
    }));
    assert_eq!(PROJECT_SUBSTITUTIONS.get(), 32);
    solver.assert(Not(Box::new(eq(x, 1))));
    assert!(check(&solver));
    solver.rollback_transaction(inner);
    let inner = solver.start_transaction_with_guard(Some(Var(g)));
    solver.assert(Not(Box::new(eq(x, 2))));
    assert!(!check(&solver), "撤回后缀后必须允许候选复活");
    solver.rollback_transaction(inner);
}

#[test]
fn after_narrow_does_not_simplify_decided_truth_again() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    solver.assert(allowed(x));
    solver.assert(allowed(y));
    solver.assert(Not(Box::new(Eq(Box::new(Var(x)), Box::new(Var(y))))));
    let sum = solver.define_const(Bvadd(Box::new(Var(x)), Box::new(Var(y))), info);
    AFTER_NARROW.set(0);
    assert_eq!(solver.finite_domain(sum), FiniteDomain::Known(vec![bits64(3, 8)]));
    assert_eq!(AFTER_NARROW.get(), 0);
}

#[test]
fn independent_branch_predicate_omits_noop_substitution_but_keeps_empty_domain() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let b = solver.declare_const(Ty::Bool, info);
    solver.assert(allowed(x));
    let p = solver.define_const(Or(Box::new(And(Box::new(eq(x, 1)), Box::new(Bool(false)))), Box::new(Var(b))), info);
    let predicate = solver.translate_exp(&Var(p));
    let anchor = solver.translate_exp(&Var(x));
    let value = Ast::mk_bv_u64(&ctx, 8, 1);
    PROJECT_SUBSTITUTIONS.set(0);
    let (unchanged, truth, _) = reference_narrow(&predicate, &[(anchor.z3_ast, value.z3_ast)]);
    assert!(unchanged);
    assert_eq!(truth, None);
    assert_eq!(PROJECT_SUBSTITUTIONS.get(), 1);

    PROJECT_SUBSTITUTIONS.set(0);
    assert_eq!(solver.finite_domain_bool(&Var(p)), truth);
    assert_eq!(PROJECT_SUBSTITUTIONS.get(), 0);
    solver.assert(Not(Box::new(eq(x, 1))));
    solver.assert(Not(Box::new(eq(x, 2))));
    assert_eq!(solver.finite_domain_bool(&Var(p)), Some(false));
    assert_eq!(solver.finite_domain_bool(&Not(Box::new(Var(p)))), Some(false));
}

#[test]
fn randomized_joint_rewrites_match_native_substitution_and_simplification() {
    let original_ctx = Context::new(native_config());
    let candidate_ctx = Context::new(native_config());
    let candidate_rewrites = rewrites::Rewrites::new(&candidate_ctx);
    let mut original_solver = Solver::<B64>::new(&original_ctx);
    let mut candidate_solver = Solver::<B64>::new(&candidate_ctx);
    let info = SourceLoc::unknown();
    let symbols: [Sym; 4] = std::array::from_fn(|_| {
        let sym = original_solver.declare_bitvector(8, info);
        assert_eq!(sym, candidate_solver.declare_bitvector(8, info));
        sym
    });
    let [x, y, z, independent] = symbols.map(Var);
    let add = |a, b| Bvadd(Box::new(a), Box::new(b));
    let parent = add(x.clone(), y.clone());
    let diamond = add(parent.clone(), parent.clone());
    let unrelated = (0..24).fold(independent, |term, i| add(term, bits64(i * 11, 8)));
    let mut rng = 0xf010_9c21_u32;
    for _ in 0..768 {
        rng ^= rng << 13;
        rng ^= rng >> 17;
        rng ^= rng << 5;
        let number = bits64(u64::from(rng & 255), 8);
        let equality = Eq(Box::new(add(diamond.clone(), unrelated.clone())), Box::new(number.clone()));
        let another = Eq(Box::new(add(x.clone(), z.clone())), Box::new(number.clone()));
        let exp = match (rng >> 8) & 3 {
            0 => equality,
            1 => And(Box::new(equality), Box::new(another)),
            2 => Or(Box::new(equality), Box::new(another)),
            _ => Not(Box::new(equality)),
        };
        let parent_replacement = if (rng >> 10) & 1 == 0 { &parent } else { &number };
        let mut replacements = [(&parent, parent_replacement), (&x, &y), (&y, &z), (&x, &z)];
        replacements.rotate_left(((rng >> 11) & 3) as usize);
        let (old_unchanged, old_truth, old) = compare_joint(&original_solver, None, &exp, &replacements);
        let (unchanged, truth, actual) =
            compare_joint(&candidate_solver, Some(&candidate_rewrites), &exp, &replacements);
        assert_eq!((unchanged, truth), (old_unchanged, old_truth));
        // 独立 Context 的 AST ID 复用顺序可能使 Z3 重排交换律操作数。
        // 优先检查结构；出现重排时在新的求解器中认证两份残余等价。
        unsafe {
            let z3 = candidate_ctx.z3_ctx;
            let expected = Z3_translate(original_ctx.z3_ctx, old.z3_ast, z3);
            Z3_inc_ref(z3, expected);
            let expected = Ast { ctx: &candidate_ctx, z3_ast: expected };
            if expected.z3_ast != actual.z3_ast {
                let check = Z3_mk_solver(z3);
                Z3_solver_inc_ref(z3, check);
                Z3_solver_assert(z3, check, expected.mk_eq(&actual).mk_not().z3_ast);
                let result = Z3_solver_check(z3, check);
                Z3_solver_dec_ref(z3, check);
                assert_eq!(result, Z3_L_FALSE, "随机断言残余不等价");
            }
        }
    }
}

fn compare_joint<'ctx>(
    solver: &Solver<'ctx, B64>,
    rewrites: Option<&rewrites::Rewrites<'ctx>>,
    exp: &Exp<Sym>,
    replacements: &[(&Exp<Sym>, &Exp<Sym>)],
) -> (bool, Option<bool>, Ast<'ctx>) {
    let original = solver.translate_exp(exp);
    let replacements: Vec<_> =
        replacements.iter().map(|(a, b)| (solver.translate_exp(a), solver.translate_exp(b))).collect();
    let pairs: Vec<_> = replacements.iter().map(|(a, b)| (a.z3_ast, b.z3_ast)).collect();
    if let Some(rewrites) = rewrites {
        let mut deps = rewrites::InputDependencies::new(pairs.iter().map(|&(source, _)| source).enumerate());
        rewrites.narrow(&pairs, &original, &mut deps, &mut rewrites::SubgraphRewrites::new(solver.ctx)).unwrap()
    } else {
        reference_narrow(&original, &pairs)
    }
}

#[test]
fn finite_bits_reads_wide_numeral_without_native_simplification() {
    let ctx = Context::new(native_config());
    let bits: Vec<_> = (0..257).map(|i| i % 17 == 0).collect();
    let mut literal = Ast::mk_bv(&ctx, 257, &bits);
    AST_SIMPLIFY_CALLS.set(0);
    assert_eq!(literal.finite_bits(), Some(Bits(bits)));
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 0);
}

#[test]
fn structurally_known_boolean_literal_needs_no_native_rewrite() {
    let ctx = Context::new(native_config());
    AST_SIMPLIFY_CALLS.set(0);
    for truth in [false, true] {
        let mut value = Ast::mk_bool(&ctx, truth);
        let original = value.z3_ast;
        assert_eq!(value.structural_bool(), Some(truth));
        assert_eq!(value.z3_ast, original);
    }
    assert_eq!(AST_SIMPLIFY_CALLS.get(), 0);
}

#[test]
fn unknown_narrowed_residual_keeps_the_second_rewrite() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let y = solver.declare_bitvector(8, SourceLoc::unknown());
    let a = solver.translate_exp(&Var(x));
    let b = solver.translate_exp(&Var(y));
    let n = |n| Ast::mk_bv_u64(&ctx, 8, n);
    let one = a.mk_bvadd(&n(1)).mk_bvsub(&n(2).mk_bvshl(&b));
    let original = a.mk_bvnot().mk_bvnot().mk_eq(&one).mk_not();
    let rewrites = rewrites::Rewrites::new(&ctx);
    let (truth, once) = rewrites.simplified(original);
    assert_eq!(truth, None);
    assert!(!projection::is_literal_shape(&once));
    let expected = n(1).mk_eq(&n(2).mk_bvshl(&b)).mk_not();
    super::super::rewrite_tests::equivalent(&ctx, &expected, &once);
    AFTER_NARROW.set(0);
    let (result, twice) = rewrites.after_narrow(None, once.clone());
    assert_eq!(result, None);
    assert!(!projection::is_literal_shape(&twice));
    assert_ne!(once.z3_ast, twice.z3_ast);
    super::super::rewrite_tests::equivalent(&ctx, &expected, &twice);
    assert_eq!(AFTER_NARROW.get(), 1);
}

#[test]
fn joint_batches_preserve_staged_rewrites_and_replacement_keys() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let [anchor, a, b] = std::array::from_fn(|_| {
        let sym = solver.declare_bitvector(8, SourceLoc::unknown());
        solver.translate_exp(&Var(sym))
    });
    let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let flag = solver.translate_exp(&Var(flag));
    let n = |value| Ast::mk_bv_u64(&ctx, 8, value);
    let make_residual = |shift| {
        let lhs = a.mk_bvnot().mk_bvnot();
        let rhs = a.mk_bvadd(&anchor).mk_bvsub(&n(shift).mk_bvshl(&b));
        lhs.mk_eq(&rhs).mk_not()
    };
    let roots = [make_residual(2), make_residual(4), anchor.mk_eq(&n(1)), flag.clone()];
    let roots = roots.iter().collect::<Vec<_>>();
    let mut rewrites = rewrites::Rewrites::new(&ctx);
    let mut dependencies = rewrites::InputDependencies::new([(0, anchor.z3_ast)].into_iter());
    let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
    assert_eq!(rewrites.simplified(roots[3].clone()).0, None);
    for (concrete, new_inputs) in [(1, true), (1, false), (2, true), (1, false)] {
        let value = n(concrete);
        let pairs = [(anchor.z3_ast, value.z3_ast)];
        for repeat in [false, true] {
            AST_SIMPLIFY_CALLS.set(0);
            let actual = rewrites.narrow_batch(&pairs, &roots, &mut dependencies, &mut subgraphs).unwrap();
            assert_eq!(AST_SIMPLIFY_CALLS.get(), usize::from(!repeat && new_inputs));
            assert_eq!(
                actual.iter().map(|(unchanged, truth, _)| (*unchanged, *truth)).collect::<Vec<_>>(),
                [(false, None), (false, None), (false, Some(concrete == 1)), (true, None),]
            );
            let mut twice: Vec<_> = actual.iter().map(|(_, truth, fact)| (*truth, fact.clone())).collect();
            let before = AST_SIMPLIFY_CALLS.get();
            rewrites.after_narrow_batch(&mut twice).unwrap();
            assert_eq!(AST_SIMPLIFY_CALLS.get() - before, usize::from(!repeat && new_inputs));
            let eq_shift = |shift| value.mk_eq(&n(shift).mk_bvshl(&b)).mk_not();
            let constant = concrete == 1;
            let expected = [
                (None, false, eq_shift(2)),
                (None, false, eq_shift(4)),
                (Some(constant), true, Ast::mk_bool(&ctx, constant)),
                (None, true, flag.clone()),
            ];
            for (((_, truth, once), (final_truth, final_fact)), (expected_truth, literal, expected_fact)) in
                actual.into_iter().zip(twice).zip(expected)
            {
                assert_eq!((truth, projection::is_literal_shape(&once)), (expected_truth, literal));
                assert_eq!((final_truth, projection::is_literal_shape(&final_fact)), (expected_truth, literal));
                super::super::rewrite_tests::equivalent(&ctx, &expected_fact, &once);
                super::super::rewrite_tests::equivalent(&ctx, &expected_fact, &final_fact);
            }
        }
        rewrites.advance();
    }
}

#[test]
fn joint_batches_preserve_literal_certification_after_rollback() {
    for reference in [false, true] {
        let ctx = Context::new(native_config());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_bitvector(8, info);
        let flag = solver.declare_const(Ty::Bool, info);
        solver.assert(allowed(x));
        solver.assert(Or(Box::new(eq(x, 1)), Box::new(Var(flag))));
        solver.assert(Or(Box::new(eq(x, 1)), Box::new(Not(Box::new(Var(flag))))));
        let collect = |solver: &Solver<'_, B64>| {
            let prefix = PathConditions::new(solver).unwrap();
            let mut values = Vec::new();
            let accept = |mut value: Ast<'_>, certified| {
                values.push((value.finite_bits().unwrap(), certified));
                true
            };
            if reference {
                solver.reference_combined_values(&prefix, &Var(x), accept).unwrap();
            } else {
                solver.combined_values(&prefix, &Var(x), accept).unwrap();
            }
            values
        };
        solver.with_deferred_region_queries(|solver| {
            let expected = vec![(bits64(1, 8), true)];
            assert_eq!(collect(solver), expected);
            let arm = solver.start_transaction_with_guard(Some(eq(x, 2)));
            assert_eq!(collect(solver), vec![]);
            solver.rollback_transaction(arm);
            assert_eq!(collect(solver), expected);
            let y = solver.declare_bitvector(8, info);
            let z = solver.declare_bitvector(8, info);
            let sum = Bvadd(Box::new(Var(x)), Box::new(Var(y)));
            solver.assert(Eq(Box::new(sum), Box::new(Var(z))));
            assert_eq!(collect(solver), vec![(bits64(1, 8), false)]);
        });
    }
}

#[test]
fn symbolic_boolean_absorbers_and_reflexive_equality_keep_literal_structure() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let atom = solver.translate_exp(&eq(x, 1));
    let false_ast = Ast::mk_bool(&ctx, false);
    let true_ast = Ast::mk_bool(&ctx, true);
    let examples = [
        (atom.mk_and(&false_ast), false),
        (true_ast.mk_or(&atom), true),
        (atom.mk_eq(&atom), true),
        (false_ast.mk_not(), true),
    ];
    for (original, expected) in examples {
        let mut native = original.clone();
        native.simplify_native();
        let mut candidate = original;
        AST_SIMPLIFY_CALLS.set(0);
        assert_eq!(candidate.structural_bool(), Some(expected));
        assert_eq!(candidate.z3_ast, native.z3_ast);
        assert_eq!(AST_SIMPLIFY_CALLS.get(), 0);
    }
}

#[test]
fn program_timeout_discards_inflight_rewrite() {
    // 整场时钟和信号处理器属于进程，避免影响同一测试进程中的并行探索。
    const NAME: &str = "smt::finite_domain::incremental_rewrite_tests::program_timeout_discards_inflight_rewrite";
    if std::env::var_os("ISLA_TEST_SIMPLIFY_CHILD").is_none() {
        for tactic in ["default", "qfaufbv", "substitute", "batch", "residual-batch", "residual-single"] {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", NAME, "--nocapture"])
                .env("ISLA_TEST_SIMPLIFY_CHILD", tactic)
                .output()
                .unwrap();
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            eprint!("{}", String::from_utf8_lossy(&output.stderr));
        }
        return;
    }
    use crate::executor::program_control::{CheckScope, ProgramControl};
    use std::time::{Duration, Instant};
    let tactic = std::env::var("ISLA_TEST_SIMPLIFY_CHILD").unwrap();
    configure_tastic(if tactic == "default" { Tactic::Default } else { Tactic::Qfaufbv });
    let ctx = Context::new(Config::new());
    if tactic == "residual-single" {
        let _control = ProgramControl::install();
        let scope = CheckScope::enter(true);
        let three = Ast::mk_bv_u64(&ctx, 8, 3);
        let two = Ast::mk_bv_u64(&ctx, 8, 2);
        let one = Ast::mk_bv_u64(&ctx, 8, 1);
        let roots = [two.mk_bvadd(&one).mk_eq(&three), Ast::mk_bool(&ctx, false)];
        batch::BEFORE_RESIDUAL_CACHE_WRITE.set(Some(|| {
            assert_eq!(AST_SIMPLIFY_CALLS.get(), 1);
            assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
        }));
        AST_SIMPLIFY_CALLS.set(0);
        assert!(batch::simplify_bools(&roots).is_none());
        assert_eq!(crate::executor::program_control::reason(), Some("SIGTERM"));
        assert!(roots.iter().all(|root| root.cached_structural_bool().is_none()));
        drop(scope);
        let result = batch::simplify_bools(&roots).unwrap();
        assert_eq!(result.iter().map(|(truth, _)| *truth).collect::<Vec<_>>(), [Some(true), Some(false)]);
        assert_eq!(AST_SIMPLIFY_CALLS.get(), 2);
        return;
    }
    let one = Ast::mk_bv_u64(&ctx, 64, 1);
    let mut term = one.clone();
    for _ in 0..250_000 {
        term = term.mk_bvadd(&one);
    }
    let original = term.z3_ast;
    let zero = Ast::mk_bv_u64(&ctx, 64, 0);
    let roots = [term.mk_eq(&Ast::mk_bv_u64(&ctx, 64, 250_001)), term.mk_eq(&zero)];
    let mut control = ProgramControl::install();
    let scope = CheckScope::enter(true);
    let started = Instant::now();
    control.set_timeout(started, Duration::from_millis(5));
    if tactic == "substitute" {
        assert!(term.substitute(&one, &zero).is_none());
    } else if tactic == "batch" {
        assert!(batch::assigned_bools(&[&roots[0], &roots[1]]).is_none());
    } else if tactic == "residual-batch" {
        assert!(batch::simplify_bools(&roots).is_none());
        // 停止后检查缓存内容时关闭程序停止检查，保留本次 Context。
        drop(scope);
        AST_SIMPLIFY_CALLS.set(0);
        let result = batch::simplify_bools(&roots).unwrap();
        assert_eq!(result.iter().map(|(truth, _)| *truth).collect::<Vec<_>>(), [Some(true), Some(false)]);
        assert_eq!(AST_SIMPLIFY_CALLS.get(), 1, "中断的批次不得留下精确输入缓存");
    } else {
        assert!(!term.simplify_native());
    }
    eprintln!("{tactic}: rewrite {:?}, deadline 5ms", started.elapsed());
    assert_eq!(term.z3_ast, original, "到限的化简不得替换输入");
    assert_eq!(
        crate::executor::program_control::reason(),
        Some("program-timeout"),
        "{tactic} 中断进行中重写的停止原因"
    );
}

#[test]
fn repeated_definition_projection_keeps_candidate_inputs_separate() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let target = solver.define_const(Ite(Box::new(eq(x, 1)), Box::new(bits64(9, 8)), Box::new(Var(y))), info);
    let prefix = PathConditions::new(&solver).unwrap();
    for n in [1, 2, 1, 0] {
        let expected = (n == 1).then(|| bits64(9, 8));
        for repeat in [false, true] {
            let mut projected = HashMap::from([(x, Some(bits64(n, 8)))]);
            AST_SIMPLIFY_CALLS.set(0);
            assert_eq!(solver.project_finite_definition(target, &prefix, &mut projected), expected);
            if repeat {
                assert_eq!(AST_SIMPLIFY_CALLS.get(), 0, "同一定义和候选的二次投影应复用结果");
            }
        }
    }
}

#[test]
fn narrow_folds_decided_disjunct_among_symbolic_operands() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let original = solver.translate_exp(&Or(Box::new(eq(y, 7)), Box::new(Not(Box::new(eq(x, 9))))));
    let anchor = solver.translate_exp(&Var(x));
    let rewrites = rewrites::Rewrites::new(&ctx);
    for n in [1, 9] {
        let candidate = Ast::mk_bv_u64(&ctx, 8, n);
        let pairs = [(anchor.z3_ast, candidate.z3_ast)];
        let mut deps = rewrites::InputDependencies::new([(0, anchor.z3_ast)].into_iter());
        let (unchanged, truth, residual) = reference_narrow(&original, &pairs);
        AST_SIMPLIFY_CALLS.set(0);
        let (new_unchanged, new_truth, new_residual) =
            rewrites.narrow(&pairs, &original, &mut deps, &mut rewrites::SubgraphRewrites::new(&ctx)).unwrap();
        assert_eq!((new_unchanged, new_truth, new_residual.z3_ast), (unchanged, truth, residual.z3_ast));
        if n == 1 {
            assert_eq!(AST_SIMPLIFY_CALLS.get(), 0, "代入后已成立的析取应直接得到真");
        }
    }
}

#[test]
fn narrow_reuses_decided_boolean_subgraphs_below_nested_guards() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let open = solver.declare_bitvector(8, SourceLoc::unknown());
    let free = solver.translate_exp(&Var(open));
    let anchor = solver.translate_exp(&Var(x));
    let value = Ast::mk_bv_u64(&ctx, 8, 7);
    let shared = (0..16).fold(anchor.mk_eq(&value), |inner, i| inner.mk_or(&free.mk_eq(&Ast::mk_bv_u64(&ctx, 8, i))));
    let rewrites = rewrites::Rewrites::new(&ctx);
    let pairs = [(anchor.z3_ast, value.z3_ast)];
    let mut deps = rewrites::InputDependencies::new([(0, anchor.z3_ast)].into_iter());
    for i in 0..16 {
        let guard = shared.mk_or(&free.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 32 + i)));
        let (unchanged, truth, expected) = reference_narrow(&guard, &pairs);
        AST_SIMPLIFY_CALLS.set(0);
        let (same, actual, residual) =
            rewrites.narrow(&pairs, &guard, &mut deps, &mut rewrites::SubgraphRewrites::new(&ctx)).unwrap();
        assert_eq!((same, actual, residual.z3_ast), (unchanged, truth, expected.z3_ast));
        assert_eq!(AST_SIMPLIFY_CALLS.get(), 0, "同组断言应共享子式的真值");
    }
}

#[test]
fn narrow_reuses_unaffected_residual_and_folds_nested_boolean_truth() {
    for no_smt in [false, true] {
        let mut config = native_config();
        config.solver_options.no_smt = no_smt;
        let ctx = Context::new(config);
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_bitvector(8, SourceLoc::unknown());
        let y = solver.declare_bitvector(8, SourceLoc::unknown());
        let anchor = solver.translate_exp(&Var(x));
        let independent = solver.translate_exp(&eq(y, 7)).mk_not();
        let nine = Ast::mk_bv_u64(&ctx, 8, 9);
        let nested = independent.mk_or(&anchor.mk_eq(&nine)).mk_not();
        let rewrites = rewrites::Rewrites::new(&ctx);
        let mut deps = rewrites::InputDependencies::new([(0, anchor.z3_ast)].into_iter());
        let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
        let mut cases = Vec::new();

        AST_SIMPLIFY_CALLS.set(0);
        SUBGRAPH_SUBSTITUTIONS.set(0);
        for n in 0..16 {
            let value = Ast::mk_bv_u64(&ctx, 8, n);
            let (unchanged, truth, residual) =
                rewrites.narrow(&[(anchor.z3_ast, value.z3_ast)], &independent, &mut deps, &mut subgraphs).unwrap();
            assert_eq!((unchanged, truth), (true, None));
            cases.push((independent.clone(), residual));
        }
        let pairs = [(anchor.z3_ast, nine.z3_ast)];
        let (unchanged, truth, residual) = rewrites.narrow(&pairs, &nested, &mut deps, &mut subgraphs).unwrap();
        assert_eq!((unchanged, truth, residual.get_bool_value()), (false, Some(false), Some(false)));
        assert_eq!((AST_SIMPLIFY_CALLS.get(), SUBGRAPH_SUBSTITUTIONS.get()), (1, 1));
        cases.push((nested.substitute(&anchor, &nine).unwrap(), residual));

        // 将残余移入独立的 Z3 求解器，反证所有自由输入上的差异。
        unsafe {
            let z3 = ctx.z3_ctx;
            let check = Z3_mk_solver(z3);
            Z3_solver_inc_ref(z3, check);
            for (expected, actual) in cases {
                Z3_solver_push(z3, check);
                Z3_solver_assert(z3, check, expected.mk_eq(&actual).mk_not().z3_ast);
                assert_eq!(Z3_solver_check(z3, check), Z3_L_FALSE);
                Z3_solver_pop(z3, check, 1);
            }
            Z3_solver_dec_ref(z3, check);
        }
    }
}

#[test]
fn definition_projection_across_queries_retains_alternating_assignments() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let target = solver.define_const(Ite(Box::new(eq(x, 1)), Box::new(bits64(9, 8)), Box::new(Var(y))), info);
    for round in 0..2 {
        for n in [1, 2] {
            let prefix = PathConditions::new(&solver).unwrap();
            let mut assigned = HashMap::from([(x, Some(bits64(n, 8)))]);
            AST_SIMPLIFY_CALLS.set(0);
            assert_eq!(
                solver.project_finite_definition(target, &prefix, &mut assigned),
                (n == 1).then(|| bits64(9, 8))
            );
            if round == 1 {
                assert_eq!(AST_SIMPLIFY_CALLS.get(), 0, "另一候选和新增断言不改变本候选的定义投影");
            }
        }
        solver.assert(eq(y, 5));
    }
}

#[test]
fn projections_discard_bindings_replaced_after_rollback() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let first = solver.start_transaction();
    let y = solver.define_const(bits64(3, 8), info);
    let expr = Ite(Box::new(eq(x, 1)), Box::new(Var(y)), Box::new(bits64(0, 8)));
    let target = solver.define_const(expr.clone(), info);
    let project = |solver: &Solver<B64>| {
        let prefix = PathConditions::new(solver).unwrap();
        solver.project_finite_definition(target, &prefix, &mut HashMap::from([(x, Some(bits64(1, 8)))]))
    };
    assert_eq!(project(&solver), Some(bits64(3, 8)));
    solver.rollback_transaction(first);
    let second = solver.start_transaction();
    solver.add(Def::DefineConst(y, bits64(7, 8)));
    solver.add(Def::DefineConst(target, expr));
    assert_eq!(project(&solver), Some(bits64(7, 8)));
    solver.rollback_transaction(second);
}

#[test]
fn projection_rechecks_extract_after_ite_reference_counts_change() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let [a, b, c] = std::array::from_fn(|_| solver.declare_const(Ty::Bool, info));
    let choice = |g, a, b| Ite(Box::new(Var(g)), Box::new(a), Box::new(b));
    let arms = |x: Exp<Sym>| [choice(a, x.clone(), bits64(0x25, 8)), choice(b, bits64(0x35, 8), x)];
    let [left, right] = arms(Var(x));
    let target = solver.define_const(Extract(2, 0, Box::new(choice(c, left, right))), info);
    let prefix = PathConditions::new(&solver).unwrap();
    let project =
        || solver.project_finite_definition(target, &prefix, &mut HashMap::from([(x, Some(bits64(0x15, 8)))]));
    let pins = arms(bits64(0x15, 8)).map(|expr| solver.translate_exp(&expr));
    assert_eq!(project(), None);
    drop(pins);
    assert_eq!(project(), Some(bits64(5, 3)));
}

#[test]
fn surviving_branch_candidate_does_not_translate_independent_assertions() {
    for no_smt in [false, true] {
        let mut config = native_config();
        config.solver_options.no_smt = no_smt;
        let ctx = Context::new(config);
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_bitvector(8, info);
        let y = solver.declare_bitvector(8, info);
        let kind = solver.get_enum(Name::from_u32(900), 2);
        let first = Enum(kind.first_member());
        let second = Enum(EnumMember { enum_id: kind, member: 1 });
        let mut choice = first.clone();
        for layer in 0..300 {
            let guard = And(Box::new(eq(y, 7)), Box::new(Not(Box::new(eq(y, 8 + layer % 2)))));
            choice = Ite(Box::new(guard), Box::new(second.clone()), Box::new(choice));
        }

        solver.with_deferred_region_queries(|solver| {
            let root = solver.start_transaction();
            let unrelated = solver.define_const(Eq(Box::new(choice), Box::new(second)), info);
            solver.assert(Not(Box::new(Var(unrelated))));
            solver.assert(eq(x, 5));
            let anchor = solver.translate_exp(&Var(x));
            let values = [5, 6].map(|n| Ast::mk_bv_u64(&ctx, 8, n));
            let check = |solver: &Solver<B64>| {
                let prefix = PathConditions::new(solver).unwrap();
                let anchor = prefix.branch_anchor(solver, &anchor);
                values.each_ref().map(|value| prefix.excludes_branch_candidate(solver, &anchor, value))
            };
            let before = PROJECT_TRANSLATIONS.get();
            assert_eq!(check(solver), [false, true]);
            assert_eq!(PROJECT_TRANSLATIONS.get() - before, 1);

            let active = solver.start_transaction_with_guard(Some(eq(x, 6)));
            assert_eq!(check(solver), [true, true]);
            solver.rollback_transaction(active);
            assert_eq!(check(solver), [false, true]);

            let before = AST_SIMPLIFY_CALLS.get();
            solver.translate_exp(&Var(unrelated));
            assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 1, "无关定义仍待首次读取");

            for (guard, expected) in [(None, [false, true]), (Some(eq(x, 6)), [true, true]), (None, [false, true])] {
                let active = guard.map(|guard| solver.start_transaction_with_guard(Some(guard)));
                let prefix = PathConditions::new(solver).unwrap();
                let full = values.each_ref().map(|value| {
                    prefix.assertions().any(|exp| {
                        let (unchanged, truth, _) =
                            reference_narrow(&solver.translate_exp(exp), &[(anchor.z3_ast, value.z3_ast)]);
                        !unchanged && truth == Some(false)
                    })
                });
                assert_eq!(full, expected);
                if let Some(active) = active {
                    solver.rollback_transaction(active);
                }
            }

            let derived = solver.define_const(Bvadd(Box::new(Var(x)), Box::new(bits64(1, 8))), info);
            let alias = solver.define_const(Var(derived), info);
            solver.assert(eq(alias, 6));
            let ast = solver.translate_exp(&Var(derived));
            let prefix = PathConditions::new(solver).unwrap();
            let anchor = prefix.branch_anchor(solver, &ast);
            let before = PROJECT_TRANSLATIONS.get();
            assert_eq!(
                [6, 7].map(|n| prefix.excludes_branch_candidate(solver, &anchor, &Ast::mk_bv_u64(&ctx, 8, n))),
                [false, true]
            );
            assert_eq!(PROJECT_TRANSLATIONS.get() - before, 1, "通过派生锚点核实跨定义的依赖");
            solver.rollback_transaction(root);
        });
    }
}

#[test]
fn loop_slice_branch_projection_skips_incompatible_assertion_and_restores_it() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let n = solver.declare_bitvector(8, info);
    let x = solver.declare_bitvector(8, info);
    let first = solver.define_const(eq(n, 1), info);
    let value = Ast::mk_bv_u64(&ctx, 8, 2);
    let anchor = solver.translate_exp(&Var(x));
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.start_transaction_with_guard(Some(Var(first)));
        solver.assert(eq(x, 1));
        solver.commit_transaction();

        let later = solver.start_transaction_with_guard(Some(eq(n, 2)));
        solver.mark_loop_slice();
        let prefix = PathConditions::new(solver).unwrap();
        assert!(!prefix.excludes_branch_candidate(solver, &prefix.branch_anchor(solver, &anchor), &value));
        assert!(prefix.index.projection.borrow().assertions[0].is_none());
        solver.rollback_transaction(later);

        let earlier = solver.start_transaction_with_guard(Some(eq(n, 1)));
        solver.mark_loop_slice();
        let prefix = PathConditions::new(solver).unwrap();
        prefix.excludes_branch_candidate(solver, &prefix.branch_anchor(solver, &anchor), &value);
        assert!(
            matches!(prefix.index.projection.borrow().assertions.as_slice(), [Some(_)]),
            "恢复分段后缓存中恰有一条已翻译的断言"
        );
        solver.with_region_resume_queries(|solver| {
            assert_eq!(solver.check_sat_with(&eq(x, 2), info), Unsat);
        });
        solver.rollback_transaction(earlier);
        solver.commit_transaction();
    });
    assert_eq!(solver.check_sat_with(&And(Box::new(eq(n, 2)), Box::new(eq(x, 2))), info), Sat);
    assert_eq!(solver.check_sat_with(&And(Box::new(eq(n, 1)), Box::new(eq(x, 2))), info), Unsat);
}

#[test]
fn joint_rewrites_keep_shared_descendants_across_the_old_cache_limit() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(32, SourceLoc::unknown());
    let input = solver.translate_exp(&Var(symbol));
    let value = Ast::mk_bv_u64(&ctx, 32, 7);
    let leaf_count = 32_769;
    let mut level: Vec<_> = (0..leaf_count).map(|i| input.mk_bvadd(&Ast::mk_bv_u64(&ctx, 32, i))).collect();
    while level.len() > 1 {
        level = level
            .chunks(2)
            .map(|pair| match pair {
                [a, b] => a.mk_bvadd(b),
                [a] => a.clone(),
                _ => unreachable!(),
            })
            .collect();
    }
    let shared = &level[0];
    let roots: Vec<_> = (1..=3).map(|i| shared.mk_eq(&Ast::mk_bv_u64(&ctx, 32, i))).collect();
    let replacements = [(input.z3_ast, value.z3_ast)];
    let mut dependencies = rewrites::InputDependencies::with_root_lifetime(
        [(0, input.z3_ast)].into_iter(),
        rewrites::RootLifetime::OutlivesCache,
    );
    let mut rewrites = rewrites::SubgraphRewrites::new(&ctx);
    let mut expected_residual = Ast::mk_bool(&ctx, true);
    let mut actual_residual = expected_residual.clone();
    SUBGRAPH_REBUILDS.set(0);
    for root in &roots {
        let expected = root.substitute_many(&[input.z3_ast], &[value.z3_ast]).unwrap();
        let (actual, truth) = rewrites.substitute(root, &replacements, &mut dependencies, false).unwrap();
        assert_eq!(actual.z3_ast, expected.z3_ast);
        assert_eq!(truth, None);
        expected_residual = expected_residual.mk_and(&expected);
        actual_residual = actual_residual.mk_and(&actual);
    }
    assert_eq!(actual_residual.z3_ast, expected_residual.z3_ast);
    let unique = 2 * leaf_count as usize - 1 + roots.len();
    assert_eq!(SUBGRAPH_REBUILDS.get(), unique, "同一证明内每个唯一键只重算一次");
}

#[test]
fn ordinary_anchor_queries_reuse_the_shared_dag_across_anchors_and_appends() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let shared = Or(Box::new(eq(x, 1)), Box::new(eq(y, 1)));
    solver.assert(shared.clone());
    let check = |solver: &Solver<'_, B64>, sym, value| {
        let prefix = PathConditions::new(solver).unwrap();
        let ast = solver.translate_exp(&Var(sym));
        let anchor = prefix.branch_anchor(solver, &ast);
        prefix.excludes_branch_candidate(solver, &anchor, &Ast::mk_bv_u64(&ctx, 8, value))
    };
    assert!(!check(&solver, x, 2));
    let before = projection::AST_CHILDREN_VISITS.get();
    assert!(!check(&solver, y, 2));
    let shared_reads = projection::AST_CHILDREN_VISITS.get() - before;
    let transaction = solver.start_transaction();
    solver.assert(Exp::Not(Box::new(shared)));
    let before = projection::AST_CHILDREN_VISITS.get();
    assert!(check(&solver, x, 1));
    let new_reads = projection::AST_CHILDREN_VISITS.get() - before;
    solver.rollback_transaction(transaction);
    assert!(!check(&solver, x, 1));
    assert_eq!(shared_reads, 4, "第二个锚点只读取重建析取和等式的子项");
    assert_eq!(new_reads, 7, "依赖索引只读取新增的一元应用，其余六次用于重建残余");
}

#[test]
fn subgraph_substitution_rebuilds_a_shared_child_once_without_a_shared_table() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
    let x = solver.translate_exp(&Var(symbol));
    let one = Ast::mk_bv_u64(&ctx, 8, 1);
    let seven = Ast::mk_bv_u64(&ctx, 8, 7);
    let shared = x.mk_bvadd(&one);
    let root = shared.mk_bvadd(&shared);
    let mut dependencies = rewrites::InputDependencies::new([(0, x.z3_ast)].into_iter());
    let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
    subgraphs.set_remaining_budget(0);

    SUBGRAPH_REBUILDS.set(0);
    let (actual, truth) = subgraphs.substitute(&root, &[(x.z3_ast, seven.z3_ast)], &mut dependencies, false).unwrap();
    let sum = seven.mk_bvadd(&one);
    assert_eq!(actual.z3_ast, sum.mk_bvadd(&sum).z3_ast);
    assert_eq!(truth, None);
    assert_eq!(SUBGRAPH_REBUILDS.get(), 2);
    assert_eq!(subgraphs.retained_ast_count(), 0);
}

#[test]
fn subgraph_substitution_owns_each_slot_when_distinct_nodes_converge() {
    fn check_slots(dependencies: &rewrites::InputDependencies) {
        if SUBGRAPH_REBUILDS.get() != 2 {
            rewrites::AFTER_SUBGRAPH_REBUILD.set(Some(check_slots));
            return;
        }
        let children: Vec<_> = dependencies.result_slots().filter(|&(_, flags)| flags == 0b11).collect();
        assert_eq!(children.len(), 2);
        assert!(!children[0].0.is_null());
        assert_eq!(children[0].0, children[1].0);
    }

    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let [x, y] = std::array::from_fn(|_| {
        let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
        solver.translate_exp(&Var(symbol))
    });
    let [one, seven] = [1, 7].map(|n| Ast::mk_bv_u64(&ctx, 8, n));
    let (left, right) = (x.mk_bvadd(&one), y.mk_bvadd(&one));
    assert_ne!(left.z3_ast, right.z3_ast);
    let root = left.mk_bvadd(&right);
    let pairs = [(x.z3_ast, seven.z3_ast), (y.z3_ast, seven.z3_ast)];
    let mut dependencies = rewrites::InputDependencies::new(pairs.iter().map(|&(from, _)| from).enumerate());
    let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
    subgraphs.set_remaining_budget(0);

    SUBGRAPH_REBUILDS.set(0);
    rewrites::AFTER_SUBGRAPH_REBUILD.set(Some(check_slots));
    let (actual, truth) = subgraphs.substitute(&root, &pairs, &mut dependencies, false).unwrap();
    assert_eq!(SUBGRAPH_REBUILDS.get(), 3);
    assert_eq!(subgraphs.retained_ast_count(), 0);
    assert!(dependencies.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));
    let sum = seven.mk_bvadd(&one);
    assert_eq!((actual.z3_ast, truth), (sum.mk_bvadd(&sum).z3_ast, None));
}

#[test]
fn subgraph_substitution_hands_off_the_local_root_and_reuses_the_index() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
    let x = solver.translate_exp(&Var(symbol));
    let [one, seven] = [1, 7].map(|n| Ast::mk_bv_u64(&ctx, 8, n));
    let root = x.mk_bvadd(&one);
    let pairs = [(x.z3_ast, seven.z3_ast)];
    let mut dependencies = rewrites::InputDependencies::new([(0, x.z3_ast)].into_iter());
    let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
    subgraphs.set_remaining_budget(0);

    let [first, second] = std::array::from_fn(|_| {
        SUBGRAPH_REBUILDS.set(0);
        rewrites::AFTER_SUBGRAPH_REBUILD.set(Some(|dependencies| {
            assert_eq!(dependencies.result_slots().map(|(_, flags)| flags).collect::<Vec<_>>(), [0b01, 0b11]);
        }));
        let (actual, truth) = subgraphs.substitute(&root, &pairs, &mut dependencies, false).unwrap();
        assert_eq!(truth, None);
        assert_eq!(SUBGRAPH_REBUILDS.get(), 1);
        assert_eq!(subgraphs.retained_ast_count(), 0);
        assert!(dependencies.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));
        assert!(matches!(
            unsafe { projection::ast_children(ctx.z3_ctx, actual.z3_ast) },
            projection::AstChildren::Application(_, 2)
        ));
        actual
    });
    assert_eq!(first.z3_ast, second.z3_ast);
    assert_eq!(first.z3_ast, seven.mk_bvadd(&one).z3_ast);
}

#[test]
fn subgraph_substitution_transfers_quantifier_results_to_slots_or_the_shared_table() {
    fn check_slot<const FLAGS: u8>(dependencies: &rewrites::InputDependencies) {
        let flags: Vec<_> = dependencies.result_slots().map(|(_, flags)| flags).collect();
        assert_eq!(flags, [FLAGS]);
    }

    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let [x, local] = std::array::from_fn(|_| {
        let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
        solver.translate_exp(&Var(symbol))
    });
    let seven = Ast::mk_bv_u64(&ctx, 8, 7);
    let root = forall_eq(&x, &local);
    let mut dependencies = rewrites::InputDependencies::new([(0, x.z3_ast)].into_iter());

    for (value, budget, retained, repeated_calls, hook) in [
        (&seven, 0, 0, 1, check_slot::<0b11> as fn(&rewrites::InputDependencies)),
        (&seven, 2, 4, 0, check_slot::<0b01>),
        (&x, 0, 0, 1, check_slot::<0b00>),
    ] {
        let pairs = [(x.z3_ast, value.z3_ast)];
        let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
        subgraphs.set_remaining_budget(budget);
        PROJECT_SUBSTITUTIONS.set(0);
        rewrites::AFTER_SUBGRAPH_REBUILD.set(Some(hook));
        let (actual, truth) = subgraphs.substitute(&root, &pairs, &mut dependencies, false).unwrap();
        assert_eq!(PROJECT_SUBSTITUTIONS.get(), 1);
        assert_eq!(subgraphs.retained_ast_count(), retained);
        assert!(dependencies.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));

        PROJECT_SUBSTITUTIONS.set(0);
        let (second, second_truth) = subgraphs.substitute(&root, &pairs, &mut dependencies, false).unwrap();
        assert_eq!(PROJECT_SUBSTITUTIONS.get(), repeated_calls);
        assert_eq!(subgraphs.retained_ast_count(), retained);
        assert!(dependencies.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));
        drop(subgraphs);
        let expected = forall_eq(value, &local);
        assert_eq!((actual.z3_ast, truth), (expected.z3_ast, None));
        assert_eq!((second.z3_ast, second_truth), (expected.z3_ast, None));
    }
}

#[test]
fn subgraph_substitution_clears_results_between_active_masks() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let [x, y] = std::array::from_fn(|_| {
        let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
        solver.translate_exp(&Var(symbol))
    });
    let [one, two, three] = [1, 2, 3].map(|n| Ast::mk_bv_u64(&ctx, 8, n));
    let left = x.mk_eq(&one);
    let right = y.mk_eq(&two);
    let root = left.mk_and(&right);
    let mut dependencies = rewrites::InputDependencies::new([x.z3_ast, y.z3_ast].into_iter().enumerate());
    let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
    subgraphs.set_remaining_budget(0);

    let z3 = ctx.z3_ctx;
    assert_eq!(dependencies.mask(x.z3_ast, z3), Some(1));
    assert_eq!(dependencies.mask(y.z3_ast, z3), Some(2));
    assert_eq!(dependencies.mask(root.z3_ast, z3), Some(3));
    for (from, to, expected, expected_truth) in
        [(&x, &one, one.mk_eq(&one).mk_and(&right), None), (&y, &three, left.mk_and(&three.mk_eq(&two)), Some(false))]
    {
        SUBGRAPH_REBUILDS.set(0);
        let (actual, truth) =
            subgraphs.substitute(&root, &[(from.z3_ast, to.z3_ast)], &mut dependencies, true).unwrap();
        assert_eq!(actual.z3_ast, expected.z3_ast);
        assert_eq!(truth, expected_truth);
        assert_eq!(SUBGRAPH_REBUILDS.get(), 2);
    }
}

#[test]
fn subgraph_substitution_identity_anchor_shadows_its_descendants() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
    let x = solver.translate_exp(&Var(symbol));
    let one = Ast::mk_bv_u64(&ctx, 8, 1);
    let seven = Ast::mk_bv_u64(&ctx, 8, 7);
    let sum = x.mk_bvadd(&one);
    let root = sum.mk_bvadd(&x);
    let mut dependencies = rewrites::InputDependencies::new([x.z3_ast, sum.z3_ast].into_iter().enumerate());
    let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);

    let pairs = [(x.z3_ast, seven.z3_ast), (sum.z3_ast, sum.z3_ast)];
    SUBGRAPH_REBUILDS.set(0);
    let (actual, truth) = subgraphs.substitute(&root, &pairs, &mut dependencies, false).unwrap();
    assert_eq!(actual.z3_ast, sum.mk_bvadd(&seven).z3_ast);
    assert_eq!(truth, None);
    assert_eq!(SUBGRAPH_REBUILDS.get(), 1);
}

#[test]
fn subgraph_substitution_clears_results_after_stop_or_panic() {
    use crate::executor::program_control::{interrupted, CheckScope, ProgramControl};
    const NAME: &str =
        "smt::finite_domain::incremental_rewrite_tests::subgraph_substitution_clears_results_after_stop_or_panic";
    // 程序中断处理器属于整个进程，与其他测试隔离。
    if std::env::var_os("ISLA_TEST_SUBGRAPH_INTERRUPT_CHILD").is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", NAME, "--nocapture"])
            .env("ISLA_TEST_SUBGRAPH_INTERRUPT_CHILD", "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        return;
    }
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let [x, local] = std::array::from_fn(|_| {
        let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
        solver.translate_exp(&Var(symbol))
    });
    let [one, seven, eight] = [1, 7, 8].map(|n| Ast::mk_bv_u64(&ctx, 8, n));
    let root = x.mk_bvadd(&one).mk_eq(&eight).mk_and(&forall_eq(&x, &local));
    let mut dependencies = rewrites::InputDependencies::new([(0, x.z3_ast)].into_iter());
    let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
    subgraphs.set_remaining_budget(0);
    let pairs = [(x.z3_ast, seven.z3_ast)];

    {
        let _control = ProgramControl::install();
        let _scope = CheckScope::enter(true);
        rewrites::AFTER_SUBGRAPH_REBUILD.set(Some(|dependencies| {
            assert_eq!(PROJECT_SUBSTITUTIONS.get(), 1);
            assert_eq!(dependencies.result_slots().filter(|&(_, flags)| flags == 0b11).count(), 1);
            assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
        }));
        SUBGRAPH_REBUILDS.set(0);
        PROJECT_SUBSTITUTIONS.set(0);
        assert!(subgraphs.substitute(&root, &pairs, &mut dependencies, true).is_none());
        assert!(interrupted());
        assert_eq!(SUBGRAPH_REBUILDS.get(), 1);
        assert!(dependencies.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));
    }
    SUBGRAPH_REBUILDS.set(0);
    PROJECT_SUBSTITUTIONS.set(0);
    rewrites::AFTER_SUBGRAPH_REBUILD.set(Some(|dependencies| {
        assert_eq!(PROJECT_SUBSTITUTIONS.get(), 1);
        assert_eq!(dependencies.result_slots().filter(|&(_, flags)| flags == 0b11).count(), 1);
        panic!("重建后的测试 panic")
    }));
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        subgraphs.substitute(&root, &pairs, &mut dependencies, true)
    }));
    let Err(payload) = panicked else { panic!("测试钩子必须触发 panic") };
    assert_eq!(payload.downcast_ref::<&str>(), Some(&"重建后的测试 panic"));
    assert_eq!(SUBGRAPH_REBUILDS.get(), 1);
    assert!(dependencies.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));

    SUBGRAPH_REBUILDS.set(0);
    let (actual, truth) = subgraphs.substitute(&root, &[(x.z3_ast, eight.z3_ast)], &mut dependencies, true).unwrap();
    assert_eq!(actual.z3_ast, eight.mk_bvadd(&one).mk_eq(&eight).mk_and(&forall_eq(&eight, &local)).z3_ast);
    assert_eq!(truth, None);
    assert_eq!(SUBGRAPH_REBUILDS.get(), 4);
    assert!(dependencies.result_slots().all(|slot| slot == (ptr::null_mut(), 0)));
}

#[test]
fn subgraph_substitution_owns_a_replacement_returned_at_the_root() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
    let actual = {
        let root = solver.translate_exp(&Var(symbol));
        let value = Ast::mk_bv_u64(&ctx, 8, 9).mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 5));
        let mut dependencies = rewrites::InputDependencies::new([(0, root.z3_ast)].into_iter());
        let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
        let (actual, truth) =
            subgraphs.substitute(&root, &[(root.z3_ast, value.z3_ast)], &mut dependencies, false).unwrap();
        assert_eq!(truth, None);
        actual
    };
    assert!(matches!(
        unsafe { projection::ast_children(ctx.z3_ctx, actual.z3_ast) },
        projection::AstChildren::Application(_, 2)
    ));
    let expected = Ast::mk_bv_u64(&ctx, 8, 9).mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 5));
    assert_eq!(actual.z3_ast, expected.z3_ast);
}

#[test]
fn subgraph_substitution_caches_fold_ops_across_shared_boolean_roots() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let b = solver.declare_const(Ty::Bool, info);
    let p = solver.declare_const(Ty::Bool, info);
    let b = solver.translate_exp(&Var(b));
    let p = solver.translate_exp(&Var(p));
    let shared = b.mk_not();
    let roots = [shared.mk_and(&p), shared.mk_or(&p)];
    let from = [b.z3_ast];
    let mut dependencies = rewrites::InputDependencies::new(from.into_iter().enumerate());
    let mut rewrites = rewrites::SubgraphRewrites::new(&ctx);

    for (value, expected_truths, classifications, rebuilds) in
        [(false, [None, Some(true)], 3, 3), (true, [Some(false), None], 0, 3), (true, [Some(false), None], 0, 0)]
    {
        let value = Ast::mk_bool(&ctx, value);
        let to = [value.z3_ast];
        let replacements = [(from[0], to[0])];
        projection::FOLD_OP_CLASSIFICATIONS.set(0);
        projection::FOLD_BOOL_VALUE_CALLS.set(0);
        SUBGRAPH_REBUILDS.set(0);
        for (root, expected_truth) in roots.iter().zip(expected_truths) {
            let expected = root.substitute_many(&from, &to).unwrap();
            let (actual, truth) = rewrites.substitute(root, &replacements, &mut dependencies, true).unwrap();
            assert_eq!(truth, expected_truth);
            assert_eq!(actual.z3_ast, expected.z3_ast);
        }
        assert_eq!(projection::FOLD_OP_CLASSIFICATIONS.get(), classifications);
        assert_eq!(SUBGRAPH_REBUILDS.get(), rebuilds);
        assert_eq!(projection::FOLD_BOOL_VALUE_CALLS.get(), 0);
    }
}

#[test]
fn subgraph_substitution_classifies_ite_and_equalities_only_when_folding() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let c = solver.declare_const(Ty::Bool, info);
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let c = solver.translate_exp(&Var(c));
    let x = solver.translate_exp(&Var(x));
    let y = solver.translate_exp(&Var(y));
    let on = Ast::mk_bool(&ctx, true);
    let off = Ast::mk_bool(&ctx, false);
    let one = Ast::mk_bv_u64(&ctx, 8, 1);
    let two = Ast::mk_bv_u64(&ctx, 8, 2);
    let root = c.ite(&x.mk_eq(&one), &x.mk_eq(&two));
    let from = [c.z3_ast, x.z3_ast];
    let mut dependencies = rewrites::InputDependencies::new(from.into_iter().enumerate());
    let mut rewrites = rewrites::SubgraphRewrites::new(&ctx);

    for (fold, guard, value, expected_truth, classifications) in [
        (false, &on, &one, None, 0),
        (true, &on, &one, Some(true), 3),
        (true, &on, &two, Some(false), 0),
        (true, &off, &two, Some(true), 0),
        (true, &off, &one, Some(false), 0),
        (true, &off, &y, None, 0),
    ] {
        let to = [guard.z3_ast, value.z3_ast];
        let replacements = [(from[0], to[0]), (from[1], to[1])];
        projection::FOLD_OP_CLASSIFICATIONS.set(0);
        let expected = root.substitute_many(&from, &to).unwrap();
        let (actual, truth) = rewrites.substitute(&root, &replacements, &mut dependencies, fold).unwrap();
        assert_eq!(truth, expected_truth);
        assert_eq!(actual.z3_ast, expected.z3_ast);
        assert_eq!(projection::FOLD_OP_CLASSIFICATIONS.get(), classifications);
    }
}

#[test]
fn subgraph_substitution_reuses_ordered_arguments_across_values() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
    let anchor = solver.translate_exp(&Var(symbol));
    let shared = anchor.mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 1));
    let roots = [shared.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 8)), shared.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 9))];
    let mut dependencies = rewrites::InputDependencies::new([(0, anchor.z3_ast)].into_iter());
    let mut rewrites = rewrites::SubgraphRewrites::new(&ctx);
    rewrites::SUBGRAPH_ARGUMENT_READS.set(0);
    for root in &roots {
        assert_eq!(dependencies.mask(root.z3_ast, ctx.z3_ctx), Some(1));
    }
    assert_eq!(rewrites::SUBGRAPH_ARGUMENT_READS.get(), 6, "依赖遍历中共享加法与两个等式各读两个子项");
    for (concrete_value, rebuilds) in [(7, 3), (8, 3), (8, 0)] {
        let value = Ast::mk_bv_u64(&ctx, 8, concrete_value);
        let replacements = [(anchor.z3_ast, value.z3_ast)];
        rewrites::SUBGRAPH_ARGUMENT_READS.set(0);
        SUBGRAPH_REBUILDS.set(0);
        for root in &roots {
            let expected = root.substitute_many(&[anchor.z3_ast], &[value.z3_ast]).unwrap();
            let (actual, folded) = rewrites.substitute(root, &replacements, &mut dependencies, false).unwrap();
            assert_eq!(actual.z3_ast, expected.z3_ast);
            assert_eq!(folded, None);
        }
        assert_eq!(rewrites::SUBGRAPH_ARGUMENT_READS.get(), 0, "代入阶段不重复读取原生子项");
        assert_eq!(SUBGRAPH_REBUILDS.get(), rebuilds);
    }
}

#[test]
fn subgraph_substitution_borrows_proof_roots_and_shared_children() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
    let x = solver.translate_exp(&Var(symbol));
    let seven = Ast::mk_bv_u64(&ctx, 8, 7);
    let sum = x.mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 1));
    let roots = [8, 9].map(|n| sum.mk_eq(&Ast::mk_bv_u64(&ctx, 8, n)));
    drop(sum);
    let mut dependencies = rewrites::InputDependencies::with_root_lifetime(
        [(0, x.z3_ast)].into_iter(),
        rewrites::RootLifetime::OutlivesCache,
    );
    let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);

    let mut retained = Vec::new();
    let mut rebuilt = Vec::new();
    for (root, value) in [(&roots[0], &seven), (&roots[1], &seven), (&roots[0], &x)] {
        let before = SUBGRAPH_REBUILDS.get();
        let pairs = [(x.z3_ast, value.z3_ast)];
        let (actual, truth) = subgraphs.substitute(root, &pairs, &mut dependencies, false).unwrap();
        retained.push(subgraphs.retained_ast_count());
        rebuilt.push(SUBGRAPH_REBUILDS.get() - before);
        let expected = unsafe { Z3_substitute(ctx.z3_ctx, root.z3_ast, 1, &x.z3_ast, &value.z3_ast) };
        assert_eq!(actual.z3_ast, expected);
        assert_eq!(truth, None);
        if value.z3_ast == x.z3_ast {
            assert_eq!(actual.z3_ast, root.z3_ast);
        }
    }
    assert_eq!(rebuilt, [2, 1, 2]);
    assert_eq!(retained, [4, 5, 5]);
}

#[test]
fn joint_rewrites_release_excess_nodes_at_the_next_candidate() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let x = solver.translate_exp(&Var(x));
    let y = solver.translate_exp(&Var(y));
    let one = Ast::mk_bv_u64(&ctx, 8, 1);
    let two = Ast::mk_bv_u64(&ctx, 8, 2);
    let sum = x.mk_bvadd(&one).mk_bvadd(&y).mk_bvadd(&two);
    let roots = [sum.mk_eq(&one), sum.mk_eq(&two)];
    let mut deps = rewrites::InputDependencies::with_root_lifetime(
        [(0, x.z3_ast), (1, y.z3_ast)].into_iter(),
        rewrites::RootLifetime::OutlivesCache,
    );
    let mut cache = rewrites::SubgraphRewrites::new(&ctx);
    cache.set_remaining_budget(3);
    let mut kept = Vec::new();
    for (left, right) in [(&one, &two), (&two, &one)] {
        let pairs = [(x.z3_ast, left.z3_ast), (y.z3_ast, right.z3_ast)];
        cache.begin_candidate(pairs.len());
        assert_eq!(cache.retained_ast_count(), 0);
        SUBGRAPH_REBUILDS.set(0);
        for root in &roots {
            let (actual, _) = cache.substitute(root, &pairs, &mut deps, true).unwrap();
            kept.push(actual);
        }
        assert_eq!(SUBGRAPH_REBUILDS.get(), 5, "两条断言共享三层加法");
    }
    drop(cache);
    for (i, (left, right)) in [(&one, &two), (&two, &one)].into_iter().enumerate() {
        for (j, root) in roots.iter().enumerate() {
            let expected = root.substitute_many(&[x.z3_ast, y.z3_ast], &[left.z3_ast, right.z3_ast]).unwrap();
            assert_eq!(kept[2 * i + j].z3_ast, expected.z3_ast);
        }
    }
}

#[test]
fn predicate_candidates_share_subgraphs_after_the_previous_table_fills() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
    let anchor = solver.translate_exp(&Var(symbol));
    let sum = anchor.mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 1));
    let roots = [8, 9].map(|n| sum.mk_eq(&Ast::mk_bv_u64(&ctx, 8, n)));
    let mut inputs = rewrites::InputDependencies::new([(0, anchor.z3_ast)].into_iter());
    let mut cache = rewrites::SubgraphRewrites::new(&ctx);
    cache.set_remaining_budget(3);
    let first = Ast::mk_bv_u64(&ctx, 8, 7);
    let (previous, _) = cache.substitute(&roots[0], &[(anchor.z3_ast, first.z3_ast)], &mut inputs, true).unwrap();
    let second = Ast::mk_bv_u64(&ctx, 8, 8);
    let replacements = [(anchor.z3_ast, second.z3_ast)];
    cache.begin_candidate(replacements.len());
    SUBGRAPH_REBUILDS.set(0);
    for root in &roots {
        let (actual, _) = cache.substitute(root, &replacements, &mut inputs, true).unwrap();
        assert_eq!(actual.z3_ast, root.substitute(&anchor, &second).unwrap().z3_ast);
    }
    assert_eq!(previous.z3_ast, roots[0].substitute(&anchor, &first).unwrap().z3_ast);
    assert_eq!(SUBGRAPH_REBUILDS.get(), 3, "两个新根只需重建一次共享加法");
}

#[test]
fn subgraph_substitution_returns_an_owned_ast_after_indexes_drop() {
    for budget in [None, Some(2)] {
        let ctx = Context::new(native_config());
        let mut solver = Solver::<B64>::new(&ctx);
        let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
        let anchor = solver.translate_exp(&Var(symbol));
        let value = Ast::mk_bv_u64(&ctx, 8, 7);
        let one = Ast::mk_bv_u64(&ctx, 8, 1);
        let eight = Ast::mk_bv_u64(&ctx, 8, 8);
        let root = anchor.mk_bvadd(&one).mk_eq(&eight);
        let actual = {
            let mut dependencies = rewrites::InputDependencies::new([(0, anchor.z3_ast)].into_iter());
            let mut rewrites = rewrites::SubgraphRewrites::new(&ctx);
            if let Some(budget) = budget {
                // 替换对和加法子项各用一个额度，根由本地槽位保活。
                rewrites.set_remaining_budget(budget);
            }
            let (actual, truth) =
                rewrites.substitute(&root, &[(anchor.z3_ast, value.z3_ast)], &mut dependencies, false).unwrap();
            assert_ne!(actual.z3_ast, root.z3_ast);
            assert_eq!(truth, None);
            actual
        };
        drop(root);
        let z3 = ctx.z3_ctx;
        assert!(matches!(
            unsafe { projection::ast_children(z3, actual.z3_ast) },
            projection::AstChildren::Application(_, 2)
        ));
        let expected = value.mk_bvadd(&one).mk_eq(&eight);
        let difference = actual.mk_eq(&expected).mk_not();
        assert_eq!(unsafe { Z3_solver_check_assumptions(z3, solver.z3_solver, 1, &difference.z3_ast) }, Z3_L_FALSE);
    }
}

#[test]
fn subgraph_substitution_retains_temporary_roots_and_hands_off_results() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
    let x = solver.translate_exp(&Var(symbol));
    let (hit, local) = {
        let seven = Ast::mk_bv_u64(&ctx, 8, 7);
        let pairs = [(x.z3_ast, seven.z3_ast)];
        let mut subgraphs = rewrites::SubgraphRewrites::new(&ctx);
        subgraphs.set_remaining_budget(3);
        let mut retained = Vec::new();
        let mut rebuilt = Vec::new();
        let mut substitute = |n| {
            let root = x.mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 1)).mk_eq(&Ast::mk_bv_u64(&ctx, 8, n));
            let mut dependencies = rewrites::InputDependencies::new([(0, x.z3_ast)].into_iter());
            let before = SUBGRAPH_REBUILDS.get();
            let (actual, truth) = subgraphs.substitute(&root, &pairs, &mut dependencies, false).unwrap();
            retained.push(subgraphs.retained_ast_count());
            rebuilt.push(SUBGRAPH_REBUILDS.get() - before);
            assert_eq!(truth, None);
            actual
        };
        drop(substitute(8));
        let hit = substitute(8);
        let local = substitute(9);
        assert_eq!(rebuilt, [2, 0, 1]);
        assert_eq!(retained, [6, 6, 6]);
        (hit, local)
    };
    drop(x);

    let sum = Ast::mk_bv_u64(&ctx, 8, 7).mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 1));
    let [expected_hit, expected_local] = [8, 9].map(|n| sum.mk_eq(&Ast::mk_bv_u64(&ctx, 8, n)));
    assert_eq!(hit.z3_ast, expected_hit.z3_ast);
    assert_eq!(local.z3_ast, expected_local.z3_ast);
}

#[test]
fn affected_definitions_reuse_the_walk_until_the_definition_graph_changes() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let shared = solver.define_const(Exp::Bvadd(Box::new(Var(x)), Box::new(Var(y))), info);
    let lhs = solver.define_const(Exp::Bvadd(Box::new(Var(shared)), Box::new(Var(x))), info);
    let rhs = solver.define_const(Exp::Bvadd(Box::new(Var(shared)), Box::new(Var(y))), info);
    let expected: ahash::AHashSet<_> = [x, y, shared, lhs, rhs].into_iter().collect();
    let affected =
        |solver: &Solver<'_, B64>, inputs| PathConditions::new(solver).unwrap().affected_definitions(inputs).unwrap();
    assert_eq!(affected(&solver, [x, y]).as_ref(), &expected);
    solver.assert(eq(x, 0));
    let before = prefix_index::DEFINITION_DEPENDENCY_VISITS.get();
    assert_eq!(affected(&solver, [y, x]).as_ref(), &expected);
    let repeated = prefix_index::DEFINITION_DEPENDENCY_VISITS.get() - before;
    let transaction = solver.start_transaction();
    let new = solver.define_const(Exp::Bvadd(Box::new(Var(lhs)), Box::new(Var(rhs))), info);
    assert!(affected(&solver, [x, y]).contains(&new));
    solver.rollback_transaction(transaction);
    assert_eq!(affected(&solver, [x, y]).as_ref(), &expected);
    assert_eq!(repeated, 0, "相同输入集合应复用受影响定义，普通断言不会改变定义图");
}

#[test]
fn new_anchor_skips_the_independent_ordinary_prefix() {
    let ctx = Context::new(native_config());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let old = solver.declare_bitvector(8, info);
    let new = solver.declare_bitvector(8, info);
    for i in 0..64 {
        solver.assert(Or(Box::new(eq(old, i)), Box::new(allowed(old))));
    }
    let check = |solver: &Solver<'_, B64>, anchor, value| {
        let prefix = PathConditions::new(solver).unwrap();
        let ast = solver.translate_exp(&Var(anchor));
        let anchor = prefix.branch_anchor(solver, &ast);
        prefix.excludes_branch_candidate(solver, &anchor, &Ast::mk_bv_u64(&ctx, 8, value))
    };
    assert!(!check(&solver, old, 1));
    let inner = solver.start_transaction();
    solver.assert(eq(new, 7));
    super::prefix_index::ORDINARY_ANCHOR_CHECKS.set(0);
    assert!(check(&solver, new, 8));
    assert_eq!(super::prefix_index::ORDINARY_ANCHOR_CHECKS.get(), 1, "新锚点只出现在最后一条普通断言中");
    solver.rollback_transaction(inner);
    assert!(!check(&solver, new, 8));
}
