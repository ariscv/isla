//! 单次查询的调用边界、事务条件、模型及显式增量范围。
use super::*;
use smtlib::Exp::*;
use witness_shadow::ConstantValue;

fn in_tactic_process(name: &str, tactic: Tactic, test: impl FnOnce()) {
    const CHILD: &str = "ISLA_SINGLE_QUERY_TEST_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &format!("smt::query_tests::{name}"), "--nocapture"])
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
    configure_tastic(tactic);
    test();
}

fn in_default_process(name: &str, test: impl FnOnce()) {
    in_tactic_process(name, Tactic::Default, test);
}

#[test]
fn budget_cleanup_arm_error_proof_walks_and_stops_on_deep_dag() {
    in_default_process("budget_cleanup_arm_error_proof_walks_and_stops_on_deep_dag", || {
        use crate::executor::program_control::{interrupted, CheckScope, ProgramControl};

        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let symbol = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let leaf = solver.translate_exp(&Var(symbol));
        let target = (0..1024).fold(leaf.clone(), |term, _| term.mk_and(&term));
        let premise = leaf.mk_not();
        let before = test_query_count();
        assert!(arm_error_proof::proves_dead(&target, std::slice::from_ref(&premise)));
        assert!(!arm_error_proof::proves_dead(&target, std::slice::from_ref(&leaf)));
        let control = ProgramControl::install();
        let checks = CheckScope::enter(true);
        assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
        assert!(!arm_error_proof::proves_dead(&target, &[premise]));
        assert!(interrupted());
        drop(checks);
        drop(control);
        assert_eq!(test_query_count() - before, 0);
    });
}

#[test]
fn budget_cleanup_entry_witness_tries_the_last_of_32_alternatives_in_memory() {
    in_default_process("budget_cleanup_entry_witness_tries_the_last_of_32_alternatives_in_memory", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let word = solver.declare_bitvector(16, info);
        let tag = solver.declare_bitvector(16, info);
        let eq = |symbol, value| Eq(Box::new(Var(symbol)), Box::new(smtlib::bits64(value, 16)));
        for value in 1..=256 {
            solver.assert(Not(Box::new(eq(tag, value))));
        }
        solver.remember_witness_inputs(&[(word, ConstantValue::Bv64(16, 0)), (tag, ConstantValue::Bv64(16, 0))]);
        let expected = eq(word, 0x5400);
        let original = (1..32)
            .map(|value| eq(tag, value))
            .chain(std::iter::once(expected.clone()))
            .reduce(|left, right| Or(Box::new(left), Box::new(right)))
            .unwrap();
        let target = solver.translate_exp(&original);
        let before = test_query_count();
        assert_eq!(solver.entry_branch_witness(&target, &[], Some(&original), info), Some(Sat));
        assert_eq!(test_query_count() - before, 0);
        assert_eq!(solver.cached_bool_value(&expected).unwrap(), Some(true));
        assert_eq!(solver.cached_bool_value(&eq(tag, 0)).unwrap(), Some(true));
    });
}

#[test]
fn budget_review_entry_disjunction_repairs_second_branch_or_leaves_full_query() {
    in_default_process("budget_review_entry_disjunction_repairs_second_branch_or_leaves_full_query", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let eq = |symbol, value| Eq(Box::new(Var(symbol)), Box::new(smtlib::bits64(value, 16)));
        for seeded in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let word = solver.declare_bitvector(16, info);
            let inputs: Vec<_> = (0..96).map(|_| solver.declare_bitvector(16, info)).collect();
            let sum = inputs.iter().copied().map(Var).reduce(|sum, next| Bvadd(Box::new(sum), Box::new(next))).unwrap();
            solver.assert(Eq(Box::new(sum), Box::new(smtlib::bits64(0, 16))));
            solver.assert(eq(inputs[0], 0));
            let (first, second, third) = (eq(word, 1), eq(word, 2), eq(word, 3));
            let projected = Or(Box::new(first.clone()), Box::new(Or(Box::new(second.clone()), Box::new(third))));
            let original = And(Box::new(projected.clone()), Box::new(Not(Box::new(first.clone()))));
            let target = solver.translate_exp(&projected);
            if seeded {
                let mut values: Vec<_> = inputs.into_iter().map(|sym| (sym, ConstantValue::Bv64(16, 0))).collect();
                values.push((word, ConstantValue::Bv64(16, 4)));
                solver.remember_witness_inputs(&values);
            }
            let before = test_query_count();
            assert_eq!(solver.entry_branch_witness(&target, &[], Some(&original), info), seeded.then_some(Sat));
            assert_eq!(test_query_count() - before, 0);
            if seeded {
                assert_eq!(solver.cached_bool_value(&second).unwrap(), Some(true));
            } else {
                // 完整查询入口的投影与原条件须在此前缀下等价。
                solver.assert(Not(Box::new(first.clone())));
                let purpose = query::QueryPurpose::EntryBranchFeasibility(Some(&original));
                assert_eq!(solver.check_sat_with_strategy(&projected, info, purpose), Sat);
                assert!(test_query_count() > before);
            }
            assert_eq!(solver.cached_bool_value(&first).unwrap(), Some(false));
            assert_eq!(solver.cached_bool_value(&original).unwrap(), Some(true));
        }
    });
}

#[test]
fn restored_branch_reuses_scalar_witness_from_model_with_array_function() {
    in_default_process("restored_branch_reuses_scalar_witness_from_model_with_array_function", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let flag = solver.declare_const(Ty::Bool, info);
        let word = solver.declare_bitvector(8, info);
        let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let bv = |value| Box::new(smtlib::bits64(value, 8));
        let word_value = Eq(Box::new(Var(word)), bv(37));
        let read = Eq(Box::new(Select(Box::new(Var(array)), Box::new(Var(word)))), bv(53));
        solver.assert(Eq(Box::new(Var(flag)), Box::new(Bool(true))));
        solver.assert(word_value.clone());
        solver.assert(read.clone());
        let before = z3_timeout::test_query_count();
        unsafe {
            let z3 = ctx.z3_ctx;
            let model = Z3_mk_model(z3);
            Z3_model_inc_ref(z3, model);
            for (symbol, value) in [(flag, Bool(true)), (word, *bv(37))] {
                let ast = solver.translate_exp(&Var(symbol));
                let value = solver.translate_exp(&value);
                Z3_add_const_interp(z3, model, Z3_get_app_decl(z3, Z3_to_app(z3, ast.z3_ast)), value.z3_ast);
            }
            let byte = solver.translate_exp(&bv(53));
            let sort = Z3_get_sort(z3, byte.z3_ast);
            let function = Z3_mk_fresh_func_decl(z3, c"witness_array".as_ptr(), 1, &sort, sort);
            Z3_add_func_interp(z3, model, function, byte.z3_ast);
            let array = solver.translate_exp(&Var(array));
            let value = witness_shadow::owned_ast(&ctx, Z3_mk_as_array(z3, function));
            Z3_add_const_interp(z3, model, Z3_get_app_decl(z3, Z3_to_app(z3, array.z3_ast)), value.z3_ast);
            assert_eq!(Z3_model_get_num_funcs(z3, model), 1);
            solver.shadow_witnesses.remember(model);
            Z3_model_dec_ref(z3, model);
        }
        let point = checkpoint(&mut solver);
        let other = Context::new(Config::new());
        let mut restored = Solver::<B64>::from_checkpoint(&other, point);
        assert_eq!(restored.check_sat_with_for_branch(&Var(flag), info, false), Some(Sat));
        assert_eq!(z3_timeout::test_query_count() - before, 0);
        for premise in [Var(flag), word_value, read] {
            assert_eq!(restored.cached_bool_value(&premise).unwrap(), Some(true));
        }
    });
}

#[test]
fn arm_entry_reuses_older_checkpoint_witness_after_worker_finish() {
    in_default_process("arm_entry_reuses_older_checkpoint_witness_after_worker_finish", || {
        let parent_ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&parent_ctx);
        let info = SourceLoc::unknown();
        let word = parent.declare_bitvector(8, info);
        let eq = |value| Eq(Box::new(Var(word)), Box::new(smtlib::bits64(value, 8)));
        assert_eq!(parent.check_sat_with(&eq(37), info), Sat);
        assert_eq!(parent.check_sat_with(&eq(53), info), Sat);
        let entry = parent.arm_entry_checkpoint();
        drop(parent);
        drop(parent_ctx);
        let ctx = Context::new(Config::new());
        let mut worker = ArmReplay::new(&ctx);
        let (first, _) = worker.restore_entry(entry.clone().into());
        assert_eq!(first.shadow_witnesses.len_for_test(), 2);
        assert_eq!(first.check_sat_with(&eq(71), info), Sat);
        worker.finish();
        let (second, visited) = worker.restore_entry(entry.into());
        assert_eq!(visited, 0);
        assert_eq!(second.shadow_witnesses.len_for_test(), 3);
        let before = z3_timeout::test_query_count();
        assert_eq!(second.check_sat_with(&eq(71), info), Sat);
        assert_eq!(second.cached_bool_value(&eq(71)).unwrap(), Some(true));
        assert_eq!(second.check_sat_with(&eq(37), info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 0);
        assert_eq!(second.cached_bool_value(&eq(37)).unwrap(), Some(true));
        worker.finish();

        let mut unrelated = Solver::<B64>::new(&ctx);
        assert_eq!(unrelated.declare_bitvector(8, info), word);
        let (third, _) = worker.restore_entry(unrelated.arm_entry_checkpoint().into());
        assert_eq!(third.shadow_witnesses.len_for_test(), 0);
        worker.finish();
    });
}

#[test]
fn repeated_witness_import_keeps_distinct_model() {
    in_default_process("repeated_witness_import_keeps_distinct_model", || {
        let info = SourceLoc::unknown();
        let eq = |sym, value| Eq(Box::new(Var(sym)), Box::new(smtlib::bits64(value, 8)));
        let (pool, same_effective_pool) = {
            let ctx = Context::new(Config::new());
            let mut sender = Solver::<B64>::new(&ctx);
            let word = sender.declare_bitvector(8, info);
            let mismatched = sender.declare_bitvector(8, info);
            let invisible = sender.declare_const(Ty::Bool, info);
            assert_eq!(sender.check_sat_with(&eq(word, 37), info), Sat);
            let pool = sender.witness_pool();
            sender.assert(eq(mismatched, 7));
            sender.assert(Var(invisible));
            assert_eq!(sender.check_sat_with(&eq(word, 37), info), Sat);
            sender.shadow_witnesses = witness_shadow::Bank::new(&ctx);
            (pool, sender.witness_pool())
        };

        let ctx = Context::new(Config::new());
        let mut receiver = Solver::<B64>::new(&ctx);
        let word = receiver.declare_bitvector(8, info);
        let flag = receiver.declare_const(Ty::Bool, info);
        let goal = And(Box::new(eq(word, 53)), Box::new(Var(flag)));
        assert_eq!(receiver.check_sat_with(&goal, info), Sat);
        receiver.clear_stashed_model();
        for _ in 0..4 {
            receiver.remember_witness_pool(&pool);
        }
        receiver.remember_witness_pool(&same_effective_pool);
        assert_eq!(receiver.shadow_witnesses.len_for_test(), 2);
        let before = z3_timeout::test_query_count();
        assert_eq!(receiver.check_sat_with(&goal, info), Sat);
        assert_eq!(receiver.cached_bool_value(&goal).unwrap(), Some(true));
        assert_eq!(z3_timeout::test_query_count() - before, 0);
    });
}

#[test]
fn checkpoint_with_assertion_keeps_witness() {
    in_default_process("checkpoint_with_assertion_keeps_witness", || {
        let info = SourceLoc::unknown();
        let (point, goal) = {
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let word = solver.declare_bitvector(8, info);
            let flag = solver.declare_const(Ty::Bool, info);
            let goal = Eq(Box::new(Var(word)), Box::new(smtlib::bits64(53, 8)));
            let seed = And(Box::new(goal.clone()), Box::new(Var(flag)));
            assert_eq!(solver.check_sat_with(&seed, info), Sat);
            (checkpoint(&mut solver).with_assertion(Var(flag), info), goal)
        };
        let ctx = Context::new(Config::new());
        let mut restored = Solver::<B64>::from_checkpoint(&ctx, point);
        assert_eq!(restored.shadow_witnesses.len_for_test(), 1);
        let before = z3_timeout::test_query_count();
        assert_eq!(restored.check_sat_with(&goal, info), Sat);
        assert_eq!(restored.cached_bool_value(&goal).unwrap(), Some(true));
        assert_eq!(z3_timeout::test_query_count() - before, 0);
    });
}

#[test]
fn remote_arm_reuses_renamed_wide_and_enum_witness() {
    in_default_process("remote_arm_reuses_renamed_wide_and_enum_witness", || {
        use crate::executor::region_arm::{reserve_arm_symbols, ArmPath, RegionId};

        let info = SourceLoc::unknown();
        let eq = |a, b| Eq(Box::new(a), Box::new(b));
        let ctx = Context::new(Config::new());
        let mut receiver = Solver::<B64>::new(&ctx);
        let flag = receiver.declare_const(Ty::Bool, info);
        receiver.assert(Var(flag));
        let entry = receiver.arm_entry_checkpoint();
        let start = receiver.next_join_symbol();
        let (mut suffix, pool, end, wide, choice, wide_value, enum_value, goal) = {
            let ctx = Context::new(Config::new());
            let mut worker = Solver::from_checkpoint(&ctx, entry);
            let tx = worker.start_transaction();
            let arm = worker.new_logical_arm(None);
            let result = worker.with_logical_arm(arm, |worker| {
                let wide = worker.declare_bitvector(129, info);
                let enum_id = worker.get_enum(Name::from_u32(58), 2);
                let choice = worker.declare_const(Ty::Enum(enum_id), info);
                let mut bits = vec![false; 129];
                bits[128] = true;
                bits[1] = true;
                let wide_value = Bits(bits);
                let enum_value = Enum(EnumMember { enum_id, member: 1 });
                let goal =
                    And(Box::new(eq(Var(wide), wide_value.clone())), Box::new(eq(Var(choice), enum_value.clone())));
                assert_eq!(worker.check_sat_with(&goal, info), Sat);
                (
                    worker.export_slice_suffix(),
                    worker.witness_pool(),
                    worker.next_join_symbol(),
                    wide,
                    choice,
                    wide_value,
                    enum_value,
                    goal,
                )
            });
            worker.rollback_transaction(tx);
            result
        };

        let tx = receiver.start_transaction();
        assert_eq!(receiver.declare_const(Ty::Bool, info), wide);
        let remap = reserve_arm_symbols(&mut receiver, RegionId::new(vec![0]), ArmPath::new(vec![1]), start..end)
            .expect("接收方占用了发送端的首个局部符号，必须重命名");
        assert_ne!(remap.get(wide), wide);
        assert_ne!(remap.get(choice), choice);
        let owner = receiver.new_logical_arm(None);
        suffix.remap_symbols(Some(&remap), &HashMap::new(), &mut HashMap::new());
        receiver.import_slice_suffix(owner, suffix);
        let mut remapped_pool = pool.clone();
        remapped_pool.remap(&remap);
        receiver.remember_witness_pool(&remapped_pool);
        assert_eq!(receiver.shadow_witnesses.len_for_test(), 1);

        let goal = remap.exp(&goal);
        let before = z3_timeout::test_query_count();
        let (residual, _) = receiver.shadow_witnesses.compatible_inputs(&receiver.translate_exp(&goal), None).unwrap();
        assert_eq!(residual.get_bool_value(), Some(true));
        assert_eq!(receiver.check_sat_with(&goal, info), Sat);
        let mut model = Model::new(&receiver);
        assert_eq!(model.get_var(remap.get(wide)).unwrap().unwrap_exp(), wide_value);
        assert_eq!(model.get_var(remap.get(choice)).unwrap().unwrap_exp(), enum_value);
        assert_eq!(model.get_exp(&goal).unwrap().unwrap_exp(), Bool(true));
        assert_eq!(z3_timeout::test_query_count() - before, 0);
        drop(model);
        receiver.rollback_transaction(tx);
    });
}

#[test]
fn transaction_consumer_witness_survives_rollback_and_checks_rebound_target() {
    in_default_process("transaction_consumer_witness_survives_rollback_and_checks_rebound_target", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let word = solver.declare_bitvector(8, info);
        let eq = |value| Eq(Box::new(Var(word)), Box::new(smtlib::bits64(value, 8)));
        let first = solver.start_transaction();
        assert_eq!(solver.check_sat_with(&eq(37), info), Sat);
        solver.rollback_transaction(first);
        assert_eq!(solver.shadow_witnesses.len_for_test(), 1);
        let second = solver.start_transaction_with_guard(Some(eq(37)));
        let before = z3_timeout::test_query_count();
        let g = Or(Box::new(eq(53)), Box::new(eq(37)));
        let goal = Not(Box::new(Or(Box::new(Not(Box::new(g))), Box::new(eq(19)))));
        assert_eq!(solver.check_sat_with(&goal, info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 0);
        solver.rollback_transaction(second);

        solver.add(Def::DefineConst(word, smtlib::bits64(53, 8)));
        let point = checkpoint(&mut solver);
        let other = Context::new(Config::new());
        let mut restored = Solver::<B64>::from_checkpoint(&other, point);
        assert_eq!(restored.shadow_witnesses.len_for_test(), 0);
        assert_eq!(restored.check_sat_with(&eq(37), info), Unsat);
        assert!(!restored.has_stashed_model());
    });
}

#[test]
fn native_query_lowers_nested_zero_remainder_under_active_divisor_domain() {
    in_default_process("native_query_lowers_nested_zero_remainder_under_active_divisor_domain", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let dividend = solver.declare_bitvector(16, info);
        let divisor = solver.declare_bitvector(16, info);
        let flag = solver.declare_const(Ty::Bool, info);
        let bv = |value| Box::new(smtlib::bits64(value, 16));
        let fixed = Eq(Box::new(Var(divisor)), bv(8));
        let rem = Eq(Box::new(Bvsrem(Box::new(Var(dividend)), Box::new(Var(divisor)))), bv(0));
        let goal = Eq(Box::new(Var(flag)), Box::new(Not(Box::new(rem))));
        let original = solver.translate_exp(&goal);
        let before = z3_timeout::test_query_count();
        solver.assert(fixed);
        solver.assert(goal);
        let actual = unsafe {
            let z3 = ctx.z3_ctx;
            let assertions = Z3_solver_get_assertions(z3, solver.z3_solver);
            Z3_ast_vector_inc_ref(z3, assertions);
            assert_eq!(Z3_ast_vector_size(z3, assertions), 2);
            let target = witness_shadow::owned_ast(&ctx, Z3_ast_vector_get(z3, assertions, 1));
            Z3_ast_vector_dec_ref(z3, assertions);
            target
        };
        let flag = solver.translate_exp(&Var(flag));
        let dividend = solver.translate_exp(&Var(dividend));
        let low_zero = dividend.extract(2, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 3, 0));
        assert_eq!(actual.z3_ast, flag.mk_eq(&low_zero.mk_not()).z3_ast);
        for (value, side, expected) in [(0xfff8, false, true), (0xfff9, true, true), (24, true, false)] {
            let actual = actual
                .substitute_and_simplify(&[
                    (dividend.clone(), Ast::mk_bv_u64(&ctx, 16, value)),
                    (flag.clone(), Ast::mk_bool(&ctx, side)),
                ])
                .unwrap();
            assert_eq!(actual.get_bool_value(), Some(expected));
        }
        let without_domain = Solver::<B64>::new(&ctx);
        let query = without_domain.query_from_assertions(&[original.z3_ast]).unwrap();
        unsafe {
            let z3 = ctx.z3_ctx;
            let assertions = Z3_solver_get_assertions(z3, query.z3_solver);
            Z3_ast_vector_inc_ref(z3, assertions);
            assert_eq!(Z3_ast_vector_size(z3, assertions), 1);
            assert_eq!(Z3_ast_vector_get(z3, assertions, 0), original.z3_ast);
            Z3_ast_vector_dec_ref(z3, assertions);
        }
        assert_eq!(z3_timeout::test_query_count() - before, 0);
    });
}

#[test]
fn native_zero_remainder_uses_only_the_current_divisor_scope() {
    in_default_process("native_zero_remainder_uses_only_the_current_divisor_scope", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_bitvector(16, info);
        let d = solver.declare_bitvector(16, info);
        let bv = |value| Box::new(smtlib::bits64(value, 16));
        let zero_remainder = Eq(Box::new(Bvsrem(Box::new(Var(x)), Box::new(Var(d)))), bv(0));
        let native = solver.z3_solver;

        for (dividend, cases) in [(4, &[(8, Unsat, 3), (2, Sat, 1)][..]), (i16::MIN as u16 as u64, &[(8, Sat, 3)])] {
            let outer = solver.start_transaction_with_guard(Some(Eq(Box::new(Var(x)), bv(dividend))));
            for &(divisor, ref expected, low_width) in cases {
                let inner = solver.start_transaction_with_guard(Some(Eq(Box::new(Var(d)), bv(divisor))));
                let original = solver.translate_exp(&zero_remainder);
                let lowered = unsafe {
                    rewrite::narrow::lower_with_prefix(&ctx, &[original.z3_ast], solver.native_assertion_asts())
                        .unwrap()
                        .pop()
                        .unwrap()
                };
                let low = solver.translate_exp(&Var(x)).extract(low_width - 1, 0);
                assert_eq!(lowered.z3_ast, low.mk_eq(&Ast::mk_bv_u64(&ctx, low_width, 0)).z3_ast);
                assert_eq!(&solver.check_sat_with(&zero_remainder, info), expected);
                assert_eq!(z3_timeout::last_solver_query().0, native as usize);
                solver.rollback_transaction(inner);
            }
            solver.rollback_transaction(outer);
        }
    });
}

#[test]
fn native_zero_remainder_keeps_prefix_rewrites_out_of_the_context_cache() {
    in_default_process("native_zero_remainder_keeps_prefix_rewrites_out_of_the_context_cache", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_bitvector(8, info);
        let d = solver.declare_bitvector(8, info);
        let x = solver.translate_exp(&Var(x));
        let d = solver.translate_exp(&Var(d));
        let bound = d.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 8));
        let remainder = x.mk_bvurem(&d).mk_eq(&Ast::mk_bv_u64(&ctx, 8, 0));
        let wide = x.zero_extend(120).mk_bvule(&Ast::mk_bv_u64(&ctx, 128, 42));
        let root = remainder.mk_and(&wide);
        let roots = [root.z3_ast];
        let prefix = [bound.z3_ast];
        let rewritten = finite_domain::singleton::lower_zero_remainders(&ctx, &roots, prefix).unwrap();
        let hits = || rewrite::diagnostics()["effective-width"].as_u64().unwrap();
        let before = hits();
        assert!(unsafe { rewrite::narrow::lower_with_prefix(&ctx, &roots, prefix) }.is_some());
        let after = hits();
        assert!(after > before, "临时改写仍应执行位宽缩窄");
        assert!(unsafe { rewrite::narrow::lower(&ctx, &[rewritten[0].z3_ast]) }.is_some());
        assert!(hits() > after, "临时改写的缩窄结果不能进入上下文缓存");
    });
}

#[test]
fn checkpoint_lowers_shared_remainder_dag_once() {
    in_default_process("checkpoint_lowers_shared_remainder_dag_once", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_bitvector(8, info);
        let d = solver.declare_bitvector(8, info);
        let bv = |v| Box::new(smtlib::bits64(v, 8));
        solver.assert(Eq(Box::new(Var(d)), bv(8)));
        let rem = Eq(Box::new(Bvurem(Box::new(Var(x)), Box::new(Var(d)))), bv(0));
        let wide = Bvule(Box::new(ZeroExtend(120, Box::new(Var(x)))), Box::new(crate::primop_util::smt_i128(42)));
        let goal = And(Box::new(rem), Box::new(wide));
        for _ in 0..4 {
            solver.assert(goal.clone());
        }
        let point = checkpoint(&mut solver);
        let other = Context::new(Config::new());
        let hits = || rewrite::diagnostics()["effective-width"].as_u64().unwrap();
        let before = hits();
        let mut restored = Solver::from_checkpoint_for_scan(&other, point.clone()).unwrap();
        assert_eq!(hits() - before, 1, "检查点内四条断言共用一次位宽缩减");
        assert_eq!(restored.native_assertion_asts().count(), 5);
        let random_ctx = Context::new(Config::new());
        let before = hits();
        let mut random = Solver::from_randomized_witness_checkpoint(&random_ctx, point, 7);
        assert_eq!(hits() - before, 4, "固定种子的见证必须保持逐条改写顺序");
        assert_eq!(random.check_sat(info), Sat);
        assert_eq!(Model::new(&random).get_var(x).unwrap().unwrap_exp(), smtlib::bits64(16, 8));
        for (value, expected) in [(40, Sat), (41, Unsat), (48, Unsat)] {
            let condition = Eq(Box::new(Var(x)), bv(value));
            assert_eq!(restored.check_sat_with(&condition, info), expected);
            assert_eq!(random.check_sat_with(&condition, info), expected);
        }
    });
}

#[test]
fn checkpoint_scan_keeps_assertion_order_across_rebindings() {
    in_default_process("checkpoint_scan_keeps_assertion_order_across_rebindings", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::Bool, info);
        let y = solver.declare_const(Ty::Bool, info);
        let alias = solver.define_const(Var(x), info);
        solver.assert(Var(alias));
        checkpoint(&mut solver);
        solver.add(Def::DefineConst(alias, Var(y)));
        solver.assert(Not(Box::new(Var(alias))));
        let other = Context::new(Config::new());
        let mut restored = Solver::from_checkpoint_for_scan(&other, checkpoint(&mut solver)).unwrap();
        // 旧断言仍指向 x，新断言才使用 y。检查保留的原式和实际提交给 Z3 的顺序。
        let first = restored.translate_exp(&Var(x));
        let second = restored.translate_exp(&Not(Box::new(Var(y))));
        let expected = [first.z3_ast, second.z3_ast];
        assert_eq!(restored.native_assertion_asts().collect::<Vec<_>>(), expected);
        unsafe {
            let z3 = other.z3_ctx;
            let installed = sat::AstVector::retain(z3, Z3_solver_get_assertions(z3, restored.z3_solver));
            assert_eq!(Z3_ast_vector_size(z3, installed.1), 2);
            assert_eq!([0, 1].map(|i| Z3_ast_vector_get(z3, installed.1, i)), expected);
        }
        assert_eq!(restored.check_sat(info), Sat);
        let mut model = Model::new(&restored);
        assert_eq!(model.get_var(x).unwrap().unwrap_exp(), Bool(true));
        assert_eq!(model.get_var(y).unwrap().unwrap_exp(), Bool(false));
    });
}

#[test]
fn checkpoint_scan_discards_interrupted_replay() {
    in_default_process("checkpoint_scan_discards_interrupted_replay", || {
        use crate::executor::program_control::stop_after_checks;
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let flag = solver.declare_const(Ty::Bool, info);
        solver.assert(Var(flag));
        solver.assert(Not(Box::new(Var(flag))));
        let point = checkpoint(&mut solver);
        let other = Context::new(Config::new());
        // 覆盖创建前、事件重放中和批量安装断言时的停止。
        for checks in [0, 3, 8] {
            let result = stop_after_checks(checks, || Solver::from_checkpoint_for_scan(&other, point.clone()));
            assert!(matches!(result, Err(SmtError::ProgramStopped)), "停止前检查次数为 {checks}");
        }
        let mut restored = Solver::from_checkpoint_for_scan(&other, point).unwrap();
        assert_eq!(restored.native_assertion_asts().count(), 2);
        assert_eq!(restored.check_sat(info), Unsat);
    });
}

#[test]
fn native_zero_remainder_batch_visits_only_new_prefix_assertions() {
    in_default_process("native_zero_remainder_batch_visits_only_new_prefix_assertions", || {
        use finite_domain::singleton::DivisorDomains;

        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_bitvector(8, info);
        let d = solver.declare_bitvector(8, info);
        let x = solver.translate_exp(&Var(x));
        let d = solver.translate_exp(&Var(d));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let two = d.mk_eq(&bv(2));
        let choices = two.mk_or(&d.mk_eq(&bv(8)));
        let remainder = x.mk_bvurem(&d).mk_eq(&bv(0));
        let mut domains = DivisorDomains::default();
        let comparison = x.mk_bvult(&d);
        let mut reads = 0;
        let interrupted = z3_timeout::with_interruptible_timeout(Duration::from_secs(60), || unsafe {
            rewrite::narrow::lower_in_batch(&ctx, remainder.z3_ast, &mut domains, |first| {
                assert_eq!(first, 0);
                [comparison.z3_ast, choices.z3_ast].into_iter().inspect(|_| {
                    reads += 1;
                    z3_timeout::expire_soft_deadline_for_test();
                })
            })
        });
        assert!(interrupted.is_none());
        assert_eq!(reads, 1, "比较式也必须响应软时限，不能继续读取后续前缀");
        let mut prefix = vec![choices.z3_ast];
        let mut scanned = 0;
        let mut install = |root: &Ast| {
            let lowered = unsafe {
                rewrite::narrow::lower_in_batch(&ctx, root.z3_ast, &mut domains, |first| {
                    prefix[first..].iter().copied().inspect(|_| scanned += 1)
                })
            };
            prefix.push(root.z3_ast);
            (lowered, scanned)
        };

        let (first, scanned) = install(&remainder);
        let first = first.unwrap();
        assert_eq!(scanned, 1);
        let (repeat, scanned) = install(&remainder);
        assert_eq!(repeat.unwrap().z3_ast, first.z3_ast);
        assert_eq!(scanned, 1);
        let (bound, scanned) = install(&two);
        assert!(bound.is_none());
        assert_eq!(scanned, 1);
        let (narrowed, scanned) = install(&remainder);
        assert_eq!(narrowed.unwrap().z3_ast, x.extract(0, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 0)).z3_ast);
        assert_eq!(scanned, 2);
    });
}

#[test]
fn entry_branch_repairs_the_prefix_of_a_negated_disjunction() {
    in_default_process("entry_branch_repairs_the_prefix_of_a_negated_disjunction", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let word = solver.declare_bitvector(8, info);
        let tag = solver.declare_bitvector(8, info);
        let flag = solver.declare_const(Ty::Bool, info);
        let eq = |sym, value| Box::new(Eq(Box::new(Var(sym)), Box::new(smtlib::bits64(value, 8))));
        let premise = Eq(Box::new(Var(flag)), eq(word, 0));
        solver.assert(premise.clone());
        solver.remember_witness_inputs(&[
            (word, ConstantValue::Bv64(8, 0)),
            (tag, ConstantValue::Bv64(8, 0)),
            (flag, ConstantValue::Bool(true)),
        ]);
        let guards = Box::new(Or(eq(word, 1), eq(word, 2)));
        let target = Not(Box::new(Or(Box::new(Not(guards)), eq(tag, 7))));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&target, info, false), Some(Sat));
        assert_eq!(z3_timeout::test_query_count() - before, 0);
        for expected in [*eq(word, 1), *eq(tag, 0), Not(Box::new(Var(flag))), premise, target] {
            assert_eq!(solver.cached_bool_value(&expected).unwrap(), Some(true));
        }
    });
}

fn flat_query_prefix(solver: &mut Solver<B64>, info: SourceLoc) -> Sym {
    let first = solver.declare_bitvector(16, info);
    solver.assert_eq(Var(first), smtlib::bits64(513, 16));
    for value in 0..704 {
        let symbol = solver.declare_bitvector(16, info);
        solver.assert_eq(Var(symbol), smtlib::bits64(value, 16));
    }
    first
}

fn flat_query_choices(solver: &mut Solver<B64>, info: SourceLoc) -> ([Sym; 4], [Sym; 4]) {
    let short = std::array::from_fn(|_| solver.declare_const(Ty::Bool, info));
    let long = std::array::from_fn(|_| solver.declare_bitvector(8, info));
    // 把较贵的项放到前面，要求按 DAG 大小选择试片。
    let disjunction = long
        .iter()
        .map(|&symbol| Eq(Box::new(Var(symbol)), Box::new(smtlib::bits64(42, 8))))
        .chain(short.map(Var))
        .reduce(|lhs, rhs| Or(Box::new(lhs), Box::new(rhs)))
        .unwrap();
    solver.assert(disjunction);
    (short, long)
}

#[cfg(has_bitwuzla)]
#[test]
fn bitwuzla_field_slice_reuses_only_matching_equalities_and_retracts_the_target() {
    if !query::tests::backend_child(
        "smt::query_tests::bitwuzla_field_slice_reuses_only_matching_equalities_and_retracts_the_target",
    ) || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    flat_query_prefix(&mut solver, info);
    let inputs: [Sym; 4] = std::array::from_fn(|_| solver.declare_bitvector(8, info));
    let flag = solver.declare_const(Ty::Bool, info);
    let before = bitwuzla::TEST_SESSIONS.get();
    // 改变首次出现顺序会改变等值试片的配对，旧配对和新取值冲突。
    for (order, positive, sessions) in [([0, 1, 2, 3], true, 1), ([0, 1, 2, 3], false, 1), ([0, 2, 1, 3], true, 2)] {
        let [a, b, c, d] = order.map(|i| inputs[i]);
        let pair = |x, y| Bvule(Box::new(Var(x)), Box::new(Var(y)));
        let mut terms = vec![pair(a, b), pair(c, d)];
        for (sym, value) in [(a, 1), (b, 2), (c, 1), (d, 2)] {
            terms.push(Eq(Box::new(Extract(5, 2, Box::new(Var(sym)))), Box::new(smtlib::bits64(value, 4))));
        }
        terms.push(if positive { Var(flag) } else { Not(Box::new(Var(flag))) });
        let targets: Vec<_> = terms.iter().map(|t| solver.translate_exp(t)).collect();
        let roots: Vec<_> = targets.iter().map(|t| t.z3_ast).collect();
        let result = solver.flat_query(&roots, 0, &[], None, info, query::FlatQueryMode::Complete).unwrap();
        assert!(matches!(result, Some(query::FlatQuery::VerifiedSat)));
        for term in terms {
            assert_eq!(solver.cached_bool_value(&term).unwrap(), Some(true));
        }
        assert_eq!(bitwuzla::TEST_SESSIONS.get() - before, sessions);
    }
}

#[cfg(has_bitwuzla)]
#[test]
fn bitwuzla_input_trial_releases_definitions_and_never_refutes_the_original() {
    if !query::tests::backend_child(
        "smt::query_tests::bitwuzla_input_trial_releases_definitions_and_never_refutes_the_original",
    ) || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    for (stale, reject) in [(false, false), (true, false), (false, true)] {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        let inputs: [Sym; 4] = std::array::from_fn(|_| solver.declare_bitvector(8, info));
        let x = solver.declare_bitvector(8, info);
        let y = solver.declare_bitvector(8, info);
        let mut seed = vec![(x, ConstantValue::Bv64(8, 0)), (y, ConstantValue::Bv64(8, 1))];
        solver.assert_eq(Var(y), Bvadd(Box::new(Var(x)), Box::new(smtlib::bits64(1, 8))));
        for (i, &input) in inputs.iter().enumerate() {
            solver.assert_eq(Extract(5, 2, Box::new(Var(input))), smtlib::bits64(i as u64, 4));
            let value = if stale { 0 } else { (i as u64) << 2 };
            seed.push((input, ConstantValue::Bv64(8, value)));
        }
        for pair in inputs.chunks_exact(2) {
            solver.assert(Bvule(Box::new(Var(pair[0])), Box::new(Var(pair[1]))));
        }
        solver.remember_witness_inputs(&seed);
        let new_x = Eq(Box::new(Var(x)), Box::new(smtlib::bits64(7, 8)));
        let goal = solver.translate_exp(&new_x);
        let original = if reject { goal.mk_not() } else { goal.clone() };
        let result =
            solver.flat_query(&[goal.z3_ast], 0, &[], Some(&original), info, query::FlatQueryMode::Complete).unwrap();
        if stale || reject {
            let Some(query::FlatQuery::Complete(q)) = result else {
                panic!("加强试片失败后仍须保留完整查询")
            };
            assert!(!solver.has_stashed_model());
            assert_eq!(q.check_lowered(SmtOperation::CheckSat, &[], info).unwrap(), Z3_L_TRUE);
            if reject {
                // 降低后的目标可满足，但该见证违反化简前的目标，完整查询也不得发布。
                let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    q.record_complete_sat(&mut solver, &[goal.z3_ast], &[], Some(&original))
                }))
                .expect_err("必须拒绝不满足原始目标的见证");
                assert_eq!(failure.downcast_ref::<&str>(), Some(&"完整查询的求解模型未通过原式验真"));
                assert!(!solver.has_stashed_model());
                assert!(!solver.last_check_was_sat());
            }
        } else {
            assert!(matches!(result, Some(query::FlatQuery::VerifiedSat)));
            assert_eq!(solver.cached_bool_value(&new_x).unwrap(), Some(true));
            assert_eq!(Model::new(&solver).get_var(y).unwrap().unwrap_exp(), smtlib::bits64(8, 8));
        }
    }
}

#[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
#[test]
fn bitwuzla_exhausted_field_trial_still_allows_the_proof() {
    if !query::tests::backend_child("smt::query_tests::bitwuzla_exhausted_field_trial_still_allows_the_proof")
        || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    let info = SourceLoc::unknown();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    flat_query_prefix(&mut solver, info);
    let inputs: [Sym; 4] = std::array::from_fn(|_| solver.declare_bitvector(8, info));
    for &input in &inputs {
        solver.assert_eq(Extract(5, 2, Box::new(Var(input))), smtlib::bits64(3, 4));
    }
    for pair in inputs.chunks_exact(2) {
        solver.assert(Bvule(Box::new(Var(pair[0])), Box::new(Var(pair[1]))));
    }
    // 占满整式竞速的额度，强制在同一线程上依次试取见证和反证。
    let permits: Vec<_> = (0..query::HEAVY_QUERY_CAPACITY).map(|_| query::HEAVY_QUERIES.acquire().unwrap()).collect();
    let flag = solver.declare_const(Ty::Bool, info);
    let term = solver.translate_exp(&Var(flag));
    let neg = term.mk_not();
    let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(2), info);
    let before = z3_timeout::path_smt_stats();
    sat::TEST_WAIT_FOR_DEADLINE.set(true);
    let result = z3_timeout::with_query_deadline(deadline, || {
        solver.flat_query(&[term.z3_ast, neg.z3_ast], 0, &[], None, info, query::FlatQueryMode::Complete)
    });
    drop(permits);
    assert!(!sat::TEST_WAIT_FOR_DEADLINE.get());
    assert!(matches!(result, Ok(Some(query::FlatQuery::ProvenUnsat))));
    assert_eq!(z3_timeout::path_smt_stats().timeouts, before.timeouts);
    assert!(solver.bitwuzla_trial.is_none());
}

#[test]
fn flat_query_rejects_exhausted_bitvector_domains_without_native_search() {
    if !query::tests::backend_child(
        "smt::query_tests::flat_query_rejects_exhausted_bitvector_domains_without_native_search",
    ) {
        return;
    }
    let info = SourceLoc::unknown();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    flat_query_prefix(&mut solver, info);
    let x = solver.declare_bitvector(16, info);
    let y = solver.declare_bitvector(16, info);
    let guard = solver.declare_const(Ty::Bool, info);
    for width in [1, 2, 3] {
        let expr = |word| Extract(width + 1, 2, Box::new(Var(word)));
        let exclude = |word, n| {
            let field = Box::new(expr(word));
            let value = Box::new(smtlib::bits64(n, width));
            if n % 2 == 0 {
                Not(Box::new(Eq(field, value)))
            } else {
                Neq(value, field)
            }
        };
        let last = (1 << width) - 1;
        let common = (0..last).map(|n| exclude(x, n)).reduce(|a, b| And(Box::new(a), Box::new(b))).unwrap();
        let common = solver.translate_exp(&common);
        for (final_term, dead) in [
            (exclude(x, last), true),
            (exclude(x, 0), false),
            (exclude(y, last), false),
            (Or(Box::new(Var(guard)), Box::new(exclude(x, last))), false),
            (Not(Box::new(exclude(x, last))), false),
        ] {
            let final_term = solver.translate_exp(&final_term);
            let before = z3_timeout::test_query_count();
            let result = solver
                .flat_query(&[common.z3_ast, final_term.z3_ast], 1, &[], None, info, query::FlatQueryMode::Complete)
                .unwrap();
            assert_eq!(z3_timeout::test_query_count(), before);
            if dead {
                assert!(matches!(result, Some(query::FlatQuery::ProvenUnsat)));
            } else {
                let Some(query::FlatQuery::Complete(q)) = result else {
                    panic!("未穷尽取值时必须保留整式")
                };
                assert_eq!(q.check_lowered(SmtOperation::CheckSat, &[], info).unwrap(), Z3_L_TRUE);
            }
        }
    }
}

#[test]
fn field_slice_only_delivers_verified_models() {
    if !query::tests::backend_child("smt::query_tests::field_slice_only_delivers_verified_models") {
        return;
    }
    for (opposite, reject) in [(false, false), (true, false), (false, true)] {
        for mode in [query::FlatQueryMode::AllowSlices, query::FlatQueryMode::Complete] {
            let ctx = Context::new(Config::new());
            let info = SourceLoc::unknown();
            let mut solver = Solver::<B64>::new(&ctx);
            flat_query_prefix(&mut solver, info);
            let left = solver.declare_bitvector(8, info);
            let right = solver.declare_bitvector(8, info);
            let next_left = solver.declare_bitvector(8, info);
            let next_right = solver.declare_bitvector(8, info);
            let field = |id| Extract(5, 2, Box::new(Var(id)));
            let value = |id, n| Eq(Box::new(field(id)), Box::new(smtlib::bits64(n, 4)));
            let pair = |l, r| Bvule(Box::new(Var(l)), Box::new(Var(r)));
            let both = |a, b| And(Box::new(a), Box::new(b));
            let premise = both(
                both(value(left, 3), value(right, 4)),
                both(value(next_left, if opposite { 5 } else { 3 }), value(next_right, 4)),
            );
            let goal = both(both(pair(left, right), pair(next_left, next_right)), premise);
            let target = solver.translate_exp(&goal);
            let original = if reject { target.mk_not() } else { target.clone() };
            let before = z3_timeout::test_query_count();
            let result = solver.flat_query(&[target.z3_ast], 0, &[], Some(&original), info, mode).unwrap();
            assert_eq!(z3_timeout::test_query_count() - before, 1);
            if opposite || reject {
                assert!(matches!(result, Some(query::FlatQuery::Complete(_))));
                assert!(!solver.has_stashed_model());
            } else {
                assert!(matches!(result, Some(query::FlatQuery::VerifiedSat)));
                assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(true));
                assert_eq!(solver.cached_bool_value(&entry_eq(Var(left), Var(next_left))).unwrap(), Some(true));
            }
            // 矛盾分散在两个断言中，预处理应在扫描守卫之前将别名消去。
            let alias = solver.declare_const(Ty::Bool, info);
            let flag = solver.translate_exp(&Var(alias));
            let neg = flag.mk_not();
            let contradicted = solver
                .flat_query(
                    &[target.z3_ast, flag.z3_ast, neg.z3_ast],
                    0,
                    &[],
                    None,
                    info,
                    query::FlatQueryMode::Complete,
                )
                .unwrap();
            assert!(matches!(contradicted, Some(query::FlatQuery::ProvenUnsat)));
            // 见证中的相等关系不得改变后续查询的可达域。
            let distinct = Neq(Box::new(Var(left)), Box::new(Var(next_left)));
            assert_eq!(solver.check_sat_with(&And(Box::new(goal), Box::new(distinct)), info), Sat);
        }
    }
}

#[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
#[test]
fn bitwuzla_complete_search_checks_the_original_after_a_failed_field_slice() {
    if !query::tests::backend_child(
        "smt::query_tests::bitwuzla_complete_search_checks_the_original_after_a_failed_field_slice",
    ) || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    let info = SourceLoc::unknown();
    z3_timeout::enable_native_check_count();
    for reject in [false, true] {
        let before = z3_timeout::native_check_count();
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let prefix = flat_query_prefix(&mut solver, info);
        // 用途相同的四个输入必须取互异的位域值。等值试片无解，整式却有解。
        let inputs: [Sym; 4] = std::array::from_fn(|_| solver.declare_bitvector(8, info));
        for (n, &input) in inputs.iter().enumerate() {
            solver.assert(Eq(Box::new(Extract(5, 2, Box::new(Var(input)))), Box::new(smtlib::bits64(n as u64, 4))));
        }
        for pair in inputs.chunks_exact(2) {
            solver.assert(Bvule(Box::new(Var(pair[0])), Box::new(Var(pair[1]))));
        }
        let original = Ast::mk_bool(&ctx, !reject);
        let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(30), info);
        let result = z3_timeout::with_query_deadline(deadline, || {
            solver.flat_query(&[], 0, &[], Some(&original), info, query::FlatQueryMode::Complete)
        })
        .unwrap();
        if reject {
            assert!(matches!(result, Some(query::FlatQuery::Complete(_))));
            assert!(!solver.has_stashed_model());
        } else {
            assert!(matches!(result, Some(query::FlatQuery::VerifiedSat)));
            assert_eq!(Model::new(&solver).get_var(prefix).unwrap().unwrap_exp(), smtlib::bits64(513, 16));
            assert_eq!(
                solver.cached_bool_value(&Neq(Box::new(Var(inputs[0])), Box::new(Var(inputs[2])))).unwrap(),
                Some(true)
            );
        }
        assert_eq!(z3_timeout::native_check_count() - before, 2, "首个加强试片和并行整式各检查一次");
        assert_eq!(query::HEAVY_QUERIES.active(), 0);
    }
}

#[test]
fn shared_field_choice_requires_a_complete_witness() {
    if !query::tests::backend_child("smt::query_tests::shared_field_choice_requires_a_complete_witness") {
        return;
    }
    for (reject, conflict) in [(false, false), (true, false), (false, true)] {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        let selector = solver.declare_bitvector(8, info);
        let field = |id, n| Eq(Box::new(Extract(5, 2, Box::new(Var(id)))), Box::new(smtlib::bits64(n, 4)));
        let choice = field(selector, 7);
        // 相同用途的输入必须取不同值，首个等值试片无解。公用析取项能同时满足多个子句。
        for n in 0..4 {
            let input = solver.declare_bitvector(8, info);
            let other = solver.declare_bitvector(8, info);
            solver.assert(field(input, n));
            solver.assert(Or(Box::new(choice.clone()), Box::new(Bvule(Box::new(Var(input)), Box::new(Var(other))))));
        }
        // 不含位域等式的独立析取不参与取值选择，数量超过候选子句也不应稀释覆盖率。
        for _ in 0..6 {
            let a = solver.declare_const(Ty::Bool, info);
            let b = solver.declare_const(Ty::Bool, info);
            solver.assert(Or(Box::new(Var(a)), Box::new(Var(b))));
        }
        if conflict {
            // 位域试片不能证明矛盾。两个等价守卫必须相异时，应先在原式上反证。
            let x = solver.declare_bitvector(8, info);
            let y = solver.declare_bitvector(8, info);
            let flag = solver.declare_const(Ty::Bool, info);
            let guard = |a, b| Or(Box::new(Var(flag)), Box::new(Bvule(Box::new(a), Box::new(b))));
            let g = guard(Var(x), Var(y));
            let h = guard(Bvnot(Box::new(Var(y))), Bvnot(Box::new(Var(x))));
            let extra = solver.declare_const(Ty::Bool, info);
            solver.assert(Neq(Box::new(g.clone()), Box::new(h.clone())));
            let both = And(Box::new(g.clone()), Box::new(h.clone()));
            let neither = And(Box::new(Not(Box::new(g))), Box::new(Not(Box::new(h))));
            solver.assert(Or(Box::new(Var(extra)), Box::new(Or(Box::new(both), Box::new(neither)))));
        }
        let before = z3_timeout::test_query_count();
        let original = Ast::mk_bool(&ctx, !reject);
        let result = solver.flat_query(&[], 0, &[], Some(&original), info, query::FlatQueryMode::AllowSlices).unwrap();
        if conflict {
            assert!(matches!(result, Some(query::FlatQuery::ProvenUnsat)));
            assert!(!solver.has_stashed_model());
            // 等值试片、无引理布尔检查、带等价假设的取核和一次等价证明，之后无需再试位域。
            assert_eq!(z3_timeout::test_query_count() - before, 4);
            continue;
        }
        if reject {
            assert!(matches!(result, Some(query::FlatQuery::Complete(_))));
            assert!(!solver.has_stashed_model());
        } else {
            assert!(matches!(result, Some(query::FlatQuery::VerifiedSat)));
            assert_eq!(solver.cached_bool_value(&choice).unwrap(), Some(true));
        }
        assert_eq!(solver.check_sat_with(&Not(Box::new(choice)), info), Sat);
    }
}

#[test]
fn large_positive_disjunction_delivers_the_first_verified_slice() {
    in_default_process("large_positive_disjunction_delivers_the_first_verified_slice", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let prefix = flat_query_prefix(&mut solver, info);
        let (short, _) = flat_query_choices(&mut solver, info);
        let guard = solver.declare_const(Ty::Bool, info);
        let buffered = solver.declare_const(Ty::Bool, info);
        let target = solver.declare_const(Ty::Bool, info);
        let tx = solver.start_transaction_with_guard(Some(Var(guard)));
        solver.assert(Var(buffered));
        let goal = Not(Box::new(Not(Box::new(Var(target)))));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with(&goal, info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 1);
        assert_ne!(z3_timeout::last_solver_query().0, solver.z3_solver as usize);
        assert_eq!(z3_timeout::last_solver_query().1, 0);
        let mut model = Model::new(&solver);
        assert_eq!(model.get_var(prefix).unwrap().unwrap_exp(), smtlib::bits64(513, 16));
        for symbol in [short[0], guard, buffered, target] {
            assert_eq!(model.get_var(symbol).unwrap().unwrap_exp(), Bool(true));
        }
        drop(model);
        solver.rollback_transaction(tx);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(guard))), info), Sat);
    });
}

#[test]
fn flat_query_verifies_a_slice_with_original_enum_values() {
    in_default_process("flat_query_verifies_a_slice_with_original_enum_values", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        let enum_id = solver.get_enum(Name::from_u32(99), 9);
        let choice = solver.declare_const(Ty::Enum(enum_id), info);
        let label = |member| Enum(EnumMember { enum_id, member });
        let target = (1..=8)
            .map(|member| entry_eq(Var(choice), label(member)))
            .reduce(|left, right| Or(Box::new(left), Box::new(right)))
            .unwrap();
        let target = solver.translate_exp(&target);
        let before = z3_timeout::test_query_count();
        let result = solver
            .flat_query(&[target.z3_ast], 0, &[], Some(&target), info, query::FlatQueryMode::AllowSlices)
            .unwrap();
        assert!(matches!(result, Some(query::FlatQuery::VerifiedSat)));
        assert_eq!(z3_timeout::test_query_count() - before, 1);
        assert_eq!(Model::new(&solver).get_var(choice).unwrap().unwrap_exp(), label(1));
    });
}

#[test]
fn flat_query_respects_global_unsat_core_enabled_after_context_creation() {
    in_default_process("flat_query_respects_global_unsat_core_enabled_after_context_creation", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        flat_query_choices(&mut solver, info);
        let target = solver.declare_const(Ty::Bool, info);

        assert!(!ctx.config.unsat_core);
        global_set_param_value("unsat_core", "true");
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with(&Var(target), info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 1);
        assert_eq!(z3_timeout::last_solver_query(), (solver.z3_solver as usize, 1));
    });
}

#[test]
fn flat_query_rejects_a_slice_that_does_not_satisfy_the_original_target() {
    in_default_process("flat_query_rejects_a_slice_that_does_not_satisfy_the_original_target", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        flat_query_choices(&mut solver, info);
        let target = solver.declare_const(Ty::Bool, info);
        let target = solver.translate_exp(&Var(target));
        // 模拟不等价的化简，确认满足试片的模型不能绕过对原始目标的核验。
        let original_target = target.mk_not();
        let before = z3_timeout::test_query_count();
        let result = solver
            .flat_query(&[target.z3_ast], 0, &[], Some(&original_target), info, query::FlatQueryMode::AllowSlices)
            .unwrap();
        assert!(matches!(result, Some(query::FlatQuery::Complete(_))));
        assert_eq!(z3_timeout::test_query_count() - before, 4);
        assert!(!solver.has_stashed_model());
    });
}

#[test]
fn exhausted_disjunction_slices_check_the_full_formula() {
    in_default_process("exhausted_disjunction_slices_check_the_full_formula", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (last_value, expected) in [(42, Sat), (41, Unsat)] {
            let mut solver = Solver::<B64>::new(&ctx);
            flat_query_prefix(&mut solver, info);
            let (short, long) = flat_query_choices(&mut solver, info);
            let tx = solver.start_transaction();
            for symbol in short {
                solver.assert(Not(Box::new(Var(symbol))));
            }
            for symbol in &long[..3] {
                solver.assert_eq(Var(*symbol), smtlib::bits64(41, 8));
            }
            solver.assert_eq(Var(long[3]), smtlib::bits64(last_value, 8));
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat(info), expected);
            assert_eq!(z3_timeout::test_query_count() - before, 5);
            assert_ne!(z3_timeout::last_solver_query().0, solver.z3_solver as usize);
            assert_eq!(z3_timeout::last_solver_query().1, 0);
            if last_value == 42 {
                let mut model = Model::new(&solver);
                assert_eq!(model.get_var(long[3]).unwrap().unwrap_exp(), smtlib::bits64(42, 8));
                for symbol in short {
                    assert_eq!(model.get_var(symbol).unwrap().unwrap_exp(), Bool(false));
                }
            }
            solver.rollback_transaction(tx);
        }
    });
}

#[test]
fn flat_query_leaves_small_array_and_quantified_queries_on_the_existing_path() {
    in_default_process("flat_query_leaves_small_array_and_quantified_queries_on_the_existing_path", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for theory in ["small", "array", "quantifier"] {
            let mut solver = Solver::<B64>::new(&ctx);
            if theory != "small" {
                flat_query_prefix(&mut solver, info);
            }
            flat_query_choices(&mut solver, info);
            if theory == "array" {
                let array_ty = Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8)));
                let a = solver.declare_const(array_ty.clone(), info);
                let b = solver.declare_const(array_ty, info);
                solver.assert_eq(Var(a), Var(b));
            }
            if theory == "quantifier" {
                unsafe {
                    let z3 = ctx.z3_ctx;
                    let sort = Z3_mk_bool_sort(z3);
                    let name = Z3_mk_string_symbol(z3, c"p".as_ptr());
                    let bound = witness_shadow::owned_ast(&ctx, Z3_mk_bound(z3, 0, sort));
                    let exists = Z3_mk_exists(z3, 0, 0, ptr::null(), 1, &sort, &name, bound.z3_ast);
                    solver.assert_native(witness_shadow::owned_ast(&ctx, exists));
                }
            }
            let target = solver.declare_const(Ty::Bool, info);
            assert_eq!(solver.check_sat_with(&Var(target), info), Sat);
            assert_eq!(z3_timeout::last_solver_query(), (solver.z3_solver as usize, 1), "{theory}");
        }
    });
}

#[test]
fn flat_query_lowers_large_free_bv_array_select_queries() {
    in_default_process("flat_query_lowers_large_free_bv_array_select_queries", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        let mem = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let addr = solver.declare_const(Ty::BitVec(8), info);
        let addr2 = solver.declare_const(Ty::BitVec(8), info);
        let read1 = Select(Box::new(Var(mem)), Box::new(Var(addr)));
        let read2 = Select(Box::new(Var(mem)), Box::new(Var(addr2)));
        let target = Eq(Box::new(read1.clone()), Box::new(Bits64(B64::new(0x5a, 8))));
        assert_eq!(solver.check_sat_with(&target, info), Sat);
        assert_ne!(z3_timeout::last_solver_query().0, solver.z3_solver as usize);
        let mut model = Model::new(&solver);
        assert_eq!(model.get_exp(&read1).unwrap().unwrap_exp(), Bits64(B64::new(0x5a, 8)));
        drop(model);

        // 同一数组、相等地址、不同读值必须判定为 Unsat。
        let unsat_target = And(
            Box::new(Eq(Box::new(Var(addr)), Box::new(Var(addr2)))),
            Box::new(And(
                Box::new(Eq(Box::new(read1), Box::new(Bits64(B64::new(0x5a, 8))))),
                Box::new(Eq(Box::new(read2), Box::new(Bits64(B64::new(0xa5, 8))))),
            )),
        );
        assert_eq!(solver.check_sat_with(&unsat_target, info), Unsat);
        assert_ne!(z3_timeout::last_solver_query().0, solver.z3_solver as usize);
    });
}

#[test]
fn flat_query_lowers_48_and_92_array_reads_and_restores_the_model() {
    in_default_process("flat_query_lowers_48_and_92_array_reads_and_restores_the_model", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for read_count in [48, 92] {
            let mut solver = Solver::<B64>::new(&ctx);
            flat_query_prefix(&mut solver, info);
            let mem = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
            let mut reads = Vec::new();
            for i in 0..read_count {
                let idx = solver.declare_bitvector(8, info);
                let read = Select(Box::new(Var(mem)), Box::new(Var(idx)));
                let expected = smtlib::bits64(i, 8);
                solver.assert_eq(read.clone(), expected.clone());
                reads.push((read, expected));
            }
            let target = solver.declare_const(Ty::Bool, info);
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with(&Var(target), info), Sat, "{read_count} 次读");
            assert_eq!(z3_timeout::test_query_count() - before, 1);
            assert_ne!(z3_timeout::last_solver_query().0, solver.z3_solver as usize, "{read_count} 次读");
            assert_eq!(z3_timeout::last_solver_query().1, 0);
            let mut model = Model::new(&solver);
            for (read, expected) in reads {
                assert_eq!(model.get_exp(&read).unwrap().unwrap_exp(), expected, "{read_count} 次读");
            }
        }
    });
}

#[test]
fn small_boolean_proof_reuses_incremental_solver_with_large_prefix() {
    in_default_process("small_boolean_proof_reuses_incremental_solver_with_large_prefix", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        flat_query_choices(&mut solver, info);
        let target = solver.declare_const(Ty::Bool, info);
        assert_eq!(solver.check_sat_with_for_bool(&Var(target), info), Sat);
        assert_eq!(z3_timeout::last_solver_query(), (solver.z3_solver as usize, 1));
    });
}

#[test]
fn small_region_boolean_proof_checks_a_large_disjunction_once() {
    in_default_process("small_region_boolean_proof_checks_a_large_disjunction_once", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (last_value, expected) in [(42, Sat), (41, Unsat)] {
            let mut solver = Solver::<B64>::new(&ctx);
            flat_query_prefix(&mut solver, info);
            let (short, long) = flat_query_choices(&mut solver, info);
            let flag = solver.declare_const(Ty::Bool, info);
            let guard = large_active_guard(&mut solver, info, Var(flag));
            let tx = solver.start_transaction();
            solver.assert(guard);
            // 关闭会被优先检查的四个试片，仅保留最后一个长析取项的两种结果。
            for symbol in short {
                solver.assert(Not(Box::new(Var(symbol))));
            }
            for &symbol in &long[..3] {
                solver.assert_eq(Var(symbol), smtlib::bits64(41, 8));
            }
            solver.assert_eq(Var(long[3]), smtlib::bits64(last_value, 8));
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_bool(&Var(flag), info), expected);
            assert_eq!(z3_timeout::test_query_count() - before, 1);
            assert_eq!(z3_timeout::last_solver_query().1, 0);
            assert!(solver.region_query.is_none());
            solver.rollback_transaction(tx);
        }
    });
}

#[test]
fn small_region_boolean_proof_lowers_a_large_native_guard() {
    in_default_process("small_region_boolean_proof_lowers_a_large_native_guard", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        let flag = solver.declare_const(Ty::Bool, info);
        let impossible = Not(Box::new(Var(flag)));
        let guard = large_active_guard(&mut solver, info, Var(flag));
        let tx = solver.start_transaction_with_guard(Some(guard));
        assert!(solver.transaction_assertions().is_empty());
        assert_eq!(unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) }, 1);
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_bool(&impossible, info), Unsat);
        assert_eq!(z3_timeout::test_query_count() - before, 1);
        assert_eq!(z3_timeout::last_solver_query().1, 0);
        assert!(solver.region_query.is_none());
        solver.rollback_transaction(tx);
        assert_eq!(unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) }, 0);
        assert_eq!(solver.check_sat_with_for_bool(&impossible, info), Sat);
    });
}

fn large_active_guard(solver: &mut Solver<B64>, info: SourceLoc, mut guard: Exp<Sym>) -> Exp<Sym> {
    for _ in 0..128 {
        let left = solver.declare_const(Ty::Bool, info);
        let right = solver.declare_const(Ty::Bool, info);
        guard = And(Box::new(Or(Box::new(Var(left)), Box::new(Var(right)))), Box::new(guard));
    }
    guard
}

#[test]
fn small_region_boolean_proof_lowers_a_large_active_guard() {
    in_default_process("small_region_boolean_proof_lowers_a_large_active_guard", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let prefix = flat_query_prefix(&mut solver, info);
        let choose = solver.declare_const(Ty::Bool, info);
        let field = solver.declare_bitvector(8, info);
        let buffered = solver.declare_const(Ty::Bool, info);
        let equals = |value| Eq(Box::new(Var(field)), Box::new(smtlib::bits64(value, 8)));
        let guard = Ite(Box::new(Var(choose)), Box::new(equals(17)), Box::new(equals(19)));
        let guard = large_active_guard(&mut solver, info, guard);
        let tx = solver.start_transaction();
        solver.assert(guard);
        solver.assert(Var(buffered));
        let impossible =
            Not(Box::new(Eq(Box::new(Extract(0, 0, Box::new(Var(field)))), Box::new(smtlib::bits64(1, 1)))));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_bool(&impossible, info), Unsat);
        assert_eq!(z3_timeout::test_query_count() - before, 1);
        assert!(solver.region_query.is_none(), "完整公式应直接降低，不构造逐层区域求解器");

        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_bool(&equals(19), info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 1);
        let mut model = Model::new(&solver);
        assert_eq!(model.get_var(prefix).unwrap().unwrap_exp(), smtlib::bits64(513, 16));
        assert_eq!(model.get_var(buffered).unwrap().unwrap_exp(), Bool(true));
        assert_eq!(model.get_var(choose).unwrap().unwrap_exp(), Bool(false));
        assert_eq!(model.get_var(field).unwrap().unwrap_exp(), smtlib::bits64(19, 8));
        drop(model);
        solver.rollback_transaction(tx);
        assert_eq!(solver.check_sat_with_for_bool(&impossible, info), Sat);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn z3_timeout_is_unlimited_without_configuration() {
    in_default_process("z3_timeout_is_unlimited_without_configuration", || {
        assert_eq!(configured_smt_operation_timeout(), None);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn z3_timeout_is_unlimited_with_explicit_none() {
    in_default_process("z3_timeout_is_unlimited_with_explicit_none", || {
        configure_z3_timeout(None);
        assert_eq!(configured_smt_operation_timeout(), None);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn z3_timeout_honors_explicit_positive_limit() {
    in_default_process("z3_timeout_honors_explicit_positive_limit", || {
        let limit = Duration::from_millis(123);
        configure_z3_timeout(Some(limit));
        assert_eq!(configured_smt_operation_timeout(), Some(limit));
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn z3_timeout_keeps_witness_prefix_refutation_and_flat_slices() {
    in_default_process("z3_timeout_keeps_witness_prefix_refutation_and_flat_slices", || {
        configure_z3_timeout(Some(Duration::from_secs(60)));
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let word = solver.declare_bitvector(8, info);
        let premise = Bvult(Box::new(Var(word)), Box::new(smtlib::bits64(10, 8)));
        solver.assert(premise);
        solver.remember_witness_inputs(&[(word, ConstantValue::Bv64(8, 0))]);
        let goal = Eq(Box::new(Var(word)), Box::new(smtlib::bits64(7, 8)));
        let before = test_query_count();
        assert_eq!(solver.check_sat_with(&goal, info), Sat);
        assert_eq!(test_query_count() - before, 0);
        assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(true));

        let word = solver.translate_exp(&Var(word));
        let small = word.mk_bvule(&Ast::mk_bv_u64(&ctx, 8, 7));
        let larger = word.mk_bvule(&Ast::mk_bv_u64(&ctx, 8, 15)).mk_and(&word.mk_bvuge(&Ast::mk_bv_u64(&ctx, 8, 0)));
        assert_eq!(solver.refute_prefix_arithmetic(&small.mk_and(&larger.mk_not()), &[], info), Some(Unsat));
        assert_eq!(test_query_count() - before, 1);

        flat_query_prefix(&mut solver, info);
        flat_query_choices(&mut solver, info);
        let result = solver.flat_query(&[], 0, &[], None, info, query::FlatQueryMode::AllowSlices).unwrap();
        assert!(matches!(result, Some(query::FlatQuery::VerifiedSat)));
        assert_eq!(test_query_count() - before, 2);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn z3_timeout_in_flat_slice_returns_the_interrupted_formula() {
    in_default_process("z3_timeout_in_flat_slice_returns_the_interrupted_formula", || {
        let limit = Duration::from_millis(150);
        configure_z3_timeout(Some(limit));
        let directory = std::env::temp_dir().join(format!("isla-flat-slice-timeout-{}", std::process::id()));
        configure_smt_timeout_dump(SmtTimeoutDumpConfig {
            directory: directory.clone(),
            action: SmtTimeoutAction::Silent,
            limit: 0,
            ..Default::default()
        });
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        let (short, _) = flat_query_choices(&mut solver, info);
        z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
        let Err(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) =
            solver.flat_query(&[], 0, &[], None, info, query::FlatQueryMode::AllowSlices)
        else {
            panic!("析取试片必须交付结构化的单次 SMT 超时");
        };
        assert_eq!(timeout.limit, limit);
        assert_eq!(timeout.operation, SmtOperation::CheckSat);
        assert_eq!(test_query_count(), 1);
        assert!(!solver.has_stashed_model());
        assert!(!directory.exists());
        assert!(!timeout.dump.is_materialized());
        assert_eq!(dump::TEST_NATIVE_DUMP_PRINTS.get(), 0);
        let mut names = crate::timeout::SmtDumpNames::default();
        names.insert_ir_name(0, "first_arm".to_owned());
        names.bind_symbol_to_ir_name(short[0].id, 0);
        let name = names.symbol_name(short[0].id);
        timeout.dump.configure_names(names);
        let text = timeout.dump.materialize().unwrap();
        assert_eq!(timeout.dump.materialize().unwrap(), text);
        assert_eq!(dump::TEST_NATIVE_DUMP_PRINTS.get(), 1);
        assert!(text.contains(&format!("(declare-fun {name} () Bool)")));
        let replay = Context::new(Config::new());
        let solver = parse_timeout_dump(&replay, &text);
        assert_eq!(unsafe { Z3_solver_check(replay.z3_ctx, solver.z3_solver) }, Z3_L_TRUE);
        let negated = format!("{text}\n(assert (not {name}))\n");
        let solver = parse_timeout_dump(&replay, &negated);
        assert_eq!(unsafe { Z3_solver_check(replay.z3_ctx, solver.z3_solver) }, Z3_L_FALSE);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn z3_timeout_exhausted_prefix_budget_skips_the_full_native_check() {
    in_default_process("z3_timeout_exhausted_prefix_budget_skips_the_full_native_check", || {
        let limit = Duration::from_millis(350);
        configure_z3_timeout(Some(limit));
        enable_native_check_count();
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let word = solver.declare_bitvector(8, info);
        let word = solver.translate_exp(&Var(word));
        let small = word.mk_bvule(&Ast::mk_bv_u64(&ctx, 8, 7));
        let large = word.mk_bvule(&Ast::mk_bv_u64(&ctx, 8, 15)).mk_and(&word.mk_bvuge(&Ast::mk_bv_u64(&ctx, 8, 0)));
        let deadline = z3_timeout::QueryDeadline::new(Instant::now(), limit, info);
        z3_timeout::with_query_deadline(deadline, || {
            assert_eq!(solver.refute_prefix_arithmetic(&small.mk_and(&large.mk_not()), &[], info), Some(Unsat));
            assert_eq!(native_check_count(), 1);
            std::thread::sleep(deadline.until.saturating_duration_since(Instant::now()));
            let Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) = solver.check_sat(info) else {
                panic!("完整检查必须拒绝已耗尽的查询预算");
            };
            assert_eq!(timeout.limit, limit);
            assert_eq!(timeout.operation, SmtOperation::CheckSat);
            assert_eq!(native_check_count(), 1);
        });
        assert_eq!(solver.check_sat(info), Sat);
        assert_eq!(native_check_count(), 2);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn z3_timeout_reinterrupts_a_native_check_after_early_cancellation() {
    in_default_process("z3_timeout_reinterrupts_a_native_check_after_early_cancellation", || {
        let limit = Duration::from_millis(100);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let target = entry_hard_target(&mut solver, info);
        solver.assert(target);
        z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
        z3_timeout::TEST_EXPECT_CHECK_CANCELED.set(true);
        let Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) = solver.check_sat_deadline(info, limit) else {
            panic!("原生检查应在早到取消之后再次被中断");
        };
        assert_eq!(timeout.limit, limit);
        assert_eq!(timeout.operation, SmtOperation::CheckSat);
        assert!(!z3_timeout::TEST_EXPECT_CHECK_CANCELED.get());
    });
}

fn floating_prefix(solver: &mut Solver<B64>) {
    let value = solver.declare_bitvector(32, SourceLoc::unknown());
    let float = FPUnary(smtlib::FPUnary::FromIEEE(8, 24), Box::new(Var(value)));
    solver.assert(Not(Box::new(FPUnary(smtlib::FPUnary::IsNaN, Box::new(float)))));
}

#[test]
fn region_query_keeps_original_assertions_after_depth_zero_unknown() {
    in_default_process("region_query_keeps_original_assertions_after_depth_zero_unknown", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let a = solver.declare_const(Ty::Bool, info);
        let x = solver.declare_bitvector(8, info);
        let y = solver.declare_bitvector(8, info);
        solver.assert(Var(a));
        solver.assert_eq(Bvmul(Box::new(Var(x)), Box::new(Var(y))), smtlib::bits64(127, 8));
        unsafe {
            let params = Z3_mk_params(ctx.z3_ctx);
            Z3_params_inc_ref(ctx.z3_ctx, params);
            // 主求解器在消去 a 后耗尽资源，区域查询使用独立的预算。
            Z3_params_set_uint(ctx.z3_ctx, params, Z3_mk_string_symbol(ctx.z3_ctx, c"rlimit".as_ptr()), 80);
            Z3_solver_set_params(ctx.z3_ctx, solver.z3_solver, params);
            Z3_params_dec_ref(ctx.z3_ctx, params);
            assert_eq!(Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver), 0);
        }
        let first = solver.check_sat(info);
        assert!(matches!(first, Error(SmtError::Z3Timeout(_))), "{first:?}");
        assert_eq!(z3_timeout::last_solver_query(), (solver.z3_solver as usize, 0));

        let tx = solver.start_transaction();
        assert_eq!(solver.check_sat_with_for_range(&Not(Box::new(Var(a))), info), Unsat);
        assert!(solver.region_query.is_some(), "必须经由区域辅助求解器检查");
        solver.rollback_transaction(tx);
    });
}

#[test]
fn heavy_arm_suffix_checks_do_not_accumulate_main_solver_search() {
    in_default_process("heavy_arm_suffix_checks_do_not_accumulate_main_solver_search", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&ctx);
        let guard = parent.declare_const(smtlib::Ty::Bool, info);
        let input = parent.declare_bitvector(16, info);
        let divisor = parent.declare_bitvector(16, info);
        let word = |n| smtlib::bits64(n, 16);
        parent.assert_eq(Var(input), word(100));
        parent.assert_eq(Var(divisor), word(2));
        let branch = parent.declare_const(Ty::Bool, info);
        let base = parent.arm_entry_checkpoint();
        parent.assert(Var(branch));
        // 各除法共享同一个符号除数。
        for i in 0..48 {
            let sum = Bvadd(Box::new(Var(input)), Box::new(word(i)));
            parent.assert_eq(Bvsdiv(Box::new(sum), Box::new(Var(divisor))), word((100 + i) / 2));
        }
        let full = parent.arm_entry_checkpoint();
        let mut replay = ArmReplay::new(&ctx);
        let mut previous = None;
        for side in [true, false, true] {
            let (solver, _) = replay.restore(full.clone());
            let pending = solver.transaction_assertions();
            assert!(pending.is_empty(), "入口的路径前提必须在检查前成为基础断言");
            assert_eq!(unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) }, 0);
            assert_eq!(solver.diagnostic_solver_stats(solver.z3_solver)["assertions"], 51);
            let tx =
                solver.start_transaction_with_guard(Some(if side { Var(guard) } else { Not(Box::new(Var(guard))) }));
            assert_eq!(solver.check_sat(info), Sat);
            assert_eq!(Model::new(solver).get_var(guard).unwrap().unwrap_exp(), Bool(side));
            assert_eq!(Model::new(solver).get_var(branch).unwrap().unwrap_exp(), Bool(true));
            assert_eq!(solver.check_sat_with(&entry_eq(Var(input), word(99)), info), Unsat);
            assert_eq!(z3_timeout::last_solver_query(), (solver.z3_solver as usize, 4));
            // 正文另有缓冲前提时，完整快照要保留入口、活动臂及全部缓冲断言。
            let buffered = solver.declare_const(Ty::Bool, info);
            solver.assert(Var(buffered));
            for i in 48..96 {
                let sum = Bvadd(Box::new(Var(input)), Box::new(word(i)));
                solver.assert_eq(Bvsdiv(Box::new(sum), Box::new(Var(divisor))), word((100 + i) / 2));
            }
            assert_eq!(solver.check_sat_with(&Not(Box::new(Var(buffered))), info), Unsat);
            let (checked, assumptions) = z3_timeout::last_solver_query();
            assert_ne!(checked, solver.z3_solver as usize, "重型缓冲前提不能反复在主求解器中位爆破");
            assert_eq!(assumptions, 4);
            assert_eq!(solver.check_sat(info), Sat);
            assert_eq!(Model::new(solver).get_var(buffered).unwrap().unwrap_exp(), Bool(true));
            solver.rollback_transaction(tx);
            previous = Some(solver.query_solver(&[], 0, false).unwrap());
            replay.finish();
        }
        // 保留旧求解器的引用，确保地址比较不受原生分配器复用影响。
        let previous = previous.unwrap();
        let (solver, _) = replay.restore(base);
        assert_ne!(solver.z3_solver, previous.z3_solver, "回退入口必须更换原生求解器");
        drop(previous);
        assert!(solver.transaction_assertions().is_empty());
        let stats = solver.diagnostic_solver_stats(solver.z3_solver);
        assert_eq!(stats["assertions"], 2);
        assert!(!stats["text"].as_str().unwrap().contains(":num-checks"), "回退入口应释放上一个入口的搜索状态");
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(branch))), info), Sat);
        assert_eq!(Model::new(solver).get_var(branch).unwrap().unwrap_exp(), Bool(false));
        replay.finish();
    });
}

#[test]
fn default_bitvector_queries_keep_original_backend() {
    in_default_process("default_bitvector_queries_keep_original_backend", || {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let byte = solver.declare_bitvector(8, info);
        let original = solver.z3_solver as usize;
        assert_eq!(solver.check_sat_with(&Eq(Box::new(Var(byte)), Box::new(smtlib::bits64(3, 8))), info), Sat);
        assert_eq!(z3_timeout::last_solver_query(), (original, 1));
        let tx = solver.start_transaction();
        floating_prefix(&mut solver);
        // 单独核对确实需要原生检查时的后端选择。
        solver.shadow_witnesses = witness_shadow::Bank::new(&context);
        assert_eq!(solver.check_sat(info), Sat);
        assert_ne!(z3_timeout::last_solver_query().0, original);
        solver.rollback_transaction(tx);
        let calls = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat(info), Sat);
        assert_eq!(z3_timeout::test_query_count(), calls, "回滚恢复的有效模型不应重新求解");
        floating_prefix(&mut solver);
        solver.shadow_witnesses = witness_shadow::Bank::new(&context);
        assert_eq!(solver.check_sat(info), Sat);
        assert_ne!(z3_timeout::last_solver_query().0, original);
    });
}

#[test]
fn default_queries_use_fresh_plain_check() {
    in_default_process("default_queries_use_fresh_plain_check", || {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        floating_prefix(&mut solver);
        let info = SourceLoc::unknown();
        let bit = solver.declare_const(smtlib::Ty::Bool, info);
        let original = solver.z3_solver as usize;
        let before = solver.trace().to_vec().len();
        assert_eq!(solver.check_sat_with(&Var(bit), info), Sat);
        let (queried, assumptions) = z3_timeout::last_solver_query();
        assert_ne!(queried, original, "普通default应查询独立solver");
        assert_eq!(assumptions, 0, "临时条件应断言到新solver，不触发增量假设查询");
        assert_eq!(solver.trace().to_vec().len(), before);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(bit))), info), Sat);
        assert_eq!(solver.check_sat(info), Sat);
        assert_ne!(z3_timeout::last_solver_query().0, original);
        assert_eq!(solver.check_sat_deadline(info, Duration::from_secs(5)), Sat);
        assert_ne!(z3_timeout::last_solver_query().0, original);
    });
}

#[test]
fn default_snapshot_preserves_nested_conditions_and_cached_model() {
    in_default_process("default_snapshot_preserves_nested_conditions_and_cached_model", || {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        floating_prefix(&mut solver);
        let info = SourceLoc::unknown();
        let fixed = solver.declare_const(smtlib::Ty::Bool, info);
        let guard = solver.declare_const(smtlib::Ty::Bool, info);
        let nested = solver.declare_const(smtlib::Ty::Bool, info);
        let buffered = solver.declare_const(smtlib::Ty::Bool, info);
        solver.assert(Var(fixed));
        let outer = solver.start_transaction_with_guard(Some(Var(guard)));
        solver.assert(Var(buffered));
        let inner = solver.start_transaction_with_guard(Some(Var(nested)));
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(buffered))), info), Unsat);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(fixed))), info), Unsat);
        assert_eq!(solver.check_sat(info), Sat);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(guard))), info), Unsat);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(nested))), info), Unsat);
        let mut model = Model::new(&solver);
        for symbol in [fixed, guard, nested, buffered] {
            assert_eq!(model.get_var(symbol).unwrap().unwrap_exp(), Bool(true));
        }
        drop(model);
        solver.rollback_transaction(inner);
        solver.rollback_transaction(outer);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(buffered))), info), Sat);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(guard))), info), Sat);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(nested))), info), Sat);
    });
}

#[test]
fn default_count_scope_keeps_incremental_backend_and_restores_it() {
    in_default_process("default_count_scope_keeps_incremental_backend_and_restores_it", || {
        crate::config::RegionOptions { witness_eval: false, ..Default::default() }.configure();
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        floating_prefix(&mut solver);
        let info = SourceLoc::unknown();
        let bit = solver.declare_const(smtlib::Ty::Bool, info);
        let original = solver.z3_solver;
        let tx = solver.start_transaction();
        solver.with_incremental_checks(|solver| {
            let incremental = solver.z3_solver as usize;
            for condition in [Var(bit), Not(Box::new(Var(bit)))] {
                assert_eq!(solver.check_sat_with(&condition, info), Sat);
                assert_eq!(z3_timeout::last_solver_query(), (incremental, 1));
            }
        });
        assert_eq!(solver.z3_solver, original);
        let unwind = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            solver.with_incremental_checks(|solver| {
                assert_eq!(solver.check_sat_with(&Var(bit), info), Sat);
                panic!("验证查询范围展开后的恢复");
            });
        }));
        assert!(unwind.is_err());
        assert_eq!(solver.z3_solver, original);
        solver.rollback_transaction(tx);
        assert_eq!(solver.check_sat_with(&Var(bit), info), Sat);
        assert_ne!(z3_timeout::last_solver_query().0, original as usize);
        assert_eq!(z3_timeout::last_solver_query().1, 0);
    });
}

#[test]
fn default_snapshot_keeps_context_configuration_and_explicit_seed() {
    in_default_process("default_snapshot_keeps_context_configuration_and_explicit_seed", || {
        let context = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut seeded = Solver::<B64>::new_seeded(&context, 117);
        floating_prefix(&mut seeded);
        assert_eq!(seeded.seed.value(), Some(117));
        let byte = seeded.declare_bitvector(8, info);
        seeded.assert(Neq(Box::new(Var(byte)), Box::new(smtlib::bits64(0, 8))));
        let mut values = Vec::new();
        for _ in 0..3 {
            let query = seeded.query_solver(&[], 0, false).unwrap();
            drop(query);
            assert_eq!(seeded.check_sat(info), Sat);
            values.push(Model::new(&seeded).get_var(byte).unwrap().unwrap_exp());
        }
        assert_eq!(values[0], values[1]);
        assert_eq!(values[1], values[2]);
        let mut config = Config::new();
        config.set_param_value("rlimit", "1");
        let limited = Context::new(config);
        let mut solver = Solver::<B64>::new(&limited);
        let value = solver.declare_bitvector(64, info);
        let Error(error) = solver.check_sat_with(&Eq(Box::new(Var(value)), Box::new(smtlib::bits64(12, 64))), info)
        else {
            panic!("极小 rlimit 应耗尽")
        };
        assert_eq!(error.diagnostic()["reason_unknown"], "canceled");
        assert_eq!(error.reject_reason().to_string(), "SpeculativeRejectReason::Z3ResourceExhausted");
        assert!(!solver.has_stashed_model());
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn default_snapshot_interrupt_keeps_dump_and_restores_queries() {
    in_default_process("default_snapshot_interrupt_keeps_dump_and_restores_queries", || {
        let context = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&context);
        let left = solver.declare_bitvector(256, info);
        let right = solver.declare_bitvector(256, info);
        solver.assert(Eq(Box::new(Bvmul(Box::new(Var(left)), Box::new(Var(right)))), Box::new(Bits(vec![true; 256]))));
        let tx = solver.start_transaction();
        let error = match solver.check_sat_deadline(info, Duration::from_nanos(1)) {
            Error(error) => error,
            other => panic!("应中断真实求解，得到{other:?}"),
        };
        assert_eq!(error.reject_reason().to_string(), "SpeculativeRejectReason::Z3Timeout");
        // 实际中断错误携带的转储来自原执行保存点，仍保留全部乘法断言。
        let SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout)) = error else { panic!("应为超时错误") };
        assert!(timeout.dump.materialize().unwrap().contains("bvmul"));
        solver.rollback_transaction(tx);
        assert!(solver.check_sat_with(&Bool(false), info).is_unsat().unwrap());
    });
}

#[test]
fn range_proof_lowers_large_active_guards_without_witness_locks() {
    if !query::tests::backend_child("smt::query_tests::range_proof_lowers_large_active_guards_without_witness_locks") {
        return;
    }
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for (native, large_guard) in [(true, true), (false, true), (true, false), (false, false)] {
        let mut solver = Solver::<B64>::new(&ctx);
        let prefix = flat_query_prefix(&mut solver, info);
        let value = solver.declare_bitvector(8, info);
        let buffered = solver.declare_const(Ty::Bool, info);
        let bound = |n| Bvule(Box::new(Var(value)), Box::new(smtlib::bits64(n, 8)));
        // 已发布前缀本身就足够大，当前臂可能只追加一条短约束。
        let guard = if large_guard { large_active_guard(&mut solver, info, bound(31)) } else { bound(31) };
        let tx = if native {
            solver.start_transaction_with_guard(Some(guard))
        } else {
            let tx = solver.start_transaction();
            solver.assert(guard);
            tx
        };
        solver.assert(Var(buffered));
        let overflow = Not(Box::new(bound(31)));
        assert_eq!(solver.check_sat_with_for_range(&overflow, info), Unsat);
        assert!(solver.region_query.is_none(), "大前缀上的范围证明应直接降低整式");
        assert_eq!(solver.check_sat_with_for_range(&bound(7), info), Sat);
        assert_eq!(solver.cached_bool_value(&bound(7)).unwrap(), Some(true));
        assert_eq!(solver.cached_bool_value(&Var(buffered)).unwrap(), Some(true));
        assert_eq!(Model::new(&solver).get_var(prefix).unwrap().unwrap_exp(), smtlib::bits64(513, 16));
        solver.rollback_transaction(tx);
        assert_eq!(solver.check_sat_with_for_range(&overflow, info), Sat);
    }
}

#[test]
fn default_integer_range_proof_uses_fresh_complete_snapshot() {
    in_default_process("default_integer_range_proof_uses_fresh_complete_snapshot", || {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let byte = solver.declare_bitvector(8, info);
        let wide = solver.declare_bitvector(128, info);
        // 通过断言给出范围，避免ZeroExtend本身已被化简、无需调用求解器。
        solver.assert(Eq(Box::new(Var(wide)), Box::new(ZeroExtend(120, Box::new(Var(byte))))));
        let original = solver.z3_solver as usize;
        let narrow = crate::primop::unary_primops::<B64>()["%i->%i64"];
        narrow(Val::Symbolic(wide), &mut solver, info).unwrap();
        let (queried, assumptions) = z3_timeout::last_solver_query();
        assert_ne!(queried, original, "default范围证明使用全部前提的新solver，避免增量历史");
        assert_eq!(assumptions, 0, "反例条件作为普通断言，保持首次普通check");
        // 普通BV查询仍复用原solver，范围证明不能改变其调用策略。
        assert_eq!(solver.check_sat_with(&Eq(Box::new(Var(byte)), Box::new(smtlib::bits64(7, 8))), info), Sat);
        assert_eq!(z3_timeout::last_solver_query(), (original, 1));
    });
}

#[test]
fn default_integer_range_proof_keeps_overflow_and_nested_guards() {
    in_default_process("default_integer_range_proof_keeps_overflow_and_nested_guards", || {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let guard = solver.declare_const(smtlib::Ty::Bool, info);
        let wide = solver.define_const(
            Ite(
                Box::new(Var(guard)),
                Box::new(crate::primop_util::smt_i128(1i128 << 70)),
                Box::new(crate::primop_util::smt_i128(7)),
            ),
            info,
        );
        let narrow = crate::primop::unary_primops::<B64>()["%i->%i64"];
        assert!(matches!(
            narrow(Val::Symbolic(wide), &mut solver, info),
            Err(crate::error::ExecError::IntegerConversion(..))
        ));
        let tx = solver.start_transaction();
        solver.assert(Not(Box::new(Var(guard))));
        let inner = solver.start_transaction_with_guard(Some(Not(Box::new(Var(guard)))));
        let result = narrow(Val::Symbolic(wide), &mut solver, info).unwrap();
        assert!(matches!(result, Val::Symbolic(_)));
        solver.rollback_transaction(inner);
        solver.rollback_transaction(tx);
        let tx = solver.start_transaction_with_guard(Some(Var(guard)));
        assert!(matches!(narrow(Val::Symbolic(wide), &mut solver, info), Err(crate::error::ExecError::Overflow)));
        // 新solver的Sat模型仍被正常缓存，回滚也恢复原查询上下文。
        assert!(solver.has_stashed_model());
        solver.rollback_transaction(tx);
        assert!(matches!(
            narrow(Val::Symbolic(wide), &mut solver, info),
            Err(crate::error::ExecError::IntegerConversion(..))
        ));
        assert_eq!(solver.transaction_depth(), 0);
    });
}

#[test]
fn default_integer_range_proof_preserves_incremental_scope_and_limits() {
    in_default_process("default_integer_range_proof_preserves_incremental_scope_and_limits", || {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new_seeded(&context, 117);
        let info = SourceLoc::unknown();
        let narrow = crate::primop::unary_primops::<B64>()["%i->%i64"];
        let overflow = solver.define_const(crate::primop_util::smt_i128(1i128 << 70), info);
        let tx = solver.start_transaction();
        solver.with_incremental_checks(|solver| {
            let original = solver.z3_solver as usize;
            assert!(matches!(narrow(Val::Symbolic(overflow), solver, info), Err(crate::error::ExecError::Overflow)));
            assert_eq!(z3_timeout::last_solver_query().0, original, "显式增量范围保持学习状态");
        });
        solver.rollback_transaction(tx);
        assert_eq!(solver.seed.value(), Some(117));
        let mut config = Config::new();
        config.set_param_value("rlimit", "1");
        let limited = Context::new(config);
        let mut solver = Solver::<B64>::new(&limited);
        let wide = solver.declare_bitvector(128, info);
        assert!(
            matches!(
                narrow(Val::Symbolic(wide), &mut solver, info),
                Err(ExecError::Smt(SmtError::Z3ResourceExhausted(_)))
            ),
            "显式资源限制返回Unknown，不能被当作无溢出"
        );
    });
}

#[test]
fn default_range_snapshot_keeps_all_conditions_and_sat_model() {
    in_default_process("default_range_snapshot_keeps_all_conditions_and_sat_model", || {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new_seeded(&context, 117);
        let info = SourceLoc::unknown();
        let fixed = solver.declare_const(smtlib::Ty::Bool, info);
        let guard = solver.declare_const(smtlib::Ty::Bool, info);
        let nested = solver.declare_const(smtlib::Ty::Bool, info);
        let buffered = solver.declare_const(smtlib::Ty::Bool, info);
        let temporary = solver.declare_const(smtlib::Ty::Bool, info);
        solver.assert(Var(fixed));
        let outer = solver.start_transaction_with_guard(Some(Var(guard)));
        solver.assert(Var(buffered));
        let inner = solver.start_transaction_with_guard(Some(Var(nested)));
        solver.with_transaction_condition(&Var(temporary), |solver| {
            for symbol in [fixed, guard, nested, buffered, temporary] {
                assert_eq!(solver.check_sat_with_for_range(&Not(Box::new(Var(symbol))), info), Unsat);
            }
            assert_eq!(solver.check_sat_with_for_range(&Bool(true), info), Sat);
            // 查询对象已销毁，缓存模型仍须包含所有上下文条件。
            let mut model = Model::new(solver);
            for symbol in [fixed, guard, nested, buffered, temporary] {
                assert_eq!(model.get_var(symbol).unwrap().unwrap_exp(), Bool(true));
            }
        });
        solver.rollback_transaction(inner);
        solver.rollback_transaction(outer);
        for symbol in [guard, nested, buffered, temporary] {
            assert_eq!(solver.check_sat_with_for_range(&Not(Box::new(Var(symbol))), info), Sat);
            assert_eq!(Model::new(&solver).get_var(symbol).unwrap().unwrap_exp(), Bool(false));
        }
        assert_eq!(solver.check_sat_with_for_range(&Not(Box::new(Var(fixed))), info), Unsat);
        assert_eq!(solver.seed.value(), Some(117));
        assert_eq!(solver.transaction_depth(), 0);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn default_range_interrupt_keeps_complete_dump_and_rollback_model() {
    in_default_process("default_range_interrupt_keeps_complete_dump_and_rollback_model", || {
        z3_timeout::configure_z3_timeout(Some(Duration::from_millis(10)));
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let fixed = solver.declare_const(smtlib::Ty::Bool, info);
        solver.assert(Var(fixed));
        assert_eq!(solver.check_sat(info), Sat);
        let guard = solver.declare_const(smtlib::Ty::Bool, info);
        let temporary = solver.declare_const(smtlib::Ty::Bool, info);
        let outer = solver.start_transaction_with_guard(Some(Var(guard)));
        let buffered = solver.declare_const(smtlib::Ty::Bool, info);
        solver.assert(Var(buffered));
        let left = solver.declare_bitvector(512, info);
        let right = solver.declare_bitvector(512, info);
        // 两个因数最多128位，积为188位；排除1乘整个目标及512位回绕的平凡解。
        for factor in [left, right] {
            solver.assert(Eq(Box::new(Extract(511, 128, Box::new(Var(factor)))), Box::new(Bits(vec![false; 384]))));
        }
        let target = Bvmul(
            Box::new(ZeroExtend(384, Box::new(crate::primop_util::smt_i128(i128::MAX)))),
            Box::new(ZeroExtend(384, Box::new(crate::primop_util::smt_i128((1i128 << 61) - 1)))),
        );
        solver.assert(Eq(Box::new(Bvmul(Box::new(Var(left)), Box::new(Var(right)))), Box::new(target)));
        let wide = solver.declare_bitvector(128, info);
        solver.with_transaction_condition(&Var(temporary), |solver| {
            let narrow = crate::primop::unary_primops::<B64>()["%i->%i64"];
            let error = narrow(Val::Symbolic(wide), solver, info).unwrap_err();
            let crate::error::ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) = error else {
                panic!("范围查询必须传播真实中断错误，得到{error:?}");
            };
            assert_eq!(timeout.operation, SmtOperation::CheckSatAssuming);
            assert_eq!(timeout.limit, Duration::from_millis(10));
            assert!(!solver.has_stashed_model());
            let dump = timeout.dump.materialize().unwrap();
            for text in ["bvmul", "sign_extend", "check-sat"] {
                assert!(dump.contains(text), "范围查询转储缺少{text}: {dump}");
            }
            for symbol in [fixed, guard, temporary, buffered, wide] {
                assert!(dump.contains(&format!("isla_s{}", symbol.id)), "转储缺少{symbol:?}: {dump}");
            }
        });
        solver.rollback_transaction(outer);
        assert!(solver.has_stashed_model(), "回滚恢复进入事务前的模型");
        assert_eq!(Model::new(&solver).get_var(fixed).unwrap().unwrap_exp(), Bool(true));
        assert_eq!(solver.check_sat_with_for_range(&Bool(false), info), Unsat);
        assert_eq!(solver.transaction_depth(), 0);
    });
}

#[test]
fn range_refutations_reuse_published_prefix_and_keep_arm_guards_local() {
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::range_refutations_reuse_published_prefix_and_keep_arm_guards_local"
    )) {
        return;
    }
    configure_tastic(Tactic::Default);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let left = solver.declare_bitvector(8, info);
    let right = solver.declare_bitvector(8, info);
    let width = solver.define_const(Var(right), info);
    let mismatch = Neq(Box::new(Var(left)), Box::new(Var(width)));
    let equal = Eq(Box::new(Var(left)), Box::new(Var(right)));
    solver.start_transaction_with_guard(Some(equal.clone()));
    assert_eq!(solver.check_sat_with_for_range(&mismatch, info), Unsat);
    solver.commit_transaction();
    assert_eq!(solver.check_sat_with_for_range(&mismatch, info), Sat, "提交后臂条件已退出");

    solver.assert(equal);
    assert_eq!(solver.check_sat_with_for_range(&mismatch, info), Unsat);
    let other = solver.declare_const(smtlib::Ty::Bool, info);
    solver.assert(Var(other));
    let regenerated = solver.define_const(Var(right), info);
    let same_check = Neq(Box::new(Var(left)), Box::new(Var(regenerated)));
    let before = path_smt_stats().solver_checks;
    assert_eq!(solver.check_sat_with_for_range(&same_check, info), Unsat);
    assert_eq!(path_smt_stats().solver_checks, before, "增强前缀后复用相同范围反例的判定");

    solver.add(Def::DefineConst(width, smtlib::bits64(3, 8)));
    assert_eq!(solver.check_sat_with_for_range(&mismatch, info), Sat, "重绑后必须检查新的原生表达式");
}

#[test]
fn range_refutations_evict_only_the_oldest() {
    in_default_process("range_refutations_evict_only_the_oldest", || {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let value = solver.declare_bitvector(8, info);
        solver.assert_eq(Var(value), smtlib::bits64(0, 8));
        let counterexample = |n| Eq(Box::new(Var(value)), Box::new(smtlib::bits64(n, 8)));

        for n in 1..=33 {
            let before = path_smt_stats().solver_checks;
            assert_eq!(solver.check_sat_with_for_range(&counterexample(n), info), Unsat);
            assert_eq!(path_smt_stats().solver_checks - before, 1, "首次检查第 {n} 条反例");
        }
        for n in 2..=33 {
            let before = path_smt_stats().solver_checks;
            assert_eq!(solver.check_sat_with_for_range(&counterexample(n), info), Unsat);
            assert_eq!(path_smt_stats().solver_checks, before, "第 {n} 条反例应命中缓存");
        }
        let before = path_smt_stats().solver_checks;
        assert_eq!(solver.check_sat_with_for_range(&counterexample(1), info), Unsat);
        assert_eq!(path_smt_stats().solver_checks - before, 1, "第一条反例应重新求解");
    });
}

#[test]
fn default_vector_bounds_use_fresh_snapshot_and_preserve_values() {
    in_default_process("default_vector_bounds_use_fresh_snapshot_and_preserve_values", || {
        let context = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for width in [64, 128] {
            for bits in [false, true] {
                let mut solver = Solver::<B64>::new_seeded(&context, 117);
                let index = solver.declare_bitvector(width, info);
                let guard = solver.declare_const(smtlib::Ty::Bool, info);
                let before = solver.trace().to_vec().len();
                let tx = solver.start_transaction_with_guard(Some(Var(guard)));
                // 下标约束留在事务缓冲；新solver必须保留它才能证明边界。
                solver.assert(Eq(
                    Box::new(Var(index)),
                    Box::new(if width == 64 {
                        crate::primop_util::smt_i64(1)
                    } else {
                        crate::primop_util::smt_i128(1)
                    }),
                ));
                let values = if bits {
                    Val::Bits(B64::new(2, 3))
                } else {
                    Val::Vector(vec![Val::I128(10), Val::I128(20), Val::I128(30)])
                };
                let original = solver.z3_solver as usize;
                let read =
                    crate::primop::vector_access(values.clone(), Val::Symbolic(index), &mut solver, info).unwrap();
                assert_ne!(z3_timeout::last_solver_query().0, original, "向量读取边界应使用完整新solver");
                assert_eq!(z3_timeout::last_solver_query().1, 0);
                let expected =
                    if bits { crate::primop_util::smt_sbits(B64::BIT_ONE) } else { crate::primop_util::smt_i128(20) };
                assert_eq!(
                    solver.check_sat_with(
                        &Neq(Box::new(crate::primop_util::smt_value(&read, info).unwrap()), Box::new(expected)),
                        info
                    ),
                    Unsat
                );
                let mut frame = crate::executor::LocalFrame::new(
                    crate::ir::Name::from_u32(0),
                    &[],
                    &crate::ir::Ty::Unit,
                    None,
                    &[],
                );
                let update = if bits { Val::Bits(B64::BIT_ZERO) } else { Val::I128(99) };
                let updated = crate::primop::vector_update(
                    vec![values, Val::Symbolic(index), update],
                    &mut solver,
                    &mut frame,
                    info,
                )
                .unwrap();
                assert_ne!(z3_timeout::last_solver_query().0, original, "向量更新边界应使用完整新solver");
                assert_eq!(z3_timeout::last_solver_query().1, 0);
                let read = crate::primop::vector_access(updated, Val::I128(1), &mut solver, info).unwrap();
                let expected =
                    if bits { crate::primop_util::smt_sbits(B64::BIT_ZERO) } else { crate::primop_util::smt_i128(99) };
                assert_eq!(
                    solver.check_sat_with(
                        &Neq(Box::new(crate::primop_util::smt_value(&read, info).unwrap()), Box::new(expected)),
                        info
                    ),
                    Unsat
                );
                solver.rollback_transaction(tx);
                assert_eq!(solver.trace().to_vec().len(), before);
                assert_eq!(solver.seed.value(), Some(117));
                assert_eq!(
                    solver.check_sat_with(
                        &Eq(
                            Box::new(Var(index)),
                            Box::new(if width == 64 {
                                crate::primop_util::smt_i64(7)
                            } else {
                                crate::primop_util::smt_i128(7)
                            })
                        ),
                        info
                    ),
                    Sat
                );
            }
        }
    });
}

#[test]
fn default_vector_bounds_keep_errors_limits_and_incremental_scope() {
    in_default_process("default_vector_bounds_keep_errors_limits_and_incremental_scope", || {
        use crate::error::ExecError;
        let context = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&context);
        let index = solver.declare_bitvector(128, info);
        let values = Val::Vector(vec![Val::I128(10), Val::I128(20)]);
        assert!(matches!(
            crate::primop::vector_access(values.clone(), Val::Symbolic(index), &mut solver, info),
            Err(ExecError::SymbolicLength("vector_access", _, _))
        ));
        let tx = solver.start_transaction();
        solver.assert(Eq(Box::new(Var(index)), Box::new(crate::primop_util::smt_i128(-1))));
        solver.with_incremental_checks(|solver| {
            let original = solver.z3_solver as usize;
            assert!(matches!(
                crate::primop::vector_access(values.clone(), Val::Symbolic(index), solver, info),
                Err(ExecError::OutOfBounds("vector_access"))
            ));
            assert_eq!(z3_timeout::last_solver_query().0, original);
        });
        solver.rollback_transaction(tx);
        assert!(matches!(
            crate::primop::vector_access(Val::Vector(vec![]), Val::Symbolic(index), &mut solver, info),
            Err(ExecError::OutOfBounds("vector_access"))
        ));
        let mut config = Config::new();
        config.set_param_value("rlimit", "1");
        let limited = Context::new(config);
        let mut solver = Solver::<B64>::new(&limited);
        let index = solver.declare_bitvector(128, info);
        assert!(matches!(
            crate::primop::vector_access(values, Val::Symbolic(index), &mut solver, info),
            Err(ExecError::Smt(SmtError::Z3ResourceExhausted(_)))
        ));
    });
}

#[test]
fn default_slice_bounds_keep_partial_range_and_rollback_model() {
    in_default_process("default_slice_bounds_keep_partial_range_and_rollback_model", || {
        use crate::error::ExecError;
        let context = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for width in [64, 128] {
            let mut solver = Solver::<B64>::new_seeded(&context, 117);
            let index = solver.declare_bitvector(width, info);
            let integer = |value: i128| {
                if width == 64 {
                    crate::primop_util::smt_i64(value as i64)
                } else {
                    crate::primop_util::smt_i128(value)
                }
            };
            let update = |solver: &mut Solver<B64>| {
                let bits = Val::Bits(B64::new(0, 8));
                let replacement = Val::Bits(B64::new(3, 2));
                if width == 64 {
                    crate::primop::op_set_slice(bits, Val::Symbolic(index), replacement, solver, info)
                } else {
                    crate::primop::set_slice_internal(bits, Val::Symbolic(index), replacement, solver, info)
                }
            };
            // 保存一个确定为7的模型；事务内的范围查询会改成6，回滚必须恢复7。
            assert_eq!(solver.check_sat_with(&Eq(Box::new(Var(index)), Box::new(integer(7))), info), Sat);
            let before = solver.trace().to_vec().len();
            let outer = solver.start_transaction();
            solver.assert(Bvuge(Box::new(Var(index)), Box::new(integer(6))));
            solver.assert(Bvule(Box::new(Var(index)), Box::new(integer(7))));
            let original = solver.z3_solver as usize;
            let condition = match update(&mut solver) {
                Err(ExecError::RetryCondition(condition, _)) => condition,
                other => panic!("两位更新只有下标6合法，下标7必须请求重试，得到{other:?}"),
            };
            assert_ne!(z3_timeout::last_solver_query().0, original);
            assert_eq!(z3_timeout::last_solver_query().1, 0);
            assert_eq!(Model::new(&solver).get_var(index).unwrap().unwrap_exp(), integer(6));
            let inner = solver.start_transaction_with_guard(Some(condition));
            let updated = update(&mut solver).unwrap();
            assert_eq!(
                solver.check_sat_with(
                    &Neq(
                        Box::new(crate::primop_util::smt_value(&updated, info).unwrap()),
                        Box::new(smtlib::bits64(0xc0, 8)),
                    ),
                    info
                ),
                Unsat
            );
            solver.rollback_transaction(inner);
            assert_eq!(Model::new(&solver).get_var(index).unwrap().unwrap_exp(), integer(6));
            solver.rollback_transaction(outer);
            assert_eq!(solver.trace().to_vec().len(), before);
            assert!(solver.has_stashed_model());
            assert_eq!(Model::new(&solver).get_var(index).unwrap().unwrap_exp(), integer(7));
            // 保留整个更新范围与原始索引位宽，不能截低位后接受越界输入。
            for invalid in [7, -1, 1i128 << 32] {
                let tx = solver.start_transaction();
                solver.assert(Eq(Box::new(Var(index)), Box::new(integer(invalid))));
                assert!(matches!(update(&mut solver), Err(ExecError::OutOfBounds("vector_update"))));
                solver.rollback_transaction(tx);
            }
            assert_eq!(solver.seed.value(), Some(117));
            assert_eq!(solver.transaction_depth(), 0);
        }
    });
}

// 多个独立选择构成大DAG，但所有结果仍在0..=128；不依赖具体模型。
fn boolean_proof_counter(solver: &mut Solver<B64>) -> Sym {
    let info = SourceLoc::unknown();
    let mut value = crate::primop_util::smt_i128(0);
    for i in 1..=128 {
        let bit = solver.declare_const(smtlib::Ty::Bool, info);
        value = Ite(Box::new(Var(bit)), Box::new(crate::primop_util::smt_i128(i)), Box::new(value));
    }
    solver.define_const(value, info)
}

#[test]
fn default_complex_boolean_proofs_keep_truth_and_complete_state() {
    in_default_process("default_complex_boolean_proofs_keep_truth_and_complete_state", || {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new_seeded(&context, 117);
        let info = SourceLoc::unknown();
        let value = boolean_proof_counter(&mut solver);
        let lt = crate::primop::binary_primops::<B64>()["lt"];
        let eq = crate::primop::binary_primops::<B64>()["eq_int"];
        let original = solver.z3_solver as usize;
        for (bound, expected) in [(129, Some(true)), (0, Some(false)), (64, None)] {
            let result = lt(Val::Symbolic(value), Val::I128(bound), &mut solver, info).unwrap();
            match expected {
                Some(expected) => assert_eq!(result, Val::Bool(expected)),
                None => assert!(matches!(result, Val::Symbolic(_))),
            }
            assert_ne!(z3_timeout::last_solver_query().0, original, "大布尔证明应复用完整快照普通check");
            assert_eq!(z3_timeout::last_solver_query().1, 0);
        }
        let pending_value = boolean_proof_counter(&mut solver);
        let cached = solver.declare_bitvector(128, info);
        solver.assert(Eq(Box::new(Var(cached)), Box::new(crate::primop_util::smt_i128(7))));
        let outer_guard = solver.declare_const(smtlib::Ty::Bool, info);
        let inner_guard = solver.declare_const(smtlib::Ty::Bool, info);
        let premise = Eq(Box::new(Var(value)), Box::new(crate::primop_util::smt_i128(17)));
        solver.assert(Or(Box::new(Not(Box::new(Var(outer_guard)))), Box::new(premise)));
        assert_eq!(solver.check_sat(info), Sat);
        let outer = solver.start_transaction_with_guard(Some(Var(outer_guard)));
        let inner = solver.start_transaction_with_guard(Some(Var(inner_guard)));
        solver.assert(Or(Box::new(Not(Box::new(Var(inner_guard)))), Box::new(Var(outer_guard))));
        assert_eq!(eq(Val::Symbolic(value), Val::I128(17), &mut solver, info).unwrap(), Val::Bool(true));
        // 这条约束只留在事务缓冲；另一大表达式的恒值必须依赖它。
        solver.assert(Eq(Box::new(Var(pending_value)), Box::new(crate::primop_util::smt_i128(23))));
        assert_eq!(eq(Val::Symbolic(pending_value), Val::I128(23), &mut solver, info).unwrap(), Val::Bool(true));
        solver.rollback_transaction(inner);
        solver.rollback_transaction(outer);
        let mut model = Model::new(&solver);
        assert_eq!(model.get_var(cached).unwrap().unwrap_exp(), crate::primop_util::smt_i128(7));
        drop(model);
        assert!(matches!(eq(Val::Symbolic(value), Val::I128(17), &mut solver, info).unwrap(), Val::Symbolic(_)));
        assert!(matches!(
            eq(Val::Symbolic(pending_value), Val::I128(23), &mut solver, info).unwrap(),
            Val::Symbolic(_)
        ));
        assert_eq!(solver.seed.value(), Some(117));
    });
}

#[test]
fn default_boolean_proofs_keep_small_incremental_and_unknown_behavior() {
    in_default_process("default_boolean_proofs_keep_small_incremental_and_unknown_behavior", || {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let lt = crate::primop::binary_primops::<B64>()["lt"];
        let simple = solver.declare_bitvector(128, info);
        let original = solver.z3_solver as usize;
        assert!(matches!(lt(Val::Symbolic(simple), Val::I128(64), &mut solver, info).unwrap(), Val::Symbolic(_)));
        assert_eq!(z3_timeout::last_solver_query().0, original, "小比较保留增量学习");
        let complex = boolean_proof_counter(&mut solver);
        let tx = solver.start_transaction();
        solver.with_incremental_checks(|solver| {
            let original = solver.z3_solver as usize;
            assert_eq!(lt(Val::Symbolic(complex), Val::I128(129), solver, info).unwrap(), Val::Bool(true));
            assert_eq!(z3_timeout::last_solver_query().0, original, "显式增量范围优先");
        });
        solver.rollback_transaction(tx);
        let mut config = Config::new();
        config.set_param_value("rlimit", "1");
        let limited = Context::new(config);
        let mut solver = Solver::<B64>::new(&limited);
        let complex = boolean_proof_counter(&mut solver);
        assert!(
            matches!(
                lt(Val::Symbolic(complex), Val::I128(64), &mut solver, info),
                Err(ExecError::Smt(SmtError::Z3ResourceExhausted(Z3QueryFailure { purpose: "boolean_proof", .. })))
            ),
            "真实查询未判定必须作为带来源的求解错误返回"
        );
    });
}

#[test]
fn default_region_queries_reuse_complete_prefix_without_leaking_assumptions() {
    in_default_process("default_region_queries_reuse_complete_prefix_without_leaking_assumptions", || {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new_seeded(&context, 117);
        let info = SourceLoc::unknown();
        let fixed = solver.declare_const(smtlib::Ty::Bool, info);
        let guard = solver.declare_const(smtlib::Ty::Bool, info);
        let buffered = solver.declare_const(smtlib::Ty::Bool, info);
        let choice = solver.declare_const(smtlib::Ty::Bool, info);
        solver.assert(Var(fixed));
        let outer = solver.start_transaction_with_guard(Some(Var(guard)));
        solver.assert(Var(buffered));
        let positive = solver.translate_exp(&Var(choice));
        let negative = solver.translate_exp(&Not(Box::new(Var(choice))));
        let pending = solver.transaction_assertions();
        let mut assumptions = pending.iter().map(|ast| ast.z3_ast).collect::<Vec<_>>();
        assumptions.push(positive.z3_ast);
        let first = solver.query_solver(&assumptions, pending.len(), true).unwrap();
        assert_eq!(unsafe { Z3_solver_check(context.z3_ctx, first.z3_solver) }, Z3_L_TRUE);
        *assumptions.last_mut().unwrap() = negative.z3_ast;
        let second = solver.query_solver(&assumptions, pending.len(), true).unwrap();
        assert_eq!(first.z3_solver, second.z3_solver, "同一完整前缀的区域查询必须复用solver");
        assert_eq!(
            unsafe { Z3_solver_check(context.z3_ctx, second.z3_solver) },
            Z3_L_TRUE,
            "切换目标必须pop上次正条件，不能把两个目标同时保留"
        );
        drop(second);
        drop(first);
        assert_eq!(solver.check_sat_with_for_bool(&Not(Box::new(Var(fixed))), info), Unsat, "原路径前提必须保留");
        assert_eq!(
            solver.check_sat_with_for_bool(&Not(Box::new(Var(buffered))), info),
            Unsat,
            "尚未发布的事务断言必须保留"
        );
        assert_eq!(solver.check_sat_with_for_bool(&Not(Box::new(Var(guard))), info), Unsat, "活动臂条件必须保留");
        let inner = solver.start_transaction_with_guard(Some(Not(Box::new(Var(choice)))));
        assert_eq!(solver.check_sat_with_for_bool(&Var(choice), info), Unsat);
        solver.rollback_transaction(inner);
        assert_eq!(solver.check_sat_with_for_bool(&Var(choice), info), Sat);
        assert_eq!(solver.check_sat_with_for_bool(&Not(Box::new(Var(choice))), info), Sat);
        solver.rollback_transaction(outer);
        let next = solver.start_transaction();
        assert_eq!(
            solver.check_sat_with_for_bool(&Not(Box::new(Var(buffered))), info),
            Sat,
            "共同前缀变化后不能保留已回滚的缓冲断言"
        );
        assert_eq!(solver.check_sat_with_for_bool(&Not(Box::new(Var(guard))), info), Sat);
        solver.rollback_transaction(next);
        solver.assert(Not(Box::new(Var(fixed))));
        assert_eq!(solver.check_sat(info), Unsat);
        assert_eq!(solver.seed.value(), Some(117));
    });
}

#[test]
fn smt_witness_commit_keeps_witness_for_weaker_guarded_formula() {
    in_default_process("smt_witness_commit_keeps_witness_for_weaker_guarded_formula", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let guard = solver.declare_const(Ty::Bool, info);
        let value = solver.declare_const(Ty::Bool, info);
        solver.start_transaction_with_guard(Some(Var(guard)));
        solver.assert(Var(value));
        assert_eq!(solver.check_sat(info), Sat);
        let witness = solver.stashed_model;
        let calls = path_smt_stats().calls;
        solver.commit_transaction();
        // g ∧ c 的同一个见证满足 g→c；提交不应丢弃已经证明有效的模型。
        assert_eq!(solver.stashed_model, witness);
        assert_eq!(solver.check_sat(info), Sat);
        assert_eq!(path_smt_stats().calls, calls, "提交后的完整查询应复用见证");
        // 原臂条件已经撤掉，另一臂仍可取相反值，不能把模型取值当成恒真条件。
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(value))), info), Sat);
        assert_eq!(solver.cached_bool_value(&Var(guard)).unwrap(), Some(false));
        solver.assert(Var(guard));
        assert!(!solver.has_stashed_model(), "新增断言必须使旧见证失效");
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(value))), info), Unsat);
    });
}

#[test]
fn smt_witness_commit_two_arms_preserves_both_values_and_rollback() {
    in_default_process("smt_witness_commit_two_arms_preserves_both_values_and_rollback", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let guard = solver.declare_const(Ty::Bool, info);
        let value = solver.declare_const(Ty::Bool, info);
        assert_eq!(solver.check_sat_with(&Var(guard), info), Sat);
        let prefix_witness = solver.stashed_model;
        let outer = solver.start_transaction();
        for (condition, result) in [(Var(guard), Var(value)), (Not(Box::new(Var(guard))), Not(Box::new(Var(value))))] {
            solver.start_transaction_with_guard(Some(condition));
            solver.assert(result);
            assert_eq!(solver.check_sat(info), Sat);
            let witness = solver.stashed_model;
            solver.commit_transaction();
            assert_eq!(solver.stashed_model, witness);
            assert_eq!(solver.check_sat(info), Sat);
        }
        assert_eq!(solver.check_sat_with(&Var(value), info), Sat);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(value))), info), Sat);
        assert_eq!(solver.check_sat_with(&And(Box::new(Var(guard)), Box::new(Not(Box::new(Var(value))))), info), Unsat);
        solver.rollback_transaction(outer);
        assert_eq!(solver.stashed_model, prefix_witness);
        // 回滚移除了两臂约束，交叉赋值重新可行。
        assert_eq!(solver.check_sat_with(&And(Box::new(Var(guard)), Box::new(Not(Box::new(Var(value))))), info), Sat);
    });
}

#[test]
fn smt_witness_commit_unconditional_assertions_keeps_current_witness() {
    in_default_process("smt_witness_commit_unconditional_assertions_keeps_current_witness", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let value = solver.declare_const(Ty::Bool, info);
        solver.start_transaction();
        solver.assert(Var(value));
        assert_eq!(solver.check_sat(info), Sat);
        let witness = solver.stashed_model;
        solver.commit_transaction();
        assert_eq!(solver.stashed_model, witness);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(value))), info), Unsat);
        // 未查询的新断言不能在提交时重新获得一个旧模型。
        solver.start_transaction();
        solver.assert(Not(Box::new(Var(value))));
        solver.commit_transaction();
        assert!(!solver.has_stashed_model());
        assert_eq!(solver.check_sat(info), Unsat);
    });
}

#[test]
fn default_rebinding_invalidates_witness_for_buffered_assertions() {
    in_default_process("default_rebinding_invalidates_witness_for_buffered_assertions", || {
        for redeclare in [false, true] {
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            let info = SourceLoc::unknown();
            let guard = solver.declare_const(smtlib::Ty::Bool, info);
            solver.start_transaction_with_guard(Some(Var(guard)));
            let value = solver.define_const(Bool(true), info);
            solver.assert(Var(value));
            assert_eq!(solver.check_sat(info), Sat);
            solver.define_const(Not(Box::new(Var(guard))), info);
            assert!(solver.has_stashed_model(), "新符号的纯定义不改变既有约束");
            if redeclare {
                solver.add(smtlib::Def::DeclareConst(value, smtlib::Ty::Bool));
            } else {
                solver.add(smtlib::Def::DefineConst(value, Bool(false)));
            }
            assert!(!solver.has_stashed_model(), "已有符号改绑后，缓冲断言的含义可能改变");
            solver.commit_transaction();
            let impossible =
                if redeclare { And(Box::new(Var(guard)), Box::new(Not(Box::new(Var(value))))) } else { Var(guard) };
            assert_eq!(solver.check_sat_with(&impossible, info), Unsat);
            assert_eq!(solver.check_sat_with(&Not(Box::new(Var(guard))), info), Sat);
        }
    });
}

#[test]
fn region_prefix_proves_group_dead_under_buffered_assertion_and_active_guard() {
    in_default_process("region_prefix_proves_group_dead_under_buffered_assertion_and_active_guard", || {
        crate::config::RegionOptions { lazy_z3_scope: true, ..Default::default() }.configure();
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let active = solver.declare_const(smtlib::Ty::Bool, info);
        let reach = solver.declare_const(smtlib::Ty::Bool, info);
        let tx = solver.start_transaction();
        solver.assert(Or(Box::new(Not(Box::new(Var(active)))), Box::new(Not(Box::new(Var(reach))))));
        solver.with_transaction_condition(&Var(active), |solver| {
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_region_prefix_candidate(&Var(reach), info), Unsat);
            assert_eq!(z3_timeout::test_query_count() - before, 0);
            assert_eq!(solver.check_region_prefix_candidate(&Not(Box::new(Var(reach))), info), Sat);
        });
        solver.rollback_transaction(tx);
        assert_eq!(solver.check_sat_with(&Var(reach), info), Sat);
    });
}

#[cfg(has_bitwuzla)]
#[test]
fn bitwuzla_small_target_waits_for_large_prefix_admission() {
    if !crate::run_in_test_process(concat!(module_path!(), "::bitwuzla_small_target_waits_for_large_prefix_admission"))
    {
        return;
    }
    configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
    let gate = &query::HEAVY_QUERIES;
    let mut held: Vec<_> = (0..8).map(|_| gate.acquire().unwrap()).collect();
    let (waiting, observed) = std::sync::mpsc::channel();
    let (done, completed) = std::sync::mpsc::channel();
    let limit = Duration::from_secs(10);
    std::thread::scope(|scope| {
        scope.spawn(move || {
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let info = SourceLoc::unknown();
            let prefix = flat_query_prefix(&mut solver, info);
            assert_eq!(unsafe { solver.profile_ast_nodes(solver.native_assertion_asts().collect()) }, (2114, false));
            let input = solver.declare_bitvector(16, info);
            let target = entry_eq(Var(input), Var(prefix));
            solver.with_deferred_region_queries(|solver| {
                let tx = solver.start_transaction();
                let before = bitwuzla::TEST_SESSIONS.get();
                query::TEST_ADMISSION_WAITING.set(Some(waiting));
                assert_eq!(solver.check_region_prefix_candidate(&target, info), Sat);
                assert_eq!(bitwuzla::TEST_SESSIONS.get() - before, 1);
                assert_eq!(Model::new(solver).get_var(input).unwrap().unwrap_exp(), smtlib::bits64(513, 16));
                solver.rollback_transaction(tx);

                // 大目标同时满足独立求解器和整式搜索的条件，仍只需一份许可。
                let large = entry_eq(entry_xor(solver, info), smtlib::bits64(37, 8));
                let tx = solver.start_transaction();
                assert_eq!(solver.check_region_prefix_candidate(&large, info), Sat);
                assert_eq!(bitwuzla::TEST_SESSIONS.get() - before, 2);
                solver.rollback_transaction(tx);
            });
            done.send(()).unwrap();
        });
        // 等待通知来自准入锁内。只归还一份，重复申请也不能通过。
        let blocked = observed.recv_timeout(limit);
        drop(held.pop().unwrap());
        let finished = completed.recv_timeout(limit);
        drop(held);
        assert_eq!(blocked, Ok(()));
        assert_eq!(finished, Ok(()));
    });
    assert_eq!(gate.active(), 0);
}

#[cfg(has_bitwuzla)]
#[test]
fn bitwuzla_checks_complete_region_prefix_and_retracts_the_active_guard() {
    if !query::tests::backend_child(
        "smt::query_tests::bitwuzla_checks_complete_region_prefix_and_retracts_the_active_guard",
    ) || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for (value, expected) in [(5, Unsat), (6, Sat)] {
        let mut solver = Solver::<B64>::new(&ctx);
        let prefix = flat_query_prefix(&mut solver, info);
        let word = entry_xor(&mut solver, info);
        let enum_id = solver.get_enum(Name::from_u32(105), 5);
        let tag = solver.declare_const(Ty::Enum(enum_id), info);
        let label = Enum(EnumMember { enum_id, member: 4 });
        let guard = entry_eq(Var(tag), label.clone());
        let byte = |n| smtlib::bits64(n, 8);
        let remainder = Bvsrem(Box::new(word.clone()), Box::new(byte(10)));
        let target = Not(Box::new(entry_eq(remainder, byte(5))));
        solver.with_deferred_region_queries(|solver| {
            let tx = solver.start_transaction_with_guard(Some(guard.clone()));
            let selected = Ite(Box::new(guard.clone()), Box::new(byte(value)), Box::new(byte(9)));
            solver.assert(entry_eq(word.clone(), selected));
            let before = bitwuzla::TEST_SESSIONS.get();
            assert_eq!(solver.check_region_prefix_candidate(&target, info), expected);
            assert_eq!(bitwuzla::TEST_SESSIONS.get() - before, 1);
            assert_eq!(query::HEAVY_QUERIES.active(), 0);
            assert!(solver.region_query.is_none());
            if expected == Sat {
                let mut model = Model::new(solver);
                assert_eq!(model.get_var(prefix).unwrap().unwrap_exp(), smtlib::bits64(513, 16));
                assert_eq!(model.get_var(tag).unwrap().unwrap_exp(), label);
                assert_eq!(model.get_exp(&word).unwrap().unwrap_exp(), byte(6));
            }
            solver.rollback_transaction(tx);
            assert!(!solver.has_stashed_model());
        });
        let next = entry_and(Not(Box::new(guard)), entry_eq(word, byte(8)));
        assert_eq!(solver.check_sat_with(&next, info), Sat);
        assert_eq!(solver.check_sat_with(&entry_eq(Var(prefix), smtlib::bits64(514, 16)), info), Unsat);
    }
}

#[test]
fn large_region_prefix_query_releases_native_solver_and_keeps_complete_model() {
    in_default_process("large_region_prefix_query_releases_native_solver_and_keeps_complete_model", || {
        crate::config::RegionOptions { lazy_z3_scope: true, ..Default::default() }.configure();
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let published = solver.declare_const(Ty::Bool, info);
        let buffered = solver.declare_const(Ty::Bool, info);
        let active = solver.declare_const(Ty::Bool, info);
        let sum = (0..160).fold(smtlib::bits64(0, 8), |sum, _| {
            let term = solver.declare_bitvector(8, info);
            Bvadd(Box::new(sum), Box::new(Var(term)))
        });
        let target = Eq(Box::new(sum), Box::new(smtlib::bits64(7, 8)));
        let main = solver.z3_solver as usize;
        solver.assert(Var(published));
        solver.with_deferred_region_queries(|solver| {
            let tx = solver.start_transaction_with_guard(Some(Var(active)));
            solver.assert(Var(buffered));
            assert_eq!(solver.check_region_prefix_candidate(&target, info), Sat);
            let (queried, assumptions) = z3_timeout::last_solver_query();
            assert_ne!(queried, main, "大型前缀查询应在独立求解器内释放原生搜索状态");
            assert_eq!(assumptions, 0);
            assert!(solver.region_query.is_none(), "独立求解器不应留在区域缓存中");
            let mut model = Model::new(solver);
            for input in [published, buffered, active] {
                assert_eq!(model.get_var(input).unwrap().unwrap_exp(), Bool(true));
            }
            drop(model);
            solver.rollback_transaction(tx);
        });
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(active))), info), Sat);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(buffered))), info), Sat);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(published))), info), Unsat);
    });
}

#[test]
fn large_prefix_search_waits_for_native_workspace_and_keeps_the_model() {
    in_default_process("large_prefix_search_waits_for_native_workspace_and_keeps_the_model", || {
        use std::sync::mpsc;
        let mut held: Vec<_> =
            (0..query::HEAVY_QUERY_CAPACITY).map(|_| query::HEAVY_QUERIES.acquire().unwrap()).collect();
        let (ready, started) = mpsc::channel();
        let (done, checked) = mpsc::channel();
        std::thread::scope(|scope| {
            scope.spawn(|| {
                let ctx = Context::new(Config::new());
                let mut solver = Solver::<B64>::new(&ctx);
                let info = SourceLoc::unknown();
                let flag = solver.declare_const(Ty::Bool, info);
                let sum = (0..160).fold(smtlib::bits64(0, 8), |sum, _| {
                    let term = solver.declare_bitvector(8, info);
                    Bvadd(Box::new(sum), Box::new(Var(term)))
                });
                let target = Eq(Box::new(sum), Box::new(smtlib::bits64(7, 8)));
                solver.with_deferred_region_queries(|solver| {
                    let tx = solver.start_transaction_with_guard(Some(Var(flag)));
                    ready.send(()).unwrap();
                    assert_eq!(solver.check_region_prefix_candidate(&target, info), Sat);
                    assert_eq!(solver.cached_bool_value(&target).unwrap(), Some(true));
                    assert_eq!(solver.cached_bool_value(&Var(flag)).unwrap(), Some(true));
                    solver.rollback_transaction(tx);
                });
                assert_eq!(solver.check_sat_with(&Not(Box::new(Var(flag))), info), Sat);
                done.send(()).unwrap();
            });
            started.recv().unwrap();
            let blocked = checked.recv_timeout(Duration::from_millis(150));
            drop(held.pop().unwrap());
            assert_eq!(blocked, Err(mpsc::RecvTimeoutError::Timeout));
            checked.recv_timeout(Duration::from_secs(10)).unwrap();
        });
    });
}

#[test]
fn deferred_tag_obligation_uses_frozen_guard_and_keeps_assertion() {
    in_default_process("deferred_tag_obligation_uses_frozen_guard_and_keeps_assertion", || {
        crate::config::RegionOptions { lazy_z3_scope: true, ..Default::default() }.configure();
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let guard = solver.declare_const(Ty::Bool, info);
        let other = solver.declare_const(Ty::Bool, info);
        let choice = |guard| {
            Exp::Ite(Box::new(Exp::Var(guard)), Box::new(smtlib::bits64(2, 32)), Box::new(smtlib::bits64(1, 32)))
        };
        let tag = solver.define_const(choice(guard), info);
        let test = Exp::Eq(Box::new(Exp::Var(tag)), Box::new(smtlib::bits64(2, 32)));
        solver.with_deferred_region_queries(|solver| {
            let tx = solver.start_transaction_with_guard(Some(Exp::Var(guard)));
            solver.defer_assertion(test.clone(), info);
            assert_eq!(solver.deferred_assertions.as_ref().unwrap().arm.obligations.len(), 0);
            assert!(solver
                .transaction_events
                .iter()
                .any(|e| matches!(e.as_ref(),Event::Smt(Def::Assert(exp),..) if exp == &test)));
            solver.add(Def::DefineConst(tag, choice(other)));
            solver.defer_assertion(test, info);
            assert_eq!(solver.deferred_assertions.as_ref().unwrap().arm.obligations.len(), 1);
            solver.rollback_transaction(tx);
        });
    });
}

#[test]
fn loop_slice_exit_completes_a_small_premise_model_and_verifies_the_whole_exit() {
    in_default_process("loop_slice_exit_completes_a_small_premise_model_and_verifies_the_whole_exit", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let choice = Var(solver.declare_const(Ty::Bool, info));
        let enabled = Var(solver.declare_const(Ty::Bool, info));
        let atoms: Vec<_> = (0..32).map(|_| Var(solver.declare_const(Ty::Bool, info))).collect();
        let alternatives = atoms.iter().cloned().reduce(|a, b| Or(Box::new(a), Box::new(b))).unwrap();
        solver.assert(enabled.clone());
        solver.assert(alternatives.clone());
        let tx = solver.start_transaction();
        let slices = [choice.clone(), Not(Box::new(choice.clone()))].map(|guard| {
            let mut slice = solver.loop_exit_slice(&guard, &HashMap::new());
            slice.reach = Some(guard);
            slice
        });
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_loop_slice_exit(&slices, info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 2, "先对小前提求模，再补全整片");
        for term in [choice, enabled, alternatives] {
            assert_eq!(solver.cached_bool_value(&term).unwrap(), Some(true));
        }
        solver.rollback_transaction(tx);
        // 每个小前提都能成立，但合起来与原来的大析取矛盾。
        for atom in atoms {
            solver.assert(Not(Box::new(atom)));
        }
        let tx = solver.start_transaction();
        assert_eq!(solver.check_loop_slice_exit(&slices, info), Unsat);
        solver.rollback_transaction(tx);
    });
}

#[test]
fn loop_slice_exit_matches_complete_query_and_model() {
    in_default_process("loop_slice_exit_matches_complete_query_and_model", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for all_dead in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let selector = solver.declare_const(smtlib::Ty::Bool, info);
            let common = solver.declare_const(smtlib::Ty::Bool, info);
            let normal = solver.declare_const(smtlib::Ty::Bool, info);
            solver.assert(Var(common));
            solver.start_transaction();
            let guard = Var(selector);
            let other = Not(Box::new(guard.clone()));
            let slices = [&guard, &other].map(|g| {
                let mut slice = solver.loop_exit_slice(g, &HashMap::new());
                slice.reach = Some(And(Box::new(g.clone()), Box::new(Var(normal))));
                slice
            });
            solver.start_transaction_with_guard(Some(guard));
            solver.assert(Not(Box::new(Var(common))));
            solver.commit_transaction();
            solver.start_transaction_with_guard(Some(other));
            solver.assert_region_exit(Var(normal));
            if all_dead {
                solver.assert(Not(Box::new(Var(normal))));
            }
            solver.commit_transaction();
            let tx = solver.start_transaction();
            let original = solver.check_sat(info);
            solver.rollback_transaction(tx);
            assert_eq!(original, if all_dead { Unsat } else { Sat });
            // 完整查询仅用作结果对照，切片求解从空见证池开始。
            solver.shadow_witnesses = witness_shadow::Bank::new(&ctx);
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_loop_slice_exit(&slices, info), original);
            assert_eq!(z3_timeout::test_query_count() - before, 2);
            if !all_dead {
                let mut model = solver.take_stashed_model().expect("整组可行必须交出已核验的模型");
                for (sym, expected) in [(selector, false), (common, true), (normal, true)] {
                    assert_eq!(model.get_var(sym).unwrap().unwrap_exp(), Bool(expected));
                }
            }
        }
    });
}

#[test]
fn delivered_exit_witness_checks_both_branch_directions() {
    in_default_process("delivered_exit_witness_checks_both_branch_directions", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let count = solver.declare_bitvector(2, info);
        let field = solver.declare_bitvector(8, info);
        let mode = solver.declare_bitvector(8, info);
        let enabled = Eq(Box::new(Var(mode)), Box::new(smtlib::bits64(0x19, 8)));
        solver.assert(enabled.clone());
        let access = And(Box::new(enabled), Box::new(Eq(Box::new(Var(field)), Box::new(smtlib::bits64(0x35, 8)))));
        let aligned = Eq(Box::new(Var(count)), Box::new(smtlib::bits64(1, 2)));
        let split = Eq(Box::new(Var(count)), Box::new(smtlib::bits64(2, 2)));
        solver.assert(Or(Box::new(aligned.clone()), Box::new(split.clone())));
        solver.start_transaction();
        let slices = [&aligned, &split].map(|guard| {
            let mut slice = solver.loop_exit_slice(guard, &HashMap::new());
            slice.reach = Some(guard.clone());
            slice
        });
        assert_eq!(solver.check_loop_slice_exit(&slices, info), Sat);
        solver.commit_transaction();

        let ok = And(Box::new(aligned), Box::new(access.clone()));
        let mismatch = Not(Box::new(ok.clone()));
        let mut reference = Solver::<B64>::from_checkpoint(&ctx, checkpoint(&mut solver));
        for condition in [&mismatch, &ok] {
            let expected = reference.check_sat_with(condition, info);
            assert_eq!(expected, Sat);
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_branch(condition, info, false), Some(expected));
            assert_eq!(z3_timeout::test_query_count() - before, 0, "分支须由完整前提验真的见证回答");
            assert_eq!(solver.cached_bool_value(condition).unwrap(), Some(true));
        }
        solver.assert(Not(Box::new(access)));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&ok, info, false), Some(Unsat));
        assert_eq!(z3_timeout::test_query_count() - before, 2, "前提冲突时原生求解查询增量");
    });
}

#[test]
fn delivered_slice_model_is_rechecked_against_the_current_branch_prefix() {
    in_default_process("delivered_slice_model_is_rechecked_against_the_current_branch_prefix", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for change_slice in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let count = solver.declare_bitvector(2, info);
            let field = solver.declare_bitvector(8, info);
            let other = solver.declare_bitvector(8, info);
            let first = Eq(Box::new(Var(count)), Box::new(smtlib::bits64(1, 2)));
            let second = Eq(Box::new(Var(count)), Box::new(smtlib::bits64(2, 2)));
            solver.assert(Or(Box::new(first.clone()), Box::new(second.clone())));
            solver.start_transaction();
            let slices = [&first, &second].map(|guard| {
                let mut slice = solver.loop_exit_slice(guard, &HashMap::new());
                slice.reach = Some(guard.clone());
                slice
            });
            assert_eq!(solver.check_loop_slice_exit(&slices, info), Sat);
            solver.commit_transaction();

            if change_slice {
                solver.assert(second.clone());
            }
            // 严格区间保留原生的片内求解，避免等式修补提前完成本次查询。
            let interval = |sym, lower, upper| {
                Box::new(And(
                    Box::new(Bvult(Box::new(smtlib::bits64(lower, 8)), Box::new(Var(sym)))),
                    Box::new(Bvult(Box::new(Var(sym)), Box::new(smtlib::bits64(upper, 8)))),
                ))
            };
            let target = And(interval(field, 0x34, 0x36), interval(other, 0x78, 0x7a));
            let mut reference = Solver::<B64>::from_checkpoint(&ctx, checkpoint(&mut solver));
            let expected = reference.check_sat_with(&target, info);
            assert_eq!(expected, Sat);
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_branch(&target, info, false), Some(expected));
            assert_eq!(z3_timeout::test_query_count() - before, if change_slice { 3 } else { 1 });
            assert_eq!(solver.cached_bool_value(&target).unwrap(), Some(true));
            assert_eq!(solver.cached_bool_value(&second).unwrap(), Some(change_slice));
        }
    });
}

#[test]
fn repeated_field_constraints_supply_a_verified_reachability_witness() {
    in_default_process("repeated_field_constraints_supply_a_verified_reachability_witness", || {
        let context = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for purpose in [query::QueryPurpose::PrefixGroupFeasibility, query::QueryPurpose::EntryBranchFeasibility(None)]
        {
            let mut solver = Solver::<B64>::new(&context);
            let words: Vec<_> = (0..16).map(|_| solver.declare_bitvector(12, info)).collect();
            for &word in &words {
                solver.assert(Neq(Box::new(Extract(6, 5, Box::new(Var(word)))), Box::new(smtlib::bits64(2, 2))));
            }
            let eq = |word, n| Eq(Box::new(Var(word)), Box::new(smtlib::bits64(n, 12)));
            let other = solver.declare_bitvector(12, info);
            let guard = words.iter().fold(eq(other, 1), |guard, &word| Or(Box::new(guard), Box::new(eq(word, 1))));
            let main = solver.z3_solver as usize;
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_strategy(&guard, info, purpose), Sat);
            assert_eq!(z3_timeout::test_query_count() - before, 1);
            assert_ne!(z3_timeout::last_solver_query().0, main, "在独立子问题中求见证");
            assert_eq!(solver.cached_bool_value(&guard).unwrap(), Some(true));
            let required = eq(words[7], 3);
            let tx = solver.start_transaction_with_guard(Some(required.clone()));
            assert_eq!(solver.check_region_prefix_candidate(&guard, info), Sat, "受限试值无解时仍须保留原组");
            assert_eq!(solver.cached_bool_value(&required).unwrap(), Some(true));
            assert_eq!(solver.check_region_prefix_candidate(&Not(Box::new(required.clone())), info), Unsat);
            solver.rollback_transaction(tx);
            assert_eq!(solver.check_sat_with(&Not(Box::new(required)), info), Sat, "试值不得写入路径前态");
        }
    });
}

#[test]
fn repeated_fields_supply_a_verified_model_for_a_complete_path() {
    in_default_process("repeated_fields_supply_a_verified_model_for_a_complete_path", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let fields: Vec<_> = (0..16).map(|_| solver.declare_bitvector(12, info)).collect();
        for &field in &fields {
            solver.assert(Neq(Box::new(Extract(6, 5, Box::new(Var(field)))), Box::new(smtlib::bits64(2, 2))));
        }
        let sum = (0..160).fold(Var(fields[7]), |sum, _| {
            let input = solver.declare_bitvector(12, info);
            Bvadd(Box::new(sum), Box::new(Var(input)))
        });
        let payload = Eq(Box::new(sum), Box::new(smtlib::bits64(13, 12)));
        solver.assert(payload.clone());
        assert_eq!(solver.check_sat(info), Sat);
        assert_ne!(z3_timeout::last_solver_query().0, solver.z3_solver as usize, "整条路径的字段试值使用独立求解器");
        assert_eq!(solver.cached_bool_value(&payload).unwrap(), Some(true));
        let required = Eq(Box::new(Var(fields[7])), Box::new(smtlib::bits64(3, 12)));
        solver.assert(required.clone());
        assert_eq!(solver.check_sat(info), Sat, "试值排除的可行路径必须继续搜索");
        assert_eq!(solver.cached_bool_value(&required).unwrap(), Some(true));
        solver.assert(Not(Box::new(payload)));
        assert_eq!(solver.check_sat(info), Unsat);
    });
}

#[test]
fn repeated_fields_include_the_first_inputs_in_a_verified_group_witness() {
    in_default_process("repeated_fields_include_the_first_inputs_in_a_verified_group_witness", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let words: Vec<_> = (0..16).map(|_| solver.declare_bitvector(12, info)).collect();
        for &word in &words {
            solver.assert(Neq(Box::new(Extract(6, 5, Box::new(Var(word)))), Box::new(smtlib::bits64(2, 2))));
        }
        let data = solver.declare_bitvector(12, info);
        let eq = |sym, n| Eq(Box::new(Var(sym)), Box::new(smtlib::bits64(n, 12)));
        let guard = Bvult(Box::new(Var(words[0])), Box::new(Var(data)));
        solver.with_deferred_region_queries(|solver| {
            let required = eq(data, 9);
            let tx = solver.start_transaction_with_guard(Some(required.clone()));
            assert_eq!(solver.check_region_prefix_candidate(&guard, info), Sat);
            assert_ne!(z3_timeout::last_solver_query().0, solver.z3_solver as usize, "首项也应参与独立的字段试值");
            for &word in &words {
                assert_eq!(solver.cached_bool_value(&eq(word, 0)).unwrap(), Some(true));
            }
            assert_eq!(solver.cached_bool_value(&required).unwrap(), Some(true));
            solver.rollback_transaction(tx);

            let nonzero = eq(words[0], 11);
            let tx = solver.start_transaction_with_guard(Some(nonzero.clone()));
            assert_eq!(solver.check_region_prefix_candidate(&guard, info), Sat);
            assert_eq!(solver.cached_bool_value(&nonzero).unwrap(), Some(true));
            assert_eq!(solver.cached_bool_value(&guard).unwrap(), Some(true));
            assert_eq!(solver.check_region_prefix_candidate(&eq(words[0], 0), info), Unsat);
            solver.rollback_transaction(tx);
        });
        assert_eq!(solver.check_sat_with(&eq(words[0], 0), info), Sat);
    });
}

#[test]
fn repeated_field_witness_miss_runs_the_complete_query_once() {
    in_default_process("repeated_field_witness_miss_runs_the_complete_query_once", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for required in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let words: Vec<_> = (0..8).map(|_| solver.declare_bitvector(12, info)).collect();
            for &word in &words {
                solver.assert(Neq(Box::new(Extract(6, 5, Box::new(Var(word)))), Box::new(smtlib::bits64(2, 2))));
            }
            let eq = |sym, n| Eq(Box::new(Var(sym)), Box::new(smtlib::bits64(n, 12)));
            let guard = Or(Box::new(eq(words[0], 0)), Box::new(eq(words[7], 0)));
            let nonzero = eq(words[0], 1);
            let transaction = required.then(|| solver.start_transaction_with_guard(Some(nonzero.clone())));
            let before = z3_timeout::test_query_count();
            let result = if required {
                solver.check_region_prefix_candidate(&guard, info)
            } else {
                test_queries::with_results([Some(Z3_L_UNDEF)], || solver.check_region_prefix_candidate(&guard, info))
            };
            assert_eq!(result, Sat);
            assert_eq!(z3_timeout::test_query_count() - before, if required { 1 } else { 2 });
            assert_eq!(z3_timeout::last_solver_query(), (solver.z3_solver as usize, 1));
            assert_eq!(solver.cached_bool_value(&guard).unwrap(), Some(true));
            if let Some(transaction) = transaction {
                assert_eq!(solver.cached_bool_value(&nonzero).unwrap(), Some(true));
                solver.rollback_transaction(transaction);
            }
        }
    });
}

#[test]
fn repeated_field_witness_skips_an_expired_caller_budget() {
    in_default_process("repeated_field_witness_skips_an_expired_caller_budget", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let fields: Vec<_> = (0..8).map(|_| solver.declare_bitvector(12, info)).collect();
        for &field in &fields {
            solver.assert(Neq(Box::new(Extract(6, 5, Box::new(Var(field)))), Box::new(smtlib::bits64(2, 2))));
        }
        let goal = solver.translate_exp(&Eq(Box::new(Var(fields[0])), Box::new(smtlib::bits64(0, 12))));
        let before = z3_timeout::test_query_count();
        let expired = Instant::now() - Duration::from_secs(2);
        assert_eq!(
            solver.repeated_field_witness(Some(&goal), &[goal.z3_ast], expired, info),
            witness_shadow::WitnessOutcome::Expired
        );
        assert_eq!(z3_timeout::test_query_count(), before);
        assert!(!solver.has_stashed_model());
        assert_eq!(
            solver.repeated_field_witness(Some(&goal), &[goal.z3_ast], Instant::now(), info),
            witness_shadow::WitnessOutcome::Hit(Sat)
        );
        assert_eq!(z3_timeout::test_query_count() - before, 1);
    });
}

#[test]
fn extended_zero_remainder_recognition_stops_on_request() {
    in_default_process("extended_zero_remainder_recognition_stops_on_request", || {
        use crate::executor::program_control::{CheckScope, ProgramControl};

        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let input = solver.declare_bitvector(8, SourceLoc::unknown());
        let dividend = solver.translate_exp(&Var(input));
        let divisor = Ast::mk_bv_u64(&ctx, 8, 3);
        let remainder = dividend.mk_bvurem(&divisor).zero_extend(8).sign_extend(16);
        let equality = remainder.mk_eq(&Ast::mk_bv_u64(&ctx, 32, 0));
        assert!(equality.divisibility_operands().is_some());

        let control = ProgramControl::install();
        let checks = CheckScope::enter(true);
        assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
        assert!(equality.divisibility_operands().is_none(), "收到停止信号后应退出余数扩展链的识别");
        drop(checks);
        drop(control);
    });
}

#[test]
fn native_assertion_batch_stops_on_request() {
    in_default_process("native_assertion_batch_stops_on_request", || {
        use crate::executor::program_control::{CheckScope, ProgramControl};

        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        let term = Ast::mk_bool(&ctx, false);
        let control = ProgramControl::install();
        let checks = CheckScope::enter(true);
        assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
        unsafe {
            let roots = [term.z3_ast; 128];
            rewrite::narrow::assert_all(&ctx, solver.z3_solver, &roots);
            let z3 = ctx.z3_ctx;
            let assertions = Z3_solver_get_assertions(z3, solver.z3_solver);
            Z3_ast_vector_inc_ref(z3, assertions);
            assert_eq!(Z3_ast_vector_size(z3, assertions), 0);
            Z3_ast_vector_dec_ref(z3, assertions);
        }
        drop(checks);
        drop(control);
    });
}

#[test]
fn interrupted_arm_entry_install_can_resume_after_guard_rollback() {
    in_default_process("interrupted_arm_entry_install_can_resume_after_guard_rollback", || {
        use crate::executor::program_control::{CheckScope, ProgramControl};

        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&ctx);
        let flag = parent.declare_const(Ty::Bool, info);
        parent.assert(Var(flag));
        let mut replay = arm_replay::ArmReplay::new(&ctx);
        let (solver, _) = replay.restore(parent.arm_entry_checkpoint());

        let control = ProgramControl::install();
        let checks = CheckScope::enter(true);
        assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
        let guard = Not(Box::new(Var(flag)));
        let transaction = solver.start_transaction_with_guard(Some(guard.clone()));
        assert_eq!(solver.check_sat(info), Error(SmtError::ProgramStopped));
        assert_eq!(solver.native_assertion_asts().count(), 0);
        solver.rollback_transaction(transaction);
        drop(checks);
        drop(control);

        assert_eq!(solver.check_sat_with(&guard, info), Unsat);
        assert_eq!(solver.native_assertion_asts().count(), 1);
        assert_eq!(solver.check_sat(info), Sat);
        replay.finish();
    });
}

#[test]
fn repeated_field_witness_stops_before_a_native_query() {
    in_default_process("repeated_field_witness_stops_before_a_native_query", || {
        use crate::executor::program_control::{CheckScope, ProgramControl};

        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let fields: Vec<_> = (0..8).map(|_| solver.declare_bitvector(12, info)).collect();
        for &field in &fields {
            solver.assert(Neq(Box::new(Extract(6, 5, Box::new(Var(field)))), Box::new(smtlib::bits64(2, 2))));
        }
        let guard = solver.declare_const(smtlib::Ty::Bool, info);
        let goal = solver.translate_exp(&Exp::Var(guard));
        let before = z3_timeout::test_query_count();
        let control = ProgramControl::install();
        let checks = CheckScope::enter(true);
        assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
        assert_eq!(
            solver.repeated_field_witness(Some(&goal), &[goal.z3_ast], Instant::now(), info),
            witness_shadow::WitnessOutcome::Hit(Error(SmtError::ProgramStopped))
        );
        assert_eq!(z3_timeout::test_query_count(), before);
        assert!(!solver.has_stashed_model());
        drop(checks);
        drop(control);
    });
}

#[test]
fn repeated_field_witness_stops_during_a_native_query() {
    in_default_process("repeated_field_witness_stops_during_a_native_query", || {
        use crate::executor::program_control::{CheckScope, ProgramControl};

        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let fields: Vec<_> = (0..8).map(|_| solver.declare_bitvector(12, info)).collect();
        for &field in &fields {
            solver.assert(Neq(Box::new(Extract(6, 5, Box::new(Var(field)))), Box::new(smtlib::bits64(2, 2))));
        }
        let zero = Eq(Box::new(Var(fields[0])), Box::new(smtlib::bits64(0, 12)));
        let hard = entry_hard_target(&mut solver, info);
        let guard = And(Box::new(zero), Box::new(hard));
        let mut control = ProgramControl::install();
        control.set_timeout(Instant::now(), Duration::ZERO);
        let checks = CheckScope::enter(true);
        enable_native_check_count();
        let before = z3_timeout::test_query_count();
        std::thread::scope(|scope| {
            let (finished, done) = std::sync::mpsc::channel();
            let waiter = scope.spawn(move || {
                while native_check_count() == 0 {
                    if done.recv_timeout(Duration::from_millis(1)) != Err(std::sync::mpsc::RecvTimeoutError::Timeout) {
                        return;
                    }
                }
                assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
            });
            let result = solver.check_region_prefix_candidate(&guard, info);
            finished.send(()).ok();
            waiter.join().unwrap();
            assert_eq!(result, Error(SmtError::ProgramStopped));
        });
        assert_eq!(native_check_count(), 1);
        assert_eq!(z3_timeout::test_query_count() - before, 1);
        let (checked, assumptions) = z3_timeout::last_solver_query();
        assert_ne!(checked, solver.z3_solver as usize);
        assert_eq!(assumptions, 0);
        assert!(!solver.has_stashed_model());
        drop(checks);
        drop(control);
    });
}

#[test]
fn prefix_range_refutation_requires_all_original_conditions_for_sat() {
    in_default_process("prefix_range_refutation_requires_all_original_conditions_for_sat", || {
        crate::config::RegionOptions { lazy_z3_scope: true, ..Default::default() }.configure();
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        // 在有符号边界多放入一个值。最后一组只靠事务条件排除这个值。
        for (upper, restrict, expected) in [(4, false, Unsat), (6, false, Sat), (6, true, Unsat)] {
            let mut solver = Solver::<B64>::new(&ctx);
            let word = solver.declare_bitvector(8, info);
            let lower_bound = |value| Bvsle(Box::new(smtlib::bits64(value, 8)), Box::new(Var(word)));
            let upper_bound = |value| Bvsle(Box::new(Var(word)), Box::new(smtlib::bits64(value, 8)));
            let within = And(Box::new(lower_bound(0xfd)), Box::new(upper_bound(upper)));
            let excluded = And(Box::new(lower_bound(0xf8)), Box::new(upper_bound(5)));
            let sum = (0..180).fold(smtlib::bits64(0, 8), |sum, _| {
                let input = solver.declare_bitvector(8, info);
                Bvadd(Box::new(sum), Box::new(Var(input)))
            });
            let data = Eq(Box::new(sum), Box::new(smtlib::bits64(7, 8)));
            let guard = And(Box::new(within), Box::new(And(Box::new(data), Box::new(Not(Box::new(excluded))))));
            solver.with_deferred_region_queries(|solver| {
                let tx = solver.start_transaction_with_guard(restrict.then(|| upper_bound(4)));
                let before = z3_timeout::test_query_count();
                assert_eq!(solver.check_region_prefix_candidate(&guard, info), expected);
                assert_eq!(
                    z3_timeout::test_query_count() - before,
                    if upper == 4 { 1 } else { 2 },
                    "范围有交集时须继续核验完整的前缀、事务及数据条件"
                );
                if expected == Sat {
                    assert_eq!(solver.cached_bool_value(&guard).unwrap(), Some(true));
                }
                solver.rollback_transaction(tx);
            });
            if restrict {
                assert_eq!(solver.check_sat_with(&guard, info), Sat, "撤销入口条件后应能取到边界值");
            }
        }
    });
}

#[test]
fn prefix_range_counts_high_zero_extract_as_bound() {
    in_default_process("prefix_range_counts_high_zero_extract_as_bound", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let a = solver.declare_bitvector(16, info);
        let b = solver.declare_bitvector(16, info);
        let a = solver.translate_exp(&Var(a));
        let b = solver.translate_exp(&Var(b));
        let minus_one = Ast::mk_bv_u64(&ctx, 16, 0xffff);
        let diff = a.mk_bvadd(&z3_binary_op!(Z3_mk_bvmul, minus_one, b));
        let numeral = |value| Ast::mk_bv_u64(&ctx, 16, value);
        let upper = diff.mk_bvule(&numeral(15));
        let excluded = diff.mk_bvule(&numeral(31)).mk_and(&diff.mk_bvuge(&numeral(0))).mk_not();
        let zero = Ast::mk_bv_u64(&ctx, 12, 0);
        let high = diff.extract(15, 4);
        for bound in [high.mk_eq(&zero), zero.mk_eq(&high)] {
            rewrite_tests::equivalent(&ctx, &bound, &upper);
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.refute_prefix_arithmetic(&bound.mk_and(&excluded), &[], info), Some(Unsat));
            assert_eq!(z3_timeout::test_query_count() - before, 1);
        }
        let interior = diff.extract(14, 3).mk_eq(&zero);
        assert_eq!(solver.refute_prefix_arithmetic(&interior.mk_and(&excluded), &[], info), None);
    });
}

#[test]
fn prefix_range_refutes_both_strict_overlaps_with_a_selected_step() {
    in_default_process("prefix_range_refutes_both_strict_overlaps_with_a_selected_step", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let bits = |value, width| Box::new(smtlib::bits64(value, width));
        let d = Var(solver.declare_bitvector(12, info));
        let w = Var(solver.declare_bitvector(12, info));
        let flag = Var(solver.declare_const(Ty::Bool, info));
        let p = Var(solver.declare_bitvector(9, info));
        let p = Ite(
            Box::new(flag),
            Box::new(Concat(Box::new(p.clone()), bits(7, 3))),
            Box::new(Concat(Box::new(p), bits(0, 3))),
        );
        let mask = Bvxor(Box::new(p.clone()), Box::new(Bvadd(Box::new(p.clone()), bits(1, 12))));
        let lo = Bvnot(Box::new(Bvor(Box::new(Bvnot(Box::new(p))), Box::new(mask.clone()))));
        let scale = |value| Bvmul(bits(4, 24), Box::new(ZeroExtend(12, Box::new(value))));
        let lo = scale(lo);
        let hi = Bvadd(bits(4, 24), Box::new(Bvadd(Box::new(lo.clone()), Box::new(scale(mask)))));
        let align = Eq(
            Box::new(Bvsrem(
                Box::new(ZeroExtend(1, Box::new(d.clone()))),
                Box::new(ZeroExtend(1, Box::new(w.clone()))),
            )),
            bits(0, 13),
        );
        let step = Ite(Box::new(align), Box::new(w.clone()), bits(1, 12));
        let finish = Bvadd(Box::new(ZeroExtend(12, Box::new(d.clone()))), Box::new(ZeroExtend(12, Box::new(step))));
        let d = Concat(bits(0, 12), Box::new(d));
        solver
            .assert(Or(Box::new(Eq(Box::new(w.clone()), bits(4, 12))), Box::new(Eq(Box::new(w.clone()), bits(8, 12)))));
        solver.assert(Bvugt(Box::new(w), bits(4, 12)));
        let transaction = solver.start_transaction();
        let le = |a, b| Box::new(Bvsle(Box::new(a), Box::new(b)));
        solver.assert(Not(Box::new(Or(le(finish.clone(), lo.clone()), le(hi.clone(), d.clone())))));
        let goals = [Not(le(lo, d)), Not(le(finish, hi))];
        let before = z3_timeout::test_query_count();
        for goal in &goals {
            assert_eq!(solver.check_sat_with_for_bool(goal, info), Unsat);
        }
        assert_eq!(z3_timeout::test_query_count() - before, 0);
        solver.rollback_transaction(transaction);
        assert_eq!(solver.check_sat_with_for_bool(&goals[0], info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 1);
    });
}

#[test]
fn prefix_range_refutes_overlap_with_a_symbolically_shifted_start() {
    in_default_process("prefix_range_refutes_overlap_with_a_symbolically_shifted_start", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let bits = |value, width| Box::new(smtlib::bits64(value, width));
        let amount = Var(solver.declare_bitvector(12, info));
        let shifted = SignExtend(12, Box::new(Bvadd(Box::new(amount.clone()), bits(8, 12))));
        let shift = Bvadd(Box::new(Bvsub(bits(4, 24), Box::new(SignExtend(12, Box::new(amount))))), Box::new(shifted));
        let payload = Var(solver.declare_bitvector(24, info));
        let active = Var(solver.declare_const(Ty::Bool, info));
        let part = Ite(Box::new(active), Box::new(Bvshl(Box::new(payload), Box::new(shift))), bits(0, 24));
        let aligned = |n| Concat(Box::new(Var(n)), bits(0, 3));
        let start_input = solver.declare_bitvector(21, info);
        let end_input = solver.declare_bitvector(21, info);
        let start = Bvor(Box::new(part), Box::new(aligned(start_input)));
        let middle = aligned(end_input);
        let end = Bvadd(Box::new(start.clone()), bits(8, 24));
        solver.assert(Bvult(Box::new(start), Box::new(middle.clone())));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_bool(&Bvult(Box::new(middle), Box::new(end)), info), Unsat);
        assert_eq!(z3_timeout::test_query_count() - before, 0);
    });
}

#[test]
fn prefix_range_refutes_overlap_in_branch_feasibility() {
    in_default_process("prefix_range_refutes_overlap_in_branch_feasibility", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let bits = |value, width| Box::new(smtlib::bits64(value, width));
        let aligned = |n| Concat(Box::new(Var(n)), bits(0, 3));
        let start_input = solver.declare_bitvector(21, info);
        let end_input = solver.declare_bitvector(21, info);
        let start = aligned(start_input);
        let middle = aligned(end_input);
        let end = Bvadd(Box::new(start.clone()), bits(8, 24));
        solver.assert(Bvult(Box::new(start), Box::new(middle.clone())));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&Bvult(Box::new(middle), Box::new(end)), info, true), Some(Unsat));
        assert_eq!(z3_timeout::test_query_count() - before, 0);
    });
}

#[test]
fn prefix_range_derives_the_only_guard_that_permits_overlap() {
    in_default_process("prefix_range_derives_the_only_guard_that_permits_overlap", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let bits = |value, width| Box::new(smtlib::bits64(value, width));
        let flag = Var(solver.declare_const(Ty::Bool, info));
        let d = Var(solver.declare_bitvector(9, info));
        let b = Var(solver.declare_bitvector(9, info));
        let start = Concat(Box::new(d), bits(0, 3));
        let suffix = Ite(Box::new(flag.clone()), bits(4, 3), bits(0, 3));
        let middle = Concat(Box::new(b), Box::new(suffix));
        let end = Bvadd(Box::new(start.clone()), bits(8, 12));
        let premise = Bvult(Box::new(start), Box::new(middle.clone()));
        let goal = Bvult(Box::new(middle), Box::new(end));
        let raw_goal = solver.translate_exp(&goal);
        let overlap = prefix_range::OverlapTarget::new(&raw_goal).unwrap();
        let raw_premise = solver.translate_exp(&premise);
        let finite_domain::singleton::SingletonOutcome::Assumptions(conditions) =
            finite_domain::singleton::boolean_proof_assumptions(&ctx, [raw_premise.z3_ast], Some(&overlap))
        else {
            panic!("条件区间仍可满足");
        };
        let [condition] = conditions.as_slice() else { panic!("应推导出唯一的必要守卫") };
        let mut condition = condition.clone();
        assert_eq!(condition.simplify_small(), true);
        assert_eq!(condition.z3_ast, solver.translate_exp(&flag).z3_ast);
        solver.assert(premise);
        assert_eq!(solver.check_sat_with_for_bool(&goal, info), Sat);
    });
}

#[test]
fn prefix_range_refutes_overlap_inside_a_guarded_mask_interval() {
    in_default_process("prefix_range_refutes_overlap_inside_a_guarded_mask_interval", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (width, expected, native_checks) in [(12, Unsat, 0), (11, Sat, 1)] {
            let mut solver = Solver::<B64>::new(&ctx);
            let bits = |value, width| Box::new(smtlib::bits64(value, width));
            let boolean = |value| Box::new(Bool(value));
            let cfg = Var(solver.declare_bitvector(5, info));
            let word = Var(solver.declare_bitvector(8, info));
            let address = Var(solver.declare_bitvector(5, info));
            let mask = Var(solver.declare_bitvector(8, info));
            let field = |hi, lo| Box::new(Extract(hi, lo, Box::new(cfg.clone())));
            let selected = Eq(field(3, 3), bits(1, 1));
            let excluded = |value| Not(Box::new(Eq(field(3, 2), bits(value, 2))));
            let clip = |hi, lo, low, width| Concat(Box::new(Extract(hi, lo, Box::new(word.clone()))), bits(low, width));
            let narrowed = clip(7, 2, 3, 2);
            let unselected = clip(7, 3, 0, 3);
            let flag = Eq(Box::new(Extract(0, 0, Box::new(Bvlshr(field(3, 2), bits(1, 2))))), bits(1, 1));
            let previous = Ite(
                Box::new(Not(Box::new(flag))),
                Box::new(Bvand(Box::new(word.clone()), bits(0xf8, 8))),
                Box::new(Bvor(Box::new(word.clone()), bits(3, 8))),
            );
            let clip_low = Bvand(Box::new(previous), Box::new(Bvnot(Box::new(mask.clone()))));
            let wide = |value| ZeroExtend(width - 8, Box::new(value));
            let scale = |value| Bvmul(bits(4, width), Box::new(value));
            let left = scale(wide(clip_low.clone()));
            let right = scale(Bvadd(Box::new(wide(clip_low)), Box::new(Bvadd(Box::new(wide(mask)), bits(1, width)))));
            let start = Concat(bits(0, width - 8), Box::new(Concat(Box::new(address), bits(0, 3))));
            let end = Bvadd(Box::new(start.clone()), bits(8, width));
            let middle = scale(wide(Ite(Box::new(selected.clone()), Box::new(narrowed), Box::new(unselected))));
            let le = |lhs, rhs| Bvsle(Box::new(lhs), Box::new(rhs));
            let disjoint = Ite(Box::new(le(end.clone(), left)), boolean(true), Box::new(le(right, start.clone())));
            let guarded = Ite(
                Box::new(excluded(0)),
                Box::new(Ite(
                    Box::new(excluded(1)),
                    Box::new(Ite(Box::new(disjoint), boolean(true), boolean(false))),
                    boolean(true),
                )),
                boolean(true),
            );
            let premise = Not(Box::new(le(end, middle.clone())));
            let goal = Not(Box::new(le(middle.clone(), start.clone())));
            if width == 12 {
                use finite_domain::singleton::{boolean_proof_assumptions, SingletonOutcome};

                let other_step = Var(solver.declare_bitvector(width, info));
                let other_step_value = solver.translate_exp(&Eq(Box::new(other_step.clone()), bits(8, width)));
                let other_end = Bvadd(Box::new(start), Box::new(other_step));
                let other = solver.translate_exp(&Not(Box::new(le(other_end, middle))));
                let selected = solver.translate_exp(&selected);
                let premise = solver.translate_exp(&premise);
                let guarded = solver.translate_exp(&guarded);
                let raw_goal = solver.translate_exp(&goal);
                let overlap = prefix_range::OverlapTarget::new(&raw_goal).unwrap();
                // 前缀按栈顺序访问，符号步长的配对先检查。有限域能确定其数值，
                // 但该配对的端点与步长无法直接匹配掩码区间。
                let earlier = [other_step_value.z3_ast, other.z3_ast];
                assert!(matches!(
                    boolean_proof_assumptions(&ctx, [guarded.z3_ast].into_iter().chain(earlier), Some(&overlap)),
                    SingletonOutcome::Assumptions(conditions) if conditions.iter().any(|condition| condition.z3_ast == selected.z3_ast)
                ));
                assert!(matches!(
                    boolean_proof_assumptions(
                        &ctx,
                        [guarded.z3_ast, premise.z3_ast].into_iter().chain(earlier),
                        Some(&overlap)
                    ),
                    SingletonOutcome::Contradiction
                ));
            }
            solver.assert(premise);
            let transaction = solver.start_transaction();
            solver.assert(guarded);
            let before = z3_timeout::test_query_count();
            // 11 位有符号上界可回绕。x = 3、m = 255 时，上界成为 -1024，
            // D = 8、B = 12、E = 16 仍满足夹逼与前缀。
            assert_eq!(solver.check_sat_with_for_bool(&goal, info), expected);
            assert_eq!(z3_timeout::test_query_count() - before, native_checks);
            if width == 12 {
                solver.rollback_transaction(transaction);
                assert_eq!(solver.check_sat_with_for_bool(&goal, info), Sat);
                assert_eq!(z3_timeout::test_query_count() - before, 1);
            }
        }
    });
}

#[test]
fn prefix_range_preserves_satisfiable_strict_overlaps() {
    in_default_process("prefix_range_preserves_satisfiable_strict_overlaps", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        // 不同的低位余量与补码负步长都可以容纳严格区间内点。
        for (start, middle, step) in [(8, 12, 8), (12, 16, 8), (128, 192, 128)] {
            let mut solver = Solver::<B64>::new(&ctx);
            let bv = |n| Box::new(smtlib::bits64(n, 8));
            let d = Var(solver.declare_bitvector(8, info));
            let b = Var(solver.declare_bitvector(8, info));
            solver.assert_eq(d.clone(), *bv(start));
            solver.assert_eq(b.clone(), *bv(middle));
            solver.assert(Bvslt(Box::new(d.clone()), Box::new(b.clone())));
            let end = Bvadd(Box::new(d), bv(step));
            let goal = Bvslt(Box::new(b), Box::new(end));
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_bool(&goal, info), Sat);
            assert_eq!(z3_timeout::test_query_count() - before, 1);
        }
    });
}

#[test]
fn prefix_range_visits_all_children_of_wide_boolean_terms() {
    in_default_process("prefix_range_visits_all_children_of_wide_boolean_terms", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let word = solver.declare_bitvector(8, info);
        let word = solver.translate_exp(&Var(word));
        let numeral = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let bound = word.mk_bvule(&numeral(15));
        let excluded = word.mk_bvule(&numeral(31)).mk_and(&word.mk_bvuge(&numeral(0)));
        let complement = bound.mk_not();
        let violation = excluded.mk_not();
        let arity = 1024;
        let neutral = Ast::mk_bool(&ctx, true);
        let mut args = vec![neutral.z3_ast; arity];
        args[0] = bound.z3_ast;
        args[arity - 1] = violation.z3_ast;
        let and = unsafe { witness_shadow::owned_ast(&ctx, Z3_mk_and(ctx.z3_ctx, arity as u32, args.as_ptr())) };
        let neutral = Ast::mk_bool(&ctx, false);
        args.fill(neutral.z3_ast);
        args[0] = complement.z3_ast;
        args[arity - 1] = excluded.z3_ast;
        let or = unsafe { witness_shadow::owned_ast(&ctx, Z3_mk_or(ctx.z3_ctx, arity as u32, args.as_ptr())) };
        for goal in [and, or.mk_not()] {
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.refute_prefix_arithmetic(&goal, &[], info), Some(Unsat));
            assert_eq!(z3_timeout::test_query_count() - before, 1);
        }
    });
}

#[test]
fn prefix_range_divisibility_does_not_skip_four_shared_low_bits() {
    in_default_process("prefix_range_divisibility_does_not_skip_four_shared_low_bits", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_bitvector(16, info);
        let d = solver.declare_bitvector(16, info);
        let x = solver.translate_exp(&Var(x));
        let d = solver.translate_exp(&Var(d));
        let sixteen = Ast::mk_bv_u64(&ctx, 16, 16);
        let zero = Ast::mk_bv_u64(&ctx, 16, 0);
        let other = x.mk_bvxor(&sixteen);
        let fixed = d.mk_eq(&sixteen);
        for (left, right) in [(x.mk_bvsrem(&d), other.mk_bvsrem(&d)), (x.mk_bvurem(&d), other.mk_bvurem(&d))] {
            let goal = left.mk_eq(&zero).mk_and(&right.mk_eq(&zero).mk_not());
            rewrite_tests::equivalent(&ctx, &fixed.mk_and(&goal), &Ast::mk_bool(&ctx, false));
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.refute_prefix_arithmetic(&goal, &[fixed.z3_ast], info), Some(Unsat));
            assert_eq!(z3_timeout::test_query_count() - before, 1);
        }
    });
}

#[test]
fn prefix_divisibility_refutation_uses_the_current_divisor_domain() {
    in_default_process("prefix_divisibility_refutation_uses_the_current_divisor_domain", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (signed, extra) in [(true, None), (false, None), (true, Some(3)), (false, Some(0)), (true, Some(1 << 31))] {
            let mut solver = Solver::<B64>::new(&ctx);
            let divisor = solver.declare_bitvector(32, info);
            let low = solver.declare_bitvector(8, info);
            let lhs = Concat(Box::new(Var(solver.declare_bitvector(24, info))), Box::new(Var(low)));
            let rhs = Concat(Box::new(Var(solver.declare_bitvector(24, info))), Box::new(Var(low)));
            let divisible = |value| {
                let rem = if signed {
                    Bvsrem(Box::new(value), Box::new(Var(divisor)))
                } else {
                    Bvurem(Box::new(value), Box::new(Var(divisor)))
                };
                Eq(Box::new(rem), Box::new(smtlib::bits64(0, 32)))
            };
            let domain = [2, 4, 8]
                .into_iter()
                .chain(extra)
                .map(|value| Eq(Box::new(Var(divisor)), Box::new(smtlib::bits64(value, 32))))
                .reduce(|a, b| Or(Box::new(a), Box::new(b)))
                .unwrap();
            let sum = (0..160).fold(smtlib::bits64(0, 8), |sum, _| {
                let input = solver.declare_bitvector(8, info);
                Bvadd(Box::new(sum), Box::new(Var(input)))
            });
            let other = Eq(Box::new(sum), Box::new(smtlib::bits64(7, 8)));
            let target =
                And(Box::new(other), Box::new(And(Box::new(divisible(lhs)), Box::new(Not(Box::new(divisible(rhs)))))));
            solver.with_deferred_region_queries(|solver| {
                let tx = solver.start_transaction();
                solver.assert(domain);
                let before = z3_timeout::test_query_count();
                assert_eq!(
                    solver.check_region_prefix_candidate(&target, info),
                    if extra.is_some() { Sat } else { Unsat }
                );
                assert_eq!(
                    z3_timeout::test_query_count() - before,
                    if extra.is_some() { 2 } else { 1 },
                    "可能有零或非二幂除数时须核验完整组及其见证"
                );
                if extra.is_some() {
                    assert_eq!(solver.cached_bool_value(&target).unwrap(), Some(true));
                }
                solver.rollback_transaction(tx);
            });
            assert_eq!(solver.check_sat_with(&target, info), Sat, "回滚除数条件后存在反例");
        }
    });
}

#[test]
fn failure_dependency_slice_follows_transitive_aliases_without_certifying_a_relaxed_sat_leaf() {
    in_default_process(
        "failure_dependency_slice_follows_transitive_aliases_without_certifying_a_relaxed_sat_leaf",
        || {
            let ctx = Context::new(Config::new());
            let loc = SourceLoc::unknown();
            let mut s = Solver::<B64>::new(&ctx);
            let x = s.declare_bitvector(8, loc);
            let alias = s.declare_bitvector(8, loc);
            let is_value = |v, n| Eq(Box::new(Var(v)), Box::new(smtlib::bits64(n, 8)));
            s.assert(Eq(Box::new(Var(alias)), Box::new(Bvadd(Box::new(Var(x)), Box::new(smtlib::bits64(1, 8))))));
            s.assert(is_value(x, 2));
            let data = s.declare_bitvector(8, loc);
            let payload = s.declare_bitvector(8, loc);
            s.assert(Eq(Box::new(Var(payload)), Box::new(Bvmul(Box::new(Var(data)), Box::new(Var(x))))));
            let dead = s.define_const(is_value(alias, 9), loc);
            let live = s.define_const(is_value(alias, 3), loc);
            let entry = checkpoint(&mut s);
            let mut replay = ArmErrorReplay::new(&ctx);
            assert!(replay.sliced_contradiction(&entry, dead, loc), "沿定义找到 x=2 后可证不可达");
            assert!(!replay.sliced_contradiction(&entry, live, loc), "局部可满足不能认证完整失败叶");
            let mut branch = Solver::from_checkpoint(&ctx, entry.clone());
            branch.assert(is_value(data, 3));
            branch.assert(is_value(payload, 7));
            let bad = checkpoint(&mut branch);
            assert!(!replay.sliced_contradiction(&bad, live, loc), "与目标无关的矛盾只由完整公式发现");
            assert_eq!(s.check_arm_error(live, &bad, loc, None), Some(Unsat));
            assert_eq!(s.check_arm_error(live, &entry, loc, None), Some(Sat));
        },
    );
}

#[test]
fn repeated_fields_use_a_divisor_from_small_premises() {
    in_default_process("repeated_fields_use_a_divisor_from_small_premises", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let fields: Vec<_> = (0..12).map(|_| solver.declare_bitvector(12, info)).collect();
        for &field in &fields {
            solver.assert(Neq(Box::new(Extract(6, 5, Box::new(Var(field)))), Box::new(smtlib::bits64(2, 2))));
        }
        let control = solver.declare_bitvector(12, info);
        let choice = |value| Eq(Box::new(Var(control)), Box::new(smtlib::bits64(value, 12)));
        solver.assert(Or(Box::new(choice(3)), Box::new(choice(7))));
        let sum = (0..160).fold(Var(fields[7]), |sum, _| {
            let input = solver.declare_bitvector(12, info);
            Bvadd(Box::new(sum), Box::new(Var(input)))
        });
        let goal = Eq(Box::new(Bvurem(Box::new(sum), Box::new(Var(control)))), Box::new(smtlib::bits64(0, 12)));
        solver.with_deferred_region_queries(|solver| {
            let tx = solver.start_transaction_with_guard(Some(choice(7)));
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_region_prefix_candidate(&goal, info), Sat);
            assert_eq!(z3_timeout::test_query_count() - before, 1, "种子模型已满足完整公式，直接交付");
            assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(true));
            assert_eq!(solver.cached_bool_value(&choice(7)).unwrap(), Some(true));
            assert_eq!(solver.check_region_prefix_candidate(&choice(3), info), Unsat);
            solver.rollback_transaction(tx);
        });
        assert_eq!(solver.check_sat_with(&choice(3), info), Sat);
        let mut path = Solver::from_checkpoint(&ctx, checkpoint(&mut solver));
        path.assert(choice(7));
        let extra = path.declare_bitvector(12, info);
        let sum = (0..160).fold(Var(extra), |sum, _| {
            let input = path.declare_bitvector(12, info);
            Bvadd(Box::new(sum), Box::new(Var(input)))
        });
        let payload = Eq(Box::new(sum), Box::new(smtlib::bits64(7, 12)));
        path.assert(And(Box::new(goal.clone()), Box::new(payload.clone())));
        let before = z3_timeout::test_query_count();
        assert_eq!(path.check_sat(info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 2, "普通路径也从小前提取得除数，然后验真完整模型");
        assert_eq!(path.cached_bool_value(&choice(7)).unwrap(), Some(true));
        assert_eq!(path.cached_bool_value(&goal).unwrap(), Some(true));
        assert_eq!(path.cached_bool_value(&payload).unwrap(), Some(true));
    });
}

#[test]
fn repeated_field_witness_expires_between_seed_and_completion() {
    in_default_process("repeated_field_witness_expires_between_seed_and_completion", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for requires_completion in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let fields: Vec<_> = (0..8).map(|_| solver.declare_bitvector(12, info)).collect();
            for &field in &fields {
                solver.assert(Neq(Box::new(Extract(6, 5, Box::new(Var(field)))), Box::new(smtlib::bits64(2, 2))));
            }
            let control = solver.declare_bitvector(12, info);
            let choice = |value| entry_eq(Var(control), smtlib::bits64(value, 12));
            solver.assert(Or(Box::new(choice(3)), Box::new(choice(7))));
            let sum = (0..160).fold(Var(fields[7]), |sum, _| {
                let input = solver.declare_bitvector(12, info);
                Bvadd(Box::new(sum), Box::new(Var(input)))
            });
            if requires_completion {
                solver.assert(entry_eq(sum.clone(), smtlib::bits64(21, 12)));
            }
            solver.assert(entry_eq(Bvurem(Box::new(sum), Box::new(Var(control))), smtlib::bits64(0, 12)));
            let guard = entry_eq(Var(fields[0]), smtlib::bits64(0, 12));
            let purpose = || query::QueryPurpose::EntryBranchFeasibility(Some(&guard));
            let mut reference = Solver::<B64>::from_checkpoint(&ctx, checkpoint(&mut solver));
            let before = z3_timeout::test_query_count();
            assert_eq!(reference.check_sat_with_strategy(&guard, info, purpose()), Sat);
            assert_eq!(z3_timeout::test_query_count() - before, if requires_completion { 2 } else { 1 });
            assert_eq!(z3_timeout::last_solver_query().1, 0, "预算充足时由独立试证交付");

            let before = z3_timeout::test_query_count();
            // 只让种子真实求解。若经过完整查询，第二次调用会收到注入的未决结果。
            witness_shadow::EXPIRE_AFTER_QUERY.set(Some(before + 1));
            let result = test_queries::with_results([None, Some(Z3_L_UNDEF)], || {
                solver.check_sat_with_strategy(&guard, info, purpose())
            });
            witness_shadow::EXPIRE_AFTER_QUERY.set(None);
            assert!(matches!(result, Error(SmtError::Z3Unknown(_))), "{result:?}");
            assert_eq!(z3_timeout::test_query_count() - before, 2);
            assert_eq!(z3_timeout::last_solver_query(), (solver.z3_solver as usize, 1), "第二次必须求解完整分支");
            assert!(!solver.has_stashed_model());
        }
    });
}

#[test]
fn partitioned_exit_uses_complete_first_check_only_for_fragment_errors() {
    in_default_process("partitioned_exit_uses_complete_first_check_only_for_fragment_errors", || {
        for partitioned in [false, true] {
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let loc = SourceLoc::unknown();
            let input = solver.declare_bitvector(8, loc);
            let select = solver.declare_const(smtlib::Ty::Bool, loc);
            let actual = solver.declare_bitvector(8, loc);
            solver.assert_eq(Var(input), smtlib::bits64(7, 8));
            let scope = solver.start_transaction_with_guard(Some(Var(select)));
            solver.assert_eq(Var(actual), Bvadd(Box::new(Var(input)), Box::new(smtlib::bits64(2, 8))));
            assert_eq!(solver.check_region_exit(loc, partitioned, select), Some(Sat));
            let (used, assumptions) = z3_timeout::last_solver_query();
            assert_eq!(used != solver.z3_solver as usize, partitioned, "仅认证已拆片的失败出口时使用完整公式首查");
            if partitioned {
                assert_eq!(assumptions, 0);
            }
            let mut model = solver.take_stashed_model().unwrap();
            assert_eq!(model.get_var(actual).unwrap().unwrap_exp(), smtlib::bits64(9, 8));
            assert_eq!(model.get_var(select).unwrap().unwrap_exp(), Bool(true));
            drop(model);
            let arm = solver.start_transaction_with_guard(Some(Not(Box::new(Var(select)))));
            assert_eq!(solver.check_region_exit(loc, partitioned, select), Some(Unsat));
            solver.rollback_transaction(arm);
            solver.rollback_transaction(scope);
            solver.assert(Not(Box::new(Var(select))));
            assert_eq!(solver.check_sat(loc), Sat);
        }
    });
}

#[test]
fn exit_witness_repairs_control_partition_and_checks_the_original_formula() {
    in_default_process("exit_witness_repairs_control_partition_and_checks_the_original_formula", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let control = solver.declare_bitvector(8, info);
        let payload = solver.declare_bitvector(8, info);
        let choice = |n| Eq(Box::new(Var(control)), Box::new(smtlib::bits64(n, 8)));
        let data = Eq(Box::new(Var(payload)), Box::new(smtlib::bits64(42, 8)));
        let first = choice(3);
        let second = choice(7);
        let domain = Or(Box::new(first.clone()), Box::new(second.clone()));
        let blocked = Not(Box::new(first.clone()));
        let control_guard = solver.define_const(domain.clone(), info);
        let sum = (0..160).fold(Var(payload), |sum, _| {
            let input = solver.declare_bitvector(8, info);
            Bvadd(Box::new(sum), Box::new(Var(input)))
        });
        let wide = Eq(Box::new(sum), Box::new(smtlib::bits64(42, 8)));
        solver.assert(wide.clone());
        solver.assert(data.clone());
        assert_eq!(solver.check_sat_with(&choice(1), info), Sat);

        let tx = solver.start_transaction();
        solver.assert(blocked.clone());
        solver.assert(domain.clone());
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_region_exit(info, false, control_guard), Some(Sat));
        assert_eq!(z3_timeout::test_query_count() - before, 0, "存量见证只需修补控制量");
        for condition in [&wide, &data, &domain, &blocked, &second] {
            assert_eq!(solver.cached_bool_value(condition).unwrap(), Some(true));
        }

        solver.assert(Not(Box::new(second.clone())));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_region_exit(info, false, control_guard), Some(Unsat), "全部控制片都不可达");
        assert_eq!(z3_timeout::test_query_count() - before, 0, "各片的矛盾可直接由控制守卫消去");
        solver.rollback_transaction(tx);
        assert_eq!(solver.check_sat_with(&first, info), Sat);

        let mut point = checkpoint(&mut solver);
        point.witnesses = WitnessPool::default();
        let mut unseeded = Solver::<B64>::from_checkpoint(&ctx, point);
        let tx = unseeded.start_transaction();
        unseeded.assert(domain.clone());
        unseeded.assert(blocked.clone());
        let before = z3_timeout::test_query_count();
        assert_eq!(unseeded.check_region_exit(info, false, control_guard), Some(Sat));
        assert_eq!(z3_timeout::test_query_count() - before, 2, "短前提选值后只查询固定输入的剩余公式");
        for condition in [&wide, &data, &domain, &blocked, &second] {
            assert_eq!(unseeded.cached_bool_value(condition).unwrap(), Some(true));
        }
        unseeded.rollback_transaction(tx);
    });
}

#[test]
fn entry_branch_witness_verifies_the_full_prefix_and_constructor_polarity() {
    in_default_process("entry_branch_witness_verifies_the_full_prefix_and_constructor_polarity", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (native_enum, blocked, seed_conflict, injected, checks, main_checked, expected) in [
            (false, false, false, &[][..], 2, false, Sat),
            (false, true, false, &[], 1, true, Unsat),
            (true, false, false, &[], 2, false, Sat),
            (true, true, false, &[], 1, true, Unsat),
            (true, false, true, &[], 2, false, Sat),
            (false, false, false, &[Some(Z3_L_UNDEF)], 2, true, Sat),
            (false, false, false, &[None, Some(Z3_L_UNDEF)], 3, true, Sat),
        ] {
            let mut solver = Solver::<B64>::new(&ctx);
            let mode = solver.declare_bitvector(8, info);
            let payload = solver.declare_bitvector(8, info);
            let mode_is = |n| Eq(Box::new(Var(mode)), Box::new(smtlib::bits64(n, 8)));
            let matched = mode_is(2);
            let partial = mode_is(3);
            let match_guard = solver.define_const(matched.clone(), info);
            let partial_guard = solver.define_const(partial.clone(), info);
            let absent = Name::from_u32(1);
            let enum_id = native_enum.then(|| solver.get_enum(Name::from_u32(4), 3));
            let label = |member| match enum_id {
                Some(enum_id) => Enum(EnumMember { enum_id, member }),
                None => Name::from_u32(member as u32 + 1).to_smt(),
            };
            let tag = solver.with_def_attrs(DefAttrs::default().join_choice(), |solver| {
                let inner =
                    solver.define_const(Ite(Box::new(Var(match_guard)), Box::new(label(1)), Box::new(label(0))), info);
                solver.define_const(Ite(Box::new(Var(partial_guard)), Box::new(label(2)), Box::new(Var(inner))), info)
            });
            let mismatch = Var(if native_enum {
                solver.define_const(Neq(Box::new(label(0)), Box::new(Var(tag))), info)
            } else {
                solver.define_ctor_mismatch(tag, absent, info)
            });
            let sum = (0..160).fold(Var(payload), |sum, _| {
                let input = solver.declare_bitvector(8, info);
                Bvadd(Box::new(sum), Box::new(Var(input)))
            });
            let wide = Eq(Box::new(sum), Box::new(smtlib::bits64(42, 8)));
            let data = Eq(Box::new(Var(payload)), Box::new(smtlib::bits64(11, 8)));
            solver.assert(wide.clone());
            solver.assert(data.clone());
            let mut validate = vec![wide.clone(), data.clone(), mismatch.clone()];
            if seed_conflict {
                let input = solver.declare_bitvector(8, info);
                let low_bit = Eq(Box::new(Extract(0, 0, Box::new(Var(input)))), Box::new(smtlib::bits64(1, 1)));
                let input_is = |n| Box::new(Eq(Box::new(Var(input)), Box::new(smtlib::bits64(n, 8))));
                let long = Or(
                    Box::new(And(Box::new(wide.clone()), input_is(129))),
                    Box::new(And(Box::new(Not(Box::new(wide.clone()))), input_is(131))),
                );
                solver.assert(low_bit.clone());
                solver.assert(long.clone());
                validate.extend([low_bit, long]);
            }
            if blocked {
                solver.assert(Not(Box::new(matched)));
            }
            if blocked || !injected.is_empty() {
                // 固定一侧不可达，使注入未决后只能交给主求解器。
                let excluded = Not(Box::new(partial));
                solver.assert(excluded.clone());
                validate.push(excluded);
            }

            let main = solver.z3_solver as usize;
            let before = z3_timeout::test_query_count();
            let result = test_queries::with_results(injected.iter().copied(), || {
                solver.check_sat_with_for_branch(&mismatch, info, false)
            });
            assert_eq!(result.as_ref(), Some(&expected));
            assert_eq!(z3_timeout::test_query_count() - before, checks);
            if main_checked {
                assert_eq!(z3_timeout::last_solver_query(), (main, 1), "由主求解器检查完整分支");
            } else {
                let (queried, assumptions) = z3_timeout::last_solver_query();
                assert_ne!(queried, main, "试值及补全各查询一次");
                assert_eq!(assumptions, 0);
            }
            if expected == Sat {
                for condition in validate {
                    assert_eq!(solver.cached_bool_value(&condition).unwrap(), Some(true));
                }
            }
        }
    });
}

#[test]
fn entry_branch_witness_prefers_a_selector_inside_the_target() {
    in_default_process("entry_branch_witness_prefers_a_selector_inside_the_target", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let mode = solver.declare_bitvector(8, info);
        let mode_is = |n| Eq(Box::new(Var(mode)), Box::new(smtlib::bits64(n, 8)));
        let off = solver.define_const(mode_is(0), info);
        let select = solver.define_const(mode_is(1), info);
        let left = solver.declare_const(Ty::Bool, info);
        let right = solver.declare_const(Ty::Bool, info);
        let merged = solver.with_def_attrs(DefAttrs::default().join_choice(), |solver| {
            solver.define_const(Var(off), info);
            solver.define_const(Ite(Box::new(Var(select)), Box::new(Var(left)), Box::new(Var(right))), info)
        });
        let target = Not(Box::new(Or(Box::new(Var(off)), Box::new(Var(merged)))));
        let target = solver.translate_exp(&target);
        let chosen = solver.entry_join_guard(&target).unwrap();
        assert_eq!(chosen.z3_ast, solver.translate_exp(&Var(select)).z3_ast);
    });
}

fn entry_xor(solver: &mut Solver<B64>, info: SourceLoc) -> Exp<Sym> {
    let first = solver.declare_bitvector(8, info);
    (0..136).fold(Var(first), |xor, _| {
        let input = solver.declare_bitvector(8, info);
        let next = solver.define_const(Bvxor(Box::new(xor), Box::new(Var(input))), info);
        Var(next)
    })
}

fn entry_eq(left: Exp<Sym>, right: Exp<Sym>) -> Exp<Sym> {
    Eq(Box::new(left), Box::new(right))
}

fn entry_and(left: Exp<Sym>, right: Exp<Sym>) -> Exp<Sym> {
    And(Box::new(left), Box::new(right))
}

#[test]
fn optional_bool_proof_stops_preparation_at_expiry() {
    in_default_process("optional_bool_proof_stops_preparation_at_expiry", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let root = Ast::mk_bool(&ctx, true);
        z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::ZERO);
        let budget = z3_timeout::OptionalBoolProof::start(info).unwrap();
        assert!(matches!(
            finite_domain::singleton::boolean_proof_assumptions(&ctx, [root.z3_ast], None),
            finite_domain::singleton::SingletonOutcome::Stopped
        ));
        assert_eq!(
            solver.flat_query(&[], 0, &[], None, info, query::FlatQueryMode::BooleanProof).err(),
            Some(SmtError::DeferredQuery { source_loc: info, purpose: "boolean_proof" })
        );
        drop(budget);
    });
}

#[test]
fn optional_bool_proof_limits_simplification_after_cached_witness() {
    in_default_process("optional_bool_proof_limits_simplification_after_cached_witness", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let goal = Var(solver.declare_const(Ty::Bool, info));
        assert_eq!(solver.check_sat_with(&goal, info), Sat);
        let before = AST_SIMPLIFY_CALLS.get();
        z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::ZERO);
        assert_eq!(solver.check_sat_with_for_bool(&goal, info), Sat);
        assert_eq!(AST_SIMPLIFY_CALLS.get(), before);
        let expired = Unproven(SmtError::DeferredQuery { source_loc: info, purpose: "boolean_proof" });
        assert_eq!(solver.check_sat_with_for_bool(&Bool(false), info), expired);
        assert!(solver.bool_proof_expired());
        assert_eq!(AST_SIMPLIFY_CALLS.get(), before);
        // 目标恒假，无需原生搜索。只有化简本身登记看门线程才会触发中断。
        z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::from_millis(100));
        z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
        assert_eq!(solver.check_sat_with_for_bool(&Bool(false), info), expired);
        assert!(!z3_timeout::TEST_WAIT_FOR_WATCHDOG.get());
        assert_eq!(AST_SIMPLIFY_CALLS.get(), before + 1);
        assert!(z3_timeout::query_deadline().is_none());
        assert_eq!(solver.check_sat_with(&Bool(false), info), Unsat);
    });
}

#[cfg(has_bitwuzla)]
#[test]
fn optional_bool_proof_checks_the_path_for_a_simplified_tautology() {
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::optional_bool_proof_checks_the_path_for_a_simplified_tautology"
    )) {
        return;
    }
    configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let word = flat_query_prefix(&mut solver, info);
    let tautology = entry_eq(Var(word), Var(word));
    let (release, gate) = std::sync::mpsc::channel();
    bitwuzla::TEST_START_SEARCH.set(Some(gate));
    let result = solver.check_sat_with_for_bool(&tautology, info);
    release.send(()).unwrap();
    assert_eq!(result, Unproven(SmtError::DeferredQuery { source_loc: info, purpose: "boolean_proof" }));
    assert!(bitwuzla::TEST_START_SEARCH.take().is_none());
    assert!(!solver.has_stashed_model());
    z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::from_secs(5));
    assert_eq!(solver.check_sat_with_for_bool(&tautology, info), Sat);
    solver.assert_eq(Var(word), smtlib::bits64(514, 16));
    assert_eq!(solver.check_sat_with_for_bool(&tautology, info), Unsat);
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn optional_bool_proof_cached_model_uses_the_outer_deadline() {
    in_default_process("optional_bool_proof_cached_model_uses_the_outer_deadline", || {
        configure_z3_timeout(Some(Duration::from_secs(1)));
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let goal = Var(solver.declare_const(Ty::Bool, info));
        assert_eq!(solver.check_sat_with(&goal, info), Sat);
        z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::ZERO);
        z3_timeout::TEST_INTERRUPT_NEXT_MODEL_EVAL.set(true);
        let outer = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_millis(50), info);
        let result = z3_timeout::with_query_deadline(outer, || solver.check_sat_with_for_bool(&goal, info));
        let Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) = result else {
            panic!("缓存求值应报告外层超时，实际为 {result:?}");
        };
        assert_eq!(timeout.operation, SmtOperation::ModelEval);
        assert_eq!(timeout.limit, Duration::from_millis(50));
        assert!(!z3_timeout::TEST_INTERRUPT_NEXT_MODEL_EVAL.get());
        assert!(!solver.bool_proof_expired());
        assert_eq!(solver.check_sat_with_for_bool(&goal, info), Sat);
    });
}

#[cfg(has_bitwuzla)]
#[test]
fn optional_bool_proof_interrupts_race_and_discards_prefix() {
    if !crate::run_in_test_process(concat!(module_path!(), "::optional_bool_proof_interrupts_race_and_discards_prefix"))
    {
        return;
    }
    configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
    #[cfg(feature = "smt-thread-interrupt")]
    let directory = std::env::temp_dir().join(format!("isla-optional-proof-{}", std::process::id()));
    #[cfg(feature = "smt-thread-interrupt")]
    {
        configure_z3_timeout(Some(Duration::from_secs(60)));
        configure_smt_timeout_dump(SmtTimeoutDumpConfig {
            action: SmtTimeoutAction::Panic,
            directory: directory.clone(),
            ..Default::default()
        });
    }
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    flat_query_prefix(&mut solver, info);
    // 与 QF_ABV 竞速中断测试相同，尝试把 2^127 - 1 写成两个大于 1 的因子的积。
    let mut factor = || {
        let x = solver.declare_bitvector(128, info);
        solver.assert(Bvugt(Box::new(Var(x)), Box::new(ZeroExtend(64, Box::new(smtlib::bits64(1, 64))))));
        Box::new(ZeroExtend(128, Box::new(Var(x))))
    };
    let product = Bvmul(factor(), factor());
    let hard = entry_and(
        entry_eq(entry_xor(&mut solver, info), smtlib::bits64(129, 8)),
        entry_eq(product, ZeroExtend(129, Box::new(Bits(vec![true; 127])))),
    );
    let index = entry_xor(&mut solver, info);
    let easy = entry_eq(Bvsrem(Box::new(index), Box::new(smtlib::bits64(10, 8))), smtlib::bits64(5, 8));
    enable_native_check_count();
    z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::from_millis(300));
    // 缩短竞速等待，让两个后端都在子时限内开始搜索。
    bitwuzla::TEST_RACE_NOW.set(true);
    let result = solver.check_sat_with_for_bool(&hard, info);
    assert_eq!(result, Unproven(SmtError::DeferredQuery { source_loc: info, purpose: "boolean_proof" }));
    assert_eq!(native_check_count(), 2);
    assert!(solver.bitwuzla_boolean.is_none());
    assert!(!solver.has_stashed_model());
    assert_eq!(path_smt_stats().timeouts, 0);
    #[cfg(feature = "smt-thread-interrupt")]
    assert!(!directory.exists());
    // 验真到期同样不能发布见证，也不能污染下一次检查。
    z3_timeout::TEST_INTERRUPT_NEXT_MODEL_EVAL.set(true);
    assert_eq!(solver.check_sat_with_for_bool(&easy, info), result);
    assert!(!z3_timeout::TEST_INTERRUPT_NEXT_MODEL_EVAL.get());
    assert!(!solver.has_stashed_model());
    assert!(solver.bitwuzla_boolean.is_none());
    assert_eq!(path_smt_stats().timeouts, 0);
    // 模拟原生预处理尚未轮询停止回调。调用方必须能先返回，再放行原生线程。
    let (release, gate) = std::sync::mpsc::channel();
    bitwuzla::TEST_START_SEARCH.set(Some(gate));
    assert_eq!(solver.check_sat_with_for_bool(&easy, info), result);
    assert!(bitwuzla::TEST_START_SEARCH.take().is_none());
    assert!(solver.bool_proof_expired());
    assert!(!solver.has_stashed_model());
    assert!(solver.bitwuzla_boolean.is_none());
    release.send(()).unwrap();
    z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::from_secs(30));
    assert_eq!(solver.check_sat_with_for_bool(&easy, info), Sat);
    assert_eq!(bitwuzla::TEST_SESSIONS.get(), 4);
    assert!(solver.bitwuzla_boolean.is_some());
    assert_eq!(solver.cached_bool_value(&easy).unwrap(), Some(true));
}

#[cfg(has_bitwuzla)]
#[test]
fn optional_bool_proof_skips_second_polarity_after_expiry() {
    if !crate::run_in_test_process(concat!(module_path!(), "::optional_bool_proof_skips_second_polarity_after_expiry"))
    {
        return;
    }
    configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    flat_query_prefix(&mut solver, info);
    let index = entry_xor(&mut solver, info);
    let rem = solver.define_const(Bvsrem(Box::new(index), Box::new(smtlib::bits64(10, 8))), info);
    enable_native_check_count();
    z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::from_millis(100));
    z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK.set(Some(Box::new(|_, _| {
        z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
    })));
    let value = solver.with_deferred_region_queries(|solver| {
        crate::primop::eq_bits(Val::Symbolic(rem), Val::Bits(B64::new(5, 8)), solver, info).unwrap()
    });
    assert!(matches!(value, Val::Symbolic(_)));
    assert_eq!(native_check_count(), 1);
    assert!(z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK.take().is_none());
    assert!(!z3_timeout::TEST_WAIT_FOR_WATCHDOG.get());
    assert_eq!(path_smt_stats().timeouts, 0);
    assert!(z3_timeout::query_deadline().is_none());
}

#[test]
fn optional_bool_proof_preserves_program_stop() {
    in_default_process("optional_bool_proof_preserves_program_stop", || {
        use crate::executor::program_control::{self, CheckScope, ProgramControl};

        let control = ProgramControl::install();
        let checks = CheckScope::enter(true);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let goal = Var(solver.declare_const(Ty::Bool, info));
        z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::from_millis(100));
        z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
        z3_timeout::TEST_AFTER_WATCHDOG.set(Some(Box::new(program_control::cancel_internal)));
        assert_eq!(solver.check_sat_with_for_bool(&goal, info), Error(SmtError::ProgramStopped));
        assert_eq!(path_smt_stats().timeouts, 0);
        drop(checks);
        drop(control);
        assert_eq!(solver.check_sat_with(&goal, info), Sat);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn optional_bool_proof_preserves_mandatory_and_short_outer_timeouts() {
    in_default_process("optional_bool_proof_preserves_mandatory_and_short_outer_timeouts", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let goal = Var(solver.declare_const(Ty::Bool, info));
        z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::from_millis(100));
        for (purpose, millis) in [(query::QueryPurpose::General, 200), (query::QueryPurpose::BooleanProof, 50)] {
            let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_millis(millis), info);
            z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
            let result =
                z3_timeout::with_query_deadline(deadline, || solver.check_sat_with_strategy(&goal, info, purpose));
            let Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) = result else {
                panic!("必须返回外层超时，实际为 {result:?}");
            };
            assert_eq!(timeout.limit, deadline.limit);
            assert!(Instant::now() >= deadline.until);
        }
        // 子时限先到，注销原生调用时外层也已到期，仍须报告外层超时。
        let outer = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_millis(200), info);
        z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
        z3_timeout::TEST_AFTER_WATCHDOG.set(Some(Box::new(move || {
            std::thread::sleep(outer.until.saturating_duration_since(Instant::now()));
        })));
        let result = z3_timeout::with_query_deadline(outer, || solver.check_sat_with_for_bool(&goal, info));
        assert!(matches!(result, Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(t))) if t.limit == outer.limit));
        assert_eq!(path_smt_stats().timeouts, 3);
    });
}

#[cfg(has_bitwuzla)]
#[test]
fn bitwuzla_boolean_proof_refutes_finite_choices_without_search() {
    if !query::tests::backend_child("smt::query_tests::bitwuzla_boolean_proof_refutes_finite_choices_without_search")
        || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    z3_timeout::enable_native_check_count();
    for deferred in [true, false] {
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        let byte = |value| smtlib::bits64(value, 8);
        let choice = solver.declare_bitvector(8, info);
        let is = |n| Box::new(entry_eq(Var(choice), byte(n)));
        solver.assert(Or(is(1), is(2)));
        let guard = entry_eq(entry_xor(&mut solver, info), byte(7));
        let goal = Or(is(3), Box::new(And(is(4), Box::new(guard))));
        assert_eq!(solver.finite_domain_bool(&goal), Some(false));
        let prove = |solver: &mut Solver<B64>| solver.check_sat_with_for_bool(&goal, info);
        let result = if deferred { solver.with_deferred_region_queries(prove) } else { prove(&mut solver) };
        assert_eq!(result, Unsat);
        assert_eq!(z3_timeout::native_check_count(), 0);
        assert_eq!(bitwuzla::TEST_SESSIONS.get(), 0);
        assert!(!solver.has_stashed_model());
    }
}

#[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
#[test]
fn bitwuzla_boolean_refutation_stops_at_query_deadline() {
    use finite_domain::projection::DURING_DEPENDENCY_PROPAGATION;
    if !query::tests::backend_child("smt::query_tests::bitwuzla_boolean_refutation_stops_at_query_deadline")
        || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    flat_query_prefix(&mut solver, info);
    let choice = solver.declare_bitvector(8, info);
    let is = |n| Box::new(entry_eq(Var(choice), smtlib::bits64(n, 8)));
    solver.assert(Or(is(1), is(2)));
    let guard = entry_eq(entry_xor(&mut solver, info), smtlib::bits64(7, 8));
    let goal = Or(is(3), Box::new(guard));
    reset_path_smt_stats();
    z3_timeout::enable_native_check_count();
    let substitutions = finite_domain::PROJECT_SUBSTITUTIONS.get();
    let proofs = finite_domain::BOOL_PROOF_CALLS.get();
    let expire = || {
        let deadline = z3_timeout::query_deadline().unwrap();
        std::thread::sleep(deadline.until.saturating_duration_since(Instant::now()));
    };
    DURING_DEPENDENCY_PROPAGATION.set(Some(expire));
    z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::from_millis(100));
    let outer = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(60), info);
    z3_timeout::with_query_deadline(outer, || {
        let result = solver.with_deferred_region_queries(|solver| solver.check_sat_with_for_bool(&goal, info));
        assert_eq!(result, Unproven(SmtError::DeferredQuery { source_loc: info, purpose: "boolean_proof" }));
        assert_eq!(z3_timeout::query_deadline().unwrap().until, outer.until);
    });
    assert!(DURING_DEPENDENCY_PROPAGATION.take().is_none());
    assert_eq!(path_smt_stats().timeouts, 0);
    assert_eq!(finite_domain::PROJECT_SUBSTITUTIONS.get(), substitutions);
    z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::from_secs(30));
    DURING_DEPENDENCY_PROPAGATION.set(Some(expire));
    let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_millis(500), info);
    let result = z3_timeout::with_query_deadline(deadline, || {
        solver.with_deferred_region_queries(|solver| solver.check_sat_with_for_bool(&goal, info))
    });
    assert_eq!(finite_domain::BOOL_PROOF_CALLS.get() - proofs, 2);
    assert!(DURING_DEPENDENCY_PROPAGATION.take().is_none());
    let Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) = result else {
        panic!("有限域反证到期必须返回逻辑超时，实际为 {result:?}");
    };
    assert_eq!(timeout.operation, SmtOperation::CheckSatAssuming);
    assert_eq!(timeout.query_purpose, "boolean_proof");
    assert_eq!(path_smt_stats().timeouts, 1);
    assert_eq!(path_smt_stats().calls, 0);
    assert_eq!(z3_timeout::native_check_count(), 0);
    assert_eq!(finite_domain::PROJECT_SUBSTITUTIONS.get(), substitutions);
    assert!(!solver.has_stashed_model());
    // 后续反证仍可完成同一候选的依赖传播和代入。
    assert_eq!(solver.finite_domain_bool(&goal), None);
    assert!(finite_domain::PROJECT_SUBSTITUTIONS.get() > substitutions);
}

#[cfg(has_bitwuzla)]
#[test]
fn bitwuzla_boolean_proofs_share_prefix_and_retract_goals() {
    if !query::tests::backend_child("smt::query_tests::bitwuzla_boolean_proofs_share_prefix_and_retract_goals")
        || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    check_boolean_prefix_reuse(|solver, enum_id, info| Var(solver.declare_const(Ty::Enum(enum_id), info)));
}

#[cfg(has_bitwuzla)]
#[test]
fn bitwuzla_boolean_proofs_reuse_enum_array() {
    if !query::tests::backend_child("smt::query_tests::bitwuzla_boolean_proofs_reuse_enum_array")
        || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    check_boolean_prefix_reuse(|solver, enum_id, info| {
        let ty = Ty::Enum(enum_id);
        let array = solver.declare_const(Ty::Array(Box::new(ty.clone()), Box::new(ty)), info);
        Select(Box::new(Var(array)), Box::new(Enum(EnumMember { enum_id, member: 0 })))
    });
}

#[cfg(has_bitwuzla)]
#[test]
fn bitwuzla_boolean_proofs_reuse_enum_function() {
    if !query::tests::backend_child("smt::query_tests::bitwuzla_boolean_proofs_reuse_enum_function")
        || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    check_boolean_prefix_reuse(|solver, enum_id, _| {
        let function = solver.fresh();
        solver.add(Def::DeclareFun(function, vec![Ty::Enum(enum_id)], Ty::Enum(enum_id)));
        App(function, vec![Enum(EnumMember { enum_id, member: 0 })])
    });
}

#[cfg(has_bitwuzla)]
fn check_boolean_prefix_reuse(input: impl FnOnce(&mut Solver<B64>, EnumId, SourceLoc) -> Exp<Sym>) {
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    // 唯一的公共断言含枚举，重新分配编码会使整条前缀无法复用。
    let enum_id = solver.get_enum(Name::from_u32(106), 3);
    let active = entry_eq(input(&mut solver, enum_id, info), Enum(EnumMember { enum_id, member: 1 }));
    let guard = (0..5).fold(Bool(true), |guard, _| large_active_guard(&mut solver, info, guard));
    solver.assert(entry_eq(active, guard));
    let index = entry_xor(&mut solver, info);
    let byte = |value| smtlib::bits64(value, 8);
    let goal = entry_eq(Bvsrem(Box::new(index.clone()), Box::new(byte(10))), byte(5));
    z3_timeout::enable_native_check_count();
    for (address, expected, checks) in [(6, Unsat, 1), (5, Sat, 2)] {
        solver.with_deferred_region_queries(|solver| {
            let tx = solver.start_transaction_with_guard(Some(entry_eq(index.clone(), byte(address))));
            assert_eq!(solver.check_sat_with_for_bool(&goal, info), expected);
            if expected == Sat {
                // 已验真的模型同时满足原目标和当前臂，重复读取无需原生检查。
                assert_eq!(solver.check_sat_with_for_bool(&goal, info), Sat);
                assert_eq!(solver.cached_bool_value(&entry_eq(index.clone(), byte(5))).unwrap(), Some(true));
            }
            assert_eq!(z3_timeout::native_check_count(), checks);
            assert_eq!(bitwuzla::TEST_SESSIONS.get(), 1);
            solver.rollback_transaction(tx);
        });
    }
}

#[cfg(has_bitwuzla)]
#[test]
fn bitwuzla_qfabv_race_discards_interrupted_prefix() {
    if !query::tests::backend_child("smt::query_tests::bitwuzla_qfabv_race_discards_interrupted_prefix")
        || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let index = entry_xor(&mut solver, info);
    let byte = |value| smtlib::bits64(value, 8);
    let guard = (0..5).fold(entry_eq(index.clone(), byte(6)), |guard, _| large_active_guard(&mut solver, info, guard));
    let remainder = Bvsrem(Box::new(index), Box::new(byte(10)));
    solver.with_deferred_region_queries(|solver| {
        let tx = solver.start_transaction_with_guard(Some(guard));
        let goal = |n| entry_eq(remainder.clone(), byte(n));
        assert_eq!(solver.check_sat_with_for_bool(&goal(4), info), Unsat);
        assert_eq!(bitwuzla::TEST_Z3_RESULTS.take(), vec![]);
        assert!(solver.bitwuzla_boolean.is_some());
        bitwuzla::TEST_RACE_NOW.set(true);
        assert_eq!(solver.check_sat_with_for_bool(&goal(5), info), Unsat);
        assert_eq!(bitwuzla::TEST_Z3_RESULTS.take(), vec![(Z3_L_FALSE, true)]);
        assert!(solver.bitwuzla_boolean.is_none());
        assert_eq!(bitwuzla::TEST_SESSIONS.get(), 1);
        bitwuzla::TEST_RACE_NOW.set(true);
        assert_eq!(solver.check_sat_with_for_bool(&goal(6), info), Sat);
        assert_eq!(bitwuzla::TEST_Z3_RESULTS.take(), vec![(Z3_L_TRUE, false)]);
        assert_eq!(bitwuzla::TEST_SESSIONS.get(), 2);
        assert!(solver.bitwuzla_boolean.is_some());
        solver.rollback_transaction(tx);
    });
}

#[cfg(has_bitwuzla)]
#[test]
fn bitwuzla_boolean_proofs_reuse_only_current_arm() {
    if !query::tests::backend_child("smt::query_tests::bitwuzla_boolean_proofs_reuse_only_current_arm")
        || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let index = entry_xor(&mut solver, info);
    let byte = |value| smtlib::bits64(value, 8);
    let guard = (0..5).fold(entry_eq(index.clone(), byte(6)), |guard, _| large_active_guard(&mut solver, info, guard));
    let remainder = Bvsrem(Box::new(index.clone()), Box::new(byte(10)));
    z3_timeout::enable_native_check_count();
    solver.with_deferred_region_queries(|solver| {
        let tx = solver.start_transaction_with_guard(Some(guard));
        for value in [4, 5] {
            assert_eq!(solver.check_sat_with_for_bool(&entry_eq(remainder.clone(), byte(value)), info), Unsat);
        }
        assert_eq!(z3_timeout::native_check_count(), 2);
        assert_eq!(bitwuzla::TEST_SESSIONS.get(), 1);
        solver.rollback_transaction(tx);
        let next = (0..5).fold(entry_eq(index, byte(5)), |guard, _| large_active_guard(solver, info, guard));
        let tx = solver.start_transaction_with_guard(Some(next));
        assert_eq!(solver.check_sat_with_for_bool(&entry_eq(remainder, byte(5)), info), Sat);
        assert_eq!(z3_timeout::native_check_count(), 3);
        solver.rollback_transaction(tx);
    });
}

#[cfg(has_bitwuzla)]
#[test]
fn bitwuzla_lowers_large_deferred_boolean_proofs_with_active_guards() {
    if !query::tests::backend_child(
        "smt::query_tests::bitwuzla_lowers_large_deferred_boolean_proofs_with_active_guards",
    ) || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    z3_timeout::enable_native_check_count();
    for (address, expected, has_model) in [(6, Sat, true), (5, Unsat, false)] {
        let mut solver = Solver::<B64>::new(&ctx);
        let prefix = flat_query_prefix(&mut solver, info);
        let enum_id = solver.get_enum(Name::from_u32(105), 5);
        let tag = solver.declare_const(Ty::Enum(enum_id), info);
        let label = |member| Enum(EnumMember { enum_id, member });
        let memory = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let byte = |value| smtlib::bits64(value, 8);
        let index = entry_xor(&mut solver, info);
        let cell = Select(Box::new(Var(memory)), Box::new(index.clone()));
        let remainder = Bvsrem(Box::new(index.clone()), Box::new(byte(10)));
        let goal = Not(Box::new(entry_eq(remainder, byte(5))));
        let guard = entry_eq(Var(tag), label(4));
        solver.with_deferred_region_queries(|solver| {
            let tx = solver.start_transaction_with_guard(Some(guard.clone()));
            solver.assert(entry_eq(cell.clone(), byte(7)));
            // 只有活动臂和缓冲断言同时生效，才能确定余数。
            let address = Ite(Box::new(guard.clone()), Box::new(byte(address)), Box::new(byte(9)));
            solver.assert(entry_eq(index.clone(), address));
            let projections = finite_domain::BOOL_PROOF_CALLS.get();
            let checks = z3_timeout::native_check_count();
            let sessions = bitwuzla::TEST_SESSIONS.get();
            z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK.set(Some(Box::new(|_, _| {
                assert_eq!(crate::executor::stats::region_progress::query_label(), "boolean_proof");
            })));
            assert_eq!(solver.check_sat_with_for_bool(&goal, info), expected);
            assert!(z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK.take().is_none());
            assert_eq!(finite_domain::BOOL_PROOF_CALLS.get() - projections, 1);
            assert_eq!(z3_timeout::native_check_count() - checks, 1);
            assert_eq!(bitwuzla::TEST_SESSIONS.get() - sessions, 1);
            assert_eq!(solver.has_stashed_model(), has_model);
            if expected == Sat {
                let mut model = Model::new(solver);
                for (term, value) in [
                    (Var(prefix), smtlib::bits64(513, 16)),
                    (Var(tag), label(4)),
                    (index.clone(), byte(6)),
                    (cell.clone(), byte(7)),
                    (goal, Bool(true)),
                ] {
                    assert_eq!(model.get_exp(&term).unwrap().unwrap_exp(), value);
                }
            }
            solver.rollback_transaction(tx);
            assert!(!solver.has_stashed_model());
        });
        // 新条件同时排斥旧臂守卫、地址和数组读，回滚后只有原前缀仍应生效。
        let next = entry_and(Not(Box::new(guard)), entry_and(entry_eq(index, byte(8)), entry_eq(cell, byte(3))));
        assert_eq!(solver.check_sat_with(&next, info), Sat);
        assert_eq!(solver.check_sat_with(&entry_eq(Var(prefix), smtlib::bits64(514, 16)), info), Unsat);
    }
}

#[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
#[test]
fn bitwuzla_deferred_boolean_verifies_before_caching_sat() {
    if !query::tests::backend_child("smt::query_tests::bitwuzla_deferred_boolean_verifies_before_caching_sat")
        || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
    {
        return;
    }
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    flat_query_prefix(&mut solver, info);
    // 纯位向量无需补全枚举或数组，第一次模型求值应来自完整原式验真。
    let index = entry_xor(&mut solver, info);
    let remainder = Bvsrem(Box::new(index), Box::new(smtlib::bits64(10, 8)));
    let goal = Not(Box::new(entry_eq(remainder, smtlib::bits64(5, 8))));
    // 外层先于子时限到期，验真必须报告外层模型求值超时。
    let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_millis(250), info);
    z3_timeout::TEST_INTERRUPT_NEXT_MODEL_EVAL.set(true);
    let result = z3_timeout::with_query_deadline(deadline, || {
        solver.with_deferred_region_queries(|solver| solver.check_sat_with_for_bool(&goal, info))
    });
    let Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) = result else {
        panic!("验真中断必须阻止发布 SAT，实际结果为 {result:?}");
    };
    assert_eq!(timeout.operation, SmtOperation::ModelEval);
    assert_eq!(timeout.query_purpose, "boolean_proof");
    assert_eq!(bitwuzla::TEST_SESSIONS.get(), 1);
    assert_eq!(path_smt_stats().timeouts, 1);
    assert!(!solver.has_stashed_model());
    assert!(!solver.last_check_was_sat());
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn deferred_boolean_timeout_keeps_query_purpose() {
    in_default_process("deferred_boolean_timeout_keeps_query_purpose", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let flag = solver.declare_const(Ty::Bool, info);
        reset_path_smt_stats();
        let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::ZERO, info);
        let result = z3_timeout::with_query_deadline(deadline, || {
            solver.with_deferred_region_queries(|solver| solver.check_sat_with_for_bool(&Var(flag), info))
        });
        let Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) = result else {
            panic!("逻辑查询应在原生检查前超时");
        };
        assert_eq!(timeout.operation, SmtOperation::CheckSatAssuming);
        assert_eq!(timeout.query_purpose, "boolean_proof");
        assert_eq!(crate::executor::stats::region_progress::query_label(), "unclassified");
        let stats = path_smt_stats();
        assert_eq!(stats.calls, 0);
        assert_eq!(stats.timeouts, 1);
        assert_eq!(stats.timeout_wall, timeout.operation_wall);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn logical_timeout_after_native_success_counts_only_the_timeout() {
    in_default_process("logical_timeout_after_native_success_counts_only_the_timeout", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        // 已有一次原生超时，收尾超时必须累加到同一条路径上。
        let mut previous = crate::timeout::SmtCallStats::empty();
        previous.record(SmtOperation::CheckSat, info, Duration::from_secs(1), true);
        restore_path_smt_stats(previous);
        let result = solver.run_logical_query(
            info,
            SmtOperation::CheckSat,
            || SmtDumpRequest::CheckSat,
            Some(Duration::from_millis(200)),
            |solver, started| {
                assert_eq!(solver.check_sat_deadline_inner(info, started), Sat);
                let deadline = z3_timeout::query_deadline().unwrap();
                std::thread::sleep(deadline.until.saturating_duration_since(Instant::now()));
                Sat
            },
        );
        let Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) = result else {
            panic!("原生检查成功后仍应计入收尾超时");
        };
        let stats = path_smt_stats();
        assert_eq!(stats.calls, 2);
        assert_eq!(stats.solver_checks, 2);
        assert_eq!(stats.timeouts, 2);
        assert_eq!(stats.timeout_wall, Duration::from_secs(1) + timeout.operation_wall);
    });
}

fn entry_check(solver: &mut Solver<B64>, target: &Exp<Sym>, info: SourceLoc) -> SmtResult {
    let before = z3_timeout::test_query_count();
    let result = solver.check_sat_with_strategy(target, info, query::QueryPurpose::EntryBranchFeasibility(None));
    assert_eq!(z3_timeout::test_query_count() - before, 1);
    let (checked, assumptions) = z3_timeout::last_solver_query();
    assert_ne!(checked, solver.z3_solver as usize, "大型入口查询应在独立求解器中运行");
    assert_eq!(assumptions, 0);
    result
}

#[test]
fn region_exit_sat_lowering_restores_the_complete_model() {
    in_default_process("region_exit_sat_lowering_restores_the_complete_model", || {
        let mut config = Config::new();
        // 通过现有配置跳过见证试值，直接检验完整查询分派。
        config.set_param_value("timeout", "10000");
        let ctx = Context::new(config);
        let info = SourceLoc::unknown();
        for buffered in [false, true] {
            let mut solver = Solver::<B64>::new_seeded(&ctx, 117);
            let control = solver.declare_const(Ty::Bool, info);
            let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
            let xor = entry_xor(&mut solver, info);
            let enum_id = solver.get_enum(Name::from_u32(4), 3);
            let tag = solver.declare_const(Ty::Enum(enum_id), info);
            let label = |member| Enum(EnumMember { enum_id, member });
            let byte = |value| smtlib::bits64(value, 8);
            let read = |index| Select(Box::new(Var(array)), Box::new(index));
            let returned = solver.define_const(read(xor.clone()), info);
            solver.assert(entry_eq(Var(tag), Ite(Box::new(Var(control)), Box::new(label(1)), Box::new(label(2)))));
            solver.assert(entry_eq(xor.clone(), byte(129)));
            solver.assert(entry_eq(read(byte(129)), byte(9)));
            let tx = if buffered {
                Some(solver.start_transaction_with_guard(Some(Var(control))))
            } else {
                solver.assert(Var(control));
                None
            };
            solver.assert(entry_eq(read(Bvadd(Box::new(xor.clone()), Box::new(byte(1)))), byte(7)));

            let main = solver.z3_solver;
            let native = || unsafe { CStr::from_ptr(Z3_solver_to_string(ctx.z3_ctx, main)).to_owned() };
            let assertions = native();
            let pending = solver.transaction_assertions();
            let trace = solver.trace().to_vec().len();
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_region_exit(info, false, control), Some(Sat));
            assert_eq!(z3_timeout::test_query_count() - before, 1);
            let (checked, assumptions) = z3_timeout::last_solver_query();
            assert_ne!(checked, main as usize, "大型正常出口应使用独立的 SAT 降低求解器");
            assert_eq!(assumptions, 0);
            assert_eq!(native(), assertions);
            assert_eq!(unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, main) }, if buffered { 1 } else { 0 });
            assert_eq!(solver.trace().to_vec().len(), trace);
            assert!(solver
                .transaction_assertions()
                .iter()
                .map(|ast| ast.z3_ast)
                .eq(pending.iter().map(|ast| ast.z3_ast)));

            let mut model = solver.take_stashed_model().unwrap();
            assert_eq!(model.get_var(control).unwrap().unwrap_exp(), Bool(true));
            assert_eq!(model.get_var(tag).unwrap().unwrap_exp(), label(1));
            assert_eq!(model.get_exp(&xor).unwrap().unwrap_exp(), byte(129));
            assert_eq!(model.get_exp(&read(byte(130))).unwrap().unwrap_exp(), byte(7));
            assert_eq!(model.get_val(&Val::Symbolic(returned)).unwrap(), Val::Bits(B64::new(9, 8)));
            drop(model);
            if let Some(tx) = tx {
                solver.rollback_transaction(tx);
            }
        }
    });
}

#[test]
fn region_exit_sat_lowering_keeps_ineligible_queries_native() {
    in_default_process("region_exit_sat_lowering_keeps_ineligible_queries_native", || {
        let info = SourceLoc::unknown();
        let byte = |value| smtlib::bits64(value, 8);
        for premise in ["显式增量", "写数组", "浮点", "proof", "unsat_core"] {
            let mut config = Config::new();
            config.set_param_value("timeout", "10000");
            match premise {
                "proof" => config.set_param_value("PROOF", "true"),
                "unsat_core" => config.set_param_value("UNSAT-CORE", "true"),
                _ => (),
            }
            let ctx = Context::new(config);
            let mut solver = Solver::<B64>::new(&ctx);
            let control = solver.declare_const(Ty::Bool, info);
            let xor = entry_xor(&mut solver, info);
            solver.assert(entry_and(Var(control), entry_eq(xor, byte(129))));
            if premise == "写数组" {
                let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
                let left = solver.declare_bitvector(8, info);
                let right = solver.declare_bitvector(8, info);
                let store = Store(Box::new(Var(array)), Box::new(Var(left)), Box::new(byte(7)));
                solver.assert(entry_eq(Select(Box::new(store), Box::new(Var(right))), byte(9)));
            }
            if premise == "浮点" {
                // 直接装入原生公式，单独检验类型判定，避免浮点标记也选择独立求解器。
                let mut floating = Solver::<B64>::new(&ctx);
                floating_prefix(&mut floating);
                let [term] = floating.native_assertions.as_slice() else {
                    panic!("浮点前提必须恰有一条断言")
                };
                solver.assert_native(term.clone());
            }
            let check = |solver: &mut Solver<B64>| {
                let before = z3_timeout::test_query_count();
                assert_eq!(solver.check_region_exit(info, false, control), Some(Sat), "{premise}");
                assert_eq!(z3_timeout::test_query_count() - before, 1);
                assert_eq!(z3_timeout::last_solver_query(), (solver.z3_solver as usize, 0), "{premise}");
            };
            if premise == "显式增量" {
                let tx = solver.start_transaction();
                solver.with_incremental_checks(check);
                solver.rollback_transaction(tx);
            } else {
                check(&mut solver);
            }
        }
    });
}

#[test]
fn entry_small_target_lowers_the_large_published_prefix() {
    in_default_process("entry_small_target_lowers_the_large_published_prefix", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let prefix = flat_query_prefix(&mut solver, info);
        let input = solver.declare_bitvector(16, info);
        let target = entry_eq(Var(input), Var(prefix));
        assert_eq!(entry_check(&mut solver, &target, info), Sat);
        assert_eq!(Model::new(&solver).get_var(input).unwrap().unwrap_exp(), smtlib::bits64(513, 16));
        solver.assert(Neq(Box::new(Var(input)), Box::new(smtlib::bits64(513, 16))));
        assert_eq!(entry_check(&mut solver, &target, info), Unsat);
    });
}

#[test]
fn entry_sat_lowering_restores_both_polarities_and_enum_model() {
    in_default_process("entry_sat_lowering_restores_both_polarities_and_enum_model", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new_seeded(&ctx, 117);
        let info = SourceLoc::unknown();
        let choose = solver.declare_const(Ty::Bool, info);
        let xor = entry_xor(&mut solver, info);
        let enum_id = solver.get_enum(Name::from_u32(4), 3);
        let label = |member| Enum(EnumMember { enum_id, member });
        let tag = solver.declare_const(Ty::Enum(enum_id), info);
        let byte = |value| smtlib::bits64(value, 8);
        let tagged = entry_eq(Var(tag), Ite(Box::new(Var(choose)), Box::new(label(1)), Box::new(label(2))));
        let xor_matches = entry_eq(xor.clone(), Ite(Box::new(Var(choose)), Box::new(byte(129)), Box::new(byte(131))));
        solver.assert(tagged.clone());
        solver.assert(xor_matches.clone());
        let target = Ite(
            Box::new(entry_eq(Var(tag), label(1))),
            Box::new(entry_eq(xor.clone(), byte(129))),
            Box::new(entry_eq(xor.clone(), byte(133))),
        );
        let before = solver.z3_solver as usize;
        for (condition, choice, member, total) in
            [(target.clone(), true, 1, 129), (Not(Box::new(target.clone())), false, 2, 131)]
        {
            let count = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_branch(&condition, info, false), Some(Sat));
            assert_eq!(z3_timeout::test_query_count() - count, 1);
            let (checked, assumptions) = z3_timeout::last_solver_query();
            assert_ne!(checked, before);
            assert_eq!(assumptions, 0);
            for formula in [&condition, &tagged, &xor_matches] {
                assert_eq!(solver.cached_bool_value(formula).unwrap(), Some(true));
            }
            let mut model = Model::new(&solver);
            assert_eq!(model.get_var(choose).unwrap().unwrap_exp(), Bool(choice));
            assert_eq!(model.get_var(tag).unwrap().unwrap_exp(), label(member));
            assert_eq!(model.get_exp(&xor).unwrap().unwrap_exp(), byte(total));
        }
    });
}

#[test]
fn entry_sat_lowering_encodes_enum_term_ite() {
    in_default_process("entry_sat_lowering_encodes_enum_term_ite", || {
        let mut config = Config::new();
        config.set_param_value("timeout", "10000");
        // 保留枚举值 ITE，直接覆盖 SAT 降低中的编码。
        let ctx = Context::new(config);
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let choose = solver.declare_const(Ty::Bool, info);
        let enum_id = solver.get_enum(Name::from_u32(4), 3);
        let label = |member| Enum(EnumMember { enum_id, member });
        let left = solver.declare_const(Ty::Enum(enum_id), info);
        let right = solver.declare_const(Ty::Enum(enum_id), info);
        let select = |yes, no| Ite(Box::new(Var(choose)), Box::new(Var(yes)), Box::new(Var(no)));
        let selected = select(left, right);
        let other = select(right, left);
        for (term, member) in [(&selected, 0), (&selected, 2), (&other, 1), (&other, 2)] {
            solver.assert(Not(Box::new(entry_eq(term.clone(), label(member)))));
        }
        let xor = entry_xor(&mut solver, info);
        let target = entry_eq(xor, smtlib::bits64(129, 8));
        assert_eq!(entry_check(&mut solver, &target, info), Sat);
        let mut model = Model::new(&solver);
        assert_eq!(model.get_exp(&selected).unwrap().unwrap_exp(), label(1));
        assert_eq!(model.get_exp(&other).unwrap().unwrap_exp(), label(0));
        drop(model);
        let impossible = entry_and(target, Not(Box::new(entry_eq(selected, label(1)))));
        assert_eq!(entry_check(&mut solver, &impossible, info), Unsat);
    });
}

#[test]
fn entry_sat_lowering_expands_multi_operand_distinct() {
    in_default_process("entry_sat_lowering_expands_multi_operand_distinct", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (highest, expected) in [(2, Sat), (1, Unsat)] {
            let mut solver = Solver::<B64>::new(&ctx);
            let x = solver.declare_bitvector(2, info);
            let y = solver.declare_bitvector(2, info);
            let z = solver.declare_bitvector(2, info);
            let bits = |value| smtlib::bits64(value, 2);
            for (value, bound) in [(x, 1), (y, 1), (z, highest)] {
                solver.assert(Bvule(Box::new(Var(value)), Box::new(bits(bound))));
            }
            solver.assert(Bvult(Box::new(Var(x)), Box::new(Var(y))));
            let xor = entry_xor(&mut solver, info);
            let distinct = Distinct(vec![Var(x), Var(y), Var(z)]);
            let target = entry_and(entry_eq(xor, smtlib::bits64(129, 8)), distinct.clone());
            assert_eq!(entry_check(&mut solver, &target, info), expected);
            if expected == Sat {
                let mut model = Model::new(&solver);
                assert_eq!(model.get_exp(&distinct).unwrap().unwrap_exp(), Bool(true));
                for (var, value) in [(x, 0), (y, 1), (z, 2)] {
                    assert_eq!(model.get_var(var).unwrap().unwrap_exp(), bits(value));
                }
            }
        }
    });
}

#[test]
fn entry_sat_lowering_preserves_finite_enum_cardinalities() {
    in_default_process("entry_sat_lowering_preserves_finite_enum_cardinalities", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for size in [1, 2, 3, 5] {
            let mut solver = Solver::<B64>::new(&ctx);
            let enum_id = solver.get_enum(Name::from_u32(100 + size as u32), size);
            let label = |member| Enum(EnumMember { enum_id, member });
            let tag = solver.declare_const(Ty::Enum(enum_id), info);
            let xor = entry_xor(&mut solver, info);
            let wide = entry_eq(xor, smtlib::bits64(129, 8));
            let distinct = |count| Distinct(std::iter::once(Var(tag)).chain((0..count).map(label)).collect());
            let possible = if size == 1 { wide.clone() } else { entry_and(wide.clone(), distinct(size - 1)) };
            let possible = if size == 1 { entry_and(possible, entry_eq(Var(tag), label(0))) } else { possible };
            assert_eq!(entry_check(&mut solver, &possible, info), Sat);
            let mut model = solver.take_stashed_model().unwrap();
            assert_eq!(model.get_var(tag).unwrap().unwrap_exp(), label(size - 1));
            assert_eq!(model.get_exp(&possible).unwrap().unwrap_exp(), Bool(true));
            drop(model);
            assert_eq!(entry_check(&mut solver, &entry_and(wide, distinct(size)), info), Unsat);
        }
    });
}

#[test]
fn entry_sat_lowering_restores_enum_array_indices_and_values() {
    in_default_process("entry_sat_lowering_restores_enum_array_indices_and_values", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let index_id = solver.get_enum(Name::from_u32(104), 3);
        let value_id = solver.get_enum(Name::from_u32(105), 5);
        let label = |enum_id, member| Enum(EnumMember { enum_id, member });
        let tag = solver.declare_const(Ty::Enum(index_id), info);
        let other = solver.declare_const(Ty::Enum(index_id), info);
        let mapping = solver.declare_const(Ty::Array(Box::new(Ty::Enum(index_id)), Box::new(Ty::Enum(value_id))), info);
        let memory = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let read = |array, index| Select(Box::new(Var(array)), Box::new(index));
        let byte = |value| smtlib::bits64(value, 8);
        let lookup = read(mapping, Var(tag));
        let alias = read(mapping, Var(other));
        let index = Ite(Box::new(entry_eq(lookup.clone(), label(value_id, 4))), Box::new(byte(19)), Box::new(byte(29)));
        let cell = read(memory, index.clone());
        solver.assert(entry_eq(Var(tag), label(index_id, 2)));
        solver.assert(entry_eq(Var(tag), Var(other)));
        solver.assert(entry_eq(lookup.clone(), label(value_id, 4)));
        let wide = entry_eq(entry_xor(&mut solver, info), byte(129));
        let target = entry_and(wide.clone(), entry_eq(cell.clone(), byte(7)));
        assert_eq!(entry_check(&mut solver, &target, info), Sat);
        let mut model = solver.take_stashed_model().unwrap();
        for (term, expected) in [
            (Var(tag), label(index_id, 2)),
            (lookup, label(value_id, 4)),
            (alias.clone(), label(value_id, 4)),
            (index, byte(19)),
            (cell, byte(7)),
            (target, Bool(true)),
        ] {
            assert_eq!(model.get_exp(&term).unwrap().unwrap_exp(), expected);
        }
        drop(model);
        assert_eq!(entry_check(&mut solver, &entry_and(wide, entry_eq(alias, label(value_id, 1))), info), Unsat);
    });
}

#[test]
fn entry_sat_lowering_expands_reads_over_writes_in_large_queries() {
    if !query::tests::backend_child("smt::query_tests::entry_sat_lowering_expands_reads_over_writes_in_large_queries") {
        return;
    }
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for (index, expected) in [(1, Unsat), (2, Sat)] {
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let addr = solver.declare_bitvector(8, info);
        let byte = |value| smtlib::bits64(value, 8);
        let store = Store(Box::new(Var(array)), Box::new(byte(1)), Box::new(byte(7)));
        let read = Select(Box::new(store), Box::new(Var(addr)));
        solver.assert(entry_eq(read.clone(), byte(9)));
        let xor = entry_xor(&mut solver, info);
        let target = entry_and(entry_eq(xor, byte(129)), entry_eq(Var(addr), byte(index)));
        assert_eq!(entry_check(&mut solver, &target, info), expected);
        if expected == Sat {
            let mut model = Model::new(&solver);
            assert_eq!(model.get_exp(&read).unwrap().unwrap_exp(), byte(9));
            assert_eq!(model.get_exp(&target).unwrap().unwrap_exp(), Bool(true));
        }
    }
}

#[test]
fn entry_sat_lowering_preserves_array_aliases_and_restores_reads() {
    in_default_process("entry_sat_lowering_preserves_array_aliases_and_restores_reads", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (right_address, expected) in [(1, Unsat), (2, Sat)] {
            let mut solver = Solver::<B64>::new(&ctx);
            let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
            let left = solver.declare_bitvector(8, info);
            let right = solver.declare_bitvector(8, info);
            let byte = |value| smtlib::bits64(value, 8);
            if expected == Unsat {
                solver.assert(entry_eq(Var(left), Var(right)));
            } else {
                solver.assert(entry_eq(Var(left), byte(1)));
                solver.assert(entry_eq(Var(right), byte(right_address)));
            }
            let read = |index| Select(Box::new(Var(array)), Box::new(Var(index)));
            let returned = solver.define_const(read(right), info);
            let xor = entry_xor(&mut solver, info);
            let target = entry_and(
                entry_eq(xor, byte(129)),
                entry_and(entry_eq(read(left), byte(7)), entry_eq(read(right), byte(9))),
            );
            assert_eq!(entry_check(&mut solver, &target, info), expected);
            if expected == Sat {
                let mut model = Model::new(&solver);
                assert_eq!(model.get_exp(&target).unwrap().unwrap_exp(), Bool(true));
                assert_eq!(model.get_exp(&read(left)).unwrap().unwrap_exp(), byte(7));
                assert_eq!(model.get_exp(&read(right)).unwrap().unwrap_exp(), byte(9));
                assert_eq!(model.get_val(&Val::Symbolic(returned)).unwrap(), Val::Bits(B64::new(9, 8)));
            }
        }
    });
}

#[test]
fn entry_sat_lowering_preserves_guarded_disjunction_and_array_model() {
    in_default_process("entry_sat_lowering_preserves_guarded_disjunction_and_array_model", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (active, expected) in [(false, Unsat), (true, Sat)] {
            let mut solver = Solver::<B64>::new(&ctx);
            let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
            let left = solver.declare_bitvector(8, info);
            let right = solver.declare_bitvector(8, info);
            let choose = solver.declare_const(Ty::Bool, info);
            let left_read = Select(Box::new(Var(array)), Box::new(Var(left)));
            let right_read = Select(Box::new(Var(array)), Box::new(Var(right)));
            let byte = |value| smtlib::bits64(value, 8);
            solver.assert(entry_eq(Var(left), Var(right)));
            let guard = if active { Var(choose) } else { Not(Box::new(Var(choose))) };
            let tx = solver.start_transaction_with_guard(Some(guard));
            solver.assert(entry_eq(left_read.clone(), byte(7)));
            let xor = entry_xor(&mut solver, info);
            let selected = entry_and(Var(choose), entry_eq(right_read.clone(), byte(7)));
            let rejected = entry_and(Not(Box::new(Var(choose))), entry_eq(right_read.clone(), byte(9)));
            let target = entry_and(entry_eq(xor, byte(129)), Or(Box::new(selected), Box::new(rejected)));
            assert_eq!(entry_check(&mut solver, &target, info), expected);
            if expected == Sat {
                let mut model = Model::new(&solver);
                assert_eq!(model.get_exp(&target).unwrap().unwrap_exp(), Bool(true));
                assert_eq!(model.get_var(choose).unwrap().unwrap_exp(), Bool(true));
                assert_eq!(model.get_exp(&right_read).unwrap().unwrap_exp(), byte(7));
                assert_eq!(model.get_exp(&left_read).unwrap().unwrap_exp(), byte(7));
            }
            solver.rollback_transaction(tx);
        }
    });
}

#[test]
fn entry_sat_lowering_keeps_independent_contradictions() {
    in_default_process("entry_sat_lowering_keeps_independent_contradictions", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for constant_false in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            if constant_false {
                solver.assert(Bool(false));
            } else {
                let independent = solver.declare_const(Ty::Bool, info);
                solver.assert(Var(independent));
                solver.assert(Not(Box::new(Var(independent))));
            }
            let xor = entry_xor(&mut solver, info);
            let target = entry_eq(xor, smtlib::bits64(129, 8));
            assert_eq!(entry_check(&mut solver, &target, info), Unsat);
            assert!(!solver.has_stashed_model());
        }
    });
}

#[test]
fn entry_sat_lowering_preserves_published_buffered_and_active_constraints() {
    in_default_process("entry_sat_lowering_preserves_published_buffered_and_active_constraints", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for source in ["已发布", "缓冲", "活动臂"] {
            let mut solver = Solver::<B64>::new(&ctx);
            let branch = solver.declare_const(Ty::Bool, info);
            let published = solver.declare_const(Ty::Bool, info);
            solver.assert(Var(published));
            let xor = entry_xor(&mut solver, info);
            let target = entry_and(Var(branch), entry_eq(xor, smtlib::bits64(129, 8)));
            let excluded = Not(Box::new(Var(branch)));
            if source == "已发布" {
                solver.assert(excluded.clone());
            } else {
                assert_eq!(solver.check_sat_with(&excluded, info), Sat);
            }
            let ctx = ctx.z3_ctx;
            let main = solver.z3_solver;
            let native_prefix = |solver| unsafe { CStr::from_ptr(Z3_solver_to_string(ctx, solver)).to_owned() };
            let published_prefix = native_prefix(main);
            let published_model = solver.stashed_model;
            let tx = solver.start_transaction_with_guard((source == "活动臂").then(|| excluded.clone()));
            if source == "缓冲" {
                solver.assert(excluded);
            }

            let prefix = native_prefix(main);
            let buffered = solver.transaction_assertions();
            let model = solver.stashed_model;
            let version = solver.knowledge.version;
            let trace_len = solver.trace().to_vec().len();
            assert_eq!(entry_check(&mut solver, &target, info), Unsat);
            assert_eq!(solver.z3_solver, main);
            assert_eq!(solver.transaction_depth(), 1);
            assert_eq!(unsafe { Z3_solver_get_num_scopes(ctx, main) }, if source == "活动臂" { 1 } else { 0 });
            assert_eq!(native_prefix(main), prefix);
            assert_eq!(solver.knowledge.version, version);
            assert_eq!(solver.trace().to_vec().len(), trace_len);
            assert!(solver
                .transaction_assertions()
                .iter()
                .map(|ast| ast.z3_ast)
                .eq(buffered.iter().map(|ast| ast.z3_ast)));
            assert_eq!(solver.stashed_model, model);

            solver.rollback_transaction(tx);
            assert_eq!(solver.transaction_depth(), 0);
            assert_eq!(unsafe { Z3_solver_get_num_scopes(ctx, main) }, 0);
            assert_eq!(native_prefix(main), published_prefix);
            assert_eq!(solver.stashed_model, published_model);
            assert!(solver.transaction_assertions().is_empty());
            let live = if source == "已发布" { Not(Box::new(target)) } else { target };
            assert_eq!(entry_check(&mut solver, &live, info), Sat);
            assert_eq!(solver.cached_bool_value(&live).unwrap(), Some(true));
            assert_eq!(solver.cached_bool_value(&Var(published)).unwrap(), Some(true));
        }
    });
}

#[test]
fn entry_sat_lowering_uses_current_binding_and_polarity() {
    in_default_process("entry_sat_lowering_uses_current_binding_and_polarity", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let old = solver.declare_const(Ty::Bool, info);
        let new = solver.declare_const(Ty::Bool, info);
        solver.assert(Var(old));
        solver.assert(Not(Box::new(Var(new))));
        let binding = solver.define_const(Var(old), info);
        let xor = entry_xor(&mut solver, info);
        solver.assert(entry_eq(xor.clone(), smtlib::bits64(129, 8)));
        let target =
            Ite(Box::new(Var(binding)), Box::new(entry_eq(xor, smtlib::bits64(129, 8))), Box::new(Bool(false)));
        assert_eq!(entry_check(&mut solver, &target, info), Sat);
        assert_eq!(solver.cached_bool_value(&target).unwrap(), Some(true));
        solver.add_with_location(Def::DefineConst(binding, Var(new)), info);
        assert_eq!(entry_check(&mut solver, &target, info), Unsat);
        let opposite = Not(Box::new(target));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&opposite, info, false), Some(Sat));
        assert_eq!(z3_timeout::test_query_count() - before, 0, "用当前绑定求值后可复用缓存模型");
        assert_eq!(solver.cached_bool_value(&opposite).unwrap(), Some(true));
        assert_eq!(Model::new(&solver).get_var(binding).unwrap().unwrap_exp(), Bool(false));
    });
}

#[test]
fn entry_sat_lowering_keeps_small_incremental_and_outside_fragment_queries() {
    in_default_process("entry_sat_lowering_keeps_small_incremental_and_outside_fragment_queries", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for premise in ["小目标", "显式增量", "浮点", "写数组", "数组等式", "带字段构造器", "量词", "带参数自由函数"]
        {
            let mut solver = Solver::<B64>::new(&ctx);
            let bit = solver.declare_const(Ty::Bool, info);
            let target = if premise == "小目标" {
                Var(bit)
            } else {
                let xor = entry_xor(&mut solver, info);
                entry_and(Var(bit), entry_eq(xor, smtlib::bits64(129, 8)))
            };
            let extra = match premise {
                "写数组" => Some(c"(declare-const a (Array (_ BitVec 8) (_ BitVec 8))) (declare-const i (_ BitVec 8)) (declare-const j (_ BitVec 8)) (assert (= (select (store a i #x07) j) #x09))"),
                "数组等式" => Some(c"(declare-const a (Array (_ BitVec 8) (_ BitVec 8))) (declare-const b (Array (_ BitVec 8) (_ BitVec 8))) (assert (= a b))"),
                "带字段构造器" => Some(c"(declare-datatype D ((empty) (cell (field (_ BitVec 8))))) (declare-const d D) (assert (not (= d empty)))"),
                "量词" => Some(c"(declare-fun f ((_ BitVec 8)) Bool) (assert (forall ((x (_ BitVec 8))) (f x)))"),
                "带参数自由函数" => Some(c"(declare-fun f ((_ BitVec 8)) Bool) (assert (f #x01))"),
                _ => None,
            };
            if let Some(extra) = extra {
                unsafe {
                    use std::ptr::null;
                    // z3-sys 0.5 将该函数的返回类型声明成了 Z3_ast。
                    let z3 = ctx.z3_ctx;
                    let terms =
                        Z3_parse_smtlib2_string(z3, extra.as_ptr(), 0, null(), null(), 0, null(), null()).cast();
                    Z3_ast_vector_inc_ref(z3, terms);
                    assert_eq!(Z3_ast_vector_size(z3, terms), 1);
                    solver.assert_native(witness_shadow::owned_ast(&ctx, Z3_ast_vector_get(z3, terms, 0)));
                    Z3_ast_vector_dec_ref(z3, terms);
                }
            }
            if premise == "浮点" {
                floating_prefix(&mut solver);
            }
            let check = |solver: &mut Solver<B64>| {
                let before = z3_timeout::test_query_count();
                let main = solver.z3_solver as usize;
                assert_eq!(
                    solver.check_sat_with_strategy(&target, info, query::QueryPurpose::EntryBranchFeasibility(None)),
                    Sat,
                    "{premise}"
                );
                assert_eq!(z3_timeout::test_query_count() - before, 1);
                let (checked, assumptions) = z3_timeout::last_solver_query();
                if premise == "浮点" {
                    assert_ne!(checked, main);
                    assert_eq!(assumptions, 0);
                } else {
                    assert_eq!((checked, assumptions), (main, 1), "{premise}");
                }
            };
            if premise == "显式增量" {
                let tx = solver.start_transaction();
                solver.with_incremental_checks(check);
                solver.rollback_transaction(tx);
            } else {
                check(&mut solver);
            }
        }
    });
}

#[test]
fn entry_sat_lowering_keeps_explicit_tactic() {
    in_tactic_process("entry_sat_lowering_keeps_explicit_tactic", Tactic::Qfaufbv, || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let xor = entry_xor(&mut solver, info);
        let target = entry_eq(xor, smtlib::bits64(129, 8));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&target, info, false), Some(Sat));
        assert_eq!(z3_timeout::test_query_count() - before, 1);
        assert_eq!(z3_timeout::last_solver_query(), (solver.z3_solver as usize, 1));
    });
}

fn entry_check_with_z3_mode(parameter: &str) {
    let info = SourceLoc::unknown();
    let check = |config, native| {
        let ctx = Context::new(config);
        let mut solver = Solver::<B64>::new(&ctx);
        let xor = entry_xor(&mut solver, info);
        let target = entry_eq(xor, smtlib::bits64(129, 8));
        if native {
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_branch(&target, info, false), Some(Sat));
            assert_eq!(z3_timeout::test_query_count() - before, 1);
            assert_eq!(z3_timeout::last_solver_query(), (solver.z3_solver as usize, 1));
        } else {
            assert_eq!(entry_check(&mut solver, &target, info), Sat);
        }
    };

    let local_key = if parameter == "unsat_core" { "UNSAT-CORE" } else { "PROOF" };
    let mut local = Config::new();
    local.set_param_value(local_key, "true");
    check(local, true);

    let earlier = Config::new();
    global_set_param_value(parameter, "true");
    check(earlier, parameter == "unsat_core");
    check(Config::new(), true);
    let inherited = Config::new();
    let mut local = Config::new();
    local.set_param_value(parameter, "false");
    check(local, parameter == "unsat_core");

    global_set_param_value(parameter, "false");
    check(inherited, true);
    check(Config::new(), false);
}

#[test]
fn entry_sat_lowering_keeps_proof_queries_native() {
    in_default_process("entry_sat_lowering_keeps_proof_queries_native", || entry_check_with_z3_mode("proof"));
}

#[test]
fn entry_sat_lowering_keeps_unsat_core_queries_native() {
    in_default_process("entry_sat_lowering_keeps_unsat_core_queries_native", || entry_check_with_z3_mode("unsat_core"));
}

#[test]
fn entry_sat_lowering_keeps_no_smt_and_deferred_guards() {
    in_default_process("entry_sat_lowering_keeps_no_smt_and_deferred_guards", || {
        let info = SourceLoc::unknown();
        for no_smt in [true, false] {
            let mut config = Config::new();
            config.solver_options.no_smt = no_smt;
            let ctx = Context::new(config);
            let mut solver = Solver::<B64>::new(&ctx);
            let xor = entry_xor(&mut solver, info);
            let guard = entry_eq(xor, smtlib::bits64(129, 8));
            let check = |solver: &mut Solver<B64>| {
                let before = z3_timeout::test_query_count();
                assert_eq!(solver.check_sat_with_for_branch(&guard, info, false), None);
                let tx = solver.start_transaction_with_guard(Some(guard.clone()));
                assert_eq!(solver.transaction_conditions, vec![guard.clone()]);
                assert!(!solver.knowledge.sat);
                assert!(!solver.has_stashed_model());
                solver.rollback_transaction(tx);
                assert_eq!(z3_timeout::test_query_count() - before, 0);
            };
            if no_smt {
                check(&mut solver);
            } else {
                solver.with_deferred_region_queries(check);
            }
        }
    });
}

#[test]
fn entry_sat_lowering_keeps_unknown_and_resource_limit() {
    in_default_process("entry_sat_lowering_keeps_unknown_and_resource_limit", || {
        let info = SourceLoc::unknown();
        for rlimit in [None, Some("1")] {
            let mut config = Config::new();
            if let Some(limit) = rlimit {
                config.set_param_value("rlimit", limit);
            }
            let ctx = Context::new(config);
            let mut solver = Solver::<B64>::new(&ctx);
            let xor = entry_xor(&mut solver, info);
            let target = entry_eq(xor, smtlib::bits64(129, 8));
            let result = if rlimit.is_none() {
                test_queries::with_results([Some(Z3_L_UNDEF)], || entry_check(&mut solver, &target, info))
            } else {
                entry_check(&mut solver, &target, info)
            };
            if rlimit.is_none() {
                assert!(matches!(result, Error(SmtError::Z3Unknown(_))), "{result:?}");
            } else {
                assert!(matches!(result, Error(SmtError::Z3ResourceExhausted(_))), "{result:?}");
            }
            assert!(!solver.last_check_sat);
            assert!(!solver.has_stashed_model());
        }
    });
}

fn entry_hard_target(solver: &mut Solver<B64>, info: SourceLoc) -> Exp<Sym> {
    let left = solver.declare_bitvector(256, info);
    let right = solver.declare_bitvector(256, info);
    let xor = entry_xor(solver, info);
    entry_and(
        entry_eq(xor, smtlib::bits64(129, 8)),
        entry_eq(Bvmul(Box::new(Var(left)), Box::new(Var(right))), Bits(vec![true; 256])),
    )
}

#[test]
fn entry_sat_lowering_keeps_program_interrupt() {
    in_default_process("entry_sat_lowering_keeps_program_interrupt", || {
        use crate::executor::program_control::{CheckScope, ProgramControl};
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let target = entry_hard_target(&mut solver, info);
        enable_native_check_count();
        let mut control = ProgramControl::install();
        let started = Instant::now();
        control.set_timeout(started, Duration::from_secs(10));
        let checks = CheckScope::enter(true);
        std::thread::scope(|scope| {
            let (finished, done) = std::sync::mpsc::channel();
            let waiter = scope.spawn(move || {
                while native_check_count() == 0 {
                    if done.recv_timeout(Duration::from_millis(1)) != Err(std::sync::mpsc::RecvTimeoutError::Timeout) {
                        return;
                    }
                }
                assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
            });
            let result = solver.check_sat_with_for_branch(&target, info, false);
            finished.send(()).ok();
            waiter.join().unwrap();
            assert_eq!(result, Some(Error(SmtError::ProgramStopped)));
        });
        assert_eq!(native_check_count(), 1);
        let (checked, assumptions) = z3_timeout::last_solver_query();
        assert_ne!(checked, solver.z3_solver as usize);
        assert_eq!(assumptions, 0);
        assert!(!solver.has_stashed_model());
        drop(checks);
        drop(control);
        assert_eq!(solver.check_sat(info), Sat);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn entry_sat_lowering_keeps_single_check_timeout_and_dump() {
    in_default_process("entry_sat_lowering_keeps_single_check_timeout_and_dump", || {
        let limit = Duration::from_millis(10);
        configure_z3_timeout(Some(limit));
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let target = entry_hard_target(&mut solver, info);
        let Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(error))) = entry_check(&mut solver, &target, info) else {
            panic!("应返回既有单次检查超时错误");
        };
        assert_eq!(error.limit, limit);
        assert_eq!(error.operation, SmtOperation::CheckSatAssuming);
        assert!(error.dump.materialize().unwrap().contains("bvmul"));
        assert!(!solver.has_stashed_model());
    });
}

#[cfg(feature = "smt-thread-interrupt")]
fn check_timeout_dump(action: Option<SmtTimeoutAction>, explicit_deadline: bool) {
    let directory = std::env::temp_dir().join(format!("isla-smt-timeout-{}", std::process::id()));
    let mut config = SmtTimeoutDumpConfig { directory: directory.clone(), ..Default::default() };
    config.limit = usize::from(action.is_some());
    if let Some(action) = action {
        config.action = action;
    }
    #[cfg(feature = "tracetool")]
    let trace_path = {
        let path = directory.with_extension("trace");
        config.trace_path = Some(path.clone());
        path
    };
    configure_smt_timeout_dump(config);
    if !explicit_deadline {
        configure_z3_timeout(Some(Duration::from_millis(10)));
    }
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let target = entry_hard_target(&mut solver, info);
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        if explicit_deadline {
            solver.assert(target.clone());
            solver.check_sat_deadline(info, Duration::from_nanos(1))
        } else {
            entry_check(&mut solver, &target, info)
        }
    }));
    let files: Vec<_> = std::fs::read_dir(&directory).unwrap().map(|entry| entry.unwrap().path()).collect();
    assert_eq!(files.len(), 1);
    let path = &files[0];
    assert_eq!(path.extension().unwrap(), "smt2");
    let dump = std::fs::read_to_string(path).unwrap();
    for text in ["(declare-fun", "(assert", "(check-sat)", "statistics", "operation_wall", "query_purpose"] {
        assert!(dump.contains(text), "超时导出缺少 {text}");
    }
    let replay_context = Context::new(Config::new());
    parse_timeout_dump(&replay_context, &dump);
    if action.is_some() {
        use crate::config::PathFailureAction;
        use crate::error::ExecError;
        use crate::executor::stats::solver_failures::handle_solver_path_failure;
        use crate::executor::LocalFrame;
        use crate::ir::{SharedState, Symtab, Ty};

        let Error(error @ SmtError::Z3Timeout(Z3Timeout::Interrupted(_))) = result.unwrap() else {
            panic!("silent 模式必须返回结构化超时结果");
        };
        let mut symbols = Symtab::new();
        let function = symbols.intern("ztest");
        let shared = SharedState::<B64>::empty(symbols);
        let frame = LocalFrame::new(function, &[], &Ty::Unit, None, &[]);
        assert!(handle_solver_path_failure(Some(PathFailureAction::Panic), &ExecError::Smt(error), &frame, &shared));
        assert_eq!(shared.execution_stats.solver_path_drop_count(), 1);
        assert!(matches!(entry_check(&mut solver, &target, info), Error(SmtError::Z3Timeout(_))));
        assert_eq!(std::fs::read_dir(&directory).unwrap().count(), 1);
    } else {
        let panic = result.unwrap_err().downcast::<String>().unwrap();
        assert!(panic.contains(path.to_str().unwrap()), "{panic}");
        let operation = if explicit_deadline { "CheckSat" } else { "CheckSatAssuming" };
        assert!(panic.contains(&format!("operation={operation},")), "{panic}");
    }
    #[cfg(feature = "tracetool")]
    {
        let trace = std::fs::read_to_string(&trace_path).unwrap();
        assert!(trace.contains(&dump));
        assert_eq!(trace.matches("---- timeout smt2 begin ----").count(), 1);
        std::fs::remove_file(trace_path).unwrap();
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn smt_timeout_defaults_to_dump_then_panic() {
    in_default_process("smt_timeout_defaults_to_dump_then_panic", || check_timeout_dump(None, false));
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn smt_timeout_dumps_an_independent_deadline_before_panicking() {
    in_default_process("smt_timeout_dumps_an_independent_deadline_before_panicking", || {
        check_timeout_dump(None, true);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn smt_timeout_silent_returns_timeout_and_caps_exports() {
    in_default_process("smt_timeout_silent_returns_timeout_and_caps_exports", || {
        check_timeout_dump(Some(SmtTimeoutAction::Silent), false);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
fn parse_timeout_dump<'ctx>(context: &'ctx Context, dump: &str) -> Solver<'ctx, B64> {
    let replay = Solver::new(context);
    let input = CString::new(dump).unwrap();
    unsafe {
        Z3_solver_from_string(context.z3_ctx, replay.z3_solver, input.as_ptr());
        assert_eq!(Z3_get_error_code(context.z3_ctx), ErrorCode::OK);
    }
    replay
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn smt_timeout_concurrent_exports_cap_and_replay_assumptions() {
    in_default_process("smt_timeout_concurrent_exports_cap_and_replay_assumptions", || {
        let directory = std::env::temp_dir().join(format!("isla-concurrent-smt-timeout-{}", std::process::id()));
        configure_smt_timeout_dump(SmtTimeoutDumpConfig {
            directory: directory.clone(),
            action: SmtTimeoutAction::Silent,
            limit: 2,
            ..Default::default()
        });
        let limit = Duration::from_millis(1);
        let start = std::sync::Barrier::new(4);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    let ctx = Context::new(Config::new());
                    let mut solver = Solver::<B64>::new(&ctx);
                    let info = SourceLoc::unknown();
                    let symbol = solver.declare_const(Ty::Bool, info);
                    solver.assert(Not(Box::new(Var(symbol))));

                    let transaction = solver.start_transaction();
                    solver.assert(Var(symbol));
                    start.wait();
                    z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
                    let Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) =
                        solver.check_sat_deadline(info, limit)
                    else {
                        panic!("每个线程都应收到结构化超时");
                    };
                    assert_eq!(timeout.operation, SmtOperation::CheckSat);
                    assert_eq!(timeout.limit, limit);
                    assert_eq!(z3_timeout::last_solver_query().1, 1);
                    solver.rollback_transaction(transaction);
                    assert_eq!(solver.check_sat(info), Sat);
                });
            }
        });

        let files: Vec<_> = std::fs::read_dir(&directory).unwrap().map(|entry| entry.unwrap().path()).collect();
        assert_eq!(files.len(), 2);
        let ctx = Context::new(Config::new());
        for path in files {
            assert_eq!(path.extension().unwrap(), "smt2");
            let dump = std::fs::read_to_string(path).unwrap();
            assert!(dump.contains("(check-sat)"));
            let replay = parse_timeout_dump(&ctx, &dump);
            assert_eq!(unsafe { Z3_solver_check(ctx.z3_ctx, replay.z3_solver) }, Z3_L_FALSE, "{dump}");
        }
        std::fs::remove_dir_all(directory).unwrap();
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn smt_timeout_model_eval_exports_fragment_completion_and_assumption_model() {
    in_default_process("smt_timeout_model_eval_exports_fragment_completion_and_assumption_model", || {
        let directory = std::env::temp_dir().join(format!("isla-model-eval-timeout-{}", std::process::id()));
        configure_smt_timeout_dump(SmtTimeoutDumpConfig {
            directory: directory.clone(),
            action: SmtTimeoutAction::Silent,
            ..Default::default()
        });
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let witness = solver.declare_const(Ty::Bool, info);
        let word = solver.declare_bitvector(128, info);
        solver.assert(Eq(Box::new(Var(word)), Box::new(Bits(vec![true; 128]))));
        let assumption = Var(witness);
        assert_eq!(solver.check_sat_with(&assumption, info), Sat);
        let mut model = Model::new(&solver);
        assert_eq!(model.get_var(witness).unwrap().unwrap_exp(), Bool(true));
        let summary = format!("{model:?}");
        assert!(summary.contains("true"));

        let word_ast = solver.translate_exp(&Var(word));
        let fragment = word_ast.extract(63, 0);
        let fragment =
            unsafe { CStr::from_ptr(Z3_ast_to_string(ctx.z3_ctx, fragment.z3_ast)) }.to_str().unwrap().to_owned();
        let limit = Duration::from_millis(50);
        configure_z3_timeout(Some(limit));
        let timeout_context = ModelEvalTimeoutContext {
            started: Instant::now(),
            dump_request: SmtDumpRequest::GetValues { expressions: vec![Var(word)] },
        };
        z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
        z3_timeout::TEST_EXPECT_MODEL_CANCELED.set(true);
        let Err(ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout)))) =
            model.get_large_bv_with_timeout(word_ast, 128, &timeout_context)
        else {
            panic!("位向量分片求值应返回结构化超时");
        };
        assert_eq!(timeout.operation, SmtOperation::ModelEval);
        assert_eq!(timeout.limit, limit);
        assert!(!z3_timeout::TEST_EXPECT_MODEL_CANCELED.get());

        let files: Vec<_> = std::fs::read_dir(&directory).unwrap().map(|entry| entry.unwrap().path()).collect();
        assert_eq!(files.len(), 1);
        assert_eq!(files[0].extension().unwrap(), "smt2");
        let dump = std::fs::read_to_string(&files[0]).unwrap();
        assert!(dump.contains(&format!("; model_eval_ast:\n; {fragment}\n")), "{dump}");
        assert!(dump.contains("; model_completion=true\n"), "{dump}");
        let expected_model = summary.lines().map(|line| format!("; {line}\n")).collect::<String>();
        assert!(dump.contains(&format!("; model:\n{expected_model}")), "{dump}");
        let replay_context = Context::new(Config::new());
        let input = CString::new(dump).unwrap();
        let replay = unsafe { CStr::from_ptr(Z3_eval_smtlib2_string(replay_context.z3_ctx, input.as_ptr())) };
        assert!(replay.to_str().unwrap().starts_with("sat\n"), "{replay:?}");
        std::fs::remove_dir_all(directory).unwrap();
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn z3_timeout_prefers_program_stop_when_both_interrupts_arrive() {
    in_default_process("z3_timeout_prefers_program_stop_when_both_interrupts_arrive", || {
        use crate::executor::program_control::{self, CheckScope, ProgramControl};

        let directory = std::env::temp_dir().join(format!("isla-overlapping-timeout-{}", std::process::id()));
        configure_smt_timeout_dump(SmtTimeoutDumpConfig { directory: directory.clone(), ..Default::default() });
        let control = ProgramControl::install();
        let checks = CheckScope::enter(true);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
        z3_timeout::TEST_AFTER_WATCHDOG.set(Some(Box::new(|| {
            assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
            assert_eq!(program_control::reason(), Some("SIGTERM"));
        })));
        assert_eq!(solver.check_sat_deadline(info, Duration::from_millis(50)), Error(SmtError::ProgramStopped));
        assert!(!directory.exists());
        drop(checks);
        drop(control);
        assert_eq!(solver.check_sat(info), Sat);
    });
}

#[cfg(feature = "smt-thread-interrupt")]
#[test]
fn z3_timeout_flat_slice_model_verification_uses_the_query_deadline() {
    in_default_process("z3_timeout_flat_slice_model_verification_uses_the_query_deadline", || {
        let limit = Duration::from_millis(300);
        configure_z3_timeout(Some(limit));
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        flat_query_prefix(&mut solver, info);
        flat_query_choices(&mut solver, info);
        z3_timeout::TEST_EXPECT_MODEL_CANCELED.set(true);
        z3_timeout::TEST_INTERRUPT_NEXT_MODEL_EVAL.set(true);
        let Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) = solver.check_sat(info) else {
            panic!("完整公式的模型核验应传播共享预算的超时");
        };
        assert_eq!(timeout.operation, SmtOperation::ModelEval);
        assert_eq!(timeout.limit, limit);
        assert_eq!(test_query_count(), 1);
        assert!(!z3_timeout::TEST_EXPECT_MODEL_CANCELED.get());
        assert!(!solver.has_stashed_model());
    });
}

#[cfg(all(feature = "smt-thread-interrupt", target_os = "linux"))]
#[test]
fn smt_timeout_partial_write_reports_error_without_publishing_file() {
    in_default_process("smt_timeout_partial_write_reports_error_without_publishing_file", || {
        let directory = std::env::temp_dir().join(format!("isla-smt-timeout-write-error-{}", std::process::id()));
        configure_smt_timeout_dump(SmtTimeoutDumpConfig {
            directory: directory.clone(),
            action: SmtTimeoutAction::Silent,
            ..Default::default()
        });
        let mut original = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
        unsafe {
            assert_eq!(libc::getrlimit(libc::RLIMIT_FSIZE, &mut original), 0);
            let limited = libc::rlimit { rlim_cur: 128, ..original };
            assert_eq!(libc::setrlimit(libc::RLIMIT_FSIZE, &limited), 0);
            assert_ne!(libc::signal(libc::SIGXFSZ, libc::SIG_IGN), libc::SIG_ERR);
        }
        let limit = Duration::from_millis(1);
        let result = std::panic::catch_unwind(|| {
            timeout_report::report_timeout(SmtOperation::CheckSat, SourceLoc::unknown(), limit, limit, || {
                ("(check-sat)\n".repeat(128), serde_json::Value::Null)
            });
        });
        assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_FSIZE, &original) }, 0);
        let message = result.unwrap_err().downcast::<String>().unwrap();
        assert!(message.starts_with(SMT_TIMEOUT_PANIC_PREFIX), "{message}");
        assert!(message.contains(&std::io::Error::from_raw_os_error(libc::EFBIG).to_string()), "{message}");
        assert_eq!(std::fs::read_dir(&directory).unwrap().count(), 0);
        std::fs::remove_dir(directory).unwrap();
    });
}

#[test]
fn general_query_uses_boolean_target_witness_repair() {
    in_default_process("general_query_uses_boolean_target_witness_repair", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let word = solver.declare_bitvector(8, info);
        let premise = Bvult(Box::new(Var(word)), Box::new(smtlib::bits64(10, 8)));
        solver.assert(premise.clone());
        let transaction = solver.start_transaction();
        let pending = Bvuge(Box::new(Var(word)), Box::new(smtlib::bits64(1, 8)));
        solver.assert(pending.clone());
        let word_ast = solver.translate_exp(&Var(word));
        let initial = Ast::mk_bv_u64(&ctx, 8, 1);
        let before = z3_timeout::test_query_count();
        unsafe {
            let z3 = ctx.z3_ctx;
            let seed = Z3_mk_model(z3);
            Z3_model_inc_ref(z3, seed);
            let decl = Z3_get_app_decl(z3, Z3_to_app(z3, word_ast.z3_ast));
            Z3_add_const_interp(z3, seed, decl, initial.z3_ast);
            solver.shadow_witnesses.remember(seed);
            Z3_model_dec_ref(z3, seed);
        }

        let goal = Eq(Box::new(Var(word)), Box::new(smtlib::bits64(7, 8)));
        assert_eq!(solver.check_sat_with(&goal, info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 0);
        assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(true));
        assert_eq!(solver.cached_bool_value(&premise).unwrap(), Some(true));
        assert_eq!(solver.cached_bool_value(&pending).unwrap(), Some(true));
        solver.rollback_transaction(transaction);
    });
}

fn rotated_subset_64(word: Sym) -> Exp<Sym> {
    let bv = |value| Box::new(smtlib::bits64(value, 64));
    let rotate = |value| Bvsub(Box::new(value), bv(0xffff_ffff_ffff_fffa));
    let start = rotate(Var(word));
    let end = rotate(Bvadd(Box::new(Var(word)), bv(16)));
    And(
        Box::new(Bvule(Box::new(start.clone()), bv(26))),
        Box::new(And(Box::new(Bvult(Box::new(end.clone()), bv(27))), Box::new(Bvule(Box::new(start), Box::new(end))))),
    )
}

#[test]
fn witness_shadow_repairs_rotated_unsigned_comparisons_at_width_boundaries() {
    in_default_process("witness_shadow_repairs_rotated_unsigned_comparisons_at_width_boundaries", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (width, initial, expected) in [
            (1, 0, 1),
            (64, 0x7300_0000_0000_0003, 3),
            (128, 0x1234_0000_0000_0000_0000_0000_0000_000d, 0x9000_0000_0000_0000_0000_0000_0000_000d),
        ] {
            let mut solver = Solver::<B64>::new(&ctx);
            let word = solver.declare_bitvector(width, info);
            let bv = |value: u128| {
                Box::new(if width <= 64 {
                    smtlib::bits64(value.try_into().unwrap(), width)
                } else {
                    Bits((0..width).map(|bit| value >> bit & 1 != 0).collect())
                })
            };
            let equals = |value| Eq(Box::new(Var(word)), bv(value));
            let goal = match width {
                1 => {
                    let origin = solver.declare_bitvector(1, info);
                    // 固定左操作数，首个反演候选被拒绝后应继续尝试右操作数。
                    solver.assert(Eq(Box::new(Var(origin)), bv(1)));
                    Bvule(Box::new(Bvsub(Box::new(Var(origin)), Box::new(Var(word)))), bv(0))
                }
                64 => rotated_subset_64(word),
                128 => {
                    solver.assert(Eq(Box::new(Extract(120, 120, Box::new(Var(word)))), Box::new(smtlib::bits64(0, 1))));
                    let input = Bvor(Box::new(Var(word)), bv(0x0100_0000_0000_0000_0000_0000_0000_0000));
                    let rotated = Bvsub(Box::new(input), bv(0xffff_ffff_ffff_ffff_ffff_ffff_ffff_fffa));
                    And(
                        Box::new(Bvule(Box::new(rotated.clone()), bv(0x9100_0000_0000_0000_0000_0000_0000_001f))),
                        Box::new(Not(Box::new(Bvult(
                            Box::new(rotated),
                            bv(0x9100_0000_0000_0000_0000_0000_0000_0010),
                        )))),
                    )
                }
                _ => unreachable!(),
            };
            if width > 1 {
                solver.assert(Eq(
                    Box::new(Extract(3, 0, Box::new(Var(word)))),
                    Box::new(smtlib::bits64((initial & 0xf).try_into().unwrap(), 4)),
                ));
            }
            assert_eq!(solver.check_sat_with(&equals(initial), info), Sat);
            assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(false), "位宽 {width}");
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with(&goal, info), Sat, "位宽 {width}");
            assert_eq!(z3_timeout::test_query_count() - before, 0, "位宽 {width}");
            assert_eq!(solver.cached_bool_value(&equals(expected)).unwrap(), Some(true), "位宽 {width}");
        }
    });
}

#[test]
fn witness_shadow_rejects_rotated_candidate_conflicting_with_transaction_premise() {
    in_default_process("witness_shadow_rejects_rotated_candidate_conflicting_with_transaction_premise", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let word = solver.declare_bitvector(64, info);
        let equals = |value| Eq(Box::new(Var(word)), Box::new(smtlib::bits64(value, 64)));
        let initial = equals(0x7300_0000_0000_0003);
        let goal = rotated_subset_64(word);
        solver.assert(Eq(Box::new(Extract(3, 0, Box::new(Var(word)))), Box::new(smtlib::bits64(3, 4))));
        assert_eq!(solver.check_sat_with(&initial, info), Sat);
        let source = solver.stashed_model.expect("初始查询应安装见证");
        let tx = solver.start_transaction();
        solver.assert(initial.clone());
        assert_eq!(solver.transaction_assertions().len(), 1);
        assert_eq!(solver.stashed_model, None);
        let before = z3_timeout::test_query_count();

        assert_eq!(solver.check_sat_with(&goal, info), Unsat);
        assert_eq!(z3_timeout::test_query_count() - before, 1);
        assert_eq!(solver.stashed_model, None);
        assert_eq!(solver.shadow_witnesses.len_for_test(), 1);

        solver.rollback_transaction(tx);
        assert_eq!(solver.stashed_model, Some(source));
        assert_eq!(solver.cached_bool_value(&initial).unwrap(), Some(true));
        assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(false));
        assert_eq!(solver.check_sat_with(&goal, info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 1);
        assert_eq!(solver.cached_bool_value(&equals(3)).unwrap(), Some(true));
    });
}

#[test]
fn branch_feasibility_uses_singleton_contradiction() {
    in_default_process("branch_feasibility_uses_singleton_contradiction", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let d = solver.declare_bitvector(8, info);
        let eq = |value| Eq(Box::new(Var(d)), Box::new(smtlib::bits64(value, 8)));
        let domain = Or(Box::new(eq(4)), Box::new(eq(128)));
        let upper = Bvule(Box::new(Var(d)), Box::new(smtlib::bits64(127, 8)));
        let goal = Not(Box::new(eq(4)));
        let impossible = And(Box::new(domain.clone()), Box::new(And(Box::new(upper.clone()), Box::new(goal.clone()))));
        rewrite_tests::equivalent(&ctx, &solver.translate_exp(&impossible), &Ast::mk_bool(&ctx, false));
        solver.assert(domain);
        let tx = solver.start_transaction_with_guard(Some(upper));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_strategy(&goal, info, query::QueryPurpose::BranchFeasibility), Unsat);
        assert_eq!(z3_timeout::test_query_count() - before, 0);
        solver.rollback_transaction(tx);
        assert_eq!(solver.check_sat_with_for_branch(&goal, info, true), Some(Sat));
    });
}

#[test]
fn boolean_target_witness_repairs_local_dependencies_and_rejects_conflicts() {
    in_default_process("boolean_target_witness_repairs_local_dependencies_and_rejects_conflicts", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let fields: Vec<_> = (0..3).map(|_| solver.declare_bitvector(8, info)).collect();
        let eq = |i: usize, value| Eq(Box::new(Var(fields[i])), Box::new(smtlib::bits64(value, 8)));
        let prefix = eq(2, 42);
        solver.assert(prefix.clone());
        let zero = And(Box::new(eq(0, 0)), Box::new(eq(1, 0)));
        assert_eq!(solver.check_sat_with(&zero, info), Sat);

        let tx = solver.start_transaction();
        let goal = And(Box::new(eq(0, 7)), Box::new(eq(1, 9)));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_bool(&goal, info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 0, "后继目标只需局部修补");
        for condition in [&prefix, &goal] {
            assert_eq!(solver.cached_bool_value(condition).unwrap(), Some(true));
        }

        let impossible = And(Box::new(goal), Box::new(eq(2, 43)));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_bool(&impossible, info), Unsat);
        assert_eq!(z3_timeout::test_query_count() - before, 0, "原断言与目标的单值域互斥");
        assert_eq!(solver.cached_bool_value(&prefix).unwrap(), Some(true));
        solver.rollback_transaction(tx);
    });
}

#[test]
fn arm_close_repairs_witness_for_active_inequality_guard_without_z3() {
    in_default_process("arm_close_repairs_witness_for_active_inequality_guard_without_z3", || {
        crate::config::RegionOptions { lazy_z3_scope: true, ..Default::default() }.configure();
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for lazy in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let field = solver.declare_bitvector(8, info);
            let bits = |value| Box::new(smtlib::bits64(value, 8));
            let var = || Box::new(Var(field));
            let premise = Bvule(var(), bits(10));
            solver.assert(premise.clone());
            assert_eq!(solver.check_sat_with(&Eq(var(), bits(0)), info), Sat);

            for (guard, expected, queries) in [(Bvugt(var(), bits(6)), Sat, 0), (Bvugt(var(), bits(10)), Unsat, 1)] {
                assert_eq!(solver.cached_bool_value(&guard).unwrap(), Some(false));
                let start = |solver: &mut Solver<B64>| solver.start_transaction_with_guard(Some(guard.clone()));
                let tx = if lazy { solver.with_deferred_region_queries(start) } else { start(&mut solver) };
                assert_eq!(solver.transaction_condition_scopes.last().unwrap().is_some(), lazy);
                let before = z3_timeout::test_query_count();
                assert_eq!(solver.check_sat_for_arm(info).as_ref(), Some(&expected));
                assert_eq!(z3_timeout::test_query_count() - before, queries, "延后安装守卫={lazy}，结果={expected:?}");
                if expected == Sat {
                    assert_eq!(solver.cached_bool_value(&premise).unwrap(), Some(true));
                    assert_eq!(solver.cached_bool_value(&guard).unwrap(), Some(true));
                }
                solver.rollback_transaction(tx);
            }
        }
    });
}

#[test]
fn arm_entry_witness_is_verified_before_use() {
    in_default_process("arm_entry_witness_is_verified_before_use", || {
        let info = SourceLoc::unknown();
        let eq = |a, b| Eq(Box::new(a), Box::new(b));
        let both = |a, b| And(Box::new(a), Box::new(b));
        for from_bank in [false, true] {
            let (entry, flag, field, wide, choice, wide_value, member) = {
                let ctx = Context::new(Config::new());
                let mut parent = Solver::<B64>::new(&ctx);
                let flag = parent.declare_const(Ty::Bool, info);
                let field = parent.declare_bitvector(8, info);
                let wide = parent.declare_bitvector(129, info);
                let kind = parent.get_enum(Name::from_u32(58), 2);
                let choice = parent.declare_const(Ty::Enum(kind), info);
                let member = EnumMember { enum_id: kind, member: 1 };
                let mut bits = vec![false; 129];
                bits[128] = true;
                bits[1] = true;
                let wide_value = Bits(bits);
                parent.assert(Var(flag));
                let seed = both(eq(Var(field), smtlib::bits64(7, 8)), eq(Var(wide), wide_value.clone()));
                assert_eq!(parent.check_sat_with(&both(seed, eq(Var(choice), Enum(member))), info), Sat);
                if from_bank {
                    parent.clear_stashed_model();
                }
                (parent.complementary_arm_entry(flag), flag, field, wide, choice, wide_value, member)
            };
            std::thread::spawn(move || {
                let ctx = Context::new(Config::new());
                let mut replay = ArmReplay::new(&ctx);
                let (worker, _) = replay.restore_entry(entry);
                assert!(!worker.has_stashed_model());
                assert!(!worker.last_check_sat);
                let tx = worker.start_transaction_with_guard(Some(Var(flag)));
                let target = both(eq(Var(wide), wide_value), eq(Var(choice), Enum(member)));
                let before = z3_timeout::test_query_count();
                assert_eq!(worker.check_sat_with_for_bool(&target, info), Sat);
                assert_eq!(z3_timeout::test_query_count() - before, 0);
                assert_eq!(worker.cached_bool_value(&target).unwrap(), Some(true));
                assert_eq!(worker.cached_bool_value(&eq(Var(field), smtlib::bits64(7, 8))).unwrap(), Some(true));
                worker.rollback_transaction(tx);
                replay.finish();
            })
            .join()
            .unwrap();
        }
    });
}

#[test]
fn arm_entry_witness_does_not_bypass_conflicting_buffered_assertions() {
    in_default_process("arm_entry_witness_does_not_bypass_conflicting_buffered_assertions", || {
        let info = SourceLoc::unknown();
        let eq = |field, value| Eq(Box::new(Var(field)), Box::new(smtlib::bits64(value, 8)));
        let (entry, flag, field) = {
            let ctx = Context::new(Config::new());
            let mut parent = Solver::<B64>::new(&ctx);
            let flag = parent.declare_const(Ty::Bool, info);
            let field = parent.declare_bitvector(8, info);
            parent.assert(Var(flag));
            assert_eq!(parent.check_sat_with(&eq(field, 7), info), Sat);
            (parent.complementary_arm_entry(flag), flag, field)
        };
        let ctx = Context::new(Config::new());
        let mut replay = ArmReplay::new(&ctx);
        let (worker, _) = replay.restore_entry(entry);
        assert!(!worker.has_stashed_model());
        assert!(!worker.last_check_sat);
        let tx = worker.start_transaction_with_guard(Some(Var(flag)));
        worker.assert(eq(field, 8));
        let before = z3_timeout::test_query_count();
        assert_eq!(worker.check_sat_with_for_bool(&eq(field, 7), info), Unsat);
        assert_eq!(z3_timeout::test_query_count() - before, 0, "缓冲断言与目标的单值域互斥");
        assert!(!worker.has_stashed_model());
        worker.rollback_transaction(tx);
        replay.finish();
    });
}

#[test]
fn repair_retained_witness_with_already_true_target() {
    in_default_process("repair_retained_witness_with_already_true_target", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for comparison in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let x = solver.declare_bitvector(8, info);
            let y = solver.declare_bitvector(8, info);
            let flag = solver.declare_const(Ty::Bool, info);
            let var = |sym| Box::new(Var(sym));
            let bits = |value, width| Box::new(smtlib::bits64(value, width));
            let eq = |sym, value| Eq(var(sym), bits(value, 8));
            let target = if comparison {
                let scale = |sym| Box::new(Bvmul(bits(4, 128), Box::new(Concat(bits(0, 120), var(sym)))));
                let sum = Bvadd(Box::new(Bvadd(scale(x), scale(y))), bits(4, 128));
                let mask = Bvor(var(y), Box::new(Bvnot(Box::new(Bvxor(var(y), Box::new(Bvadd(var(y), bits(1, 8))))))));
                let bound = Concat(bits(0, 120), Box::new(mask));
                Bvsle(Box::new(sum), Box::new(bound))
            } else {
                Not(Box::new(Eq(Box::new(Extract(0, 0, var(x))), bits(1, 1))))
            };
            let seed = And(Box::new(And(Box::new(eq(x, 8)), Box::new(eq(y, 4)))), Box::new(Not(var(flag))));
            assert_eq!(solver.check_sat_with(&seed, info), Sat);
            assert_eq!(solver.cached_bool_value(&target).unwrap(), Some(true));
            let transaction = solver.start_transaction_with_guard(Some(Var(flag)));
            assert!(!solver.has_stashed_model());

            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_bool(&target, info), Sat);
            assert_eq!(z3_timeout::test_query_count() - before, 0, "比较表达式={comparison}");
            for condition in [&target, &Var(flag), &eq(x, 8), &eq(y, 4)] {
                assert_eq!(solver.cached_bool_value(condition).unwrap(), Some(true));
            }

            let blocked = solver.start_transaction();
            solver.assert(Not(var(flag)));
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_bool(&target, info), Unsat);
            assert_eq!(z3_timeout::test_query_count() - before, 1);
            solver.rollback_transaction(blocked);
            solver.rollback_transaction(transaction);
        }
    });
}

#[test]
fn repair_bitfield_equality_respects_overlapping_premises() {
    in_default_process("repair_bitfield_equality_respects_overlapping_premises", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (initial, forbidden, expected, positive) in [(0, 2, 24, true), (24, 1, 0, false)] {
            let mut solver = Solver::<B64>::new(&ctx);
            let x = solver.declare_bitvector(8, info);
            let extract = |hi, lo| Box::new(Extract(hi, lo, Box::new(Var(x))));
            let eq = |value| Eq(Box::new(Var(x)), Box::new(smtlib::bits64(value, 8)));
            let premise = Neq(extract(4, 3), Box::new(smtlib::bits64(forbidden, 2)));
            solver.assert(premise.clone());
            let transaction = solver.start_transaction();
            assert_eq!(solver.check_sat_with(&eq(initial), info), Sat);
            let bit = Eq(extract(4, 4), Box::new(smtlib::bits64(1, 1)));
            let goal = if positive { bit } else { Not(Box::new(bit)) };
            assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(false));

            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_bool(&goal, info), Sat);
            assert_eq!(z3_timeout::test_query_count() - before, 0);
            assert_eq!(solver.cached_bool_value(&eq(expected)).unwrap(), Some(true));
            assert_eq!(solver.cached_bool_value(&premise).unwrap(), Some(true));

            let blocked = solver.start_transaction();
            solver.assert(Eq(extract(3, 3), Box::new(smtlib::bits64(u64::from(!positive), 1))));
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_bool(&goal, info), Unsat);
            assert_eq!(z3_timeout::test_query_count() - before, 1);
            solver.rollback_transaction(blocked);
            solver.rollback_transaction(transaction);
        }
    });
}

#[test]
fn repair_bv_inequality_uses_relative_scaled_boundary() {
    in_default_process("repair_bv_inequality_uses_relative_scaled_boundary", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let bv = |width, value| Box::new(smtlib::bits64(value, width));
        let var = |sym| Box::new(Var(sym));
        let eq = |sym, width, value| Eq(var(sym), bv(width, value));
        for branch in [false, true] {
            for form in 0..4 {
                let mut solver = Solver::<B64>::new(&ctx);
                let x = solver.declare_bitvector(8, info);
                let width = if form == 0 { 8 } else { 10 };
                let y = solver.declare_bitvector(width, info);
                solver.assert(Bvuge(var(x), bv(8, 8)));
                solver.assert(Bvult(var(x), bv(8, 12)));
                let (x_term, y_value) = match form {
                    0 => (var(x), 10),
                    1 => (Box::new(Concat(var(x), bv(2, 0))), 41),
                    2 => (Box::new(Bvshl(Box::new(ZeroExtend(2, var(x))), bv(10, 2))), 41),
                    3 => (Box::new(Bvmul(bv(10, 4), Box::new(ZeroExtend(2, var(x))))), 41),
                    _ => unreachable!(),
                };
                let tx = solver.start_transaction();
                solver.assert(eq(y, width, y_value));
                assert_eq!(solver.check_sat_with(&eq(x, 8, 8), info), Sat);
                let goal = Bvugt(x_term, var(y));
                let before = z3_timeout::test_query_count();
                let check = |solver: &mut Solver<B64>| {
                    if branch {
                        solver.check_sat_with_for_branch(&goal, info, true).unwrap()
                    } else {
                        solver.check_sat_with_for_bool(&goal, info)
                    }
                };
                assert_eq!(check(&mut solver), Sat);
                assert_eq!(z3_timeout::test_query_count() - before, 0, "分支={branch}，形态={form}");
                assert_eq!(solver.cached_bool_value(&eq(x, 8, 11)).unwrap(), Some(true));
                let blocked = solver.start_transaction();
                solver.assert(Bvult(var(x), bv(8, 11)));
                let before = z3_timeout::test_query_count();
                assert_eq!(check(&mut solver), Unsat);
                assert_eq!(z3_timeout::test_query_count() - before, 1);
                solver.rollback_transaction(blocked);
                solver.rollback_transaction(tx);
            }
        }
    });
}

#[test]
fn repair_bv_inequality_proves_unsigned_and_signed_comparisons_without_z3() {
    in_default_process("repair_bv_inequality_proves_unsigned_and_signed_comparisons_without_z3", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let bits = |value| Box::new(smtlib::bits64(value, 8));
        let var = |symbol| Box::new(Var(symbol));
        for branch in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let [a, x, b, inactive] = std::array::from_fn(|_| solver.declare_bitvector(8, info));
            let flag = solver.declare_const(Ty::Bool, info);
            solver.assert(Var(flag));
            let premise = Neq(var(x), bits(255));
            solver.assert(premise.clone());
            let transaction = solver.start_transaction();
            let seed = [Eq(var(a), bits(200)), Eq(var(b), bits(7)), Eq(var(x), bits(8)), Eq(var(inactive), bits(0))]
                .into_iter()
                .reduce(|left, right| And(Box::new(left), Box::new(right)))
                .unwrap();
            let selected = Ite(var(flag), var(x), var(inactive));
            let low = Extract(3, 0, Box::new(selected));
            let high = Extract(7, 4, var(b));
            let packed = Concat(Box::new(high), Box::new(low));
            let wrapped = Bvadd(Box::new(packed), bits(1));
            let signed = Bvsgt(var(x), bits(7));
            let negated = (0..3).fold(signed, |term, _| Not(Box::new(term)));
            let goals = [
                // x = 255 会使第一项目标成立，同时违反已发布断言。
                Bvuge(var(x), Box::new(Bvadd(var(b), bits(2)))),
                Bvule(var(x), bits(7)),
                Bvult(var(x), bits(7)),
                Bvuge(var(x), bits(9)),
                Bvugt(var(x), bits(9)),
                Bvsle(var(x), bits(7)),
                Bvslt(var(x), bits(7)),
                Bvsge(var(x), bits(9)),
                Bvsgt(var(x), bits(9)),
                Not(Box::new(Bvule(var(x), bits(9)))),
                Not(Box::new(Bvuge(var(x), bits(7)))),
                Not(Box::new(Bvsle(var(x), bits(9)))),
                negated,
                And(Box::new(Bvule(var(a), var(x))), Box::new(Bvule(var(x), var(b)))),
                Or(Box::new(Bvule(Box::new(wrapped.clone()), bits(2))), Box::new(Bvule(var(a), Box::new(wrapped)))),
            ];
            for (index, goal) in goals.into_iter().enumerate() {
                assert_eq!(solver.check_sat_with(&seed, info), Sat);
                assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(false), "{goal:?}");
                let before = z3_timeout::test_query_count();
                let result = if branch {
                    solver.check_sat_with_for_branch(&goal, info, true).unwrap()
                } else {
                    solver.check_sat_with_for_bool(&goal, info)
                };
                assert_eq!(result, Sat, "{goal:?}");
                assert_eq!(z3_timeout::test_query_count() - before, 0, "分支={branch}，目标={goal:?}");
                assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(true));
                assert_eq!(solver.cached_bool_value(&premise).unwrap(), Some(true));
                if index == 0 {
                    assert_eq!(solver.cached_bool_value(&Eq(var(x), bits(128))).unwrap(), Some(true));
                }
            }
            solver.rollback_transaction(transaction);
        }
    });
}

#[test]
fn repair_bv_inequality_respects_contradictory_premises() {
    in_default_process("repair_bv_inequality_respects_contradictory_premises", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for branch in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let x = solver.declare_bitvector(8, info);
            let a = solver.declare_bitvector(8, info);
            let premise = Bvugt(Box::new(Var(a)), Box::new(Var(x)));
            solver.assert(premise.clone());
            let flag = solver.declare_const(Ty::Bool, info);
            let values = And(
                Box::new(Eq(Box::new(Var(x)), Box::new(smtlib::bits64(8, 8)))),
                Box::new(Eq(Box::new(Var(a)), Box::new(smtlib::bits64(9, 8)))),
            );
            let seed = And(Box::new(values), Box::new(Var(flag)));
            let transaction = solver.start_transaction_with_guard(Some(Var(flag)));
            assert_eq!(solver.check_sat_with(&seed, info), Sat);
            let goal = And(Box::new(Bvuge(Box::new(Var(x)), Box::new(Var(a)))), Box::new(Var(flag)));
            assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(false));
            let before = z3_timeout::test_query_count();
            let result = if branch {
                solver.check_sat_with_for_branch(&goal, info, true).unwrap()
            } else {
                solver.check_sat_with_for_bool(&goal, info)
            };
            assert_eq!(result, Unsat);
            assert_eq!(z3_timeout::test_query_count() - before, 1);
            assert_eq!(solver.cached_bool_value(&premise).unwrap(), Some(true));
            solver.rollback_transaction(transaction);
        }
    });
}

#[test]
fn repair_bv_inequality_handles_wide_128_bitvectors() {
    in_default_process("repair_bv_inequality_handles_wide_128_bitvectors", || {
        use crate::bitvector::b129::B129;

        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        let info = SourceLoc::unknown();
        let transaction = solver.start_transaction();
        for width in [1, 64, 128, 129] {
            let x = solver.declare_bitvector(width, info);
            let zero = || Box::new(smtlib::bits64(0, width));
            let seed = Eq(Box::new(Var(x)), zero());
            let unsigned_high = if width == 1 { zero() } else { Box::new(smtlib::bits64(1, width)) };
            let goals = [Bvugt(Box::new(Var(x)), unsigned_high), Bvslt(Box::new(Var(x)), zero())];
            for goal in goals {
                assert_eq!(solver.check_sat_with(&seed, info), Sat);
                assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(false));
                let before = z3_timeout::test_query_count();
                assert_eq!(solver.check_sat_with_for_bool(&goal, info), Sat);
                assert_eq!(z3_timeout::test_query_count() - before, 0, "位宽={width}，目标={goal:?}");
                assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(true));
            }
        }
        solver.rollback_transaction(transaction);
    });
}

#[test]
fn boolean_proof_checks_complete_context_once_after_witness_conflict() {
    in_default_process("boolean_proof_checks_complete_context_once_after_witness_conflict", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let counter = boolean_proof_counter(&mut solver);
        solver.assert(Bvult(Box::new(Var(counter)), Box::new(smtlib::bits64(127, 128))));
        let x = solver.declare_bitvector(8, info);
        let y = solver.declare_bitvector(8, info);
        let is_zero = |sym| Eq(Box::new(Var(sym)), Box::new(smtlib::bits64(0, 8)));
        assert_eq!(solver.check_sat_with(&And(Box::new(is_zero(x)), Box::new(is_zero(y))), info), Sat);

        let tx = solver.start_transaction();
        let premise = Eq(Box::new(Var(x)), Box::new(Var(y)));
        solver.assert(premise.clone());
        let goal = Bvugt(Box::new(Var(x)), Box::new(smtlib::bits64(3, 8)));
        // 旧见证固定 y 为零，但完整查询可以同时修改 x 和 y。
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_bool(&goal, info), Sat);
        assert_eq!(z3_timeout::test_query_count() - before, 2);
        for condition in [&premise, &goal] {
            assert_eq!(solver.cached_bool_value(condition).unwrap(), Some(true));
        }
        solver.rollback_transaction(tx);
    });
}

#[test]
fn certification_context_keeps_source_configuration() {
    in_default_process("certification_context_keeps_source_configuration", || {
        let gate = query::QueryAdmission::new(1);
        for enabled in [true, false] {
            let value = if enabled { "true" } else { "false" };
            let changed = if enabled { "false" } else { "true" };
            global_set_param_value("proof", value);
            global_set_param_value("unsat_core", value);
            let mut config = Config::new();
            config.set_param_value("timeout", "321");
            config.set_param_value("rlimit", "789");
            config.solver_options.on_unknown = crate::config::PathFailureAction::Dead;
            config.validation = true;
            let source = Context::new(config);
            assert_eq!((source.config.proof, source.config.unsat_core), (enabled, enabled));
            global_set_param_value("proof", changed);
            global_set_param_value("unsat_core", changed);
            gate.with_certification_context(&source, 0, |ctx| {
                assert_eq!((ctx.config.proof, ctx.config.unsat_core), (enabled, enabled));
                assert_eq!(ctx.config.native_timeout, Some(Duration::from_millis(321)));
                assert_eq!(ctx.config.rlimit, Some(789));
                assert_eq!(ctx.config.solver_options.on_unknown, crate::config::PathFailureAction::Dead);
                assert!(ctx.config.validation);
                if enabled {
                    // 求解器初始化也读取全局 proof。恢复全局开关以检查 AST 上下文保留的证明能力。
                    global_set_param_value("proof", "true");
                    let mut solver = Solver::<B64>::new(ctx);
                    solver.assert(Bool(false));
                    assert_eq!(solver.check_sat(SourceLoc::unknown()), Unsat);
                    assert!(!unsafe { Z3_solver_get_proof(ctx.z3_ctx, solver.z3_solver) }.is_null());
                }
            })
            .unwrap();
        }
    });
}

#[test]
fn certification_admission_keeps_capacity_and_event_boundary() {
    in_default_process("certification_admission_keeps_capacity_and_event_boundary", || {
        use std::sync::mpsc;

        assert_eq!(query::HEAVY_QUERY_CAPACITY, 8);
        let gate = &query::HEAVY_QUERIES;
        let wait = Duration::from_secs(10);
        std::thread::scope(|scope| {
            let mut permits: Vec<_> = (0..8).map(|_| gate.acquire().unwrap()).collect();
            let (finished, observed_finished) = mpsc::channel();
            scope.spawn(move || {
                let source = Context::new(Config::new());
                finished.send(gate.with_certification_context(&source, 4_095, |_| gate.active())).unwrap();
            });
            assert_eq!(observed_finished.recv_timeout(wait).unwrap(), Ok(8));

            let (waiting, observed_waiting) = mpsc::channel();
            let task = scope.spawn(move || {
                let source = Context::new(Config::new());
                query::TEST_ADMISSION_WAITING.set(Some(waiting));
                gate.with_certification_context(&source, 4_096, |_| gate.active())
            });
            observed_waiting.recv_timeout(wait).unwrap();
            // 通知发出时仍持有锁，重新取得锁后才能确认等待者已让出锁。
            assert_eq!(gate.active(), 8);
            drop(permits.pop().unwrap());
            assert_eq!(task.join().unwrap(), Ok(8));
        });
        assert_eq!(gate.active(), 0);
    });
}

#[test]
fn certification_admission_waits_for_stop_notification() {
    in_default_process("certification_admission_waits_for_stop_notification", || {
        use crate::executor::program_control::{CheckScope, ProgramControl, StopListener};
        use std::sync::mpsc;

        let _control = ProgramControl::install();
        let (dispatcher_started, started) = mpsc::channel();
        let (release_dispatcher, released) = mpsc::channel::<()>();
        let _blocker = StopListener::new(move || {
            dispatcher_started.send(()).unwrap();
            let _ = released.recv();
        });
        let gate = query::QueryAdmission::new(1);
        let permit = gate.acquire().unwrap();
        let (waiting, observed_waiting) = mpsc::channel();
        let (finished, observed_finished) = mpsc::channel();
        let limit = Duration::from_secs(2);
        std::thread::scope(|scope| {
            let gate = &gate;
            scope.spawn(move || {
                let _checks = CheckScope::enter(true);
                query::TEST_ADMISSION_WAITING.set(Some(waiting));
                finished.send(gate.acquire().map(drop)).unwrap();
            });
            observed_waiting.recv_timeout(limit).unwrap();
            assert_eq!(gate.active(), 1);
            assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
            started.recv_timeout(limit).unwrap();
            // 停止状态已发布，但分发线程仍在第一个回调。等待者应继续阻塞。
            let before_notification = observed_finished.recv_timeout(Duration::from_millis(100));
            drop(release_dispatcher);
            let after_notification = observed_finished.recv_timeout(limit);
            drop(permit);
            assert_eq!(before_notification, Err(mpsc::RecvTimeoutError::Timeout));
            assert_eq!(after_notification, Ok(Err(SmtError::ProgramStopped)));
        });
    });
}

#[test]
fn certification_admission_release_wakes_controlled_and_independent_queries() {
    in_default_process("certification_admission_release_wakes_controlled_and_independent_queries", || {
        use crate::executor::program_control::{CheckScope, ProgramControl, StopListener};
        use std::sync::mpsc;

        let _control = ProgramControl::install();
        let gate = &query::QueryAdmission::new(1);
        let limit = Duration::from_secs(3);
        std::thread::scope(|scope| {
            let permit = gate.acquire().unwrap();
            let (dispatching, dispatch_started) = mpsc::channel();
            let (release, released) = mpsc::channel::<()>();
            let _blocker = StopListener::new(move || {
                dispatching.send(()).unwrap();
                let _ = released.recv();
            });
            let release_dispatcher = release;
            let (finished, completion) = mpsc::channel();
            for controlled in [true, false] {
                let (waiting, observed_waiting) = mpsc::channel();
                let finished = finished.clone();
                scope.spawn(move || {
                    let _checks = CheckScope::enter(controlled);
                    query::TEST_ADMISSION_WAITING.set(Some(waiting));
                    let _ = finished.send((controlled, gate.acquire()));
                });
                observed_waiting.recv_timeout(limit).unwrap();
                assert_eq!(gate.active(), 1);
            }

            assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
            dispatch_started.recv_timeout(limit).unwrap();
            drop(permit);
            // 保留独立查询取得的许可，直到两个结果都已返回。
            // 因此一次单独的唤醒只能让其中一个等待者完成。
            let received = completion
                .recv_timeout(limit)
                .and_then(|first| completion.recv_timeout(limit).map(|second| [first, second]));
            drop(release_dispatcher);
            if received.is_err() {
                // 让失败用例也能回收等待线程，避免作用域在断言后卡住。
                drop(completion);
                drop(gate.acquire().unwrap());
            }
            let [first, second] = received.unwrap();
            let [(controlled, stopped), (independent, permit)] =
                if first.0 { [first, second] } else { [second, first] };
            assert!(controlled);
            assert!(!independent);
            assert!(matches!(stopped, Err(SmtError::ProgramStopped)));
            assert!(permit.is_ok());
        });
        assert_eq!(gate.active(), 0);
    });
}

#[test]
fn certification_admission_releases_running_and_waiting_queries() {
    in_default_process("certification_admission_releases_running_and_waiting_queries", || {
        use crate::executor::program_control::{self, CheckScope, ProgramControl};
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        use std::sync::mpsc;

        let gate = query::QueryAdmission::new(2);
        let active = AtomicUsize::new(0);
        let peak = AtomicUsize::new(0);
        let resident_bytes = AtomicUsize::new(0);
        let peak_bytes = AtomicUsize::new(0);
        let entered = AtomicUsize::new(0);
        let wait = Duration::from_secs(10);
        let mut control = ProgramControl::install();
        control.set_timeout(Instant::now(), Duration::ZERO);
        let (running, observed_running) = mpsc::channel();
        let (finished, observed_finished) = mpsc::channel();
        let mut outcomes = [const { None }; 16];
        std::thread::scope(|scope| {
            let launch = |id, waiting| {
                let running = running.clone();
                let finished = finished.clone();
                let (gate, active, peak, entered) = (&gate, &active, &peak, &entered);
                let (resident_bytes, peak_bytes) = (&resident_bytes, &peak_bytes);
                let (release, released) = mpsc::channel::<()>();
                scope.spawn(move || {
                    let _checks = CheckScope::enter(true);
                    let source = Context::new(Config::new());
                    let before = TEST_CONTEXT_LIFETIMES.get();
                    query::TEST_ADMISSION_WAITING.set(waiting);
                    let result = gate
                        .with_certification_context(&source, 4_096, |ctx| {
                            let concurrent = active.fetch_add(1, Relaxed) + 1;
                            peak.fetch_max(concurrent, Relaxed);
                            let payload = std::hint::black_box(vec![0u8; 64 * 1024]);
                            let bytes = resident_bytes.fetch_add(payload.len(), Relaxed) + payload.len();
                            peak_bytes.fetch_max(bytes, Relaxed);
                            entered.fetch_add(1, Relaxed);
                            let result = match id {
                                0..=3 => {
                                    // 每对同时驻留，其中一项返回失败。
                                    running.send(id).unwrap();
                                    let _ = released.recv();
                                    let mut solver = Solver::<B64>::new(ctx);
                                    if id == 1 {
                                        test_queries::with_results([Some(Z3_L_UNDEF)], || {
                                            solver.check_sat(SourceLoc::unknown())
                                        })
                                    } else {
                                        solver.check_sat(SourceLoc::unknown())
                                    }
                                }
                                4 | 5 => {
                                    // 用现有的原生中断登记包住可控工作，同步后始终仍在运行。
                                    let call = z3_timeout::program_call(ctx.z3_ctx, || {
                                        running.send(id).unwrap();
                                        let _ = released.recv();
                                    });
                                    assert!(call.is_none());
                                    Error(SmtError::ProgramStopped)
                                }
                                _ => panic!("等待任务在取消后仍开始构造求解器"),
                            };
                            let bytes = payload.len();
                            drop(payload);
                            resident_bytes.fetch_sub(bytes, Relaxed);
                            active.fetch_sub(1, Relaxed);
                            result
                        })
                        .unwrap_or_else(Error);
                    let after = TEST_CONTEXT_LIFETIMES.get();
                    let expected = if id < 6 { (1, 1) } else { (0, 0) };
                    assert_eq!((after.0 - before.0, after.1 - before.1), expected);
                    assert_eq!(program_control::interrupted(), id >= 4);
                    finished.send((id, result)).unwrap();
                });
                release
            };
            let mut record = |(id, result): (usize, SmtResult)| {
                assert!(outcomes[id].replace(result).is_none(), "每个任务只能交付一次");
            };
            let launch_pair = |first| {
                // 释放发送端即唤醒工作线程，断言失败时也能退出作用域。
                let release = [launch(first, None), launch(first + 1, None)];
                let mut entered =
                    [observed_running.recv_timeout(wait).unwrap(), observed_running.recv_timeout(wait).unwrap()];
                entered.sort_unstable();
                assert_eq!(entered, [first, first + 1]);
                release
            };
            for first in [0, 2] {
                drop(launch_pair(first));
                for _ in 0..2 {
                    record(observed_finished.recv_timeout(wait).unwrap());
                }
            }
            let release = launch_pair(4);
            let waiting: Vec<_> = (6..16)
                .map(|id| {
                    let (waiting, observed_waiting) = mpsc::channel();
                    drop(launch(id, Some(waiting)));
                    observed_waiting
                })
                .collect();
            for observed_waiting in waiting {
                observed_waiting.recv_timeout(wait).unwrap();
            }
            assert_eq!(gate.active(), 2);
            assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
            z3_timeout::interrupt_program_checks();
            // 运行中的两个 Context 仍持有额度时，十个排队任务都必须响应取消。
            let mut waiting_ids = Vec::new();
            for _ in 6..16 {
                let (id, result) = observed_finished.recv_timeout(wait).unwrap();
                assert_eq!(result, Error(SmtError::ProgramStopped));
                waiting_ids.push(id);
                record((id, result));
            }
            waiting_ids.sort_unstable();
            assert_eq!(waiting_ids, (6..16).collect::<Vec<_>>());
            assert_eq!(gate.active(), 2);
            drop(release);
            for _ in 4..6 {
                record(observed_finished.recv_timeout(wait).unwrap());
            }
        });
        assert_eq!(peak.load(Relaxed), 2);
        assert_eq!(peak_bytes.load(Relaxed), 131_072);
        assert_eq!(resident_bytes.load(Relaxed), 0);
        assert_eq!(entered.load(Relaxed), 6);
        assert_eq!(active.load(Relaxed), 0);
        assert_eq!(gate.active(), 0);
        for (id, result) in outcomes.into_iter().enumerate() {
            match id {
                0 | 2 | 3 => assert_eq!(result, Some(Sat)),
                1 => assert!(matches!(result, Some(Error(SmtError::Z3Unknown(_))))),
                _ => assert_eq!(result, Some(Error(SmtError::ProgramStopped))),
            }
        }
        drop(control);
        let first = gate.acquire().unwrap();
        let second = gate.acquire().unwrap();
        assert_eq!(gate.active(), 2);
        drop((first, second));
        assert_eq!(gate.active(), 0);
    });
}

#[test]
fn branch_witness_repairs_extended_word_in_guarded_premise() {
    in_default_process("branch_witness_repairs_extended_word_in_guarded_premise", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (extend, expected) in [
            (SignExtend as fn(u32, Box<Exp<Sym>>) -> Exp<Sym>, 0x91),
            (ZeroExtend as fn(u32, Box<Exp<Sym>>) -> Exp<Sym>, 0x25),
        ] {
            let mut solver = Solver::<B64>::new(&ctx);
            let choice = Var(solver.declare_const(Ty::Bool, info));
            let word = solver.declare_bitvector(8, info);
            let wide = extend(8, Box::new(Var(word)));
            let wide_value = if expected == 0x91 { 0xff91 } else { 0x25 };
            let required = Eq(Box::new(wide), Box::new(smtlib::bits64(wide_value, 16)));
            let premise = Or(Box::new(Not(Box::new(choice.clone()))), Box::new(required));
            solver.assert(premise.clone());
            let seed = And(
                Box::new(Not(Box::new(choice.clone()))),
                Box::new(Eq(Box::new(Var(word)), Box::new(smtlib::bits64(0, 8)))),
            );
            assert_eq!(solver.check_sat_with(&seed, info), Sat);
            let guard = solver.start_transaction();
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_branch(&choice, info, true), Some(Sat));
            let mut model = solver.take_stashed_model().unwrap();
            assert_eq!(model.get_var(word).unwrap().unwrap_exp(), smtlib::bits64(expected, 8));
            assert_eq!(model.get_exp(&premise).unwrap().unwrap_exp(), Bool(true));
            drop(model);
            assert_eq!(z3_timeout::test_query_count() - before, 0);
            solver.rollback_transaction(guard);
            assert_eq!(solver.take_stashed_model().unwrap().get_var(word).unwrap().unwrap_exp(), smtlib::bits64(0, 8));
        }
    });
}

#[test]
fn entry_branch_refutes_the_opposite_of_an_asserted_boolean_equality() {
    in_default_process("entry_branch_refutes_the_opposite_of_an_asserted_boolean_equality", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for positive in [true, false] {
            let mut solver = Solver::<B64>::new(&ctx);
            let choice = Var(solver.declare_const(Ty::Bool, info));
            let equality = if positive {
                Eq(Box::new(Bool(true)), Box::new(choice.clone()))
            } else {
                Not(Box::new(Eq(Box::new(choice.clone()), Box::new(Bool(true)))))
            };
            let opposite = if positive { Not(Box::new(choice.clone())) } else { choice.clone() };
            let live = if positive { choice } else { Not(Box::new(choice)) };
            solver.assert(equality);
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_sat_with_for_branch(&opposite, info, false), Some(Unsat));
            assert_eq!(z3_timeout::test_query_count() - before, 0);
            assert_eq!(solver.has_stashed_model(), false);
            assert_eq!(solver.check_sat_with_for_branch(&live, info, false), Some(Sat));
            assert_eq!(z3_timeout::test_query_count() - before, 1);
        }
    });
}

#[test]
fn compound_branch_refutes_the_opposite_of_its_original_guard() {
    in_default_process("compound_branch_refutes_the_opposite_of_its_original_guard", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let [a, b, c] = std::array::from_fn(|_| Var(solver.declare_const(Ty::Bool, info)));
        let guard = Or(Box::new(a), Box::new(Or(Box::new(b), Box::new(c))));
        let opposite = Not(Box::new(guard.clone()));
        let original = solver.translate_exp(&guard);
        let mut simplified = original.clone();
        assert_eq!(simplified.simplify(), true);
        assert_ne!(original.z3_ast, simplified.z3_ast);
        let tx = solver.start_transaction_with_guard(Some(opposite));
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&guard, info, true), Some(Unsat));
        assert_eq!(z3_timeout::test_query_count() - before, 0);
        solver.rollback_transaction(tx);
        assert_eq!(solver.check_sat_with_for_branch(&guard, info, true), Some(Sat));
    });
}

#[test]
fn compound_branch_repairs_an_unsatisfied_term_after_a_wide_guard() {
    in_default_process("compound_branch_repairs_an_unsatisfied_term_after_a_wide_guard", || {
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let parts: Vec<_> = (0..52).map(|_| Var(solver.declare_const(Ty::Bool, info))).collect();
        let word = solver.declare_bitvector(8, info);
        let target = |value| Eq(Box::new(Var(word)), Box::new(smtlib::bits64(value, 8)));
        let conjunction =
            |value| parts.iter().cloned().chain([target(value)]).reduce(|a, b| And(Box::new(a), Box::new(b))).unwrap();
        let initial = conjunction(0);
        let goal = conjunction(37);
        assert_eq!(solver.check_sat_with(&initial, info), Sat);
        let tx = solver.start_transaction();
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&goal, info, true), Some(Sat));
        let mut model = solver.take_stashed_model().unwrap();
        assert_eq!(model.get_exp(&goal).unwrap().unwrap_exp(), Bool(true));
        assert_eq!(model.get_var(word).unwrap().unwrap_exp(), smtlib::bits64(37, 8));
        drop(model);
        assert_eq!(z3_timeout::test_query_count() - before, 0);
        solver.rollback_transaction(tx);
    });
}

#[test]
fn managed_context_releases_on_program_stop() {
    in_default_process("managed_context_releases_on_program_stop", || {
        use crate::executor::program_control::{self, CheckScope, ProgramControl};
        let control = ProgramControl::install();
        let checks = CheckScope::enter(true);
        let (created, dropped) = TEST_CONTEXT_LIFETIMES.get();
        let mut managed = ManagedContext::new(Config::new());
        let result = managed.with_solver(&Checkpoint::<B64>::new(), |_| {
            program_control::cancel_internal();
            if program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            Ok(())
        });
        assert!(matches!(result, Err(ExecError::ProgramStopped)));
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (created + 1, dropped + 1));
        drop(checks);
        drop(control);
    });
}

#[test]
fn run_scopes_进程停止后释放且不再创建上下文() {
    in_default_process("run_scopes_进程停止后释放且不再创建上下文", || {
        use crate::executor::program_control::{self, CheckScope, ProgramControl};
        let control = ProgramControl::install();
        let checks = CheckScope::enter(true);
        let mut managed = ManagedContext::new(Config::new());
        let (created, dropped) = TEST_CONTEXT_LIFETIMES.get();
        let result = managed.run_scopes::<()>(|ctx, budget| {
            assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (created + 1, dropped));
            let solver = Solver::<B64>::new(ctx);
            assert!(!budget.record_job());
            program_control::cancel_internal();
            drop(solver);
            ScopeAction::Recycle
        });
        assert_eq!(result, None);
        assert_eq!(managed.run_scopes::<()>(|_, _| panic!("停止后不应进入回调")), None);
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (created + 1, dropped + 1));
        drop(checks);
        drop(control);
    });
}

#[test]
fn 回放批次共享改写且保留前缀和每条断言() {
    in_default_process("回放批次共享改写且保留前缀和每条断言", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let x = solver.declare_bitvector(8, loc);
        let d = solver.declare_bitvector(8, loc);
        let bv = |n| Box::new(smtlib::bits64(n, 8));
        solver.assert_eq(Var(d), *bv(8));
        let remainder = Eq(Box::new(Bvurem(Box::new(Var(x)), Box::new(Var(d)))), bv(0));
        let bound = Bvule(Box::new(ZeroExtend(120, Box::new(Var(x)))), Box::new(smtlib::bits64(42, 128)));
        let root = And(Box::new(remainder), Box::new(bound));
        let hits = || rewrite::diagnostics()["effective-width"].as_u64().unwrap();
        let before = hits();
        let assertions = vec![root; 4];
        solver.assert_batch(assertions).unwrap();
        assert_eq!(hits() - before, 1);
        assert_eq!(solver.native_assertions.len(), 5);
        assert_eq!(solver.asserts_since_check(), 5);
        for (n, expected) in [(0, Sat), (40, Sat), (41, Unsat), (48, Unsat)] {
            assert_eq!(solver.check_sat_with(&Eq(Box::new(Var(x)), bv(n)), loc), expected);
        }
    });
}

#[test]
fn 批量断言服从保存点和回滚() {
    in_default_process("批量断言服从保存点和回滚", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let x = solver.declare_const(Ty::Bool, loc);
        let y = solver.declare_const(Ty::Bool, loc);
        solver.assert(Var(x));
        let tx = solver.start_transaction();
        solver.assert_batch(vec![Var(y), Not(Box::new(Var(x)))]).unwrap();
        assert_eq!(solver.native_assertions.len(), 1);
        assert_eq!(solver.check_sat(loc), Unsat);
        solver.rollback_transaction(tx);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(y))), loc), Sat);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(x))), loc), Unsat);
    });
}

#[test]
fn 随机见证恢复区分软时限和整场停止() {
    in_default_process("随机见证恢复区分软时限和整场停止", || {
        use crate::executor::program_control::stop_after_checks;
        let ctx = Context::new(Config::for_model());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let x = solver.declare_const(Ty::Bool, loc);
        solver.assert(Var(x));
        let point = checkpoint(&mut solver);
        let restore = || Solver::try_from_randomized_witness_checkpoint(&ctx, point.clone(), 7);
        assert!(with_interruptible_query(std::time::Duration::ZERO, || restore().map(Some)).unwrap().is_none());
        stop_after_checks(1, || {
            assert!(matches!(restore(), Err(ExecError::Smt(SmtError::ProgramStopped))));
        });
        assert_eq!(restore().unwrap().check_sat_with(&Not(Box::new(Var(x))), loc), Unsat);
    });
}

#[test]
fn 随机见证恢复空检查点检查入口和返回预算() {
    in_default_process("随机见证恢复空检查点检查入口和返回预算", || {
        use crate::executor::program_control::stop_after_checks;
        let ctx = Context::new(Config::for_model());
        let restore = || Solver::try_from_randomized_witness_checkpoint(&ctx, Checkpoint::<B64>::new(), 7);
        let created = REPLAY_SOLVERS.get();
        assert!(with_interruptible_query(std::time::Duration::ZERO, || restore().map(Some)).unwrap().is_none());
        assert_eq!(REPLAY_SOLVERS.get(), created);
        for checks in [0, 1] {
            stop_after_checks(checks, || {
                assert!(matches!(restore(), Err(ExecError::Smt(SmtError::ProgramStopped))));
            });
            assert_eq!(REPLAY_SOLVERS.get() - created, checks);
        }
        assert_eq!(restore().unwrap().asserts_since_check(), 0);
    });
}

fn native_assertion_count(solver: &Solver<B64>) -> u32 {
    unsafe {
        let z3 = solver.ctx.z3_ctx;
        let assertions = sat::AstVector::retain(z3, Z3_solver_get_assertions(z3, solver.z3_solver));
        Z3_ast_vector_size(z3, assertions.1)
    }
}

#[test]
fn 批量断言在构建期间响应停止() {
    in_default_process("批量断言在构建期间响应停止", || {
        use crate::executor::program_control::stop_after_checks;
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let x = solver.declare_const(Ty::Bool, loc);
        let before = ASSERTION_TRANSLATIONS.get();
        stop_after_checks(4, || {
            assert!(matches!(solver.assert_batch(vec![Var(x); 128]), Err(ExecError::ProgramStopped)));
        });
        assert_eq!(ASSERTION_TRANSLATIONS.get() - before, 4);
        assert_eq!(solver.trace.head.len(), 1, "只保留声明");
        assert_eq!(solver.native_assertions.len(), 0);
        assert_eq!(native_assertion_count(&solver), 0);
        assert_eq!(solver.asserts_since_check(), 0);
        assert!(solver.replay_assertions.is_none());
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(x))), loc), Sat);
    });
}

#[test]
fn 合取前缀扫描在首个字面量软超时后停止() {
    in_default_process("合取前缀扫描在首个字面量软超时后停止", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let [a, b] = std::array::from_fn(|_| solver.declare_const(Ty::Bool, SourceLoc::unknown()));
        let first = solver.translate_exp(&Var(a));
        let root = first.mk_and(&solver.translate_exp(&Var(b)));
        let mut visited = ahash::AHashSet::new();
        let mut terms = Vec::new();
        let result = z3_timeout::with_interruptible_timeout(Duration::from_secs(60), || unsafe {
            query::visit_flattened_connective(
                ctx.z3_ctx,
                [root.z3_ast],
                decl_kind::AND,
                &mut visited,
                z3_timeout::rewrite_stopped,
                |term| {
                    terms.push(term);
                    z3_timeout::expire_soft_deadline_for_test();
                    Some(())
                },
            )
        });
        assert_eq!(terms, [first.z3_ast]);
        assert_eq!(visited.len(), 2);
        assert_eq!(result, None);
    });
}

#[test]
fn 批量断言在代入期间软超时丢弃全部缓冲() {
    in_default_process("批量断言在代入期间软超时丢弃全部缓冲", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let x = solver.declare_bitvector(8, loc);
        let d = solver.declare_bitvector(8, loc);
        solver.assert_eq(Var(d), smtlib::bits64(8, 8));
        let rem = Eq(Box::new(Bvurem(Box::new(Var(x)), Box::new(Var(d)))), Box::new(smtlib::bits64(0, 8)));
        let before = ASSERTION_TRANSLATIONS.get();
        let result = with_interruptible_query(std::time::Duration::from_secs(60), || {
            z3_timeout::TEST_ON_SUBSTITUTION.set(Some(Box::new(|| {
                z3_timeout::expire_soft_deadline_for_test();
                assert!(z3_timeout::rewrite_stopped());
                assert!(!z3_timeout::continue_probe().unwrap(), "试探不能消费已取消的改写结果");
            })));
            solver.assert_batch(vec![rem; 4]).map(Some)
        });
        assert!(result.unwrap().is_none());
        assert!(z3_timeout::TEST_ON_SUBSTITUTION.take().is_none());
        assert_eq!(ASSERTION_TRANSLATIONS.get() - before, 4);
        assert_eq!(solver.trace.head.len(), 3, "两条声明和已有断言");
        assert_eq!(solver.native_assertions.len(), 1);
        assert_eq!(native_assertion_count(&solver), 1);
        assert_eq!(solver.asserts_since_check(), 1);
    });
}

#[test]
fn 批量断言在原生提交中软超时只保留独立前缀() {
    in_default_process("批量断言在原生提交中软超时只保留独立前缀", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let x = solver.declare_bitvector(8, loc);
        let d = solver.declare_bitvector(8, loc);
        let bv = |n| Box::new(smtlib::bits64(n, 8));
        let rem = Eq(Box::new(Bvurem(Box::new(Var(x)), Box::new(Var(d)))), bv(0));
        let result = with_interruptible_query(std::time::Duration::from_secs(60), || {
            TEST_AFTER_NATIVE_ASSERT.set(Some(z3_timeout::expire_soft_deadline_for_test));
            solver.assert_batch(vec![rem.clone(), Eq(Box::new(Var(d)), bv(8))]).map(Some)
        });
        assert!(result.unwrap().is_none());
        assert_eq!(solver.trace.head.len(), 3);
        assert!(matches!(&solver.trace.head[2], Event::Smt(Def::Assert(exp), ..) if exp == &rem));
        assert_eq!(solver.native_assertions.len(), 1);
        assert_eq!(native_assertion_count(&solver), 1);
        assert_eq!(solver.asserts_since_check(), 1);
        // 未提交的 d = 8 不能把已提交的余数条件改写成低三位为零。
        solver.assert_eq(Var(d), *bv(2));
        assert_eq!(solver.check_sat_with(&Eq(Box::new(Var(x)), bv(2)), loc), Sat);
        assert_eq!(solver.check_sat_with(&Eq(Box::new(Var(x)), bv(3)), loc), Unsat);
    });
}

#[test]
fn 软超时中断快照构建且不写出断言() {
    in_default_process("软超时中断快照构建且不写出断言", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.assert(Var(flag));
        let roots: Vec<_> = solver.native_assertion_asts().collect();
        let snapshot = z3_timeout::with_interruptible_timeout(Duration::ZERO, || solver.query_from_assertions(&roots));
        assert!(matches!(snapshot, Err(SmtError::DeferredQuery { purpose: "interruptible_timeout", .. })));
        let mut output = Vec::new();
        let result = z3_timeout::with_interruptible_timeout(Duration::ZERO, || solver.write_smtlib(&mut output));
        assert_eq!(result.unwrap_err().kind(), std::io::ErrorKind::Interrupted);
        assert!(output.is_empty());
        solver.write_smtlib(&mut output).unwrap();
        assert!(String::from_utf8(output).unwrap().contains("(assert "));
    });
}

#[test]
fn 混合批次仅缓存不依赖前缀的缩窄() {
    in_default_process("混合批次仅缓存不依赖前缀的缩窄", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let x = solver.declare_bitvector(8, loc);
        let d = solver.declare_bitvector(8, loc);
        solver.assert_eq(Var(d), smtlib::bits64(8, 8));
        let bound = Bvule(Box::new(ZeroExtend(120, Box::new(Var(x)))), Box::new(smtlib::bits64(42, 128)));
        let rem = Eq(Box::new(Bvurem(Box::new(Var(x)), Box::new(Var(d)))), Box::new(smtlib::bits64(0, 8)));
        let stable = solver.translate_exp(&bound);
        let dependent = solver.translate_exp(&rem);
        solver.assert_batch(vec![bound, rem]).unwrap();
        let hits = || rewrite::diagnostics()["effective-width"].as_u64().unwrap();
        let before = hits();
        assert!(unsafe { rewrite::narrow::lower(&ctx, &[stable.z3_ast]) }.is_some());
        assert_eq!(hits(), before, "无前提的根必须与逐条提交一样命中缓存");
        assert!(unsafe { rewrite::narrow::lower(&ctx, &[dependent.z3_ast]) }.is_none());
    });
}

#[test]
fn 可中断随机见证恢复走批量缩窄且软超时返回未决() {
    in_default_process("可中断随机见证恢复走批量缩窄且软超时返回未决", || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_bitvector(8, info);
        let d = solver.declare_bitvector(8, info);
        let bv = |v| Box::new(smtlib::bits64(v, 8));
        solver.assert(Eq(Box::new(Var(d)), bv(8)));
        let rem = Eq(Box::new(Bvurem(Box::new(Var(x)), Box::new(Var(d)))), bv(0));
        let wide = Bvule(Box::new(ZeroExtend(120, Box::new(Var(x)))), Box::new(crate::primop_util::smt_i128(42)));
        let goal = And(Box::new(rem), Box::new(wide));
        for _ in 0..4 {
            solver.assert(goal.clone());
        }
        let point = checkpoint(&mut solver);

        // 1. 批量缩窄期间触发软超时时，restore_checkpoint 的 ReplayMode::Checkpoint 分支必须返回 DeferredQuery。
        let timeout_ctx = Context::new(Config::new());
        let timed_out = z3_timeout::with_interruptible_timeout(Duration::from_secs(60), || {
            z3_timeout::TEST_ON_SUBSTITUTION.set(Some(Box::new(z3_timeout::expire_soft_deadline_for_test)));
            Solver::try_from_randomized_witness_checkpoint(&timeout_ctx, point.clone(), 7)
        });
        assert!(z3_timeout::TEST_ON_SUBSTITUTION.take().is_none());
        assert!(matches!(
            timed_out,
            Err(ExecError::Smt(SmtError::DeferredQuery { purpose: "interruptible_timeout", .. }))
        ));

        // 2. 正常恢复时，检查点内四条重复断言必须共享单次批量位宽缩窄（effective-width 仅增 1 次而非 4 次）。
        let batch_ctx = Context::new(Config::new());
        let hits = || rewrite::diagnostics()["effective-width"].as_u64().unwrap();
        let before = hits();
        let mut restored = Solver::try_from_randomized_witness_checkpoint(&batch_ctx, point, 7).unwrap();
        assert_eq!(hits() - before, 1, "可中断随机见证恢复必须走单次批量位宽缩窄");
        assert_eq!(restored.native_assertion_asts().count(), 5);
        assert_eq!(native_assertion_count(&restored), 5);
        for (value, expected) in [(40, Sat), (41, Unsat), (48, Unsat)] {
            let condition = Eq(Box::new(Var(x)), bv(value));
            assert_eq!(restored.check_sat_with(&condition, info), expected);
        }
    });
}
