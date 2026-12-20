//! 保存点的提交、回滚与事件出口契约。
use super::*;
use crate::bitvector::b64::B64;
use smtlib::Def::*;
use smtlib::Exp::*;

#[test]
fn buffered_assertions_reuse_shared_definitions_without_first_read_simplification() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for commit in [false, true] {
        let mut solver = Solver::<B64>::new(&ctx);
        let input = solver.declare_bitvector(8, info);
        let guard = solver.declare_const(Ty::Bool, info);
        let sum = solver.define_const(Bvadd(Box::new(Var(input)), Box::new(smtlib::bits64(3, 8))), info);
        let test = solver.define_const(Eq(Box::new(Var(sum)), Box::new(smtlib::bits64(17, 8))), info);
        let root = solver.start_transaction();
        solver.start_transaction_with_guard(Some(Var(guard)));
        solver.assert(Var(test));
        solver.commit_transaction();
        let before = AST_SIMPLIFY_CALLS.get();
        assert_eq!(solver.transaction_assertions().len(), 1);
        if commit {
            solver.commit_transaction();
        } else {
            solver.rollback_transaction(root);
        }
        assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0);
        let case = |active, value| {
            And(
                Box::new(if active { Var(guard) } else { Not(Box::new(Var(guard))) }),
                Box::new(Eq(Box::new(Var(input)), Box::new(smtlib::bits64(value, 8)))),
            )
        };
        assert!(solver.check_sat_with(&case(false, 0), info).is_sat().unwrap());
        assert!(solver.check_sat_with(&case(true, 14), info).is_sat().unwrap());
        if commit {
            assert!(solver.check_sat_with(&case(true, 0), info).is_unsat().unwrap());
        } else {
            assert!(solver.check_sat_with(&case(true, 0), info).is_sat().unwrap());
        }
    }
}

#[test]
fn compact_declaration_undo_replays_shared_prefix() {
    assert_eq!(std::mem::size_of::<DeclarationUndoOp>(), 8);
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let bits = |n| Bits64(B64::new(n, 8));
    let mut parent = Solver::<B64>::new(&ctx);
    let first = parent.define_const(bits(1), info);
    let second = parent.define_const(bits(2), info);
    let shared = parent.arm_entry_checkpoint();
    let suffix = parent.define_const(bits(3), info);
    let left = parent.arm_entry_checkpoint();
    let mut sibling = Solver::<B64>::from_checkpoint(&ctx, shared);
    assert_eq!(sibling.define_const(bits(4), info), suffix);
    let right = sibling.arm_entry_checkpoint();

    let mut replay = ArmReplay::new(&ctx);
    let counts = [(left.clone(), 3), (right, 4), (left.clone(), 3), (left, 3)].map(|(point, expected)| {
        let (solver, visited) = replay.restore(point);
        assert_eq!(solver.structural_i128(first), Some(1));
        assert_eq!(solver.structural_i128(second), Some(2));
        assert_eq!(solver.structural_i128(suffix), Some(expected));
        replay.finish();
        visited
    });
    assert_eq!(counts, [3, 1, 1, 0]);
}

#[test]
fn compact_declaration_undo_restores_nested_commit_and_enum_visibility() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let bits = |n| Bits64(B64::new(n, 8));
    let mut parent = Solver::<B64>::new(&ctx);
    let guard = parent.declare_const(Ty::Bool, info);
    let original = parent.define_const(bits(1), info);
    let alternative = parent.define_const(bits(2), info);
    let chosen = parent.with_def_attrs(DefAttrs::default().join_choice(), |solver| {
        solver.define_const(Ite(Box::new(Var(guard)), Box::new(Var(original)), Box::new(Var(alternative))), info)
    });
    let target = parent.declare_const(Ty::BitVec(8), info);
    let function = parent.fresh();
    parent.add(DeclareFun(function, vec![Ty::Bool], Ty::Bool));
    let prefix = parent.arm_entry_checkpoint();
    let entry_enum = Name::from_u32(5);
    let body_enum = Name::from_u32(6);
    parent.get_enum(entry_enum, 2);
    let entry = parent.arm_entry_checkpoint();

    let mut replay = ArmReplay::new(&ctx);
    let (solver, _) = replay.restore(entry.clone());
    let original_target = solver.decls[&target].ast().z3_ast;
    let original_function = solver.func_decls[&function].z3_func_decl;
    assert_eq!(solver.enums.enums[&entry_enum].consts.len(), 2);
    assert!(!solver.enums.enums.contains_key(&body_enum));

    let outer = solver.start_transaction();
    solver.add(DefineConst(alternative, bits(4)));
    solver.start_transaction();
    solver.add(DefineConst(alternative, bits(5)));
    solver.mark_bitvector(alternative);
    solver.add_event(Event::Smt(
        Assert(Eq(Box::new(Var(target)), Box::new(Var(chosen)))),
        DefAttrs { attrs: 32 },
        info,
    ));
    solver.add(DeclareFun(function, vec![Ty::Bool], Ty::BitVec(8)));
    let added = solver.define_bitvector(bits(6), info);
    let added_function = solver.fresh();
    solver.add(DeclareFun(added_function, vec![], Ty::Bool));
    solver.get_enum(body_enum, 3);
    solver.commit_transaction();

    let mut selection = solver.join_branch_selection(&Var(guard), true).unwrap();
    assert_eq!(solver.select_join_symbol(target, &mut selection), original);
    assert_eq!(solver.structural_i128(alternative), Some(5));
    assert_eq!(solver.structural_i128(added), Some(6));
    assert!(solver.is_sail_bitvector(added));
    assert_ne!(solver.func_decls[&function].z3_func_decl, original_function);
    assert!(solver.func_decls.contains_key(&added_function));
    assert!(solver.is_sail_bitvector(alternative));
    assert_eq!(solver.enums.enums[&body_enum].consts.len(), 3);

    solver.rollback_transaction(outer);
    let mut selection = solver.join_branch_selection(&Var(guard), true).unwrap();
    assert_eq!(solver.select_join_symbol(target, &mut selection), target);
    assert_eq!(solver.select_join_symbol(chosen, &mut selection), original);
    assert_eq!(solver.structural_i128(alternative), Some(2));
    assert_eq!(solver.decls[&target].ast().z3_ast, original_target);
    assert_eq!(solver.func_decls[&function].z3_func_decl, original_function);
    assert!(!solver.func_decls.contains_key(&added_function));
    assert!(!solver.is_sail_bitvector(alternative));
    assert!(!solver.decls.contains_key(&added));
    assert!(!solver.is_sail_bitvector(added));
    assert_eq!(solver.enums.enums[&entry_enum].consts.len(), 2);
    assert_eq!(solver.enums.enums[&body_enum].consts.len(), 3, "正文枚举在臂结束前仍可重放");
    replay.finish();

    let (solver, visited) = replay.restore(entry);
    assert_eq!(visited, 0);
    assert_eq!(solver.enums.enums[&entry_enum].consts.len(), 2);
    assert!(!solver.enums.enums.contains_key(&body_enum));
    replay.finish();

    let (solver, visited) = replay.restore(prefix);
    assert_eq!(visited, 0);
    assert!(!solver.enums.enums.contains_key(&entry_enum));
    assert!(!solver.enums.enums.contains_key(&body_enum));
    replay.finish();
}

#[test]
fn arm_replay_defers_join_metadata_until_read_and_rewinds_unread_entries() {
    const DEPTH: usize = 1_024;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut parent = Solver::<B64>::new(&ctx);
    let positive = parent.declare_const(Ty::Bool, info);
    let other = parent.declare_const(Ty::Bool, info);
    let bits = |n| smtlib::bits64(n, 8);
    let left = parent.define_const(bits(7), info);
    let guard =
        parent.with_def_attrs(DefAttrs::default().join_choice(), |solver| solver.define_const(Var(positive), info));
    let abbreviated_guard = parent.abbreviate_guard(And(Box::new(Var(guard)), Box::new(Var(other))), info);
    let joined = parent.with_def_attrs(DefAttrs::default().join_choice(), |solver| {
        solver.define_const(Ite(Box::new(Var(abbreviated_guard)), Box::new(Var(left)), Box::new(bits(9))), info)
    });
    let value = parent.abbreviate_value(joined, info).unwrap();
    let mut last = guard;
    for _ in 0..DEPTH {
        last = parent.define_const(Not(Box::new(Var(last))), info);
    }
    let short = parent.arm_entry_checkpoint();
    let mut dead = Vec::new();
    for _ in 0..200 {
        parent.with_def_attrs(DefAttrs::default().join_choice(), |solver| {
            let combined = solver.define_const(Or(Box::new(Var(positive)), Box::new(Var(other))), info);
            dead.push(solver.define_const(Var(combined), info));
            dead.push(solver.define_const(Ite(Box::new(Var(combined)), Box::new(bits(1)), Box::new(bits(2))), info));
        });
    }
    let long = parent.arm_entry_checkpoint();
    let worker = Context::new(Config::new());
    let eager_ctx = Context::new(Config::new());
    let mut replay = ArmReplay::new(&worker);
    let counts = || (ARM_ENTRY_CONST_TRANSLATIONS.get(), ARM_ENTRY_ASSERT_TRANSLATIONS.get());
    let start = counts();
    let translated = ARM_ENTRY_EXP_TRANSLATIONS.get();
    let (solver, _) = replay.restore(long);
    solver.with_deferred_region_queries(|solver| {
        let tx = solver.start_transaction();
        solver.rollback_transaction(tx);
    });
    assert_eq!(counts().0 - start.0, 0, "未读取汇合元数据的 B 臂入口不得翻译绑定");
    assert_eq!(counts().1 - start.1, 0, "未查询的 B 臂入口不得翻译断言");
    assert_eq!(ARM_ENTRY_EXP_TRANSLATIONS.get() - translated, 0, "未读取汇合元数据的 B 臂入口不得翻译表达式");
    replay.finish();

    let drops = ARM_ENTRY_UNTRANSLATED_DROPS.get();
    let (solver, _) = replay.restore(short.clone());
    assert_eq!(counts(), start, "回退不得翻译被撤销的定义");
    assert!(dead.iter().all(|sym| !solver.decls.contains_key(sym)));
    assert_eq!(ARM_ENTRY_UNTRANSLATED_DROPS.get() - drops, 600);
    let mut eager = Solver::from_arm_checkpoint(&eager_ctx, short);
    for current in [solver, &mut eager] {
        let tx = current.start_transaction();
        let target = current.translate_exp(&Var(joined));
        assert_eq!(
            current.entry_join_guard(&target).unwrap().z3_ast,
            current.translate_exp(&Var(abbreviated_guard)).z3_ast
        );
        let selection = current.join_branch_selection(&Var(last), true).unwrap();
        assert_eq!(current.selected_join_guard(guard, &selection), Some(true));
        let mut selection = current.join_branch_selection(&Var(abbreviated_guard), true).unwrap();
        assert_eq!(current.select_join_symbol(value, &mut selection), left);
        current.assert(Var(abbreviated_guard));
        assert_eq!(current.check_sat(info), Sat);
        assert_eq!(current.check_sat_with(&Neq(Box::new(Var(value)), Box::new(bits(7))), info), Unsat);
        current.rollback_transaction(tx);
    }
    replay.finish();
}

#[test]
fn arm_replay_freezes_join_metadata_before_rebinding_and_restores_abbreviations() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let bits = |n| smtlib::bits64(n, 8);
    let mut parent = Solver::<B64>::new(&ctx);
    let input = parent.declare_const(Ty::Bool, info);
    let previous = parent.define_const(Var(input), info);
    let function = parent.fresh();
    parent.add(DeclareFun(function, vec![Ty::BitVec(8)], Ty::Bool));
    let applied = parent.define_const(App(function, vec![bits(0)]), info);
    let conjunction = And(Box::new(Var(input)), Box::new(Var(applied)));
    let guard = parent.abbreviate_guard(conjunction.clone(), info);
    let registered =
        parent.with_def_attrs(DefAttrs::default().join_choice(), |solver| solver.define_const(Var(guard), info));
    let left = parent.define_const(bits(7), info);
    let joined = parent.with_def_attrs(DefAttrs::default().join_choice(), |solver| {
        solver.define_const(Ite(Box::new(Var(guard)), Box::new(Var(left)), Box::new(bits(9))), info)
    });
    let value = parent.declare_const(Ty::BitVec(8), info);
    let short = parent.arm_entry_checkpoint();
    let equality = Eq(Box::new(Var(value)), Box::new(Var(joined)));
    parent.add_event(Event::Smt(Assert(equality), DefAttrs { attrs: 32 }, info));
    parent.add(DefineConst(input, Not(Box::new(Var(input)))));
    parent.add(DeclareFun(function, vec![Ty::BitVec(8)], Ty::BitVec(8)));
    parent.add(DefineConst(joined, bits(11)));
    let long = parent.arm_entry_checkpoint();
    let worker = Context::new(Config::new());
    let eager_ctx = Context::new(Config::new());
    let mut replay = ArmReplay::new(&worker);
    let (solver, _) = replay.restore(long.clone());
    let mut eager = Solver::from_arm_checkpoint(&eager_ctx, long);
    for current in [solver, &mut eager] {
        let frozen = And(Box::new(Var(previous)), Box::new(Var(applied)));
        let mut selection = current.join_branch_selection(&frozen, true).unwrap();
        assert_eq!(current.selected_join_guard(registered, &selection), Some(true));
        assert_eq!(current.select_join_symbol(value, &mut selection), left);
        assert_eq!(current.check_sat_with(&Var(guard), info), Sat);
        assert_eq!(current.check_sat_with(&And(Box::new(Var(guard)), Box::new(Var(input))), info), Unsat);
    }
    replay.finish();
    let (solver, _) = replay.restore(short);
    let mut selection = solver.join_branch_selection(&conjunction, true).unwrap();
    assert_eq!(solver.selected_join_guard(registered, &selection), Some(true));
    assert_eq!(solver.select_join_symbol(value, &mut selection), value);
    assert_eq!(solver.select_join_symbol(joined, &mut selection), left);
    replay.finish();
}

#[test]
fn arm_replay_translates_only_consumed_entry_expressions() {
    const DEPTH: u64 = 2_048;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let bits = |n| Bits64(B64::new(n, 32));
    let mut parent = Solver::<B64>::new(&ctx);
    let input = parent.declare_const(Ty::BitVec(32), info);
    parent.assert_eq(Var(input), bits(7));
    let short = parent.arm_entry_checkpoint();
    let read = parent.define_const(bits(9), info);
    let mut last = input;
    for _ in 0..DEPTH {
        last = parent.define_const(Bvadd(Box::new(Var(last)), Box::new(bits(1))), info);
    }
    let mut dead = Vec::new();
    for n in 0..200 {
        dead.push(parent.define_const(Bvnot(Box::new(bits(n))), info));
        parent.assert(Bvugt(Box::new(bits(n + 1)), Box::new(bits(n))));
    }
    let long = parent.arm_entry_checkpoint();
    let worker = Context::new(Config::new());
    let mut replay = ArmReplay::new(&worker);
    let counts = || (ARM_ENTRY_ASSERT_TRANSLATIONS.get(), ARM_ENTRY_CONST_TRANSLATIONS.get());
    let start = counts();
    let (solver, _) = replay.restore(long.clone());
    assert_eq!(counts(), start, "恢复入口期间翻译的断言和常量必须均为零");
    let queries = z3_timeout::test_query_count();
    solver.with_deferred_region_queries(|solver| {
        let tx = solver.start_transaction();
        assert_eq!(solver.translate_exp(&Var(read)).get_numeral_u64().unwrap(), 9);
        solver.rollback_transaction(tx);
    });
    assert_eq!(counts(), (start.0, start.1 + 1));
    assert_eq!(z3_timeout::test_query_count(), queries);
    replay.finish();

    let mut eager = Solver::from_arm_checkpoint(&worker, long.clone());
    let start = counts();
    let (solver, _) = replay.restore(long);
    for current in [solver, &mut eager] {
        assert_eq!(current.length(last), Some(32));
        assert_eq!(current.check_sat(info), Sat);
        assert_eq!(Model::new(current).get_var(last).unwrap().unwrap_exp(), bits(DEPTH + 7));
        let different = Neq(Box::new(Var(last)), Box::new(bits(DEPTH + 7)));
        assert_eq!(current.check_sat_with(&different, info), Unsat);
    }
    assert_eq!(counts(), (start.0 + 201, start.1 + DEPTH as usize));
    replay.finish();

    let discarded = ARM_ENTRY_UNTRANSLATED_DROPS.get();
    let (solver, _) = replay.restore(short);
    assert!(dead.iter().all(|sym| !solver.decls.contains_key(sym)));
    assert_eq!(ARM_ENTRY_UNTRANSLATED_DROPS.get() - discarded, 200);
    assert_eq!(counts(), (start.0 + 201, start.1 + DEPTH as usize), "回退时不翻译未读的定义");
    replay.finish();
}

#[test]
fn arm_replay_freezes_entry_expressions_before_rebinding() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let bits = |n| Bits64(B64::new(n, 8));
    let mut parent = Solver::<B64>::new(&ctx);
    let input = parent.declare_const(Ty::BitVec(8), info);
    let before = parent.define_const(Bvadd(Box::new(Var(input)), Box::new(bits(1))), info);
    let function = parent.fresh();
    let applied = || App(function, vec![bits(0)]);
    parent.add(DeclareFun(function, vec![Ty::BitVec(8)], Ty::BitVec(8)));
    let value = parent.define_const(applied(), info);
    parent.assert_eq(applied(), bits(5));
    parent.assert_eq(Var(input), bits(3));
    let short = parent.arm_entry_checkpoint();
    parent.add(DefineConst(input, Bvadd(Box::new(Var(input)), Box::new(bits(10)))));
    parent.add(DeclareFun(function, vec![Ty::BitVec(8)], Ty::Bool));
    parent.assert(applied());
    let after = parent.define_const(Bvadd(Box::new(Var(input)), Box::new(bits(1))), info);
    parent.assert_eq(Var(after), bits(14));
    let long = parent.arm_entry_checkpoint();

    let worker = Context::new(Config::new());
    let mut replay = ArmReplay::new(&worker);
    let assert_translations = ARM_ENTRY_ASSERT_TRANSLATIONS.get();
    let (solver, _) = replay.restore(long.clone());
    assert_eq!(ARM_ENTRY_ASSERT_TRANSLATIONS.get() - assert_translations, 0);
    assert_eq!(solver.check_sat(info), Sat);
    assert_eq!(Model::new(solver).get_var(before).unwrap().unwrap_exp(), bits(4));
    assert_eq!(Model::new(solver).get_var(after).unwrap().unwrap_exp(), bits(14));
    assert_eq!(Model::new(solver).get_var(value).unwrap().unwrap_exp(), bits(5));
    replay.finish();

    let mut body = ArmReplay::new(&worker);
    let (solver, _) = body.restore(short);
    let tx = solver.start_transaction();
    let assert_translations = ARM_ENTRY_ASSERT_TRANSLATIONS.get();
    solver.add(DefineConst(input, bits(20)));
    solver.add(DeclareFun(function, vec![Ty::BitVec(8)], Ty::Bool));
    solver.assert(applied());
    assert_eq!(ARM_ENTRY_ASSERT_TRANSLATIONS.get() - assert_translations, 0);
    assert_eq!(solver.check_sat(info), Sat);
    assert_eq!(Model::new(solver).get_var(before).unwrap().unwrap_exp(), bits(4));
    assert_eq!(Model::new(solver).get_var(input).unwrap().unwrap_exp(), bits(20));
    assert_eq!(Model::new(solver).get_var(value).unwrap().unwrap_exp(), bits(5));
    solver.rollback_transaction(tx);
    assert_eq!(solver.check_sat(info), Sat);
    assert_eq!(Model::new(solver).get_var(input).unwrap().unwrap_exp(), bits(3));
    body.finish();

    let (solver, _) = replay.restore(long);
    assert_eq!(solver.check_sat(info), Sat);
    assert_eq!(Model::new(solver).get_var(after).unwrap().unwrap_exp(), bits(14));
    replay.finish();
}

#[test]
fn arm_replay_installs_all_entry_assertions_at_base_scope() {
    const CHILD: &str = "ISLA_ARM_REPLAY_SYNC_TEST_CHILD";
    let tactic = match std::env::var(CHILD).as_deref() {
        Ok("default") => Tactic::Default,
        Ok("qfaufbv") => Tactic::Qfaufbv,
        Err(std::env::VarError::NotPresent) => {
            for tactic in ["qfaufbv", "default"] {
                let output = std::process::Command::new(std::env::current_exe().unwrap())
                    .args(["--exact", "smt::transaction_tests::arm_replay_installs_all_entry_assertions_at_base_scope"])
                    .env(CHILD, tactic)
                    .output()
                    .unwrap();
                assert!(
                    output.status.success(),
                    "{tactic}\n{}{}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                );
            }
            return;
        }
        value => panic!("无效的入口重放测试策略 {value:?}"),
    };
    configure_tastic(tactic);
    crate::config::RegionOptions { lazy_z3_scope: true, ..Default::default() }.configure();
    let ctx = Context::new(Config::new());
    let worker = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut parent = Solver::<B64>::new(&ctx);
    let selector = parent.declare_const(Ty::Bool, info);
    let tail = parent.declare_const(Ty::Bool, info);
    for _ in 0..64 {
        let premise = parent.declare_const(Ty::Bool, info);
        parent.assert(Var(premise));
    }
    let short = parent.arm_entry_checkpoint();
    let branch = |side| {
        let mut parent = Solver::from_checkpoint(&ctx, short.clone());
        parent.assert(if side { Var(selector) } else { Not(Box::new(Var(selector))) });
        for _ in 0..200 {
            let premise = parent.declare_const(Ty::Bool, info);
            parent.assert(Var(premise));
        }
        parent.arm_entry_checkpoint()
    };
    let left = branch(true);
    let right = branch(false);
    let mut parent = Solver::from_checkpoint(&ctx, right.clone());
    parent.assert(Var(tail));
    let extended = parent.arm_entry_checkpoint();
    let native = |solver: &Solver<B64>| unsafe {
        let scopes = Z3_solver_get_num_scopes(worker.z3_ctx, solver.z3_solver);
        let assertions = Z3_solver_get_assertions(worker.z3_ctx, solver.z3_solver);
        (scopes, Z3_ast_vector_size(worker.z3_ctx, assertions))
    };

    let mut replay = ArmReplay::new(&worker);
    let queries = z3_timeout::test_query_count();
    for point in [&left, &right, &extended] {
        let (solver, _) = replay.restore(point.clone());
        solver.with_deferred_region_queries(|solver| {
            let tx = solver.start_transaction_with_guard(Some(Var(tail)));
            assert!(solver.observe_path_assertions(std::iter::empty()).is_some());
            assert_eq!(native(solver), (0, 0), "只做延后推演的臂无需安装入口断言");
            solver.rollback_transaction(tx);
        });
        replay.finish();
    }
    assert_eq!(z3_timeout::test_query_count(), queries);

    let (solver, _) = replay.restore(left);
    assert_eq!(solver.transaction_assertions().len(), 0);
    assert_eq!(native(solver), (0, 265));
    assert_eq!(solver.check_sat(info), Sat);
    assert_eq!(z3_timeout::last_solver_query(), (solver.z3_solver as usize, 0));
    // 持有旧求解器的引用，排除分配器复用地址。
    let previous = solver.query_solver(&[], 0, false).unwrap();
    let translations = ARM_ENTRY_ASSERT_TRANSLATIONS.get();
    replay.finish();
    let (solver, _) = replay.restore(short);
    assert_ne!(solver.z3_solver, previous.z3_solver, "撤销已安装的入口断言时必须立即重建求解器");
    assert_eq!(native(solver), (0, 0));
    let rebuilt = solver.z3_solver;
    replay.finish();
    let (solver, _) = replay.restore(right);
    assert_eq!(solver.z3_solver, rebuilt);
    assert_eq!(native(solver), (0, 0));
    replay.finish();

    let (solver, _) = replay.restore(extended.clone());
    let dirty_atoms = solver.observe_path_assertions(std::iter::empty()).unwrap()["atoms"].clone();
    assert_eq!(solver.z3_solver, rebuilt);
    assert_eq!(ARM_ENTRY_ASSERT_TRANSLATIONS.get() - translations, 202, "重建应复用 64 条共享入口断言的 AST");
    assert_eq!(solver.transaction_assertions().len(), 0);
    assert_eq!(native(solver), (0, 266));
    assert_eq!(solver.check_sat(info), Sat);
    let clean_atoms = solver.observe_path_assertions(std::iter::empty()).unwrap()["atoms"].clone();
    assert_eq!(dirty_atoms, clean_atoms, "同步前后必须读到同一组入口断言");
    assert_eq!(solver.check_sat_with(&Var(selector), info), Unsat);
    assert_eq!(solver.check_sat_with(&Not(Box::new(Var(tail))), info), Unsat);
    replay.finish();

    let mut replay = ArmReplay::new(&worker);
    let (solver, _) = replay.restore(extended);
    let tx = solver.start_transaction_with_guard(Some(Var(selector)));
    assert_eq!(native(solver), (1, 267), "只有事务守卫进入原生事务作用域");
    assert_eq!(solver.transaction_assertions().len(), 0);
    assert_eq!(solver.check_sat(info), Unsat);
    solver.rollback_transaction(tx);
    assert_eq!(native(solver), (0, 266));
    assert_eq!(solver.check_sat(info), Sat);
    replay.finish();
}

#[test]
fn published_register_read_guards_roundtrip_after_their_definitions() {
    use crate::executor::path_cache::{LinkedSegment, NameEnvironment, PathValidator, TracePlan, TraceReader};
    use crate::ir::{SharedState, Symtab};

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let loc = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let mut symtab = Symtab::new();
    let register = symtab.intern("register");
    let shared = SharedState::<B64>::empty(symtab);
    let names = NameEnvironment::capture(&shared.symtab, &shared.type_info);
    let choice = solver.declare_const(Ty::Bool, loc);
    solver.start_transaction();
    let read = Event::ReadReg(register, vec![], Val::I64(7));
    for guard in [Var(choice), Not(Box::new(Var(choice)))] {
        solver.start_transaction_with_guard(Some(guard));
        let arm = solver.new_logical_arm(None);
        solver.with_logical_arm(arm, |solver| solver.add_region_register_read(read.clone(), 0));
        solver.commit_transaction();
    }
    let late = solver.define_const(Var(choice), loc);
    solver.start_transaction_with_guard(Some(Var(late)));
    let arm = solver.new_logical_arm(None);
    solver.with_logical_arm(arm, |solver| solver.add_region_register_read(read, 0));
    solver.commit_transaction();
    solver.commit_transaction();

    let mut plan = TracePlan::default();
    let point = plan.capture(&checkpoint(&mut solver));
    let segments: Vec<_> = plan.segments().collect();
    let mut validator = PathValidator::new(&names, &[], &[]);
    for segment in &segments {
        validator.segment(segment);
    }
    let json = serde_json::to_vec(&segments).unwrap();
    let bin = bincode::serialize(&segments).unwrap();
    let json_segments: Vec<LinkedSegment<B64>> = serde_json::from_slice(&json).unwrap();
    let bin_segments: Vec<LinkedSegment<B64>> = bincode::deserialize(&bin).unwrap();
    for decoded in [json_segments, bin_segments] {
        assert_eq!(decoded, segments);
        PathValidator::validate_read(&names, &[], &[], &decoded, &[]);
        let restored = TraceReader::from_linked(&decoded).restore(&point);
        let mut rebuilt = TracePlan::default();
        assert_eq!(rebuilt.capture(&restored), point);
        assert!(rebuilt.segments().eq(segments.iter().cloned()));
        let reads: Vec<_> = restored
            .trace()
            .as_ref()
            .unwrap()
            .events_with_guards_rev()
            .filter_map(|(event, guard)| matches!(event, Event::ReadReg(..)).then(|| guard.unwrap().clone()))
            .collect();
        assert_eq!(reads, [Var(late), Or(Box::new(Var(choice)), Box::new(Not(Box::new(Var(choice)))))]);
        let mut replay = Solver::from_checkpoint(&ctx, restored);
        assert_eq!(replay.check_sat(loc), SmtResult::Sat);
    }
}

#[test]
fn replayed_atomic_value_keeps_serial_abbreviation_decision() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let worker_ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut serial = Solver::<B64>::new(&ctx);
    let input = serial.declare_bitvector(64, info);
    let copy = serial.define_bitvector(ZeroExtend(0, Box::new(Var(input))), info);
    // 串行臂已消费过该值。片入口只传事件，重放的绑定尚未消费。
    assert_eq!(serial.translate_exp(&Var(copy)).z3_ast, serial.translate_exp(&Var(input)).z3_ast);
    let point = checkpoint(&mut serial);
    let mut worker = Solver::from_arm_checkpoint(&worker_ctx, point.clone());
    let mut replay = ArmReplay::new(&worker_ctx);
    let (cached, _) = replay.restore(point);
    for solver in [&mut serial, &mut worker, cached] {
        assert_eq!(solver.abbreviate_value(copy, info), None, "循环边不得为重放的同宽位向量另建私有声明");
        let local = solver.define_bitvector(ZeroExtend(0, Box::new(Var(input))), info);
        let expected_alias = Sym::from_u32(solver.next_join_symbol());
        assert_eq!(solver.abbreviate_value(local, info), Some(expected_alias), "片内定义的缩写使用下一个新符号");
    }
}

#[test]
fn transaction_definition_footprint_matches_events_without_rescanning() {
    use crate::executor::stats::memory_stats::EXP_STATS_CALLS;

    let check = |solver: &Solver<B64>| {
        let (mut definitions, mut definition_nodes, mut assertion_nodes) = (0, 0, 0);
        for event in solver.transaction_events.iter().map(Arc::as_ref) {
            match event {
                Event::Smt(DefineConst(_, exp), ..) => {
                    definitions += 1;
                    definition_nodes += exp.subexpressions().count();
                }
                Event::Smt(Assert(exp), ..) => assertion_nodes += exp.subexpressions().count(),
                _ => (),
            }
        }
        let before = EXP_STATS_CALLS.get();
        let footprint = solver.region_definition_footprint();
        assert_eq!(footprint["definition_events"], definitions);
        assert_eq!(footprint["definition_expression_nodes"], definition_nodes);
        assert_eq!(footprint["assertion_expression_nodes"], assertion_nodes);
        assert_eq!(EXP_STATS_CALLS.get(), before, "进度快照不得重新遍历表达式");
    };

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let input = solver.declare_const(Ty::Bool, info);
    let root = solver.start_transaction();
    let obsolete = solver.new_logical_arm(None);
    solver.with_logical_arm(obsolete, |solver| solver.cycle_count());
    let base = solver.define_const(Var(input), info);
    solver.assert(Var(base));
    check(&solver);

    let guard = Not(Box::new(Var(input)));
    let child = solver.start_transaction();
    solver.start_transaction_with_guard(Some(guard));
    let arm = solver.new_logical_arm(None);
    let imported = Sym::from_u32(20);
    let suffix = [
        Event::Smt(DefineConst(imported, Or(Box::new(Var(base)), Box::new(Bool(false)))), DefAttrs::default(), info),
        Event::Smt(Assert(Var(imported)), DefAttrs::default(), info),
    ]
    .map(|event| ArmSuffixEvent {
        event: Arc::new(event),
        guard: Some(EventGuard::new(Var(base))),
        register_read_occurrence: None,
        cycle: false,
    });
    solver.import_arm_suffix(arm, suffix);
    solver.abbreviate_guard(Var(input), info);
    solver.get_enum(Name::from_u32(100), 2);
    check(&solver);
    solver.commit_transaction();
    check(&solver);
    solver.rollback_transaction(child);
    check(&solver);

    solver.discard_logical_arm_effects(obsolete);
    solver.start_transaction_with_guard(Some(Var(input)));
    solver.assert(Not(Box::new(Var(base))));
    solver.commit_transaction();
    check(&solver);
    solver.rollback_transaction(root);
    check(&solver);

    solver.start_transaction();
    solver.define_const(Var(input), info);
    check(&solver);
    solver.commit_transaction();
    check(&solver);
}

#[test]
fn smt_savepoint_commit_rollback_combinations() {
    let ctx = Context::new(Config::new());
    for outer_commit in [false, true] {
        for inner_commit in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let outer = solver.start_transaction();
            let a = solver.declare_bitvector(8, SourceLoc::unknown());
            solver.add_event(Event::Cycle);
            let inner = solver.start_transaction();
            let b = solver.declare_bitvector(16, SourceLoc::unknown());
            solver.add_event(Event::Cycle);
            assert_eq!(solver.transaction_depth(), 2);
            if inner_commit {
                solver.commit_transaction();
            } else {
                solver.rollback_transaction(inner);
            }
            assert_eq!(solver.transaction_depth(), 1);
            assert!(solver.trace.head.is_empty());
            assert_eq!(solver.decls.contains_key(&b), inner_commit);
            assert_eq!(solver.is_sail_bitvector(b), inner_commit);
            if outer_commit {
                solver.commit_transaction();
            } else {
                solver.rollback_transaction(outer);
            }
            assert_eq!(solver.transaction_depth(), 0);
            assert_eq!(solver.decls.contains_key(&a), outer_commit);
            assert_eq!(solver.decls.contains_key(&b), outer_commit && inner_commit);
            assert_eq!(
                solver.trace.head.len(),
                if outer_commit {
                    if inner_commit {
                        4
                    } else {
                        2
                    }
                } else {
                    0
                }
            );
            assert!(solver.fresh().id > b.id, "回滚不能复用已经交给调用方的符号编号");
            let point = checkpoint(&mut solver);
            let replayed = Solver::from_checkpoint(&ctx, point);
            assert_eq!(replayed.is_sail_bitvector(a), outer_commit);
            assert_eq!(replayed.is_sail_bitvector(b), outer_commit && inner_commit);
        }
    }
}

#[test]
fn 根事务可导入重命名后的远端臂后缀() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let entry = solver.arm_entry_checkpoint();
    solver.start_transaction();
    let arm_a = solver.new_logical_arm(None);
    let arm_b = solver.new_logical_arm(None);
    solver.with_logical_arm(arm_a, |solver| {
        let local = solver.declare_bitvector(64, SourceLoc::unknown());
        solver.assert(Exp::Eq(Box::new(Exp::Var(local)), Box::new(Exp::Bits64(B64::from_u64(1)))));
    });

    let mut remote_solver = Solver::<B64>::from_checkpoint(&ctx, entry);
    remote_solver.start_transaction();
    let remote = remote_solver.declare_bitvector(64, SourceLoc::unknown());
    let remote_arm = remote_solver.new_logical_arm(None);
    remote_solver.with_logical_arm(remote_arm, |solver| {
        solver.assert(Exp::Eq(Box::new(Exp::Var(remote)), Box::new(Exp::Bits64(B64::from_u64(2)))));
    });
    let suffix = remote_solver.export_arm_suffix(remote_arm).unwrap();

    let imported = Sym::from_u32(20);
    let remap = SymRemap::from_pairs([(remote, imported)]);
    let mut mapped_guards = HashMap::new();
    let suffix = suffix
        .iter()
        .map(|item| ArmSuffixEvent {
            guard: item.guard.as_ref().map(|guard| guard.remap(&remap, &mut mapped_guards)),
            event: Arc::new(remap.event(&item.event)),
            register_read_occurrence: item.register_read_occurrence,
            cycle: item.cycle,
        })
        .collect::<Vec<_>>();

    solver.import_arm_suffix(arm_b, suffix);
    assert_eq!(solver.fresh(), Sym::from_u32(21), "导入后不得复用远端已定义的编号");
    assert!(matches!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat));
    solver.commit_transaction();
    assert!(solver.committed_transaction_events().iter().any(|(_, event)| event.defines() == Some(imported)));
}

#[test]
fn 远端臂导入保留寄存器读取投影序号() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut remote = Solver::<B64>::new(&ctx);
    remote.start_transaction();
    let remote_arm = remote.new_logical_arm(None);
    remote.with_logical_arm(remote_arm, |solver| {
        solver.add_region_register_read(Event::ReadReg(Name::from_u32(800), Vec::new(), Val::Bits(B64::zeros(64))), 7);
    });
    let suffix = remote.export_arm_suffix(remote_arm).unwrap();
    assert_eq!(suffix[0].register_read_occurrence, Some(7));

    let mut target = Solver::<B64>::new(&ctx);
    target.start_transaction();
    let target_arm = target.new_logical_arm(None);
    target.import_arm_suffix(target_arm, suffix);
    let imported = target.export_arm_suffix(target_arm).unwrap();
    assert_eq!(imported[0].register_read_occurrence, Some(7));
}

#[test]
fn nested_remote_suffix_is_relative_to_the_savepoint_and_rolls_back_with_the_parent() {
    configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let ctx = Context::new(Config::new());
    let mut receiver = Solver::<B64>::new(&ctx);
    let parent_guard = receiver.declare_const(Ty::Bool, loc);
    let child_guard = receiver.declare_const(Ty::Bool, loc);
    let value = receiver.declare_const(Ty::Bool, loc);
    let entry = receiver.arm_entry_checkpoint();
    let config = Config::new();
    let remote_ctx = Context::new(config);
    let mut remote = Solver::from_checkpoint(&remote_ctx, entry.clone());
    let root = remote.start_transaction();
    let parent = remote.new_logical_arm(None);
    let suffix = remote.with_logical_arm(parent, |remote| {
        remote.add_event(Event::Instr(Val::I64(10)));
        remote.cycle_count();
        let region = remote.start_transaction();
        let child = remote.new_logical_arm(Some(parent));
        remote.start_transaction_with_guard(Some(Var(child_guard)));
        remote.with_logical_arm(child, |remote| {
            remote.add_region_register_read(Event::ReadReg(Name::from_u32(40), vec![], Val::I64(4)), 7);
            remote.cycle_count();
            let alias = remote.define_const(Var(value), loc);
            remote.assert(Var(alias));
            remote.commit_transaction();
        });
        let suffix = remote.export_arm_suffix(child).unwrap();
        assert_eq!(suffix.len(), 4);
        assert!(suffix.iter().all(|item| item.guard.as_ref().unwrap().expression() == &Var(child_guard)));
        remote.rollback_transaction(region);
        suffix
    });
    remote.rollback_transaction(root);

    let imported = Sym::from_u32(20);
    let remote_symbol = suffix.iter().find_map(|item| item.event.defines()).unwrap();
    let remap = SymRemap::from_pairs([(remote_symbol, imported)]);
    let mut mapped_guards = HashMap::new();
    let suffix: Vec<_> = suffix
        .into_iter()
        .map(|item| ArmSuffixEvent {
            guard: item.guard.as_ref().map(|guard| guard.remap(&remap, &mut mapped_guards)),
            event: Arc::new(remap.event(&item.event)),
            ..item
        })
        .collect();
    let reject_value = Not(Box::new(Var(value)));
    let opposite_child = Not(Box::new(Var(child_guard)));
    for commit in [false, true] {
        let mut receiver = Solver::from_checkpoint(&ctx, entry.clone());
        let root = receiver.start_transaction_with_guard(Some(Var(parent_guard)));
        let parent = receiver.new_logical_arm(None);
        let child = receiver.new_logical_arm(Some(parent));
        let sibling = receiver.new_logical_arm(Some(parent));
        receiver.with_logical_arm(parent, |receiver| {
            receiver.cycle_count();
            receiver.add_event(Event::Instr(Val::I64(10)));
            receiver.start_transaction();
            receiver.import_arm_suffix(child, suffix.iter().cloned());
            assert_eq!(receiver.current_logical_arm(), Some(parent));
            assert!(receiver.decls.contains_key(&imported));
            let reject_in_child = And(Box::new(Var(child_guard)), Box::new(reject_value.clone()));
            assert_eq!(receiver.check_sat_with(&reject_in_child, loc), Unsat);
            assert_eq!(
                receiver.check_sat_with(&And(Box::new(opposite_child.clone()), Box::new(reject_value.clone())), loc),
                Sat
            );
            assert!(receiver.export_arm_suffix(sibling).is_none(), "兄弟臂不能导出远端臂的执行事件");
            let snapshot = receiver.with_logical_arm(sibling, |s| s.arm_error_snapshot(sibling).0);
            assert_eq!(snapshot.cycles, 1);
            assert!(snapshot.trace().as_ref().unwrap().events_rev().all(|event| !matches!(event, Event::ReadReg(..))));
            receiver.commit_transaction();
            assert_eq!(receiver.get_cycle_count(), 2);
            assert!(receiver.trace.head.is_empty(), "内层交付不能发布迹");
            assert!(receiver.committed_transaction_events().is_empty());
        });
        if commit {
            receiver.commit_transaction();
            assert_eq!(receiver.get_cycle_count(), 2);
            assert!(receiver.committed_transaction_events().iter().any(|(guard, event)| {
                matches!(event, Event::ReadReg(..))
                    && *guard == Some(And(Box::new(Var(parent_guard)), Box::new(Var(child_guard))))
            }));
        } else {
            receiver.rollback_transaction(root);
            assert_eq!(receiver.get_cycle_count(), 0);
            assert!(!receiver.decls.contains_key(&imported));
            assert!(receiver.transaction_events.is_empty());
        }
        let reject_in_parent_and_child =
            And(Box::new(And(Box::new(Var(parent_guard)), Box::new(Var(child_guard)))), Box::new(reject_value.clone()));
        assert_eq!(receiver.check_sat_with(&reject_in_parent_and_child, loc), if commit { Unsat } else { Sat });
        let reject_in_other_parent = And(
            Box::new(And(Box::new(Not(Box::new(Var(parent_guard)))), Box::new(Var(child_guard)))),
            Box::new(reject_value.clone()),
        );
        assert_eq!(receiver.check_sat_with(&reject_in_other_parent, loc), Sat);
    }
}

#[test]
fn nested_remote_obligations_and_input_facts_use_the_local_ancestor_guard() {
    configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let ctx = Context::new(Config::new());
    let remote_ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let parent = solver.declare_const(Ty::Bool, loc);
    let child = solver.declare_const(Ty::Bool, loc);
    let input_fact = solver.declare_const(Ty::Bool, loc);
    let root = solver.start_transaction();
    solver.with_deferred_region_queries(|solver| {
        let owner = solver.new_logical_arm(None);
        solver.start_transaction_with_guard(Some(Var(parent)));
        solver.with_logical_arm(owner, |solver| {
            let mut worker = Solver::from_checkpoint(&remote_ctx, solver.arm_entry_checkpoint());
            let remote_root = worker.start_transaction();
            let (mut suffix, obligations) = worker.with_deferred_region_queries(|worker| {
                let arm = worker.new_logical_arm(None);
                worker.start_transaction_with_guard(Some(Var(child)));
                worker.with_logical_arm(arm, |worker| {
                    worker.defer_assertion(Var(parent), loc);
                    worker.assert_region_input_fact(Var(input_fact));
                    worker.commit_transaction();
                });
                (worker.export_arm_suffix(arm).unwrap(), worker.take_arm_assertions())
            });
            worker.rollback_transaction(remote_root);
            let start = solver.next_join_symbol();
            solver.reserve_join_symbols(start, worker.next_join_symbol());
            let arm = solver.new_logical_arm(Some(owner));
            solver.import_arm_assertions(obligations, &mut suffix);
            solver.import_arm_suffix(arm, suffix);
            solver.commit_transaction();
        });
        assert_eq!(solver.check_deferred_assertions(loc), Some(Unsat), "远端义务只覆盖父臂的到达域");

        let sibling = And(Box::new(Not(Box::new(Var(parent)))), Box::new(Var(child)));
        solver.start_transaction_with_guard(Some(sibling));
        solver.defer_assertion(Var(input_fact), loc);
        solver.commit_transaction();
        assert_eq!(solver.check_deferred_assertions(loc), Some(Sat), "远端输入事实不能证明父臂外的义务");
    });
    solver.rollback_transaction(root);
}

#[test]
fn nested_region_groups_remain_owned_by_the_parent_until_publication() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let root = solver.start_transaction();
    solver.cycle_count();
    let parent = solver.new_logical_arm(None);
    let sibling = solver.new_logical_arm(None);
    solver.with_logical_arm(parent, |solver| {
        solver.start_transaction();
        let a = solver.new_logical_arm(Some(parent));
        let b = solver.new_logical_arm(Some(parent));
        solver.with_logical_arm(a, |s| s.cycle_count());
        solver.with_logical_arm(b, |s| s.add_event(Event::Instr(Val::I64(2))));
        assert!(solver.commit_region_groups(&[a, b], &crate::executor::stats::ExecutionStats::new(false)).is_none());
        assert_eq!(solver.transaction_depth(), 1);
        assert!(solver.trace.head.is_empty());
        assert_eq!(solver.with_logical_arm(a, |s| s.arm_error_snapshot(a).0).cycles, 2);
        let own = solver.with_logical_arm(b, |s| s.arm_error_snapshot(b).0);
        assert_eq!(own.cycles, 1);
        assert!(own.trace().as_ref().unwrap().events_rev().any(|event| matches!(event, Event::Instr(Val::I64(2)))));
    });
    let sibling = solver.with_logical_arm(sibling, |s| s.arm_error_snapshot(sibling).0);
    assert_eq!(sibling.cycles, 1);
    assert!(sibling.trace().as_ref().unwrap().events_rev().all(|event| !matches!(event, Event::Instr(_))));
    solver.rollback_transaction(root);
    assert!(solver.trace.head.is_empty());
    assert_eq!(solver.get_cycle_count(), 0);
}

#[test]
fn mark_entry_bitvector_between_group_commit_and_selection() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let entry = solver.declare_const(Ty::BitVec(8), SourceLoc::unknown());
    assert!(!solver.is_sail_bitvector(entry));

    solver.start_transaction();
    let arm = solver.new_logical_arm(None);
    solver.with_logical_arm(arm, |solver| solver.add_event(Event::Instr(Val::I64(7))));
    let mut groups = solver.commit_region_groups(&[arm], &crate::executor::stats::ExecutionStats::new(false)).unwrap();
    assert_eq!(groups.len(), 1);
    assert!(solver.trace.head.is_empty());

    solver.mark_bitvector(entry);
    assert!(solver.is_sail_bitvector(entry));
    assert!(matches!(solver.committed_transaction_events(), [(None, Event::Instr(Val::I64(7)))]));

    solver.select_region_group(groups.pop().unwrap());
    let replay = Solver::from_checkpoint(&ctx, solver.region_group_checkpoint());
    assert!(replay.is_sail_bitvector(entry));
    assert_eq!(replay.length(entry), Some(8));
}

#[test]
fn smt_savepoint_three_levels_publish_events_in_order() {
    let ctx = Context::new(Config::new());
    for middle_commit in [false, true] {
        for deepest_commit in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            solver.start_transaction();
            solver.trace_call(Name::from_u32(1));
            let middle = solver.start_transaction();
            solver.cycle_count();
            let deepest = solver.start_transaction();
            solver.trace_call(Name::from_u32(2));
            assert_eq!(solver.transaction_depth(), 3);
            if deepest_commit {
                solver.commit_transaction();
            } else {
                solver.rollback_transaction(deepest);
            }
            solver.trace_return(Name::from_u32(2));
            if middle_commit {
                solver.commit_transaction();
            } else {
                solver.rollback_transaction(middle);
            }
            solver.trace_return(Name::from_u32(1));
            assert!(solver.trace.head.is_empty());
            solver.commit_transaction();
            let mut expected: Vec<Event<B64>> = vec![Event::Function { name: Name::from_u32(1), call: true }];
            if middle_commit {
                expected.push(Event::Cycle);
                if deepest_commit {
                    expected.push(Event::Function { name: Name::from_u32(2), call: true });
                }
                expected.push(Event::Function { name: Name::from_u32(2), call: false });
            }
            expected.push(Event::Function { name: Name::from_u32(1), call: false });
            assert_eq!(format!("{:?}", solver.trace.head), format!("{:?}", expected));
            assert_eq!(solver.get_cycle_count(), if middle_commit { 1 } else { 0 });
        }
    }
}

#[test]
fn smt_savepoint_restores_overwritten_symbols_and_attributes() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let sym = solver.declare_bitvector(8, SourceLoc::unknown());
    let function = solver.fresh();
    solver.add(DeclareFun(function, vec![Ty::Bool], Ty::Bool));
    let plain = solver.declare_const(Ty::BitVec(8), SourceLoc::unknown());
    let ast = solver.decls[&sym].ast().z3_ast;
    let fd = solver.func_decls[&function].z3_func_decl;
    let tx = solver.start_transaction();
    solver.add(DeclareConst(sym, Ty::Bool));
    solver.add(DeclareFun(function, vec![], Ty::BitVec(8)));
    solver.set_def_attrs(DefAttrs::default().sail_bitvector());
    solver.add(DeclareConst(plain, Ty::BitVec(8)));
    assert!(solver.is_sail_bitvector(plain));
    solver.cycle_count();
    solver.rollback_transaction(tx);
    assert_eq!(solver.decls[&sym].ast().z3_ast, ast);
    assert_eq!(solver.func_decls[&function].z3_func_decl, fd);
    assert!(solver.is_sail_bitvector(sym));
    assert!(!solver.is_sail_bitvector(plain));
    assert_eq!(solver.def_attrs.attrs, 0);
    assert_eq!(solver.get_cycle_count(), 0);
}

#[test]
fn smt_savepoint_invalid_is_inherited_and_rollback_is_local() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let existing = solver.declare_const(Ty::BitVec(8), SourceLoc::unknown());
    let outer = solver.start_transaction();
    let inner = solver.start_transaction();
    // 修改当前层之外的定义属性仍不受支持；断言本身不再导致 invalid。
    solver.mark_bitvector(existing);
    assert!(solver.transaction_invalid());
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| solver.commit_transaction())).is_err());
    solver.rollback_transaction(inner);
    assert!(!solver.transaction_invalid());
    solver.mark_bitvector(existing);
    let inner = solver.start_transaction();
    assert!(solver.transaction_invalid(), "新层不能清除父层的拒绝状态");
    solver.rollback_transaction(inner);
    assert!(solver.transaction_invalid());
    solver.rollback_transaction(outer);
    assert!(!solver.transaction_invalid());
    assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);
}

#[test]
fn smt_savepoint_assert_after_inner_commit_is_buffered_in_parent() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let outer = solver.start_transaction();
    solver.start_transaction();
    let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    solver.commit_transaction();
    // 既有执行器在内层提交后补断言，仍属于父层并能随父层回滚。
    solver.assert(Var(sym));
    assert!(!solver.transaction_invalid());
    assert_eq!(solver.check_sat_with(&Var(sym), SourceLoc::unknown()), Sat);
    assert_eq!(solver.check_sat_with(&Not(Box::new(Var(sym))), SourceLoc::unknown()), Unsat);
    solver.rollback_transaction(outer);
    assert!(!solver.decls.contains_key(&sym));
}

#[test]
fn smt_savepoint_restores_model_and_check_state() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    assert_eq!(solver.check_sat_with(&Var(sym), SourceLoc::unknown()), Sat);
    let other = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let original = solver.stashed_model;
    let outer = solver.start_transaction();
    solver.with_transaction_condition(&Not(Box::new(Var(sym))), |solver| {
        assert!(!solver.has_stashed_model(), "臂内不能使用与臂条件矛盾的调用者模型");
        assert_eq!(solver.check_sat_with(&Var(other), SourceLoc::unknown()), Sat);
        let inner_model = solver.stashed_model;
        let inner = solver.start_transaction();
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(other))), SourceLoc::unknown()), Sat);
        assert_ne!(solver.stashed_model, inner_model);
        assert_eq!(solver.check_sat_with(&Bool(false), SourceLoc::unknown()), Unsat);
        assert!(!solver.last_check_sat);
        solver.rollback_transaction(inner);
        assert_eq!(solver.stashed_model, inner_model);
        assert!(solver.last_check_sat);
        let mut model = solver.take_stashed_model().unwrap();
        assert_eq!(model.get_var(other).unwrap().unwrap_exp(), Bool(true));
    });
    // 只读臂退出时恢复调用者的见证和查询状态。
    assert_eq!(solver.stashed_model, original);
    assert!(solver.last_check_sat);
    solver.rollback_transaction(outer);
    assert_eq!(solver.stashed_model, original);
    assert!(solver.last_check_sat);
    {
        let mut model = solver.take_stashed_model().unwrap();
        assert_eq!(model.get_var(sym).unwrap().unwrap_exp(), Bool(true));
    }
    solver.assert(Bool(true));
    let tx = solver.start_transaction();
    assert_eq!(solver.asserts_since_check, 1);
    solver.check_sat(SourceLoc::unknown());
    solver.rollback_transaction(tx);
    assert_eq!(solver.asserts_since_check, 1);
    assert!(!solver.has_stashed_model());
}

#[test]
fn smt_savepoint_condition_scopes_are_balanced_even_on_unwind() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let scopes = || unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) };
    let baseline = scopes();
    let outer = solver.start_transaction();
    solver.with_transaction_condition(&Var(flag), |solver| {
        let inner = solver.start_transaction();
        solver.with_transaction_condition(&Not(Box::new(Var(flag))), |solver| {
            assert_eq!(solver.check_sat(SourceLoc::unknown()), Unsat);
        });
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);
        solver.rollback_transaction(inner);
    });
    let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        solver.with_transaction_condition(&Bool(false), |solver| {
            assert_eq!(solver.check_sat(SourceLoc::unknown()), Unsat);
            panic!("测试臂提前退出");
        });
    }));
    assert!(panic.is_err());
    assert_eq!(unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) }, baseline);
    assert_eq!(solver.check_sat_with(&Not(Box::new(Var(flag))), SourceLoc::unknown()), Sat);
    solver.rollback_transaction(outer);
}

#[test]
fn smt_savepoint_register_reads_support_outer_precommit_and_legacy_postcommit() {
    let ctx = Context::new(Config::new());
    for before_commit in [false, true] {
        let mut solver = Solver::<B64>::new(&ctx);
        let tx = solver.start_transaction();
        let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.define_const(Not(Box::new(Var(sym))), SourceLoc::unknown());
        if !before_commit {
            solver.commit_transaction();
        }
        solver.add_event(Event::ReadReg(Name::from_u32(0), vec![], Val::Symbolic(sym)));
        solver.order_transaction_register_reads(tx);
        if before_commit {
            assert!(solver.trace.head.is_empty());
            solver.commit_transaction();
        }
        assert!(matches!(solver.trace.head[1], Event::ReadReg(..)));
        assert!(matches!(solver.trace.head[2], Event::Smt(DefineConst(..), ..)));
    }
}

#[test]
fn smt_savepoint_nested_register_read_ordering_has_no_effect() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    solver.start_transaction();
    let inner = solver.start_transaction();
    solver.add_event(Event::Cycle);
    solver.order_transaction_register_reads(inner);
    assert_eq!(solver.transaction_depth(), 2);
    solver.commit_transaction();
    solver.order_transaction_register_reads(inner);
    assert_eq!(solver.transaction_depth(), 1);
    solver.commit_transaction();
    assert_eq!(solver.transaction_depth(), 0);
    assert!(matches!(solver.trace.head.as_slice(), [Event::Cycle]));
}

#[test]
fn smt_savepoint_enum_registration_survives_nested_rollback_for_replay() {
    let ctx = Context::new(Config::new());
    for inner_commit in [false, true] {
        for outer_commit in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let outer = solver.start_transaction();
            let inner = solver.start_transaction();
            let enumeration = solver.get_enum(Name::from_u32(5), 2);
            if inner_commit {
                solver.commit_transaction();
            } else {
                solver.rollback_transaction(inner);
            }
            assert!(solver.trace.head.is_empty(), "全局枚举定义也必须等外层结束才发布");
            let speculative = solver.declare_const(Ty::Enum(enumeration), SourceLoc::unknown());
            if outer_commit {
                solver.commit_transaction();
            } else {
                solver.rollback_transaction(outer);
            }
            assert_eq!(solver.decls.contains_key(&speculative), outer_commit);
            assert_eq!(solver.trace.head.iter().filter(|e| matches!(e, Event::Smt(DefineEnum(..), ..))).count(), 1);
            let sym = solver.declare_const(Ty::Enum(enumeration), SourceLoc::unknown());
            solver.assert_eq(Var(sym), Enum(enumeration.first_member()));
            let mut replayed = Solver::from_checkpoint(&ctx, checkpoint(&mut solver));
            assert_eq!(replayed.check_sat(SourceLoc::unknown()), Sat);
        }
    }
}

#[test]
fn smt_savepoint_rejects_out_of_order_rollback() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let outer = solver.start_transaction();
    solver.start_transaction();
    solver.add_event(Event::Cycle);
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| solver.rollback_transaction(outer))).is_err());
    assert_eq!(solver.transaction_depth(), 2);
    solver.commit_transaction();
    solver.commit_transaction();
    assert!(matches!(solver.trace.head.as_slice(), [Event::Cycle]));
}

#[cfg(feature = "smtperf")]
#[test]
fn smt_savepoint_restores_performance_graph_and_attributed_time() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let nodes = solver.performance_info.var_nodes.clone();
    let times = solver.performance_info.time_per_location.clone();
    let start = solver.performance_info.start;
    let stats = path_smt_stats();
    let outer = solver.start_transaction();
    solver.start_transaction();
    solver.define_const(Not(Box::new(Var(sym))), SourceLoc::unknown());
    assert_eq!(solver.check_sat_with(&Var(sym), SourceLoc::unknown()), Sat);
    solver.commit_transaction();
    solver.rollback_transaction(outer);
    assert_eq!(solver.performance_info.var_nodes, nodes);
    assert_eq!(solver.performance_info.vars.edge_count(), 0);
    assert_eq!(solver.performance_info.time_per_location, times);
    assert_eq!(solver.performance_info.start, start);
    assert_eq!(path_smt_stats(), stats);
}

#[test]
fn smt_savepoint_legacy_merge_replaces_speculative_register_events() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let reg = Name::from_u32(10);
    let tx = solver.start_transaction();
    solver.trace_call(Name::from_u32(11));
    solver.add_event(Event::ReadReg(reg, vec![], Val::I64(1)));
    solver.add_event(Event::WriteReg(reg, vec![], Val::I64(2)));
    solver.add_event(Event::ReadReg(reg, vec![], Val::I64(1)));
    solver.add_event(Event::Cycle);
    solver.commit_transaction();
    assert_eq!(solver.trace.head.len(), 5, "提交出口保留每一个缓冲事件");
    // 旧执行器在提交后补发两臂合并的读取，整理后再补发合并写入。
    solver.add_event(Event::ReadReg(reg, vec![], Val::I64(1)));
    solver.order_transaction_register_reads(tx);
    solver.add_event(Event::WriteReg(reg, vec![], Val::I64(3)));
    assert_eq!(solver.trace.head.iter().filter(|e| matches!(e, Event::ReadReg(..))).count(), 1);
    assert_eq!(solver.trace.head.iter().filter(|e| matches!(e, Event::WriteReg(..))).count(), 1);
    assert!(matches!(solver.trace.head[0], Event::Function { .. }));
    assert!(matches!(solver.trace.head[1], Event::Cycle));
}

#[test]
fn smt_savepoint_precommit_order_preserves_non_smt_barriers() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let tx = solver.start_transaction();
    let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    solver.add_event(Event::WriteReg(Name::from_u32(0), vec![], Val::Bool(false)));
    solver.define_const(Not(Box::new(Var(sym))), SourceLoc::unknown());
    solver.add_event(Event::ReadReg(Name::from_u32(0), vec![], Val::Symbolic(sym)));
    solver.order_transaction_register_reads(tx);
    solver.commit_transaction();
    assert!(matches!(solver.trace.head[1], Event::WriteReg(..)));
    assert!(matches!(solver.trace.head[2], Event::ReadReg(..)));
    assert!(matches!(solver.trace.head[3], Event::Smt(DefineConst(..), ..)));
}

#[test]
fn smt_savepoint_legacy_merge_retains_repeated_merged_reads() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let tx = solver.start_transaction();
    let reg = Name::from_u32(0);
    solver.add_event(Event::ReadReg(reg, vec![], Val::I64(1)));
    solver.commit_transaction();
    solver.add_event(Event::ReadReg(reg, vec![], Val::I64(1)));
    solver.add_event(Event::ReadReg(reg, vec![], Val::I64(1)));
    solver.order_transaction_register_reads(tx);
    assert_eq!(solver.trace.head.len(), 2);
    assert!(solver.trace.head.iter().all(|event| matches!(event, Event::ReadReg(..))));
}

#[test]
fn smt_savepoint_unwind_rolls_back_unfinished_inner_savepoint() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let outer = solver.start_transaction();
    let scopes = unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) };
    let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        solver.with_transaction_condition(&Bool(false), |solver| {
            solver.start_transaction();
            solver.cycle_count();
            solver.check_sat(SourceLoc::unknown());
            panic!("内层保存点尚未结束");
        });
    }));
    assert!(panic.is_err());
    assert_eq!(solver.transaction_depth(), 1);
    assert_eq!(solver.get_cycle_count(), 0);
    assert_eq!(unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) }, scopes);
    assert!(!solver.has_stashed_model());
    solver.rollback_transaction(outer);
}

#[test]
fn smt_savepoint_checkpoint_invalidates_legacy_order_token_without_mutation() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let tx = solver.start_transaction();
    solver.add_event(Event::ReadReg(Name::from_u32(0), vec![], Val::I64(1)));
    solver.commit_transaction();
    checkpoint(&mut solver);
    solver.add_event(Event::ReadReg(Name::from_u32(1), vec![], Val::I64(2)));
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| solver.order_transaction_register_reads(tx))).is_err()
    );
    assert!(matches!(solver.trace.head.as_slice(), [Event::ReadReg(reg, ..)] if *reg == Name::from_u32(1)));
}

#[test]
fn smt_savepoint_legacy_token_remains_send_and_sync() {
    fn require_send_and_sync<T: Send + Sync>() {}
    require_send_and_sync::<SolverTransaction>();
}

#[test]
fn smt_rollback_direct_model_single_and_nested() {
    for nested in [false, true] {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        assert_eq!(solver.check_sat_with(&Var(sym), SourceLoc::unknown()), Sat);
        let outer = solver.start_transaction();
        if nested {
            assert_eq!(solver.check_sat_with(&Not(Box::new(Var(sym))), SourceLoc::unknown()), Sat);
            let inner = solver.start_transaction();
            assert_eq!(solver.check_sat_with(&Bool(false), SourceLoc::unknown()), Unsat);
            solver.rollback_transaction(inner);
            assert_eq!(Model::new(&solver).get_var(sym).unwrap().unwrap_exp(), Bool(false));
        }
        assert_eq!(solver.check_sat_with(&Bool(false), SourceLoc::unknown()), Unsat);
        solver.rollback_transaction(outer);
        assert_eq!(Model::new(&solver).get_var(sym).unwrap().unwrap_exp(), Bool(true));
    }
}

#[test]
fn region_util_savepoints_above_sixty_four_rollback_and_commit() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let flag = solver.declare_const(smtlib::Ty::Bool, info);
    let outer = solver.start_transaction();
    for depth in 1..96 {
        assert_eq!(solver.transaction_depth(), depth);
        solver.start_transaction();
    }
    solver.assert(Var(flag));
    while solver.transaction_depth() > 1 {
        solver.commit_transaction();
    }
    assert_eq!(solver.check_sat_with(&Not(Box::new(Var(flag))), info), Unsat);
    solver.rollback_transaction(outer);
    assert_eq!(solver.transaction_depth(), 0);
    assert_eq!(solver.check_sat_with(&Not(Box::new(Var(flag))), info), Sat);
}

// 条件查询使用真实 Z3，同时检查发布后的检查点重放，避免仅验证日志形状。
fn guarded_query(solver: &mut Solver<B64>, g1: Sym, g2: Sym, c: Sym) {
    let all = And(Box::new(Var(g1)), Box::new(Var(g2)));
    assert_eq!(solver.check_sat_with(&And(Box::new(all.clone()), Box::new(Var(c))), SourceLoc::unknown()), Sat);
    assert_eq!(
        solver.check_sat_with(&And(Box::new(all), Box::new(Not(Box::new(Var(c))))), SourceLoc::unknown()),
        Unsat
    );
    for condition in [Not(Box::new(Var(g1))), Not(Box::new(Var(g2)))] {
        assert_eq!(
            solver.check_sat_with(&And(Box::new(condition), Box::new(Not(Box::new(Var(c))))), SourceLoc::unknown()),
            Sat
        );
    }
}

#[test]
fn smt_guarded_nested_assertions_and_event_annotations() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let g1 = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let g2 = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let c = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let scopes = unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) };
    solver.start_transaction_with_guard(Some(Var(g1)));
    solver.start_transaction_with_guard(Some(Var(g2)));
    solver.assert(Var(c));
    solver.add_event(Event::ReadReg(Name::from_u32(8), vec![], Val::Symbolic(c)));
    assert!(!solver.transaction_invalid());
    assert_eq!(solver.check_sat_with(&Not(Box::new(Var(c))), SourceLoc::unknown()), Unsat);
    assert_eq!(solver.check_sat_deadline(SourceLoc::unknown(), Duration::from_secs(10)), Sat);
    solver.commit_transaction();
    assert_eq!(solver.check_sat_with(&Not(Box::new(Var(g2))), SourceLoc::unknown()), Sat);
    assert_eq!(solver.trace.head.len(), 3);
    solver.commit_transaction();
    assert_eq!(unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) }, scopes);
    guarded_query(&mut solver, g1, g2, c);
    let expected =
        Or(Box::new(Not(Box::new(Var(g1)))), Box::new(Or(Box::new(Not(Box::new(Var(g2)))), Box::new(Var(c)))));
    assert!(matches!(&solver.trace.head[3], Event::Smt(Assert(exp), ..) if *exp == expected));
    let events = solver.committed_transaction_events();
    assert!(matches!(&events[1], (Some(And(a, b)), Event::ReadReg(..)) if **a == Var(g1) && **b == Var(g2)));
    let mut replayed = Solver::from_checkpoint(&ctx, checkpoint(&mut solver));
    guarded_query(&mut replayed, g1, g2, c);
}

#[test]
fn smt_guarded_assertions_commit_rollback_combinations() {
    let ctx = Context::new(Config::new());
    for outer_commit in [false, true] {
        for inner_commit in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let g = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            let c = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            let outer = solver.start_transaction_with_guard(Some(Var(g)));
            let inner = solver.start_transaction_with_guard(None);
            solver.assert(Var(c));
            if inner_commit {
                solver.commit_transaction();
            } else {
                solver.rollback_transaction(inner);
            }
            if outer_commit {
                solver.commit_transaction();
            } else {
                solver.rollback_transaction(outer);
            }
            let contrary = And(Box::new(Var(g)), Box::new(Not(Box::new(Var(c)))));
            let expected = if inner_commit && outer_commit { Unsat } else { Sat };
            assert_eq!(solver.check_sat_with(&contrary, SourceLoc::unknown()), expected);
            assert_eq!(solver.check_sat_with(&Not(Box::new(Var(c))), SourceLoc::unknown()), Sat);
            let mut replayed = Solver::from_checkpoint(&ctx, checkpoint(&mut solver));
            assert_eq!(replayed.check_sat_with(&contrary, SourceLoc::unknown()), expected);
        }
    }
}

#[test]
fn smt_guarded_dead_arm_discards_buffer_and_restores_state() {
    let ctx = Context::new(Config::new());
    for nested in [false, true] {
        let mut solver = Solver::<B64>::new(&ctx);
        let g = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        if nested {
            solver.start_transaction();
        }
        solver.start_transaction_with_guard(Some(Var(g)));
        let discarded = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.cycle_count();
        solver.assert(Bool(false));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Unsat);
        assert_eq!(solver.check_sat_deadline(SourceLoc::unknown(), Duration::from_secs(10)), Unsat);
        solver.commit_dead_transaction();
        assert!(!solver.decls.contains_key(&discarded));
        assert_eq!(solver.get_cycle_count(), 0);
        assert_eq!(solver.check_sat_with(&Var(g), SourceLoc::unknown()), Unsat);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(g))), SourceLoc::unknown()), Sat);
        if nested {
            assert_eq!(solver.trace.head.len(), 1);
            solver.commit_transaction();
        }
        assert!(solver.committed_transaction_events().iter().all(|(_, event)| !matches!(event, Event::Cycle)));
        assert_eq!(solver.trace.head.len(), 2);
        let mut replayed = Solver::from_checkpoint(&ctx, checkpoint(&mut solver));
        assert_eq!(replayed.check_sat_with(&Var(g), SourceLoc::unknown()), Unsat);
    }
}

#[test]
fn smt_guarded_fresh_product_remains_evaluable_in_merged_value() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let g = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    solver.assert_eq(Var(x), smtlib::bits64(3, 8));
    solver.start_transaction_with_guard(Some(Var(g)));
    let v = solver.declare_bitvector(8, SourceLoc::unknown());
    solver.assert_eq(Var(v), Bvmul(Box::new(Var(x)), Box::new(Var(x))));
    assert!(!solver.transaction_invalid());
    solver.commit_transaction();
    let merged =
        solver.define_bitvector(Ite(Box::new(Var(g)), Box::new(Var(v)), Box::new(Var(x))), SourceLoc::unknown());
    for replay in [false, true] {
        if replay {
            solver = Solver::from_checkpoint(&ctx, checkpoint(&mut solver));
        }
        for (condition, value) in [(Var(g), 9), (Not(Box::new(Var(g))), 3)] {
            assert_eq!(solver.check_sat_with(&condition, SourceLoc::unknown()), Sat);
            let actual = solver.take_stashed_model().unwrap().get_var(merged).unwrap().unwrap_exp();
            assert_eq!(actual, smtlib::bits64::<Sym>(value, 8));
        }
    }
}

#[test]
fn smt_guarded_legacy_condition_scopes_replay_assertions_under_each_arm() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let g = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let c = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    solver.start_transaction();
    for (condition, value) in [(Var(g), true), (Not(Box::new(Var(g))), false)] {
        solver.with_transaction_condition(&condition, |solver| {
            solver.assert_eq(Var(c), Bool(value));
            assert!(!solver.transaction_invalid());
        });
    }
    solver.commit_transaction();
    assert_eq!(solver.check_sat_with(&Neq(Box::new(Var(c)), Box::new(Var(g))), SourceLoc::unknown()), Unsat);
}

#[test]
fn smt_guarded_read_order_is_deferred_until_outer_publication() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let g = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let outer = solver.start_transaction();
    let inner = solver.start_transaction_with_guard(Some(Var(g)));
    let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    solver.define_const(Not(Box::new(Var(sym))), SourceLoc::unknown());
    solver.add_event(Event::ReadReg(Name::from_u32(0), vec![], Val::Symbolic(sym)));
    solver.order_transaction_register_reads(inner);
    assert!(matches!(solver.transaction_events[1].as_ref(), Event::Smt(DefineConst(..), ..)));
    solver.commit_transaction();
    solver.order_transaction_register_reads(inner);
    solver.order_transaction_register_reads(outer);
    assert!(matches!(solver.transaction_events[1].as_ref(), Event::Smt(DefineConst(..), ..)));
    solver.commit_transaction();
    assert!(matches!(solver.trace.head[2], Event::ReadReg(..)));
    let events = solver.committed_transaction_events();
    assert!(matches!(&events[1], (Some(condition), Event::ReadReg(..)) if *condition == Var(g)));
}

#[test]
fn smt_guarded_query_snapshot_includes_buffer_and_active_conditions() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let g = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    solver.start_transaction_with_guard(Some(Var(g)));
    let c = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    solver.with_transaction_condition(&Var(c), |solver| {
        let v = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.assert(Var(v));
        let mut replayed = Solver::from_checkpoint(&ctx, solver.checkpoint_snapshot());
        for sym in [g, c, v] {
            assert_eq!(replayed.check_sat_with(&Not(Box::new(Var(sym))), SourceLoc::unknown()), Unsat);
        }
    });
    solver.commit_transaction();
}

#[test]
fn smt_guarded_dead_arm_is_conditional_on_parent_and_can_be_rolled_back() {
    let ctx = Context::new(Config::new());
    for commit in [false, true] {
        let mut solver = Solver::<B64>::new(&ctx);
        let outer_guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let inner_guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let outer = solver.start_transaction_with_guard(Some(Var(outer_guard)));
        solver.start_transaction_with_guard(Some(Var(inner_guard)));
        // 也覆盖调用方判死而非当前查询返回 Unsat 的入口。
        solver.commit_dead_transaction();
        if commit {
            solver.commit_transaction();
        } else {
            solver.rollback_transaction(outer);
        }
        assert_eq!(
            solver.check_sat_with(&And(Box::new(Var(outer_guard)), Box::new(Var(inner_guard))), SourceLoc::unknown()),
            if commit { Unsat } else { Sat }
        );
        assert_eq!(
            solver.check_sat_with(
                &And(Box::new(Not(Box::new(Var(outer_guard)))), Box::new(Var(inner_guard))),
                SourceLoc::unknown()
            ),
            Sat
        );
    }
}

#[test]
fn smt_guarded_supported_assert_and_definitions_do_not_invalidate() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let tx = solver.start_transaction();
    let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let alias = solver.define_const(Not(Box::new(Var(flag))), SourceLoc::unknown());
    let fun = solver.fresh();
    solver.add(DeclareFun(fun, vec![Ty::Bool], Ty::Bool));
    solver.add_event(Event::Smt(Assert(Var(alias)), DefAttrs::default(), SourceLoc::unknown()));
    assert!(!solver.transaction_invalid());
    assert_eq!(solver.check_sat_with(&Var(flag), SourceLoc::unknown()), Unsat);
    solver.rollback_transaction(tx);
    assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);
}

#[test]
fn smt_guarded_unconditional_commit_preserves_cached_model_without_new_constraints() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    assert_eq!(solver.check_sat_with(&Var(flag), SourceLoc::unknown()), Sat);
    let original = solver.stashed_model;
    solver.start_transaction();
    solver.commit_transaction();
    assert_eq!(solver.stashed_model, original);
    assert!(solver.last_check_sat);
}

#[test]
fn smt_guarded_commit_preserves_assertion_check_accounting() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    solver.assert(Bool(true));
    solver.start_transaction();
    assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);
    solver.commit_transaction();
    assert_eq!(solver.asserts_since_check(), 0, "空提交不能恢复已经查询过的旧断言计数");
    solver.start_transaction();
    solver.assert(Bool(true));
    solver.commit_transaction();
    assert_eq!(solver.asserts_since_check(), 1, "重放同一断言不能重复计数");
}

#[test]
fn smt_guarded_read_order_respects_guard_symbol_definition() {
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let value = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let outer = solver.start_transaction();
    let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    solver.start_transaction_with_guard(Some(Var(guard)));
    solver.add_event(Event::ReadReg(Name::from_u32(0), vec![], Val::Symbolic(value)));
    solver.commit_transaction();
    solver.order_transaction_register_reads(outer);
    solver.commit_transaction();
    assert!(matches!(&solver.trace.head[1], Event::Smt(DeclareConst(sym, ..), ..) if *sym == guard));
    assert!(matches!(&solver.trace.head[2], Event::ReadReg(..)));
}

#[test]
fn probe_transaction_snapshot_counts_guarded_assertions_without_solver_work() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let guard = solver.declare_const(smtlib::Ty::Bool, info);
    let value = solver.declare_const(smtlib::Ty::Bool, info);
    let outer = solver.start_transaction();
    solver.start_transaction_with_guard(Some(Var(guard)));
    solver.assert(Var(value));
    let queries = test_query_count();
    let before = solver.probe_transaction_snapshot();
    assert_eq!(before["savepoint_count"], 2);
    assert_eq!(before["buffered_assertion_count"], 1);
    assert_eq!(before["prefix_assertions"][0]["nodes"], 1);
    solver.commit_transaction();
    let after = solver.probe_transaction_snapshot();
    assert_eq!(after["savepoint_count"], 1);
    assert_eq!(after["buffered_assertion_count"], 1);
    assert_eq!(after["prefix_assertions"][0]["nodes"], 4);
    assert_eq!(test_query_count(), queries, "诊断不得调用求解器");
    assert_eq!(solver.transaction_depth(), 1, "诊断不得创建或丢弃保存点");
    solver.rollback_transaction(outer);
}

#[test]
fn logical_arm_interleaved_death_keeps_sibling_effects_and_frozen_obligations() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let a_reg = Name::from_u32(1);
    let b_reg = Name::from_u32(2);
    let child_reg = Name::from_u32(3);
    for commit in [false, true] {
        let mut solver = Solver::<B64>::new(&ctx);
        let guard = solver.declare_const(Ty::Bool, info);
        let root = solver.start_transaction();
        solver.with_deferred_region_queries(|solver| {
            let a = solver.new_logical_arm(None);
            let b = solver.new_logical_arm(None);
            let a_child = solver.new_logical_arm(Some(a));
            solver.with_logical_arm(a, |solver| {
                solver.with_transaction_condition(&Var(guard), |solver| {
                    solver.cycle_count();
                    solver.add_event(Event::WriteReg(a_reg, vec![], Val::Bool(true)));
                    let required = solver.declare_const(Ty::Bool, info);
                    solver.defer_assertion(Var(required), info);
                });
            });
            solver.with_logical_arm(b, |solver| {
                solver.with_transaction_condition(&Not(Box::new(Var(guard))), |solver| {
                    solver.cycle_count();
                    solver.add_event(Event::ReadReg(b_reg, vec![], Val::Bool(false)));
                    // 原样发布 Cycle 事件不能被当成一次周期计数。
                    solver.add_event(Event::Cycle);
                });
            });
            solver.with_logical_arm(a_child, |solver| {
                solver.with_transaction_condition(&Var(guard), |solver| {
                    solver.cycle_count();
                    solver.add_event(Event::WriteReg(child_reg, vec![], Val::Bool(true)));
                });
            });
            solver.discard_logical_arm_effects(a);
            solver.assert_region_exit(Not(Box::new(Var(guard))));
            assert_eq!(solver.get_cycle_count(), 1);
            assert_eq!(solver.check_deferred_assertions(info), Some(Sat), "后序死亡不能掩盖前序义务");
        });
        if commit {
            solver.commit_transaction();
            let events = solver.committed_transaction_events();
            assert_eq!(events.iter().filter(|(_, e)| matches!(e, Event::Cycle)).count(), 2);
            assert!(events.iter().any(|(g, e)| matches!(e, Event::ReadReg(r, ..) if *r==b_reg)
                && g.as_ref() == Some(&Not(Box::new(Var(guard))))));
            assert!(!events.iter().any(|(_, e)| matches!(e, Event::WriteReg(..))));
            let point = checkpoint(&mut solver);
            assert_eq!(Solver::from_checkpoint(&ctx, point).check_sat_with(&Var(guard), info), Unsat);
        } else {
            solver.rollback_transaction(root);
            assert_eq!(solver.get_cycle_count(), 0);
            assert_eq!(solver.check_sat_with(&Var(guard), info), Sat);
        }
    }
}

#[test]
fn smt_savepoint_snapshots_only_declaration_changes_and_restores_nested_rebindings() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    for _ in 0..256 {
        solver.declare_bitvector(8, info);
    }
    let value = solver.define_const(Bits64(B64::new(1, 8)), info);
    let function = solver.fresh();
    solver.add(DeclareFun(function, vec![Ty::Bool], Ty::Bool));
    let original_function = solver.func_decls[&function].z3_func_decl;

    let outer = solver.start_transaction();
    assert_eq!(solver.probe_transaction_snapshot()["saved_decl_entries"], 0, "空保存点不应复制既有声明表");

    solver.add(DefineConst(value, Bits64(B64::new(2, 8))));
    let inner = solver.start_transaction();
    solver.add(DefineConst(value, Bits64(B64::new(3, 8))));
    solver.rollback_transaction(inner);
    assert_eq!(solver.structural_i128(value), Some(2));

    solver.start_transaction();
    solver.add(DefineConst(value, Bits64(B64::new(4, 8))));
    solver.add(DeclareFun(function, vec![Ty::Bool], Ty::BitVec(8)));
    solver.mark_bitvector(value);
    let added = solver.declare_bitvector(16, info);
    solver.commit_transaction();
    assert_eq!(solver.structural_i128(value), Some(4));
    assert!(solver.is_sail_bitvector(value));
    assert_ne!(solver.func_decls[&function].z3_func_decl, original_function);

    solver.rollback_transaction(outer);
    assert_eq!(solver.structural_i128(value), Some(1));
    assert_eq!(solver.func_decls[&function].z3_func_decl, original_function);
    assert!(!solver.is_sail_bitvector(value));
    assert!(!solver.decls.contains_key(&added));
    assert!(!solver.is_sail_bitvector(added));
}

#[test]
fn sparse_constant_bindings_restore_through_nested_savepoints() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let [zero, high, sibling, other] = [0, u32::MAX, u32::MAX - 1, 4096].map(Sym::from_u32);
    let bind = |solver: &mut Solver<B64>, sym, value| {
        solver.bind_constant(sym, ConstBinding::new(Ast::mk_bv_u64(solver.ctx, 8, value), false, false));
    };
    let values = |solver: &mut Solver<B64>| {
        [zero, high, sibling, other]
            .map(|sym| solver.decls.contains_key(&sym).then(|| solver.structural_i128(sym).unwrap()))
    };

    bind(&mut solver, zero, 3);
    let outer = solver.start_transaction();
    bind(&mut solver, high, 9);
    bind(&mut solver, zero, 5);
    let inner = solver.start_transaction();
    bind(&mut solver, sibling, 13);
    let sibling_identity = Rc::downgrade(&solver.decls[&sibling].identity());
    bind(&mut solver, high, 7);
    bind(&mut solver, other, 11);
    bind(&mut solver, sibling, 15);
    bind(&mut solver, zero, 17);
    assert_eq!(values(&mut solver), [Some(17), Some(7), Some(15), Some(11)]);
    assert_eq!(solver.decls.len(), 4);
    assert_eq!(solver.decls.page_allocations(), (1, 2, 7));

    solver.rollback_transaction(inner);
    assert_eq!(values(&mut solver), [Some(5), Some(9), None, None]);
    assert_eq!(sibling_identity.strong_count(), 0);
    assert_eq!(solver.decls.len(), 2);
    assert_eq!(solver.decls.page_allocations(), (1, 1, 4));

    solver.rollback_transaction(outer);
    assert_eq!(values(&mut solver), [Some(3), None, None, None]);
    assert_eq!(solver.decls.len(), 1);
    assert_eq!(solver.decls.page_allocations(), (1, 0, 0));
}

#[test]
fn sparse_constant_pages_are_reclaimed_after_each_rollback() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let bind = |solver: &mut Solver<B64>, id| {
        solver.bind_constant(Sym::from_u32(id), ConstBinding::new(Ast::mk_bv_u64(solver.ctx, 8, 1), false, false));
    };

    let inline = solver.start_transaction();
    for page in 0..8 {
        bind(&mut solver, page << 8);
    }
    solver.rollback_transaction(inline);
    assert_eq!(solver.decls.len(), 0);
    assert_eq!(solver.decls.page_allocations(), (8, 0, 0));

    for id in [2048, 1 << 14, 1 << 20, 1 << 26, u32::MAX - 255] {
        let outer = solver.start_transaction();
        bind(&mut solver, id);
        assert_eq!(solver.decls.page_allocations(), (8, 1, 4));

        let inner = solver.start_transaction();
        bind(&mut solver, id + 1);
        bind(&mut solver, id ^ 256);
        assert_eq!(solver.decls.page_allocations(), (8, 2, 4));
        solver.rollback_transaction(inner);
        assert_eq!(solver.decls.page_allocations(), (8, 1, 4));
        assert_eq!(solver.structural_i128(Sym::from_u32(id)), Some(1));
        assert!(!solver.decls.contains_key(&Sym::from_u32(id + 1)));
        assert!(!solver.decls.contains_key(&Sym::from_u32(id ^ 256)));

        solver.rollback_transaction(outer);
        assert_eq!(solver.decls.len(), 0);
        assert_eq!(solver.decls.page_allocations(), (8, 0, 0));
    }
}

#[test]
fn trace_memory_events_count_matches_events_rev_across_checkpoints_projections_and_rollbacks() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let loc = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let flag = solver.declare_const(Ty::Bool, loc);
    let read = || Event::ReadMem {
        value: Val::I64(1),
        read_kind: Val::Unit,
        address: Val::Bits(B64::from_u64(8)),
        bytes: 1,
        tag_value: None,
        opts: ReadOpts::default(),
        region: "读",
    };
    let write = |value| Event::WriteMem {
        value,
        write_kind: Val::Unit,
        address: Val::Bits(B64::from_u64(8)),
        data: Val::I64(2),
        bytes: 1,
        tag_value: None,
        opts: WriteOpts::default(),
        region: "写",
    };
    let check = |trace: &Trace<B64>, expected| {
        assert_eq!(trace.memory_events_count(), expected);
        assert_eq!(trace.events_rev().filter(|event| event.is_memory_read_or_write()).count(), expected);
    };
    check(solver.trace(), 0);
    solver.add_event(read());
    check(solver.trace(), 1);
    let entry = checkpoint(&mut solver);
    let entry_trace = entry.trace().as_ref().unwrap();
    assert_eq!(entry_trace.sealed_head.as_ref().unwrap().memory_events, 1);
    check(entry_trace, 1);
    solver.add_event(write(flag));
    check(solver.trace(), 2);

    let root = solver.start_transaction();
    let kept = solver.new_logical_arm(None);
    let sibling = solver.new_logical_arm(None);
    solver.with_logical_arm(sibling, |solver| solver.add_event(read()));
    let (point, projected_symbol) = solver.with_logical_arm(kept, |solver| {
        let symbol = solver.define_const(Bits64(B64::new(3, 8)), loc);
        let (point, guards) = solver.with_transaction_condition(&Var(flag), |solver| {
            solver.add_event_with_guard(read(), Some(Var(flag)));
            solver.freeze_arm_error(kept, None)
        });
        assert_eq!(guards.len(), 1);
        assert_eq!(guards[0].0, 2);
        (point, symbol)
    });
    let frozen = point.trace().as_ref().unwrap();
    let prefix = frozen.head_prefix.as_ref().unwrap();
    assert_eq!(prefix.memory_events, 1);
    assert_eq!(prefix.memory_events_before_arm, 2);
    assert_eq!(frozen.projected.as_ref().unwrap().memory_events, 1);
    assert_eq!(frozen.sealed_head.as_ref().unwrap().memory_events, 0);
    check(frozen, 3);
    check(solver.trace(), 2);
    solver.rollback_transaction(root);
    check(solver.trace(), 2);
    check(frozen, 3);

    let mut replay = Solver::from_checkpoint(&ctx, point.clone());
    check(replay.trace(), 3);
    replay.mark_bitvector(projected_symbol);
    let marked = replay.trace.tail.as_ref().as_ref().unwrap();
    assert!(marked.projected.is_none());
    assert_eq!(marked.sealed_head.as_ref().unwrap().memory_events, 1);
    assert!(replay.is_sail_bitvector(projected_symbol));
    check(replay.trace(), 3);
    assert!(frozen.projected.is_some());

    replay.start_transaction();
    let inner = replay.start_transaction();
    replay.add_event(read());
    replay.rollback_transaction(inner);
    replay.add_event(write(flag));
    replay.commit_transaction();
    check(replay.trace(), 4);
    let committed = checkpoint(&mut replay);
    check(committed.trace().as_ref().unwrap(), 4);
    check(replay.trace(), 4);

    let mut alternate = Solver::from_checkpoint(&ctx, point.clone());
    alternate.add_event(read());
    alternate.add_event(read());
    let alternate = checkpoint(&mut alternate);
    let restored = alternate.with_suffix_from(&point, &committed);
    check(restored.trace().as_ref().unwrap(), 6);

    let mut arm_replay = ArmReplay::new(&ctx);
    let (worker, _) = arm_replay.restore(restored);
    check(worker.trace(), 6);
    worker.add_event(read());
    check(worker.trace(), 7);
    arm_replay.finish();
    let (worker, _) = arm_replay.restore(entry);
    check(worker.trace(), 1);
    arm_replay.finish();

    solver.start_transaction();
    let left = solver.new_logical_arm(None);
    let right = solver.new_logical_arm(None);
    solver.with_logical_arm(left, |solver| solver.add_event(read()));
    solver.with_logical_arm(right, |solver| {
        solver.add_event(write(flag));
        solver.add_event(read());
    });
    let groups =
        solver.commit_region_groups(&[left, right], &crate::executor::stats::ExecutionStats::new(false)).unwrap();
    assert_eq!(groups.len(), 2);
    check(solver.trace(), 2);
    for (group, expected) in groups.into_iter().zip([3, 4]) {
        solver.select_region_group(group);
        check(solver.trace(), expected);
    }
}

fn arm_error_snapshot_fixture() -> (Checkpoint<B64>, Checkpoint<B64>, Sym) {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let flag = solver.declare_const(Ty::Bool, loc);
    checkpoint(&mut solver);
    let read = |region| Event::ReadMem {
        value: Val::Bool(true),
        read_kind: Val::Unit,
        address: Val::Bits(B64::new(64, 64)),
        bytes: 1,
        tag_value: None,
        opts: ReadOpts::default(),
        region,
    };
    solver.start_transaction_with_guard(Some(Var(flag)));
    solver.add_event(read("prefix"));
    solver.commit_transaction();
    solver.cycle_count();
    let root = solver.start_transaction();
    let left = solver.new_logical_arm(None);
    let right = solver.new_logical_arm(None);
    let (left, right) = solver.with_deferred_region_queries(|solver| {
        let (left, left_guards) = solver.with_logical_arm(left, |solver| {
            solver.with_transaction_condition(&Var(flag), |solver| {
                solver.cycle_count();
                solver.add_event(read("left"));
            });
            solver.with_transaction_condition(&Var(flag), |solver| solver.arm_error_snapshot(left))
        });
        let negative = Not(Box::new(Var(flag)));
        let (right, right_guards) = solver.with_logical_arm(right, |solver| {
            solver.with_transaction_condition(&negative, |solver| {
                solver.add_event(read("right"));
            });
            solver.with_transaction_condition(&negative, |solver| solver.arm_error_snapshot(right))
        });
        for (guards, expected) in [(left_guards, Var(flag)), (right_guards, negative)] {
            assert_eq!(guards.len(), 1);
            assert_eq!((guards[0].0, guards[0].1.expression()), (1, &expected));
        }
        (left, right)
    });
    solver.rollback_transaction(root);
    assert_eq!(left.cycles, 2);
    assert_eq!(right.cycles, 1);
    (left, right, flag)
}

#[test]
fn arm_error_snapshots_share_growing_transaction_prefix() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    const M: usize = 257;
    let mut counts = Vec::new();
    for n in [4, 16, 64] {
        let mut solver = Solver::<B64>::new(&ctx);
        let root = solver.start_transaction();
        let arm = solver.new_logical_arm(None);
        let points = solver.with_logical_arm(arm, |solver| {
            for i in 0..M {
                solver.add_event(Event::Instr(Val::I64(i as i64)));
            }
            (0..n)
                .map(|i| {
                    solver.add_event(Event::Instr(Val::I64((M + i) as i64)));
                    solver.arm_error_snapshot(arm).0
                })
                .collect::<Vec<_>>()
        });
        solver.rollback_transaction(root);
        let mut unique = std::collections::HashSet::new();
        for (i, point) in points.iter().enumerate() {
            let trace = point.trace().as_ref().unwrap();
            let events = trace.to_vec();
            assert_eq!(events.len(), M + i + 1);
            for (j, event) in events.into_iter().rev().enumerate() {
                assert!(matches!(event, Event::Instr(Val::I64(v)) if *v == j as i64));
                unique.insert(event as *const Event<B64>);
            }
        }
        counts.push(unique.len());
    }
    assert_eq!(counts, [M + 4, M + 16, M + 64], "每个逻辑位置的事件在所有存活叶里只冻结一次");
}

#[test]
fn nested_transactions_share_event_guard_layers() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let loc = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let mut common = Vec::new();
    for _ in 0..3 {
        let mut layer = Var(solver.declare_const(Ty::Bool, loc));
        for _ in 1..64 {
            let flag = solver.declare_const(Ty::Bool, loc);
            layer = And(Box::new(layer), Box::new(Var(flag)));
        }
        common.push(layer);
    }
    let branches = (0..16).map(|_| solver.declare_const(Ty::Bool, loc)).collect::<Vec<_>>();

    solver.start_transaction();
    for layer in &common {
        solver.start_transaction_with_guard(Some(layer.clone()));
    }
    for (i, &flag) in branches.iter().enumerate() {
        solver.start_transaction_with_guard(Some(Var(flag)));
        for j in 0..32 {
            solver.add_event(Event::Instr(Val::I64((i * 32 + j) as i64)));
        }
        solver.commit_transaction();
    }
    for _ in &common {
        solver.commit_transaction();
    }
    let guard_bytes = solver.memory_stats().event_guard_bytes;
    solver.commit_transaction();

    let committed = solver.committed_transaction_events().to_vec();
    assert_eq!(committed.len(), 512);
    for (i, (actual, event)) in committed.iter().enumerate() {
        assert!(matches!(event, Event::Instr(Val::I64(label)) if *label == i as i64));
        let expected = common
            .iter()
            .rev()
            .fold(Var(branches[i / 32]), |guard, layer| And(Box::new(layer.clone()), Box::new(guard)));
        let differs = Not(Box::new(Eq(Box::new(actual.clone().unwrap()), Box::new(expected))));
        assert_eq!(solver.check_sat_with(&differs, loc), Unsat, "第 {i} 条事件的守卫必须对所有输入等价");
    }
    // 19 个表达式节点、48 个合取节点、三棵外层表达式各有 126 个堆子节点。
    let expected_bytes = 512 * std::mem::size_of::<Option<Arc<EventGuard>>>()
        + 67 * (2 * std::mem::size_of::<usize>() + std::mem::size_of::<EventGuard>())
        + 378 * std::mem::size_of::<Exp<Sym>>();
    assert_eq!(guard_bytes, expected_bytes);
}

#[test]
fn deep_event_guards_are_released_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            configure_tastic(Tactic::Qfaufbv);
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            for export in [false, true] {
                let root = solver.start_transaction();
                let arm = solver.new_logical_arm(None);
                for _ in 0..8192 {
                    solver.start_transaction_with_guard(Some(Var(flag)));
                }
                solver.with_logical_arm(arm, Solver::cycle_count);
                solver.commit_transaction();
                let leaf = solver.transaction_event_guards[0].as_ref().unwrap();
                let innermost = Arc::downgrade(leaf);
                let shared_leaf = export.then(|| leaf.clone());
                for _ in 1..8192 {
                    solver.commit_transaction();
                }
                let outermost = Arc::downgrade(solver.transaction_event_guards[0].as_ref().unwrap());
                let guard = solver.transaction_event_guards[0].as_ref().unwrap();
                let suffix = export.then(|| {
                    const READERS: usize = 8;
                    let start = std::sync::Barrier::new(READERS);
                    let start = &start;
                    std::thread::scope(|scope| {
                        let readers = [(); READERS].map(|()| {
                            std::thread::Builder::new()
                                .stack_size(256 * 1024)
                                .spawn_scoped(scope, move || {
                                    start.wait();
                                    guard.expression()
                                })
                                .unwrap()
                        });
                        let expressions = readers.map(|reader| reader.join().unwrap());
                        assert!(expressions.iter().all(|exp| std::ptr::eq(*exp, expressions[0])));
                    });
                    solver.export_slice_suffix()
                });

                solver.rollback_transaction(root);
                assert_eq!(solver.transaction_depth(), 0);
                assert!(solver.transaction_events.is_empty());
                assert!(solver.transaction_event_guards.is_empty());
                assert_eq!(outermost.strong_count(), usize::from(export));
                assert_eq!(innermost.strong_count(), 2 * usize::from(export));
                drop(suffix);
                assert_eq!(outermost.strong_count(), 0);
                assert_eq!(innermost.strong_count(), usize::from(export));
                drop(shared_leaf);
                assert_eq!(innermost.strong_count(), 0);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn nested_transactions_share_frozen_event_payloads_and_rewind() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let root = solver.start_transaction();
    let arm = solver.new_logical_arm(None);
    solver.with_logical_arm(arm, |solver| {
        let event = |label| Event::Instr(Val::I64(label));
        for i in 0..65 {
            solver.add_event(event(i));
        }
        let prefix = solver.arm_error_snapshot(arm).0;
        let savepoint = solver.start_transaction();
        let mut snapshots = vec![prefix];
        for i in 65..68 {
            solver.start_transaction_with_guard(Some(Var(flag)));
            solver.add_event(event(i));
            solver.commit_transaction();
            let guard = solver.transaction_event_guards[i as usize].as_deref().unwrap();
            assert_eq!(guard.expression(), &Var(flag));
            snapshots.push(solver.arm_error_snapshot(arm).0);
        }

        let mut unique = HashSet::new();
        for (i, point) in snapshots.iter().enumerate() {
            let events = point.trace().as_ref().unwrap().local_events().collect::<Vec<_>>();
            assert_eq!(events.len(), 65 + i);
            for (j, event) in events.into_iter().enumerate() {
                assert!(matches!(event, Event::Instr(Val::I64(label)) if *label == j as i64));
                unique.insert(event as *const Event<B64>);
            }
        }
        for i in 0..68 {
            unique.insert(Arc::as_ptr(&solver.transaction_events[i]));
        }
        assert_eq!(unique.len(), 68, "父事务和各次交付只存一份共同事件载荷");

        solver.rollback_transaction(savepoint);
        assert_eq!(solver.transaction_events.len(), 65);
        assert_eq!(solver.transaction_event_guards.len(), 65);
        solver.add_event(event(99));
        let old = snapshots.last().unwrap().trace().as_ref().unwrap();
        assert!(matches!(old.local_events().nth(65), Some(Event::Instr(Val::I64(65)))));
        assert!(matches!(solver.transaction_events[65].as_ref(), Event::Instr(Val::I64(99))));
        assert!(solver.transaction_event_guards[65].is_none());
    });
    solver.rollback_transaction(root);
    assert!(solver.transaction_events.is_empty());
}

#[test]
fn arm_error_snapshot_spans_bitmap_words_after_sealing_and_rollback() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let root = solver.start_transaction();
    let arm = solver.new_logical_arm(None);
    solver.with_logical_arm(arm, |solver| {
        let event = |label| Event::Instr(Val::I64(label));
        let labels = |point: &Checkpoint<B64>| {
            point
                .trace()
                .as_ref()
                .unwrap()
                .local_events()
                .map(|event| match event {
                    Event::Instr(Val::I64(label)) => *label,
                    _ => panic!("错误叶含有意外事件 {event:?}"),
                })
                .collect::<Vec<_>>()
        };
        for i in 0..63 {
            solver.add_event(event(i));
        }
        let prefix = solver.arm_error_snapshot(arm).0;
        assert_eq!(labels(&prefix), (0..63).collect::<Vec<_>>());

        solver.add_event(event(63));
        let savepoint = solver.start_transaction();
        solver.add_event(event(64));
        solver.add_event(event(65));
        let old = solver.arm_error_snapshot(arm).0;
        solver.rollback_transaction(savepoint);
        solver.add_event(event(99));
        solver.add_event(event(100));
        let new = solver.arm_error_snapshot(arm).0;

        assert_eq!(labels(&old), (0..=65).collect::<Vec<_>>());
        assert_eq!(labels(&new), (0..=63).chain([99, 100]).collect::<Vec<_>>());
    });
    solver.rollback_transaction(root);
}

#[test]
fn arm_error_snapshots_freeze_rewritten_and_reused_slots() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let loc = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let flag = solver.declare_const(Ty::Bool, loc);
    let root = solver.start_transaction();
    let parent = solver.new_logical_arm(None);
    let first = solver.new_logical_arm(Some(parent));
    let second = solver.new_logical_arm(Some(parent));
    solver.with_logical_arm(parent, |s| s.add_event(Event::Instr(Val::I64(0))));
    let inner = solver.start_transaction();
    let before = solver.with_logical_arm(first, |s| {
        s.add_event(Event::Instr(Val::I64(1)));
        s.with_transaction_condition(&Var(flag), |s| {
            s.assert(Not(Box::new(Var(flag))));
            s.arm_error_snapshot(first).0
        })
    });
    let guarded = solver.with_logical_arm(first, |s| s.arm_error_snapshot(first).0);
    solver.rollback_transaction(inner);
    let value = solver.declare_const(Ty::BitVec(8), loc);
    let after = solver.with_logical_arm(second, |s| {
        s.add_event(Event::Instr(Val::I64(2)));
        s.arm_error_snapshot(second).0
    });
    solver.mark_bitvector(value);
    let tagged = solver.with_logical_arm(second, |s| s.arm_error_snapshot(second).0);
    solver.rollback_transaction(root);
    let labels = |point: &Checkpoint<B64>| {
        point
            .trace()
            .as_ref()
            .unwrap()
            .head_events()
            .filter_map(|e| if let Event::Instr(Val::I64(v)) = e { Some(*v) } else { None })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        [labels(&before), labels(&guarded), labels(&after), labels(&tagged)],
        [vec![0, 1], vec![0, 1], vec![0, 2], vec![0, 2]]
    );
    assert_eq!(Solver::from_checkpoint(&ctx, before).check_sat(loc), Unsat);
    let mut guarded = Solver::from_checkpoint(&ctx, guarded);
    assert_eq!(guarded.check_sat_with(&Var(flag), loc), Unsat);
    assert_eq!(guarded.check_sat_with(&Not(Box::new(Var(flag))), loc), Sat);
    let mut replay = Solver::from_checkpoint(&ctx, after.clone());
    assert!(!replay.is_sail_bitvector(value));
    replay.mark_bitvector(value);
    assert!(Solver::from_checkpoint(&ctx, checkpoint(&mut replay)).is_sail_bitvector(value));
    assert!(!Solver::from_checkpoint(&ctx, after).is_sail_bitvector(value));
    assert!(Solver::from_checkpoint(&ctx, tagged).is_sail_bitvector(value));
}

#[test]
fn arm_error_snapshots_share_published_events() {
    let (left, right, _) = arm_error_snapshot_fixture();
    let read = |point: &Checkpoint<B64>| {
        let event = point
            .trace()
            .as_ref()
            .unwrap()
            .to_vec()
            .into_iter()
            .find(|event| matches!(event, Event::ReadMem { region: "prefix", .. }))
            .unwrap();
        event as *const Event<B64>
    };
    assert_eq!(read(&left), read(&right), "同根错误叶只应持有一份事务前事件");
}

#[test]
fn arm_error_snapshots_preserve_trace_cache_and_witness_bytes() {
    use crate::executor::path_cache::{HeadPrefix, TracePlan, TraceReader, TraceWriter};

    let (left, right, flag) = arm_error_snapshot_fixture();
    let ctx = Context::new(Config::new());
    let mut writer = TraceWriter::default();
    let points = [writer.capture(&left), writer.capture(&right)];
    let reader = TraceReader::new(&writer.segments);
    let witness = |point| {
        let mut replay = Solver::from_checkpoint(&ctx, point);
        assert_eq!(replay.trace().memory_events_count(), 2);
        assert_eq!(replay.check_sat(SourceLoc::unknown()), Sat);
        format!("{:?}", Model::new(&replay).get_val(&Val::Symbolic(flag)).unwrap())
    };
    let guards = [&left, &right].map(|point| {
        point
            .trace()
            .as_ref()
            .unwrap()
            .events_with_guards_rev()
            .map(|(event, guard)| format!("{event:?} @ {guard:?}"))
            .collect::<Vec<_>>()
    });
    let mut plan = TracePlan::default();
    assert_eq!([plan.capture(&left), plan.capture(&right)], points);
    let linked = plan.segments().collect::<Vec<_>>();
    assert!(matches!(&linked[1].head_prefix, Some(HeadPrefix::Define(events)) if events.len() == 2));
    assert_eq!(linked[2].head_prefix, Some(HeadPrefix::Reference(1)));
    let linked = TraceReader::from_linked(&linked);
    let values = [witness(left), witness(right)];
    assert_eq!(values, [witness(linked.restore(&points[0])), witness(linked.restore(&points[1]))]);
    assert_eq!(values, [witness(reader.restore(&points[0])), witness(reader.restore(&points[1]))]);
    let dto = (&points, &writer.segments);
    let cache_json = serde_json::to_value(dto).unwrap();
    let cache_bin = bincode::serialize(&dto).unwrap().iter().map(|byte| format!("{byte:02x}")).collect::<String>();
    let actual = serde_json::json!({"cache": cache_json, "binary_hex": cache_bin, "events": guards, "witness": values});
    assert_eq!(
        serde_json::to_string_pretty(&actual).unwrap() + "\n",
        include_str!("testdata/arm-error-snapshots.json")
    );
}

#[test]
fn region_arm_deferred_input_fact_and_exit_marker() {
    configure_tastic(Tactic::Qfaufbv);
    let info = SourceLoc::unknown();
    let ctx = Context::new(Config::new());
    let mut a = Solver::<B64>::new(&ctx);
    let flag = a.declare_const(Ty::Bool, info);
    let entry = a.arm_entry_checkpoint();
    let execute_b = |b: &mut Solver<B64>| {
        let arm = b.new_logical_arm(None);
        b.start_transaction_with_guard(Some(Not(Box::new(Var(flag)))));
        b.with_logical_arm(arm, |b| {
            let value = b.declare_const(Ty::Bool, info);
            b.defer_assertion(Var(value), info);
            // 类型域事实在认证时全局有效，但仅在 B 的守卫内成立。
            b.assert_region_input_fact(Var(value));
            b.assert_region_exit(Bool(false));
            b.commit_transaction();
        });
        arm
    };
    let certify = |solver: &mut Solver<B64>| {
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat), "类型域证明 B 的义务");
        solver.defer_assertion(Var(flag), info);
        assert_eq!(solver.check_deferred_assertions(info), Some(Sat), "B 的正常出口不能裁掉根的反例");
        solver.take_arm_assertions().unwrap()
    };
    let mut serial = Solver::from_checkpoint(&ctx, entry.clone());
    let serial_root = serial.start_transaction();
    let baseline = serial.with_deferred_region_queries(|serial| {
        serial.assert_region_exit(Bool(false));
        execute_b(serial);
        certify(serial)
    });
    serial.rollback_transaction(serial_root);
    let remote_ctx = Context::new(Config::new());
    let mut b = Solver::from_checkpoint(&remote_ctx, entry);
    let root = a.start_transaction();
    let imported = a.with_deferred_region_queries(|a| {
        a.assert_region_exit(Bool(false));
        let local_start = a.next_join_symbol();
        let remote_start = b.next_join_symbol();
        let root_b = b.start_transaction();
        let (mut suffix, mut deferred) = b.with_deferred_region_queries(|b| {
            let arm = execute_b(b);
            (b.export_arm_suffix(arm).unwrap(), b.take_arm_assertions().unwrap())
        });
        let remap = SymRemap::from_pairs(
            (remote_start..b.next_join_symbol())
                .enumerate()
                .map(|(i, sym)| (Sym::from_u32(sym), Sym::from_u32(local_start + i as u32))),
        );
        b.rollback_transaction(root_b);
        let mut mapped_guards = HashMap::new();
        for item in &mut suffix {
            item.event = Arc::new(remap.event(&item.event));
            item.guard = item.guard.as_ref().map(|guard| guard.remap(&remap, &mut mapped_guards));
        }
        deferred.remap_symbols(&remap);
        a.reserve_join_symbols(local_start, local_start + (b.next_join_symbol() - remote_start));
        let arm = a.new_logical_arm(None);
        a.import_arm_assertions(Some(deferred), &mut suffix);
        a.import_arm_suffix(arm, suffix);
        certify(a)
    });
    a.rollback_transaction(root);
    assert_eq!(baseline.obligations.len(), imported.obligations.len());
    assert_eq!(baseline.input_facts.len(), imported.input_facts.len());
}

#[test]
fn savepoint_rollback_restores_logical_arm_projection() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let root = solver.start_transaction();
    let owner = solver.new_logical_arm(None);
    let sibling = solver.new_logical_arm(None);
    solver.with_logical_arm(sibling, |solver| solver.cycle_count());

    for commit_child in [false, true] {
        let rejected = solver.start_transaction();
        if commit_child {
            solver.start_transaction();
        }
        let joined = solver.new_logical_arm(None);
        solver.join_logical_arm(joined, [sibling]);
        solver.join_logical_arm(owner, [joined]);
        solver.with_logical_arm(joined, |solver| {
            solver.add_region_register_read(Event::ReadReg(Name::from_u32(40), vec![], Val::I64(0)), 0);
        });
        if commit_child {
            solver.commit_transaction();
        }

        assert_eq!(solver.with_logical_arm(owner, |solver| solver.arm_error_snapshot(owner).0.cycles), 1);
        assert!(solver.logical_arms.has_register_reads());
        solver.rollback_transaction(rejected);

        assert_eq!(
            solver.with_logical_arm(owner, |solver| solver.arm_error_snapshot(owner).0.cycles),
            0,
            "撤销的汇合不能把兄弟臂的周期留在错误快照中"
        );
        assert!(!solver.logical_arms.has_register_reads());
        let check_allocation = solver.start_transaction();
        assert_eq!(solver.new_logical_arm(None).id(), joined.id());
        solver.rollback_transaction(check_allocation);
    }
    solver.rollback_transaction(root);
}

#[test]
fn frozen_arm_entries_share_nested_event_guards() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut source = Solver::<B64>::new(&ctx);
    let [g0, g1, g2] = [(); 3].map(|()| Var(source.declare_const(Ty::Bool, SourceLoc::unknown())));
    let root = source.start_transaction();
    let arm = source.new_logical_arm(None);
    for guard in [&g0, &g1, &g2] {
        source.start_transaction_with_guard(Some(guard.clone()));
    }
    source.with_logical_arm(arm, |source| {
        source.add_region_register_read(Event::ReadReg(Name::from_u32(40), vec![], Val::I64(7)), 0);
        source.add_event(Event::ReadMem {
            value: Val::Bits(B64::new(19, 8)),
            read_kind: Val::Unit,
            address: Val::Bits(B64::from_u64(8)),
            bytes: 1,
            tag_value: None,
            opts: ReadOpts::default(),
            region: "RAM",
        });
    });
    for _ in 0..3 {
        source.commit_transaction();
    }
    let [first, second] = [(); 2].map(|()| source.with_logical_arm(arm, |source| source.arm_error_snapshot(arm).0));
    let first_slots = first.trace().as_ref().unwrap().local_event_guards();
    let second_slots = second.trace().as_ref().unwrap().local_event_guards();
    assert_eq!([first_slots.len(), second_slots.len()], [2, 2]);
    let guard = &second_slots[0].1;
    assert!(first_slots.iter().chain(second_slots).all(|(_, other)| Arc::ptr_eq(guard, other)));
    let EventGuard::And(_, Some(inner), outer_cache) = guard.as_ref() else { panic!("缺少外层合取") };
    let EventGuard::And(_, Some(_), inner_cache) = inner.as_ref() else { panic!("缺少内层合取") };
    let initialized = || [outer_cache, inner_cache].into_iter().filter(|cache| cache.get().is_some()).count();
    assert_eq!(initialized(), 0, "冻结后无需展开");

    let worker = Context::new(Config::new());
    let mut replay = ArmReplay::new(&worker);
    for point in [&first, &second] {
        replay.restore(point.clone());
        replay.finish();
    }
    assert_eq!(initialized(), 0, "重放后无需展开");
    drop(replay);
    let expected = And(Box::new(g0), Box::new(And(Box::new(g1), Box::new(g2))));
    let trace = second.trace().as_ref().unwrap();
    source.rollback_transaction(root);
    let mut seen = HashSet::new();
    first.estimated_bytes(&mut seen);
    let mut seen_without_expansion = seen.clone();
    let second_without_expansion = second.estimated_bytes(&mut seen_without_expansion);
    let bytes_before = second.estimated_bytes(&mut HashSet::new());
    assert_eq!(initialized(), 0, "内存统计不得展开守卫");
    let guards: Vec<_> = trace.events_with_guards_rev().filter_map(|(_, guard)| guard).collect();
    assert_eq!(guards, [&expected, &expected]);
    assert!(std::ptr::eq(guards[0], guards[1]), "同一守卫只展开一次");
    assert!(std::ptr::eq(guard.expression(), guard.expression()));
    assert_eq!(initialized(), 1, "只展开被读取的外层合取");
    let expansion_bytes = 5 * mem::size_of::<Exp<Sym>>();
    assert_eq!(second.estimated_bytes(&mut seen) - second_without_expansion, expansion_bytes);
    assert_eq!(first.estimated_bytes(&mut seen), mem::size_of_val(&first));
    assert_eq!(first.clone().estimated_bytes(&mut seen_without_expansion), mem::size_of_val(&first) + expansion_bytes);
    assert_eq!(second.estimated_bytes(&mut HashSet::new()) - bytes_before, 5 * mem::size_of::<Exp<Sym>>());
}

#[test]
fn nested_event_guards_share_storage_and_publish_the_original_condition() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let guards: Vec<_> = (0..16).map(|_| Var(solver.declare_const(Ty::Bool, SourceLoc::unknown()))).collect();
    solver.start_transaction();
    for guard in &guards {
        solver.start_transaction_with_guard(Some(guard.clone()));
    }
    for _ in 0..512 {
        solver.add_event(Event::Cycle);
    }
    for _ in &guards {
        solver.commit_transaction();
    }
    let bytes = solver.memory_stats().event_guard_bytes;
    {
        // 512 个守卫引用共用 16 个表达式节点和 15 个合取节点。
        let expected = 512 * std::mem::size_of::<Option<Arc<EventGuard>>>()
            + 31 * (std::mem::size_of::<EventGuard>() + 2 * std::mem::size_of::<usize>());
        assert_eq!(bytes, expected, "16 层共享事件守卫的估算字节数");
    };
    solver.commit_transaction();
    let expected = guards.into_iter().rev().reduce(|inner, outer| And(Box::new(outer), Box::new(inner))).unwrap();
    let events = solver.committed_transaction_events();
    assert_eq!(events.len(), 512);
    assert!(events.iter().all(|(guard, event)| guard.as_ref() == Some(&expected) && matches!(event, Event::Cycle)));
}

#[test]
fn root_commit_reuses_published_events_until_the_owned_view_is_requested() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let outer = Var(solver.declare_const(Ty::Bool, SourceLoc::unknown()));
    let inner = Var(solver.declare_const(Ty::Bool, SourceLoc::unknown()));
    let flag = Var(solver.declare_const(Ty::Bool, SourceLoc::unknown()));
    let cycles = 4096;
    solver.start_transaction();
    solver.start_transaction_with_guard(Some(outer.clone()));
    solver.start_transaction_with_guard(Some(inner.clone()));
    solver.assert(flag.clone());
    for _ in 0..cycles {
        solver.add_event(Event::Cycle);
    }
    solver.commit_transaction();
    solver.commit_transaction();
    solver.commit_transaction();

    let condition = And(Box::new(outer.clone()), Box::new(inner.clone()));
    let implication = Or(Box::new(Not(Box::new(outer))), Box::new(Or(Box::new(Not(Box::new(inner))), Box::new(flag))));
    assert_eq!(
        solver
            .trace()
            .events_with_guards_rev()
            .take(cycles)
            .filter(|(event, guard)| { matches!(event, Event::Cycle) && *guard == Some(&condition) })
            .count(),
        cycles
    );
    let borrowed_bytes = solver.memory_stats().bytes;
    let events = solver.committed_transaction_events();
    assert_eq!(events.len(), cycles + 1);
    assert!(
        solver.memory_stats().bytes >= borrowed_bytes + std::mem::size_of_val(events),
        "事件数组应在首次请求拥有所有权的视图后分配"
    );
    assert!(
        matches!(&events[0], (Some(guard), Event::Smt(Assert(exp), ..)) if guard == &condition && exp == &implication)
    );
    assert!(events[1..]
        .iter()
        .all(|(guard, event)| guard.as_ref() == Some(&condition) && matches!(event, Event::Cycle)));
}

#[test]
fn slice_parallel_probe_can_project_two_arrivals_with_interleaved_events() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let loc = SourceLoc::unknown();
    let mut worker = Solver::<B64>::new(&ctx);
    let choice = worker.declare_const(Ty::Bool, loc);
    let entry = worker.arm_entry_checkpoint();
    let root = worker.start_transaction();
    let parent = worker.new_logical_arm(None);
    let register = Name::from_u32(40);
    worker.with_logical_arm(parent, |worker| {
        worker.add_region_register_read(Event::ReadReg(register, vec![], Val::I64(0)), 0);
    });
    let arrivals = [worker.new_logical_arm(Some(parent)), worker.new_logical_arm(Some(parent))];
    for (arrival, (datum, guard)) in arrivals.into_iter().zip([(11, Var(choice)), (22, Not(Box::new(Var(choice))))]) {
        worker.start_transaction_with_guard(Some(guard.clone()));
        worker.with_logical_arm(arrival, |worker| {
            let success = worker.define_const(Bool(true), loc);
            worker.add_event(Event::WriteMem {
                value: success,
                write_kind: Val::Unit,
                address: Val::Bits(B64::from_u64(8)),
                data: Val::Bits(B64::new(datum, 8)),
                bytes: 1,
                tag_value: None,
                opts: WriteOpts::default(),
                region: "RAM",
            });
            worker.cycle_count();
            worker.add_region_register_read(Event::ReadReg(register, vec![], Val::I64(0)), 1);
            worker.commit_transaction();
        });
    }

    let joined = worker.new_logical_arm(None);
    worker.join_logical_arm(joined, arrivals);
    let packet = worker.export_slice_suffix();
    worker.rollback_transaction(root);

    let local_ctx = Context::new(Config::new());
    let mut solver = Solver::from_checkpoint(&local_ctx, entry);
    let root = solver.start_transaction();
    let parent = solver.new_logical_arm(None);
    let sibling = solver.new_logical_arm(None);
    let inner = solver.start_transaction();
    let mapped = solver.import_slice_suffix(parent, packet);
    for (arm, expected) in [(arrivals[0], vec![11]), (arrivals[1], vec![22]), (joined, vec![11, 22])] {
        let arm = mapped.get(arm);
        let (snapshot, guards) = solver.with_logical_arm(arm, |s| s.arm_error_snapshot(arm));
        assert_eq!(snapshot.cycles, expected.len() as i128);
        let trace = snapshot.trace().as_ref().unwrap();
        let mut writes: Vec<_> = trace
            .events_rev()
            .filter_map(|event| match event {
                Event::WriteMem { data: Val::Bits(data), .. } => Some(data.lower_u64()),
                _ => None,
            })
            .collect();
        writes.reverse();
        assert_eq!(writes, expected);
        assert_eq!(trace.events_rev().filter(|e| matches!(e, Event::ReadReg(..))).count(), 1 + expected.len());
        for (i, data) in expected.iter().enumerate() {
            let input = if *data == 11 { Var(choice) } else { Not(Box::new(Var(choice))) };
            assert_eq!((guards[i].0, guards[i].1.expression()), (i, &input));
            let mut verify = Solver::from_checkpoint(&local_ctx, snapshot.clone());
            verify.assert(input);
            assert_eq!(verify.check_sat(loc), Sat);
            let mut order = Vec::new();
            for (event, guard) in trace.events_with_guards_rev() {
                let action = match event {
                    Event::ReadReg(..) => "读",
                    Event::WriteMem { .. } => "写",
                    Event::Cycle => "周期",
                    _ => continue,
                };
                if let Some(guard) = guard {
                    if verify.check_sat_with(guard, loc) == Unsat {
                        continue;
                    }
                    assert_eq!(verify.check_sat_with(&Not(Box::new(guard.clone())), loc), Unsat);
                }
                order.push(action);
            }
            order.reverse();
            assert_eq!(order, ["读", "写", "周期", "读"]);
        }
    }
    assert_eq!(solver.with_logical_arm(sibling, |s| s.arm_error_snapshot(sibling).0.cycles), 0);
    solver.rollback_transaction(inner);
    assert_eq!(solver.loop_arm_count(), 2);
    assert_eq!(solver.get_cycle_count(), 0);
    solver.rollback_transaction(root);
}

#[test]
fn slice_parallel_isolates_worker_symbols_at_import() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let worker_ctx = Context::new(Config::new());
    let mut receiver = Solver::<B64>::new(&ctx);
    let entry = receiver.arm_entry_checkpoint();
    let imported_start = receiver.next_join_symbol();
    let root = receiver.start_transaction();
    let parent = receiver.new_logical_arm(None);
    let mut results = Vec::new();
    for datum in [11, 22] {
        let mut worker = Solver::from_checkpoint(&worker_ctx, entry.clone());
        let tx = worker.start_transaction();
        let arm = worker.new_logical_arm(None);
        let data = worker
            .with_logical_arm(arm, |worker| worker.define_bitvector(smtlib::bits64(datum, 8), SourceLoc::unknown()));
        let end = worker.next_join_symbol();
        let mut suffix = worker.export_slice_suffix();
        worker.rollback_transaction(tx);
        use crate::executor::region_arm::{reserve_arm_symbols, ArmPath, RegionId};
        let remap = reserve_arm_symbols(
            &mut receiver,
            RegionId::new(vec![0]),
            ArmPath::new(vec![results.len()]),
            imported_start..end,
        );
        let imported = if let Some(remap) = remap {
            suffix.remap_symbols(Some(&remap), &HashMap::new(), &mut HashMap::new());
            remap.get(data)
        } else {
            data
        };
        receiver.import_slice_suffix(parent, suffix);
        results.push((imported, datum));
    }
    assert_ne!(results[0].0, results[1].0, "各片即使从同一编号开始，也须得到独立的本地定义");
    for (symbol, datum) in results {
        assert!(receiver.is_sail_bitvector(symbol));
        let differs = Not(Box::new(Eq(Box::new(Var(symbol)), Box::new(smtlib::bits64(datum, 8)))));
        assert_eq!(receiver.check_sat_with(&differs, SourceLoc::unknown()), Unsat);
    }
    receiver.rollback_transaction(root);
}

#[test]
fn slice_parallel_remaps_shared_guard_layers_and_error_leaves() {
    configure_tastic(Tactic::Qfaufbv);
    let worker_ctx = Context::new(Config::new());
    let ctx = Context::new(Config::new());
    let loc = SourceLoc::unknown();
    let branch = |address| Event::Branch { address: Val::I64(address) };
    let register = Name::from_u32(40);
    let read = || Event::ReadReg(register, vec![], Val::I64(7));
    let effect = |event: &Event<B64>| match event {
        Event::Branch { address: Val::I64(address) } => Some(("分支", *address)),
        Event::ReadReg(name, accessors, Val::I64(value)) if *name == register && accessors.is_empty() => {
            Some(("读", *value))
        }
        Event::Smt(..) => None,
        _ => panic!("执行迹含有意外事件"),
    };
    let and = |outer, inner| And(Box::new(outer), Box::new(inner));
    let not = |exp| Not(Box::new(exp));
    let assert_same_guard = |solver: &mut Solver<B64>, actual, expected: &Exp<Sym>| {
        let probe = solver.start_transaction();
        solver.assert(Neq(Box::new(actual), Box::new(expected.clone())));
        assert_eq!(solver.check_sat(loc), Unsat);
        solver.rollback_transaction(probe);
    };
    let expected_effects = [("分支", 10), ("读", 7), ("分支", 30), ("读", 7), ("分支", 40), ("分支", 50)];

    let mut worker = Solver::<B64>::new(&worker_ctx);
    let worker_root = worker.start_transaction();
    let source = [(); 4].map(|()| worker.declare_const(Ty::Bool, loc));
    let [outer, middle, inner, error] = source.map(Var);
    let arm = worker.new_logical_arm(None);
    worker.with_logical_arm(arm, |worker| {
        worker.start_transaction_with_guard(Some(outer));
        worker.add_event(branch(10));
        worker.start_transaction_with_guard(Some(not(middle)));
        worker.add_region_register_read(read(), 0);
        worker.start_transaction_with_guard(Some(inner));
        worker.add_event(branch(30));
        worker.add_region_register_read(read(), 0);
        worker.commit_transaction();
        worker.add_event(branch(40));
        worker.commit_transaction();
        worker.add_event(branch(50));
        worker.commit_transaction();
    });
    let mut source_reads = Vec::new();
    let (source_leaf, _) = worker.with_logical_arm(arm, |worker| {
        worker.with_transaction_condition(&error, |worker| worker.freeze_arm_error(arm, Some(&mut source_reads)))
    });
    assert_eq!(source_reads, [Some(0), Some(0)]);
    let source_trace = source_leaf.trace().as_ref().unwrap();
    let mut source_events: Vec<_> = source_trace.events_with_guard_nodes_rev().collect();
    source_events.reverse();
    let ((Event::Smt(Assert(source_condition), ..), None), body) = source_events.split_last().unwrap() else {
        panic!("错误叶必须以到达条件结束");
    };
    assert_eq!(source_condition, &error);
    let source_guard = body[6].1.unwrap();
    let EventGuard::And(_, _, source_cache) = source_guard.as_ref() else { panic!("缺少源守卫的完整合取") };
    assert!(source_cache.get().is_none());
    let [outer, middle, inner, _] = source.map(Var);
    assert_eq!(source_guard.expression(), &and(outer, and(not(middle), inner)));
    assert!(source_cache.get().is_some());
    let suffixes = [worker.export_slice_suffix(), worker.export_slice_suffix()];
    worker.rollback_transaction(worker_root);

    let mut receiver = Solver::<B64>::new(&ctx);
    receiver.add_event(branch(-2));
    receiver.start_transaction();
    receiver.add_event(branch(-1));
    let parent = receiver.start_transaction();
    let mut leaves = Vec::new();
    for (mut suffix, targets) in suffixes.into_iter().zip([[101, 102, 103, 104], [201, 202, 203, 204]]) {
        let targets = targets.map(Sym::from_u32);
        let remap = SymRemap::from_pairs(source.into_iter().zip(targets));
        let [outer, middle, inner, error] = targets.map(Var);
        let outer_middle = and(outer.clone(), not(middle.clone()));
        let full = and(outer.clone(), and(not(middle), inner));
        let expected_guards = [outer.clone(), outer_middle.clone(), full.clone(), full, outer_middle, outer];
        let owner = receiver.new_logical_arm(None);
        let mut mapped_events = HashMap::new();
        let mut mapped_guards = HashMap::new();
        let mut occurrences = source_reads.iter().copied();
        let events = body.iter().map(|&(event, guard)| ArmSuffixEvent {
            event: mapped_events
                .entry(std::ptr::from_ref(event))
                .or_insert_with(|| Arc::new(remap.event(event)))
                .clone(),
            guard: guard.map(|guard| guard.remap(&remap, &mut mapped_guards)),
            register_read_occurrence: if matches!(event, Event::ReadReg(..)) {
                occurrences.next().unwrap()
            } else {
                None
            },
            cycle: false,
        });
        let mut reads = Vec::new();
        let (leaf, _) = receiver.freeze_imported_error(owner, events, [remap.exp(source_condition)], &mut reads);
        assert!(occurrences.next().is_none());
        assert_eq!(reads, [Some(0), Some(0)]);

        suffix.remap_symbols(Some(&remap), &mapped_events, &mut mapped_guards);
        let start = receiver.transaction_events.len();
        let imported_arm = receiver.import_slice_suffix(owner, suffix).get(arm);
        let events = &receiver.transaction_events[start..];
        assert_eq!(events.len(), 10);
        for (event, target) in events[..4].iter().zip(targets) {
            assert!(matches!(event.as_ref(), Event::Smt(DeclareConst(sym, Ty::Bool), ..) if *sym == target));
        }
        assert_eq!(events[4..].iter().filter_map(|event| effect(event)).collect::<Vec<_>>(), expected_effects);
        for (event, (original, _)) in events.iter().zip(body) {
            assert!(Arc::ptr_eq(event, &mapped_events[&std::ptr::from_ref(*original)]));
        }
        assert_eq!(
            receiver
                .logical_arms
                .group_events(Some(imported_arm))
                .skip(start + 4)
                .map(|(selected, _, read)| (selected, read.map(|n| n.get() - 1)))
                .collect::<Vec<_>>(),
            [(true, None), (true, Some(0)), (true, None), (true, Some(0)), (true, None), (true, None)]
        );

        let guards = &receiver.transaction_event_guards[start..];
        assert!(guards[..4].iter().all(Option::is_none));
        let [Some(first), Some(second), Some(third), Some(fourth), Some(fifth), Some(sixth)] = &guards[4..] else {
            panic!("导入的六条事件必须各有一个守卫");
        };
        assert!(Arc::ptr_eq(first, sixth), "非相邻事件必须复用外层表达式节点");
        assert!(Arc::ptr_eq(third, fourth), "同段的事件必须复用完整合取节点");
        let EventGuard::And(second_outer, Some(second_inner), _) = second.as_ref() else {
            panic!("缺少中层守卫")
        };
        let EventGuard::And(third_outer, Some(third_inner), cache) = third.as_ref() else {
            panic!("缺少内层守卫")
        };
        let EventGuard::And(fifth_outer, Some(fifth_inner), _) = fifth.as_ref() else { panic!("缺少中层守卫") };
        let EventGuard::And(middle, ..) = third_inner.as_ref() else { panic!("缺少内层合取") };
        assert!(Arc::ptr_eq(first, second_outer) && Arc::ptr_eq(first, third_outer) && Arc::ptr_eq(first, fifth_outer));
        assert!(Arc::ptr_eq(second_inner, fifth_inner) && Arc::ptr_eq(second_inner, middle));
        let trace = leaf.trace().as_ref().unwrap();
        let leaf_guards: Vec<_> = trace
            .events_with_guard_nodes_rev()
            .filter_map(|(event, guard)| effect(event).map(|action| (action, guard.unwrap())))
            .take(6)
            .collect();
        assert_eq!(leaf_guards.len(), 6);
        let suffix_guards = [first, second, third, fourth, fifth, sixth];
        for ((action, leaf_guard), (expected_action, suffix_guard)) in
            leaf_guards.into_iter().rev().zip(expected_effects.into_iter().zip(suffix_guards))
        {
            assert_eq!(action, expected_action);
            assert!(Arc::ptr_eq(leaf_guard, suffix_guard));
        }
        assert!(cache.get().is_none());
        for (guard, expected) in suffix_guards.into_iter().zip(&expected_guards) {
            assert_eq!(guard.expression(), expected);
        }
        let leaf_guards: Vec<_> = trace
            .events_with_guards_rev()
            .filter_map(|(event, guard)| effect(event).map(|action| (action, guard)))
            .take(6)
            .collect();
        assert_eq!(leaf_guards.len(), 6);
        for ((action, actual), (expected_action, expected)) in
            leaf_guards.into_iter().rev().zip(expected_effects.into_iter().zip(expected_guards))
        {
            assert_eq!(action, expected_action);
            assert_same_guard(&mut receiver, actual.unwrap().clone(), &expected);
        }
        leaves.push((leaf, error));
    }
    assert!(!Arc::ptr_eq(
        receiver.transaction_event_guards[5].as_ref().unwrap(),
        receiver.transaction_event_guards[15].as_ref().unwrap(),
    ));

    receiver.rollback_transaction(parent);
    assert_eq!(receiver.transaction_events.len(), 1);
    assert_eq!(
        receiver.transaction_events.iter().filter_map(|event| effect(event)).collect::<Vec<_>>(),
        [("分支", -1)]
    );
    assert_eq!(receiver.transaction_event_guards.len(), 1);
    assert!(receiver.transaction_event_guards[0].is_none());
    receiver.commit_transaction();
    assert_eq!(receiver.trace.head_events().count(), 2);
    assert_eq!(receiver.trace.head_events().filter_map(effect).collect::<Vec<_>>(), [("分支", -2), ("分支", -1)]);
    for (leaf, error) in leaves {
        let trace = leaf.trace().as_ref().unwrap();
        assert!(matches!(trace.local_events().next_back(), Some(Event::Smt(Assert(actual), ..)) if actual == &error));
        let mut effects: Vec<_> = trace
            .events_with_guards_rev()
            .filter_map(|(event, guard)| effect(event).map(|event| (event, guard)))
            .collect();
        effects.reverse();
        assert_eq!(effects[..2], [(("分支", -2), None), (("分支", -1), None)]);
        assert_eq!(effects[2..].iter().map(|(event, _)| *event).collect::<Vec<_>>(), expected_effects);
        let mut replay = Solver::from_checkpoint(&ctx, leaf);
        assert_eq!(replay.check_sat(loc), Sat);
        assert_eq!(replay.check_sat_with(&not(error), loc), Unsat);
    }
}

#[test]
fn imported_error_snapshot_keeps_private_definitions_out_of_organizer() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let outer = solver.declare_const(Ty::Bool, loc);
    let tx = solver.start_transaction_with_guard(Some(Var(outer)));
    let owner = solver.new_logical_arm(None);
    let start = solver.next_join_symbol();
    let inner = Sym::from_u32(start);
    solver.reserve_join_symbols(start, start + 1);
    let before = REPLAY_SMT_EVENTS.get();
    let item = ArmSuffixEvent {
        event: Arc::new(Event::Smt(DefineConst(inner, Bool(false)), DefAttrs::default(), loc)),
        guard: None,
        cycle: false,
        register_read_occurrence: None,
    };
    let (point, _) = solver.freeze_imported_error(owner, [item], [Not(Box::new(Var(inner)))], &mut Vec::new());
    assert_eq!(REPLAY_SMT_EVENTS.get(), before, "冻结传入失败叶不应在组织者重建再销毁 Z3 定义");
    assert_eq!(solver.transaction_depth(), 1);
    solver.rollback_transaction(tx);
    let mut leaf = Solver::from_checkpoint(&ctx, point);
    assert_eq!(leaf.check_sat(loc), SmtResult::Sat);
    assert_eq!(leaf.check_sat_with(&Var(inner), loc), SmtResult::Unsat);
    assert_eq!(leaf.check_sat_with(&Not(Box::new(Var(outer))), loc), SmtResult::Unsat);
}

#[test]
fn imported_error_keeps_read_positions_and_private_guards_across_branch_and_memory() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let loc = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let choice = solver.declare_const(Ty::Bool, loc);
    let root = solver.start_transaction();
    let sibling = solver.new_logical_arm(None);
    let owner = solver.new_logical_arm(None);
    let read = Event::ReadReg(Name::from_u32(40), vec![], Val::I64(7));
    solver.add_event(Event::ReadReg(Name::from_u32(40), vec![], Val::I64(5)));
    solver.with_logical_arm(sibling, |solver| solver.add_region_register_read(read.clone(), 0));
    solver.start_transaction_with_guard(Some(Var(choice)));
    solver.add_event(Event::Branch { address: Val::I64(17) });
    let success = solver.define_const(Bool(true), loc);
    solver.add_event(Event::WriteMem {
        value: success,
        write_kind: Val::Unit,
        address: Val::Bits(B64::from_u64(8)),
        data: Val::Bits(B64::new(19, 8)),
        bytes: 1,
        tag_value: None,
        opts: WriteOpts::default(),
        region: "RAM",
    });
    solver.commit_transaction();

    let guard = Sym::from_u32(9);
    let items = [
        ArmSuffixEvent {
            event: Arc::new(Event::Smt(DefineConst(guard, Not(Box::new(Var(choice)))), DefAttrs::default(), loc)),
            guard: None,
            register_read_occurrence: None,
            cycle: false,
        },
        ArmSuffixEvent {
            event: Arc::new(read.clone()),
            guard: Some(EventGuard::new(Var(guard))),
            register_read_occurrence: Some(0),
            cycle: false,
        },
        ArmSuffixEvent {
            event: Arc::new(read),
            guard: Some(EventGuard::new(Var(choice))),
            register_read_occurrence: Some(0),
            cycle: false,
        },
    ];
    let mut reads = Vec::new();
    let before = finite_domain::BOOL_PROOF_CALLS.get();
    let (point, memory_guards) = solver.freeze_imported_error(owner, items, [], &mut reads);
    let proofs = finite_domain::BOOL_PROOF_CALLS.get() - before;
    assert_eq!(reads, [None, Some(0), Some(0)]);
    assert_eq!(memory_guards.len(), 1);
    assert_eq!((memory_guards[0].0, memory_guards[0].1.expression()), (0, &Var(choice)));
    let trace = point.trace().as_ref().unwrap();
    let effects: Vec<_> = trace
        .events_with_guards_rev()
        .filter_map(|(event, guard)| match event {
            Event::ReadReg(_, _, Val::I64(7)) => Some(("读", guard.cloned())),
            Event::ReadReg(_, _, Val::I64(5)) => Some(("前缀读", guard.cloned())),
            Event::Branch { address: Val::I64(17) } => Some(("分支", guard.cloned())),
            Event::WriteMem { data: Val::Bits(bits), .. } if bits.lower_u64() == 19 => Some(("写内存", guard.cloned())),
            Event::Smt(..) => None,
            _ => panic!("错误叶含有意外事件"),
        })
        .collect();
    assert_eq!(
        (effects.as_slice(), proofs),
        (
            &[
                ("读", Some(Var(choice))),
                ("读", Some(Var(guard))),
                ("写内存", Some(Var(choice))),
                ("分支", Some(Var(choice))),
                ("前缀读", None),
            ][..],
            0,
        ),
        "逆序执行迹及有限域证明调用次数"
    );
    assert!(!solver.decls.contains_key(&guard));
    assert_eq!(solver.transaction_depth(), 1);
    assert_eq!(solver.check_sat_with(&Var(choice), loc), Sat);
    assert_eq!(solver.check_sat_with(&Not(Box::new(Var(choice))), loc), Sat);
    solver.rollback_transaction(root);
    let mut leaf = Solver::from_checkpoint(&ctx, point);
    assert_eq!(leaf.check_sat(loc), Sat);
    let both = And(Box::new(Var(choice)), Box::new(Var(guard)));
    assert_eq!(leaf.check_sat_with(&both, loc), Unsat);
}

#[test]
fn error_leaf_replays_writes_before_active_arm_assertions() {
    check_error_leaf_write_order(false);
}

#[test]
fn error_leaf_replays_writes_before_active_arm_assertions_no_smt() {
    check_error_leaf_write_order(true);
}

fn check_error_leaf_write_order(no_smt: bool) {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.no_smt = no_smt;
    let context = Context::new(config);
    let loc = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&context);
    let outer = solver.declare_const(Ty::Bool, loc);
    let inner = solver.declare_const(Ty::Bool, loc);
    checkpoint(&mut solver);
    solver.cycle_count();

    let root = solver.start_transaction();
    let owner = solver.new_logical_arm(None);
    let register = Name::from_u32(40);
    let snapshot = solver.with_logical_arm(owner, |solver| {
        solver.add_event(Event::Branch { address: Val::I64(17) });
        solver.start_transaction_with_guard(Some(Var(outer)));
        solver.add_event(Event::ReadReg(register, vec![], Val::I64(7)));
        solver.add_event(Event::WriteReg(register, vec![], Val::I64(9)));
        solver.commit_transaction();
        solver.with_transaction_condition(&Var(outer), |solver| {
            solver.with_transaction_condition(&Var(inner), |solver| solver.arm_error_snapshot(owner).0)
        })
    });
    solver.rollback_transaction(root);

    let attrs = DefAttrs::default();
    let expected: [(Event<B64>, Option<Exp<Sym>>); 8] = [
        (Event::Smt(Assert(Var(inner)), attrs, loc), None),
        (Event::Smt(Assert(Var(outer)), attrs, loc), None),
        (Event::WriteReg(register, vec![], Val::I64(9)), Some(Var(outer))),
        (Event::ReadReg(register, vec![], Val::I64(7)), Some(Var(outer))),
        (Event::Branch { address: Val::I64(17) }, None),
        (Event::Cycle, None),
        (Event::Smt(DeclareConst(inner, Ty::Bool), attrs, loc), None),
        (Event::Smt(DeclareConst(outer, Ty::Bool), attrs, loc), None),
    ];
    let trace = snapshot.trace().as_ref().unwrap();
    let events: Vec<_> = trace.events_with_guards_rev().collect();
    assert_eq!(events.len(), expected.len());
    for ((event, guard), (expected_event, expected_guard)) in events.into_iter().zip(&expected) {
        assert_eq!(format!("{event:?}"), format!("{expected_event:?}"));
        assert_eq!(guard, expected_guard.as_ref());
    }

    assert!(!solver.trace().events_with_guards_rev().any(|(event, _)| matches!(event, Event::WriteReg(..))));
}

#[test]
fn error_leaf_freezes_keep_reads_after_each_ordering_barrier() {
    configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    for no_smt in [false, true] {
        let mut config = Config::new();
        config.solver_options.no_smt = no_smt;
        let ctx = Context::new(config);
        let mut solver = Solver::<B64>::new(&ctx);
        let choice = solver.declare_const(Ty::Bool, loc);
        let register = Name::from_u32(40);
        let read = Event::ReadReg(register, vec![], Val::I64(7));
        let memory = Event::ReadMem {
            value: Val::Bits(B64::new(19, 8)),
            read_kind: Val::Unit,
            address: Val::Bits(B64::from_u64(8)),
            bytes: 1,
            tag_value: None,
            opts: ReadOpts::default(),
            region: "RAM",
        };
        for (barriers, expected) in [
            (vec![Event::Fork(0, choice, 0, loc), Event::Merge(0, 2, loc)], &["Fork", "Merge", "ReadReg"][..]),
            (vec![Event::Branch { address: Val::I64(17) }], &["Branch", "ReadReg"][..]),
            (vec![memory], &["ReadMem", "ReadReg"][..]),
            (vec![Event::Cycle], &["Cycle", "ReadReg"][..]),
        ] {
            let root = solver.start_transaction();
            let sibling = solver.new_logical_arm(None);
            let owner = solver.new_logical_arm(None);
            // 两个读取同值、同序号且均无守卫。只有中间的事件能阻止位置复用。
            solver.with_logical_arm(sibling, |solver| solver.add_region_register_read(read.clone(), 0));
            for barrier in barriers {
                if matches!(barrier, Event::Cycle) {
                    solver.cycle_count();
                } else {
                    solver.add_event(barrier);
                }
            }
            let item = ArmSuffixEvent {
                event: Arc::new(read.clone()),
                guard: None,
                register_read_occurrence: Some(0),
                cycle: false,
            };
            let mut imported_reads = Vec::new();
            let (imported, _) = solver.freeze_imported_error(owner, [item], [], &mut imported_reads);
            let mut worker_reads = Vec::new();
            let (local, worker) = solver.with_logical_arm(owner, |solver| {
                solver.add_region_register_read(read.clone(), 0);
                (solver.arm_error_snapshot(owner).0, solver.freeze_arm_error(owner, Some(&mut worker_reads)).0)
            });
            assert_eq!(worker_reads, [Some(0)]);
            assert_eq!(imported_reads, [Some(0)]);
            for (source, point) in [("导入", imported), ("本地", local), ("工作线程", worker)] {
                let trace = point.trace().as_ref().unwrap();
                let mut events: Vec<_> = trace
                    .events_with_guards_rev()
                    .filter_map(|(event, guard)| {
                        assert!(guard.is_none());
                        match event {
                            Event::Fork(0, symbol, 0, _) if *symbol == choice => Some("Fork"),
                            Event::Merge(0, 2, _) => Some("Merge"),
                            Event::Branch { address: Val::I64(17) } => Some("Branch"),
                            Event::ReadMem { value: Val::Bits(value), bytes: 1, .. } if value.lower_u64() == 19 => {
                                Some("ReadMem")
                            }
                            Event::Cycle => Some("Cycle"),
                            Event::ReadReg(name, accessors, Val::I64(7))
                                if *name == register && accessors.is_empty() =>
                            {
                                Some("ReadReg")
                            }
                            Event::Smt(..) => None,
                            _ => panic!("错误叶含有意外事件 {event:?}"),
                        }
                    })
                    .collect();
                events.reverse();
                assert_eq!(events, expected, "{source}错误叶的事件顺序，no_smt={no_smt}");
            }
            solver.rollback_transaction(root);
        }
    }
}

#[test]
fn freeze_arm_error_selects_struct_reads_around_effect() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let loc = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let read_guard = Var(solver.declare_const(Ty::Bool, loc));
    let write_guard = Var(solver.declare_const(Ty::Bool, loc));
    let register = Name::from_u32(40);
    let a = (Name::from_u32(2), Val::Bool(true));
    let b = (Name::from_u32(9), Val::I64(17));
    let read =
        |fields: [(Name, Val<B64>); 2]| Event::ReadReg(register, vec![], Val::Struct(fields.into_iter().collect()));

    let root = solver.start_transaction();
    let sibling = solver.new_logical_arm(None);
    let active = solver.new_logical_arm(None);
    solver.with_logical_arm(sibling, |solver| {
        solver.start_transaction_with_guard(Some(read_guard.clone()));
        solver.add_region_register_read(read([b.clone(), a.clone()]), 0);
        solver.commit_transaction();
    });
    solver.with_logical_arm(active, |solver| {
        solver.start_transaction_with_guard(Some(read_guard.clone()));
        solver.add_region_register_read(read([a.clone(), b.clone()]), 0);
        solver.commit_transaction();
        solver.add_event_with_guard(Event::WriteReg(register, vec![], Val::I64(21)), Some(write_guard.clone()));
        solver.start_transaction_with_guard(Some(read_guard.clone()));
        solver.add_region_register_read(read([b, a]), 0);
        solver.commit_transaction();

        let mut reads = Vec::new();
        let (point, memory_guards) = solver.freeze_arm_error(active, Some(&mut reads));
        let trace = point.trace().as_ref().unwrap();
        let events = trace.local_events().collect::<Vec<_>>();
        assert_eq!(events.len(), 3);
        for (event, slot) in events.into_iter().zip([0, 2, 3]) {
            assert!(std::ptr::eq(event, solver.transaction_events[slot].as_ref()));
        }
        assert_eq!(
            trace.local_event_guards().iter().map(|(slot, guard)| (*slot, guard.expression())).collect::<Vec<_>>(),
            [(0, &read_guard), (1, &write_guard), (2, &read_guard)]
        );
        assert_eq!(reads, [Some(0), Some(0)]);
        assert!(memory_guards.is_empty());
    });
    solver.rollback_transaction(root);
}

#[test]
fn error_leaf_projects_sibling_reads_and_restores_arm_entry() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let loc = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let g = solver.declare_const(Ty::Bool, loc);
    let guard = Var(g);
    let read = Event::ReadReg(Name::from_u32(40), vec![], Val::I64(7));
    let memory = Event::ReadMem {
        value: Val::Bits(B64::new(19, 8)),
        read_kind: Val::Unit,
        address: Val::Bits(B64::from_u64(8)),
        bytes: 1,
        tag_value: None,
        opts: ReadOpts::default(),
        region: "RAM",
    };
    solver.cycle_count();
    solver.add_event(memory.clone());

    let root = solver.start_transaction();
    let sibling = solver.new_logical_arm(None);
    let active = solver.new_logical_arm(None);
    solver.with_logical_arm(sibling, |solver| {
        solver.start_transaction_with_guard(Some(guard.clone()));
        solver.add_region_register_read(read.clone(), 0);
        solver.define_const(Bool(true), loc);
        solver.commit_transaction();
    });
    let sibling_read = solver.transaction_events[0].clone();
    let entry = solver.with_logical_arm(active, |solver| {
        solver.start_transaction_with_guard(Some(guard.clone()));
        solver.add_region_register_read(read.clone(), 0);
        solver.commit_transaction();
        let first_active_read = solver.transaction_events[2].clone();
        solver.add_event(Event::Fork(0, g, 0, loc));
        solver.add_event(Event::Merge(0, 2, loc));
        solver.add_event_with_guard(memory, Some(guard.clone()));
        solver.cycle_count();
        solver.start_transaction_with_guard(Some(guard.clone()));
        solver.add_region_register_read(read, 0);
        solver.commit_transaction();
        let second_active_read = solver.transaction_events[7].clone();
        solver.with_transaction_condition(&guard, |solver| {
            let mut reads = Vec::new();
            let (point, memory_guards) = solver.freeze_arm_error(active, Some(&mut reads));
            let trace = point.trace().as_ref().unwrap();
            let events: Vec<_> = trace.local_events().collect();
            assert!(matches!(
                events.as_slice(),
                [
                    Event::ReadReg(..),
                    Event::Smt(DefineConst(..), ..),
                    Event::Fork(..),
                    Event::Merge(..),
                    Event::ReadMem { .. },
                    Event::Cycle,
                    Event::ReadReg(..),
                    Event::Smt(Assert(assertion), ..),
                ] if assertion == &guard
            ));
            assert!(std::ptr::eq(events[0], sibling_read.as_ref()));
            assert!(!std::ptr::eq(events[0], first_active_read.as_ref()));
            assert!(std::ptr::eq(events[6], second_active_read.as_ref()));
            let guards = |entries: &[(usize, Arc<EventGuard>)]| {
                entries.iter().map(|(offset, node)| (*offset, node.expression().clone())).collect::<Vec<_>>()
            };
            assert_eq!(
                guards(trace.local_event_guards()),
                [(0, guard.clone()), (4, guard.clone()), (6, guard.clone())]
            );
            assert_eq!(guards(&memory_guards), [(1, guard.clone())]);
            assert_eq!(reads, [Some(0), Some(0)]);
            assert_eq!(point.cycles, 2);
            solver.complementary_arm_entry(g)
        })
    });
    solver.rollback_transaction(root);

    let worker_ctx = Context::new(Config::new());
    let mut replay = arm_replay::ArmReplay::new(&worker_ctx);
    let (worker, _) = replay.restore_entry(entry);
    assert_eq!(worker.get_cycle_count(), 2);
    assert_eq!(worker.check_sat_with(&guard, loc), Sat);
    assert_eq!(worker.check_sat_with(&Not(Box::new(guard)), loc), Unsat);
    replay.finish();
}

#[test]
fn imported_error_only_reuses_unselected_read_positions_with_the_same_guard() {
    configure_tastic(Tactic::Qfaufbv);
    for no_smt in [false, true] {
        let mut config = Config::new();
        config.solver_options.no_smt = no_smt;
        let ctx = Context::new(config);
        let mut solver = Solver::<B64>::new(&ctx);
        let guard = Var(solver.declare_const(Ty::Bool, SourceLoc::unknown()));
        let root = solver.start_transaction();
        let sibling = solver.new_logical_arm(None);
        let owner = solver.new_logical_arm(None);
        let read = Event::ReadReg(Name::from_u32(40), vec![], Val::I64(7));
        solver.start_transaction_with_guard(Some(guard.clone()));
        solver.with_logical_arm(sibling, |solver| solver.add_region_register_read(read.clone(), 0));
        solver.commit_transaction();
        let earlier = solver.transaction_events.last().unwrap().clone();
        let reads = [Arc::new(read.clone()), Arc::new(read)];
        let items = reads.iter().map(|read| ArmSuffixEvent {
            event: read.clone(),
            guard: Some(EventGuard::new(guard.clone())),
            register_read_occurrence: Some(0),
            cycle: false,
        });
        let mut occurrences = Vec::new();
        let (point, _) = solver.freeze_imported_error(owner, items, [], &mut occurrences);
        assert_eq!(occurrences, [Some(0), Some(0)], "同一具体路径的两次读取都必须保留");
        let trace = point.trace().as_ref().unwrap();
        let effects: Vec<_> =
            trace.events_with_guards_rev().filter(|(event, _)| matches!(event, Event::ReadReg(..))).collect();
        assert_eq!(effects.len(), 2);
        assert!(std::ptr::eq(effects[1].0, earlier.as_ref()));
        assert!(std::ptr::eq(effects[0].0, reads[1].as_ref()));
        assert!(effects.iter().all(|(_, condition)| *condition == Some(&guard)));
        solver.rollback_transaction(root);
    }
}

#[test]
fn slice_suffix_replays_definition_chain_without_eager_native_simplification() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let loc = SourceLoc::unknown();
    let mut receiver = Solver::<B64>::new(&ctx);
    let input = receiver.declare_const(Ty::BitVec(16), loc);
    let worker_ctx = Context::new(Config::new());
    let mut worker = Solver::from_checkpoint(&worker_ctx, receiver.arm_entry_checkpoint());
    let tx = worker.start_transaction();
    let arm = worker.new_logical_arm(None);
    let mut last = input;
    worker.with_logical_arm(arm, |solver| {
        for _ in 0..128 {
            last = solver.define_const(Bvadd(Box::new(Var(last)), Box::new(smtlib::bits64(1, 16))), loc);
        }
        solver.assert(Eq(Box::new(Var(last)), Box::new(smtlib::bits64(135, 16))));
    });
    let suffix = worker.export_slice_suffix();
    worker.rollback_transaction(tx);
    let tx = receiver.start_transaction();
    let owner = receiver.new_logical_arm(None);
    let before = AST_SIMPLIFY_CALLS.get();
    receiver.import_slice_suffix(owner, suffix);
    let calls = AST_SIMPLIFY_CALLS.get() - before;
    assert_eq!(calls, 0, "导入 128 项定义时的原生化简次数");
    let expected = Eq(Box::new(Var(input)), Box::new(smtlib::bits64(7, 16)));
    assert_eq!(receiver.check_sat_with(&expected, loc), SmtResult::Sat);
    assert_eq!(receiver.check_sat_with(&Not(Box::new(expected.clone())), loc), SmtResult::Unsat);
    receiver.rollback_transaction(tx);
    assert_eq!(receiver.check_sat_with(&Not(Box::new(expected)), loc), SmtResult::Sat);
}

#[test]
fn imported_error_leaves_share_remapped_payload_with_separate_guards() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let choice = solver.declare_const(Ty::Bool, loc);
    let root = solver.start_transaction();
    let owner = solver.new_logical_arm(None);
    let payload = Arc::new(Event::Branch { address: Val::I64(17) });
    let leaves = [Var(choice), Not(Box::new(Var(choice)))].map(|guard| {
        let item = ArmSuffixEvent {
            event: payload.clone(),
            guard: Some(EventGuard::new(guard.clone())),
            cycle: false,
            register_read_occurrence: None,
        };
        let mut reads = Vec::new();
        let (point, _) = solver.freeze_imported_error(owner, [item], [guard.clone()], &mut reads);
        assert!(reads.is_empty());
        (point, guard)
    });
    solver.rollback_transaction(root);
    for (point, guard) in leaves {
        let trace = point.trace().as_ref().unwrap();
        let (read, condition) =
            trace.events_with_guards_rev().find(|(e, _)| matches!(e, Event::Branch { .. })).unwrap();
        assert_eq!(condition, Some(&guard));
        assert!(std::ptr::eq(read, payload.as_ref()), "同一远端事件经重命名后应由所有错误叶共享");
    }
}

#[test]
fn imported_slice_keeps_event_shared_with_frozen_error_leaf() {
    configure_tastic(Tactic::Qfaufbv);
    let worker_ctx = Context::new(Config::new());
    let mut worker = Solver::<B64>::new(&worker_ctx);
    let tx = worker.start_transaction();
    let arm = worker.new_logical_arm(None);
    worker.with_logical_arm(arm, |worker| worker.add_event(Event::Branch { address: Val::I64(42) }));
    let leaf = worker.with_logical_arm(arm, |worker| worker.arm_error_snapshot(arm).0);
    let suffix = worker.export_slice_suffix();
    worker.rollback_transaction(tx);

    let ctx = Context::new(Config::new());
    let mut receiver = Solver::new(&ctx);
    let root = receiver.start_transaction();
    let owner = receiver.new_logical_arm(None);
    receiver.import_slice_suffix(owner, suffix);
    let source = leaf.trace().as_ref().as_ref().unwrap().local_events().next().unwrap();
    assert!(std::ptr::eq(source, receiver.transaction_events[0].as_ref()), "主迹应复用错误叶已持有的事件");
    receiver.rollback_transaction(root);
    assert!(matches!(source, Event::Branch { address: Val::I64(42) }));
}

#[test]
fn constraint_dag_compacts_guarded_prefix_and_keeps_events() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let g = solver.declare_const(Ty::Bool, info);
    let a = solver.declare_const(Ty::Bool, info);
    let b = solver.declare_const(Ty::Bool, info);
    let c = solver.declare_const(Ty::Bool, info);
    let checks = test_query_count();
    solver.assert(Var(c));
    assert_eq!(solver.native_assertion_asts().count(), 1);
    solver.start_transaction();
    solver.assert(Var(c));
    solver.start_transaction_with_guard(Some(Var(g)));
    for exp in [Var(a), Var(c), Var(a), Bool(true), Var(b)] {
        solver.assert(exp);
    }
    solver.commit_transaction();
    let pending = solver.transaction_assertions();
    assert_eq!(pending.len(), 1);
    let expected = Or(Box::new(Not(Box::new(Var(g)))), Box::new(And(Box::new(Var(a)), Box::new(Var(b)))));
    assert_eq!(pending[0].z3_ast, solver.translate_exp(&expected).z3_ast);
    assert_eq!(solver.transaction_events.len(), 6);
    solver.commit_transaction();
    let terms = solver.native_assertion_asts().collect::<Vec<_>>();
    assert_eq!(terms.len(), 2);
    assert_eq!(solver.trace.head.len(), 11);
    assert_eq!(test_query_count(), checks);

    let unoptimized = [Var(a), Var(c), Var(a), Bool(true), Var(b)].into_iter().fold(Var(c), |prefix, consequent| {
        let assertion = Or(Box::new(Not(Box::new(Var(g)))), Box::new(consequent));
        And(Box::new(prefix), Box::new(assertion))
    });
    let original = solver.translate_exp(&unoptimized);
    let optimized = unsafe { witness_shadow::owned_ast(&ctx, Z3_mk_and(ctx.z3_ctx, 2, terms.as_ptr())) };
    for (premise, conclusion) in [(&original, &optimized), (&optimized, &original)] {
        unsafe {
            let proof = new_z3_solver(ctx.z3_ctx, Tactic::Default.as_c_str(), None);
            Z3_solver_inc_ref(ctx.z3_ctx, proof);
            let counterexample = premise.mk_and(&conclusion.mk_not());
            Z3_solver_assert(ctx.z3_ctx, proof, counterexample.z3_ast);
            assert_eq!(Z3_solver_check(ctx.z3_ctx, proof), Z3_L_FALSE);
            Z3_solver_dec_ref(ctx.z3_ctx, proof);
        }
    }
}

#[test]
fn constraint_dag_keeps_distinct_binding_versions_and_active_guards() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let a = solver.declare_const(Ty::Bool, info);
    let b = solver.declare_const(Ty::Bool, info);
    let c = solver.declare_const(Ty::Bool, info);
    solver.assert(Var(a));
    solver.add(DefineConst(a, Var(b)));
    solver.assert(Var(a));
    assert_eq!(solver.native_assertion_asts().count(), 2);
    let arm = solver.start_transaction_with_guard(Some(Var(c)));
    assert_eq!(solver.native_assertion_asts().count(), 3);
    solver.rollback_transaction(arm);
    solver.assert(Var(c));
    assert_eq!(solver.native_assertion_asts().count(), 3);
    assert_eq!(solver.check_sat_with(&Not(Box::new(Var(c))), info), Unsat);
}

#[test]
fn constraint_dag_keeps_active_guard_after_compact_stable_prefix() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let premise = solver.declare_const(Ty::Bool, info);
    let guard = solver.declare_const(Ty::Bool, info);
    solver.assert(Var(premise));
    let arm = solver.start_transaction_with_guard(Some(Var(guard)));
    solver.assert(Var(guard));
    solver.assert(Var(guard));
    let pending = solver.transaction_assertions();
    let path_len = pending.len();
    assert_eq!(path_len, 1, "可撤销的原生臂条件不能覆盖缓冲断言");
    let target = solver.translate_exp(&Var(premise));
    let guards = solver.translate_exp(&Var(guard));
    let (complete, stable) = solver.region_query_complete(&[pending[0].z3_ast, target.z3_ast], Some(path_len));
    assert_eq!(stable, 2);
    assert_eq!(complete, [target.z3_ast, guards.z3_ast, guards.z3_ast, target.z3_ast]);
    solver.rollback_transaction(arm);
    assert_eq!(solver.check_sat_with(&Not(Box::new(Var(guard))), info), Sat);
}

#[test]
fn group_projection_shares_definitions_and_isolates_rebindings() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let bits = |n| Bits64(B64::new(n, 16));
    let input = solver.define_const(bits(1), loc);
    solver.start_transaction();
    let left = solver.new_logical_arm(None);
    let right = solver.new_logical_arm(None);
    let mut last = input;
    for _ in 0..130 {
        last = solver.define_const(Bvadd(Box::new(Var(last)), Box::new(bits(1))), loc);
    }
    let tx = solver.start_transaction();
    solver.add(DefineConst(input, bits(42)));
    solver.add_event(Event::Instr(Val::I64(99)));
    solver.rollback_transaction(tx);
    solver.add(DefineConst(input, bits(7)));
    solver.with_logical_arm(left, |s| s.add_event(Event::Instr(Val::I64(10))));
    solver.with_logical_arm(right, |s| s.add_event(Event::Instr(Val::I64(20))));
    let before = smtlib::EXP_CLONES.get();
    let groups =
        solver.commit_region_groups(&[left, right], &crate::executor::stats::ExecutionStats::new(false)).unwrap();
    let mut points = Vec::new();
    for group in groups {
        solver.select_region_group(group);
        let point = solver.region_group_checkpoint();
        assert!(Arc::ptr_eq(&point.trace, &solver.trace().tail), "组迹封存后不能再派发空片段");
        points.push(point);
        solver.add_event(Event::Instr(Val::I64(30)));
        let extended = solver.region_group_checkpoint();
        assert!(matches!(extended.trace().as_ref().unwrap().events_rev().next(), Some(Event::Instr(Val::I64(30)))));
    }
    assert_eq!(smtlib::EXP_CLONES.get() - before, 0, "投影和检查点不得深拷贝公共定义");
    let mut addresses = Vec::new();
    for (point, expected) in points.iter().zip([10, 20]) {
        let trace = point.trace().as_ref().unwrap();
        let instructions: Vec<_> = trace
            .events_rev()
            .filter_map(|event| match event {
                Event::Instr(Val::I64(n)) => Some(*n),
                _ => None,
            })
            .collect();
        assert_eq!(instructions, [expected]);
        addresses.push(trace.events_rev().find(|e| e.defines() == Some(last)).unwrap() as *const _);
        let mut replay = Solver::from_checkpoint(&ctx, point.clone());
        assert_eq!(replay.structural_i128(input), Some(7));
        assert_eq!(replay.structural_i128(last), Some(131));
    }
    assert_eq!(addresses[0], addresses[1]);

    let worker = Context::new(Config::new());
    let mut replay = ArmReplay::new(&worker);
    let visits = [0, 1, 0, 0].map(|index| {
        let (restored, visited) = replay.restore(points[index].clone());
        assert_eq!(restored.structural_i128(input), Some(7));
        assert_eq!(restored.structural_i128(last), Some(131));
        replay.finish();
        visited
    });
    assert_eq!(visits, [133, 1, 1, 0]);
}
