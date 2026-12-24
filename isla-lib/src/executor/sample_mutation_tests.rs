use super::*;
use crate::smt::{
    smtlib::{bits64, Ty},
    Config, Context,
};

#[test]
fn mutation_enum_keeps_allowed_domain_and_selects_deterministically() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut shared = SharedState::empty(crate::ir::Symtab::new());
    let name = shared.symtab.intern("zPrivilege");
    let members = ["zUser", "zSupervisor", "zMachine"].map(|n| shared.symtab.intern(n));
    shared.type_info.enums.insert(name, members.to_vec());
    for (index, member) in members.iter().enumerate() {
        shared.type_info.enum_members.insert(*member, (index, members.len(), name));
    }
    for neighbor in [false, true] {
        let run = || {
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            let id = solver.get_enum(name, members.len());
            let privilege = solver.declare_const(Ty::Enum(id), SourceLoc::unknown());
            let machine = crate::smt::EnumMember { enum_id: id, member: 2 };
            let allowed = Exp::Neq(Box::new(Exp::Var(privilege)), Box::new(Exp::Enum(machine)));
            solver.assert(allowed.clone());
            let guard = if neighbor {
                Exp::Eq(Box::new(Exp::Var(privilege)), Box::new(Exp::Enum(id.first_member())))
            } else {
                allowed
            };
            let guard = solver.define_const(guard, SourceLoc::unknown());
            let records = vec![super::tests::judge_record(4, guard)];
            let path = SamplePath {
                terminal: Default::default(),
                pre: BTreeMap::from([("cur_privilege".into(), Val::Symbolic(privilege))]),
                post: BTreeMap::new(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
            };
            assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
            let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, Some(0)).unwrap();
            parent.pre_registers.insert("cur_privilege".into(), json!({"enum":"User"}));
            let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
            let target = if neighbor { "0" } else { "1" };
            let changed = mutator
                .generate(&path, &mut solver, &shared, &parent, target, neighbor, &mut || 1)
                .unwrap()
                .expect("允许集合中的另一成员必须可生成");
            assert_eq!(changed.sample.pre_registers["cur_privilege"], json!({"enum":"Supervisor"}));
            let judged =
                path.judge(&mut solver, &shared, &changed.sample, &records, 1, |_, _| Ok(())).unwrap().unwrap();
            assert_eq!(judged.guard_vector, target);
            assert!(mutator
                .generate(&path, &mut solver, &shared, &parent, target, neighbor, &mut || 1)
                .unwrap()
                .is_none());
            let history = mutator.into_history();
            let supervisor = crate::smt::EnumMember { enum_id: id, member: 1 };
            assert_eq!(history.projections(target), [Box::from([(Exp::Enum(supervisor), true)])]);
            serde_json::to_value(changed.sample).unwrap()
        };
        assert_eq!(run(), run());
    }
}

#[test]
fn mutation_a_blocks_previous_values_and_keeps_the_class() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    solver.assert_eq(Exp::Extract(7, 2, Box::new(Exp::Var(x))), bits64(0, 6));
    let unused = solver.declare_bitvector(64, SourceLoc::unknown());
    let encoding = solver.define_bitvector(Exp::ZeroExtend(8, Box::new(Exp::Var(x))), SourceLoc::unknown());
    let g = solver.define_const(
        Exp::Eq(Box::new(Exp::Extract(0, 0, Box::new(Exp::Var(x)))), Box::new(bits64(1, 1))),
        SourceLoc::unknown(),
    );
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([
            ("x".into(), Val::Symbolic(x)),
            ("unused".into(), Val::Symbolic(unused)),
            ("$encoding".into(), Val::Symbolic(encoding)),
        ]),
        post: BTreeMap::new(),
        result: Val::Unit,
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, Some(0)).unwrap();
    parent.pre_registers.insert("x".into(), json!({"bits":"00000001"}));
    parent.pre_registers.insert("$encoding".into(), json!({"bits":"0000000000000001"}));
    parent
        .pre_registers
        .insert("unused".into(), json!({"bits":"0000000000000000000000000000000000000000000000000000000000000000"}));
    let records = vec![super::tests::judge_record(4, g)];
    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    let mut random = || 0x34567890abcdef12;
    let changed = mutator.generate(&path, &mut solver, &shared, &parent, "1", false, &mut random).unwrap().unwrap();
    assert_eq!(changed.sample.pre_registers["x"], json!({"bits":"00000011"}));
    assert_eq!(changed.sample.pre_registers["$encoding"], json!({"bits":"0000000000000011"}));
    assert_eq!(
        changed.changes.iter().map(|change| change["field"].as_str().unwrap()).collect::<Vec<_>>(),
        ["pre.x"],
        "类内变异只记录使用中的前态寄存器 x"
    );
    assert_eq!(
        changed.sample.pre_registers["unused"], parent.pre_registers["unused"],
        "不能用未使用寄存器制造取值多样性"
    );
    assert!(mutator.generate(&path, &mut solver, &shared, &parent, "1", false, &mut random).unwrap().is_none());
    assert_eq!(solver.transaction_depth(), 0);
    assert!(mutator.profile.queries > 0);
    assert!(mutator.profile.query_seconds <= mutator.profile.total_seconds);
}

#[test]
fn mutation_历史增量阻断不污染父本与其他目标类() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let loc = SourceLoc::unknown();
    let payload = solver.declare_bitvector(3, loc);
    let flag = solver.declare_const(Ty::Bool, loc);
    let records = vec![super::tests::judge_record(0, flag)];
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("flag".into(), Val::Symbolic(flag)), ("data".into(), Val::Symbolic(payload))]),
        post: BTreeMap::new(),
        result: Val::Symbolic(payload),
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    assert!(sat(&mut solver).unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
    parent.pre_registers.insert("data".into(), json!({"bits":"000"}));
    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    let mut seen = BTreeSet::new();
    for round in 0..8 {
        for target in ["0", "1"] {
            parent.pre_registers.insert("flag".into(), json!({"bool":target == "1"}));
            let changed = mutator.generate(&path, &mut solver, &shared, &parent, target, false, &mut || 0).unwrap();
            assert_eq!(changed.is_none(), round == 7);
            if let Some(changed) = changed {
                assert_eq!(changed.sample.pre_registers["flag"], json!({"bool":target == "1"}));
                let data = changed.sample.pre_registers["data"]["bits"].as_str().unwrap();
                assert_ne!(data, "000");
                assert!(seen.insert((target, data.to_owned())));
                assert_eq!(path.check(&mut solver, &shared, &changed.sample).unwrap(), Some(true));
            }
        }
    }
    assert_eq!(seen.len(), 14);
    assert_eq!(solver.transaction_depth(), 0);
}

#[test]
fn mutation_异宽守卫分支按位宽分别阻断() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let loc = SourceLoc::unknown();
    let guard = solver.declare_const(Ty::Bool, loc);
    let short = solver.declare_bitvector(4, loc);
    let long = solver.declare_bitvector(8, loc);
    solver.assert_eq(Exp::Var(short), bits64(1, 4));
    solver.assert_eq(Exp::Var(long), bits64(1, 8));
    let value = Val::Guarded(guard, Box::new((Val::Symbolic(short), Val::Symbolic(long))));
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("data".into(), value.clone())]),
        post: BTreeMap::new(),
        result: value,
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    assert!(sat(&mut solver).unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
    parent.pre_registers.insert("data".into(), json!({"bits":"00000001"}));
    let mut mutator = mutation::PathMutator::new(&path, &solver, &[]).unwrap();
    for expected in ["0001", "00000001"] {
        let changed = mutator.generate(&path, &mut solver, &shared, &parent, "", false, &mut || 1).unwrap().unwrap();
        assert_eq!(changed.sample.pre_registers["data"], json!({"bits":expected}));
        assert_eq!(changed.sample.result, json!({"bits":expected}));
        parent = changed.sample;
    }
    assert!(mutator.generate(&path, &mut solver, &shared, &parent, "", false, &mut || 1).unwrap().is_none());
}

#[test]
fn mutation_未证明和超时后重试保留历史且不跳过候选() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let x = solver.declare_bitvector(2, SourceLoc::unknown());
    solver.assert(Exp::Neq(Box::new(Exp::Var(x)), Box::new(bits64(3, 2))));
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(x))]),
        post: BTreeMap::new(),
        result: Val::Symbolic(x),
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    assert!(sat(&mut solver).unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
    parent.pre_registers.insert("x".into(), json!({"bits":"00"}));
    let mut mutator = mutation::PathMutator::new(&path, &solver, &[]).unwrap();
    let mut generate =
        |solver: &mut Solver<B64>| mutator.generate(&path, solver, &shared, &parent, "", false, &mut || 1);
    assert_eq!(generate(&mut solver).unwrap().unwrap().sample.pre_registers["x"], json!({"bits":"01"}));
    let failed = solver.with_deferred_region_queries(&mut generate);
    assert!(matches!(failed, Err(ExecError::Unproven(_))));
    assert_eq!(solver.transaction_depth(), 0);
    // 父本绑定成功后，让第一条带历史阻断的候选查询超时。
    let failed = crate::smt::test_queries::with_query_failures(&["general"], "timeout", || generate(&mut solver));
    assert!(matches!(failed, Err(ExecError::Smt(crate::error::SmtError::Z3Timeout(_)))));
    assert_eq!(solver.transaction_depth(), 0);
    assert_eq!(generate(&mut solver).unwrap().unwrap().sample.pre_registers["x"], json!({"bits":"10"}));
    assert!(generate(&mut solver).unwrap().is_none());
}

#[test]
#[should_panic(expected = "变异器必须复用创建时的求解器")]
fn mutation_拒绝同一上下文中的其他求解器() {
    reject_different_solver(false);
}

fn reject_different_solver(rebuild_context: bool) {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let x = solver.declare_bitvector(1, SourceLoc::unknown());
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(x))]),
        post: BTreeMap::new(),
        result: Val::Symbolic(x),
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    assert!(sat(&mut solver).unwrap());
    let parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
    let mut mutator = mutation::PathMutator::new(&path, &solver, &[]).unwrap();
    let mut moved = solver;
    mutator.generate(&path, &mut moved, &shared, &parent, "", false, &mut || 1).unwrap().unwrap();
    let point = crate::smt::checkpoint(&mut moved);
    drop(moved);
    let context = if rebuild_context {
        drop(context);
        Context::new(Config::new())
    } else {
        context
    };
    let mut other = Solver::from_checkpoint(&context, point);
    mutator.generate(&path, &mut other, &shared, &parent, "", false, &mut || 1).unwrap();
}

#[test]
fn mutation_a_mutates_an_active_boolean_field() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let x = solver.declare_bitvector(1, SourceLoc::unknown());
    let guard = solver.define_const(
        Exp::Or(Box::new(Exp::Eq(Box::new(Exp::Var(x)), Box::new(bits64(1, 1)))), Box::new(Exp::Var(flag))),
        SourceLoc::unknown(),
    );
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("flag".into(), Val::Symbolic(flag)), ("x".into(), Val::Symbolic(x))]),
        post: BTreeMap::new(),
        result: Val::Unit,
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let records = vec![super::tests::judge_record(4, guard)];
    let transaction = solver.start_transaction_with_guard(Some(Exp::Bool(true)));
    solver.assert(Exp::Eq(Box::new(Exp::Var(x)), Box::new(bits64(1, 1))));
    solver.assert(Exp::Var(flag));
    assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    let parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, Some(0)).unwrap();
    solver.rollback_transaction(transaction);
    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    let mut calls = 0;

    let changed = mutator
        .generate(&path, &mut solver, &shared, &parent, "1", false, &mut || {
            calls += 1;
            (calls == 1).then_some(u64::MAX).unwrap_or(0)
        })
        .unwrap()
        .expect("活动布尔字段的类内候选必须可生成");

    assert_eq!(changed.sample.pre_registers["flag"], json!({"bool":false}));
    assert_eq!(changed.changes[0]["field"], "pre.flag");
    let judged = path.judge(&mut solver, &shared, &changed.sample, &records, 1, |_, _| Ok(())).unwrap().unwrap();
    assert_eq!(judged.guard_vector, "1");
}

#[test]
fn mutation_recurses_through_symbolic_ctor_and_guarded_pre_state() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut shared = SharedState::empty(crate::ir::Symtab::new());
    let left = shared.symtab.intern("zleft");
    let right = shared.symtab.intern("zright");
    let tag = solver.declare_const(crate::ir::Name::smt_ty(), SourceLoc::unknown());
    let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let ctor_payload = solver.declare_bitvector(8, SourceLoc::unknown());
    let guarded_payload = solver.declare_bitvector(8, SourceLoc::unknown());
    let plain = solver.declare_bitvector(8, SourceLoc::unknown());
    solver.assert(Exp::Eq(Box::new(Exp::Var(tag)), Box::new(left.to_smt())));
    solver.assert(Exp::Var(guard));
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([
            (
                "conditional".into(),
                Val::Guarded(guard, Box::new((Val::Symbolic(guarded_payload), Val::Bits(B64::zeros(8))))),
            ),
            (
                "instruction".into(),
                Val::SymbolicCtor(
                    tag,
                    [(left, Val::Symbolic(ctor_payload)), (right, Val::Bits(B64::zeros(8)))].into_iter().collect(),
                ),
            ),
            ("plain".into(), Val::Symbolic(plain)),
        ]),
        post: BTreeMap::new(),
        result: Val::Vector(vec![Val::Symbolic(ctor_payload), Val::Symbolic(guarded_payload), Val::Symbolic(plain)]),
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    let parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, Some(0)).unwrap();
    let mut mutator = mutation::PathMutator::new(&path, &solver, &[]).unwrap();

    let mut constructor_random = [2, 0].into_iter();
    let constructor = mutator
        .generate(&path, &mut solver, &shared, &parent, "", false, &mut || {
            constructor_random.next().unwrap_or(u64::MAX)
        })
        .unwrap()
        .expect("SymbolicCtor 的活动构造子载荷必须可变异");
    assert_eq!(constructor.changes[0]["field"], format!("pre.instruction.{left}"));

    let mut guarded_random = [2, 1].into_iter();
    let guarded = mutator
        .generate(&path, &mut solver, &shared, &parent, "", false, &mut || guarded_random.next().unwrap_or(u64::MAX))
        .unwrap()
        .expect("Guarded 的活动分支载荷必须可变异");
    assert_eq!(guarded.changes[0]["field"], "pre.conditional");

    let mut plain_random = [0, 1].into_iter();
    let plain = mutator
        .generate(&path, &mut solver, &shared, &parent, "", false, &mut || plain_random.next().unwrap_or(u64::MAX))
        .unwrap()
        .expect("含复合前态的样本仍必须可变异普通字段");
    assert_eq!(plain.changes[0]["field"], "pre.plain");
}

#[test]
fn mutation_a_allows_new_input_with_a_historical_field_value() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(1, SourceLoc::unknown());
    let y = solver.declare_bitvector(1, SourceLoc::unknown());
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(x)), ("y".into(), Val::Symbolic(y))]),
        post: BTreeMap::new(),
        result: Val::Vector(vec![Val::Symbolic(x), Val::Symbolic(y)]),
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let parent = |x_value, y_value, solver: &mut Solver<B64>| {
        let transaction = solver.start_transaction_with_guard(Some(Exp::Bool(true)));
        solver.assert(Exp::Eq(Box::new(Exp::Var(x)), Box::new(bits64(x_value, 1))));
        solver.assert(Exp::Eq(Box::new(Exp::Var(y)), Box::new(bits64(y_value, 1))));
        assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
        let sample = path.materialize(&mut Model::new(solver), &shared, "merge", 1, Some(0)).unwrap();
        solver.rollback_transaction(transaction);
        sample
    };
    let mut mutator = mutation::PathMutator::new(&path, &solver, &[]).unwrap();
    let mut random = || u64::MAX;
    let first_parent = parent(0, 0, &mut solver);
    let first = mutator
        .generate(&path, &mut solver, &shared, &first_parent, "", false, &mut random)
        .unwrap()
        .expect("必须先记录历史完整输入");
    assert_eq!(first.sample.pre_registers["x"], json!({"bits":"1"}));
    assert_eq!(first.sample.pre_registers["y"], json!({"bits":"0"}));

    let second_parent = parent(0, 1, &mut solver);
    let second = mutator
        .generate(&path, &mut solver, &shared, &second_parent, "", false, &mut random)
        .unwrap()
        .expect("与历史字段值相同但完整输入全新的候选必须可生成");
    assert_eq!(second.sample.pre_registers["x"], json!({"bits":"1"}));
    assert_eq!(second.sample.pre_registers["y"], json!({"bits":"1"}));
}

#[test]
fn mutation_a_releases_unseen_when_fixed_bits_leave_no_unseen_value() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(16, SourceLoc::unknown());
    let y = solver.declare_bitvector(1, SourceLoc::unknown());
    let guard = solver.define_const(
        Exp::Eq(Box::new(Exp::Extract(0, 0, Box::new(Exp::Var(x)))), Box::new(bits64(1, 1))),
        SourceLoc::unknown(),
    );
    for bit in 1..7 {
        solver.assert(Exp::Eq(Box::new(Exp::Extract(bit, bit, Box::new(Exp::Var(x)))), Box::new(bits64(0, 1))));
    }
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(x)), ("y".into(), Val::Symbolic(y))]),
        post: BTreeMap::new(),
        result: Val::Vector(vec![Val::Symbolic(x), Val::Symbolic(y)]),
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let parent = |x_value, y_value, solver: &mut Solver<B64>| {
        let transaction = solver.start_transaction_with_guard(Some(Exp::Bool(true)));
        solver.assert(Exp::Eq(Box::new(Exp::Var(x)), Box::new(bits64(x_value, 16))));
        solver.assert(Exp::Eq(Box::new(Exp::Var(y)), Box::new(bits64(y_value, 1))));
        assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
        let sample = path.materialize(&mut Model::new(solver), &shared, "merge", 1, Some(0)).unwrap();
        solver.rollback_transaction(transaction);
        sample
    };
    let records = vec![super::tests::judge_record(4, guard)];
    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    let first_parent = parent(1, 0, &mut solver);
    let mut first_random = [2, 1, 1].into_iter();
    let first = mutator
        .generate(&path, &mut solver, &shared, &first_parent, "1", false, &mut || first_random.next().unwrap_or(1))
        .unwrap()
        .expect("必须先记录低字节为 1 的历史输入");
    assert_eq!(first.sample.pre_registers["y"], json!({"bits":"0"}));

    let second_parent = parent(1, 1, &mut solver);
    let mut second_random = [2, 1, 1].into_iter();
    let second = mutator
        .generate(&path, &mut solver, &shared, &second_parent, "1", false, &mut || second_random.next().unwrap_or(1))
        .unwrap()
        .expect("完整输入未见时，unseen 无解必须回退而不能丢弃候选");
    assert_eq!(second.sample.pre_registers["y"], json!({"bits":"1"}));
}

#[test]
fn mutation_b_switches_symbolic_ctor_without_fixing_inactive_parent_payload() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut shared = SharedState::empty(crate::ir::Symtab::new());
    let left = shared.symtab.intern("zleft");
    let right = shared.symtab.intern("zright");
    let tag = solver.declare_const(crate::ir::Name::smt_ty(), SourceLoc::unknown());
    let left_payload = solver.declare_bitvector(8, SourceLoc::unknown());
    let right_payload = solver.declare_bitvector(8, SourceLoc::unknown());
    let guard = solver.define_const(Exp::Eq(Box::new(Exp::Var(tag)), Box::new(right.to_smt())), SourceLoc::unknown());
    solver.assert(Exp::Or(
        Box::new(Exp::Neq(Box::new(Exp::Var(tag)), Box::new(left.to_smt()))),
        Box::new(Exp::Eq(Box::new(Exp::Var(left_payload)), Box::new(bits64(0, 8)))),
    ));
    solver.assert(Exp::Or(
        Box::new(Exp::Neq(Box::new(Exp::Var(tag)), Box::new(right.to_smt()))),
        Box::new(Exp::Eq(Box::new(Exp::Var(left_payload)), Box::new(bits64(1, 8)))),
    ));
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([(
            "instruction".into(),
            Val::SymbolicCtor(
                tag,
                [(left, Val::Symbolic(left_payload)), (right, Val::Symbolic(right_payload))].into_iter().collect(),
            ),
        )]),
        post: BTreeMap::new(),
        result: Val::SymbolicCtor(
            tag,
            [(left, Val::Symbolic(left_payload)), (right, Val::Symbolic(right_payload))].into_iter().collect(),
        ),
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let transaction = solver.start_transaction_with_guard(Some(Exp::Bool(true)));
    solver.assert(Exp::Eq(Box::new(Exp::Var(tag)), Box::new(left.to_smt())));
    assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    let parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, Some(0)).unwrap();
    solver.rollback_transaction(transaction);
    let records = vec![super::tests::judge_record(4, guard)];
    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    let changed = mutator
        .generate(&path, &mut solver, &shared, &parent, "1", true, &mut || 0)
        .unwrap()
        .expect("切换构造子必须可生成");
    let judged = path.judge(&mut solver, &shared, &changed.sample, &records, 1, |_, _| Ok(())).unwrap().unwrap();
    assert_eq!(judged.guard_vector, "1");
    assert!(changed.changes.iter().any(|change| change["field"] == "pre.instruction.tag"));
}

#[test]
fn mutation_a_deduplicates_guarded_equal_output_values() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let left = solver.declare_bitvector(8, SourceLoc::unknown());
    let right = solver.declare_bitvector(8, SourceLoc::unknown());
    solver.assert(Exp::Eq(Box::new(Exp::Var(left)), Box::new(bits64(0, 8))));
    solver.assert(Exp::Eq(Box::new(Exp::Var(right)), Box::new(bits64(0, 8))));
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([(
            "conditional".into(),
            Val::Guarded(guard, Box::new((Val::Symbolic(left), Val::Symbolic(right)))),
        )]),
        post: BTreeMap::new(),
        result: Val::Guarded(guard, Box::new((Val::Symbolic(left), Val::Symbolic(right)))),
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let parent = |guard_value, solver: &mut Solver<B64>| {
        let transaction = solver.start_transaction_with_guard(Some(Exp::Bool(true)));
        solver.assert(if guard_value { Exp::Var(guard) } else { Exp::Not(Box::new(Exp::Var(guard))) });
        assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
        let sample = path.materialize(&mut Model::new(solver), &shared, "merge", 1, Some(0)).unwrap();
        solver.rollback_transaction(transaction);
        sample
    };
    let mut mutator = mutation::PathMutator::new(&path, &solver, &[]).unwrap();
    let false_parent = parent(false, &mut solver);
    let mut first_random = [2, 1, 0].into_iter();
    mutator
        .generate(&path, &mut solver, &shared, &false_parent, "", false, &mut || first_random.next().unwrap_or(0))
        .unwrap()
        .expect("必须先记录 Guarded 的另一侧相同输出");
    let true_parent = parent(true, &mut solver);
    let mut second_random = [2, 1, 0].into_iter();
    assert!(
        mutator
            .generate(&path, &mut solver, &shared, &true_parent, "", false, &mut || second_random.next().unwrap_or(0))
            .unwrap()
            .is_none(),
        "仅翻转 Guarded 守卫而输出仍为 0 的候选必须排重"
    );
}

#[test]
fn mutation_b_opens_only_bits_related_to_different_guards() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let g = solver.define_const(
        Exp::Eq(Box::new(Exp::Extract(0, 0, Box::new(Exp::Var(x)))), Box::new(bits64(1, 1))),
        SourceLoc::unknown(),
    );
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(x))]),
        post: BTreeMap::new(),
        result: Val::Unit,
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, Some(0)).unwrap();
    parent.pre_registers.insert("x".into(), json!({"bits":"10100101"}));
    let records = vec![super::tests::judge_record(4, g)];
    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    let changed = mutator.generate(&path, &mut solver, &shared, &parent, "0", true, &mut || u64::MAX).unwrap().unwrap();
    assert_eq!(mutator.profile.fixed_buckets, 1, "邻类变异固定的桶数");
    assert_eq!(changed.sample.pre_registers["x"]["bits"], "10100100");
    assert_eq!(solver.transaction_depth(), 0);
    assert!(
        mutator.generate(&path, &mut solver, &shared, &parent, "0", true, &mut || 0).unwrap().is_none(),
        "有限邻类空间耗尽必须显式返回"
    );
}

#[test]
fn mutation_b_preserves_a_coupled_unchanged_guard() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let y = solver.declare_bitvector(8, SourceLoc::unknown());
    let first = solver.define_const(
        Exp::Eq(Box::new(Exp::Extract(0, 0, Box::new(Exp::Var(x)))), Box::new(bits64(1, 1))),
        SourceLoc::unknown(),
    );
    let second = solver.define_const(Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Var(y))), SourceLoc::unknown());
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(x)), ("y".into(), Val::Symbolic(y))]),
        post: BTreeMap::new(),
        result: Val::Unit,
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, Some(0)).unwrap();
    for name in ["x", "y"] {
        parent.pre_registers.insert(name.into(), json!({"bits":"00000001"}));
    }
    let records = vec![super::tests::judge_record(4, first), super::tests::judge_record(5, second)];
    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    // 11 -> 01 只改变第一个守卫，但保持 x == y 也要求放开 y。
    let changed = mutator
        .generate(&path, &mut solver, &shared, &parent, "01", true, &mut || 0)
        .unwrap()
        .expect("不能把可行邻类误判为耗尽");
    assert_eq!(changed.sample.pre_registers["x"], json!({"bits":"00000000"}));
    assert_eq!(changed.sample.pre_registers["y"], json!({"bits":"00000000"}));
    let judged = path.judge(&mut solver, &shared, &changed.sample, &records, 1, |_, _| Ok(())).unwrap().unwrap();
    assert_eq!(judged.guard_vector, "01");
}

#[test]
fn dag_export_keeps_definition_order_guards_and_state_references() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let y = solver.define_const(Exp::Not(Box::new(Exp::Var(x))), SourceLoc::unknown());
    solver.assert(Exp::Var(y));
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("flag".into(), Val::Symbolic(x))]),
        post: BTreeMap::from([("flag".into(), Val::Symbolic(y))]),
        result: Val::Bool(true),
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let records = vec![super::tests::judge_record(10, y)];
    let value = path.export_dag(&solver, &shared, &records, 42);
    let reread: Value = serde_json::from_slice(&serde_json::to_vec(&value).unwrap()).unwrap();
    assert_eq!(reread, value);
    assert_eq!(reread["guards"].as_array().unwrap().len(), 1);
    let definitions = reread["definitions"].as_array().unwrap();
    assert_eq!(
        definitions.iter().map(|d| d["kind"].as_str().unwrap()).collect::<Vec<_>>(),
        vec!["declare_const", "define_const", "assert"]
    );
    assert_eq!(reread["state"]["pre"]["flag"]["symbol"], format!("v{x}"));
    assert_eq!(reread["state"]["post"]["flag"]["symbol"], format!("v{y}"));
}

#[cfg(feature = "fuzz-structured-mut")]
#[test]
fn mutation_prefers_same_width_cross_field_aliasing() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let a = solver.declare_bitvector(64, SourceLoc::unknown());
    let b = solver.declare_bitvector(64, SourceLoc::unknown());
    let sum = solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(a)), Box::new(Exp::Var(b))), SourceLoc::unknown());
    let g = solver.define_const(Exp::Neq(Box::new(Exp::Var(sum)), Box::new(bits64(0, 64))), SourceLoc::unknown());
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("a".into(), Val::Symbolic(a)), ("b".into(), Val::Symbolic(b))]),
        post: BTreeMap::from([("out".into(), Val::Symbolic(sum))]),
        result: Val::Unit,
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, Some(0)).unwrap();
    parent.pre_registers.insert("a".into(), json!({"bits": format!("{:064b}", 0x0000_0000_0000_0001u64)}));
    parent.pre_registers.insert("b".into(), json!({"bits": format!("{:064b}", 0x1234_5678_9abc_def0u64)}));
    let records = vec![super::tests::judge_record(4, g)];
    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    let mut state = 1u64;
    let mut saw_alias = false;
    for _ in 0..80 {
        let mut rng = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            state ^ (state >> 32)
        };
        let Some(changed) = mutator.generate(&path, &mut solver, &shared, &parent, "1", false, &mut rng).unwrap()
        else {
            break;
        };
        if changed.sample.pre_registers["a"] == changed.sample.pre_registers["b"] {
            saw_alias = true;
            break;
        }
    }
    assert!(saw_alias, "整字段跨字段别名变异应在有限步内命中 a == b");
}

#[cfg(feature = "fuzz-structured-mut")]
#[test]
fn mutation_prefers_structural_boundary_bitvectors() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(64, SourceLoc::unknown());
    let g = solver.define_const(Exp::Neq(Box::new(Exp::Var(x)), Box::new(bits64(0x1234, 64))), SourceLoc::unknown());
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(x))]),
        post: BTreeMap::from([("out".into(), Val::Symbolic(x))]),
        result: Val::Unit,
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, Some(0)).unwrap();
    parent.pre_registers.insert("x".into(), json!({"bits": format!("{:064b}", 0x1122_3344_5566_7788u64)}));
    let records = vec![super::tests::judge_record(4, g)];
    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    let mut state = 7u64;
    let boundaries = [
        format!("{:064b}", 0u64),
        format!("{:064b}", 1u64),
        format!("{:064b}", u64::MAX),
        format!("{:064b}", 1u64 << 63),
        format!("{:064b}", (1u64 << 63) - 1),
    ];
    let mut saw_boundary = false;
    for _ in 0..80 {
        let mut rng = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            state ^ (state >> 32)
        };
        let Some(changed) = mutator.generate(&path, &mut solver, &shared, &parent, "1", false, &mut rng).unwrap()
        else {
            break;
        };
        if let Some(bits) = changed.sample.pre_registers["x"]["bits"].as_str() {
            if boundaries.iter().any(|b| b == bits) {
                saw_boundary = true;
                break;
            }
        }
    }
    assert!(saw_boundary, "结构化边界变异应在有限步内命中经典 64 位边界值");
}

#[cfg(any(not(feature = "fuzz-structured-mut"), feature = "fuzz-ablation"))]
#[test]
fn mutation_without_structured_mut_restores_byte_window_only_path() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(64, SourceLoc::unknown());
    let g = solver.define_const(Exp::Neq(Box::new(Exp::Var(x)), Box::new(bits64(0x1234, 64))), SourceLoc::unknown());
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(x))]),
        post: BTreeMap::from([("out".into(), Val::Symbolic(x))]),
        result: Val::Unit,
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, Some(0)).unwrap();
    let base_val = 0x1122_3344_5566_7788u64;
    parent.pre_registers.insert("x".into(), json!({"bits": format!("{base_val:064b}")}));
    let records = vec![super::tests::judge_record(4, g)];
    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    #[cfg(feature = "fuzz-ablation")]
    {
        mutator.structured_bitvec = false;
    }
    let mut state = 7u64;
    for step in 0..16 {
        let mut rng = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            state ^ (state >> 32)
        };
        let changed = mutator.generate(&path, &mut solver, &shared, &parent, "1", false, &mut rng).unwrap().unwrap();
        let bits_str = changed.sample.pre_registers["x"]["bits"].as_str().unwrap();
        let val = u64::from_str_radix(bits_str, 2).unwrap();
        let diff = val ^ base_val;
        assert_ne!(diff, 0, "step {step} 必须产生变化");
        // 关闭结构化变异后，64 位字段只能修改单个 8 位字节窗口，不得跨多字节跳变。
        let changed_bytes = (0..8).filter(|byte| ((diff >> (byte * 8)) & 0xff) != 0).count();
        assert_eq!(changed_bytes, 1, "step {step}: diff={diff:#018x} 不应跨越多个字节窗口");
    }
}

fn two_bit_fixture<B: BV>() -> (SamplePath<B>, SharedState<'static, B>, Sample, crate::smt::Checkpoint<B>) {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B>::new(&context);
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let x = solver.declare_bitvector(2, SourceLoc::unknown());
    solver.assert(Exp::Neq(Box::new(Exp::Var(x)), Box::new(bits64(3, 2))));
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(x))]),
        post: BTreeMap::new(),
        result: Val::Symbolic(x),
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    assert!(sat(&mut solver).unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
    parent.pre_registers.insert("x".into(), json!({"bits":"00"}));
    let point = crate::smt::checkpoint(&mut solver);
    drop(solver);
    drop(context);
    (path, shared, parent, point)
}

#[test]
fn mutation_idle_preference_never_excludes_remaining_values() {
    let (path, shared, parent, checkpoint) = two_bit_fixture::<B64>();
    let context = Context::new(Config::new());
    let mut solver = Solver::from_checkpoint(&context, checkpoint);
    let mut mutator = mutation::PathMutator::new(&path, &solver, &[]).unwrap();
    let Val::Symbolic(x) = path.pre["x"] else { unreachable!() };
    mutator.witness_preference = Some(Exp::Eq(Box::new(Exp::Var(x)), Box::new(bits64(2, 2))));
    for expected in [Some("10"), Some("01"), None] {
        let changed = mutator.generate(&path, &mut solver, &shared, &parent, "", false, &mut || 1).unwrap();
        assert_eq!(changed.map(|m| m.sample.result), expected.map(|bits| json!({"bits":bits})));
        assert_eq!(solver.transaction_depth(), 0);
    }
}

fn two_bit_replay<B: BV>() {
    let (path, shared, parent, point) = two_bit_fixture::<B>();
    let mut config = Config::new();
    config.solver_options.memory.cache_jobs = 0;
    let mut managed = crate::smt::ManagedContext::new(config);
    let mut history = mutation::MutationHistory::default();
    for expected in [Some("01"), Some("10"), None] {
        managed.with_solver(&point, |solver| {
            let mut mutator =
                mutation::PathMutator::from_history(&path, solver, &[], std::mem::take(&mut history)).unwrap();
            let outcome = mutator.generate_with_reason(&path, solver, &shared, &parent, "", false, &mut || 1).unwrap();
            history = mutator.into_history();
            match outcome {
                mutation::MutationOutcome::Mutated(changed) => {
                    let value = json!({"bits":expected.unwrap()});
                    assert_eq!(changed.sample.pre_registers["x"], value);
                    assert_eq!(changed.sample.result, value);
                }
                mutation::MutationOutcome::Exhausted(reason) => {
                    assert_eq!(expected, None);
                    assert_eq!(reason, mutation::ExhaustionReason::HistoryExhausted);
                }
            }
        });
    }
}

#[test]
fn mutation_每次轮换后重建历史与异宽守卫() {
    use crate::bitvector::b129::B129;
    two_bit_replay::<B64>();
    two_bit_replay::<B129>();
    guarded_replay::<B64>(8);
    guarded_replay::<B129>(8);
    guarded_replay::<B129>(65);
}

#[test]
fn mutation_run_scopes_热求解器生成两解后轮换仍保持耗尽() {
    use crate::smt::{ManagedContext, ScopeAction};
    fn check<B: BV>() {
        let (path, shared, parent, point) = two_bit_fixture::<B>();
        let mut config = Config::new();
        config.solver_options.memory.cache_jobs = 2;
        let mut managed = ManagedContext::new(config);
        let mut history = mutation::MutationHistory::default();
        let mut values = Vec::new();
        let mut rounds = 0;
        let result = managed.run_scopes(|ctx, budget| {
            rounds += 1;
            let mut solver = Solver::from_checkpoint(ctx, point.clone());
            let mut mutator =
                mutation::PathMutator::from_history(&path, &solver, &[], std::mem::take(&mut history)).unwrap();
            loop {
                let outcome =
                    mutator.generate_with_reason(&path, &mut solver, &shared, &parent, "", false, &mut || 1).unwrap();
                let recycle = budget.record_job();
                match outcome {
                    mutation::MutationOutcome::Mutated(changed) => {
                        assert_eq!(rounds, 1);
                        values.push(changed.sample.pre_registers["x"].clone());
                    }
                    mutation::MutationOutcome::Exhausted(reason) => {
                        assert_eq!(rounds, 2);
                        return ScopeAction::Done(reason);
                    }
                }
                if recycle {
                    history = mutator.into_history();
                    assert_eq!(
                        history.projections(""),
                        [Box::from([(bits64(1, 2), true)]), Box::from([(bits64(2, 2), true)])]
                    );
                    return ScopeAction::Recycle;
                }
            }
        });
        assert_eq!(result, Some(mutation::ExhaustionReason::HistoryExhausted));
        assert_eq!(values, [json!({"bits":"01"}), json!({"bits":"10"})]);
    }
    check::<B64>();
    check::<crate::bitvector::b129::B129>();
}

#[test]
fn mutation_coupled_fields_not_misclassified_as_zero_dof() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(2, loc);
    let y = solver.declare_bitvector(2, loc);
    // 耦合约束 x == y：单改 x 或单改 y 均不可满足，但 (1,1) 是合法替代输入，绝不可判为 ZeroDegreesOfFreedom。
    solver.assert_eq(Exp::Var(x), Exp::Var(y));
    let path = SamplePath {
        terminal: Default::default(),
        pre: [("x".into(), Val::Symbolic(x)), ("y".into(), Val::Symbolic(y))].into(),
        post: [("out_x".into(), Val::Symbolic(x)), ("out_y".into(), Val::Symbolic(y))].into(),
        register_write_guards: [("out_x".into(), Exp::Bool(true)), ("out_y".into(), Exp::Bool(true))].into(),
        result: Val::Unit,
        memory: vec![],
        memory_guards: Default::default(),
    };
    let parent = {
        let tx = solver.start_transaction();
        solver.assert_eq(Exp::Var(x), bits64(0, 2));
        solver.assert_eq(Exp::Var(y), bits64(0, 2));
        assert!(matches!(solver.check_sat(loc), SmtResult::Sat));
        let mut model = Model::new(&mut solver);
        model.set_complete_model(true);
        let sample = path.materialize(&mut model, &shared, "merge", 1, None).unwrap();
        drop(model);
        solver.rollback_transaction(tx);
        sample
    };
    let mut mutator = mutation::PathMutator::new(&path, &solver, &[]).unwrap();
    let outcome = mutator.generate_with_reason(&path, &mut solver, &shared, &parent, "", false, &mut || 1).unwrap();
    match outcome {
        mutation::MutationOutcome::Exhausted(reason) => {
            assert_eq!(
                reason,
                mutation::ExhaustionReason::LocalCandidatesExhausted,
                "x == y 耦合两字段存在 (1,1) 替代解，不得误判为 ZeroDegreesOfFreedom"
            );
        }
        mutation::MutationOutcome::Mutated(_) => {
            // 若未来扩展为多字段联合搜索能够直接生成 (1,1)，同样满足要求。
        }
    }

    // 对照：真零自由度（x == 0 && y == 0）必须返回 ZeroDegreesOfFreedom。
    let mut solver2 = Solver::<B64>::new(&context);
    let x2 = solver2.declare_bitvector(2, loc);
    let y2 = solver2.declare_bitvector(2, loc);
    solver2.assert_eq(Exp::Var(x2), bits64(0, 2));
    solver2.assert_eq(Exp::Var(y2), bits64(0, 2));
    let path2 = SamplePath {
        terminal: Default::default(),
        pre: [("x".into(), Val::Symbolic(x2)), ("y".into(), Val::Symbolic(y2))].into(),
        post: Default::default(),
        register_write_guards: Default::default(),
        result: Val::Unit,
        memory: vec![],
        memory_guards: Default::default(),
    };
    let mut mutator2 = mutation::PathMutator::new(&path2, &solver2, &[]).unwrap();
    let outcome2 = mutator2.generate_with_reason(&path2, &mut solver2, &shared, &parent, "", false, &mut || 1).unwrap();
    assert!(matches!(outcome2, mutation::MutationOutcome::Exhausted(mutation::ExhaustionReason::ZeroDegreesOfFreedom)));
}

fn guarded_replay<B: BV>(width: u32) {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B>::new(&context);
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let loc = SourceLoc::unknown();
    let guard = solver.declare_const(Ty::Bool, loc);
    let short = solver.declare_bitvector(4, loc);
    let long = solver.declare_bitvector(width, loc);
    solver.assert_eq(Exp::Var(short), bits64(1, 4));
    solver.assert_eq(Exp::Var(long), bits64(1, width));
    let value = Val::Guarded(guard, Box::new((Val::Symbolic(short), Val::Symbolic(long))));
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("data".into(), value.clone())]),
        post: BTreeMap::new(),
        result: value,
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    assert!(sat(&mut solver).unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
    let long_bits = format!("{:0width$b}", 1, width = width as usize);
    parent.pre_registers.insert("data".into(), json!({"bits":long_bits}));
    let point = crate::smt::checkpoint(&mut solver);
    drop(solver);
    drop(context);
    let mut config = Config::new();
    config.solver_options.memory.cache_jobs = 0;
    let mut managed = crate::smt::ManagedContext::new(config);
    let mut history = mutation::MutationHistory::default();
    for expected in [Some("0001"), Some(long_bits.as_str()), None] {
        let changed = managed.with_solver(&point, |solver| {
            let mut mutator =
                mutation::PathMutator::from_history(&path, solver, &[], std::mem::take(&mut history)).unwrap();
            let result = mutator.generate(&path, solver, &shared, &parent, "", false, &mut || 1).unwrap();
            history = mutator.into_history();
            result
        });
        assert_eq!(changed.as_ref().map(|m| &m.sample.result), expected.map(|bits| json!({"bits":bits})).as_ref());
        if let Some(changed) = changed {
            assert_eq!(changed.sample.pre_registers["data"], changed.sample.result);
            parent = changed.sample;
        }
    }
    assert_eq!(
        history.projections(""),
        [
            Box::from([(Exp::Bool(true), true), (bits64(1, 4), true), (bits64(1, width), false)]),
            Box::from([(Exp::Bool(false), true), (bits64(1, 4), false), (bits64(1, width), true)]),
        ]
    );
}

#[test]
#[should_panic(expected = "变异器必须复用创建时的求解器")]
fn mutation_拒绝跨上下文复用求解器符号() {
    reject_different_solver(true);
}

#[test]
fn mutation_重建后按守卫隔离历史并优先未见字段取值() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(2, loc);
    let y = solver.declare_bitvector(1, loc);
    let flag = solver.declare_const(Ty::Bool, loc);
    solver.assert(Exp::Neq(Box::new(Exp::Var(x)), Box::new(bits64(3, 2))));
    let records = [super::tests::judge_record(0, flag)];
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([
            ("a".into(), Val::Symbolic(x)),
            ("b".into(), Val::Symbolic(y)),
            ("flag".into(), Val::Symbolic(flag)),
        ]),
        post: BTreeMap::new(),
        result: Val::Vector(vec![Val::Symbolic(x), Val::Symbolic(y)]),
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    assert!(sat(&mut solver).unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
    let point = crate::smt::checkpoint(&mut solver);
    let managed = crate::smt::ManagedContext::new(Config::new());
    let mut history = mutation::MutationHistory::default();
    // 同一类改变 b 后，先选择从未出现的 a，再允许此前出现过的 a 构成新的完整输入。
    for (target, b, expected) in [("1", "0", "01"), ("0", "0", "01"), ("1", "1", "10"), ("1", "1", "01")] {
        parent.pre_registers.insert("flag".into(), json!({"bool":target=="1"}));
        parent.pre_registers.insert("a".into(), json!({"bits":"00"}));
        parent.pre_registers.insert("b".into(), json!({"bits":b}));
        managed.with_isolated_solver(&point, |solver| {
            let mut mutator =
                mutation::PathMutator::from_history(&path, solver, &records, std::mem::take(&mut history)).unwrap();
            let changed =
                mutator.generate(&path, solver, &shared, &parent, target, false, &mut || 17).unwrap().unwrap();
            history = mutator.into_history();
            assert_eq!(changed.sample.pre_registers["a"], json!({"bits":expected}));
            assert_eq!(changed.sample.pre_registers["b"], json!({"bits":b}));
            assert_eq!(changed.sample.pre_registers["flag"], json!({"bool":target=="1"}));
        });
    }
}

#[test]
fn cross_path_soft_parent_inheritance_preserves_non_conflicting_state_and_deduplicates() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut shared = SharedState::empty(crate::ir::Symtab::new());
    let priv_enum = shared.symtab.intern("zPrivilege");
    let members = ["zUser", "zSupervisor", "zMachine"].map(|n| shared.symtab.intern(n));
    shared.type_info.enums.insert(priv_enum, members.to_vec());
    for (index, member) in members.iter().enumerate() {
        shared.type_info.enum_members.insert(*member, (index, members.len(), priv_enum));
    }
    let context = Context::new(Config::new());

    // Parent comes from Path A (opcode == 0x13, align == 0, cur_privilege == Supervisor, satp == 0x8000_0000_0008_0200, base == 0x8000_4000).
    let mut solver_a = Solver::<B64>::new(&context);
    let enum_a = solver_a.get_enum(priv_enum, members.len());
    let opcode_a = solver_a.declare_bitvector(7, SourceLoc::unknown());
    let align_a = solver_a.declare_bitvector(2, SourceLoc::unknown());
    let priv_a = solver_a.declare_const(Ty::Enum(enum_a), SourceLoc::unknown());
    let satp_a = solver_a.declare_bitvector(64, SourceLoc::unknown());
    let base_a = solver_a.declare_bitvector(64, SourceLoc::unknown());
    solver_a.assert_eq(Exp::Var(opcode_a), bits64(0x13, 7));
    solver_a.assert_eq(Exp::Var(align_a), bits64(0, 2));
    solver_a.assert_eq(Exp::Var(priv_a), Exp::Enum(crate::smt::EnumMember { enum_id: enum_a, member: 1 }));
    solver_a.assert_eq(Exp::Var(satp_a), bits64(0x8000_0000_0008_0200, 64));
    solver_a.assert_eq(Exp::Var(base_a), bits64(0x0000_0000_8000_4000, 64));
    let path_a = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([
            ("opcode".into(), Val::Symbolic(opcode_a)),
            ("align".into(), Val::Symbolic(align_a)),
            ("cur_privilege".into(), Val::Symbolic(priv_a)),
            ("satp".into(), Val::Symbolic(satp_a)),
            ("base".into(), Val::Symbolic(base_a)),
        ]),
        post: BTreeMap::new(),
        result: Val::Symbolic(base_a),
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    assert!(solver_a.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    let parent = path_a.materialize(&mut Model::new(&solver_a), &shared, "merge", 101, Some(0)).unwrap();

    // Target Path B requires opcode == 0x03 (conflicts with parent's 0x13!) and align != 0 (conflicts with parent's 0!),
    // allows cur_privilege != User (compatible with parent's Supervisor!), and leaves satp/base unconstrained or active.
    // Also includes 1 bit free operand `variant` (2 distinct models per guard value).
    let mut solver_b = Solver::<B64>::new(&context);
    let enum_b = solver_b.get_enum(priv_enum, members.len());
    let opcode_b = solver_b.declare_bitvector(7, SourceLoc::unknown());
    let align_b = solver_b.declare_bitvector(2, SourceLoc::unknown());
    let priv_b = solver_b.declare_const(Ty::Enum(enum_b), SourceLoc::unknown());
    let satp_b = solver_b.declare_bitvector(64, SourceLoc::unknown());
    let base_b = solver_b.declare_bitvector(64, SourceLoc::unknown());
    let variant_b = solver_b.declare_bitvector(1, SourceLoc::unknown());
    solver_b.assert_eq(Exp::Var(opcode_b), bits64(0x03, 7));
    solver_b.assert_eq(Exp::Var(align_b), bits64(1, 2));
    solver_b.assert(Exp::Neq(Box::new(Exp::Var(priv_b)), Box::new(Exp::Enum(enum_b.first_member()))));
    let guard_b = solver_b.define_const(
        Exp::Eq(Box::new(Exp::Var(priv_b)), Box::new(Exp::Enum(crate::smt::EnumMember { enum_id: enum_b, member: 1 }))),
        SourceLoc::unknown(),
    );
    let records_b = vec![super::tests::judge_record(7, guard_b)];
    let path_b = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([
            ("opcode".into(), Val::Symbolic(opcode_b)),
            ("align".into(), Val::Symbolic(align_b)),
            ("cur_privilege".into(), Val::Symbolic(priv_b)),
            ("satp".into(), Val::Symbolic(satp_b)),
            ("base".into(), Val::Symbolic(base_b)),
            ("variant".into(), Val::Symbolic(variant_b)),
        ]),
        post: BTreeMap::from([("out_variant".into(), Val::Symbolic(variant_b))]),
        result: Val::Unit,
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };

    // Confirm `path_b.bind` rejects `parent` (so standard `generate` cannot accept it).
    let tx = solver_b.start_transaction();
    assert!(!path_b.bind(&mut solver_b, &shared, &parent).unwrap());
    solver_b.rollback_transaction(tx);

    let mut mutator_b = mutation::PathMutator::new(&path_b, &solver_b, &records_b).unwrap();
    let mut rng_state = 12345u64;
    let mut next_rand = || {
        rng_state = rng_state.wrapping_mul(6364136223846793005).wrapping_add(1);
        rng_state
    };

    let first = mutator_b
        .generate_cross_path(
            &path_b,
            &mut solver_b,
            &shared,
            &parent,
            mutation::GuardTarget::Exact("1"),
            &mut next_rand,
        )
        .unwrap()
        .expect("跨路径软父态继承应成功合成目标路径样本");
    assert_eq!(first.guard_vector, "1");
    assert_eq!(
        first.changes.iter().map(|v| v["field"].as_str().unwrap()).collect::<Vec<_>>(),
        ["pre.align", "pre.opcode", "pre.variant"]
    );
    assert_eq!(first.sample.pre_registers["opcode"], json!({"bits": format!("{:07b}", 0x03)}));
    assert_eq!(first.sample.pre_registers["align"], json!({"bits": "01"}));
    // Non-conflicting architectural state (Supervisor privilege, satp, base) MUST be preserved!
    assert_eq!(first.sample.pre_registers["cur_privilege"], parent.pre_registers["cur_privilege"]);
    assert_eq!(first.sample.pre_registers["satp"], parent.pre_registers["satp"]);
    assert_eq!(first.sample.pre_registers["base"], parent.pre_registers["base"]);
    let judged_first =
        path_b.judge(&mut solver_b, &shared, &first.sample, &records_b, 202, |_, _| Ok(())).unwrap().unwrap();
    assert_eq!(judged_first.guard_vector, "1");

    // Second call on same ("1") guard vector must produce the other distinct 1-bit `variant` value without duplicating `first`.
    let second = mutator_b
        .generate_cross_path(
            &path_b,
            &mut solver_b,
            &shared,
            &parent,
            mutation::GuardTarget::Exact("1"),
            &mut next_rand,
        )
        .unwrap()
        .expect("第二个不同变体样本必须可生成");
    assert_eq!(
        [&first, &second]
            .map(|m| m.sample.pre_registers["variant"]["bits"].as_str().unwrap())
            .into_iter()
            .collect::<BTreeSet<_>>(),
        BTreeSet::from(["0", "1"])
    );
    assert_eq!(second.sample.pre_registers["satp"], parent.pre_registers["satp"]);

    // Third call on ("1") has all 2 values of `variant` (only mutable field under guard="1" where priv_b==Supervisor) exhausted!
    let third = mutator_b
        .generate_cross_path(
            &path_b,
            &mut solver_b,
            &shared,
            &parent,
            mutation::GuardTarget::Exact("1"),
            &mut next_rand,
        )
        .unwrap();
    assert!(third.is_none());
    assert_eq!(solver_b.transaction_depth(), 0);
}

#[test]
fn cross_path_hamming_range_discovers_unvisited_near_and_far_guard_vectors() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(4, SourceLoc::unknown());
    let passive = solver.declare_bitvector(32, SourceLoc::unknown());
    // Forbid all-ones `1111` so `1111` is infeasible while Hamming 1, 2, and 3 vectors from `0000` are feasible.
    solver.assert(Exp::Neq(Box::new(Exp::Var(x)), Box::new(bits64(0b1111, 4))));
    let g0 = solver.define_const(
        Exp::Eq(Box::new(Exp::Extract(0, 0, Box::new(Exp::Var(x)))), Box::new(bits64(1, 1))),
        SourceLoc::unknown(),
    );
    let g1 = solver.define_const(
        Exp::Eq(Box::new(Exp::Extract(1, 1, Box::new(Exp::Var(x)))), Box::new(bits64(1, 1))),
        SourceLoc::unknown(),
    );
    let g2 = solver.define_const(
        Exp::Eq(Box::new(Exp::Extract(2, 2, Box::new(Exp::Var(x)))), Box::new(bits64(1, 1))),
        SourceLoc::unknown(),
    );
    let g3 = solver.define_const(
        Exp::Eq(Box::new(Exp::Extract(3, 3, Box::new(Exp::Var(x)))), Box::new(bits64(1, 1))),
        SourceLoc::unknown(),
    );
    let records = vec![
        super::tests::judge_record(0, g0),
        super::tests::judge_record(1, g1),
        super::tests::judge_record(2, g2),
        super::tests::judge_record(3, g3),
    ];
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(x)), ("passive".into(), Val::Symbolic(passive))]),
        post: BTreeMap::new(),
        result: Val::Symbolic(x),
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, Some(0)).unwrap();
    parent.pre_registers.insert("x".into(), json!({"bits": "0000"}));
    parent.pre_registers.insert("passive".into(), json!({"bits": format!("{:032b}", 0xdead_beefu32)}));

    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    let mut rng_state = 99u64;
    let mut next_rand = || {
        rng_state = rng_state.wrapping_mul(2862933555777941757).wrapping_add(3037000493);
        rng_state
    };

    // There are C(4,1) + C(4,2) = 4 + 6 = 10 feasible guard vectors at Hamming distance 1..=2 from "0000".
    let mut discovered_near = vec!["0000".to_owned()];
    for _ in 0..10 {
        let m = mutator
            .generate_cross_path(
                &path,
                &mut solver,
                &shared,
                &parent,
                mutation::GuardTarget::HammingRange {
                    reference: "0000",
                    min_dist: 1,
                    max_dist: 2,
                    avoid: &discovered_near,
                    only_unvisited: true,
                },
                &mut next_rand,
            )
            .unwrap()
            .expect("应持续发现尚未访问的 1..=2 守卫翻转向量");

        assert_eq!(m.sample.pre_registers["passive"], parent.pre_registers["passive"]);
        discovered_near.push(m.guard_vector);
    }
    discovered_near.sort();
    assert_eq!(
        discovered_near,
        ["0000", "0001", "0010", "0011", "0100", "0101", "0110", "1000", "1001", "1010", "1100"]
    );
    // Once all 10 Hamming 1..=2 guard vectors are in `avoid`, `only_unvisited: true` must return None.
    assert!(mutator
        .generate_cross_path(
            &path,
            &mut solver,
            &shared,
            &parent,
            mutation::GuardTarget::HammingRange {
                reference: "0000",
                min_dist: 1,
                max_dist: 2,
                avoid: &discovered_near,
                only_unvisited: true,
            },
            &mut next_rand,
        )
        .unwrap()
        .is_none());

    // Far jump (`Hamming >= 3` from "0000"): since "1111" (dist 4) is UNSAT, Z3 must discover a feasible dist-3 vector!
    let far = mutator
        .generate_cross_path(
            &path,
            &mut solver,
            &shared,
            &parent,
            mutation::GuardTarget::HammingRange {
                reference: "0000",
                min_dist: 3,
                max_dist: 4,
                avoid: &discovered_near,
                only_unvisited: true,
            },
            &mut next_rand,
        )
        .unwrap()
        .expect("Far 守卫翻转应跳过不可满足的 1111 并直接命中距离 3 的可行子树");
    assert_eq!(far.guard_vector.bytes().filter(|&b| b == b'1').count(), 3);
    assert_eq!(far.sample.pre_registers["passive"], parent.pre_registers["passive"]);

    // Regression test: an unconstrained guard symbol (whose Z3 partial model would be `ModelVal::Arbitrary`
    // unless `set_complete_model(true)` is set during `resolve_guard_target`) must never panic.
    let mut solver2 = Solver::<B64>::new(&context);
    let free_guard = solver2.declare_const(Ty::Bool, SourceLoc::unknown());
    let constrained_guard = solver2.declare_const(Ty::Bool, SourceLoc::unknown());
    let payload2 = solver2.declare_bitvector(8, SourceLoc::unknown());
    solver2.assert(Exp::Var(constrained_guard));
    let recs2 = vec![super::tests::judge_record(0, constrained_guard), super::tests::judge_record(1, free_guard)];
    let path2 = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("payload".into(), Val::Symbolic(payload2))]),
        post: BTreeMap::new(),
        result: Val::Symbolic(payload2),
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let mut mutator2 = mutation::PathMutator::new(&path2, &solver2, &recs2).unwrap();
    let any_res = mutator2
        .generate_cross_path(
            &path2,
            &mut solver2,
            &shared,
            &parent,
            mutation::GuardTarget::Any { avoid: &[] },
            &mut next_rand,
        )
        .unwrap()
        .expect("未受约束的布尔守卫符号在 Any 解析下必须安全完备化而不触发 ModelVal::Arbitrary panic");
    assert_eq!(any_res.guard_vector.len(), 2);
    let ham_res = mutator2
        .generate_cross_path(
            &path2,
            &mut solver2,
            &shared,
            &parent,
            mutation::GuardTarget::HammingRange {
                reference: "10",
                min_dist: 1,
                max_dist: 1,
                avoid: &[],
                only_unvisited: false,
            },
            &mut next_rand,
        )
        .unwrap()
        .expect("未受约束的布尔守卫符号在 HammingRange 解析下必须安全完备化");
    assert_eq!(ham_res.guard_vector, "11");
}

#[test]
fn 托管跨驻留路径逐步释放上下文并重放投影() {
    use crate::smt::{checkpoint, ManagedContext, ScopeAction, TEST_CONTEXT_LIFETIMES};
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    TEST_CONTEXT_LIFETIMES.set((0, 0));
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let mut hot = ManagedContext::new(Config::for_model());
    let cold = ManagedContext::new(Config::for_model());
    let result = hot.run_scopes(|ctx, _| {
        let mut solver = Solver::<B64>::new(ctx);
        let x = solver.declare_bitvector(1, SourceLoc::unknown());
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("x".into(), Val::Symbolic(x))]),
            post: BTreeMap::new(),
            result: Val::Symbolic(x),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        let point = checkpoint(&mut solver);
        solver.assert_eq(Exp::Var(x), bits64(0, 1));
        assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
        let parent = path.materialize(&mut Model::new(&solver), &shared, "fork", 11, None).unwrap();
        let mut history = mutation::MutationHistory::default();
        for (step, expected) in [Some(json!({"bits":"1"})), None].into_iter().enumerate() {
            let (next, sample) = cold.with_ephemeral_context(|isolated| {
                let mut target = Solver::from_checkpoint(isolated, point.clone());
                target.assert_eq(Exp::Var(x), bits64(1, 1));
                let mut m = mutation::PathMutator::from_history(&path, &target, &[], history).unwrap();
                let generated = m
                    .generate_cross_path(
                        &path,
                        &mut target,
                        &shared,
                        &parent,
                        mutation::GuardTarget::Any { avoid: &[] },
                        &mut || 0,
                    )
                    .unwrap();
                (m.into_history(), generated.map(|change| change.sample.pre_registers["x"].clone()))
            });
            history = next;
            assert_eq!(sample, expected);
            assert_eq!(history.projections("").len(), 1);
            assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (step + 2, step + 1));
        }
        ScopeAction::Done(())
    });
    assert_eq!(result, Some(()));
    assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (3, 3));
}

#[test]
fn mutation_耦合字段需要同时改变且未知不能证明耗尽() {
    let (mut path, shared, mut parent, point) = two_bit_fixture::<B64>();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, point);
    let Val::Symbolic(x) = path.pre["x"] else { unreachable!() };
    let y = solver.declare_bitvector(2, SourceLoc::unknown());
    solver.assert_eq(Exp::Var(x), Exp::Var(y));
    path.pre.insert("y".into(), Val::Symbolic(y));
    parent.pre_registers.insert("y".into(), json!({"bits":"00"}));
    let mut m = mutation::PathMutator::new(&path, &solver, &[]).unwrap();
    let result = solver.with_deferred_region_queries(|solver| {
        m.generate_cross_path(&path, solver, &shared, &parent, mutation::GuardTarget::Any { avoid: &[] }, &mut || 0)
    });
    assert!(matches!(result, Err(ExecError::Unproven(_))));
    let mut values = BTreeSet::new();
    for _ in 0..2 {
        let sample = m.generate(&path, &mut solver, &shared, &parent, "", false, &mut || 0).unwrap().unwrap().sample;
        assert_eq!(sample.pre_registers["x"], sample.pre_registers["y"]);
        values.insert(sample.pre_registers["x"]["bits"].as_str().unwrap().to_owned());
    }
    assert_eq!(values, BTreeSet::from(["01".to_owned(), "10".to_owned()]));
    assert!(matches!(
        m.generate_with_reason(&path, &mut solver, &shared, &parent, "", false, &mut || 0).unwrap(),
        mutation::MutationOutcome::Exhausted(mutation::ExhaustionReason::HistoryExhausted)
    ));
}

#[test]
fn cross_path_大守卫严格区分近跳远跳() {
    let (path, shared, parent, point) = two_bit_fixture::<B64>();
    for (ones, min_dist, max_dist, expected) in
        [(3, 1, 2, None), (2, 3, 25, None), (2, 1, 2, Some(2)), (3, 3, 25, Some(3))]
    {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::from_checkpoint(&ctx, point.clone());
        let records = (0..25)
            .map(|i| {
                let guard = solver.define_const(Exp::Bool(i < ones), SourceLoc::unknown());
                super::tests::judge_record(i, guard)
            })
            .collect::<Vec<_>>();
        let mut m = mutation::PathMutator::new(&path, &solver, &records).unwrap();
        let result = m
            .generate_cross_path(
                &path,
                &mut solver,
                &shared,
                &parent,
                mutation::GuardTarget::HammingRange {
                    reference: &"0".repeat(25),
                    min_dist,
                    max_dist,
                    avoid: &[],
                    only_unvisited: false,
                },
                &mut || 0,
            )
            .unwrap();
        assert_eq!(result.map(|v| v.guard_vector.matches('1').count()), expected);
    }
}

#[test]
fn cross_path_跨生产者重放且四次重试用尽只暂缓() {
    let (path, shared, parent, _) = two_bit_fixture::<B64>();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let x = solver.declare_bitvector(2, SourceLoc::unknown());
    assert!(matches!(path.pre["x"],Val::Symbolic(v) if v == x));
    let records = (0..2)
        .map(|i| {
            let bit = Exp::Extract(i, i, Box::new(Exp::Var(x)));
            let guard = solver.define_const(Exp::Eq(Box::new(bit), Box::new(bits64(1, 1))), SourceLoc::unknown());
            super::tests::judge_record(i as usize, guard)
        })
        .collect::<Vec<_>>();
    let history = mutation::MutationHistory::default();
    let mut hot = mutation::PathMutator::from_history(&path, &solver, &records, history.clone()).unwrap();
    let point = crate::smt::checkpoint(&mut solver);
    let cold = crate::smt::ManagedContext::new(Config::for_model());
    for gv in ["00", "01", "10", "11"] {
        let exact = mutation::GuardTarget::Exact(gv);
        cold.with_isolated_solver(&point, |isolated| {
            let mut m = mutation::PathMutator::from_history(&path, isolated, &records, history.clone()).unwrap();
            let sample =
                m.generate_cross_path(&path, isolated, &shared, &parent, exact.clone(), &mut || 0).unwrap().unwrap();
            assert_eq!(sample.guard_vector, gv);
        });
        assert!(hot.generate_cross_path(&path, &mut solver, &shared, &parent, exact, &mut || 0).unwrap().is_none());
    }
    let mut any = || {
        hot.generate_cross_path(
            &path,
            &mut solver,
            &shared,
            &parent,
            mutation::GuardTarget::Any { avoid: &[] },
            &mut || 0,
        )
    };
    assert!(matches!(
        any(),
        Err(ExecError::Unproven(crate::error::SmtError::DeferredQuery { purpose: "guard_retry_budget", .. }))
    ));
    assert!(any().unwrap().is_none());
}

#[test]
fn cross_path_最终模型读取暂缓不阻断唯一候选() {
    let (path, shared, parent, point) = two_bit_fixture::<B64>();
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::from_checkpoint(&ctx, point);
    let Val::Symbolic(x) = path.pre["x"] else { unreachable!() };
    solver.assert_eq(Exp::Var(x), bits64(1, 2));
    let mut m = mutation::PathMutator::new(&path, &solver, &[]).unwrap();
    let target = mutation::GuardTarget::Any { avoid: &[] };
    let result = m.generate_cross_path_with_model(
        &path,
        &mut solver,
        &shared,
        &parent,
        target.clone(),
        &mut || 0,
        |_, model| {
            crate::smt::with_interruptible_timeout(std::time::Duration::ZERO, || model.get_exp(&Exp::Var(x)).map(drop))
        },
    );
    assert!(matches!(result, Err(ExecError::Smt(crate::error::SmtError::DeferredQuery { .. }))));
    let candidate =
        m.generate_cross_path(&path, &mut solver, &shared, &parent, target.clone(), &mut || 0).unwrap().unwrap();
    assert_eq!(candidate.sample.pre_registers["x"]["bits"], "01");
    assert!(m.generate_cross_path(&path, &mut solver, &shared, &parent, target, &mut || 0).unwrap().is_none());
}

#[test]
fn 变异骨架按位分析期间响应停止且可重新构建() {
    use crate::executor::program_control::stop_after_checks;
    use crate::smt::with_interruptible_timeout;
    use std::time::Duration;
    let (mut path, _, _, point) = two_bit_fixture::<B64>();
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::from_checkpoint(&ctx, point);
    let wide = solver.declare_bitvector(128, SourceLoc::unknown());
    path.pre.insert("wide".into(), Val::Symbolic(wide));
    let build = || mutation::PathMutationSchema::new(&path, &solver, &[]);
    assert!(matches!(stop_after_checks(64, build), Err(ExecError::ProgramStopped)));
    assert!(matches!(
        with_interruptible_timeout(Duration::ZERO, build),
        Err(ExecError::Smt(crate::error::SmtError::DeferredQuery { purpose: "interruptible_timeout", .. }))
    ));
    let schema = build().unwrap();
    let mutator = mutation::PathMutator::from_schema(std::sync::Arc::new(schema), &solver, Default::default());
    assert_eq!(mutator.num_guards(), 0);
}

#[test]
fn mutation_history_求解与物化期间不持锁且骨架可共享() {
    let (path, shared, parent, point) = two_bit_fixture::<B64>();
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::from_checkpoint(&ctx, point.clone());
    let schema = std::sync::Arc::new(mutation::PathMutationSchema::new(&path, &solver, &[]).unwrap());
    let history = mutation::MutationHistory::default();
    let mut mutator = mutation::PathMutator::from_schema(std::sync::Arc::clone(&schema), &solver, history.clone());

    let mut observed_locked_in_a = true;
    let out_a = mutator
        .generate_with_model(&path, &mut solver, &shared, &parent, "", false, &mut || 0, |_, _| {
            observed_locked_in_a = history.is_locked();
            Ok(())
        })
        .unwrap();
    assert!(!observed_locked_in_a, "类内变异在求解与物化回调期间不得持有 MutationHistory 锁");
    assert!(matches!(out_a, mutation::MutationOutcome::Mutated(_)));

    let mut solver2 = Solver::from_checkpoint(&ctx, point);
    let mut mutator2 = mutation::PathMutator::from_schema(schema, &solver2, history.clone());
    let mut observed_locked_in_cross = true;
    let out_cross = mutator2
        .generate_cross_path_with_model(
            &path,
            &mut solver2,
            &shared,
            &parent,
            mutation::GuardTarget::Any { avoid: &[] },
            &mut || 0,
            |_, _| {
                observed_locked_in_cross = history.is_locked();
                Ok(())
            },
        )
        .unwrap()
        .unwrap();
    assert!(!observed_locked_in_cross, "跨路径变异在求解与物化回调期间不得持有 MutationHistory 锁");
    // 两个变异器共享同一 MutationHistory，第二次生成的值不能与第一次重复
    assert_ne!(out_cross.sample.pre_registers["x"]["bits"], "01");
    assert_eq!(history.projections("").len(), 2);
}

#[test]
fn cross_path_无多余被动冻结与重复最终查询() {
    let (mut path, shared, parent, point) = two_bit_fixture::<B64>();
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::from_checkpoint(&ctx, point);
    // 添加一个不参与输出的只读字段 passive，验证不触发额外冻结查询
    let passive = solver.declare_bitvector(4, SourceLoc::unknown());
    path.pre.insert("passive".into(), Val::Symbolic(passive));
    let mut m = mutation::PathMutator::new(&path, &solver, &[]).unwrap();
    let target = mutation::GuardTarget::Any { avoid: &[] };
    let res = m.generate_cross_path(&path, &mut solver, &shared, &parent, target, &mut || 0).unwrap().unwrap();
    assert_eq!(res.sample.pre_registers["x"]["bits"], "00");
    // 1次 resolve_guard_target + 1次 soft_order(all_trial, 全部接受) = 2次查询；无 passive_unfixed 和重复 final query
    assert_eq!(m.profile.queries, 2);
}

#[test]
fn outcome_guards_精确提取结果守卫并在跨路径翻转中优先命中() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut shared = SharedState::empty(crate::ir::Symtab::new());
    let ctor_a = shared.symtab.intern("zRetire");
    let ctor_b = shared.symtab.intern("zTrap");
    let loc = SourceLoc::unknown();

    // 场景 1：32 个守卫中仅有第 25 号守卫直接控制 Val::Guarded 结果分支。
    {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut pre = BTreeMap::new();
        let mut records = Vec::new();
        let mut guard_syms = Vec::new();
        for i in 0..32usize {
            let sym = solver.declare_const(Ty::Bool, loc);
            pre.insert(format!("g{i:02}"), Val::Symbolic(sym));
            records.push(super::tests::judge_record(i, sym));
            guard_syms.push(sym);
        }
        let outcome_idx = 25usize;
        let path = SamplePath {
            terminal: Default::default(),
            pre,
            post: BTreeMap::new(),
            result: Val::Guarded(
                guard_syms[outcome_idx],
                Box::new((Val::Ctor(ctor_a, Box::new(Val::Unit)), Val::Ctor(ctor_b, Box::new(Val::Unit)))),
            ),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        assert!(solver.check_sat(loc).is_sat().unwrap());
        let schema = std::sync::Arc::new(mutation::PathMutationSchema::new(&path, &solver, &records).unwrap());
        assert_eq!(schema.outcome_guards(), &[outcome_idx]);

        let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
        for i in 0..32usize {
            parent.pre_registers.insert(format!("g{i:02}"), json!({"bool": false}));
        }
        let reference = "0".repeat(32);
        let mut expected_gv = vec![b'0'; 32];
        expected_gv[outcome_idx] = b'1';
        let expected_gv = String::from_utf8(expected_gv).unwrap();

        let mut mutator = mutation::PathMutator::from_schema(schema, &solver, mutation::MutationHistory::default());
        // random() 恒返回 0：首轮 (random() & 1) == 0 走 outcome_guards 优先分支，精准翻转第 25 位。
        let res = mutator
            .generate_cross_path(
                &path,
                &mut solver,
                &shared,
                &parent,
                mutation::GuardTarget::HammingRange {
                    reference: &reference,
                    min_dist: 1,
                    max_dist: 1,
                    avoid: std::slice::from_ref(&reference),
                    only_unvisited: true,
                },
                &mut || 0,
            )
            .unwrap()
            .expect("结果守卫翻转必须可满足");
        assert_eq!(res.guard_vector, expected_gv);
    }

    // 场景 2：Val::SymbolicCtor 的 tag 通过 DefineConst 间接引用第 19 号守卫，一步展开也能精确提取。
    {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut pre = BTreeMap::new();
        let mut records = Vec::new();
        let mut guard_syms = Vec::new();
        for i in 0..32usize {
            let sym = solver.declare_const(Ty::Bool, loc);
            pre.insert(format!("g{i:02}"), Val::Symbolic(sym));
            records.push(super::tests::judge_record(i, sym));
            guard_syms.push(sym);
        }
        let outcome_idx = 19usize;
        let tag = solver.define_const(
            Exp::Ite(Box::new(Exp::Var(guard_syms[outcome_idx])), Box::new(ctor_a.to_smt()), Box::new(ctor_b.to_smt())),
            loc,
        );
        let path = SamplePath {
            terminal: Default::default(),
            pre,
            post: BTreeMap::new(),
            result: Val::SymbolicCtor(tag, [(ctor_a, Val::Unit), (ctor_b, Val::Unit)].into_iter().collect()),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        assert!(solver.check_sat(loc).is_sat().unwrap());
        let schema = std::sync::Arc::new(mutation::PathMutationSchema::new(&path, &solver, &records).unwrap());
        assert_eq!(schema.outcome_guards(), &[outcome_idx]);

        let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
        for i in 0..32usize {
            parent.pre_registers.insert(format!("g{i:02}"), json!({"bool": true}));
        }
        let reference = "1".repeat(32);
        let mut mutator = mutation::PathMutator::from_schema(schema, &solver, mutation::MutationHistory::default());
        // GuardTarget::Any 下 random() 恒为 0：优先命中 outcome_guards[0]=19 并偏好翻转至 '0'。
        let res = mutator
            .generate_cross_path(
                &path,
                &mut solver,
                &shared,
                &parent,
                mutation::GuardTarget::Any { avoid: std::slice::from_ref(&reference) },
                &mut || 0,
            )
            .unwrap()
            .expect("GuardTarget::Any 优先翻转结果守卫必须可满足");
        assert_eq!(res.guard_vector.as_bytes()[outcome_idx], b'0');
    }
}

#[test]
fn outcome_guards_多步展开反相包装与多层嵌套构造子且不拉入守卫前置条件() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut symtab = crate::ir::Symtab::new();
    let ctor_a = symtab.intern("zRetire");
    let ctor_b = symtab.intern("zTrapA");
    let ctor_c = symtab.intern("zTrapB");
    let ctor_d = symtab.intern("zTrapC");
    let loc = SourceLoc::unknown();

    // 场景 1：模拟 (Val::SymbolicCtor, Val::Ctor) 合并的 2 步 Not(Var(b)) 包装。
    {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let g_unused = solver.declare_const(Ty::Bool, loc);
        let g_outer = solver.declare_const(Ty::Bool, loc);
        let not_outer = solver.define_const(Exp::Not(Box::new(Exp::Var(g_outer))), loc);
        let tag = solver.define_const(
            Exp::Ite(Box::new(Exp::Var(not_outer)), Box::new(ctor_b.to_smt()), Box::new(ctor_a.to_smt())),
            loc,
        );
        let records = vec![super::tests::judge_record(0, g_unused), super::tests::judge_record(1, g_outer)];
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("g0".into(), Val::Symbolic(g_unused)), ("g1".into(), Val::Symbolic(g_outer))]),
            post: BTreeMap::new(),
            result: Val::SymbolicCtor(tag, [(ctor_a, Val::Unit), (ctor_b, Val::Unit)].into_iter().collect()),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        assert!(solver.check_sat(loc).is_sat().unwrap());
        let schema = mutation::PathMutationSchema::new(&path, &solver, &records).unwrap();
        assert_eq!(schema.outcome_guards(), &[1]);
    }

    // 场景 2：3 路以上多层嵌套 SymbolicCtor 合并，验证内/中/外层结果守卫均被精确提取，
    // 且命中结果守卫后立即停止展开，不会误收结果守卫自身引用的前置条件守卫。
    {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let g_pre = solver.declare_const(Ty::Bool, loc);
        let raw_inner = solver.declare_const(Ty::Bool, loc);
        let raw_mid = solver.declare_const(Ty::Bool, loc);
        let g_inner = solver.define_const(Exp::And(Box::new(Exp::Var(g_pre)), Box::new(Exp::Var(raw_inner))), loc);
        let g_mid = solver.define_const(Exp::And(Box::new(Exp::Var(g_pre)), Box::new(Exp::Var(raw_mid))), loc);
        let g_outer = solver.declare_const(Ty::Bool, loc);
        let g_unrelated = solver.declare_const(Ty::Bool, loc);

        let tag_inner = solver.define_const(
            Exp::Ite(Box::new(Exp::Var(g_inner)), Box::new(ctor_a.to_smt()), Box::new(ctor_b.to_smt())),
            loc,
        );
        let not_mid = solver.define_const(Exp::Not(Box::new(Exp::Var(g_mid))), loc);
        let tag_mid = solver.define_const(
            Exp::Ite(Box::new(Exp::Var(not_mid)), Box::new(ctor_c.to_smt()), Box::new(Exp::Var(tag_inner))),
            loc,
        );
        let not_outer = solver.define_const(Exp::Not(Box::new(Exp::Var(g_outer))), loc);
        let tag_outer = solver.define_const(
            Exp::Ite(Box::new(Exp::Var(not_outer)), Box::new(ctor_d.to_smt()), Box::new(Exp::Var(tag_mid))),
            loc,
        );

        let records = vec![
            super::tests::judge_record(0, g_pre),
            super::tests::judge_record(1, g_inner),
            super::tests::judge_record(2, g_mid),
            super::tests::judge_record(3, g_outer),
            super::tests::judge_record(4, g_unrelated),
        ];
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([
                ("g_pre".into(), Val::Symbolic(g_pre)),
                ("raw_inner".into(), Val::Symbolic(raw_inner)),
                ("raw_mid".into(), Val::Symbolic(raw_mid)),
                ("g_outer".into(), Val::Symbolic(g_outer)),
                ("g_unrelated".into(), Val::Symbolic(g_unrelated)),
            ]),
            post: BTreeMap::new(),
            result: Val::SymbolicCtor(
                tag_outer,
                [(ctor_a, Val::Unit), (ctor_b, Val::Unit), (ctor_c, Val::Unit), (ctor_d, Val::Unit)]
                    .into_iter()
                    .collect(),
            ),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        assert!(solver.check_sat(loc).is_sat().unwrap());
        let schema = mutation::PathMutationSchema::new(&path, &solver, &records).unwrap();
        assert_eq!(schema.outcome_guards(), &[1, 2, 3]);
    }
}

#[test]
fn hamming_range_高守卫路径放宽上限至全守卫可一步解出耦合守卫跃迁() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let loc = SourceLoc::unknown();
    const NUM_GUARDS: usize = 28;

    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut pre = BTreeMap::new();
    let mut records = Vec::new();
    let mut guard_syms = Vec::with_capacity(NUM_GUARDS);
    for i in 0..NUM_GUARDS {
        let sym = solver.declare_const(Ty::Bool, loc);
        if i == 0 {
            pre.insert(format!("g{i:02}"), Val::Symbolic(sym));
        }
        records.push(super::tests::judge_record(i, sym));
        guard_syms.push(sym);
    }
    // 翻转主守卫 g0 必须同时联动翻转 g1、g2、g3（共 4 个耦合守卫），其余 24 个守卫固定为 false。
    for i in 1..4 {
        solver.assert_eq(Exp::Var(guard_syms[i]), Exp::Var(guard_syms[0]));
    }
    for i in 4..NUM_GUARDS {
        solver.assert(Exp::Not(Box::new(Exp::Var(guard_syms[i]))));
    }
    let path = SamplePath {
        terminal: Default::default(),
        pre,
        post: BTreeMap::new(),
        result: Val::Unit,
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    assert!(solver.check_sat(loc).is_sat().unwrap());

    let mut parent = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
    parent.pre_registers.insert("g00".into(), json!({"bool": false}));
    let reference = "0".repeat(NUM_GUARDS);
    let expected_gv = format!("1111{}", "0".repeat(NUM_GUARDS - 4));

    let mut mutator = mutation::PathMutator::new(&path, &solver, &records).unwrap();
    // 1. max_dist == 2 无法跨越 4 个耦合守卫，必须返回 None（UNSAT）。
    let narrow = mutator
        .generate_cross_path(
            &path,
            &mut solver,
            &shared,
            &parent,
            mutation::GuardTarget::HammingRange {
                reference: &reference,
                min_dist: 1,
                max_dist: 2,
                avoid: std::slice::from_ref(&reference),
                only_unvisited: true,
            },
            &mut || 0,
        )
        .unwrap();
    assert!(narrow.is_none(), "4 守卫耦合路径在 max_dist=2 下必须 UNSAT");

    // 2. max_dist == num_guards 触发 gv != reference 短路，允许下游耦合守卫自由重求，一步解出目标向量。
    let free = mutator
        .generate_cross_path(
            &path,
            &mut solver,
            &shared,
            &parent,
            mutation::GuardTarget::HammingRange {
                reference: &reference,
                min_dist: 1,
                max_dist: NUM_GUARDS,
                avoid: std::slice::from_ref(&reference),
                only_unvisited: true,
            },
            &mut || 0,
        )
        .unwrap()
        .expect("max_dist == num_guards 必须解出 4 守卫耦合跃迁");
    assert_eq!(free.guard_vector, expected_gv);
    assert_eq!(free.sample.pre_registers["g00"], json!({"bool": true}));
    // 短路路径省略 exact_min (distance == 1) 束缚，resolve_guard_target 首轮 preferred 直接命中（总查询 7 次，
    // 较未短路路径因 exact_min UNSAT 触发回退的 8 次少 1 次）。
    assert_eq!(mutator.profile.queries, 7);
}
