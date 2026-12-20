use super::*;
use crate::memory::{install_seq_memory, Memory};
use smtlib::Exp as Term;

#[cfg(not(feature = "smtperf"))]
#[test]
fn arm_entry_specialize_branch_skips_dead_historical_entry_guards() {
    use crate::smt::ArmReplay;

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let parent_ctx = Context::new(Config::new());
    let worker = Context::new(Config::new());
    let mut parent = Solver::<B64>::new(&parent_ctx);
    let left = parent.declare_const(smtlib::Ty::BitVec(8), info());
    let right = parent.declare_const(smtlib::Ty::BitVec(8), info());
    let join = |solver: &mut Solver<B64>| {
        let input = solver.declare_const(smtlib::Ty::Bool, info());
        let guard = solver.define_const(Term::Not(Box::new(Term::Var(input))), info());
        let result = solver.fresh();
        let term = Term::Ite(Box::new(Term::Var(guard)), Box::new(Term::Var(left)), Box::new(Term::Var(right)));
        solver.add_join_definition(smtlib::Def::DefineConst(result, term), false, info());
        (guard, result)
    };
    let history: Vec<_> = (0..20).map(|_| join(&mut parent).0).collect();
    let (live_guard, live) = join(&mut parent);
    let unrelated = parent.declare_const(smtlib::Ty::Bool, info());
    let mut frame = make_frame(vec![Instr::End]);
    install_seq_memory(frame.memory_mut(), 64, &mut parent, false);
    let mut replay = ArmReplay::new(&worker);
    let (solver, _) = replay.restore(parent.arm_entry_checkpoint());
    let name = test_name(950);
    frame.vars_mut().insert(name, UVal::Init(Val::Symbolic(live)));
    Arc::make_mut(&mut frame.local_state).regs.insert(name, false, UVal::Init(Val::Symbolic(left)));

    let (_, before) = solver.test_entry_selector_counts();
    let local = Arc::clone(&frame.local_state);
    let stack = Arc::clone(&frame.stack_vars);
    region_merge::specialize::branch(&mut frame, solver, &Term::Var(live_guard), true);
    assert!(matches!(&frame.local_state.vars[&name], UVal::Init(Val::Symbolic(sym)) if *sym == left));
    assert_eq!(solver.test_entry_selector_counts(), (0, before + 1));
    assert!(std::ptr::eq(local.regs.iter().next().unwrap().1, frame.local_state.regs.iter().next().unwrap().1));
    assert!(Arc::ptr_eq(&stack, &frame.stack_vars));

    region_merge::specialize::branch(&mut frame, solver, &Term::Var(live_guard), false);
    assert_eq!(solver.test_entry_selector_counts(), (0, before + 1));
    frame.local_state = Arc::clone(&local);
    region_merge::specialize::branch(&mut frame, solver, &Term::Var(unrelated), true);
    assert!(Arc::ptr_eq(&local, &frame.local_state));
    assert!(std::ptr::eq(local.regs.iter().next().unwrap().1, frame.local_state.regs.iter().next().unwrap().1));
    assert!(Arc::ptr_eq(&stack, &frame.stack_vars));
    assert_eq!(solver.test_entry_selector_counts(), (0, before + 1));
    assert!(solver.test_is_entry_join_guard(history[0]));
    assert_eq!(solver.test_entry_selector_counts(), (21, before + 21));
    replay.finish();
}

#[test]
fn specialize_branch_validates_memory_before_selecting_local_value() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let guard = solver.declare_const(smtlib::Ty::Bool, info());
    let invalid_byte = solver.declare_const(smtlib::Ty::Bool, info());
    let left = solver.declare_const(smtlib::Ty::BitVec(8), info());
    let right = solver.declare_const(smtlib::Ty::BitVec(8), info());
    let join = solver.fresh();
    let term = Term::Ite(Box::new(Term::Var(guard)), Box::new(Term::Var(left)), Box::new(Term::Var(right)));
    solver.add_join_definition(smtlib::Def::DefineConst(join, term), false, info());

    let mut frame = make_frame(vec![Instr::End]);
    super::region_memory_write_tests::add_symbolic_device_with_invalid_sort(&mut frame, invalid_byte);
    frame.vars_mut().insert(test_name(950), UVal::Init(Val::Symbolic(join)));
    let local = Arc::clone(&frame.local_state);
    let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        region_merge::specialize::branch(&mut frame, &mut solver, &Term::Var(guard), true);
    }))
    .expect_err("特化局部变量前必须校验符号内存槽位");
    assert!(panic.downcast_ref::<String>().unwrap().contains("内存槽位 ordinary 的 SMT 类型与注册类型不符"));
    assert!(Arc::ptr_eq(&local, &frame.local_state));
}

#[test]
fn specialize_branch_matches_compound_val_and_stack_vars() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let guard = solver.declare_const(smtlib::Ty::Bool, info());
    let left = solver.declare_const(smtlib::Ty::BitVec(8), info());
    let right = solver.declare_const(smtlib::Ty::BitVec(8), info());
    let alias = solver.fresh();
    solver.add_join_definition(smtlib::Def::DefineConst(alias, Term::Var(guard)), false, info());
    let join = solver.fresh();
    let term = Term::Ite(Box::new(Term::Var(guard)), Box::new(Term::Var(left)), Box::new(Term::Var(right)));
    solver.add_join_definition(smtlib::Def::DefineConst(join, term), false, info());
    let guarded = Val::Guarded(alias, Box::new((Val::Unit, Val::Bool(false))));
    let compound = Val::Vector(vec![guarded, Val::Symbolic(join)]);
    let expected = Val::Vector(vec![Val::Unit, Val::Symbolic(left)]);
    let name = test_name(950);
    let mut frame = make_frame(vec![Instr::End]);
    let bindings = |value| {
        let mut layer = Bindings::default();
        layer.insert(name, UVal::Init(value));
        Arc::new(crate::ir::IndexedBindings::from(layer))
    };
    let first = bindings(Val::Symbolic(left));
    let middle = bindings(compound.clone());
    let last = bindings(Val::Symbolic(right));
    frame.stack_vars = Arc::new(vec![Arc::clone(&first), Arc::clone(&middle), Arc::clone(&last)]);
    frame.pending_retry_operand = Some((1, compound));
    let output = Arc::clone(&frame.local_state);
    region_merge::specialize::branch(&mut frame, &mut solver, &Term::Var(guard), true);
    assert_eq!(frame.pending_retry_operand, Some((1, expected.clone())));
    assert!(matches!(&frame.stack_vars[1][&name], UVal::Init(value) if *value == expected));
    assert!(Arc::ptr_eq(&first, &frame.stack_vars[0]));
    assert!(Arc::ptr_eq(&last, &frame.stack_vars[2]));
    assert!(Arc::ptr_eq(&output, &frame.local_state));

    let local = Arc::make_mut(&mut frame.local_state);
    let joined = Val::Symbolic(join);
    local.cycles = Some(joined.clone());
    local.vars.insert(name, UVal::Init(joined.clone()));
    Arc::make_mut(&mut local.lets).insert(name, UVal::Init(joined.clone()));
    local.regs.insert(name, false, UVal::Init(joined.clone()));
    local.expression_values.insert(1, joined.clone());
    local.expression_retry_operands = Some(vec![joined]);
    region_merge::specialize::branch(&mut frame, &mut solver, &Term::Var(guard), false);
    let local = &frame.local_state;
    let selected = Val::Symbolic(right);
    assert_eq!(local.cycles.as_ref(), Some(&selected));
    assert!(matches!(&local.vars[&name], UVal::Init(value) if *value == selected));
    assert!(matches!(&local.lets[&name], UVal::Init(value) if *value == selected));
    assert_eq!(local.regs.get_last_if_initialized(name), Some(&selected));
    assert_eq!(local.expression_values[&1], selected);
    assert_eq!(local.expression_retry_operands, Some(vec![selected]));
}

fn run_after_ram_and_register_join(reuse_condition: bool) {
    let mut shared = empty_shared_state();
    let register = shared.symtab.intern("zspecialized_register");
    shared.registers.insert(register, Ty::Bits(8));
    let byte = |value| Exp::Bits(B64::new(value, 8));
    let address = || Exp::Bits(B64::new(0x1000, 64));
    let write = |value| {
        Instr::PrimopVariadic(
            Loc::Id(test_name(953)),
            primop::variadic_primops()["platform_write_mem"],
            vec![Exp::Unit, Exp::I128(64), address(), Exp::I128(1), byte(value)],
            info(),
        )
    };
    let read = || {
        Instr::PrimopVariadic(
            Loc::Id(test_name(954)),
            primop::variadic_primops()["platform_read_mem"],
            vec![Exp::Unit, Exp::I128(64), address(), Exp::I128(1)],
            info(),
        )
    };
    let second_input = if reuse_condition { 0 } else { 1 };
    let program = vec![
        Instr::Decl(test_name(953), Ty::Bool, info()),
        Instr::Decl(test_name(954), Ty::Bits(8), info()),
        Instr::Jump(input(0), 6, info()),
        write(0x11),
        Instr::Copy(Loc::Id(register), byte(0x21), info()),
        Instr::Goto(8),
        write(0x12),
        Instr::Copy(Loc::Id(register), byte(0x22), info()),
        Instr::Jump(input(second_input), 12, info()),
        read(),
        super::super::nested_merge_failure_tests::vector_arm(RETURN, 1, false),
        Instr::Goto(14),
        read(),
        super::super::nested_merge_failure_tests::vector_arm(RETURN, 2, true),
        Instr::End,
    ];
    let mut memory = Memory::new();
    memory.add_symbolic_region(0x1000..0x1008);
    let limits = ExecutionOptions::default().with_path_merging(true);
    let (paths, _, _) = paths_with_solver_state(
        program,
        &shared,
        2,
        limits,
        memory,
        |frame, solver| install_seq_memory(frame.memory_mut(), 64, solver, false),
        false,
    );
    assert_eq!(paths.len(), 2, "第二次分支应保留两个不可合并的返回值");
    for path in &paths {
        assert!(path.records.iter().any(|record| record.branch_pc == 2), "首段必须已完成合并");
        let UVal::Init(Val::Symbolic(condition)) = path.variables[&test_name(900)] else {
            panic!("输入守卫应该保持原符号");
        };
        let read = path
            .events
            .iter()
            .rev()
            .find_map(|event| match event {
                Event::ReadMem { value, .. } => Some(value),
                _ => None,
            })
            .expect("每条完成路径必须读取 RAM");
        fn read_equality(term: &Term<Sym>, read: Sym) -> Option<&Term<Sym>> {
            match term {
                Term::Eq(a, b) if a.as_ref() == &Term::Var(read) => Some(b.as_ref()),
                Term::Or(a, b) if matches!(a.as_ref(), Term::Not(_)) => read_equality(b, read),
                Term::And(a, b) => read_equality(a, read).or_else(|| read_equality(b, read)),
                _ => None,
            }
        }
        let defs: HashMap<_, _> = path
            .events
            .iter()
            .filter_map(|event| match event {
                Event::Smt(smtlib::Def::DefineConst(id, definition), ..) => Some((*id, definition)),
                _ => None,
            })
            .collect();
        let mentions_condition = |term: &Term<Sym>| {
            let mut pending: Vec<_> = term.variables().into_iter().collect();
            let mut seen = std::collections::HashSet::new();
            while let Some(symbol) = pending.pop() {
                if symbol == condition {
                    return true;
                }
                if seen.insert(symbol) {
                    if let Some(definition) = defs.get(&symbol) {
                        pending.extend(definition.variables());
                    }
                }
            }
            false
        };
        let register = path.registers.get_last_if_initialized(register).unwrap();
        let register_term = smt_value(register, info()).unwrap();
        if reuse_condition {
            assert!(matches!(read, Val::Bits(_)), "已定守卫应读回对应写入的具体字节");
        } else {
            let Val::Symbolic(read) = read else { panic!("未定守卫的 RAM 数据须保持符号值") };
            let ram_rhs = path
                .events
                .iter()
                .rev()
                .find_map(|event| match event {
                    Event::Smt(smtlib::Def::Assert(term), ..) => read_equality(term, *read),
                    _ => None,
                })
                .expect("符号 RAM 读取必须有数组等式");
            assert!(mentions_condition(ram_rhs), "未定守卫须保留在 RAM 读取定义中");
        }
        if !reuse_condition {
            assert!(mentions_condition(&register_term), "未定输入的寄存器读值须保留其守卫");
        }
        if reuse_condition {
            let Val::Vector(values) = &path.value else { panic!("返回向量必须确定分支方向") };
            let side = u64::from(values.len() == 2);
            let ctx = Context::new(Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, path.checkpoint.clone());
            for (value, expected) in [(smt_value(read, info()).unwrap(), 0x11 + side), (register_term, 0x21 + side)] {
                let mismatch = Term::Neq(Box::new(value), Box::new(smtlib::bits64(expected, 8)));
                assert!(solver.check_sat_with(&mismatch, info()).is_unsat().unwrap());
            }
        }
    }
}

#[test]
fn merge_cond_specialize_selects_ram_and_register_in_both_directions() {
    run_after_ram_and_register_join(true);
}

#[test]
fn merge_cond_specialize_unrelated_branch_keeps_merged_values() {
    run_after_ram_and_register_join(false);
}

#[test]
fn merge_cond_specialize_import_renames_the_live_ram_version() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let mut frame = make_frame(vec![Instr::End]);
    install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
    let version = frame.memory().ram_version().unwrap();
    let imported = Sym::from_u32(version.as_u32() + 1);
    frame.remap_symbols(&crate::smt::SymRemap::from_pairs([(version, imported)]), 0);
    assert_eq!(frame.memory().ram_version(), Some(imported));
}

#[test]
fn merge_cond_specialize_direct_merge_marks_constructor_tags_only() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = info();
    let condition = solver.declare_const(smtlib::Ty::Bool, loc);
    let left = test_name(2288);
    let right = test_name(2289);
    let left = Val::Ctor(left, Box::new(Val::Unit));
    let right = Val::Ctor(right, Box::new(Val::Unit));
    let merged = crate::primop_util::merge_val_mode::<B64, false>(condition, &left, &right, &mut solver, loc).unwrap();
    let Val::SymbolicCtor(tag, _) = merged else { panic!("汇合必须生成符号标签") };
    let data = crate::primop_util::build_ite(condition, &left, &right, &mut solver, loc).unwrap();
    let Val::SymbolicCtor(ordinary, _) = data else { panic!("普通 ITE 必须生成符号标签") };
    let mut selected = solver.join_branch_selection(&Term::Var(condition), true).expect("直接汇合登记选择器");
    assert_ne!(solver.select_join_symbol(tag, &mut selected), tag);
    assert_eq!(solver.select_join_symbol(ordinary, &mut selected), ordinary);
}

#[test]
fn merged_result_match_reuses_witnesses_for_both_sides() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let config = Config::new();
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let (ok, err, result) = (test_name(2290), test_name(2291), test_name(2292));
    let x = solver.declare_const(smtlib::Ty::BitVec(8), info());
    let equals = |byte| Term::Eq(Box::new(Term::Var(x)), Box::new(smtlib::bits64(byte, 8)));
    solver.assert(Term::Bvule(Box::new(Term::Var(x)), Box::new(smtlib::bits64(10, 8))));
    assert_eq!(solver.check_sat_with(&equals(0), info()), SmtResult::Sat);

    let first = solver.define_const(equals(3), info());
    let second = solver.define_const(equals(5), info());
    let ok3 = Val::Ctor(ok, Box::new(Val::Bits(B64::new(0x33, 8))));
    let ok5 = Val::Ctor(ok, Box::new(Val::Bits(B64::new(0x55, 8))));
    let error = Val::Ctor(err, Box::new(Val::Unit));
    let tail = crate::primop_util::merge_val_mode::<B64, false>(second, &ok5, &error, &mut solver, info()).unwrap();
    let value = crate::primop_util::merge_val_mode::<B64, false>(first, &ok3, &tail, &mut solver, info()).unwrap();

    let shared = empty_shared_state();
    let mut frame = make_frame(vec![Instr::End]);
    frame.vars_mut().insert(result, UVal::Init(value));
    let condition = Exp::Kind(ok, Box::new(Exp::Id(result)));
    let Val::Symbolic(condition) =
        eval_exp(&condition, Arc::make_mut(&mut frame.local_state), &shared, &mut solver, info()).unwrap().into_owned()
    else {
        panic!("调用方的 match 应保留两个结果");
    };

    let mismatch = Term::Var(condition);
    let matches = Term::Not(Box::new(mismatch.clone()));
    assert_eq!(solver.transaction_depth(), 0);
    let before = crate::smt::test_query_count();
    let started = std::time::Instant::now();
    assert!(region_merge::feasible(&frame, &mut solver, &mismatch, info(), &shared).unwrap());
    assert!(region_merge::feasible(&frame, &mut solver, &matches, info(), &shared).unwrap());
    let native_checks = crate::smt::test_query_count() - before;
    eprintln!("合并后 match：原生检查 {native_checks} 次，耗时 {:?}", started.elapsed());
    for byte in 0..=10 {
        let expected = byte == 3 || byte == 5;
        let disagreement = if expected { mismatch.clone() } else { matches.clone() };
        let bad = Term::And(Box::new(equals(byte)), Box::new(disagreement));
        assert_eq!(solver.check_sat_with(&bad, info()), SmtResult::Unsat, "输入 {byte}");
    }
    assert_eq!(native_checks, 0, "两侧均可用完整见证判定");

    solver.assert(equals(0));
    let before = crate::smt::test_query_count();
    assert!(!region_merge::feasible(&frame, &mut solver, &matches, info(), &shared).unwrap());
    assert_eq!(crate::smt::test_query_count() - before, 0, "有限域排除旧 Ok 见证且无需查询");
}

#[test]
fn specialize_branch_reuses_shared_values_but_checks_current_bindings() {
    use crate::ir::VALUE_SYMBOL_VISITS;
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let guard = solver.declare_const(smtlib::Ty::Bool, info());
    let other = solver.declare_const(smtlib::Ty::Bool, info());
    let left = solver.declare_const(smtlib::Ty::BitVec(8), info());
    let right = solver.declare_const(smtlib::Ty::BitVec(8), info());
    let join = solver.fresh();
    let term = Term::Ite(Box::new(Term::Var(guard)), Box::new(Term::Var(left)), Box::new(Term::Var(right)));
    solver.add_join_definition(smtlib::Def::DefineConst(join, term), false, info());
    let name = test_name(957);
    let value = |sym| Val::Vector(vec![Val::Symbolic(sym); 64]);
    let mut frame = make_frame(vec![Instr::End]);
    frame.vars_mut().insert(name, UVal::Init(value(join)));
    crate::executor::frame::push_call_stack(&mut frame);
    frame.lets_mut().insert(name, UVal::Init(value(join)));
    frame.regs_mut().insert(name, false, UVal::Init(value(join)));
    region_merge::specialize::branch(&mut frame, &mut solver, &Term::Var(other), true);
    let before = VALUE_SYMBOL_VISITS.get();
    for _ in 0..32 {
        region_merge::specialize::branch(&mut frame, &mut solver, &Term::Var(other), true);
    }
    assert_eq!(VALUE_SYMBOL_VISITS.get() - before, 0, "未写入的共享绑定只遍历一次");
    let tx = solver.start_transaction();
    solver.add(smtlib::Def::DefineConst(join, Term::Var(left)));
    region_merge::specialize::branch(&mut frame, &mut solver, &Term::Var(guard), true);
    assert_eq!(frame.regs().get_last_if_initialized(name), Some(&value(join)));
    solver.rollback_transaction(tx);
    let mut sibling = frame.clone();
    frame.regs_mut().insert(name, false, UVal::Init(value(right)));
    frame.lets_mut().insert(name, UVal::Init(value(right)));
    region_merge::specialize::branch(&mut frame, &mut solver, &Term::Var(guard), true);
    assert_eq!(frame.regs().get_last_if_initialized(name), Some(&value(right)));
    assert!(matches!(&frame.lets()[&name], UVal::Init(v) if *v == value(right)));
    assert!(matches!(&frame.stack_vars[0][&name], UVal::Init(v) if *v == value(left)));
    region_merge::specialize::branch(&mut sibling, &mut solver, &Term::Var(guard), false);
    assert_eq!(sibling.regs().get_last_if_initialized(name), Some(&value(right)));
    assert!(matches!(&sibling.lets()[&name], UVal::Init(v) if *v == value(right)));
    assert!(matches!(&sibling.stack_vars[0][&name], UVal::Init(v) if *v == value(right)));

    // 在独占表上先缓存无候选的结果，然后原地写回新的汇合值。
    region_merge::specialize::branch(&mut sibling, &mut solver, &Term::Var(guard), true);
    sibling.regs_mut().insert(name, false, UVal::Init(value(join)));
    sibling.lets_mut().insert(name, UVal::Init(value(join)));
    region_merge::specialize::branch(&mut sibling, &mut solver, &Term::Var(guard), true);
    assert_eq!(sibling.regs().get_last_if_initialized(name), Some(&value(left)));
    assert!(matches!(&sibling.lets()[&name], UVal::Init(v) if *v == value(left)));
}
