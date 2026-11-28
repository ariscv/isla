use super::*;
use crate::memory::{install_seq_memory, Memory};
use smtlib::Exp as Term;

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
        Instr::Copy(Loc::Id(RETURN), Exp::I64(0), info()),
        Instr::Goto(14),
        read(),
        Instr::Copy(Loc::Id(RETURN), Exp::I64(1), info()),
        Instr::End,
    ];
    let mut memory = Memory::new();
    memory.add_symbolic_region(0x1000..0x1008);
    let mut limits = ExecutionLimits::default().with_path_merging(true);
    limits.merge_concrete_values = false;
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
                Event::ReadMem { value: Val::Symbolic(value), .. } => Some(*value),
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
        let ram_rhs = path
            .events
            .iter()
            .rev()
            .find_map(|event| match event {
                Event::Smt(smtlib::Def::Assert(term), ..) => read_equality(term, read),
                _ => None,
            })
            .expect("RAM 读取必须有数组等式");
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
        assert_eq!(mentions_condition(ram_rhs), !reuse_condition, "RAM 读取定义是否还带合并条件");
        assert_eq!(
            mentions_condition(&register_term),
            !reuse_condition,
            "寄存器是否还带合并条件: {register_term:?}, {:?}",
            defs.iter().filter(|(sym, _)| register_term.variables().contains(sym)).collect::<Vec<_>>()
        );
        if reuse_condition {
            let Val::I64(side) = path.value else { panic!("返回值必须确定分支方向") };
            let ctx = Context::new(Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, path.checkpoint.clone());
            for (value, expected) in [(Term::Var(read), 0x11 + side), (register_term, 0x21 + side)] {
                let mismatch = Term::Neq(Box::new(value), Box::new(smtlib::bits64(expected as u64, 8)));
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
