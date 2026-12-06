use super::*;
use crate::smt::{test_queries::with_solver_options, SolverOptions};

#[test]
fn region_register_writes_rollback_and_keep_error_leaf_order() {
    for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
        for no_smt in [false, true] {
            let mut shared = empty_shared_state();
            let register = shared.symtab.intern("zerror_register");
            shared.registers.insert(register, Ty::Bits(8));
            let write = |value| Instr::Copy(Loc::Id(register), Exp::Bits(B64::new(value, 8)), info());
            let mut frame = make_frame(vec![
                Instr::Jump(input(0), 3, info()),
                write(1),
                Instr::Goto(10),
                write(2),
                Instr::Jump(input(1), 7, info()),
                write(3),
                Instr::Goto(9),
                write(4),
                Instr::PrimopBinary(
                    Loc::Id(RETURN),
                    primop::optimistic_assert,
                    Exp::Bool(false),
                    Exp::String("nested".into()),
                    info(),
                ),
                write(5),
                Instr::Copy(Loc::Id(RETURN), Exp::Unit, info()),
                Instr::End,
            ]);
            frame.regs_mut().insert(register, false, UVal::Init(Val::Bits(B64::new(0, 8))));
            let ctx = Context::new(Config::new());
            let mut solver = Solver::new(&ctx);
            for index in 0..2 {
                let condition = solver.declare_const(smtlib::Ty::Bool, info());
                frame.vars_mut().insert(test_name(900 + index), UVal::Init(Val::Symbolic(condition)));
            }
            let mut limits = ExecutionLimits::default().with_path_merging(true);
            limits.merge_strategy = strategy;
            let state = TaskState::new().with_execution_limits(limits);
            let output = Mutex::new(Vec::new());
            with_solver_options(SolverOptions { no_smt, ..Default::default() }, || {
                start_single(
                    frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
                    &shared,
                    &output,
                    &|_, _, result, _, solver, output| {
                        let failed = match result {
                            Ok((Run::Finished(_), frame)) => {
                                assert!(frame.region_merge_records().iter().any(|record| record.branch_pc == 0));
                                false
                            }
                            Err((ExecError::AssertionFailure(..), frame)) => {
                                assert!(frame.arm_error().is_some(), "断言失败须从区域事务交付");
                                true
                            }
                            _ => panic!("区域必须交付正常或断言失败结果"),
                        };
                        let mut writes = solver
                            .trace()
                            .events_with_guards_rev()
                            .filter_map(|(event, _)| match event {
                                Event::WriteReg(reg, accessors, Val::Bits(value)) if *reg == register => {
                                    assert!(accessors.is_empty());
                                    Some(value.lower_u64())
                                }
                                _ => None,
                            })
                            .collect::<Vec<_>>();
                        writes.reverse();
                        output.lock().unwrap().push((failed, writes));
                    },
                )
            });
            let mut rows = output.into_inner().unwrap();
            rows.sort_by_key(|(failed, _)| *failed);
            let [(false, normal), (true, failed)] = rows.as_mut_slice() else {
                panic!("预期一个正常路径和一个错误叶，实际为 {rows:?}");
            };
            assert_eq!(failed, &[2, 4], "{strategy:?}, no_smt={no_smt}");
            normal.sort_unstable();
            assert_eq!(normal, &[1, 2, 3, 5], "{strategy:?}, no_smt={no_smt}");
        }
    }
}

#[test]
fn region_callee_register_write_uses_the_arm_guard() {
    let mut shared = empty_shared_state();
    let register = shared.symtab.intern("zcallee_state");
    let callee = shared.symtab.intern("zset_state");
    shared.registers.insert(register, Ty::Bool);
    let body = vec![
        Instr::Copy(Loc::Id(register), Exp::Bool(true), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Unit, info()),
        Instr::End,
    ];
    shared.functions.insert(callee, (Vec::new(), &Ty::Unit, Box::leak(body.into_boxed_slice())));
    let program = vec![
        Instr::Decl(test_name(800), Ty::Unit, info()),
        Instr::Jump(input(0), 3, info()),
        Instr::Goto(4),
        Instr::Call(Loc::Id(test_name(800)), false, callee, Vec::new(), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(register), info()),
        Instr::End,
    ];
    let run = |merge| {
        paths_with_state(
            program.clone(),
            &shared,
            1,
            ExecutionLimits::default().with_path_merging(merge),
            crate::memory::Memory::new(),
            |frame| frame.regs_mut().assign(register, Val::Bool(false), &shared),
        )
    };
    let forked = run(false);
    let merged = run(true);
    assert_eq!(equivalent_paths(&forked, &merged, 1, true), (2, 1));
    equivalent_register_paths(&forked, &merged, 1);
    let path = &merged[0];
    let writes = path
        .events
        .iter()
        .filter_map(|event| match event {
            Event::WriteReg(name, _, value) if *name == register => Some(value),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(writes, [&Val::Bool(true)]);
}

#[test]
fn region_register_field_writes_keep_order_and_guards() {
    let mut shared = empty_shared_state();
    let register = shared.symtab.intern("zrecord");
    let left = shared.symtab.intern("zleft");
    let right = shared.symtab.intern("zright");
    let pair = shared.symtab.intern("zpair");
    let scratch = test_name(800);
    shared.registers.insert(register, Ty::Struct(pair));
    shared.type_info.structs.insert(pair, BTreeMap::from([(left, Ty::Bits(8)), (right, Ty::Bits(8))]));
    let bits = |value| B64::new(value, 8);
    let write =
        |field, value| Instr::Copy(Loc::Field(Box::new(Loc::Id(register)), field), Exp::Bits(bits(value)), info());
    let read = || {
        Instr::PrimopVariadic(
            Loc::Id(scratch),
            primop::variadic_primops()["read_mem"],
            vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(0x1234, 64)), Exp::I128(1)],
            info(),
        )
    };
    let program = vec![
        Instr::Decl(scratch, Ty::Bits(8), info()),
        Instr::Jump(input(0), 6, info()),
        write(left, 1),
        read(),
        write(right, 2),
        Instr::Goto(9),
        write(right, 3),
        read(),
        write(left, 4),
        Instr::Copy(Loc::Id(RETURN), Exp::Unit, info()),
        Instr::End,
    ];
    let run = |limits| {
        paths_with_state(program.clone(), &shared, 1, limits, crate::memory::Memory::new(), |frame| {
            frame.regs_mut().assign(
                register,
                Val::Struct([(left, Val::Bits(bits(0))), (right, Val::Bits(bits(0)))].into_iter().collect()),
                &shared,
            );
        })
    };
    let plain = run(ExecutionLimits::default().with_path_merging(false));
    let expected = [
        vec![(Some(left), 1, 0), (None, 0x1234, 1), (Some(right), 1, 2)],
        vec![(Some(right), 0, 3), (None, 0x1234, 1), (Some(left), 4, 3)],
    ];
    let observe = |path: &Path, branch| {
        use smtlib::Exp::{Bool, Not, Var};
        let ctx = Context::new(Config::new());
        let mut solver = Solver::from_checkpoint(&ctx, path.checkpoint.clone());
        solver.assert_eq(Var(Sym::from_u32(0)), Bool(branch));
        if solver.check_sat(info()) == SmtResult::Unsat {
            return None;
        }
        let trace = solver.trace().clone();
        let mut observed = Vec::new();
        for (event, guard) in trace.events_with_guards_rev() {
            let entry = match event {
                Event::WriteReg(name, accessors, Val::Struct(fields)) if *name == register => {
                    let [Accessor::Field(field)] = accessors.as_slice() else {
                        panic!("字段写须保留 accessor，实际为 {accessors:?}");
                    };
                    let (Val::Bits(a), Val::Bits(b)) = (&fields[&left], &fields[&right]) else {
                        panic!("字段写须保留本次赋值时的值");
                    };
                    (Some(*field), a.lower_u64(), b.lower_u64())
                }
                Event::ReadMem { address: Val::Bits(address), bytes, .. } => {
                    (None, address.lower_u64(), u64::from(*bytes))
                }
                _ => continue,
            };
            if let Some(guard) = guard {
                if solver.check_sat_with(guard, info()) == SmtResult::Unsat {
                    continue;
                }
                assert_eq!(solver.check_sat_with(&Not(Box::new(guard.clone())), info()), SmtResult::Unsat);
            }
            observed.push(entry);
        }
        observed.reverse();
        Some(observed)
    };
    assert_eq!(plain.len(), 2);
    for (branch, sequence) in [false, true].into_iter().zip(expected.iter()) {
        assert_eq!(plain.iter().filter_map(|path| observe(path, branch)).collect::<Vec<_>>(), [sequence.clone()]);
    }
    for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
        for no_smt in [false, true] {
            let mut limits = ExecutionLimits::default().with_path_merging(true);
            limits.merge_strategy = strategy;
            let merged = with_solver_options(SolverOptions { no_smt, ..Default::default() }, || run(limits));
            assert_eq!(merged.len(), 1, "{strategy:?}, no_smt={no_smt}");
            equivalent_register_paths(&plain, &merged, 1);
            for (branch, sequence) in [false, true].into_iter().zip(expected.iter()) {
                assert_eq!(observe(&merged[0], branch).as_ref(), Some(sequence), "{strategy:?}, no_smt={no_smt}");
            }
        }
    }
}

#[test]
fn nested_register_write_accessors_follow_root_to_leaf() {
    let mut shared = empty_shared_state();
    let [register, root, nested, outer, inner] =
        ["zrecord", "zroot", "znested", "zouter", "zinner"].map(|name| shared.symtab.intern(name));
    shared.registers.insert(register, Ty::Struct(root));
    shared.type_info.structs.insert(root, BTreeMap::from([(outer, Ty::Struct(nested))]));
    shared.type_info.structs.insert(nested, BTreeMap::from([(inner, Ty::Bool)]));
    let location = Loc::Field(Box::new(Loc::Field(Box::new(Loc::Id(register)), outer)), inner);
    let program = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(location.clone(), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Copy(location, Exp::Bool(true), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Unit, info()),
        Instr::End,
    ];
    let value = |bit| {
        Val::Struct([(outer, Val::Struct([(inner, Val::Bool(bit))].into_iter().collect()))].into_iter().collect())
    };
    for (enabled, strategy, expected_count) in [
        (false, crate::config::MergeStrategy::Recursive, 2),
        (true, crate::config::MergeStrategy::Recursive, 1),
        (true, crate::config::MergeStrategy::Flat, 1),
    ] {
        let mut limits = ExecutionLimits::default().with_path_merging(enabled);
        limits.merge_strategy = strategy;
        let paths = paths_with_state(program.clone(), &shared, 1, limits, crate::memory::Memory::new(), |frame| {
            frame.regs_mut().assign(register, value(false), &shared);
        });
        assert_eq!(paths.len(), expected_count);
        for input in [false, true] {
            let mut writes = Vec::new();
            for path in &paths {
                use smtlib::Exp::{Bool, Not, Var};
                let context = Context::new(Config::new());
                let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
                solver.assert_eq(Var(Sym::from_u32(0)), Bool(input));
                if solver.check_sat(info()).is_unsat().unwrap() {
                    continue;
                }
                for (event, guard) in path.checkpoint.trace().as_ref().unwrap().events_with_guards_rev() {
                    if let Event::WriteReg(name, accessors, value) = event {
                        if let Some(guard) = guard {
                            if solver.check_sat_with(guard, info()).is_unsat().unwrap() {
                                continue;
                            }
                            assert_eq!(solver.check_sat_with(&Not(Box::new(guard.clone())), info()), SmtResult::Unsat);
                        }
                        writes.push((*name, accessors.clone(), value.clone()));
                    }
                }
            }
            assert_eq!(writes, [(register, vec![Accessor::Field(outer), Accessor::Field(inner)], value(input))]);
        }
    }
}
