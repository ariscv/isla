use super::*;
use isla_lib::bitvector::b64::B64;
use isla_lib::executor::{start_multi, ExecutionLimits, Run, TaskId, TaskState};
use isla_lib::ir::{Def, IRTypeInfo, Symtab, Ty, UVal, RETURN};
use isla_lib::primop::variadic_primops;
use isla_lib::smt::{Event, Tactic};
use std::sync::{Arc, Mutex};

#[test]
fn independent_entries_restore_guards_signatures_exceptions_and_effects() {
    isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let mut symtab = Symtab::new();
    let [execute, input, amo, aq_field, rl_field, payload] = amo_names(&mut symtab);
    let fault = symtab.intern("zfault");
    let aq = symtab.intern("zaq");
    let rl = symtab.intern("zrl");
    let post = symtab.intern("zpost");
    let encoder_reg = symtab.intern("zread");
    let result = symtab.intern("zresult");
    let done = symtab.intern("zDone");
    let memory_exception = symtab.intern("zMemory_Exception");
    let ast = symtab.intern("zast");
    let amo_kind = symtab.intern("zamo_kind");
    let access_kind = symtab.intern("zaccess_kind");
    let data = symtab.intern("zdata");
    let status = symtab.intern("zstatus");
    let write = |value| Instr::Copy(Loc::Id(post), IrExp::Bits(B64::new(value, 8)), loc);
    let address = IrExp::Bits(B64::new(0x1000, 64));
    let primops = variadic_primops::<B64>();
    let body = vec![
        Instr::Decl(aq, Ty::Bool, loc),
        Instr::Decl(rl, Ty::Bool, loc),
        unpack(amo, input, aq_field, aq),
        unpack(amo, input, rl_field, rl),
        write(9),
        Instr::Jump(IrExp::Id(fault), 23, loc),
        Instr::Jump(IrExp::Id(aq), 12, loc),
        Instr::Jump(IrExp::Id(rl), 10, loc),
        write(17),
        Instr::Goto(16),
        write(18),
        Instr::Goto(16),
        Instr::Jump(IrExp::Id(rl), 15, loc),
        write(19),
        Instr::Goto(16),
        write(20),
        Instr::Init(
            access_kind,
            Ty::Struct(amo_kind),
            IrExp::Struct(amo_kind, vec![(aq_field, IrExp::Id(aq)), (rl_field, IrExp::Id(rl))]),
            loc,
        ),
        Instr::Decl(data, Ty::Bits(8), loc),
        Instr::PrimopVariadic(
            Loc::Id(data),
            primops["platform_read_mem"],
            vec![IrExp::Id(access_kind), IrExp::I128(64), address.clone(), IrExp::I128(1)],
            loc,
        ),
        Instr::Decl(status, Ty::Bool, loc),
        Instr::PrimopVariadic(
            Loc::Id(status),
            primops["platform_write_mem"],
            vec![IrExp::Id(access_kind), IrExp::I128(64), address, IrExp::I128(1), IrExp::Id(data)],
            loc,
        ),
        Instr::Call(Loc::Id(RETURN), false, done, vec![IrExp::Id(post)], loc),
        Instr::End,
        Instr::Call(Loc::Id(RETURN), false, memory_exception, vec![IrExp::Unit], loc),
        Instr::End,
    ];
    let instruction_ty = Ty::Union(ast);
    let ret_ty = Ty::Union(result);
    let defs = vec![
        Def::Struct(payload, vec![(aq_field, Ty::Bool), (rl_field, Ty::Bool)]),
        Def::Struct(amo_kind, vec![(aq_field, Ty::Bool), (rl_field, Ty::Bool)]),
        Def::Union(ast, vec![(amo, Ty::Struct(payload))]),
        Def::Union(result, vec![(done, Ty::Bits(8)), (memory_exception, Ty::Unit)]),
        Def::Register(post, Ty::Bits(8), vec![]),
        Def::Register(encoder_reg, Ty::Bits(8), vec![]),
        Def::Register(fault, Ty::Bool, vec![]),
        Def::Val(execute, vec![instruction_ty.clone()], ret_ty.clone()),
        Def::Fn(execute, vec![input], body.clone()),
    ];
    let shared = state(symtab, &defs);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let [fault_var, aq_var, rl_var, admitted] =
        [(); 4].map(|()| solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, loc));
    let base = checkpoint(&mut solver);
    let instruction = amo_value(amo, [(aq_field, aq_var), (rl_field, rl_var)]);
    let mut initial =
        LocalFrame::new(execute, &[(input, &instruction_ty)], &ret_ty, Some(&[instruction.clone()]), &body);
    initial.regs_mut().insert(fault, false, UVal::Init(Val::Symbolic(fault_var)));
    initial.regs_mut().insert(post, false, UVal::Init(Val::Bits(B64::new(0, 8))));
    initial.memory_mut().add_symbolic_region(0x1000..0x1001);
    let expected = [
        ([false, false, false], 17, 1, 0x5d72_dafe_c259_6a21),
        ([false, false, true], 9, 1, 0x2634_2ed7_e171_3c1a),
        ([false, true, false], 18, 2, 0x0cf5_fc3e_4e9e_3bd1),
        ([false, true, true], 9, 2, 0x1975_9d2b_937c_b179),
        ([true, false, false], 19, 3, 0xccb5_6585_722b_0eeb),
        ([true, false, true], 9, 3, 0x8b7c_c673_2fa0_37f7),
        ([true, true, false], 20, 4, 0x73fd_77cf_520c_cb5e),
        ([true, true, true], 9, 4, 0x20a1_c6ea_7ed9_2da1),
    ];

    for merge in [false, true] {
        let encodings = [
            (false, false, 0x0000_202f, 1),
            (false, true, 0x0200_202f, 2),
            (true, false, 0x0400_202f, 3),
            (true, true, 0x0600_202f, 4),
        ]
        .into_iter()
        .map(|(a, r, word, value)| {
            let mut solver = Solver::from_checkpoint(&ctx, base.clone());
            solver.assert(Exp::Var(admitted));
            solver.assert(literal(aq_var, a));
            solver.assert(literal(rl_var, r));
            let symbol = solver.define_bitvector(bits64(value, 8), loc);
            solver.add_event(Event::ReadReg(encoder_reg, vec![], Val::Symbolic(symbol)));
            (Val::Bits(B64::new(word, 32)), checkpoint(&mut solver))
        })
        .collect();
        let sharing = shared_amo(&instruction, &shared, execute);
        assert!(matches!(sharing, Some(Sharing::Independent { resume_at, .. }) if resume_at == (execute, 6)));
        let entries = plan(encodings, &base, sharing, &solver).unwrap();
        assert_eq!(entries.len(), 1);
        let task = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(merge));
        let entry = &entries[0];
        let frame = entry.with_frame(initial.clone(), 4);
        let observations = Arc::new(Mutex::new([false; 8]));
        start_multi(
            2,
            None,
            vec![frame.task_with_checkpoint(TaskId::fresh(), &task, entry.checkpoint.clone())],
            &shared,
            observations.clone(),
            &|_, _, outcome, _, mut solver, out| {
                let Ok((Run::Finished(Val::Ctor(ctor, value)), mut frame)) = outcome else {
                    panic!("预期正常返回或 Sail 访存异常");
                };
                let siblings = frame.restore_independent_entries(&mut solver).unwrap_or_default();
                let record = |frame: LocalFrame<B64>, mut solver: Solver<B64>| {
                    let point = checkpoint(&mut solver);
                    let (guard, _) =
                        point.project_smt_suffix(&base, Exp::Bool(true)).expect("完整守卫应能投影到初态自由符号");
                    let mut proof = Solver::from_checkpoint(solver.context(), base.clone());
                    let mut matches = expected.iter().enumerate().filter(|(_, (flags, ..))| {
                        let expected_guard = [aq_var, rl_var, fault_var]
                            .into_iter()
                            .zip(flags)
                            .fold(Exp::Var(admitted), |guard, (symbol, &value)| {
                                Exp::And(Box::new(guard), Box::new(literal(symbol, value)))
                            });
                        proof.check_sat_with(&Exp::Neq(Box::new(guard.clone()), Box::new(expected_guard)), loc)
                            == SmtResult::Unsat
                    });
                    let (index, &([a, r, failed], expected_post, expected_read, signature)) =
                        matches.next().expect("完整守卫必须等价于一个固定期望");
                    assert!(matches.next().is_none());
                    assert_eq!(frame.path_signature(), signature, "路径合并={merge}，样本={index}");
                    let Some(Val::Bits(post_value)) = frame.regs().get_last_if_initialized(post) else {
                        panic!("预期后态值");
                    };
                    assert_eq!(post_value.lower_u64(), expected_post);
                    if failed {
                        assert_eq!((ctor, value.as_ref()), (memory_exception, &Val::Unit));
                    } else {
                        assert_eq!((ctor, value.as_ref()), (done, &Val::Bits(*post_value)));
                    }

                    let events = solver.trace().to_vec();
                    let writes: Vec<_> = events
                        .iter()
                        .rev()
                        .filter_map(|event| match event {
                            Event::WriteReg(name, _, Val::Bits(bits)) if *name == post => Some(bits.lower_u64()),
                            _ => None,
                        })
                        .collect();
                    assert_eq!(writes, if failed { vec![9] } else { vec![9, expected_post] });
                    let encoder_reads: Vec<_> = events
                        .iter()
                        .filter_map(|event| match event {
                            Event::ReadReg(name, _, Val::Symbolic(symbol)) if *name == encoder_reg => Some(*symbol),
                            _ => None,
                        })
                        .collect();
                    let &[encoder_value] = encoder_reads.as_slice() else {
                        panic!("预期仅保留当前编码的读寄存器事件")
                    };
                    let access_kinds: Vec<_> = events
                        .iter()
                        .rev()
                        .filter_map(|event| match event {
                            Event::ReadMem { read_kind, .. } => Some((false, (*read_kind).clone())),
                            Event::WriteMem { write_kind, .. } => Some((true, (*write_kind).clone())),
                            _ => None,
                        })
                        .collect();
                    assert_eq!(
                        access_kinds.iter().map(|(write, _)| *write).collect::<Vec<_>>(),
                        if failed { vec![] } else { vec![false, true] }
                    );
                    assert_eq!(
                        solver.check_sat_with(
                            &Exp::Neq(Box::new(Exp::Var(encoder_value)), Box::new(bits64(expected_read, 8))),
                            loc,
                        ),
                        SmtResult::Unsat
                    );
                    for (_, kind) in access_kinds {
                        let Val::Struct(fields) = kind else { panic!("预期访存事件携带 aq 与 rl") };
                        for (field, expected) in [(aq_field, a), (rl_field, r)] {
                            match fields[&field] {
                                Val::Bool(actual) => assert_eq!(actual, expected),
                                Val::Symbolic(symbol) => assert_eq!(
                                    solver.check_sat_with(&literal(symbol, !expected), loc),
                                    SmtResult::Unsat
                                ),
                                _ => panic!("预期布尔访存属性"),
                            }
                        }
                    }
                    assert!(!std::mem::replace(&mut out.lock().unwrap()[index], true));
                };
                for (frame, point) in siblings {
                    let sibling_solver = Solver::from_checkpoint(solver.context(), point);
                    record(frame, sibling_solver);
                }
                record(frame, solver);
            },
        );
        assert_eq!(*observations.lock().unwrap(), [true; 8]);
    }
}

fn amo_names(symtab: &mut Symtab) -> [Name; 6] {
    [
        symtab.intern("zexecute"),
        symtab.intern("zinstruction"),
        symtab.intern("zAMO"),
        symtab.intern("ztuplez3z5enumz0zzamoop_z5bool_z5bool_z5bv5_z5bv5_z5i64_z5bv51"),
        symtab.intern("ztuplez3z5enumz0zzamoop_z5bool_z5bool_z5bv5_z5bv5_z5i64_z5bv52"),
        symtab.intern("zamo_payload"),
    ]
}

fn amo_value(amo: Name, fields: [(Name, Sym); 2]) -> Val<B64> {
    Val::Ctor(
        amo,
        Box::new(Val::Struct(fields.into_iter().map(|(field, symbol)| (field, Val::Symbolic(symbol))).collect())),
    )
}

fn unpack(amo: Name, input: Name, field: Name, slot: Name) -> Instr<Name, B64> {
    Instr::Copy(
        Loc::Id(slot),
        IrExp::Field(Box::new(IrExp::Unwrap(amo, Box::new(IrExp::Id(input)))), field),
        SourceLoc::unknown(),
    )
}

fn state<'ir>(symtab: Symtab<'ir>, defs: &'ir [Def<Name, B64>]) -> SharedState<'ir, B64> {
    SharedState::new(
        symtab,
        defs,
        IRTypeInfo::new(defs),
        HashSet::new(),
        HashSet::new(),
        HashSet::new(),
        vec![],
        vec![],
        vec![],
    )
}

fn literal(symbol: Sym, value: bool) -> Exp<Sym> {
    if value {
        Exp::Var(symbol)
    } else {
        Exp::Not(Box::new(Exp::Var(symbol)))
    }
}

#[test]
fn unpack_must_restore_before_a_possible_global_register_write() {
    isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let mut symtab = Symtab::new();
    let [execute, input, amo, aq, rl, _] = amo_names(&mut symtab);
    let skip = symtab.intern("zskip");
    let global = symtab.intern("zglobal");
    let read_global = symtab.intern("zread_global");
    let defs = [
        Def::Register(global, Ty::Bool, vec![]),
        Def::Register(skip, Ty::Bool, vec![]),
        Def::Val(read_global, vec![], Ty::Bool),
        Def::Fn(read_global, vec![], vec![Instr::Copy(Loc::Id(RETURN), IrExp::Id(global), loc), Instr::End]),
        Def::Val(execute, vec![Ty::Unit], Ty::Bool),
        Def::Fn(
            execute,
            vec![input],
            vec![
                Instr::Jump(IrExp::Id(skip), 2, loc),
                Instr::Decl(global, Ty::Bool, loc),
                unpack(amo, input, aq, global),
                Instr::Call(Loc::Id(RETURN), false, read_global, vec![], loc),
                Instr::Copy(Loc::Id(RETURN), IrExp::Id(global), loc),
                Instr::End,
            ],
        ),
    ];
    let shared = state(symtab, &defs);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let [a, r] = [(); 2].map(|()| solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, loc));
    let instruction = amo_value(amo, [(aq, a), (rl, r)]);
    let Some(Sharing::Independent { resume_at, .. }) = shared_amo(&instruction, &shared, execute) else {
        panic!("预期在可能写入全局寄存器前恢复");
    };
    assert_eq!(resume_at, (execute, 2));
}

#[test]
fn no_smt_keeps_structural_amo_sharing() {
    isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let mut symtab = Symtab::new();
    let [execute, input, amo, aq, rl, _] = amo_names(&mut symtab);
    let defs = [
        Def::Val(execute, vec![Ty::Unit], Ty::Unit),
        Def::Fn(execute, vec![input], vec![Instr::Copy(Loc::Id(RETURN), IrExp::Id(input), loc), Instr::End]),
    ];
    let shared = state(symtab, &defs);
    let mut config = Config::new();
    config.solver_options.no_smt = true;
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    assert!(solver.no_smt());
    let [aq_var, rl_var] = [(); 2].map(|()| solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, loc));
    let base = checkpoint(&mut solver);
    let instruction = amo_value(amo, [(aq, aq_var), (rl, rl_var)]);
    let encodings = [(false, 0x0000_202f), (true, 0x0400_202f)]
        .into_iter()
        .map(|(a, word)| {
            let mut solver = Solver::from_checkpoint(&ctx, base.clone());
            solver.assert(literal(aq_var, a));
            solver.assert(literal(rl_var, false));
            (Val::Bits(B64::new(word, 32)), checkpoint(&mut solver))
        })
        .collect();
    let sharing = super::super::select("riscv", "64", "zAMO").unwrap().sharing(&instruction, &shared, execute);
    let entries = plan(encodings, &base, sharing, &solver).unwrap();
    assert_eq!(entries.len(), 1);
    let group = entries[0].independent.as_ref().unwrap();
    assert_eq!(group.resume_at, (execute, 0));
    assert_eq!(group.members, [0, 1]);
}

#[test]
fn independent_entries_keep_bitvector_marks_from_shared_execution() {
    isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let [aq, rl] = [(); 2].map(|()| solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, loc));
    let shared_mark = solver.declare_const(isla_lib::smt::smtlib::Ty::BitVec(128), loc);
    let base = checkpoint(&mut solver);
    let mut original_marks = Vec::new();
    let encodings = [(false, 0x0000_202f), (true, 0x0400_202f)]
        .into_iter()
        .map(|(a, word)| {
            let mut solver = Solver::from_checkpoint(&ctx, base.clone());
            let original_mark = solver.define_const(bits64(word, 128), loc);
            if a {
                solver.mark_bitvector(original_mark);
            }
            original_marks.push(original_mark);
            solver.assert(literal(aq, a));
            solver.assert(literal(rl, false));
            (Val::Bits(B64::new(word, 32)), checkpoint(&mut solver))
        })
        .collect();
    let mut symtab = Symtab::new();
    let [execute, input, amo, aq_field, rl_field, _] = amo_names(&mut symtab);
    let body = vec![Instr::Copy(Loc::Id(RETURN), IrExp::Id(input), loc), Instr::End];
    let defs = [Def::Val(execute, vec![Ty::Unit], Ty::Unit), Def::Fn(execute, vec![input], body.clone())];
    let shared = state(symtab, &defs);
    let instruction = amo_value(amo, [(aq_field, aq), (rl_field, rl)]);
    let entries = plan(encodings, &base, shared_amo(&instruction, &shared, execute), &solver).unwrap();
    assert_eq!(entries.len(), 1);
    let entry = &entries[0];
    let mut frame = entry.with_frame(LocalFrame::new(execute, &[(input, &Ty::Unit)], &Ty::Unit, None, &body), 2);
    let mut solver = Solver::from_checkpoint(&ctx, entry.checkpoint.clone());
    solver.mark_bitvector(shared_mark);
    let new_mark = solver.define_bitvector(bits64(7, 128), loc);
    let siblings = frame.restore_independent_entries(&mut solver).unwrap();
    assert_eq!(siblings.len(), 1);
    let sibling = Solver::from_checkpoint(&ctx, siblings.into_iter().next().unwrap().1);
    for ((mut restored, acquire), original_mark) in [(solver, false), (sibling, true)].into_iter().zip(original_marks) {
        assert!(restored.is_sail_bitvector(shared_mark));
        assert!(restored.is_sail_bitvector(new_mark));
        assert_eq!(restored.is_sail_bitvector(original_mark), acquire);
        assert_eq!(restored.check_sat_with(&literal(aq, !acquire), loc), SmtResult::Unsat);
        assert_eq!(restored.check_sat_with(&literal(rl, true), loc), SmtResult::Unsat);
        assert_eq!(restored.check_sat(loc), SmtResult::Sat);
    }
}
