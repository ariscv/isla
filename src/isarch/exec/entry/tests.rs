use super::*;
use isla_lib::bitvector::b64::B64;
use isla_lib::executor::{start_multi, ExecutionLimits, Run, TaskId, TaskState};
use isla_lib::ir::{Def, IRTypeInfo, Symtab, Ty, UVal, RETURN};
use isla_lib::ir::{Exp as IrExp, Instr, Loc, Op};
use isla_lib::primop::variadic_primops;
use isla_lib::smt::smtlib::bits64;
use isla_lib::smt::{checkpoint, Config, Context, SmtResult, Solver};
use isla_lib::smt::{Event, Tactic};
use std::sync::{Arc, Mutex};

#[test]
fn independent_entries_restore_guards_signatures_exceptions_and_effects() {
    isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let mut symtab = Symtab::new();
    let [execute, input, tag, left_field, right_field, payload] = fixture_names(&mut symtab);
    let fault = symtab.intern("zfault");
    let left = symtab.intern("zleft");
    let right = symtab.intern("zright");
    let post = symtab.intern("zpost");
    let encoder_reg = symtab.intern("zread");
    let result = symtab.intern("zresult");
    let done = symtab.intern("zDone");
    let read_fault = symtab.intern("zReadFault");
    let ast = symtab.intern("zast");
    let properties = symtab.intern("zaccess_properties");
    let access_kind = symtab.intern("zaccess_kind");
    let data = symtab.intern("zdata");
    let status = symtab.intern("zstatus");
    let write = |value| Instr::Copy(Loc::Id(post), IrExp::Bits(B64::new(value, 8)), loc);
    let address = IrExp::Bits(B64::new(0x1000, 64));
    let primops = variadic_primops::<B64>();
    let body = vec![
        Instr::Decl(left, Ty::Bool, loc),
        Instr::Decl(right, Ty::Bool, loc),
        unpack(tag, input, left_field, left),
        unpack(tag, input, right_field, right),
        write(9),
        Instr::Jump(IrExp::Id(fault), 23, loc),
        Instr::Jump(IrExp::Id(left), 12, loc),
        Instr::Jump(IrExp::Id(right), 10, loc),
        write(17),
        Instr::Goto(16),
        write(18),
        Instr::Goto(16),
        Instr::Jump(IrExp::Id(right), 15, loc),
        write(19),
        Instr::Goto(16),
        write(20),
        Instr::Init(
            access_kind,
            Ty::Struct(properties),
            IrExp::Struct(properties, vec![(left_field, IrExp::Id(left)), (right_field, IrExp::Id(right))]),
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
        Instr::Call(Loc::Id(RETURN), false, read_fault, vec![IrExp::Unit], loc),
        Instr::End,
    ];
    let instruction_ty = Ty::Union(ast);
    let ret_ty = Ty::Union(result);
    let defs = vec![
        Def::Struct(payload, vec![(right_field, Ty::Bool), (left_field, Ty::Bool)]),
        Def::Struct(properties, vec![(right_field, Ty::Bool), (left_field, Ty::Bool)]),
        Def::Union(ast, vec![(tag, Ty::Struct(payload))]),
        Def::Union(result, vec![(done, Ty::Bits(8)), (read_fault, Ty::Unit)]),
        Def::Register(post, Ty::Bits(8), vec![]),
        Def::Register(encoder_reg, Ty::Bits(8), vec![]),
        Def::Register(fault, Ty::Bool, vec![]),
        Def::Val(execute, vec![instruction_ty.clone()], ret_ty.clone()),
        Def::Fn(execute, vec![input], body.clone()),
    ];
    let shared = state(symtab, &defs);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let [fault_var, left_var, right_var, admitted] =
        [(); 4].map(|()| solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, loc));
    let base = checkpoint(&mut solver);
    let instruction = fixture_value(tag, [(left_field, left_var), (right_field, right_var)]);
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
        let encodings =
            [(false, false, 0x19, 1), (false, true, 0x5c, 2), (true, false, 0xa4, 3), (true, true, 0xe2, 4)]
                .into_iter()
                .map(|(a, r, word, value)| {
                    let mut solver = Solver::from_checkpoint(&ctx, base.clone());
                    solver.assert(Exp::Var(admitted));
                    // 编码分支在等式外保留一层或两层否定。
                    for (symbol, value) in [(left_var, a), (right_var, r)] {
                        let condition = Exp::Eq(Box::new(Exp::Var(symbol)), Box::new(Exp::Bool(true)));
                        let rejected = Exp::Not(Box::new(condition));
                        solver.assert(if value { Exp::Not(Box::new(rejected)) } else { rejected });
                    }
                    let symbol = solver.define_bitvector(bits64(value, 8), loc);
                    solver.add_event(Event::ReadReg(encoder_reg, vec![], Val::Symbolic(symbol)));
                    (Val::Bits(B64::new(word, 32)), checkpoint(&mut solver))
                })
                .collect();
        let task = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(merge));
        let entries = plan(encodings, &base, execute, &[instruction.clone()], &shared, &task);
        assert_eq!(
            entries[0].group.as_ref().unwrap().resume_at.as_ref(),
            [EntryResume { function: execute, pc: 6, callers: vec![] }]
        );
        assert_eq!(entries.len(), 1);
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
                let siblings = frame.restore_entries(&mut solver).unwrap_or_default();
                let record = |frame: LocalFrame<B64>, mut solver: Solver<B64>| {
                    let point = checkpoint(&mut solver);
                    let (guard, _) =
                        point.project_smt_suffix(&base, Exp::Bool(true)).expect("完整守卫应能投影到初态自由符号");
                    let mut proof = Solver::from_checkpoint(solver.context(), base.clone());
                    let mut matches = expected.iter().enumerate().filter(|(_, (flags, ..))| {
                        let expected_guard = [left_var, right_var, fault_var]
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
                        assert_eq!((ctor, value.as_ref()), (read_fault, &Val::Unit));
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
                        let Val::Struct(fields) = kind else { panic!("预期访存事件携带 left 与 right") };
                        for (field, expected) in [(left_field, a), (right_field, r)] {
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

fn fixture_names(symtab: &mut Symtab) -> [Name; 6] {
    [
        symtab.intern("zBarExec"),
        symtab.intern("zinstruction"),
        symtab.intern("zFooOp"),
        symtab.intern("zsecond"),
        symtab.intern("zfirst"),
        symtab.intern("zenvelope"),
    ]
}

fn fixture_value(tag: Name, fields: [(Name, Sym); 2]) -> Val<B64> {
    Val::Ctor(
        tag,
        Box::new(Val::Struct(fields.into_iter().map(|(field, symbol)| (field, Val::Symbolic(symbol))).collect())),
    )
}

fn unpack(tag: Name, input: Name, field: Name, slot: Name) -> Instr<Name, B64> {
    Instr::Copy(
        Loc::Id(slot),
        IrExp::Field(Box::new(IrExp::Unwrap(tag, Box::new(IrExp::Id(input)))), field),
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
    let [execute, input, tag, left, right, _] = fixture_names(&mut symtab);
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
                unpack(tag, input, left, global),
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
    let instruction = fixture_value(tag, [(left, a), (right, r)]);
    let (points, _) = entry_prefix(execute, &[instruction], &HashSet::from([a, r]), &shared, &TaskState::new());
    assert!(points.contains(&EntryResume { function: execute, pc: 2, callers: vec![] }));
}

#[test]
fn no_smt_keeps_structural_entry_sharing() {
    isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let mut symtab = Symtab::new();
    let [execute, input, tag, left, right, _] = fixture_names(&mut symtab);
    let defs = [
        Def::Val(execute, vec![Ty::Unit], Ty::Unit),
        Def::Fn(
            execute,
            vec![input],
            vec![
                Instr::Init(execute, Ty::Bits(8), IrExp::Call(Op::Bvnot, vec![IrExp::Bits(B64::new(0, 8))]), loc),
                Instr::Copy(Loc::Id(RETURN), IrExp::Id(input), loc),
                Instr::End,
            ],
        ),
    ];
    let shared = state(symtab, &defs);
    let mut config = Config::new();
    config.solver_options.no_smt = true;
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    assert!(solver.no_smt());
    let [left_var, right_var] = [(); 2].map(|()| solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, loc));
    let base = checkpoint(&mut solver);
    let instruction = fixture_value(tag, [(left, left_var), (right, right_var)]);
    let encodings = [(false, 0x19), (true, 0xa4)]
        .into_iter()
        .map(|(a, word)| {
            let mut solver = Solver::from_checkpoint(&ctx, base.clone());
            solver.assert(literal(left_var, a));
            solver.assert(literal(right_var, false));
            (Val::Bits(B64::new(word, 32)), checkpoint(&mut solver))
        })
        .collect();
    let entries = plan(encodings, &base, execute, &[instruction], &shared, &TaskState::new());
    assert_eq!(entries.len(), 1);
    let group = entries[0].group.as_ref().unwrap();
    assert_eq!(group.resume_at.as_ref(), [EntryResume { function: execute, pc: 2, callers: vec![] }]);
    assert_eq!(group.members, [0, 1]);
}

#[test]
fn independent_entries_keep_bitvector_marks_from_shared_execution() {
    isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let [left, right] = [(); 2].map(|()| solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, loc));
    let shared_mark = solver.declare_const(isla_lib::smt::smtlib::Ty::BitVec(128), loc);
    let base = checkpoint(&mut solver);
    let mut original_marks = Vec::new();
    let encodings = [(false, 0x19), (true, 0xa4)]
        .into_iter()
        .map(|(a, word)| {
            let mut solver = Solver::from_checkpoint(&ctx, base.clone());
            let original_mark = solver.define_const(bits64(word, 128), loc);
            if a {
                solver.mark_bitvector(original_mark);
            }
            original_marks.push(original_mark);
            solver.assert(literal(left, a));
            solver.assert(literal(right, false));
            (Val::Bits(B64::new(word, 32)), checkpoint(&mut solver))
        })
        .collect();
    let mut symtab = Symtab::new();
    let [execute, input, tag, left_field, right_field, _] = fixture_names(&mut symtab);
    let body = vec![
        Instr::Init(execute, Ty::Bits(8), IrExp::Call(Op::Bvnot, vec![IrExp::Bits(B64::new(0, 8))]), loc),
        Instr::Copy(Loc::Id(RETURN), IrExp::Id(input), loc),
        Instr::End,
    ];
    let defs = [Def::Val(execute, vec![Ty::Unit], Ty::Unit), Def::Fn(execute, vec![input], body.clone())];
    let shared = state(symtab, &defs);
    let instruction = fixture_value(tag, [(left_field, left), (right_field, right)]);
    let entries = plan(encodings, &base, execute, &[instruction.clone()], &shared, &TaskState::new());
    assert_eq!(entries.len(), 1);
    let entry = &entries[0];
    let mut frame = entry.with_frame(LocalFrame::new(execute, &[(input, &Ty::Unit)], &Ty::Unit, None, &body), 2);
    let mut solver = Solver::from_checkpoint(&ctx, entry.checkpoint.clone());
    solver.mark_bitvector(shared_mark);
    let new_mark = solver.define_bitvector(bits64(7, 128), loc);
    let siblings = frame.restore_entries(&mut solver).unwrap();
    assert_eq!(siblings.len(), 1);
    let sibling = Solver::from_checkpoint(&ctx, siblings.into_iter().next().unwrap().1);
    for ((mut restored, first_flag), original_mark) in
        [(solver, false), (sibling, true)].into_iter().zip(original_marks)
    {
        assert!(restored.is_sail_bitvector(shared_mark));
        assert!(restored.is_sail_bitvector(new_mark));
        assert_eq!(restored.is_sail_bitvector(original_mark), first_flag);
        assert_eq!(restored.check_sat_with(&literal(left, !first_flag), loc), SmtResult::Unsat);
        assert_eq!(restored.check_sat_with(&literal(right, true), loc), SmtResult::Unsat);
        assert_eq!(restored.check_sat(loc), SmtResult::Sat);
    }
}

#[test]
fn finite_fields_resume_inside_a_callee_at_the_first_consumption() {
    isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    for early in [false, true] {
        let mut symtab = Symtab::new();
        let [root, input, tag, signal, sample, payload] = fixture_names(&mut symtab);
        let variant = symtab.intern("zpacket");
        let helper = symtab.intern("zreshape");
        let arg = symtab.intern("zcontrol");
        let data = symtab.intern("zdata");
        let alias = symtab.intern("zalias");
        let intermediate = symtab.intern("zintermediate");
        let eight = Ty::Bits(8);
        let packet = Ty::Union(variant);
        let mut body = vec![
            Instr::Decl(arg, eight.clone(), loc),
            Instr::Decl(data, eight.clone(), loc),
            unpack(tag, input, signal, arg),
            unpack(tag, input, sample, data),
            Instr::Call(Loc::Id(RETURN), false, helper, vec![IrExp::Id(data), IrExp::Id(arg)], loc),
            Instr::End,
        ];
        let add = |target, lhs, rhs| Instr::Init(target, eight.clone(), IrExp::Call(Op::Bvadd, vec![lhs, rhs]), loc);
        let mut suffix = vec![
            Instr::Init(alias, eight.clone(), IrExp::Id(arg), loc),
            add(intermediate, IrExp::Id(data), IrExp::Bits(B64::new(11, 8))),
            Instr::Copy(Loc::Id(RETURN), IrExp::Call(Op::Bvadd, vec![IrExp::Id(intermediate), IrExp::Id(alias)]), loc),
            Instr::End,
        ];
        if early {
            suffix.swap(1, 2);
            suffix[1] =
                Instr::Copy(Loc::Id(RETURN), IrExp::Call(Op::Bvadd, vec![IrExp::Id(data), IrExp::Id(alias)]), loc);
        }
        let defs = [
            Def::Struct(payload, vec![(sample, eight.clone()), (signal, eight.clone())]),
            Def::Union(variant, vec![(tag, Ty::Struct(payload))]),
            Def::Val(root, vec![packet.clone()], eight.clone()),
            Def::Fn(root, vec![input], std::mem::take(&mut body)),
            Def::Val(helper, vec![eight.clone(), eight.clone()], eight.clone()),
            Def::Fn(helper, vec![data, arg], suffix),
        ];
        let shared = state(symtab, &defs);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let field = solver.declare_bitvector(8, loc);
        let word = solver.declare_bitvector(8, loc);
        let base = checkpoint(&mut solver);
        let instruction = fixture_value(tag, [(signal, field), (sample, word)]);
        let args = [instruction];
        let samples = [2, 17, 34, 58];
        let equal = |lhs, rhs| Exp::Eq(Box::new(lhs), Box::new(rhs));
        let encodings: Vec<_> = samples
            .into_iter()
            .map(|sample| {
                let mut solver = Solver::from_checkpoint(&ctx, base.clone());
                solver.assert(equal(Exp::Var(field), bits64(sample, 8)));
                // 保留编码器可能混用的两种 SMT 位向量字面量表示。
                solver.assert(equal(Exp::Bits(B64::new(sample, 8).to_vec()), Exp::Var(field)));
                solver.assert(Exp::Not(Box::new(equal(Exp::Var(word), bits64(0, 8)))));
                (Val::Bits(B64::new(sample, 8)), checkpoint(&mut solver))
            })
            .collect();
        let task = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
        let shared_entries = plan(encodings.clone(), &base, root, &args, &shared, &task);
        if early {
            assert_eq!(shared_entries.iter().map(Entry::members).collect::<Vec<_>>(), [&[0], &[1], &[2], &[3]]);
        } else {
            assert_eq!(shared_entries.len(), 1);
            assert_eq!(shared_entries[0].members(), [0, 1, 2, 3]);
            assert_eq!(
                shared_entries[0].group.as_ref().unwrap().resume_at.as_ref(),
                [EntryResume { function: helper, pc: 2, callers: vec![(root, 4)] }]
            );
        }

        let execute_entries = |entries: Vec<Entry<B64>>| {
            let (params, ty, ir) = &shared.functions[&root];
            let initial = LocalFrame::new(root, params, ty, Some(&args), ir);
            let tasks = entries
                .into_iter()
                .map(|entry| {
                    entry.with_frame(initial.clone(), 4).task_with_checkpoint(TaskId::fresh(), &task, entry.checkpoint)
                })
                .collect();
            let collected = Arc::new(Mutex::new(HashMap::new()));
            start_multi(2, None, tasks, &shared, Arc::clone(&collected), &|_, _, result, _, mut solver, out| {
                let Ok((Run::Finished(value), frame)) = result else { panic!("预期返回位向量") };
                let output = isla_lib::primop_util::smt_value(&value, loc).unwrap();
                let relation = checkpoint(&mut solver).project_smt_suffix(&base, output).unwrap();
                assert!(out.lock().unwrap().insert(frame.path_signature(), relation).is_none());
            });
            Arc::try_unwrap(collected).unwrap().into_inner().unwrap()
        };
        let combined = execute_entries(shared_entries);
        let direct = execute_entries(entries(encodings));
        assert_eq!(combined.len(), 4);
        assert_eq!(direct.len(), 4);
        for (signature, (guard, output)) in combined {
            let (direct_guard, direct_output) = direct.get(&signature).unwrap();
            let changed_guard = Exp::Not(Box::new(equal(guard.clone(), direct_guard.clone())));
            let changed_output =
                Exp::And(Box::new(guard), Box::new(Exp::Not(Box::new(equal(output, direct_output.clone())))));
            let counterexample = Exp::Or(Box::new(changed_guard), Box::new(changed_output));
            assert_eq!(solver.check_sat_with(&counterexample, loc), SmtResult::Unsat);
        }
    }
}

#[test]
fn selector_bindings_preserve_correlated_domains() {
    isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let field = solver.declare_bitvector(8, loc);
    let data = solver.declare_bitvector(8, loc);
    let equal = |lhs, rhs| Exp::Eq(Box::new(lhs), Box::new(rhs));
    let base = checkpoint(&mut solver);
    let make = |base: &Checkpoint<B64>, value, coupled: bool| {
        let mut solver = Solver::from_checkpoint(&ctx, base.clone());
        solver.assert(equal(Exp::Var(field), bits64(value, 8)));
        if coupled {
            solver.assert(equal(Exp::Var(data), Exp::Var(field)));
        }
        (Val::Bits(B64::new(value, 8)), checkpoint(&mut solver))
    };
    let mut symtab = Symtab::new();
    let root = symtab.intern("zannotate");
    let arg = symtab.intern("zvalue");
    let defs = [
        Def::Val(root, vec![Ty::Bits(8)], Ty::Bits(8)),
        Def::Fn(
            root,
            vec![arg],
            vec![
                Instr::Init(root, Ty::Bits(8), IrExp::Call(Op::Bvnot, vec![IrExp::Bits(B64::new(0, 8))]), loc),
                Instr::Copy(Loc::Id(RETURN), IrExp::Id(arg), loc),
                Instr::End,
            ],
        ),
    ];
    let shared = state(symtab, &defs);
    let task = TaskState::new();
    let args = [Val::Symbolic(field)];
    assert_eq!(plan(vec![make(&base, 3, true), make(&base, 5, true)], &base, root, &args, &shared, &task).len(), 2);
    assert_eq!(plan(vec![make(&base, 3, false), make(&base, 5, false)], &base, root, &args, &shared, &task).len(), 1);

    let alias = solver.define_const(equal(Exp::Var(data), Exp::Var(field)), loc);
    solver.assert(Exp::Var(alias));
    let correlated = checkpoint(&mut solver);
    assert_eq!(
        plan(vec![make(&correlated, 3, false), make(&correlated, 5, false)], &correlated, root, &args, &shared, &task)
            .len(),
        2
    );
}

#[test]
fn enum_fields_are_forwarded_through_local_call_results() {
    use isla_lib::smt::{smtlib::Ty as SmtTy, EnumMember};

    isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let mut symtab = Symtab::new();
    let root = symtab.intern("zstage");
    let helper = symtab.intern("zcarry");
    let selector = symtab.intern("zselector");
    let alias = symtab.intern("zalias");
    let enum_name = symtab.intern("zpalette");
    let colors = ["zwhite", "zblack", "zgrey"].map(|name| symtab.intern(name)).to_vec();
    let ty = Ty::Enum(enum_name);
    let defs = [
        Def::Enum(enum_name, colors),
        Def::Val(root, vec![ty.clone()], ty.clone()),
        Def::Fn(
            root,
            vec![selector],
            vec![
                Instr::Decl(alias, ty.clone(), loc),
                Instr::Call(Loc::Id(alias), false, helper, vec![IrExp::Id(selector)], loc),
                Instr::Copy(Loc::Id(RETURN), IrExp::Id(alias), loc),
                Instr::End,
            ],
        ),
        Def::Val(helper, vec![ty.clone()], ty.clone()),
        Def::Fn(
            helper,
            vec![selector],
            vec![
                Instr::Init(alias, Ty::Bits(8), IrExp::Call(Op::Bvnot, vec![IrExp::Bits(B64::new(0, 8))]), loc),
                Instr::Copy(Loc::Id(RETURN), IrExp::Id(selector), loc),
                Instr::End,
            ],
        ),
    ];
    let shared = state(symtab, &defs);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let enum_id = solver.get_enum(enum_name, 3);
    let value = solver.declare_const(SmtTy::Enum(enum_id), loc);
    let base = checkpoint(&mut solver);
    let encodings = (0..3)
        .map(|member| {
            let mut arm = Solver::from_checkpoint(&ctx, base.clone());
            let expression = Exp::Enum(EnumMember { enum_id, member });
            arm.assert(Exp::Eq(Box::new(expression), Box::new(Exp::Var(value))));
            (Val::Bits(B64::new(member as u64, 2)), checkpoint(&mut arm))
        })
        .collect();
    let entries = plan(encodings, &base, root, &[Val::Symbolic(value)], &shared, &TaskState::new());
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].members(), [0, 1, 2]);
    assert_eq!(
        entries[0].group.as_ref().unwrap().resume_at.as_ref(),
        [EntryResume { function: root, pc: 3, callers: vec![] }]
    );
}
