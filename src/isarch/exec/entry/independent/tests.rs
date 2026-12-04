use super::*;
use isla_lib::bitvector::b64::B64;
use isla_lib::executor::{start_multi, ExecutionLimits, Run, TaskId, TaskState};
use isla_lib::ir::{Def, IRTypeInfo, Symtab, Ty, UVal, RETURN};
use isla_lib::smt::{Event, Model, ModelVal, Tactic};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

#[test]
fn independent_entries_restore_guards_signatures_exceptions_and_effects() {
    isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
    let loc = SourceLoc::unknown();
    let mut symtab = Symtab::new();
    let execute = symtab.intern("zexecute");
    let fault = symtab.intern("zfault");
    let aq = symtab.intern("zaq");
    let rl = symtab.intern("zrl");
    let post = symtab.intern("zpost");
    let read = symtab.intern("zread");
    let result = symtab.intern("zresult");
    let done = symtab.intern("zDone");
    let memory_exception = symtab.intern("zMemory_Exception");
    let args = vec![fault, aq, rl];
    let write = |value| Instr::Copy(Loc::Id(post), IrExp::Bits(B64::new(value, 8)), loc);
    let body: Vec<Instr<Name, B64>> = vec![
        write(9),
        Instr::Jump(IrExp::Id(fault), 14, loc),
        Instr::Jump(IrExp::Id(aq), 8, loc),
        Instr::Jump(IrExp::Id(rl), 6, loc),
        write(17),
        Instr::Goto(12),
        write(18),
        Instr::Goto(12),
        Instr::Jump(IrExp::Id(rl), 11, loc),
        write(19),
        Instr::Goto(12),
        write(20),
        Instr::Call(Loc::Id(RETURN), false, done, vec![IrExp::Id(post)], loc),
        Instr::End,
        Instr::Call(Loc::Id(RETURN), false, memory_exception, vec![IrExp::Unit], loc),
        Instr::End,
    ];
    let defs = vec![
        Def::Union(result, vec![(done, Ty::Bits(8)), (memory_exception, Ty::Unit)]),
        Def::Register(post, Ty::Bits(8), vec![]),
        Def::Register(read, Ty::Bits(8), vec![]),
        Def::Val(execute, vec![Ty::Bool; 3], Ty::Union(result)),
        Def::Fn(execute, args.clone(), body.clone()),
    ];
    let shared = SharedState::new(
        symtab,
        &defs,
        IRTypeInfo::new(&defs),
        HashSet::new(),
        HashSet::new(),
        HashSet::new(),
        vec![],
        vec![],
        vec![],
    );
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let [fault_var, aq_var, rl_var] = [(); 3].map(|()| solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, loc));
    let base = checkpoint(&mut solver);
    let args_values = [fault_var, aq_var, rl_var].map(Val::Symbolic);
    let ret_ty = Ty::Union(result);
    let typed_args = [(fault, &Ty::Bool), (aq, &Ty::Bool), (rl, &Ty::Bool)];
    let mut initial = LocalFrame::new(execute, &typed_args, &ret_ty, Some(&args_values), &body);
    initial.regs_mut().insert(post, false, UVal::Init(Val::Bits(B64::new(0, 8))));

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
            let literal = |sym, value| {
                if value {
                    Exp::Var(sym)
                } else {
                    Exp::Not(Box::new(Exp::Var(sym)))
                }
            };
            solver.assert(literal(aq_var, a));
            solver.assert(literal(rl_var, r));
            let symbol = solver.define_bitvector(bits64(value, 8), loc);
            solver.add_event(Event::ReadReg(read, vec![], Val::Symbolic(symbol)));
            (Val::Bits(B64::new(word, 32)), checkpoint(&mut solver))
        })
        .collect();
        let share = Sharing::Independent { fields: vec![aq_var, rl_var], resume_at: (execute, 2) };
        let entries = plan(encodings, &base, Some(share)).unwrap();
        assert_eq!(entries.len(), 1);
        let task = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(merge));
        let entry = &entries[0];
        let frame = entry.with_frame(initial.clone(), 4);
        let observations = Arc::new(Mutex::new(BTreeMap::new()));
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
                    assert_eq!(solver.check_sat(loc), SmtResult::Sat);
                    let writes: Vec<_> = solver
                        .trace()
                        .to_vec()
                        .into_iter()
                        .rev()
                        .filter_map(|event| match event {
                            Event::WriteReg(name, _, Val::Bits(bits)) if *name == post => Some(bits.lower_u64()),
                            _ => None,
                        })
                        .collect();
                    let encoder_read = solver
                        .trace()
                        .to_vec()
                        .into_iter()
                        .find_map(|event| match event {
                            Event::ReadReg(name, _, value) if *name == read => Some(value.clone()),
                            _ => None,
                        })
                        .unwrap();
                    let mut model = Model::new(&mut solver);
                    let flags = [aq_var, rl_var, fault_var].map(|symbol| match model.get_var(symbol).unwrap() {
                        ModelVal::Exp(Exp::Bool(value)) => value,
                        _ => panic!("预期原编码及异常守卫均限定布尔值"),
                    });
                    let Val::Bits(encoder_value) = model.get_val(&encoder_read).unwrap() else {
                        panic!("预期编码事件值")
                    };
                    let Some(Val::Bits(post_value)) = frame.regs().get_last_if_initialized(post) else {
                        panic!("预期后态值")
                    };
                    match value.as_ref() {
                        Val::Bits(bits) => assert_eq!((ctor, bits), (done, post_value)),
                        Val::Unit => assert_eq!(ctor, memory_exception),
                        _ => panic!("预期固定的返回结构"),
                    }
                    assert!(out
                        .lock()
                        .unwrap()
                        .insert(
                            flags,
                            (post_value.lower_u64(), encoder_value.lower_u64(), writes, frame.path_signature())
                        )
                        .is_none());
                };
                for (frame, point) in siblings {
                    let sibling_solver = Solver::from_checkpoint(solver.context(), point);
                    record(frame, sibling_solver);
                }
                record(frame, solver);
            },
        );
        let observations = observations.lock().unwrap();
        assert_eq!(observations.len(), 8);
        for (flags, post, read, signature) in [
            ([false, false, false], 17, 1, 0x5d72_dafe_c259_6a21),
            ([false, false, true], 9, 1, 0x2634_2ed7_e171_3c1a),
            ([false, true, false], 18, 2, 0x0cf5_fc3e_4e9e_3bd1),
            ([false, true, true], 9, 2, 0x1975_9d2b_937c_b179),
            ([true, false, false], 19, 3, 0xccb5_6585_722b_0eeb),
            ([true, false, true], 9, 3, 0x8b7c_c673_2fa0_37f7),
            ([true, true, false], 20, 4, 0x73fd_77cf_520c_cb5e),
            ([true, true, true], 9, 4, 0x20a1_c6ea_7ed9_2da1),
        ] {
            let (actual_post, actual_read, writes, actual_signature) = &observations[&flags];
            assert_eq!((*actual_post, *actual_read), (post, read));
            if flags[2] {
                assert_eq!(writes, &[9]);
            } else {
                assert_eq!(writes, &[9, post]);
            }
            if !merge {
                assert_eq!(*actual_signature, signature);
            }
        }
    }
}
