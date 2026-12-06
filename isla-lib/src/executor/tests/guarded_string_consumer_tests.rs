use super::*;
use crate::bitvector::b64::B64;

fn guarded_string_consumer(in_caller: bool, strategy: Option<crate::config::MergeStrategy>) {
    use smtlib::Exp::{Bool, Eq, Var};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let info = SourceLoc::unknown();
    let mut shared = SharedState::<B64>::empty(Symtab::new());
    let caller = shared.symtab.intern("zcaller");
    let callee = shared.symtab.intern("zcallee");
    let input = shared.symtab.intern("zinput");
    let label = shared.symtab.intern("zlabel");
    let flag = shared.symtab.intern("zflag");
    let unit = shared.symtab.intern("zunit");
    let copy = |dest, exp| Instr::Copy(Loc::Id(dest), exp, info);
    let mut body = vec![
        Instr::Decl(label, Ty::String, info),
        Instr::Decl(flag, Ty::Bool, info),
        Instr::Jump(Exp::Id(input), 5, info),
        copy(label, Exp::String("p".into())),
        Instr::Goto(6),
        copy(label, Exp::String("q".into())),
        Instr::PrimopBinary(
            Loc::Id(flag),
            primop::binary_primops()["eq_string"],
            Exp::Id(label),
            Exp::String("p".into()),
            info,
        ),
    ];
    let action = vec![
        Instr::Decl(unit, Ty::Unit, info),
        Instr::PrimopBinary(
            Loc::Id(unit),
            primop::binary_primops()["pessimistic_assert"],
            Exp::Id(flag),
            Exp::String("must be p".into()),
            info,
        ),
        copy(RETURN, Exp::Bool(true)),
        Instr::End,
    ];
    let root = if in_caller {
        body.extend([copy(RETURN, Exp::Id(flag)), Instr::End]);
        let callee_body: &'static _ = Box::leak(body.into_boxed_slice());
        shared.functions.insert(callee, (vec![(input, &Ty::Bool)], &Ty::Bool, callee_body));
        body = vec![
            Instr::Decl(flag, Ty::Bool, info),
            Instr::Call(Loc::Id(flag), false, callee, vec![Exp::Id(input)], info),
        ];
        caller
    } else {
        // 调用发生在新汇合点之后的另一条 CFG 路径中。
        body.extend([Instr::Goto(8)]);
        caller
    };
    body.extend(action);
    let root_body: &'static _ = Box::leak(body.into_boxed_slice());

    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let selector = solver.declare_const(smtlib::Ty::Bool, info);
    let frame = LocalFrame::new(root, &[(input, &Ty::Bool)], &Ty::Bool, Some(&[Val::Symbolic(selector)]), root_body);
    let mut limits = ExecutionLimits::default().with_path_merging(strategy.is_some());
    if let Some(strategy) = strategy {
        limits.merge_strategy = strategy;
    }
    let state = TaskState::new().with_execution_limits(limits);
    let observed = Mutex::new(Vec::new());
    start_single(
        frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
        &shared,
        &observed,
        &move |_, _, outcome, _, mut solver, observed| {
            let value = match outcome {
                Ok((Run::Finished(value), _)) => Some(value),
                Err((ExecError::AssertionFailure(..), _)) => None,
                _ => panic!("应正常完成或报告原断言失败"),
            };
            let point = checkpoint(&mut solver);
            let context = Context::new(Config::new());
            for input in [false, true] {
                let mut model_solver = Solver::from_checkpoint(&context, point.clone());
                model_solver.assert(Eq(Box::new(Var(selector)), Box::new(Bool(input))));
                if model_solver.check_sat(info) != SmtResult::Sat {
                    continue;
                }
                let mut model = Model::new(&model_solver);
                let result = value.as_ref().map(|value| model.get_val(value).unwrap());
                observed.lock().unwrap().push((input, result));
            }
        },
    );
    let mut rows = observed.into_inner().unwrap();
    rows.sort_by_key(|(input, ..)| *input);
    let expected = [(false, Some(Val::Bool(true))), (true, None)];
    assert_eq!(rows, expected, "caller={in_caller}, {strategy:?}");
}

#[test]
fn guarded_string_consumer_preserves_pessimistic_assertion_domains() {
    for strategy in [None, Some(crate::config::MergeStrategy::Recursive), Some(crate::config::MergeStrategy::Flat)] {
        guarded_string_consumer(false, strategy);
    }
}

#[test]
fn guarded_string_consumer_preserves_pessimistic_assertion_domains_in_caller() {
    for strategy in [None, Some(crate::config::MergeStrategy::Recursive), Some(crate::config::MergeStrategy::Flat)] {
        guarded_string_consumer(true, strategy);
    }
}
