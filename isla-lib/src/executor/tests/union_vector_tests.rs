//! 联合值向量的通用下标选择；具体下标旧路径作为语义对照。
use super::*;
use crate::primop_util::{build_vector_ite, smt_i128, smt_i64};
use crate::smt::smtlib::Exp as S;

fn record(value: Val<B64>) -> Val<B64> {
    Val::Struct(StructFields::from_iter([(test_name(1502), value), (test_name(1503), Val::Bool(true))]))
}

fn item(value: Val<B64>) -> Val<B64> {
    Val::Ctor(test_name(1501), Box::new(record(value)))
}

fn empty() -> Val<B64> {
    Val::Ctor(test_name(1500), Box::new(Val::Unit))
}

// 预期构造子已由枚举下标确定；比较标签及该标签的全部可观察载荷。
fn differences(actual: &Val<B64>, expected: &Val<B64>) -> Vec<S<Sym>> {
    match (actual, expected) {
        (Val::SymbolicCtor(tag, cases), Val::Ctor(name, payload)) => {
            let mut result = vec![S::Neq(Box::new(S::Var(*tag)), Box::new(name.to_smt()))];
            result.extend(differences(&cases[name], payload));
            result
        }
        (Val::Ctor(a, x), Val::Ctor(b, y)) => {
            assert_eq!(a, b);
            differences(x, y)
        }
        (Val::Struct(a), Val::Struct(b)) => {
            assert_eq!(a.len(), b.len());
            b.iter().flat_map(|(name, value)| differences(&a[name], value)).collect()
        }
        _ if actual == expected => vec![],
        _ => vec![S::Neq(Box::new(smt_value(actual, info()).unwrap()), Box::new(smt_value(expected, info()).unwrap()))],
    }
}

#[test]
fn union_vector_repeated_updates_match_enumerated_indices() {
    for width in [64, 128] {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let i = solver.declare_const(smtlib::Ty::BitVec(width), info());
        let k = solver.declare_const(smtlib::Ty::BitVec(width), info());
        let j = solver.declare_const(smtlib::Ty::BitVec(2), info());
        for index in [i, k] {
            solver.assert(S::Bvult(
                Box::new(S::Var(index)),
                Box::new(if width == 64 { smt_i64(3) } else { smt_i128(3) }),
            ));
        }
        solver.assert(S::Bvult(Box::new(S::Var(j)), Box::new(smtlib::bits64(3, 2))));
        let flag = solver.declare_const(smtlib::Ty::Bool, info());
        let data = Val::Symbolic(solver.declare_bitvector(8, info()));
        let other = Val::Symbolic(solver.declare_bitvector(8, info()));
        let choice = symbolic_ctor_choice(
            flag,
            (test_name(1500), Val::Unit),
            (test_name(1501), record(data.clone())),
            &mut solver,
        );
        let initial = Val::Vector(vec![empty(), item(data.clone()), choice]);
        let mut frame = make_frame(vec![Instr::End]);
        let once = primop::vector_update(
            vec![initial, Val::Symbolic(i), item(other.clone())],
            &mut solver,
            &mut frame,
            info(),
        )
        .unwrap();
        let twice =
            primop::vector_update(vec![once, Val::Symbolic(k), empty()], &mut solver, &mut frame, info()).unwrap();
        let selected = primop::vector_access(twice.clone(), Val::Symbolic(j), &mut solver, info()).unwrap();
        for a in 0..3 {
            for b in 0..3 {
                for c in 0..3 {
                    for is_empty in [false, true] {
                        let tx = solver.start_transaction_with_guard(Some(S::Bool(true)));
                        solver.assert_eq(S::Var(i), if width == 64 { smt_i64(a) } else { smt_i128(i128::from(a)) });
                        solver.assert_eq(S::Var(k), if width == 64 { smt_i64(b) } else { smt_i128(i128::from(b)) });
                        solver.assert_eq(S::Var(j), smtlib::bits64(c, 2));
                        solver.assert_eq(S::Var(flag), S::Bool(is_empty));
                        let mut oracle =
                            vec![empty(), item(data.clone()), if is_empty { empty() } else { item(data.clone()) }];
                        oracle[a as usize] = item(other.clone());
                        oracle[b as usize] = empty();
                        let expected = &oracle[c as usize];
                        let concrete_read =
                            primop::vector_access(twice.clone(), Val::I128(i128::from(c)), &mut solver, info())
                                .unwrap();
                        for actual in [&selected, &concrete_read] {
                            for difference in differences(actual, expected) {
                                assert!(
                                    solver.check_sat_with(&difference, info()).is_unsat().unwrap(),
                                    "任意载荷下均须与枚举路径等价"
                                );
                            }
                        }
                        assert!(solver.check_sat(info()).is_sat().unwrap(), "不得排除任何合法下标组合");
                        let mut model = Model::new(&solver);
                        assert_eq!(model.get_val(&selected).unwrap(), model.get_val(expected).unwrap());
                        drop(model);
                        solver.rollback_transaction(tx);
                    }
                }
            }
        }
    }
}

#[test]
fn union_vector_preflight_rejects_unrepresentable_payload_without_definitions() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let cond = solver.declare_const(smtlib::Ty::Bool, info());
    let tag = test_name(1501);
    let small = record(Val::Bits(B64::new(1, 8)));
    let mut extra = match small.clone() {
        Val::Struct(fields) => fields,
        _ => unreachable!(),
    };
    extra.insert(test_name(1504), Val::Unit);
    for (left, right) in [
        (small.clone(), Val::Struct(extra)),
        (small, record(Val::Bits(B64::new(1, 16)))),
        (Val::Vector(vec![Val::Bool(false)]), Val::Vector(vec![])),
        (Val::Unit, Val::Bool(false)),
        (Val::String("a".into()), Val::String("b".into())),
    ] {
        let left = Val::Ctor(tag, Box::new(left));
        let right = Val::Ctor(tag, Box::new(right));
        for (left, right) in [(&left, &right), (&right, &left)] {
            let before = format!("{:?}", solver.trace().to_vec());
            assert!(matches!(
                build_vector_ite(cond, left, right, &mut solver, info()),
                Err(ExecError::IncompatibleMerge | ExecError::NoSymbolicType)
            ));
            assert_eq!(format!("{:?}", solver.trace().to_vec()), before, "纯结构检查不得留下部分定义");
        }
    }
}

#[test]
fn union_vector_unsupported_payload_uses_original_index_retry() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let index = solver.declare_const(smtlib::Ty::BitVec(128), info());
    solver.assert(S::Bvult(Box::new(S::Var(index)), Box::new(smt_i128(2))));
    let initial = Val::Vector(vec![item(Val::Bits(B64::new(0, 8))), item(Val::Bits(B64::new(0, 16)))]);
    let mut frame = make_frame(vec![Instr::End]);
    assert!(matches!(
        primop::vector_access(initial.clone(), Val::Symbolic(index), &mut solver, info()),
        Err(ExecError::SymbolicLength("vector_access", _, _))
    ));
    assert!(matches!(
        primop::vector_update(
            vec![initial.clone(), Val::Symbolic(index), item(Val::Bits(B64::new(1, 8)))],
            &mut solver,
            &mut frame,
            info()
        ),
        Err(ExecError::SymbolicLength("vector_update", _, _))
    ));
    solver.assert_eq(S::Var(index), smt_i128(1));
    assert_eq!(
        primop::vector_access(initial.clone(), Val::Symbolic(index), &mut solver, info()).unwrap(),
        item(Val::Bits(B64::new(0, 16)))
    );
    let updated = primop::vector_update(
        vec![initial, Val::Symbolic(index), item(Val::Bits(B64::new(1, 8)))],
        &mut solver,
        &mut frame,
        info(),
    )
    .unwrap();
    assert_eq!(
        primop::vector_access(updated, Val::I128(1), &mut solver, info()).unwrap(),
        item(Val::Bits(B64::new(1, 8)))
    );
}

#[test]
fn union_vector_wrong_tag_keeps_success_and_error_input_domains() {
    for merging in [false, true] {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let index = solver.declare_const(smtlib::Ty::BitVec(128), info());
        solver.assert(S::Bvult(Box::new(S::Var(index)), Box::new(smt_i128(2))));
        let vector = test_name(1505);
        let n = test_name(1506);
        let selected = test_name(1507);
        let mut frame = make_frame(vec![
            Instr::PrimopVariadic(
                Loc::Id(vector),
                primop::variadic_primops()["vector_update"],
                vec![Exp::Id(vector), Exp::Id(n), Exp::Id(selected)],
                info(),
            ),
            Instr::PrimopBinary(
                Loc::Id(selected),
                primop::binary_primops()["vector_access"],
                Exp::Id(vector),
                Exp::I128(0),
                info(),
            ),
            Instr::Copy(Loc::Id(RETURN), Exp::Unwrap(test_name(1500), Box::new(Exp::Id(selected))), info()),
            Instr::End,
        ]);
        frame.vars_mut().insert(vector, UVal::Init(Val::Vector(vec![empty(), empty()])));
        frame.vars_mut().insert(n, UVal::Init(Val::Symbolic(index)));
        frame.vars_mut().insert(selected, UVal::Init(item(Val::Bits(B64::new(9, 8)))));
        let state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(merging));
        let observed = Mutex::new(Vec::new());
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            &empty_shared_state(),
            &observed,
            &|_, _, result, _, mut solver, observed| {
                let error = match result {
                    Ok((Run::Finished(_), _)) => false,
                    Err((ExecError::Type(..), _)) => true,
                    _ => panic!("只能完成或报告标签错误"),
                };
                for value in 0..2 {
                    if solver
                        .check_sat_with(&S::Eq(Box::new(S::Var(index)), Box::new(smt_i128(value))), info())
                        .is_sat()
                        .unwrap()
                    {
                        observed.lock().unwrap().push((value, error));
                    }
                }
            },
        );
        let mut actual = observed.into_inner().unwrap();
        actual.sort();
        assert_eq!(actual, vec![(0, true), (1, false)], "错误域不能被标签合并吞掉");
    }
}

#[test]
fn union_vector_rejected_region_restores_frame_trace_and_solver() {
    check_union_vector_delivery(true);
}

#[test]
fn union_vector_incompatible_returns_keep_both_guarded_updates() {
    check_union_vector_delivery(false);
}

fn check_union_vector_delivery(reject_region: bool) {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    let index = solver.declare_const(smtlib::Ty::BitVec(128), info());
    solver.assert(S::Bvult(Box::new(S::Var(index)), Box::new(smt_i128(2))));
    let vector = test_name(1510);
    let n = test_name(1511);
    let value = test_name(1512);
    let mut frame = make_frame(vec![
        Instr::Jump(Exp::Id(test_name(1513)), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(6),
        Instr::PrimopVariadic(
            Loc::Id(vector),
            primop::variadic_primops()["vector_update"],
            vec![Exp::Id(vector), Exp::Id(n), Exp::Id(value)],
            info(),
        ),
        Instr::Copy(Loc::Id(RETURN), Exp::String("different".into()), info()),
        if reject_region {
            Instr::PrimopReset(
                Loc::Id(test_name(1514)),
                Arc::new(|_, _, _| Err(ExecError::Timeout)),
                primop::Effect::Pure,
                None,
                info(),
            )
        } else {
            Instr::Goto(6)
        },
        Instr::End,
    ]);
    let initial = Val::Vector(vec![empty(), empty()]);
    frame.vars_mut().insert(vector, UVal::Init(initial.clone()));
    frame.vars_mut().insert(n, UVal::Init(Val::Symbolic(index)));
    frame.vars_mut().insert(value, UVal::Init(item(Val::Bits(B64::new(7, 8)))));
    frame.vars_mut().insert(test_name(1513), UVal::Init(Val::Symbolic(condition)));
    // 先检查新标签和载荷定义确实由同一求解器事务管理。
    let before = format!("{:?}", solver.trace().to_vec());
    let tx = solver.start_transaction_with_guard(Some(S::Bool(true)));
    let updated = primop::vector_update(
        vec![initial.clone(), Val::Symbolic(index), item(Val::Bits(B64::new(7, 8)))],
        &mut solver,
        &mut frame,
        info(),
    )
    .unwrap();
    let mut symbols = HashSet::default();
    let observed = primop::vector_access(updated, Val::I128(0), &mut solver, info()).unwrap();
    observed.collect_symbolic_variables(&mut symbols);
    symbols.remove(&index);
    assert_eq!(symbols.len(), 1, "更新后的联合向量元素包含一个片内符号");
    solver.rollback_transaction(tx);
    assert!(symbols.iter().all(|sym| solver.scalar_sort(*sym).is_none()));
    assert_eq!(solver.scalar_sort(index), Some(smtlib::Ty::BitVec(128)));
    assert_eq!(format!("{:?}", solver.trace().to_vec()), before);
    let limits = ExecutionOptions::default().with_path_merging(true);
    let state = TaskState::new().with_execution_options(limits);
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let queue = Worker::new_lifo();
    let mut fraction = Fraction::one();
    let outcome = region_merge::try_region(
        condition,
        3,
        0,
        TaskId::fresh(),
        &mut fraction,
        PathTimeout::unlimited(),
        None,
        &SingleForkSink { queue: &queue },
        &mut frame,
        &state,
        &shared,
        &mut solver,
        info(),
    )
    .unwrap();
    if !reject_region {
        assert!(matches!(outcome, region_merge::RegionResult::Merged));
        let task = queue.pop().expect("两个不兼容组必须分别交付");
        assert!(queue.is_empty());
        let mut sibling = Solver::from_checkpoint(&ctx, task.checkpoint);
        let (def, event) = task.fork_cond.expect("分开的组必须带有守卫");
        sibling.add_event(event);
        sibling.add(def);
        let mut seen = Vec::new();
        for (group, mut group_solver) in [(frame, solver), (unfreeze_frame(&task.frame), sibling)] {
            assert_eq!(group.pc, 6);
            assert_eq!(group_solver.transaction_depth(), 0);
            let flag = match &group.vars()[&RETURN] {
                UVal::Init(Val::Bool(false)) => false,
                UVal::Init(Val::String(label)) if label == "different" => true,
                ret => panic!("未知返回值 {ret:?}"),
            };
            assert!(group_solver
                .check_sat_with(&S::Neq(Box::new(S::Var(condition)), Box::new(S::Bool(flag))), info())
                .is_unsat()
                .unwrap());
            let UVal::Init(values) = &group.vars()[&vector] else { panic!("片段必须保留向量") };
            for selected in 0..2 {
                let tx = group_solver.start_transaction();
                group_solver.assert_eq(S::Var(index), smt_i128(selected));
                assert!(group_solver.check_sat(info()).is_sat().unwrap());
                for position in 0..2 {
                    let actual =
                        primop::vector_access(values.clone(), Val::I128(position), &mut group_solver, info()).unwrap();
                    let expected = if flag && position == selected { item(Val::Bits(B64::new(7, 8))) } else { empty() };
                    for difference in differences(&actual, &expected) {
                        assert!(group_solver.check_sat_with(&difference, info()).is_unsat().unwrap());
                    }
                }
                group_solver.rollback_transaction(tx);
            }
            seen.push(flag);
        }
        seen.sort();
        assert_eq!(seen, [false, true]);
        return;
    }
    assert!(queue.is_empty() && fraction.is_one(), "真正回滚后不能交付任务或修改份额");
    assert!(matches!(outcome, region_merge::RegionResult::Rejected));
    assert_eq!(shared.execution_stats.merge_json()["candidate_attempts"], 1);
    assert_eq!(solver.transaction_depth(), 0);
    assert_eq!(format!("{:?}", solver.trace().to_vec()), before);
    assert_eq!(frame.pc, 0);
    let UVal::Init(actual) = &frame.vars()[&vector] else { panic!("向量必须初始化") };
    assert_eq!(actual, &initial);
    assert!(frame.region_merge_records().is_empty());
    assert!(frame.local_state.speculative_access.is_none());
    for selected in 0..2 {
        for flag in [false, true] {
            let tx = solver.start_transaction_with_guard(Some(S::Bool(true)));
            solver.assert_eq(S::Var(index), smt_i128(selected));
            solver.assert_eq(S::Var(condition), S::Bool(flag));
            assert!(solver.check_sat(info()).is_sat().unwrap(), "失败推演不得缩小输入域");
            solver.rollback_transaction(tx);
        }
    }
}

#[test]
fn union_vector_bounds_keep_old_errors_for_all_index_widths() {
    for width in [64, 128] {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let n = solver.declare_const(smtlib::Ty::BitVec(width), info());
        let mut frame = make_frame(vec![Instr::End]);
        let initial = Val::Vector(vec![empty(), item(Val::Bits(B64::new(1, 8)))]);
        for value in [-1, 2, 1_i128 << 64] {
            assert!(matches!(
                primop::vector_access(initial.clone(), Val::I128(value), &mut solver, info()),
                Err(ExecError::OutOfBounds(_))
            ));
            assert!(matches!(
                primop::vector_update(
                    vec![initial.clone(), Val::I128(value), empty()],
                    &mut solver,
                    &mut frame,
                    info()
                ),
                Err(ExecError::OutOfBounds(_))
            ));
        }
        for values in [Val::Vector(vec![]), initial.clone()] {
            let tx = solver.start_transaction_with_guard(Some(S::Bool(true)));
            solver.assert_eq(S::Var(n), if width == 64 { smt_i64(2) } else { smt_i128(2) });
            assert!(matches!(
                primop::vector_access(values.clone(), Val::Symbolic(n), &mut solver, info()),
                Err(ExecError::OutOfBounds(_))
            ));
            assert!(matches!(
                primop::vector_update(vec![values, Val::Symbolic(n), empty()], &mut solver, &mut frame, info()),
                Err(ExecError::OutOfBounds(_))
            ));
            solver.rollback_transaction(tx);
        }
        solver.assert(S::Bvule(Box::new(S::Var(n)), Box::new(if width == 64 { smt_i64(2) } else { smt_i128(2) })));
        assert!(matches!(
            primop::vector_access(initial.clone(), Val::Symbolic(n), &mut solver, info()),
            Err(ExecError::SymbolicLength("vector_access", _, _))
        ));
        assert!(matches!(
            primop::vector_update(vec![initial, Val::Symbolic(n), empty()], &mut solver, &mut frame, info()),
            Err(ExecError::SymbolicLength("vector_update", _, _))
        ));
        for value in 0..3 {
            assert!(solver
                .check_sat_with(
                    &S::Eq(
                        Box::new(S::Var(n)),
                        Box::new(if width == 64 { smt_i64(value) } else { smt_i128(i128::from(value)) })
                    ),
                    info()
                )
                .is_sat()
                .unwrap());
        }
    }
}

#[test]
fn union_vector_nested_union_and_enum_payload_keep_sorts_and_kind() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let cond = solver.declare_const(smtlib::Ty::Bool, info());
    let enumeration = solver.get_enum(test_name(1520), 2);
    let scalar = Val::Symbolic(solver.declare_const(smtlib::Ty::Enum(enumeration), info()));
    let concrete = Val::Enum(enumeration.first_member());
    let left = item(Val::Vector(vec![empty(), item(scalar)]));
    let right = item(Val::Vector(vec![item(concrete.clone()), item(concrete)]));
    let actual = build_vector_ite(cond, &left, &right, &mut solver, info()).unwrap();
    for flag in [false, true] {
        let tx = solver.start_transaction_with_guard(Some(S::Bool(true)));
        solver.assert_eq(S::Var(cond), S::Bool(flag));
        assert!(solver.check_sat(info()).is_sat().unwrap());
        let mut model = Model::new(&solver);
        assert_eq!(model.get_val(&actual).unwrap(), model.get_val(if flag { &left } else { &right }).unwrap());
        drop(model);
        let value = test_name(1521);
        let Val::Ctor(_, payload) = &actual else { panic!("外层标签必须保留") };
        let Val::Struct(fields) = payload.as_ref() else { panic!("记录必须保留") };
        let Val::Vector(elements) = &fields[&test_name(1502)] else { panic!("嵌套向量必须保留") };
        let mut frame = make_frame(vec![Instr::End]);
        frame.vars_mut().insert(value, UVal::Init(elements[0].clone()));
        let kind = eval_exp(
            &Exp::Kind(test_name(1500), Box::new(Exp::Id(value))),
            Arc::make_mut(&mut frame.local_state),
            &empty_shared_state(),
            &mut solver,
            info(),
        )
        .unwrap()
        .into_owned();
        assert!(solver.check_sat(info()).is_sat().unwrap());
        assert_eq!(Model::new(&solver).get_val(&kind).unwrap(), Val::Bool(!flag), "Kind 为标签不匹配");
        solver.rollback_transaction(tx);
    }
}

/// 直接回放原始 SMT 事件。第一个查询检查前提有模型，第二个查询寻找不同结果。
fn check_vector_oracle(solver: &mut Solver<B64>, difference: S<Sym>) {
    use crate::simplify::{write_events_with_opts, WriteOpts};
    use std::io::Write;
    use std::process::{Command, Stdio};

    let shared = empty_shared_state();
    let mut commands = Vec::new();
    let events = solver.trace().to_vec().into_iter().rev().cloned().collect::<Vec<_>>();
    write_events_with_opts(&mut commands, &events, &shared, &WriteOpts::smtlib()).unwrap();
    writeln!(commands, "(check-sat)").unwrap();
    let counterexample = Event::Smt(smtlib::Def::Assert(difference), Default::default(), info());
    write_events_with_opts(&mut commands, &[counterexample], &shared, &WriteOpts::smtlib()).unwrap();
    writeln!(commands, "(check-sat)").unwrap();
    let mut z3 =
        Command::new("z3").args(["-in", "-smt2"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    z3.stdin.take().unwrap().write_all(&commands).unwrap();
    let result = z3.wait_with_output().unwrap();
    assert_eq!(String::from_utf8(result.stdout).unwrap().lines().collect::<Vec<_>>(), ["sat", "unsat"]);
    assert!(result.status.success());
}

/// 对照旧逐槽构造：均匀读 63 个定义，两次符号写入再做分支汇合。
#[test]
fn overlay_vector_cost_and_guarded_read() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let mut frame = make_frame(vec![Instr::End]);
    let i = solver.declare_const(smtlib::Ty::BitVec(64), info());
    let j = solver.declare_const(smtlib::Ty::BitVec(64), info());
    let arm = solver.declare_const(smtlib::Ty::Bool, info());
    for n in [i, j] {
        solver.assert(S::Bvult(Box::new(S::Var(n)), Box::new(smt_i64(64))));
    }
    let defs = |s: &Solver<B64>| {
        s.trace().to_vec().iter().filter(|e| matches!(e, Event::Smt(smtlib::Def::DefineConst(..), ..))).count()
    };
    let start = defs(&solver);
    let base = Val::Vector(vec![Val::I64(0); 64]);
    let read = primop::vector_access(base.clone(), Val::Symbolic(j), &mut solver, info()).unwrap();
    assert_eq!(read, Val::I64(0));
    let after_read = defs(&solver);
    let common =
        primop::vector_update(vec![base, Val::Symbolic(i), Val::I64(1)], &mut solver, &mut frame, info()).unwrap();
    let left = primop::vector_update(vec![common.clone(), Val::I128(0), Val::I64(2)], &mut solver, &mut frame, info())
        .unwrap();
    let right =
        primop::vector_update(vec![common, Val::Symbolic(j), Val::I64(3)], &mut solver, &mut frame, info()).unwrap();
    let after_writes = defs(&solver);
    let joined = crate::primop_util::merge_val(arm, &left, &right, &mut solver, info()).unwrap();
    let after_join = defs(&solver);
    let result = primop::vector_access(joined, Val::Symbolic(j), &mut solver, info()).unwrap();
    let counts = [after_read - start, after_writes - after_read, after_join - after_writes, defs(&solver) - after_join];
    eprintln!("均匀读／连续写／分支汇合／汇合后读的定义数 {counts:?}");
    // 枚举单槽语义：左臂对槽 0 的写覆盖共同写入，右臂在 j 的写总是命中。
    let eq = |a, b| Box::new(S::Eq(Box::new(a), Box::new(b)));
    let shared = S::Ite(eq(S::Var(j), S::Var(i)), Box::new(smt_i64(1)), Box::new(smt_i64(0)));
    let lhs = S::Ite(eq(S::Var(j), smt_i64(0)), Box::new(smt_i64(2)), Box::new(shared));
    let oracle = S::Ite(Box::new(S::Var(arm)), Box::new(lhs), Box::new(smt_i64(3)));
    let diff = S::Neq(Box::new(smt_value(&result, info()).unwrap()), Box::new(oracle));
    check_vector_oracle(&mut solver, diff);
    assert_eq!(counts[0], 0);
    assert_eq!(counts[1], 0);
    assert_eq!(counts[2] + counts[3], 6, "覆盖向量合并新增的声明与定义总数");
    // 两臂都用具体下标覆盖槽 0；该槽的两个不同机器整数必须沿用严格合并规则。
    let rhs = primop::vector_update(vec![right, Val::I128(0), Val::I64(4)], &mut solver, &mut frame, info()).unwrap();
    assert!(matches!(
        crate::primop_util::merge_val(arm, &left, &rhs, &mut solver, info()),
        Err(ExecError::IncompatibleMerge)
    ));
}

#[test]
fn overlay_vector_long_history_preserves_nonuniform_base_and_last_write() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let mut frame = make_frame(vec![Instr::End]);
    let j = solver.declare_const(smtlib::Ty::BitVec(2), info());
    let mut values = Val::Vector((0..4).map(Val::I64).collect());
    let mut expected = S::ZeroExtend(62, Box::new(S::Var(j)));
    // 定义不同的下标符号；每次写都可独立命中读槽，覆盖日志折叠前后的顺序。
    for data in 4..44 {
        let slot = solver.declare_const(smtlib::Ty::BitVec(2), info());
        let index = solver.define_const(S::ZeroExtend(62, Box::new(S::Var(slot))), info());
        values =
            primop::vector_update(vec![values, Val::Symbolic(index), Val::I64(data)], &mut solver, &mut frame, info())
                .unwrap();
        expected = S::Ite(
            Box::new(S::Eq(Box::new(S::Var(slot)), Box::new(S::Var(j)))),
            Box::new(smt_i64(data)),
            Box::new(expected),
        );
    }
    let result = primop::vector_access(values, Val::Symbolic(j), &mut solver, info()).unwrap();
    let difference = S::Neq(Box::new(smt_value(&result, info()).unwrap()), Box::new(expected));
    check_vector_oracle(&mut solver, difference);
}

#[test]
fn overlay_vector_symbolic_index_selects_nested_vectors() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let mut frame = make_frame(vec![Instr::End]);
    let outer = solver.declare_const(smtlib::Ty::BitVec(1), info());
    let inner = solver.declare_const(smtlib::Ty::BitVec(1), info());
    let index = solver.define_const(S::ZeroExtend(63, Box::new(S::Var(inner))), info());
    let base = Val::Vector(vec![Val::I64(0); 2]);
    let updated =
        primop::vector_update(vec![base.clone(), Val::Symbolic(index), Val::I64(1)], &mut solver, &mut frame, info())
            .unwrap();
    let row =
        primop::vector_access(Val::Vector(vec![updated, base]), Val::Symbolic(outer), &mut solver, info()).unwrap();
    let result = primop::vector_access(row, Val::I128(0), &mut solver, info()).unwrap();
    let zero = |n| S::Eq(Box::new(S::Var(n)), Box::new(smtlib::bits64(0, 1)));
    let expected = S::Ite(
        Box::new(S::And(Box::new(zero(outer)), Box::new(zero(inner)))),
        Box::new(smt_i64(1)),
        Box::new(smt_i64(0)),
    );
    check_vector_oracle(&mut solver, S::Neq(Box::new(smt_value(&result, info()).unwrap()), Box::new(expected)));
}

/// 调用者在两臂分别写入有改动和无改动的向量，另一函数按独立下标读取。
#[test]
fn published_overlay_register_read_in_callee() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let mut shared = empty_shared_state();
    let reg = shared.symtab.intern("zsavedSlots");
    let reader = shared.symtab.intern("zreadSlot");
    let [value, base, idx, param] = [1510, 1511, 1512, 1513].map(test_name);
    shared.registers.insert(reg, Ty::FixedVector(64, Box::new(Ty::I64)));
    let body = Box::leak(Box::new([
        Instr::PrimopBinary(Loc::Id(RETURN), primop::vector_access, Exp::Id(reg), Exp::Id(param), info()),
        Instr::End,
    ]));
    shared.functions.insert(reader, (vec![(param, &Ty::I64)], &Ty::I64, body));
    let mut frame = make_frame(vec![
        Instr::Jump(Exp::Bool(true), 3, info()),
        Instr::Copy(Loc::Id(reg), Exp::Id(base), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(reg), Exp::Id(value), info()),
        Instr::Call(Loc::Id(RETURN), false, reader, vec![Exp::Id(idx)], info()),
        Instr::End,
    ]);
    let arm = solver.declare_const(smtlib::Ty::Bool, info());
    let write = solver.declare_const(smtlib::Ty::BitVec(64), info());
    let read = solver.declare_const(smtlib::Ty::BitVec(6), info());
    solver.assert(S::Bvult(Box::new(S::Var(write)), Box::new(smt_i64(64))));
    let empty = Val::Vector(vec![Val::I64(0); 64]);
    let updated =
        primop::vector_update(vec![empty.clone(), Val::Symbolic(write), Val::I64(7)], &mut solver, &mut frame, info())
            .unwrap();
    frame.regs_mut().insert(reg, false, UVal::Init(empty.clone()));
    frame.vars_mut().insert(base, UVal::Init(empty));
    frame.vars_mut().insert(value, UVal::Init(updated));
    frame.vars_mut().insert(idx, UVal::Init(Val::Symbolic(read)));
    assert_eq!(merge_region_for_test(arm, 3, &mut frame, &shared, &mut solver, info(), None, None).unwrap(), Some(4));

    let execution = frame.regs().get_last_if_initialized(reg).unwrap().clone();
    assert!(
        matches!(&execution, Val::OverlayVector(v) if v.uniform_base && v.writes.len() == 1),
        "区域发布后应保留一笔带守卫的写日志"
    );
    let mut dense = execution.clone();
    crate::primop_util::materialize_overlays(&mut dense, &mut solver, info()).unwrap();
    assert!(matches!(dense, Val::Vector(_)));

    // 放弃第二笔同下标写入及其事件，再用原帧执行读取。
    let tx = solver.start_transaction_with_guard(Some(S::Bool(true)));
    let mut speculative = frame.clone();
    let second = primop::vector_update(
        vec![execution, Val::Symbolic(write), Val::I64(11)],
        &mut solver,
        &mut speculative,
        info(),
    )
    .unwrap();
    assign(0, &Loc::Id(reg), second, cost::make_mut(&mut speculative.local_state), &shared, &mut solver, info())
        .unwrap();
    let newest = speculative.regs().get_last_if_initialized(reg).unwrap().clone();
    assert_eq!(primop::vector_access(newest, Val::Symbolic(write), &mut solver, info()).unwrap(), Val::I64(11));
    solver.rollback_transaction(tx);

    let defs = |s: &Solver<B64>| {
        s.trace().to_vec().iter().filter(|e| matches!(e, Event::Smt(smtlib::Def::DefineConst(..), ..))).count()
    };
    let start = defs(&solver);
    let state = TaskState::new();
    let result = run_loop(
        0,
        TaskId::fresh(),
        &mut Fraction::one(),
        PathTimeout::unlimited(),
        None,
        &SingleForkSink { queue: &Worker::new_lifo() },
        &mut frame,
        &state,
        &shared,
        &mut solver,
    )
    .unwrap();
    let Run::Finished(result) = result else { panic!("读取函数必须正常返回") };
    let count = defs(&solver) - start;
    eprintln!("发布后跨函数读取（含读事件）新增 {count} 个定义");
    assert_eq!(count, 2, "被调用函数中的寄存器符号读新增定义数");
    // 读下标和写下标的最低位可以单独传播，其余位仍须全部相等。
    let low_bit = |e: &S<Sym>| matches!(e, S::Extract(0, 0, _));
    assert!(
        solver.trace().to_vec().iter().any(|event| {
            let Event::Smt(smtlib::Def::DefineConst(_, expr), ..) = event else { return false };
            let mut found = false;
            expr.clone().modify(&mut |term| {
                if let S::Eq(left, right) = term {
                    found |= low_bit(left) && low_bit(right);
                }
            });
            found
        }),
        "写日志的符号读应单独比较最低位"
    );
    let reference = primop::vector_access(dense, Val::Symbolic(read), &mut solver, info()).unwrap();
    let value = smt_value(&result, info()).unwrap();
    let expected = S::Ite(
        Box::new(S::And(
            Box::new(S::Var(arm)),
            Box::new(S::Eq(Box::new(S::Var(write)), Box::new(S::ZeroExtend(58, Box::new(S::Var(read)))))),
        )),
        Box::new(smt_i64(7)),
        Box::new(smt_i64(0)),
    );
    // 固定抽样便于复现，每个槽均检查命中、未命中和关闭写守卫。
    let mut random = 0x1234_5678_u32;
    let samples = (0..8).map(|_| {
        random = random.wrapping_mul(1664525).wrapping_add(1013904223);
        u64::from(random >> 26)
    });
    for slot in [0, 63].into_iter().chain(samples) {
        for (other, enabled) in [(slot, true), ((slot + 1) % 64, true), (slot, false)] {
            let tx = solver.start_transaction_with_guard(Some(S::Bool(true)));
            solver.assert_eq(S::Var(write), smt_i64(slot as i64));
            solver.assert_eq(S::Var(read), smtlib::bits64(other, 6));
            solver.assert_eq(S::Var(arm), S::Bool(enabled));
            assert!(solver.check_sat(info()).is_sat().unwrap());
            let mut model = Model::new(&solver);
            let expected = Val::Bits(B64::new(if slot == other && enabled { 7 } else { 0 }, 64));
            assert_eq!(model.get_val(&reference).unwrap(), expected);
            assert_eq!(model.get_val(&result).unwrap(), expected);
            drop(model);
            solver.rollback_transaction(tx);
        }
    }
    // 全部合法下标及两种臂选择，包括两个端点与相等／不等下标。
    check_vector_oracle(
        &mut solver,
        S::Or(
            Box::new(S::Neq(Box::new(value.clone()), Box::new(smt_value(&reference, info()).unwrap()))),
            Box::new(S::Neq(Box::new(value), Box::new(expected))),
        ),
    );
}
