use super::super::nested_merge_failure_tests::{strategies, Strategy};
use super::*;
use crate::config::{ExecutionConfig, RegionOptions};
use crate::memory::Memory;

type Program = Vec<Instr<Name, B64>>;
const FILTERED: &str = "Error_internal_error";

struct Fixture {
    shared: SharedState<'static, B64>,
    program: Program,
    inputs: usize,
    register: Name,
}

impl Fixture {
    fn new(constructor: &str, nested: bool, both: bool) -> Self {
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let ctor = shared.symtab.intern(Box::leak(zencode::encode(constructor).into_boxed_str()));
        shared.type_info.union_ctors.insert(ctor);
        let register = shared.symtab.intern("zafter_throw");
        shared.registers.insert(register, Ty::Bool);
        let leaf = shared.symtab.intern("zthrow_leaf");
        let wrapper = shared.symtab.intern("zthrow_wrapper");
        let slot = test_name(999);
        let copy = |dest, exp| Instr::Copy(Loc::Id(dest), exp, info());
        let call = |dest, callee, args| Instr::Call(Loc::Id(dest), false, callee, args, info());
        let body = vec![
            Instr::Decl(slot, Ty::Union(SAIL_EXCEPTION), info()),
            call(slot, ctor, vec![Exp::String("fixture.sail:19: failed".into())]),
            copy(CURRENT_EXCEPTION, Exp::Id(slot)),
            copy(HAVE_EXCEPTION, Exp::Bool(true)),
            copy(register, Exp::Bool(true)),
            Instr::Arbitrary,
        ];
        shared.functions.insert(leaf, (Vec::new(), &Ty::Bool, Box::leak(body.into_boxed_slice())));
        let body = vec![
            call(RETURN, leaf, Vec::new()),
            Instr::Jump(Exp::Id(HAVE_EXCEPTION), 3, info()),
            Instr::End,
            Instr::Arbitrary,
        ];
        shared.functions.insert(wrapper, (Vec::new(), &Ty::Bool, Box::leak(body.into_boxed_slice())));
        let throw = || call(RETURN, wrapper, Vec::new());
        let program = if both {
            vec![Instr::Jump(input(0), 3, info()), throw(), Instr::Goto(4), throw(), Instr::Arbitrary]
        } else if nested {
            vec![
                Instr::Jump(input(0), 3, info()),
                copy(RETURN, Exp::Bool(false)),
                Instr::Goto(8),
                Instr::Jump(input(1), 6, info()),
                copy(RETURN, Exp::Bool(true)),
                Instr::Goto(8),
                throw(),
                Instr::Goto(8),
                Instr::Jump(Exp::Id(HAVE_EXCEPTION), 10, info()),
                Instr::End,
                Instr::Arbitrary,
            ]
        } else {
            vec![
                Instr::Jump(input(0), 3, info()),
                copy(RETURN, Exp::Bool(true)),
                Instr::Goto(4),
                throw(),
                Instr::Jump(Exp::Id(HAVE_EXCEPTION), 6, info()),
                Instr::End,
                Instr::Arbitrary,
            ]
        };
        Self { shared, program, inputs: if nested { 2 } else { 1 }, register }
    }

    fn limits(&self, merge: bool, names: &[&str]) -> ExecutionOptions {
        let config = ExecutionConfig {
            execution_limits: crate::config::ExecutionLimitsConfig {
                filter_model_exceptions: names.iter().map(|name| name.to_string()).collect(),
                ..Default::default()
            },
            ..Default::default()
        };
        ExecutionOptions::from_config(&config, &self.shared.symtab)
            .with_path_merging(merge)
            .with_region_loop_analysis(true)
    }

    fn run(&self, merge: bool, names: &[&str]) -> Vec<Path> {
        paths_with_state(
            self.program.clone(),
            &self.shared,
            self.inputs,
            self.limits(merge, names),
            Memory::new(),
            |_| (),
        )
    }

    fn writes_after_throw(&self, path: &Path) -> usize {
        path.events.iter().filter(|event| matches!(event, Event::WriteReg(reg, ..) if *reg == self.register)).count()
    }
}

#[test]
fn region_filtered_exception_stops_plain_and_nested_calls_at_throw() {
    let fixture = Fixture::new(FILTERED, false, false);
    let forked = fixture.run(false, &[]);
    assert_eq!(forked.len(), 2);
    let exception = forked.iter().find(|path| path.exception.is_some()).unwrap();
    assert_eq!(fixture.writes_after_throw(exception), 1);
    let filtered = fixture.run(false, &[FILTERED]);
    assert_eq!(filtered.len(), 1, "普通执行必须在 throw 处丢弃匹配异常");
    assert!(filtered[0].exception.is_none());
    assert_eq!(fixture.writes_after_throw(&filtered[0]), 0);

    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let mut frame = make_frame(fixture.program.clone());
    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Bool(true)));
    frame.regs_mut().insert(fixture.register, false, UVal::Init(Val::Bool(false)));
    let state = TaskState::new().with_execution_options(fixture.limits(false, &[FILTERED]));
    let output = Mutex::new(None);
    start_single(
        frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
        &fixture.shared,
        &output,
        &|_, _, result, _, solver, output| {
            let Ok((Run::Dead, frame)) = result else { panic!("匹配异常必须返回 Run::Dead") };
            assert_eq!(frame.function_name, fixture.shared.symtab.lookup("zthrow_leaf"));
            assert_eq!(frame.pc, 3, "返回前应停在 have_exception 赋值");
            assert_eq!(frame.backtrace.len(), 2, "调用者尚未恢复");
            assert_eq!(
                solver
                    .trace()
                    .to_vec()
                    .iter()
                    .filter(|event| matches!(event, Event::WriteReg(reg, ..) if *reg == fixture.register))
                    .count(),
                0
            );
            *output.lock().unwrap() = Some(frame.pc);
        },
    );
    assert_eq!(output.into_inner().unwrap(), Some(3));
}

#[test]
fn region_filtered_exception_empty_and_unmatched_deliver_the_exception() {
    for (ctor, names) in [(FILTERED, vec![]), ("Error_other", vec![FILTERED])] {
        let fixture = Fixture::new(ctor, false, false);
        let paths = fixture.run(true, &names);
        assert_eq!(paths.len(), 2);
        assert!(paths.iter().all(|path| !path.records.is_empty()));
        let exceptions =
            paths.iter().filter_map(|path| path.exception.as_ref().map(|value| (path, value))).collect::<Vec<_>>();
        let [(path, value)] = exceptions.as_slice() else { panic!("预期恰好一个异常终态") };
        let Val::Ctor(name, payload) = value else { panic!("预期异常构造子") };
        assert_eq!(zencode::decode(fixture.shared.symtab.to_str_demangled(*name)), ctor);
        assert!(matches!(payload.as_ref(), Val::String(message) if message == "fixture.sail:19: failed"));
        assert_eq!(fixture.writes_after_throw(path), 1);
        let rejections = fixture.shared.execution_stats.arm_unsupported_json(&fixture.shared.symtab);
        assert!(rejections["top"].as_array().unwrap().is_empty());
    }
}

fn check_query_counts(merge: bool, deferred: bool) {
    let run = |throws: bool| {
        let mut fixture = Fixture::new(FILTERED, false, false);
        if !throws {
            let leaf = fixture.shared.symtab.lookup("zthrow_leaf");
            let (_, _, body) = fixture.shared.functions.get_mut(&leaf).unwrap();
            let mut replacement = body.to_vec();
            replacement[3] = Instr::Exit(ExitCause::MatchFailure, info());
            *body = Box::leak(replacement.into_boxed_slice());
        }
        let mut limits = fixture.limits(merge, &[FILTERED]);
        limits.filter_match_failures = true;
        let before = crate::smt::test_query_count();
        let paths = paths_with_state(fixture.program.clone(), &fixture.shared, 1, limits, Memory::new(), |_| ());
        let queries = crate::smt::test_query_count() - before;
        assert_eq!(paths.len(), 1);
        assert!(matches!(paths[0].value, Val::Bool(true)));
        assert!(paths[0].exception.is_none());
        assert_eq!(fixture.writes_after_throw(&paths[0]), 0);
        assert_eq!(
            paths[0].records.iter().filter(|record| record.outcome == RegionRecordOutcome::Merged).count(),
            usize::from(merge)
        );
        fixture.shared.execution_stats.print(&fixture.shared);
        queries
    };
    let expected = if merge && !deferred { 1 } else { 2 };
    assert_eq!(run(false), expected, "同构 IR 的查询次数");
    assert_eq!(run(true), expected, "过滤异常的查询次数应与同构 IR 完全一致");
}

fn check_region(strategy: Strategy) {
    for (nested, both) in [(false, false), (true, false), (false, true)] {
        let fixture = Fixture::new(FILTERED, nested, both);
        let mut forked = fixture.run(false, &[]);
        let names = [FILTERED.to_owned()];
        forked.retain(|path| {
            path.exception
                .as_ref()
                .is_none_or(|exception| !model_exception::filtered_exception(&names, exception, &fixture.shared.symtab))
        });
        let merged = paths_with_state(
            fixture.program.clone(),
            &fixture.shared,
            fixture.inputs,
            strategy.apply(fixture.limits(true, &[FILTERED])),
            Memory::new(),
            |_| (),
        );
        assert!(merged.iter().all(|path| path.exception.is_none()));
        assert_eq!(
            equivalent_paths(&forked, &merged, fixture.inputs, false),
            match (nested, both) {
                (_, true) => (0, 0),
                (true, _) => (2, 1),
                _ => (1, 1),
            }
        );
        assert_eq!(merged.iter().map(|path| fixture.writes_after_throw(path)).sum::<usize>(), 0);
        if let Some(path) = merged.first() {
            assert!(path
                .records
                .iter()
                .any(|record| record.branch_pc == 0 && record.outcome == RegionRecordOutcome::Merged));
            if nested {
                assert_eq!(
                    path.records
                        .iter()
                        .filter(|record| record.branch_pc == 3 && record.parent_record.is_some())
                        .map(|r| (r.branch_pc, r.depth, r.arm))
                        .collect::<Vec<_>>(),
                    [(3, 2, "then")],
                    "嵌套异常分叉的 PC、深度和所属父臂"
                );
            }
        }
        fixture.shared.execution_stats.print(&fixture.shared);
    }
}

fn check_nested_throw_with_impossible_arm(strategy: Strategy) {
    let mut fixture = Fixture::new(FILTERED, false, true);
    let throw = fixture.program[1].clone();
    let mut unreachable_throw = throw.clone();
    let shared = &mut fixture.shared;
    let dead_leaf = shared.symtab.intern("zunreachable_throw_leaf");
    let (params, result, body) = shared.functions[&shared.symtab.lookup("zthrow_leaf")].clone();
    let mut body = body.to_vec();
    let Instr::Call(_, _, _, args, _) = &mut body[1] else { unreachable!() };
    args[0] = Exp::String("fixture.sail:23: unreachable".into());
    shared.functions.insert(dead_leaf, (params, result, Box::leak(body.into_boxed_slice())));
    let Instr::Call(_, _, callee, _, _) = &mut unreachable_throw else { unreachable!() };
    *callee = dead_leaf;
    fixture.inputs = 2;
    fixture.program = vec![
        Instr::Jump(input(0), 3, info()),
        throw,
        Instr::Goto(8),
        Instr::Jump(input(1), 7, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::Goto(8),
        Instr::Arbitrary,
        unreachable_throw,
        Instr::Jump(Exp::Id(HAVE_EXCEPTION), 10, info()),
        Instr::End,
        Instr::Arbitrary,
    ];
    let (paths, _, _) = paths_with_solver_state(
        fixture.program.clone(),
        &fixture.shared,
        fixture.inputs,
        strategy.apply(fixture.limits(true, &[FILTERED])),
        Memory::new(),
        |frame, solver| {
            let symbol = |index: u32| match &frame.vars()[&test_name(900 + index)] {
                UVal::Init(Val::Symbolic(symbol)) => smtlib::Exp::Var(*symbol),
                _ => unreachable!(),
            };
            solver.assert(smtlib::Exp::Not(Box::new(smtlib::Exp::And(Box::new(symbol(0)), Box::new(symbol(1))))));
        },
        false,
    );
    assert_eq!(paths.len(), 1);
    assert!(paths[0]
        .records
        .iter()
        .any(|record| record.branch_pc == 0 && record.outcome == RegionRecordOutcome::Merged));
}

#[test]
fn region_filtered_exception_deferred_and_immediate() {
    let name = "executor::tests::region_merge_tests::filtered_exception_tests::region_filtered_exception_deferred_and_immediate";
    let args = ["--exact", name, "--nocapture", "--test-threads=1"];
    let actual: Vec<_> = std::env::args().skip(1).collect();
    if actual.starts_with(&args.map(str::to_owned)) {
        let deferred = actual.contains(&"--include-ignored".to_string());
        RegionOptions { defer_exit_check: deferred, witness_eval: false, ..Default::default() }.configure();
        stats::merge_diagnostics::configure("detail").unwrap();
        check_query_counts(false, deferred);
        check_query_counts(true, deferred);
        for strategy in strategies() {
            check_region(strategy);
            if deferred {
                check_nested_throw_with_impossible_arm(strategy);
            }
        }
        return;
    }
    for deferred in [false, true] {
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        child.args(args);
        if deferred {
            child.arg("--include-ignored");
        }
        let output = child.output().unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "defer={deferred}: {}\n{stderr}", String::from_utf8_lossy(&output.stdout));
        assert_eq!(stderr.matches("filtered_model_exception_").count(), 0, "{stderr}");
        assert_eq!(stderr.matches("fixture.sail:19: failed").count(), 0, "{stderr}");
    }
}
