//! 区域在任意嵌套层失败时须保留已合并前缀，外层继续汇合等价出口。

use super::nested_merge_failure_tests::{
    copy_return, observe, read_string, strategies, vector_region, Program, Strategy,
};
use super::region_merge_tests::{
    equivalent_paths, equivalent_register_paths, input, paths_with_state, paths_with_state_in_order, Path,
};
use super::*;
use crate::config::RegionOptions;

fn location(level: usize) -> SourceLoc {
    // 根入口在建立区域事务前查询，仍遵循普通路径的 panic/dead 策略。
    if level == 0 {
        info()
    } else {
        SourceLoc::unknown_unique(level as u32)
    }
}

fn nested_diamonds(depth: usize, mut after_child: impl FnMut(usize) -> Program) -> Program {
    fn level(depth: usize, current: usize, base: usize, after_child: &mut impl FnMut(usize) -> Program) -> Program {
        if current == depth {
            return vec![copy_return(input(depth as u32))];
        }
        let mut inner = level(depth, current + 1, base + 1, after_child);
        inner.extend(after_child(current));
        let sibling = base + inner.len() + 2;
        let mut code = vec![Instr::Jump(input(current as u32), sibling, location(current))];
        code.extend(inner);
        code.push(Instr::Goto(sibling + 1));
        code.push(copy_return(input((depth + current + 1) as u32)));
        code
    }

    let mut program = level(depth, 0, 0, &mut after_child);
    program.push(Instr::End);
    program
}

fn paths(program: &Program, shared: &SharedState<'static, B64>, inputs: usize, limits: ExecutionOptions) -> Vec<Path> {
    paths_with_state(program.clone(), shared, inputs, limits, crate::memory::Memory::new(), |_| ())
}

fn plain_paths(program: &Program, inputs: usize) -> Vec<Path> {
    paths(program, &empty_shared_state(), inputs, ExecutionOptions::default().with_path_merging(false))
}

fn run_in_partial_commit_process(test: &str, options: RegionOptions, run: impl FnOnce()) {
    let (_, test_name) = test.split_once("::").unwrap();
    let args = ["--exact", test_name, "--nocapture", "--test-threads=1"];
    const CHILD: &str = "ISLA_TEST_REGION_ANY_DEPTH";
    if std::env::var_os(CHILD).as_deref() != Some(std::ffi::OsStr::new(test_name)) {
        let result = std::process::Command::new(std::env::current_exe().unwrap())
            .args(args)
            .env(CHILD, test_name)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&result.stdout);
        assert!(
            result.status.success() && stdout.lines().any(|line| line.starts_with("test result: ok. 1 passed;")),
            "{stdout}{}",
            String::from_utf8_lossy(&result.stderr)
        );
        return;
    }
    options.configure();
    run();
}

fn assert_record(paths: &[Path], function: Name, pc: usize, root: bool) {
    assert!(
        paths.iter().flat_map(|path| &path.records).any(|record| {
            record.outcome == RegionRecordOutcome::Merged
                && record.function == function
                && record.branch_pc == pc
                && record.parent_record.is_none() == root
        }),
        "函数 {function:?} 的 PC {pc} 汇合记录丢失，根记录={root}"
    );
}

#[test]
fn native_query_failures_keep_complementary_branches_and_original_reasons() {
    let options = RegionOptions { defer_exit_check: false, witness_eval: false, ..Default::default() };
    run_in_partial_commit_process(
        concat!(module_path!(), "::native_query_failures_keep_complementary_branches_and_original_reasons"),
        options,
        || {
            let depth = 3;
            let inputs = 2 * depth + 1;
            let program = nested_diamonds(depth, |_| Vec::new());
            let plain = plain_paths(&program, inputs);
            for (detail, reason) in [
                ("max. resource limit exceeded", SpeculativeRejectReason::Z3ResourceExhausted),
                ("timeout", SpeculativeRejectReason::Z3Timeout),
            ] {
                for query in [0, 1] {
                    let mut shared = empty_shared_state();
                    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
                    let (merged, observed) =
                        crate::smt::test_queries::with_observed_branch_failure(Some((query, detail)), || {
                            super::path_failure_policy_tests::with_solver_dead(|| {
                                paths(&program, &shared, inputs, Strategy::Recursive.limits())
                            })
                        });
                    assert_eq!(observed.rejected, Some(location(1)), "{reason:?}，查询 {query}");
                    assert_eq!(shared.execution_stats.solver_path_drop_count(), 0);
                    assert_eq!(shared.execution_stats.merge_json()["failure_reasons"][reason.to_string()], 1);
                    assert_eq!(equivalent_paths(&plain, &merged, inputs, true), (depth + 1, 1));
                    assert_record(&merged, TOP_LEVEL_LET, 0, true);
                }
            }
        },
    );
}

#[test]
fn any_depth_single_failure_stays_local() {
    let options = RegionOptions { defer_exit_check: false, witness_eval: false, ..Default::default() };
    run_in_partial_commit_process(concat!(module_path!(), "::any_depth_single_failure_stays_local"), options, || {
        use crate::smt::test_queries::with_observed_branches;
        for depth in 2..=5 {
            let inputs = 2 * depth + 1;
            let program = nested_diamonds(depth, |_| Vec::new());
            let plain = plain_paths(&program, inputs);
            assert_eq!(plain.len(), depth + 1);
            for strategy in strategies() {
                let run = |inject| {
                    let mut shared = empty_shared_state();
                    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
                    let (merged, observed) = with_observed_branches(inject, || {
                        super::path_failure_policy_tests::with_solver_dead(|| {
                            paths(&program, &shared, inputs, strategy.limits())
                        })
                    });
                    (merged, observed, shared.execution_stats.clone())
                };
                let (_, baseline, _) = run(None);
                for level in 1..depth {
                    assert_eq!(baseline.queried.iter().filter(|site| **site == location(level)).count(), 2);
                }
                assert_eq!(baseline.queried.len(), 2 * (depth - 1));
                for (index, site) in baseline.queried.into_iter().enumerate() {
                    let (merged, observed, stats) = run(Some(index));
                    eprintln!("深度 {depth}，{strategy:?}，查询 {index}，位置 {site:?}，终态 {}", merged.len());
                    assert_eq!(observed.rejected, Some(site), "必须命中指定的真实查询");
                    assert_eq!(stats.solver_path_drop_count(), 0, "局部推演失败不得丢掉普通路径");
                    let reason = SpeculativeRejectReason::UnknownZ3.to_string();
                    assert_eq!(stats.merge_json()["failure_reasons"][reason], 1);
                    assert_eq!(equivalent_paths(&plain, &merged, inputs, true), (depth + 1, 1));
                    assert_record(&merged, TOP_LEVEL_LET, 0, true);
                }
            }
        }
    });
}

#[test]
fn any_depth_no_failure_merges_to_one_path() {
    for depth in 2..=5 {
        let inputs = 2 * depth + 1;
        let program = nested_diamonds(depth, |_| Vec::new());
        let plain = plain_paths(&program, inputs);
        for strategy in strategies() {
            let merged = paths(&program, &empty_shared_state(), inputs, strategy.limits());
            assert_eq!(equivalent_paths(&plain, &merged, inputs, true), (depth + 1, 1), "深度 {depth}，{strategy:?}");
            for pc in 0..depth {
                assert_record(&merged, TOP_LEVEL_LET, pc, pc == 0);
            }
        }
    }
}

#[derive(Default)]
struct CutVisits {
    prefix: AtomicUsize,
    rejected: AtomicUsize,
    resumed: AtomicUsize,
    scope_restored: AtomicUsize,
}

fn outside_cut(cut: usize) -> smtlib::Exp<Sym> {
    use smtlib::Exp::{Or, Var};
    (0..cut).fold(Var(Sym::from_u32(cut as u32)), |guard, parent| {
        Or(Box::new(guard), Box::new(Var(Sym::from_u32(parent as u32))))
    })
}

fn middle_cut(depth: usize, cut: usize, visits: Arc<CutVisits>) -> Program {
    let prefix_slot = test_name(880);
    let result_slot = test_name(881);
    nested_diamonds(depth, |level| {
        if level != cut {
            return Vec::new();
        }
        let prefix_visits = visits.clone();
        let query_visits = visits.clone();
        let after_visits = visits.clone();
        let source = SourceLoc::unknown_unique(200 + cut as u32);
        vec![
            Instr::Decl(prefix_slot, Ty::Unit, info()),
            Instr::PrimopReset(
                Loc::Id(prefix_slot),
                Arc::new(move |_, _, solver| {
                    prefix_visits.prefix.fetch_add(1, Ordering::Relaxed);
                    if solver.region_queries_deferred() {
                        let safe = smtlib::Exp::Not(Box::new(outside_cut(cut)));
                        solver.defer_assertion(safe, source);
                    }
                    Ok(Val::Unit)
                }),
                primop::Effect::Pure,
                None,
                info(),
            ),
            Instr::Decl(result_slot, Ty::Unit, info()),
            Instr::PrimopReset(
                Loc::Id(result_slot),
                Arc::new(move |_, _, solver| match solver.check_sat_with(&outside_cut(cut), source) {
                    SmtResult::Unsat => {
                        query_visits.resumed.fetch_add(1, Ordering::Relaxed);
                        Ok(Val::Unit)
                    }
                    SmtResult::Unproven(cause @ crate::error::SmtError::DeferredQuery { .. }) => {
                        query_visits.rejected.fetch_add(1, Ordering::Relaxed);
                        Err(ExecError::Unproven(cause))
                    }
                    result => panic!("恢复查询必须引用完整的臂守卫：{result:?}"),
                }),
                primop::Effect::Pure,
                None,
                source,
            ),
            Instr::PrimopReset(
                Loc::Id(result_slot),
                Arc::new(move |_, _, solver| {
                    if solver.region_queries_deferred() {
                        assert!(
                            matches!(
                                solver.check_sat(source),
                                SmtResult::Unproven(crate::error::SmtError::DeferredQuery { .. })
                            ),
                            "普通必需查询许可不能泄漏到下一条指令"
                        );
                        after_visits.scope_restored.fetch_add(1, Ordering::Relaxed);
                    }
                    Ok(Val::Unit)
                }),
                primop::Effect::Pure,
                None,
                info(),
            ),
        ]
    })
}

fn check_nested_monomorphize_cut() {
    let choice = test_name(882);
    let program = nested_diamonds(3, |level| {
        if level != 1 {
            return Vec::new();
        }
        vec![
            Instr::Decl(choice, Ty::Bool, info()),
            Instr::Copy(Loc::Id(choice), input(7), info()),
            Instr::Monomorphize(choice, Ty::Bool, location(level)),
            copy_return(Exp::Call(Op::Eq, vec![Exp::Id(RETURN), Exp::Id(choice)])),
        ]
    });
    let ordinary = plain_paths(&program, 8);
    for strategy in strategies() {
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let merged = paths(&program, &shared, 8, strategy.limits());
        assert_eq!(equivalent_paths(&ordinary, &merged, 8, true), (6, 1), "{strategy:?}");
        let reason = SpeculativeRejectReason::UnknownDeferredMode.to_string();
        assert_eq!(shared.execution_stats.merge_json()["failure_reasons"][reason], 1);
        assert_record(&merged, TOP_LEVEL_LET, 0, true);
        assert_record(&merged, TOP_LEVEL_LET, 2, false);
    }
}

#[test]
fn middle_level_failure_keeps_inner_prefix_and_outer_merge() {
    let options = RegionOptions { defer_exit_check: true, lazy_z3_scope: true, ..Default::default() };
    run_in_partial_commit_process(
        concat!(module_path!(), "::middle_level_failure_keeps_inner_prefix_and_outer_merge"),
        options,
        || {
            for (depth, cut) in [(3, 1), (4, 1), (4, 2), (5, 3), (2, 0)] {
                let inputs = 2 * depth + 1;
                let plain = plain_paths(&middle_cut(depth, cut, Arc::new(CutVisits::default())), inputs);
                for strategy in strategies() {
                    for reverse in [false, true] {
                        let visits = Arc::new(CutVisits::default());
                        let merged = paths_with_state_in_order(
                            middle_cut(depth, cut, visits.clone()),
                            &empty_shared_state(),
                            inputs,
                            strategy.limits(),
                            crate::memory::Memory::new(),
                            |_| (),
                            reverse,
                        );
                        let label = format!("深度 {depth}，切点 {cut}，{strategy:?}，逆序 {reverse}");
                        let expected = if cut == 0 { 2 } else { 1 };
                        eprintln!(
                            "{label}，终态 {}，前缀 {}，拒绝 {}，恢复 {}",
                            merged.len(),
                            visits.prefix.load(Ordering::Relaxed),
                            visits.rejected.load(Ordering::Relaxed),
                            visits.resumed.load(Ordering::Relaxed)
                        );
                        assert_eq!(equivalent_paths(&plain, &merged, inputs, true), (depth + 1, expected), "{label}");
                        assert_eq!(visits.prefix.load(Ordering::Relaxed), 1, "完成的前缀不得重做，{label}");
                        assert_eq!(visits.rejected.load(Ordering::Relaxed), 1, "拒绝须发生且只发生一次，{label}");
                        assert_eq!(visits.resumed.load(Ordering::Relaxed), 1, "仅失败臂恢复一次，{label}");
                        assert_eq!(visits.scope_restored.load(Ordering::Relaxed), usize::from(cut != 0), "{label}");
                        for pc in 0..depth {
                            if pc != cut {
                                assert_record(&merged, TOP_LEVEL_LET, pc, pc == if cut == 0 { 1 } else { 0 });
                            }
                        }
                    }
                }
            }
            check_nested_monomorphize_cut();
        },
    );
}

fn call(function: Name, args: Vec<Exp<Name>>) -> Instr<Name, B64> {
    Instr::Call(Loc::Id(RETURN), false, function, args, info())
}

fn call_chain(shared: &mut SharedState<'static, B64>, different: bool) -> (Program, [Name; 3]) {
    let functions = ["zany_depth_f1", "zany_depth_f2", "zany_depth_f3"].map(|name| shared.symtab.intern(name));
    let args = [
        "zany_depth_arg_0",
        "zany_depth_arg_1",
        "zany_depth_arg_2",
        "zany_depth_arg_3",
        "zany_depth_arg_4",
        "zany_depth_arg_5",
        "zany_depth_arg_6",
        "zany_depth_arg_7",
    ]
    .map(|name| shared.symtab.intern(name));
    let params: Vec<_> = args.iter().map(|name| (*name, &Ty::Bool)).collect();
    let slot = shared.symtab.intern("zany_depth_string");
    let mut leaf = vector_region(0, Exp::Id(args[2]), slot, different);
    leaf.push(Instr::End);
    shared.functions.insert(functions[2], (params.clone(), &Ty::Bool, Box::leak(leaf.into_boxed_slice())));
    for level in (0..2).rev() {
        let body = vec![
            Instr::Jump(Exp::Id(args[level]), 3, info()),
            copy_return(Exp::Id(args[5])),
            Instr::Goto(12),
            Instr::Jump(Exp::Id(args[level + 6]), 6, info()),
            copy_return(Exp::Bool(false)),
            Instr::Goto(7),
            copy_return(Exp::Bool(true)),
            call(functions[level + 1], args.iter().copied().map(Exp::Id).collect()),
            Instr::Jump(Exp::Id(args[level + 3]), 11, info()),
            copy_return(Exp::Call(Op::Not, vec![Exp::Id(RETURN)])),
            Instr::Goto(12),
            copy_return(Exp::Id(RETURN)),
            Instr::End,
        ];
        shared.functions.insert(functions[level], (params.clone(), &Ty::Bool, Box::leak(body.into_boxed_slice())));
    }
    let program = vec![
        Instr::Jump(input(8), 3, info()),
        copy_return(input(5)),
        Instr::Goto(4),
        call(functions[0], (0..8).map(input).collect()),
        Instr::End,
    ];
    (program, functions)
}

#[test]
fn deep_call_chain_failure_stays_local() {
    for strategy in strategies() {
        for different in [true, false] {
            let mut shared = empty_shared_state();
            let (program, [first, second, third]) = call_chain(&mut shared, different);
            let observed = observe(shared, program, 9, strategy);
            observed.assert_root(38, if different { 11 } else { 8 });
            for caller in [first, second] {
                assert!(observed.committed(caller, 0), "调用者的外层区域必须汇合");
                assert!(observed.committed(caller, 3), "调用前的区域必须汇合");
                assert!(observed.committed(caller, 8), "返回后的区域也必须汇合");
            }
            assert_eq!(observed.committed(third, 1), !different);
            if different {
                observed.assert_local_rejection(
                    "any_depth_f3",
                    1,
                    &SpeculativeRejectReason::IncompatibleState.to_string(),
                );
            }
        }
    }
}

#[test]
fn outer_join_merges_equivalent_fragments_to_fewest_paths() {
    let mut shared = empty_shared_state();
    let slot = shared.symtab.intern("zany_depth_group_string");
    let reg = shared.symtab.intern("zany_depth_group_register");
    shared.registers.insert(reg, Ty::Bool);
    for different in [false, true] {
        let save = |text: &str| Instr::Copy(Loc::Id(slot), Exp::String(text.into()), info());
        let write = |value| Instr::Copy(Loc::Id(reg), Exp::Bool(value), info());
        let program = vec![
            Instr::Decl(slot, Ty::String, info()),
            Instr::Jump(input(0), 9, info()),
            Instr::Jump(input(1), 6, info()),
            save("a"),
            write(false),
            Instr::Goto(8),
            save("b"),
            write(true),
            Instr::Goto(16),
            Instr::Jump(input(1), 13, info()),
            save(if different { "c" } else { "a" }),
            write(false),
            Instr::Goto(15),
            save(if different { "d" } else { "b" }),
            write(true),
            Instr::Goto(16),
            read_string(RETURN, slot),
            Instr::End,
        ];
        let run = |limits, reverse| {
            paths_with_state_in_order(
                program.clone(),
                &shared,
                2,
                limits,
                crate::memory::Memory::new(),
                |frame| frame.regs_mut().insert(reg, false, UVal::Init(Val::Bool(false))),
                reverse,
            )
        };
        let plain = run(ExecutionOptions::default().with_path_merging(false), false);
        for strategy in strategies() {
            for reverse in [false, true] {
                let limits = strategy.limits();
                let merged = run(limits, reverse);
                assert_eq!(equivalent_paths(&plain, &merged, 2, true), (4, 1), "{strategy:?}，逆序 {reverse}");
                equivalent_register_paths(&plain, &merged, 2);
                let context = Context::new(Config::new());
                for path in &merged {
                    for branch in [false, true] {
                        use smtlib::Exp::{Not, Var};
                        let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
                        let input = Var(Sym::from_u32(1));
                        solver.assert(if branch { input } else { Not(Box::new(input)) });
                        if solver.check_sat(info()).is_unsat().unwrap() {
                            continue;
                        }
                        let mut model = Model::new(&solver);
                        model.set_complete_model(true);
                        let writes: Vec<_> = solver
                            .trace()
                            .events_with_guards_rev()
                            .filter_map(|(event, guard)| {
                                let Event::WriteReg(name, _, value) = event else { return None };
                                (*name == reg
                                    && guard.is_none_or(|guard| {
                                        model.get_exp(guard).unwrap().unwrap_exp() == smtlib::Exp::Bool(true)
                                    }))
                                .then(|| model.get_val(value).unwrap())
                            })
                            .collect();
                        assert_eq!(writes, [Val::Bool(branch)], "{strategy:?}，逆序 {reverse}");
                    }
                }
            }
        }
    }
}

#[test]
fn terminating_pure_callee_certifies_the_join_in_a_parent_arm() {
    let mut shared = empty_shared_state();
    let [select, test, value] = ["zselect", "ztest", "zvalue"].map(|n| shared.symtab.intern(n));
    let body = vec![
        Instr::Jump(Exp::Id(test), 3, location(47)),
        copy_return(Exp::Bool(false)),
        Instr::Goto(4),
        copy_return(Exp::Id(value)),
        Instr::End,
    ];
    shared
        .functions
        .insert(select, (vec![(test, &Ty::Bool), (value, &Ty::Bool)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
    let program = vec![
        Instr::Jump(input(0), 3, location(46)),
        copy_return(Exp::Bool(true)),
        Instr::Goto(4),
        call(select, vec![input(1), input(2)]),
        Instr::End,
    ];
    let off = paths(&program, &shared, 3, ExecutionOptions::default().with_path_merging(false));
    let (on, observed) = crate::smt::test_queries::with_observed_branches(None, || {
        paths(&program, &shared, 3, ExecutionOptions::default().with_path_merging(true))
    });
    equivalent_paths(&off, &on, 3, false);
    assert_eq!(on.len(), 1);
    assert_eq!(observed.queried, [location(46), location(46)]);
}

#[test]
fn enum_leaf_certifies_the_join_before_the_caller_tests_the_tag() {
    let mut shared = empty_shared_state();
    let [select, test, tag, ty, left, right] =
        ["zchoose_tag", "ztest", "ztag", "zChoice", "zLeft", "zRight"].map(|n| shared.symtab.intern(n));
    shared.type_info.enums.insert(ty, vec![left, right]);
    for (index, member) in [left, right].into_iter().enumerate() {
        shared.type_info.enum_members.insert(member, (index, 2, ty));
    }
    let body = vec![
        Instr::Jump(Exp::Id(test), 3, location(49)),
        copy_return(Exp::Id(left)),
        Instr::Goto(4),
        copy_return(Exp::Id(right)),
        Instr::End,
    ];
    shared.functions.insert(
        select,
        (vec![(test, &Ty::Bool)], Box::leak(Box::new(Ty::Enum(ty))), Box::leak(body.into_boxed_slice())),
    );
    let program = vec![
        Instr::Jump(input(0), 3, location(48)),
        copy_return(Exp::Bool(true)),
        Instr::Goto(6),
        Instr::Decl(tag, Ty::Enum(ty), info()),
        Instr::Call(Loc::Id(tag), false, select, vec![input(1)], info()),
        copy_return(Exp::Call(Op::Eq, vec![Exp::Id(tag), Exp::Id(right)])),
        Instr::End,
    ];
    let off = paths(&program, &shared, 2, ExecutionOptions::default().with_path_merging(false));
    let (on, observed) = crate::smt::test_queries::with_observed_branches(None, || {
        paths(&program, &shared, 2, ExecutionOptions::default().with_path_merging(true))
    });
    assert_eq!(off.len(), 3);
    assert_eq!(on.len(), 1);
    // 枚举声明属于路径检查点，直接在恢复的求解器中验证四组输入。
    let context = Context::new(Config::new());
    for outer in [false, true] {
        for selected in [false, true] {
            use smtlib::Exp::{Bool, Eq, Neq, Var};
            let mut solver = Solver::from_checkpoint(&context, on[0].checkpoint.clone());
            solver.assert(Eq(Box::new(Var(Sym::from_u32(0))), Box::new(Bool(outer))));
            solver.assert(Eq(Box::new(Var(Sym::from_u32(1))), Box::new(Bool(selected))));
            assert_eq!(solver.check_sat(info()), SmtResult::Sat);
            let result = crate::primop_util::smt_value(&on[0].value, info()).unwrap();
            let mismatch = Neq(Box::new(result), Box::new(Bool(!outer || selected)));
            assert_eq!(solver.check_sat_with(&mismatch, info()), SmtResult::Unsat);
        }
    }
    assert_eq!(observed.queried, [location(48), location(48)]);
}

#[test]
fn decreasing_scan_certifies_nested_branches_at_return() {
    let mut shared = empty_shared_state();
    let [scan, count, first, second] = ["zscan", "zcount", "zfirst", "zsecond"].map(|n| shared.symtab.intern(n));
    let branch = location(42);
    let bits = |n| Exp::Bits(B64::new(n, 2));
    let body = vec![
        Instr::Jump(Exp::Call(Op::Eq, vec![Exp::Id(count), bits(0)]), 4, location(41)),
        Instr::Jump(Exp::Id(first), 4, branch),
        call(scan, vec![Exp::Call(Op::Bvsub, vec![Exp::Id(count), bits(1)]), Exp::Id(second), Exp::Id(first)]),
        Instr::Goto(5),
        copy_return(Exp::Id(first)),
        Instr::End,
    ];
    shared.functions.insert(
        scan,
        (
            vec![(count, &Ty::Bits(2)), (first, &Ty::Bool), (second, &Ty::Bool)],
            &Ty::Bool,
            Box::leak(body.into_boxed_slice()),
        ),
    );
    let program = vec![call(scan, vec![bits(2), input(0), input(1)]), Instr::End];
    let off = paths(&program, &shared, 2, ExecutionOptions::default().with_path_merging(false));
    let (on, observed) = crate::smt::test_queries::with_observed_branches(None, || {
        paths(&program, &shared, 2, ExecutionOptions::default().with_path_merging(true))
    });
    equivalent_paths(&off, &on, 2, false);
    assert_eq!(on.len(), 1);
    assert_eq!(observed.queried, [branch, branch], "只查询递归扫描入口的两侧");
}

#[test]
fn concrete_recursion_skips_deferred_branch_feasibility() {
    let options = RegionOptions { defer_exit_check: true, ..Default::default() };
    run_in_partial_commit_process(
        concat!(module_path!(), "::concrete_recursion_skips_deferred_branch_feasibility"),
        options,
        || {
            let mut shared = empty_shared_state();
            let descend = shared.symtab.intern("zconcrete_descend");
            let count = shared.symtab.intern("zcount");
            let guard = shared.symtab.intern("zguard");
            let branch = location(42);
            let bits = |n| Exp::Bits(B64::new(n, 2));
            let body = vec![
                Instr::Jump(Exp::Call(Op::Eq, vec![Exp::Id(count), bits(0)]), 4, location(41)),
                Instr::Jump(Exp::Id(guard), 4, branch),
                call(descend, vec![Exp::Call(Op::Bvsub, vec![Exp::Id(count), bits(1)]), Exp::Id(guard)]),
                Instr::Goto(5),
                copy_return(Exp::Id(guard)),
                Instr::End,
            ];
            shared.functions.insert(
                descend,
                (vec![(count, &Ty::Bits(2)), (guard, &Ty::Bool)], &Ty::Bool, Box::leak(body.into_boxed_slice())),
            );
            let program = vec![
                Instr::Jump(input(0), 3, info()),
                copy_return(Exp::Bool(false)),
                Instr::Goto(4),
                call(descend, vec![bits(2), input(1)]),
                Instr::End,
            ];
            for strategy in strategies() {
                let (_, observed) = crate::smt::test_queries::with_observed_branches(None, || {
                    paths(&program, &shared, 2, strategy.limits())
                });
                assert!(!observed.queried.contains(&branch), "{strategy:?}: {:?}", observed.queried);
            }
        },
    );
}

#[test]
fn guarded_recursion_shares_table_reads() {
    use smtlib::Exp::{Bool, Ite, Not, Var};

    let options = RegionOptions { defer_exit_check: true, ..Default::default() };
    run_in_partial_commit_process(concat!(module_path!(), "::guarded_recursion_shares_table_reads"), options, || {
        let mut shared = empty_shared_state();
        let [walk, level, address, read, count] =
            ["zwalk", "zlevel", "zaddress", "zread", "zcount"].map(|name| shared.symtab.intern(name));
        let branch = location(51);
        let addr = |n| Exp::Bits(B64::new(n, 64));
        let body = vec![
            Instr::Decl(read, Ty::Bits(8), info()),
            Instr::PrimopVariadic(
                Loc::Id(read),
                primop::variadic_primops()["platform_read_mem"],
                vec![Exp::Unit, Exp::I128(64), Exp::Id(address), Exp::I128(1)],
                info(),
            ),
            Instr::Jump(Exp::Call(Op::Gt, vec![Exp::Id(level), Exp::I64(0)]), 5, branch),
            copy_return(Exp::Bool(true)),
            Instr::Goto(6),
            call(
                walk,
                vec![
                    Exp::Call(Op::Sub, vec![Exp::Id(level), Exp::I64(1)]),
                    Exp::Call(Op::Bvadd, vec![Exp::Id(address), addr(8)]),
                ],
            ),
            Instr::End,
        ];
        shared.functions.insert(
            walk,
            (vec![(level, &Ty::I64), (address, &Ty::Bits(64))], &Ty::Bool, Box::leak(body.into_boxed_slice())),
        );
        let program = vec![
            Instr::Jump(input(0), 3, info()),
            copy_return(Exp::Bool(false)),
            Instr::Goto(6),
            Instr::Decl(count, Ty::I64, info()),
            Instr::PrimopReset(
                Loc::Id(count),
                Arc::new(|_, _, solver| {
                    // 先构造守卫整数的 SMT 表示，直接覆盖递归调用入口和基例。
                    let value = |n| Box::new(crate::primop_util::smt_i64(n));
                    let choose = |index, yes, no| Ite(Box::new(Var(Sym::from_u32(index))), yes, no);
                    let levels = choose(1, value(2), Box::new(choose(2, value(3), value(4))));
                    Ok(Val::Symbolic(solver.define_const(levels, info())))
                }),
                primop::Effect::Pure,
                None,
                info(),
            ),
            call(walk, vec![Exp::Id(count), addr(0x1000)]),
            Instr::End,
        ];
        let mut memory = crate::memory::Memory::new();
        memory.add_symbolic_region(0x1000..0x1028);
        for strategy in strategies() {
            let limits = strategy.limits().with_region_loop_analysis(true);
            let (merged, observed) = crate::smt::test_queries::with_observed_branches(None, || {
                paths_with_state(program.clone(), &shared, 3, limits, memory.clone(), |_| ())
            });
            let reads = merged.iter().flat_map(|path| &path.events).filter(|event| event.is_memory_read()).count();
            assert_eq!(reads, 5, "{strategy:?}：整组每层只读一次");
            assert!(!observed.queried.contains(&branch), "{strategy:?}: {:?}", observed.queried);
            let context = Context::new(Config::new());
            for mask in 0..8 {
                let depth = if mask & 1 == 0 {
                    0
                } else if mask & 2 != 0 {
                    3
                } else if mask & 4 != 0 {
                    4
                } else {
                    5
                };
                let expected: Vec<_> = (0..depth).map(|index| 0x1000 + 8 * index).collect();
                let mut covered = false;
                for path in &merged {
                    let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
                    for index in 0..3 {
                        solver.assert_eq(Var(Sym::from_u32(index)), Bool(mask & (1 << index) != 0));
                    }
                    if solver.check_sat(info()).is_unsat().unwrap() {
                        continue;
                    }
                    covered = true;
                    let mut addresses = Vec::new();
                    for (event, guard) in path.checkpoint.trace().as_ref().unwrap().events_with_guards_rev() {
                        let Event::ReadMem { address, bytes, .. } = event else { continue };
                        if let Some(guard) = guard {
                            if solver.check_sat_with(guard, info()).is_unsat().unwrap() {
                                continue;
                            }
                            assert!(solver.check_sat_with(&Not(Box::new(guard.clone())), info()).is_unsat().unwrap());
                        }
                        assert_eq!(*bytes, 1);
                        addresses.push(address.as_bits().unwrap().lower_u64());
                    }
                    addresses.reverse();
                    assert_eq!(addresses, expected, "{strategy:?}，输入 {mask:03b} 的读事件");
                }
                assert!(covered, "{strategy:?}，输入 {mask:03b} 必须可达");
            }
        }
    });
}

fn dead_leaf_paths(dead: impl FnOnce(Name) -> Program) -> (Vec<Path>, Vec<Path>) {
    let mut shared = empty_shared_state();
    let [leaf, x, reg] = ["zdead_leaf", "zx", "zshadow"].map(|name| shared.symtab.intern(name));
    shared.registers.insert(reg, Ty::Bool);
    let mut body = dead(reg);
    let live = body.len() + 2;
    body.insert(0, Instr::Jump(Exp::Id(x), live, location(54)));
    body.push(Instr::Goto(live + 2));
    body.extend([Instr::Decl(reg, Ty::Bool, info()), copy_return(Exp::Bool(true)), Instr::End]);
    shared.functions.insert(leaf, (vec![(x, &Ty::Bool)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
    let program = vec![
        Instr::Jump(input(0), 3, location(53)),
        copy_return(Exp::Bool(false)),
        Instr::Goto(4),
        call(leaf, vec![input(0)]),
        Instr::End,
    ];
    let run = |merge| {
        paths_with_state(
            program.clone(),
            &shared,
            1,
            ExecutionOptions::default().with_path_merging(merge),
            crate::memory::Memory::new(),
            |frame| frame.regs_mut().assign(reg, Val::Bool(false), &shared),
        )
    };
    let off = run(false);
    let on = run(true);
    assert_eq!(equivalent_paths(&off, &on, 1, true), (2, 1));
    (off, on)
}

#[test]
fn dead_leaf_never_evaluates_negative_pow2() {
    let tmp = test_name(1870);
    dead_leaf_paths(|_| {
        vec![
            Instr::Decl(tmp, Ty::I128, info()),
            Instr::PrimopUnary(Loc::Id(tmp), primop::unary_primops()["pow2"], Exp::I128(-1), info()),
            copy_return(Exp::Bool(false)),
        ]
    });
}

#[test]
fn dead_leaf_cannot_borrow_a_sibling_declaration_to_hide_a_register_read() {
    let (off, on) = dead_leaf_paths(|reg| vec![copy_return(Exp::Id(reg))]);
    for paths in [off, on] {
        assert_eq!(paths.iter().flat_map(|p| &p.events).filter(|e| matches!(e, Event::ReadReg(..))).count(), 0);
    }
}
