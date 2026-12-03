use super::*;
use crate::bitvector::b64::B64;

#[test]
fn obligation_slice_keeps_only_referenced_abbreviations() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let input = solver.declare_const(Ty::Bool, info);
    solver.with_deferred_region_queries(|solver| {
        let tx = solver.start_transaction();
        for _ in 0..64 {
            solver.abbreviate_guard(Exp::Not(Box::new(Exp::Var(input))), info);
        }
        let first = solver.abbreviate_guard(Exp::Not(Box::new(Exp::Var(input))), info);
        let second = solver.abbreviate_guard(Exp::Not(Box::new(Exp::Var(first))), info);
        // 独立的真实断言和两个传递依赖的等式缺一不可。
        solver.assert(Exp::Var(input));
        solver.defer_assertion(Exp::Var(second), info);
        let bad = solver.deferred_assertions.as_ref().unwrap().arm.obligations[0].bad;
        let (point, _) = solver.obligation_checkpoint(info);
        let (slice, _, _) = point.obligation_slice(&Exp::Var(bad), 0);
        let aliases: Vec<_> = slice
            .trace
            .as_ref()
            .as_ref()
            .unwrap()
            .to_vec()
            .into_iter()
            .filter_map(|event| {
                if let Event::Smt(Def::DeclareConst(sym, _), ..) = event {
                    (*sym != input).then_some(*sym)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(aliases.len(), 2, "无关缩写不应进入义务重放");
        assert!(aliases.contains(&first) && aliases.contains(&second));
        let mut verifier = Solver::<B64>::from_arm_checkpoint(&ctx, slice);
        assert_eq!(verifier.check_sat_with(&Exp::Var(bad), info), Unsat);
        assert_eq!(verifier.check_sat_with(&Exp::Var(second), info), Sat);
        solver.rollback_transaction(tx);
    });
}

#[test]
fn obligation_slice_follows_value_abbreviation_to_input_fact() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let input = solver.declare_bitvector(8, info);
    solver.with_deferred_region_queries(|solver| {
        let tx = solver.start_transaction();
        let sum = solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(input)), Box::new(smtlib::bits64(1, 8))), info);
        let alias = solver.abbreviate_value(sum, info).unwrap();
        solver.assert_region_input_fact(Exp::Eq(Box::new(Exp::Var(input)), Box::new(smtlib::bits64(8, 8))));
        solver.defer_assertion(Exp::Eq(Box::new(Exp::Var(alias)), Box::new(smtlib::bits64(9, 8))), info);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        solver.defer_assertion(Exp::Eq(Box::new(Exp::Var(alias)), Box::new(smtlib::bits64(10, 8))), info);
        assert_eq!(solver.check_deferred_assertions(info), Some(Sat));
        solver.rollback_transaction(tx);
    });
}

#[test]
fn filtered_model_exception_obligations_follow_savepoints() {
    configure_tastic(Tactic::Qfaufbv);
    for deferred in [false, true] {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let location = SourceLoc::unknown();
        let root = solver.start_transaction();
        let run = |solver: &mut Solver<B64>| {
            let discarded = solver.start_transaction();
            solver
                .record_filtered_model_exception(FilteredModelException {
                    site: "回滚的异常".into(),
                    location,
                    diagnostic: None,
                })
                .unwrap();
            solver.rollback_transaction(discarded);
            solver.start_transaction();
            solver
                .record_filtered_model_exception(FilteredModelException {
                    site: "交付的异常".into(),
                    location,
                    diagnostic: None,
                })
                .unwrap();
            solver.commit_dead_transaction();
            if deferred {
                assert_eq!(solver.check_deferred_assertions(location), Some(Unsat), "过滤义务不会使正常出口认证失败");
                solver.certify_filtered_model_exceptions(location).unwrap();
            }
        };
        if deferred {
            solver.with_deferred_region_queries(run);
        } else {
            run(&mut solver);
        }
        let [(filtered, unproven)] = solver.filtered_model_exceptions.as_slice() else {
            panic!("仅交付的异常可以记账");
        };
        assert_eq!(filtered.site, "交付的异常");
        assert!(!unproven);
        solver.rollback_transaction(root);
        assert!(solver.take_filtered_model_exceptions().is_empty());
    }
}

#[test]
fn filtered_model_exception_unknown_is_unproven() {
    test_queries::with_unknown_purposes(&["filtered_model_exception"], || {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let location = SourceLoc::unknown();
        let root = solver.start_transaction();
        solver.with_deferred_region_queries(|solver| {
            solver.start_transaction();
            solver
                .record_filtered_model_exception(FilteredModelException {
                    site: "未证的异常".into(),
                    location,
                    diagnostic: None,
                })
                .unwrap();
            solver.commit_dead_transaction();
            solver.certify_filtered_model_exceptions(location).unwrap();
        });
        let [(filtered, unproven)] = solver.take_filtered_model_exceptions().try_into().unwrap();
        assert_eq!(filtered.site, "未证的异常");
        assert!(unproven);
        solver.rollback_transaction(root);
    });
}

fn verify_prefix(solver: &Solver<B64>) {
    let state = solver.deferred_assertions.as_ref().unwrap();
    let obligation = state.arm.obligations.last().unwrap();
    let mut reference = Exp::Bool(true);
    let mut definitions = Vec::new();
    for event in solver.transaction_events[state.event_start..].iter().map(Arc::as_ref) {
        match event {
            Event::Smt(Def::DefineConst(sym, _), ..) if *sym == obligation.bad => break,
            Event::Smt(Def::Assert(exp), ..) => {
                let mut exit = false;
                let _ = exp.map_var(&mut |v| {
                    exit |= state.arm.exit_constraints.contains(v);
                    Ok::<_, ()>(Exp::Var(*v))
                });
                if !exit {
                    reference = Exp::And(Box::new(reference), Box::new(exp.clone()));
                }
            }
            Event::Smt(..) => definitions.push(event.clone()),
            _ => (),
        }
    }
    let point = Checkpoint {
        num: state.entry.num + 1,
        next_var: solver.next_var,
        trace: Arc::new(Some(Trace {
            checkpoints: state.entry.num,
            head: definitions,
            event_guards: Vec::new(),
            head_prefix: None,
            projected: None,
            tail: state.entry.trace.clone(),
        })),
        cycles: 0,
    };
    let mut replay = Solver::<B64>::from_checkpoint(solver.ctx, point);
    let difference = Exp::Neq(Box::new(Exp::Var(obligation.prefix)), Box::new(reference));
    assert_eq!(replay.check_sat_with(&difference, SourceLoc::unknown()), Unsat, "前缀与参考式必须互相蕴含");
}

#[test]
fn deferred_prefix_large_transaction_on_small_stack() {
    configure_tastic(Tactic::Qfaufbv);
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let info = SourceLoc::unknown();
            let input = solver.declare_const(Ty::Bool, info);
            solver.with_deferred_region_queries(|solver| {
                let root = solver.start_transaction();
                for _ in 0..1024 {
                    solver.assert(Exp::Var(input));
                }
                solver.defer_assertion(Exp::Var(input), info);
                let prefix = &solver.deferred_assertions.as_ref().unwrap().prefix;
                assert!(prefix.steps.len() <= 32, "长合取应按块发布，前缀定义数为 {}", prefix.steps.len());
                for _ in 1..128 {
                    solver.defer_assertion(Exp::Var(input), info);
                }
                let nodes: usize = solver
                    .transaction_events
                    .iter()
                    .map(Arc::as_ref)
                    .filter_map(|event| match event {
                        Event::Smt(Def::DefineConst(_, exp), ..) => {
                            Some(crate::executor::stats::memory_stats::exp_stats(exp).0)
                        }
                        _ => None,
                    })
                    .sum();
                assert!(nodes <= 3 * (1024 + 128) + 8 * 128 + 1, "定义节点数为 {nodes}");
                solver.rollback_transaction(root);
            });
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn deferred_prefix_rebuilds_block_after_guard_wraps_its_suffix() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let root_input = solver.declare_const(Ty::Bool, info);
    let arm_input = solver.declare_const(Ty::Bool, info);
    let guard = solver.declare_const(Ty::Bool, info);
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.assert(Exp::Var(root_input));
        solver.start_transaction_with_guard(Some(Exp::Var(guard)));
        solver.assert(Exp::Var(arm_input));
        solver.preceding_prefix(info, true);
        solver.commit_transaction();

        solver.defer_assertion(Exp::Var(root_input), info);
        verify_prefix(solver);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        solver.defer_assertion(Exp::Var(arm_input), info);
        verify_prefix(solver);
        assert_eq!(solver.check_deferred_assertions(info), Some(Sat));
        solver.rollback_transaction(root);
    });
}

#[test]
fn deferred_prefix_long_guard_on_small_stack() {
    configure_tastic(Tactic::Qfaufbv);
    // 带调试信息的 dev 构建里，求解器复制 128 层守卫时派生的递归 clone 就会用尽 256 KiB，
    // 先于被测的翻译递归溢出；栈取 512 KiB，让缺省 dev 构建能跑通。
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let info = SourceLoc::unknown();
            let input = solver.declare_const(Ty::Bool, info);
            let guard = (0..128).fold(Exp::Var(input), |prior, _| Exp::And(Box::new(prior), Box::new(Exp::Bool(true))));
            let root = solver.start_transaction();
            solver.with_deferred_region_queries(|solver| {
                solver.start_transaction_with_guard(Some(guard));
                solver.defer_assertion(Exp::Var(input), info);
                assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
                solver.commit_transaction();
            });
            solver.rollback_transaction(root);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn deferred_prefix_equivalent_at_every_obligation() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let inputs: Vec<_> = (0..12).map(|_| solver.declare_const(Ty::Bool, info)).collect();
    let root = solver.start_transaction();
    solver.assert(Exp::Bool(false));
    solver.with_deferred_region_queries(|solver| {
        for pair in inputs.chunks_exact(2) {
            solver.assert(Exp::Var(pair[0]));
            solver.defer_assertion(Exp::Var(pair[1]), info);
            verify_prefix(solver);
        }
    });
    solver.rollback_transaction(root);
}

#[test]
fn deferred_prefix_shares_raw_conjunctions_across_obligations() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let inputs: Vec<_> = (0..5).map(|_| solver.declare_const(Ty::Bool, info)).collect();
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        let before = AST_SIMPLIFY_CALLS.get();
        let mut previous = None;
        for input in inputs {
            let condition = Exp::Var(input);
            solver.assert(condition.clone());
            solver.defer_assertion(condition, info);
            let state = solver.deferred_assertions.as_ref().unwrap();
            let prefix = state.arm.obligations.last().unwrap().prefix;
            let ast = solver.translate_exp(&Exp::Var(prefix));
            assert_eq!(AST_SIMPLIFY_CALLS.get(), before, "读取后续义务不得逐步化简历史前缀");
            if let Some(previous) = previous {
                let prior = solver.decls[&previous].current_ast();
                assert_eq!(ast.rewrite_args()[0].rewrite_args()[0].z3_ast, prior.z3_ast);
            }
            previous = Some(prefix);
        }
        verify_prefix(solver);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        let child = solver.start_transaction();
        solver.defer_assertion(Exp::Bool(false), info);
        solver.assert_region_exit(Exp::Bool(false));
        verify_prefix(solver);
        assert_eq!(solver.check_deferred_assertions_since_savepoint(info), Some(Sat));
        solver.rollback_transaction(child);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        solver.rollback_transaction(root);
    });
}

#[test]
fn deferred_prefix_after_exit_constraints_change() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let input = solver.declare_const(Ty::Bool, info);
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.assert(Exp::Or(Box::new(Exp::Var(input)), Box::new(Exp::Bool(false))));
        solver.defer_assertion(Exp::Bool(true), info);
        verify_prefix(solver);

        // 模拟导入此前已用在断言里的出口符号。
        assert!(solver.deferred_assertions.as_mut().unwrap().arm.exit_constraints.insert(input));
        solver.assert_region_exit(Exp::Bool(false));
        solver.defer_assertion(Exp::Var(input), info);
        verify_prefix(solver);
        assert_eq!(solver.check_deferred_assertions(info), Some(Sat));
        solver.rollback_transaction(root);
    });
}

#[test]
fn deferred_prefix_after_savepoint_rollback() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let input = solver.declare_const(Ty::Bool, info);
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.assert(Exp::Var(input));
        let child = solver.start_transaction();
        solver.assert(Exp::Bool(false));
        solver.defer_assertion(Exp::Bool(true), info);
        verify_prefix(solver);
        solver.rollback_transaction(child);
        // 新事件数会超过回滚前的游标，旧前缀仍须作废。
        for _ in 0..16 {
            solver.assert(Exp::Bool(true));
        }
        solver.defer_assertion(Exp::Var(input), info);
        verify_prefix(solver);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        solver.rollback_transaction(root);
    });
}

#[test]
fn deferred_prefix_after_guarded_sibling_commit() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let guard = solver.declare_const(Ty::Bool, info);
    let value = solver.declare_const(Ty::Bool, info);
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.start_transaction_with_guard(Some(Exp::Var(guard)));
        solver.assert(Exp::Var(value));
        solver.defer_assertion(Exp::Var(value), info);
        verify_prefix(solver);
        solver.commit_transaction();

        solver.start_transaction_with_guard(Some(Exp::Not(Box::new(Exp::Var(guard)))));
        solver.defer_assertion(Exp::Var(value), info);
        verify_prefix(solver);
        assert_eq!(solver.check_deferred_assertions(info), Some(Sat), "兄弟臂断言必须带守卫");
        solver.commit_transaction();
        solver.rollback_transaction(root);
    });
}

#[test]
fn deferred_prefix_after_rollback_crosses_entry() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let root = solver.start_transaction();
    let child = solver.start_transaction();
    solver.assert(Exp::Bool(false));
    solver.with_deferred_region_queries(|solver| {
        solver.defer_assertion(Exp::Bool(false), info);
        solver.rollback_transaction(child);
        solver.defer_assertion(Exp::Bool(false), info);
        verify_prefix(solver);
        assert_eq!(solver.check_deferred_assertions(info), Some(Sat), "已回滚的入口断言不能遮蔽反例");
    });
    solver.rollback_transaction(root);
}

#[test]
fn deferred_prefix_after_root_commit_starts_new_transaction() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let input = solver.declare_const(Ty::Bool, info);
    solver.with_deferred_region_queries(|solver| {
        solver.start_transaction();
        solver.assert(Exp::Var(input));
        solver.defer_assertion(Exp::Var(input), info);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        solver.commit_transaction();

        let root = solver.start_transaction();
        solver.defer_assertion(Exp::Var(input), info);
        verify_prefix(solver);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat), "已发布断言应由新事务入口重放");
        solver.rollback_transaction(root);
    });
}

#[test]
fn deferred_prefix_after_symbol_rebinding() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let input = solver.declare_const(Ty::Bool, info);
    let root = solver.start_transaction();
    solver.with_deferred_region_queries(|solver| {
        solver.assert(Exp::Var(input));
        solver.defer_assertion(Exp::Bool(true), info);
        verify_prefix(solver);

        solver.add(Def::DefineConst(input, Exp::Bool(false)));
        solver.defer_assertion(Exp::Bool(false), info);
        verify_prefix(solver);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
    });
    solver.rollback_transaction(root);
}

#[test]
fn imported_deferred_prefix_includes_local_assertions_in_each_obligation() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let remote_ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let local_input = solver.declare_const(Ty::Bool, info);
    let remote_input = solver.declare_const(Ty::Bool, info);
    let mut worker = Solver::from_checkpoint(&remote_ctx, solver.arm_entry_checkpoint());
    let worker_root = worker.start_transaction();
    let (mut suffix, remote) = worker.with_deferred_region_queries(|worker| {
        let owner = worker.new_logical_arm(None);
        worker.with_logical_arm(owner, |worker| {
            worker.defer_assertion(Exp::Var(local_input), info);
            worker.assert(Exp::Var(remote_input));
            worker.defer_assertion(Exp::Var(remote_input), info);
        });
        assert_eq!(worker.check_deferred_assertions(info), Some(Sat));
        (worker.export_arm_suffix(owner).unwrap(), worker.take_arm_assertions())
    });
    worker.rollback_transaction(worker_root);

    let root = solver.start_transaction();
    solver.with_deferred_region_queries(|solver| {
        solver.assert(Exp::Var(local_input));
        solver.reserve_join_symbols(solver.next_join_symbol(), worker.next_join_symbol());
        let owner = solver.new_logical_arm(None);
        solver.import_arm_assertions(remote, &mut suffix);
        solver.import_arm_suffix(owner, suffix);
        verify_prefix(solver);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
    });
    solver.rollback_transaction(root);
}

#[test]
fn imported_loop_obligation_projects_the_serial_slice_prefix() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let n = solver.declare_bitvector(64, info);
    let previous = solver.declare_const(Ty::Bool, info);
    let common = solver.declare_const(Ty::Bool, info);
    let eq = |value| Exp::Eq(Box::new(Exp::Var(n)), Box::new(bits64(value, 64)));
    let first = solver.define_const(eq(1), info);
    let remote_ctx = Context::new(Config::new());
    let mut worker = Solver::from_checkpoint(&remote_ctx, solver.arm_entry_checkpoint());
    let worker_root = worker.start_transaction_with_guard(Some(eq(2)));
    let (mut suffix, obligations) = worker.with_deferred_region_queries(|worker| {
        let owner = worker.new_logical_arm(None);
        worker.with_logical_arm(owner, |worker| worker.defer_assertion(Exp::Var(common), info));
        (worker.export_arm_suffix(owner).unwrap(), worker.take_arm_assertions())
    });
    let end = worker.next_join_symbol();
    worker.rollback_transaction(worker_root);

    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.assert(Exp::Var(common));
        solver.start_transaction_with_guard(Some(Exp::Var(first)));
        solver.assert(Exp::Var(previous));
        solver.commit_transaction();
        solver.reserve_join_symbols(solver.next_join_symbol(), end);
        let start = solver.transaction_events.len();
        solver.import_suffix_assertions(obligations, suffix.iter_mut().map(|item| &mut item.event), Some(eq(2)));
        let mut referenced = HashSet::new();
        for event in &solver.transaction_events[start..] {
            if let Event::Smt(Def::DefineConst(_, value), ..) = event.as_ref() {
                referenced.extend(value.variables());
            }
        }
        assert!(referenced.contains(&common));
        assert!(!referenced.contains(&previous), "入口前缀必须投影掉与已选控制值互斥的兄弟历史");
        let owner = solver.new_logical_arm(None);
        solver.import_arm_suffix(owner, suffix);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        solver.rollback_transaction(root);
    });
}

fn full_obligation_replay(solver: &Solver<B64>, info: SourceLoc) -> SmtResult {
    let state = solver.deferred_assertions.as_ref().unwrap();
    let bad = Exp::Var(state.arm.obligations.last().unwrap().bad);
    let mut head: Vec<_> = solver.transaction_events[state.event_start..]
        .iter()
        .map(Arc::as_ref)
        .filter(|event| matches!(event, Event::Smt(def, ..) if !matches!(def, Def::Assert(_))))
        .cloned()
        .collect();
    head.extend(
        state.arm.input_facts.iter().cloned().map(|fact| Event::Smt(Def::Assert(fact), DefAttrs::default(), info)),
    );
    let trace = Arc::new(Some(Trace::from_path_cache_parts(state.entry.num, head, None, state.entry.trace.clone())));
    let point = Checkpoint { num: state.entry.num + 1, next_var: solver.next_var, trace, cycles: 0 };
    Solver::<B64>::from_checkpoint(solver.ctx, point).check_sat_with(&bad, info)
}

#[test]
fn obligation_replay_keeps_only_the_definition_cone() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for (condition, expected) in [(false, Sat), (true, Unsat)] {
        let mut solver = Solver::<B64>::new(&ctx);
        let entry = solver.define_const(Exp::Bool(condition), info);
        for _ in 0..128 {
            solver.define_const(Exp::Var(entry), info);
        }
        solver.with_deferred_region_queries(|solver| {
            let root = solver.start_transaction();
            let relevant = solver.define_const(Exp::Var(entry), info);
            for _ in 0..256 {
                solver.define_const(Exp::Var(relevant), info);
            }
            solver.defer_assertion(Exp::Var(relevant), info);
            assert_eq!(full_obligation_replay(solver, info), expected);
            let before = REPLAY_SMT_EVENTS.get();
            assert_eq!(solver.check_deferred_assertions(info), Some(expected));
            // 入口值、区域内别名、义务前缀起点及反例定义。
            assert_eq!(REPLAY_SMT_EVENTS.get() - before, 4);
            solver.rollback_transaction(root);
        });
    }
}

#[test]
fn obligation_replay_follows_input_facts_to_a_fixed_point() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        let x = solver.declare_const(Ty::Bool, info);
        let y = solver.declare_const(Ty::Bool, info);
        let z = solver.declare_const(Ty::Bool, info);
        let unrelated = solver.declare_const(Ty::Bool, info);
        let alias = solver.define_const(Exp::Var(x), info);
        solver.defer_assertion(Exp::Var(alias), info);
        // 按相反的依赖顺序提交事实，且不将它们计入义务的前序断言。
        solver.assert_region_input_fact(Exp::Var(z));
        solver.assert_region_input_fact(Exp::Eq(Box::new(Exp::Var(y)), Box::new(Exp::Var(z))));
        solver.assert_region_input_fact(Exp::Var(unrelated));
        solver.assert_region_input_fact(Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Var(y))));
        assert_eq!(full_obligation_replay(solver, info), Unsat);
        let before = REPLAY_SMT_EVENTS.get();
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        assert_eq!(REPLAY_SMT_EVENTS.get() - before, 9);
        solver.rollback_transaction(root);
    });
}

#[test]
fn obligation_replay_preserves_a_disjoint_contradictory_fact() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        let unrelated = solver.declare_const(Ty::Bool, info);
        solver.defer_assertion(Exp::Bool(false), info);
        solver.assert_region_input_fact(Exp::Var(unrelated));
        solver.assert_region_input_fact(Exp::Not(Box::new(Exp::Var(unrelated))));
        assert_eq!(full_obligation_replay(solver, info), Unsat);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        solver.rollback_transaction(root);
    });
}

#[test]
fn deferred_assertion_is_certified_after_its_arm_has_no_normal_exit() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let guard = solver.declare_const(Ty::Bool, info);
    let required = solver.declare_const(Ty::Bool, info);
    let root = solver.start_transaction();
    solver.with_deferred_region_queries(|solver| {
        let arm = solver.new_logical_arm(None);
        solver.with_logical_arm(arm, |solver| {
            solver.start_transaction_with_guard(Some(Exp::Var(guard)));
            solver.cycle_count();
            solver.defer_assertion(Exp::Var(required), info);
            solver.commit_dead_transaction();
        });
        assert_eq!(solver.get_cycle_count(), 0);
        assert_eq!(solver.check_deferred_assertions(info), Some(Sat), "后序死臂无法排除更早的断言反例");
    });
    solver.rollback_transaction(root);
}

#[test]
fn savepoint_rollback_restores_imported_deferred_metadata() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let remote_ctx = Context::new(Config::new());
    let parent_loc = SourceLoc::new(0, 1, 0, 1, 1);
    let remote_loc = SourceLoc::new(0, 2, 0, 2, 1);
    let mut solver = Solver::<B64>::new(&ctx);
    let input = solver.declare_const(Ty::Bool, parent_loc);
    let mut worker = Solver::from_checkpoint(&remote_ctx, solver.arm_entry_checkpoint());
    let remote_start = worker.next_join_symbol();
    let remote_root = worker.start_transaction();
    let (mut suffix, delivery) = worker.with_deferred_region_queries(|worker| {
        let owner = worker.new_logical_arm(None);
        worker.with_logical_arm(owner, |worker| {
            worker.assert_region_exit(Exp::Bool(true));
            worker.note_deferred_mandatory_query("shared", remote_loc, false);
            worker.note_deferred_mandatory_query("remote", remote_loc, false);
        });
        (worker.export_arm_suffix(owner).unwrap(), worker.take_arm_assertions())
    });
    worker.rollback_transaction(remote_root);

    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.assert(Exp::Var(input));
        solver.assert_region_exit(Exp::Bool(true));
        solver.note_deferred_mandatory_query("shared", parent_loc, false);
        solver.defer_assertion(Exp::Var(input), parent_loc);
        let before = solver.deferred_assertions.as_ref().unwrap();
        let prior_markers = before.arm.exit_constraints.clone();
        let prior_blocked = before.arm.blocked.clone();

        let ancestor = solver.start_transaction();
        solver.start_transaction();
        let local_start = solver.next_join_symbol();
        let local = Sym::from_u32(local_start);
        solver.reserve_join_symbols(local_start, local_start + (worker.next_join_symbol() - remote_start));
        let remap = SymRemap::from_pairs([(Sym::from_u32(remote_start), local)]);
        let mut delivery = delivery.unwrap();
        delivery.remap_symbols(&remap);
        for item in &mut suffix {
            item.event = Arc::new(remap.event(&item.event));
        }
        let owner = solver.new_logical_arm(None);
        solver.import_arm_assertions(Some(delivery), &mut suffix);
        solver.import_arm_suffix(owner, suffix);
        solver.defer_assertion(Exp::Var(input), remote_loc);
        solver.commit_transaction();

        assert!(solver.decls.contains_key(&local));
        let imported = &solver.deferred_assertions.as_ref().unwrap().arm;
        assert!(imported.exit_constraints.contains(&local));
        assert_eq!(imported.blocked["shared"], 2);
        assert_eq!(imported.blocked["remote"], 1);
        let next = solver.next_join_symbol();
        solver.rollback_transaction(ancestor);

        assert!(!solver.decls.contains_key(&local));
        assert_eq!(solver.next_join_symbol(), next);
        let after = &solver.deferred_assertions.as_ref().unwrap().arm;
        assert_eq!(after.exit_constraints, prior_markers);
        assert_eq!(after.blocked, prior_blocked);
        assert_eq!(after.first_blocked, Some(parent_loc));
        solver.assert_region_exit(Exp::Bool(true));
        solver.defer_assertion(Exp::Var(input), parent_loc);
        verify_prefix(solver);

        solver.rollback_transaction(root);
        let after = &solver.deferred_assertions.as_ref().unwrap().arm;
        assert!(after.exit_constraints.is_empty() && after.blocked.is_empty());
        assert_eq!(after.first_blocked, None);
    });
}

#[test]
fn loop_slice_prefix_omits_incompatible_history_and_preserves_certification() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let n = solver.declare_bitvector(64, info);
    let previous = solver.declare_const(Ty::Bool, info);
    let current = solver.declare_const(Ty::Bool, info);
    let eq = |value| Exp::Eq(Box::new(Exp::Var(n)), Box::new(bits64(value, 64)));
    let first = solver.define_const(eq(1), info);
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.start_transaction_with_guard(Some(Exp::Var(first)));
        solver.mark_loop_slice();
        solver.assert(Exp::Var(previous));
        solver.defer_assertion(Exp::Var(previous), info);
        solver.commit_transaction();
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        solver.with_region_resume_queries(|solver| {
            assert_eq!(solver.check_sat_with(&eq(1), info), Sat);
            assert_eq!(
                solver
                    .check_sat_with(&Exp::And(Box::new(eq(1)), Box::new(Exp::Not(Box::new(Exp::Var(previous))))), info),
                Unsat
            );
        });

        let second_arm = solver.start_transaction_with_guard(Some(eq(2)));
        solver.mark_loop_slice();
        solver.assert(Exp::Var(current));
        solver.defer_assertion(Exp::Var(current), info);
        let state = solver.deferred_assertions.as_ref().unwrap();
        assert!(state.prefix.steps.iter().all(|step| {
            [step.first_assertion, step.last_assertion].iter().all(|&index| {
                let Event::Smt(Def::Assert(exp), ..) = solver.transaction_events[index].as_ref() else {
                    unreachable!()
                };
                !exp.variables().contains(&previous)
            })
        }));
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        solver.rollback_transaction(second_arm);

        let again = solver.start_transaction_with_guard(Some(eq(1)));
        solver.mark_loop_slice();
        solver.defer_assertion(Exp::Var(previous), info);
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        solver.rollback_transaction(again);
        solver.rollback_transaction(root);
        assert!(solver.current_loop_slice().is_none());
    });
    assert_eq!(solver.check_sat_with(&eq(2), info), Sat);
}

#[test]
fn exit_obligations_simplify_one_shared_disjunction() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for counterexample in [false, true] {
        let mut solver = Solver::<B64>::new(&ctx);
        let inputs: Vec<_> = (0..160).map(|_| solver.declare_const(Ty::Bool, info)).collect();
        let common = inputs.iter().map(|sym| Exp::Var(*sym)).reduce(|a, b| Exp::And(Box::new(a), Box::new(b))).unwrap();
        solver.with_deferred_region_queries(|solver| {
            let tx = solver.start_transaction();
            solver.assert(common);
            let mut expected = Unsat;
            for condition in
                inputs[..16].iter().copied().map(Exp::Var).chain(counterexample.then_some(Exp::Bool(false)))
            {
                let _point = solver.start_transaction();
                solver.defer_assertion(condition, info);
                match solver.check_deferred_assertions_since_savepoint(info) {
                    Some(Sat) => expected = Sat,
                    Some(Unsat) => (),
                    other => panic!("单项认证未完成 {other:?}"),
                }
                solver.commit_transaction();
            }
            assert_eq!(expected, if counterexample { Sat } else { Unsat });
            let before = AST_SIMPLIFY_CALLS.get();
            assert_eq!(solver.check_deferred_assertions(info), Some(expected));
            assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 1);
            solver.rollback_transaction(tx);
        });
    }
}

#[test]
fn large_exit_obligations_use_bounded_disjunctions_and_check_the_last_batch() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for counterexample in [false, true] {
        let mut solver = Solver::<B64>::new(&ctx);
        let input = solver.declare_const(Ty::Bool, info);
        solver.with_deferred_region_queries(|solver| {
            let root = solver.start_transaction();
            solver.assert(Exp::Var(input));
            for _ in 0..1024 {
                solver.defer_assertion(Exp::Var(input), info);
            }
            solver.defer_assertion(Exp::Bool(!counterexample), info);
            let before = AST_SIMPLIFY_CALLS.get();
            assert_eq!(solver.check_deferred_assertions(info), Some(if counterexample { Sat } else { Unsat }));
            assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 3, "应逐批认证并覆盖末尾义务");
            solver.rollback_transaction(root);
        });
    }
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn large_verifiers_share_one_heap_reclaim_interval() {
    use std::sync::{Arc, Mutex};
    use std::time::{Duration, Instant};
    let last = Arc::new(Mutex::new(None));
    let start = Instant::now();
    assert!(!reclaim_after_large_verifier(&last, start, 128 * 1024 * 1024));
    let workers: Vec<_> = (0..8)
        .map(|_| {
            let last = Arc::clone(&last);
            std::thread::spawn(move || reclaim_after_large_verifier(&last, start, 12 * 1024 * 1024 * 1024))
        })
        .collect();
    let claims = workers.into_iter().map(|worker| worker.join().unwrap()).filter(|claimed| *claimed).count();
    assert_eq!(claims, 1);
    assert!(!reclaim_after_large_verifier(&last, start + Duration::from_secs(59), 12 * 1024 * 1024 * 1024));
    assert!(reclaim_after_large_verifier(&last, start + Duration::from_secs(60), 12 * 1024 * 1024 * 1024));
}

#[test]
fn preceding_proven_conjunct_removes_only_later_identical_violations() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for possible in [false, true] {
        let mut solver = Solver::<B64>::new(&ctx);
        let requires = solver.declare_const(Ty::Bool, info);
        let independent = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(requires));
        if !possible {
            solver.assert(Exp::Var(independent));
        }
        solver.with_deferred_region_queries(|solver| {
            let root = solver.start_transaction();
            let other = solver.declare_const(Ty::Bool, info);
            // 独立谓词即使出现在先前的析取项中，其反例仍可能成立。
            solver.assert(Exp::Or(Box::new(Exp::Var(independent)), Box::new(Exp::Var(other))));
            for _ in 0..32 {
                solver.defer_assertion(Exp::Var(requires), info);
            }
            solver.defer_assertion(Exp::Var(independent), info);
            assert_eq!(solver.check_deferred_assertions(info), Some(if possible { Sat } else { Unsat }));
            assert_eq!(TEST_RETAINED_OBLIGATIONS.get(), 2, "只有第一项和独立的末项仍需认证");
            solver.rollback_transaction(root);
        });
    }
}
