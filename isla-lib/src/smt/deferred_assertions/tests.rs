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
        let (slice, _) = point.obligation_slice(&Exp::Var(bad));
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
        trace: Arc::new(Some(
            Trace {
                checkpoints: state.entry.num,
                head: definitions,
                event_guards: Vec::new(),
                sealed_head: None,
                head_prefix: None,
                projected: None,
                tail: state.entry.trace.clone(),
                memory_events: state.entry.trace.as_ref().as_ref().map_or(0, |trace| trace.memory_events),
            }
            .seal(),
        )),
        cycles: 0,
        witnesses: WitnessPool::default(),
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
                assert_eq!(prefix.steps.len(), 16, "长合取分块发布的前缀步数");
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
                assert_eq!(nodes, 3214, "长合取分块发布的定义节点数");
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
    let config = Config::new();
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
    let trace = Arc::new(Some(Trace::from_path_cache_parts(
        state.entry.num,
        head,
        Vec::new(),
        None,
        state.entry.trace.clone(),
    )));
    let point = Checkpoint {
        num: state.entry.num + 1,
        next_var: solver.next_var,
        trace,
        cycles: 0,
        witnesses: WitnessPool::default(),
    };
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
fn obligation_replay_keeps_all_input_facts_and_their_dependencies() {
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
        assert_eq!(REPLAY_SMT_EVENTS.get() - before, 11);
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
        TEST_CERTIFICATION_SEEDS.set(Some(Vec::new()));
        let result = solver.check_deferred_assertions(info);
        let seeds = TEST_CERTIFICATION_SEEDS.take().unwrap();
        assert_eq!(result, Some(Unsat));
        assert_eq!(seeds.len(), 1, "独立矛盾输入事实必须在首次重放中参与认证");
        solver.rollback_transaction(root);
    });
}

#[test]
fn frozen_nested_obligations_release_certification_contexts() {
    configure_tastic(Tactic::Qfaufbv);
    let info = SourceLoc::unknown();
    for no_smt in [false, true] {
        for (disjoint_contradiction, unknown) in [(false, false), (true, false), (false, true)] {
            let mut config = Config::new();
            config.solver_options.no_smt = no_smt;
            let ctx = Context::new(config);
            let mut solver = Solver::<B64>::new_seeded(&ctx, 117);
            let required = solver.declare_const(Ty::Bool, info);
            let unrelated = solver.declare_const(Ty::Bool, info);
            solver.with_deferred_region_queries(|solver| {
                let root = solver.start_transaction();
                solver.start_transaction();
                solver.defer_assertion(Exp::Var(required), info);
                solver.commit_transaction();
                solver.assert(Exp::Var(required));
                solver.assert_region_exit(Exp::Bool(false));
                if disjoint_contradiction {
                    solver.assert_region_input_fact(Exp::Var(unrelated));
                    solver.assert_region_input_fact(Exp::Not(Box::new(Exp::Var(unrelated))));
                }

                let state = solver.deferred_assertions.as_ref().unwrap();
                assert_eq!(state.arm.obligations.len(), 1);
                let bad = Exp::Var(state.arm.obligations[0].bad);
                let (point, _) = solver.obligation_checkpoint(info);
                let (slice, _) = point.obligation_slice(&bad);
                let expected = (!no_smt).then_some(if disjoint_contradiction { Unsat } else { Sat });
                let sliced = Solver::<B64>::from_arm_checkpoint(&ctx, slice).check_candidate_sat_with(&bad, info);
                assert_eq!(sliced, expected);
                let with_result = |verify: &mut dyn FnMut() -> Option<SmtResult>| {
                    if unknown && !no_smt {
                        test_queries::with_results([Some(Z3_L_UNDEF)], verify)
                    } else {
                        verify()
                    }
                };
                let reference =
                    with_result(&mut || solver.validates_candidates().then(|| full_obligation_replay(solver, info)));
                let before = TEST_CONTEXT_LIFETIMES.get();
                let checks = z3_timeout::test_query_count();
                TEST_CERTIFICATION_SEEDS.set(Some(Vec::new()));
                let actual = with_result(&mut || solver.check_deferred_assertions(info));
                let seeds = TEST_CERTIFICATION_SEEDS.take().unwrap();
                let expected_seeds = if no_smt { &[][..] } else { &[Some(117)] };
                assert_eq!(seeds, expected_seeds);
                if no_smt {
                    assert_eq!((reference, actual), (None, None));
                    assert_eq!(z3_timeout::test_query_count() - checks, 0);
                    assert_eq!(solver.deferred_assertions.as_ref().unwrap().verification_result, None);
                } else if unknown {
                    for result in [reference, actual] {
                        let Some(Error(SmtError::Z3Unknown(failure))) = result else {
                            panic!("应保留原未知状态：{result:?}");
                        };
                        assert_eq!(
                            (failure.reason.as_str(), failure.source_loc, failure.limit),
                            ("unknown", info, None)
                        );
                    }
                } else {
                    assert_eq!(reference, expected);
                    assert_eq!(actual, expected);
                }
                let after = TEST_CONTEXT_LIFETIMES.get();
                let expected_contexts = if no_smt { 0 } else { 1 };
                assert_eq!((after.0 - before.0, after.1 - before.1), (expected_contexts, expected_contexts));
                assert_eq!(solver.deferred_assertions.as_ref().unwrap().arm.obligations.len(), 1);
                solver.rollback_transaction(root);
            });
        }
    }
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
    let config = Config::new();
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
    for (counterexample, simplifications) in [(false, 0), (true, 1)] {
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
            assert_eq!(AST_SIMPLIFY_CALLS.get() - before, simplifications);
            solver.rollback_transaction(tx);
        });
    }
}

#[test]
fn large_exit_obligations_check_the_last_batch() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for (counterexample, queries) in [(false, 0), (true, 1)] {
        let mut solver = Solver::<B64>::new(&ctx);
        let input = solver.declare_const(Ty::Bool, info);
        solver.with_deferred_region_queries(|solver| {
            let root = solver.start_transaction();
            solver.assert(Exp::Var(input));
            for _ in 0..1024 {
                solver.defer_assertion(Exp::Var(input), info);
            }
            solver.defer_assertion(Exp::Bool(!counterexample), info);
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_deferred_assertions(info), Some(if counterexample { Sat } else { Unsat }));
            assert_eq!(z3_timeout::test_query_count() - before, queries, "末批的真实反例必须进入认证");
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

#[test]
fn exit_obligations_refute_guarded_choice_and_keep_a_real_violation() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for (entry_assertions, retained_safe, retained_unsafe, proofs_safe, proofs_unsafe, native_safe) in
        [(0, 0, 1, 1, 3, 0), (131_068, 0, 2, 1, 0, 0), (131_072, 1, 2, 0, 0, 1)]
    {
        let mut solver = Solver::<B64>::new(&ctx);
        let selector = solver.declare_const(Ty::Bool, info);
        let value = solver.declare_const(Ty::Bool, info);
        let condition = Exp::Ite(Box::new(Exp::Var(selector)), Box::new(Exp::Var(value)), Box::new(Exp::Bool(false)));
        solver.with_deferred_region_queries(|solver| {
            if entry_assertions != 0 {
                // 扩大重放切片，保留原有守卫和违例关系。
                let entry = &mut solver.deferred_assertions.as_mut().unwrap().entry;
                let assertions =
                    vec![Event::Smt(Def::Assert(Exp::Bool(true)), DefAttrs::default(), info); entry_assertions];
                entry.trace = Arc::new(Some(Trace::from_path_cache_parts(
                    entry.num,
                    assertions,
                    Vec::new(),
                    None,
                    entry.trace.clone(),
                )));
                entry.num += 1;
            }
            let root = solver.start_transaction();
            solver
                .start_transaction_with_guard(Some(Exp::And(Box::new(Exp::Var(selector)), Box::new(Exp::Var(value)))));
            solver.defer_assertion(condition.clone(), info);
            TEST_OBLIGATION_PROOFS.set(0);
            let native = z3_timeout::test_query_count();
            assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
            assert_eq!(TEST_RETAINED_OBLIGATIONS.get(), retained_safe);
            assert_eq!(TEST_OBLIGATION_PROOFS.get(), proofs_safe);
            assert_eq!(z3_timeout::test_query_count() - native, native_safe);
            assert_eq!(query::take_test_obligation_selectors().len(), 0);
            solver.commit_transaction();

            let right = solver.start_transaction_with_guard(Some(Exp::And(
                Box::new(Exp::Var(selector)),
                Box::new(Exp::Not(Box::new(Exp::Var(value)))),
            )));
            solver.defer_assertion(condition, info);
            TEST_OBLIGATION_PROOFS.set(0);
            let native = z3_timeout::test_query_count();
            assert_eq!(solver.check_deferred_assertions(info), Some(Sat));
            assert_eq!(TEST_RETAINED_OBLIGATIONS.get(), retained_unsafe);
            assert_eq!(TEST_OBLIGATION_PROOFS.get(), proofs_unsafe);
            assert_eq!(z3_timeout::test_query_count() - native, 1);
            assert_eq!(query::take_test_obligation_selectors().len(), 0);
            solver.rollback_transaction(right);
            solver.rollback_transaction(root);
        });
    }
}

#[test]
fn exit_obligation_group_retains_each_suffix_under_the_shared_prefix() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let terms: Vec<_> = (0..7)
        .map(|_| {
            let sym = solver.declare_const(Ty::Bool, info);
            solver.translate_exp(&Exp::Var(sym))
        })
        .collect();
    let [first, second, left, right, reach_a, reach_b, reach_c] = terms.as_slice() else { unreachable!() };
    let common = first.mk_and(second);
    let roots = [common.mk_and(reach_a), common.mk_and(left).mk_and(reach_b), common.mk_and(right).mk_and(reach_c)];
    let target = obligation_target(&ctx, &roots, &[0, 1, 2]);
    assert!(target.rewrite_kind(decl_kind::AND));
    let [prefix, choices]: [Ast; 2] = target.rewrite_args().try_into().ok().unwrap();
    assert_eq!(prefix.z3_ast, common.z3_ast);
    assert!(choices.rewrite_kind(decl_kind::OR));
    let actual: Vec<_> = choices.rewrite_args().iter().map(|term| term.z3_ast).collect();
    assert_eq!(actual, [reach_a.z3_ast, reach_b.mk_and(left).z3_ast, reach_c.mk_and(right).z3_ast]);
}

#[test]
fn exit_obligations_check_groups_until_an_earlier_violation_is_sat() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for (tail_obligations, retained, proofs, queries, selectors) in
        [(30, 47, 78, 1, &[][..]), (31, 48, 80, 2, &[16, 16][..])]
    {
        let mut solver = Solver::<B64>::new(&ctx);
        let first: Vec<_> = (0..16)
            .map(|_| {
                let guard = solver.declare_const(Ty::Bool, info);
                let required = solver.declare_const(Ty::Bool, info);
                solver.assert(Exp::Var(required));
                (guard, required)
            })
            .collect();
        let last: Vec<_> = (0..tail_obligations)
            .map(|_| {
                let required = solver.declare_const(Ty::Bool, info);
                solver.assert(Exp::Var(required));
                required
            })
            .collect();
        let select = solver.declare_const(Ty::Bool, info);
        let value = solver.declare_const(Ty::Bool, info);
        let earlier = solver.declare_const(Ty::Bool, info);
        let last_guard = solver.declare_const(Ty::Bool, info);
        let alternatives: Vec<_> = (0..2).map(|_| solver.declare_const(Ty::Bool, info)).collect();
        solver.with_deferred_region_queries(|solver| {
            let root = solver.start_transaction();
            for (guard, required) in first {
                solver.start_transaction_with_guard(Some(Exp::Var(guard)));
                solver.defer_assertion(Exp::Var(required), info);
                solver.commit_transaction();
            }

            solver.start_transaction_with_guard(Some(Exp::And(Box::new(Exp::Var(select)), Box::new(Exp::Var(value)))));
            solver.defer_assertion(Exp::Var(earlier), info);
            for alternative in alternatives {
                solver.defer_assertion(
                    Exp::Ite(Box::new(Exp::Var(select)), Box::new(Exp::Var(value)), Box::new(Exp::Var(alternative))),
                    info,
                );
            }
            solver.commit_transaction();
            solver.start_transaction_with_guard(Some(Exp::Var(last_guard)));
            for required in last {
                solver.defer_assertion(Exp::Var(required), info);
            }
            solver.commit_transaction();

            TEST_OBLIGATION_PROOFS.set(0);
            let before = z3_timeout::test_query_count();
            assert_eq!(solver.check_deferred_assertions(info), Some(Sat));
            assert_eq!(z3_timeout::test_query_count() - before, queries);
            assert_eq!(query::take_test_obligation_selectors(), selectors);
            assert_eq!(TEST_RETAINED_OBLIGATIONS.get(), retained);
            assert_eq!(TEST_OBLIGATION_PROOFS.get(), proofs);
            solver.rollback_transaction(root);
        });
    }
}

#[test]
fn exit_obligations_propagate_four_group_results() {
    configure_tastic(Tactic::Qfaufbv);
    let info = SourceLoc::unknown();
    for (validation, counterexample, first, expected, selectors) in [
        (false, None, None, Some(Unsat), &[16, 16, 16, 1][..]),
        (false, Some(48), None, Some(Sat), &[16, 16, 16, 1][..]),
        (false, Some(48), Some(Z3_L_UNDEF), Some(Sat), &[16, 16, 16, 1][..]),
        (false, None, Some(Z3_L_UNDEF), None, &[16, 16, 16, 1][..]),
        (true, Some(48), Some(Z3_L_UNDEF), None, &[16][..]),
    ] {
        let mut config = Config::new();
        config.validation = validation;
        let ctx = Context::new(config);
        let mut solver = Solver::<B64>::new(&ctx);
        let conditions: Vec<_> = (0..49)
            .map(|index| {
                let condition = Exp::Var(solver.declare_const(Ty::Bool, info));
                if Some(index) != counterexample {
                    solver.assert(condition.clone());
                }
                condition
            })
            .collect();
        solver.with_deferred_region_queries(|solver| {
            let root = solver.start_transaction();
            for condition in conditions {
                solver.defer_assertion(condition, info);
            }

            let before = z3_timeout::test_query_count();
            // 第一组在选择子启用后注入 UNDEF，其余组执行真实查询。
            let result = test_queries::with_results([first], || solver.check_deferred_assertions(info)).unwrap();
            if let Some(expected) = expected {
                assert_eq!(result, expected);
            } else {
                assert!(matches!(result, Error(SmtError::Z3Unknown(_))), "{result:?}");
            }
            assert_eq!(TEST_RETAINED_OBLIGATIONS.get(), 49);
            assert_eq!(z3_timeout::test_query_count() - before, selectors.len());
            assert_eq!(query::take_test_obligation_selectors(), selectors);
            solver.rollback_transaction(root);
        });
    }
}

#[test]
fn exit_obligations_refute_same_guard_in_one_proof() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let select = solver.declare_const(Ty::Bool, info);
    let value = solver.declare_const(Ty::Bool, info);
    let alternatives: Vec<_> = (0..3).map(|_| solver.declare_const(Ty::Bool, info)).collect();
    solver.with_deferred_region_queries(|solver| {
        let root =
            solver.start_transaction_with_guard(Some(Exp::And(Box::new(Exp::Var(select)), Box::new(Exp::Var(value)))));
        for alternative in alternatives {
            solver.defer_assertion(
                Exp::Ite(Box::new(Exp::Var(select)), Box::new(Exp::Var(value)), Box::new(Exp::Var(alternative))),
                info,
            );
        }
        TEST_OBLIGATION_PROOFS.set(0);
        let before = z3_timeout::test_query_count();
        assert_eq!(solver.check_deferred_assertions(info), Some(Unsat));
        assert_eq!(z3_timeout::test_query_count() - before, 0);
        assert_eq!(query::take_test_obligation_selectors().len(), 0);
        assert_eq!(TEST_RETAINED_OBLIGATIONS.get(), 0);
        assert_eq!(TEST_OBLIGATION_PROOFS.get(), 1);
        solver.rollback_transaction(root);
    });
}
