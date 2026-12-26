use super::*;
use crate::bitvector::b64::B64;

fn equal(symbol: Sym, value: u64) -> Exp<Sym> {
    Exp::Eq(Box::new(Exp::Var(symbol)), Box::new(bits64(value, 8)))
}

fn not(exp: Exp<Sym>) -> Exp<Sym> {
    Exp::Not(Box::new(exp))
}

fn values(solver: &Solver<'_, B64>, symbol: Sym, expected: &[u64]) {
    let FiniteDomain::Known(values) = solver.finite_domain(symbol) else {
        panic!("应得到已确认的有限域");
    };
    assert_eq!(values, expected.iter().map(|value| bits64(*value, 8)).collect::<Vec<_>>());
}

#[test]
fn finite_domain_reuses_shared_value_arms() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let location = SourceLoc::unknown();
    let input = solver.declare_bitvector(8, location);
    solver.assert(Or(Box::new(equal(input, 1)), Box::new(equal(input, 2))));
    let guards: Vec<_> = (0..36).map(|_| solver.declare_const(Ty::Bool, location)).collect();
    for initial in [bits64(1, 8), Var(input)] {
        let constrained = initial == Var(input);
        let mut prior = initial;
        for guards in guards.chunks_exact(3) {
            let mut select = |guard, yes, no| {
                Var(solver.define_bitvector(Ite(Box::new(Var(guard)), Box::new(yes), Box::new(no)), location))
            };
            let left = select(guards[0], prior.clone(), bits64(3, 8));
            let right = select(guards[1], bits64(4, 8), prior);
            prior = select(guards[2], left, right);
        }
        let extract = |solver: &Solver<'_, B64>| {
            BOUND_VALUE_VISITS.set(0);
            BOUND_SEARCHES.set(0);
            let Some(values) = PathConditions::new(solver).unwrap().bounds(&prior) else {
                panic!("共享的值臂必须给出有限集合");
            };
            (values, BOUND_VALUE_VISITS.get(), BOUND_SEARCHES.get())
        };
        let (values, visits, searches) = extract(&solver);
        eprintln!("值定义访问 {visits} 次，上界查询 {searches} 次");
        let expected = if constrained { vec![1, 2, 3, 4] } else { vec![1, 3, 4] };
        assert_eq!(values, expected.into_iter().map(|n| bits64(n, 8)).collect::<Vec<_>>());
        assert_eq!((visits, searches), if constrained { (36, 62) } else { (36, 1) }, "值定义访问与上界查询次数");
        if constrained {
            let arm = solver.start_transaction_with_guard(Some(equal(input, 2)));
            assert_eq!(extract(&solver).0, [2, 3, 4].map(|n| bits64(n, 8)));
            solver.rollback_transaction(arm);
            assert_eq!(extract(&solver).0, values);
        }
    }
}

#[test]
fn finite_domain_bool_rejects_the_fourth_loop_reentry_through_ite() {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let limit = solver.declare_bitvector(8, SourceLoc::unknown());
    solver.assert(Exp::Or(
        Box::new(equal(limit, 0)),
        Box::new(Exp::Or(Box::new(equal(limit, 1)), Box::new(equal(limit, 3)))),
    ));
    let mut index = bits64(0, 8);
    let mut finished = Exp::Bool(false);
    for iteration in 1..=4 {
        let last =
            solver.define_const(Exp::Eq(Box::new(index.clone()), Box::new(Exp::Var(limit))), SourceLoc::unknown());
        finished = Exp::Var(solver.define_const(
            Exp::Ite(Box::new(Exp::Var(last)), Box::new(Exp::Bool(true)), Box::new(finished)),
            SourceLoc::unknown(),
        ));
        let reenter = not(finished.clone());
        assert_eq!(solver.finite_domain_bool(&reenter) == Some(false), iteration == 4, "第 {iteration} 次候选回边");
        solver.assert(reenter);
        let next = Exp::Bvadd(Box::new(index.clone()), Box::new(bits64(1, 8)));
        index = Exp::Var(solver.define_bitvector(
            Exp::Ite(Box::new(Exp::Var(last)), Box::new(index), Box::new(next)),
            SourceLoc::unknown(),
        ));
    }
}

#[test]
fn finite_domain_bool_does_not_assume_an_ite_arm_comparison() {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    solver.assert(equal(x, 1));
    // 真臂的比较恒假，假臂仍可成立。
    let predicate = Exp::Ite(Box::new(Exp::Var(guard)), Box::new(equal(x, 2)), Box::new(Exp::Bool(true)));
    assert_eq!(solver.finite_domain_bool(&predicate), None);
    assert_eq!(solver.finite_domain_bool(&not(predicate.clone())), None);
    assert_eq!(solver.finite_domain_bool(&Exp::Or(Box::new(predicate), Box::new(Exp::Var(guard)))), Some(true));
}

#[test]
fn finite_domain_reads_frozen_definitions_across_sparse_blocks() {
    configure_tastic(Tactic::Qfaufbv);
    for no_smt in [false, true] {
        let mut config = Config::new();
        config.solver_options.no_smt = no_smt;
        let context = Context::new(config);
        let mut source = Solver::<B64>::new(&context);
        let location = SourceLoc::unknown();
        let input = source.declare_bitvector(8, location);
        let entry = checkpoint(&mut source);
        source.start_transaction();
        let symbols: Vec<_> = (0..=256).map(|value| source.define_bitvector(bits64(value, 16), location)).collect();
        // 每字选首位，另外选槽位 193，也就是第四字的第二位。
        let selected = [1, 1, 1, 0b11, 1];
        let projected = error_snapshot::SnapshotBlocks::default().project(&source.transaction_events, &selected);
        let mut projected_trace = Trace::new();
        projected_trace.checkpoints = entry.num;
        projected_trace.set_projected(projected);
        projected_trace.set_tail(entry.trace);
        let point = Checkpoint {
            num: entry.num + 1,
            next_var: source.next_var,
            trace: Arc::new(Some(projected_trace)),
            cycles: 0,
            witnesses: WitnessPool::default(),
        };
        let mut replayed = Solver::<B64>::from_checkpoint(&context, point);
        let current = replayed.define_bitvector(bits64(42, 16), location);
        let savepoint = replayed.start_transaction();
        let buffered = replayed.define_bitvector(bits64(84, 16), location);
        let prefix = PathConditions::new(&replayed).unwrap();
        error_snapshot::PROJECTED_BLOCK_VISITS.set(0);
        for _ in 0..32 {
            for i in [0, 256, 192, 64, 193, 128] {
                assert_eq!(prefix.definition(symbols[i]), Some(&bits64(i as u64, 16)));
            }
            assert_eq!(prefix.definition(symbols[65]), None);
            assert_eq!(prefix.definition(input), None);
            assert_eq!(prefix.definition(current), Some(&bits64(42, 16)));
            assert_eq!(prefix.definition(buffered), Some(&bits64(84, 16)));
        }
        assert_eq!(error_snapshot::PROJECTED_BLOCK_VISITS.get(), 5, "每个冻结块只沿链读取一次");
        replayed.rollback_transaction(savepoint);
        assert_eq!(PathConditions::new(&replayed).unwrap().definition(buffered), None);
    }
}

#[test]
fn finite_domain_checkpoint_replay_indexes_frozen_blocks_once() {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut source = Solver::<B64>::new(&context);
    let location = SourceLoc::unknown();
    let input = source.declare_bitvector(8, location);
    let entry = checkpoint(&mut source);
    source.start_transaction();
    let oldest = source.define_bitvector(bits64(7, 8), location);
    for _ in 1..256 {
        source.cycle_count();
    }
    let equality = Exp::Eq(Box::new(Exp::Var(input)), Box::new(Exp::Var(oldest)));
    source.assert(equality.clone());
    let selected = [1; 5];
    let projected = error_snapshot::SnapshotBlocks::default().project(&source.transaction_events, &selected);
    // 首条断言在第五个冻结块，其余三条在后续检查点，均引用最旧块中的定义。
    let mut projected_trace = Trace::new();
    projected_trace.checkpoints = entry.num;
    projected_trace.set_projected(projected);
    projected_trace.set_tail(entry.trace);
    let mut trace = Trace::new();
    trace.checkpoints = entry.num + 1;
    trace.head = vec![Event::Smt(Def::Assert(equality), DefAttrs::default(), location); 3];
    trace.set_tail(Arc::new(Some(projected_trace)));

    error_snapshot::PROJECTED_BLOCK_VISITS.set(0);
    let replayed = Solver::<B64>::from_checkpoint(&context, trace.checkpoint(source.next_var));
    assert_eq!(error_snapshot::PROJECTED_BLOCK_VISITS.get(), 5, "整个检查点重放批次只扫描一次冻结块链");
    values(&replayed, input, &[7]);
}

#[test]
fn finite_domain_prefix_shares_fork_candidates_and_does_not_revisit_events() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let allowed = Exp::Or(Box::new(equal(x, 1)), Box::new(equal(x, 2)));
    solver.assert(allowed);
    let point = checkpoint(&mut solver);
    let mut solver = Solver::<B64>::from_checkpoint(&context, point);
    let root = solver.start_transaction();
    for i in 0..257 {
        solver.define_bitvector(bits64(i, 16), SourceLoc::unknown());
    }
    let positive = equal(x, 1);
    let negative = not(positive.clone());
    PREFIX_EVENT_VISITS.set(0);
    BOUND_SEARCHES.set(0);
    assert_eq!(solver.finite_domain_bool(&positive), None);
    assert_eq!(solver.finite_domain_bool(&negative), None);
    assert_eq!((PREFIX_EVENT_VISITS.get(), BOUND_SEARCHES.get()), (0, 1));

    let first = solver.start_transaction_with_guard(Some(positive.clone()));
    assert_eq!(solver.finite_domain_bool(&positive), Some(true));
    assert_eq!(solver.finite_domain_bool(&negative), Some(false));
    solver.rollback_transaction(first);
    let second = solver.start_transaction_with_guard(Some(negative.clone()));
    assert_eq!(solver.finite_domain_bool(&positive), Some(false));
    assert_eq!(solver.finite_domain_bool(&negative), Some(true));
    solver.rollback_transaction(second);
    assert_eq!(solver.finite_domain_bool(&positive), None);
    solver.rollback_transaction(root);
}

#[test]
fn finite_domain_prefix_tracks_guarded_commit_rebinding_and_rollback() {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let g = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let allowed = Exp::Or(Box::new(equal(x, 1)), Box::new(equal(x, 2)));
    solver.assert(allowed);
    values(&solver, x, &[1, 2]);

    let root = solver.start_transaction();
    solver.start_transaction_with_guard(Some(Exp::Var(g)));
    solver.assert(equal(x, 2));
    values(&solver, x, &[2]);
    solver.commit_transaction();
    values(&solver, x, &[1, 2]);

    solver.start_transaction();
    solver.add(Def::DefineConst(x, bits64(3, 8)));
    assert!(matches!(solver.finite_domain(x), FiniteDomain::Unknown));
    assert_eq!(solver.finite_domain_bool(&equal(x, 3)), None);
    solver.commit_transaction();
    assert!(matches!(solver.finite_domain(x), FiniteDomain::Unknown));
    solver.rollback_transaction(root);
    values(&solver, x, &[1, 2]);

    solver.start_transaction();
    solver.with_transaction_condition(&Exp::Var(g), |solver| {
        solver.assert(equal(x, 2));
        assert_eq!(solver.finite_domain_bool(&equal(x, 1)), Some(false));
    });
    solver.commit_transaction();
    values(&solver, x, &[1, 2]);
    let point = checkpoint(&mut solver);
    let mut replayed = Solver::<B64>::from_checkpoint(&context, point);
    values(&replayed, x, &[1, 2]);
    let guarded = replayed.start_transaction_with_guard(Some(equal(x, 1)));
    assert_eq!(replayed.finite_domain_bool(&equal(x, 2)), Some(false));
    replayed.rollback_transaction(guarded);
}

#[test]
fn finite_domain_prefix_follows_trace_compaction_and_group_selection() {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    solver.start_transaction();
    let discarded = solver.new_logical_arm(None);
    let left = solver.new_logical_arm(None);
    let right = solver.new_logical_arm(None);
    solver.with_logical_arm(discarded, |solver| solver.cycle_count());
    let alias = solver.with_logical_arm(left, |solver| {
        solver.assert(equal(x, 5));
        solver.define_bitvector(Exp::Var(x), SourceLoc::unknown())
    });
    values(&solver, alias, &[5]);
    solver.discard_logical_arm_effects(discarded);
    values(&solver, alias, &[5]);

    for group in
        solver.commit_region_groups(&[left, right], &crate::executor::stats::ExecutionStats::new(false)).unwrap()
    {
        solver.select_region_group(group);
        values(&solver, alias, &[5]);
        let replayed = Solver::<B64>::from_checkpoint(&context, solver.region_group_checkpoint());
        values(&replayed, alias, &[5]);
    }
}

// 冻结的旧投影逐项计算每个候选，作为语义与调用次数的对照。
impl<B: BV> Solver<'_, B> {
    fn reference_projection(
        &self,
        prefix: &PathConditions<'_, B>,
        target: Sym,
        source: Sym,
        candidates: Vec<Exp<Sym>>,
    ) -> FiniteDomain {
        // 对派生锚点代入时保留原等式，防止把它错误地当成独立自由变量。
        let source_var = Exp::Var(source);
        let free = matches!(resolve(&source_var, prefix), Exp::Var(_));
        let anchor = self.translate_exp(&source_var);
        let target_ast = self.translate_exp(&Exp::Var(target));
        let assertions: Vec<_> = prefix.assertions().map(|exp| self.translate_exp(exp)).collect();
        let mut bool_atoms = Vec::new();
        let mut bool_literals = HashMap::new();
        for sym in prefix.bool_symbols() {
            let atom = self.decls[&sym].ast();
            let negative = Ast::mk_not(&atom);
            bool_literals.insert(atom.z3_ast, (sym, true));
            bool_literals.insert(negative.z3_ast, (sym, false));
            bool_atoms.push(negative);
        }
        let mut admissible = Vec::new();
        let mut exact = true;
        'candidate: for candidate in candidates {
            let value = self.translate_exp(&candidate);
            let binding = (!free).then(|| Ast::mk_eq(&anchor, &value));
            let mut literals = HashMap::new();
            let mut satisfiable_by_literals = true;
            let mut can_reuse_witness = self.has_stashed_model();
            for (index, original) in assertions.iter().chain(&binding).enumerate() {
                let is_path_fact = index < assertions.len();
                let mut residual =
                    if is_path_fact { original.substitute(&anchor, &value).unwrap() } else { original.clone() };
                let unchanged = residual.z3_ast == original.z3_ast && is_path_fact;
                match residual.structural_bool() {
                    Some(false) => continue 'candidate,
                    Some(true) => (),
                    None => {
                        can_reuse_witness &= unchanged;
                        if let Some(&(literal, positive)) = bool_literals.get(&residual.z3_ast) {
                            if literals.insert(literal, positive).is_some_and(|previous| previous != positive) {
                                continue 'candidate;
                            }
                        } else {
                            satisfiable_by_literals = false;
                        }
                    }
                }
            }
            let value = match target_ast.substitute(&anchor, &value).unwrap().finite_bits() {
                Some(value) => value,
                None if !free => {
                    let mut projected = HashMap::from([(source, Some(candidate))]);
                    let Some(value) = self.project_finite_definition(target, prefix, &mut projected) else {
                        return FiniteDomain::Unknown;
                    };
                    // 重试的排除式可能引用遭化简的目标。先在原表达式中代入，再判是否必假。
                    for assertion in prefix.assertions() {
                        let mut changed = false;
                        let substituted = assertion
                            .map_var(&mut |sym| {
                                Ok::<_, std::convert::Infallible>(match projected.get(sym) {
                                    Some(Some(value)) => {
                                        changed = true;
                                        value.clone()
                                    }
                                    _ => Exp::Var(*sym),
                                })
                            })
                            .unwrap();
                        if changed && self.translate_exp(&substituted).structural_bool() == Some(false) {
                            continue 'candidate;
                        }
                    }
                    value
                }
                None => return FiniteDomain::Unknown,
            };
            exact &= satisfiable_by_literals || can_reuse_witness;
            if !admissible.contains(&value) {
                admissible.push(value);
            }
        }
        if exact {
            FiniteDomain::Known(admissible)
        } else {
            FiniteDomain::Bounded(admissible)
        }
    }
}

#[test]
fn projected_assertions_evict_only_the_first_inserted_position() {
    let mut cache = prefix_index::ProjectedAssertions::default();
    let entry = |value| prefix_index::ProjectedAssertion {
        assignments: vec![(Sym::from_u32(0), bits64(value, 8))],
        saw_floating_point: false,
        excluded: false,
    };
    for position in 0..4096 {
        cache.insert(position, entry(0));
    }
    for value in 1..=8 {
        cache.insert(0, entry(value));
    }
    let first = cache.get(0).unwrap();
    assert_eq!(first.len(), 8);
    for (slot, value) in first.iter().zip(1..=8) {
        assert_eq!(slot.assignments, entry(value).assignments);
    }

    cache.insert(4096, entry(0));
    assert!(cache.get(0).is_none());
    for position in 1..=4096 {
        let slots = cache.get(position).unwrap_or_else(|| panic!("断言位置 {position} 应当命中"));
        assert_eq!(slots.len(), 1);
        assert_eq!(slots[0].assignments, entry(0).assignments);
    }
}

#[test]
fn projected_assertions_remove_invalidated_positions_from_insertion_order() {
    let mut cache = prefix_index::ProjectedAssertions::default();
    let entry =
        || prefix_index::ProjectedAssertion { assignments: Vec::new(), saw_floating_point: false, excluded: false };
    cache.insert(4096, entry());
    cache.insert(4095, entry());
    cache.retain_prefix(4096);
    assert!(cache.get(4096).is_none());
    cache.insert(4096, entry());
    for position in 0..4094 {
        cache.insert(position, entry());
    }
    cache.insert(4094, entry());
    assert!(cache.get(4095).is_none());
    assert!(cache.get(4096).is_some());

    cache.retain_prefix(0);
    for position in (0..4096).rev() {
        cache.insert(position, entry());
    }
    cache.insert(4096, entry());
    assert!(cache.get(4095).is_none());
    assert!(cache.get(4096).is_some());
}

#[test]
fn projection_slices_definitions_and_assertions_by_anchor() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let source = solver.define_bitvector(Exp::Bvand(Box::new(Exp::Var(x)), Box::new(bits64(254, 8))), info);
    let width = solver.define_bitvector(Exp::Extract(7, 1, Box::new(Exp::Var(source))), info);
    let mut condition = solver.declare_const(Ty::Bool, info);
    for n in 0..128 {
        let flag = solver.declare_const(Ty::Bool, info);
        condition = solver.define_const(Exp::And(Box::new(Exp::Var(condition)), Box::new(Exp::Var(flag))), info);
        solver.assert(Exp::Or(Box::new(Exp::Var(flag)), Box::new(equal(x, n))));
    }
    let target = solver.define_bitvector(
        Exp::Ite(Box::new(Exp::Var(condition)), Box::new(Exp::Var(width)), Box::new(Exp::Var(width))),
        info,
    );
    let widened = solver.define_bitvector(Exp::ZeroExtend(1, Box::new(Exp::Var(width))), info);
    // 这些兄弟定义依赖同一锚点，但不在求取目标的定义链中，候选没有为它们赋值。
    for i in 1..65 {
        let sibling = solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(source)), Box::new(bits64(i, 8))), info);
        let flag = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Or(Box::new(Exp::Var(flag)), Box::new(equal(sibling, 19))));
    }
    let guard = not(Exp::Bvugt(Box::new(Exp::Var(widened)), Box::new(bits64(3, 8))));
    let scope = solver.start_transaction();
    solver.assert(not(Exp::Eq(Box::new(Exp::Var(width)), Box::new(bits64(3, 7)))));
    let prefix = PathConditions::new(&solver).unwrap();
    let anchor = solver.translate_exp(&Exp::Var(source));
    let target_ast = solver.translate_exp(&Exp::Var(target));
    let mut visits = (0, 0);
    let assignments = [10, 2, 6, 0, 12, 8, 4, 14];
    for n in assignments {
        let candidate = bits64(n, 8);
        assert!(target_ast.substitute(&anchor, &solver.translate_exp(&candidate)).unwrap().finite_bits().is_none());
        let expected = solver.reference_projection(&prefix, target, source, vec![candidate.clone()]);
        let expected_domain =
            if n == 6 { FiniteDomain::Known(vec![]) } else { FiniteDomain::Bounded(vec![bits64(n / 2, 7)]) };
        assert_eq!(expected, expected_domain);
        let mut projected = HashMap::from([(source, Some(candidate.clone()))]);
        assert_eq!(solver.project_finite_definition(target, &prefix, &mut projected), Some(bits64(n / 2, 7)));
        assert_eq!(solver.project_order_guard(&guard, &prefix, &mut projected, None), Some(n <= 6));
        assert_eq!(projected[&widened], Some(bits64(n / 2, 8)));
        let mut sliced = HashMap::from([(source, Some(candidate.clone()))]);
        let dependencies = prefix.affected_definitions([source]).unwrap();
        PROJECT_DEFINITION_VISITS.set(0);
        assert_eq!(
            solver.project_finite_definition_with_dependencies(target, &prefix, &mut sliced, Some(&dependencies)),
            projected[&target],
        );
        assert_eq!(solver.project_order_guard(&guard, &prefix, &mut sliced, Some(&dependencies)), Some(n <= 6));
        assert_eq!(sliced[&widened], projected[&widened]);
        assert_eq!(PROJECT_DEFINITION_VISITS.get(), 3, "活动比较只额外展开位宽转换");
        PROJECT_DEFINITION_VISITS.set(0);
        PROJECT_ASSERTION_VISITS.set(0);
        assert_eq!(solver.project_finite_values(&prefix, target, source, vec![candidate]), expected);
        visits.0 += PROJECT_DEFINITION_VISITS.get();
        visits.1 += PROJECT_ASSERTION_VISITS.get();
    }
    assert_eq!(visits, (16, 8), "每个候选只展开写宽与目标定义，只代入引用写宽的断言");
    let candidates = assignments.map(|n| bits64(n, 8)).to_vec();
    let expected = solver.reference_projection(&prefix, target, source, candidates.clone());
    PROJECT_DEFINITION_VISITS.set(0);
    PROJECT_ASSERTION_VISITS.set(0);
    PROJECT_ASSERTION_TRANSLATIONS.set(0);
    assert_eq!(solver.project_finite_values(&prefix, target, source, candidates.clone()), expected);
    assert_eq!((PROJECT_DEFINITION_VISITS.get(), PROJECT_ASSERTION_VISITS.get()), visits);
    assert_eq!(PROJECT_ASSERTION_TRANSLATIONS.get(), 0, "相同断言和代入已分别查过");
    drop(prefix);
    solver.rollback_transaction(scope);
    let sibling = solver.start_transaction();
    solver.assert(not(Exp::Eq(Box::new(Exp::Var(width)), Box::new(bits64(1, 7)))));
    let prefix = PathConditions::new(&solver).unwrap();
    let distinct = solver.reference_projection(&prefix, target, source, candidates.clone());
    assert_ne!(distinct, expected, "同一断言位置在兄弟臂排除另一写宽");
    assert_eq!(solver.project_finite_values(&prefix, target, source, candidates), distinct);
    drop(prefix);
    solver.rollback_transaction(sibling);
}

#[test]
fn projection_handles_5000_definitions_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            configure_tastic(Tactic::Qfaufbv);
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            let info = SourceLoc::unknown();
            let anchor = solver.declare_bitvector(16, info);
            let mut tail = anchor;
            for _ in 0..5000 {
                tail = solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(tail)), Box::new(bits64(1, 16))), info);
            }
            let prefix = PathConditions::new(&solver).unwrap();
            let mut projected = HashMap::from([(anchor, Some(bits64(42, 16)))]);

            assert_eq!(solver.project_finite_definition(tail, &prefix, &mut projected), Some(bits64(5042, 16)));
            assert_eq!(projected.len(), 5001);
            projected.retain(|sym, _| *sym == anchor);
            let dependencies = prefix.affected_definitions([anchor]).unwrap();
            assert_eq!(
                solver.project_finite_definition_with_dependencies(tail, &prefix, &mut projected, Some(&dependencies)),
                Some(bits64(5042, 16)),
            );
            assert_eq!(dependencies.len(), 5001);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn definition_projection_uses_pure_results_and_dispatches_residuals_by_sort() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let y = solver.declare_bitvector(8, loc);
    let add = |a, b| Bvadd(Box::new(a), Box::new(b));
    let shared = solver.define_bitvector(add(Var(x), bits64(2, 8)), loc);
    let target = solver.define_bitvector(add(Var(shared), Var(shared)), loc);
    let residual = solver.define_bitvector(add(Var(x), Var(y)), loc);
    let predicate = solver.define_const(Eq(Box::new(Var(x)), Box::new(Var(y))), loc);
    let prefix = PathConditions::new(&solver).unwrap();

    let project = |sym, input, expected, visits, rebuilds, bools, simplifications| {
        let mut projected = HashMap::from([(x, Some(bits64(input, 8)))]);
        let before_sat = super::super::path_smt_stats().solver_checks;
        PROJECT_DEFINITION_VISITS.set(0);
        PROJECT_DEFINITION_REBUILDS.set(0);
        PROJECT_DEFINITION_TRANSLATIONS.set(0);
        AST_SIMPLIFY_CALLS.set(0);
        STRUCTURAL_BOOLS.set(0);
        assert_eq!(solver.project_finite_definition(sym, &prefix, &mut projected), expected);
        assert_eq!(projected[&sym], expected);
        assert_eq!(PROJECT_DEFINITION_VISITS.get(), visits);
        assert_eq!(PROJECT_DEFINITION_REBUILDS.get(), rebuilds);
        assert_eq!(PROJECT_DEFINITION_TRANSLATIONS.get(), rebuilds);
        assert_eq!(STRUCTURAL_BOOLS.get(), bools);
        assert_eq!(AST_SIMPLIFY_CALLS.get(), simplifications);
        assert_eq!(super::super::path_smt_stats().solver_checks - before_sat, 0);
        projected
    };
    let projected = project(target, 0xff, Some(bits64(2, 8)), 2, 0, 0, 0);
    assert_eq!(projected[&shared], Some(bits64(1, 8)));
    let original = HashMap::from([(x, Some(bits64(0xff, 8)))]);
    let mut interrupted = original.clone();
    let result = crate::executor::program_control::stop_after_checks(20, || {
        solver.project_finite_definition(target, &prefix, &mut interrupted)
    });
    assert_eq!(result, None);
    assert_eq!(interrupted, original);

    project(residual, 0xfe, None, 1, 1, 0, 1);
    project(predicate, 0xfe, None, 1, 1, 1, 1);
}

#[test]
fn active_guard_projection_stops_at_first_false_guard() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let p = solver.declare_const(Ty::Bool, loc);
    let outer = solver.start_transaction_with_guard(Some(Var(p)));
    let inner = solver.start_transaction_with_guard(Some(Bvult(Box::new(Var(x)), Box::new(bits64(0, 8)))));
    let candidates = [bits64(9, 8), bits64(4, 8), bits64(7, 8)];
    let check = |solver: &Solver<'_, B64>, excluded, expected| {
        let prefix = PathConditions::new(solver).unwrap();
        let affected = prefix.affected_definitions([x]).unwrap();
        for order in [None, Some(affected.as_ref())] {
            let mut projected = HashMap::from([(x, Some(bits64(9, 8)))]);
            PROJECT_GUARD_VISITS.set(0);
            AST_SIMPLIFY_CALLS.set(0);
            assert_eq!(solver.projected_guards_exclude(&prefix, &mut projected, order), excluded);
            assert_eq!(PROJECT_GUARD_VISITS.get(), 1);
            assert_eq!(AST_SIMPLIFY_CALLS.get(), 0);
        }
        assert_eq!(solver.project_finite_values(&prefix, x, x, candidates.to_vec()), expected);
    };
    check(&solver, true, FiniteDomain::Known(vec![]));
    solver.rollback_transaction(inner);
    check(&solver, false, FiniteDomain::Known(candidates.to_vec()));
    solver.rollback_transaction(outer);
}

#[test]
fn active_guard_projection_prunes_inline_remainders_and_symbolic_residuals() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let f = solver.fresh();
    solver.add(Def::DeclareFun(f, vec![Ty::BitVec(8)], Ty::BitVec(8)));
    let call = |arg| Box::new(App(f, vec![arg]));
    let modulo = solver.define_bitvector(Bvsmod(Box::new(Var(x)), Box::new(bits64(3, 8))), loc);
    let guard = |op: fn(_, _) -> _| Eq(Box::new(op(Box::new(Var(x)), Box::new(bits64(3, 8)))), Box::new(bits64(2, 8)));
    for (guard, pure) in [
        (guard(Bvurem), true),
        (guard(Bvsmod), false),
        (equal(modulo, 2), false),
        (Neq(call(Var(x)), call(bits64(4, 8))), false),
    ] {
        let tx = solver.start_transaction_with_guard(Some(guard));
        let prefix = PathConditions::new(&solver).unwrap();
        let affected = prefix.affected_definitions([x]).unwrap();
        for order in [None, Some(affected.as_ref())] {
            let before = AST_SIMPLIFY_CALLS.get();
            let kept: Vec<_> = [bits64(4, 8), bits64(5, 8)]
                .into_iter()
                .filter(|value| {
                    let mut projected = HashMap::from([(x, Some(value.clone()))]);
                    !solver.projected_guards_exclude(&prefix, &mut projected, order)
                })
                .collect();
            assert_eq!(kept, [bits64(5, 8)]);
            if pure {
                assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0);
            }
        }
        solver.rollback_transaction(tx);
    }
}

#[test]
fn definition_projection_caches_more_than_eight_candidate_values() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let modulo = solver.define_bitvector(Bvsmod(Box::new(Var(x)), Box::new(bits64(3, 8))), loc);
    let prefix = PathConditions::new(&solver).unwrap();
    let project = |n| {
        let mut projected = HashMap::from([(x, Some(bits64(n, 8)))]);
        solver.project_finite_definition(modulo, &prefix, &mut projected)
    };
    for (n, expected) in [0, 1, 2, 0, 1, 2, 0, 1, 2].into_iter().enumerate() {
        assert_eq!(project(n as u64), Some(bits64(expected, 8)));
    }
    let before = PROJECT_DEFINITION_TRANSLATIONS.get();
    assert_eq!(project(0), Some(bits64(0, 8)));
    assert_eq!(PROJECT_DEFINITION_TRANSLATIONS.get() - before, 0);
}

#[test]
fn projection_matches_recursive_definition_walk_on_a_diamond() {
    fn recursive(
        solver: &Solver<'_, B64>,
        sym: Sym,
        prefix: &PathConditions<'_, B64>,
        projected: &mut HashMap<Sym, Option<Exp<Sym>>>,
    ) -> Option<Exp<Sym>> {
        if let Some(value) = projected.get(&sym) {
            return value.clone();
        }
        let value = prefix.definition(sym).and_then(|definition| {
            let mut changed = false;
            let expression = definition
                .map_var(&mut |input| {
                    Ok::<_, std::convert::Infallible>(match recursive(solver, *input, prefix, projected) {
                        Some(value) => {
                            changed = true;
                            value
                        }
                        None => Exp::Var(*input),
                    })
                })
                .unwrap();
            if !changed {
                return None;
            }
            let mut ast = solver.translate_exp(&expression);
            ast.finite_bits().or_else(|| ast.structural_bool().map(Exp::Bool))
        });
        projected.insert(sym, value.clone());
        value
    }

    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let anchor = solver.declare_bitvector(8, info);
    let unknown = solver.declare_bitvector(8, info);
    let shared = solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(anchor)), Box::new(bits64(1, 8))), info);
    let left = solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(shared)), Box::new(Exp::Var(shared))), info);
    let right = solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(shared)), Box::new(Exp::Var(unknown))), info);
    let guard = solver.define_const(equal(left, 12), info);
    let target = solver.define_bitvector(
        Exp::Ite(Box::new(Exp::Var(guard)), Box::new(Exp::Var(left)), Box::new(Exp::Var(right))),
        info,
    );
    let prefix = PathConditions::new(&solver).unwrap();
    let mut actual = HashMap::from([(anchor, Some(bits64(5, 8)))]);
    let mut expected = actual.clone();

    PROJECT_TRANSLATIONS.set(0);
    let (reference, reference_subs, reference_bools) =
        projection_counts(|| recursive(&solver, target, &prefix, &mut expected));
    let reference_translations = PROJECT_TRANSLATIONS.get();
    PROJECT_TRANSLATIONS.set(0);
    PROJECT_DEFINITION_VISITS.set(0);
    let (result, subs, bools) = projection_counts(|| solver.project_finite_definition(target, &prefix, &mut actual));

    assert_eq!(result, Some(bits64(12, 8)));
    assert_eq!(result, reference);
    assert_eq!(
        actual,
        HashMap::from([
            (anchor, Some(bits64(5, 8))),
            (shared, Some(bits64(6, 8))),
            (left, Some(bits64(12, 8))),
            (guard, Some(Exp::Bool(true))),
            (target, Some(bits64(12, 8))),
        ])
    );
    assert_eq!(PROJECT_DEFINITION_VISITS.get(), 4, "未选臂及其输入未参与求值");
    assert_eq!(expected.get(&right), Some(&None));
    assert_eq!(expected.get(&unknown), Some(&None));
    assert_eq!((PROJECT_TRANSLATIONS.get(), subs), (reference_translations, reference_subs));
    // 布尔守卫直接求值；位向量残余也无需再探测布尔值。
    assert_eq!((reference_bools, bools), (2, 0));
}

fn projection_counts<T>(f: impl FnOnce() -> T) -> (T, usize, usize) {
    PROJECT_SUBSTITUTIONS.set(0);
    STRUCTURAL_BOOLS.set(0);
    (f(), PROJECT_SUBSTITUTIONS.get(), STRUCTURAL_BOOLS.get())
}

#[test]
fn projection_factors_independent_assertions() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    solver.assert(not(equal(x, 16)));
    for _ in 0..256 {
        let b = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(b));
    }
    let prefix = PathConditions::new(&solver).unwrap();
    let candidates: Vec<_> = (0..16).map(|v| bits64(v, 8)).collect();
    let (expected, old_sub, old_bool) =
        projection_counts(|| solver.reference_projection(&prefix, x, x, candidates.clone()));
    let (actual, sub, boolean) = projection_counts(|| solver.project_finite_values(&prefix, x, x, candidates.clone()));
    assert_eq!(actual, FiniteDomain::Known(candidates));
    assert_eq!(actual, expected);
    assert_eq!((old_sub, old_bool), (16 * 258, 16 * 257));
    eprintln!("投影代入 {old_sub} → {sub}，结构判定 {old_bool} → {boolean}");
    assert_eq!((sub, boolean), (16, 256), "独立断言的代入与结构判定次数");
}

#[test]
fn projection_matches_reference_for_literals_bindings_and_witness() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let b = solver.declare_const(Ty::Bool, info);
    let derived =
        solver.define_bitvector(Exp::Ite(Box::new(Exp::Var(b)), Box::new(bits64(0, 8)), Box::new(bits64(1, 8))), info);
    let folded = solver.define_bitvector(bits64(0, 8), info);
    let compare = |solver: &Solver<'_, B64>, source, expected| {
        let prefix = PathConditions::new(solver).unwrap();
        let candidates = vec![bits64(0, 8), bits64(1, 8)];
        let reference = solver.reference_projection(&prefix, source, source, candidates.clone());
        let result = solver.project_finite_values(&prefix, source, source, candidates);
        assert_eq!(result, reference);
        assert_eq!(result, expected);
    };
    let both = || vec![bits64(0, 8), bits64(1, 8)];
    solver.assert(Exp::Bool(true));
    solver.assert(Exp::Var(b));
    compare(&solver, x, FiniteDomain::Known(both()));
    compare(&solver, derived, FiniteDomain::Known(vec![bits64(0, 8)]));
    compare(&solver, folded, FiniteDomain::Known(vec![bits64(0, 8)]));
    let tx = solver.start_transaction();
    solver.assert(Exp::Or(Box::new(equal(x, 0)), Box::new(equal(y, 3))));
    assert!(matches!(solver.check_sat(info), Sat));
    // x=1 的非字面量残余式由代入产生，原路径见证不能认证它。
    compare(&solver, x, FiniteDomain::Bounded(both()));
    let prefix = PathConditions::new(&solver).unwrap();
    assert_eq!(solver.project_finite_values(&prefix, y, x, both()), FiniteDomain::Unknown);
    assert_eq!(solver.reference_projection(&prefix, y, x, both()), FiniteDomain::Unknown);
    solver.rollback_transaction(tx);
    // 代入 x=0 后只剩 ¬b，与公共字面量 b 矛盾。
    solver.assert(Exp::Or(Box::new(equal(x, 1)), Box::new(not(Exp::Var(b)))));
    compare(&solver, x, FiniteDomain::Known(vec![bits64(1, 8)]));
    solver.assert(equal(y, 3));
    compare(&solver, x, FiniteDomain::Bounded(vec![bits64(1, 8)]));
    assert!(matches!(solver.check_sat(info), Sat));
    assert!(solver.has_stashed_model());
    compare(&solver, x, FiniteDomain::Known(vec![bits64(1, 8)]));
    solver.assert(not(Exp::Var(b)));
    compare(&solver, x, FiniteDomain::Known(vec![]));
    solver.assert(Exp::Bool(false));
    compare(&solver, x, FiniteDomain::Known(vec![]));
}

#[test]
fn projection_reuses_ast_work_across_prefix_growth_and_anchors() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    for sym in [x, y] {
        solver.assert(Exp::Or(Box::new(equal(sym, 0)), Box::new(equal(sym, 1))));
    }
    for _ in 0..256 {
        let b = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(b));
    }
    let count = |solver: &Solver<'_, B64>, sym| {
        PROJECT_TRANSLATIONS.set(0);
        let (result, sub, boolean) = projection_counts(|| solver.finite_domain(sym));
        assert_eq!(result, FiniteDomain::Bounded(vec![bits64(0, 8), bits64(1, 8)]));
        (PROJECT_TRANSLATIONS.get(), sub, boolean)
    };
    let cold = count(&solver, x);
    let warm = count(&solver, x);
    eprintln!("同一锚点首次／再次（翻译、代入、结构判定） {cold:?}／{warm:?}");
    assert_eq!(cold, (258, 2, 257));
    assert_eq!(warm, (0, 0, 0));
    assert_eq!(count(&solver, y), (0, 2, 1));
    let b = solver.declare_const(Ty::Bool, info);
    solver.assert(not(Exp::Var(b)));
    assert_eq!(count(&solver, x), (1, 2, 1));
    assert_eq!(count(&solver, y), (0, 2, 0));
}

#[test]
fn projection_cache_tracks_rollback_rewritten_guard_and_new_context() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let b = solver.declare_const(Ty::Bool, info);
    solver.assert(Exp::Or(Box::new(equal(x, 0)), Box::new(equal(x, 1))));
    let root = solver.start_transaction();
    let inner = solver.start_transaction();
    solver.assert(equal(x, 0));
    values(&solver, x, &[0]);
    solver.rollback_transaction(inner);
    solver.start_transaction_with_guard(Some(Exp::Var(b)));
    solver.assert(equal(x, 1));
    values(&solver, x, &[1]);
    solver.commit_transaction();
    values(&solver, x, &[0, 1]);
    solver.with_transaction_condition(&Exp::Var(b), |solver| values(solver, x, &[1]));
    values(&solver, x, &[0, 1]);
    solver.rollback_transaction(root);
    values(&solver, x, &[0, 1]);
    let point = checkpoint(&mut solver);
    let other = Context::new(Config::new());
    let mut replay = Solver::from_checkpoint(&other, point);
    PROJECT_TRANSLATIONS.set(0);
    values(&replay, x, &[0, 1]);
    assert_eq!(PROJECT_TRANSLATIONS.get(), 1);
    replay.assert(equal(x, 1));
    values(&replay, x, &[1]);
    values(&solver, x, &[0, 1]);
}

#[test]
fn projection_registers_cached_prefix_root_after_rollback() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    solver.assert(equal(x, 1));
    let tx = solver.start_transaction();
    solver.assert(equal(y, 3));
    {
        let prefix = PathConditions::new(&solver).unwrap();
        let mut cache = prefix.index.projection.borrow_mut();
        let before = PROJECT_TRANSLATIONS.get();
        prefix.translate_projection_suffix(&solver, &mut cache).unwrap();
        assert_eq!(PROJECT_TRANSLATIONS.get() - before, 2);
        assert_eq!(cache.visible_assertions, [0, 1]);
    }

    solver.rollback_transaction(tx);
    let prefix = PathConditions::new(&solver).unwrap();
    let root = {
        let cache = prefix.index.projection.borrow();
        assert_eq!(cache.assertions.len(), 1);
        cache.assertions[0].unwrap()
    };
    let ast = solver.translate_exp(&Exp::Var(x));
    let anchor = prefix.branch_anchor(&solver, &ast);
    let before = PROJECT_TRANSLATIONS.get();
    let excluded = [1, 2]
        .map(|value| prefix.excludes_branch_candidate(&solver, &anchor, &solver.translate_exp(&bits64(value, 8))));
    assert_eq!(PROJECT_TRANSLATIONS.get() - before, 0);
    assert_eq!(prefix.index.asts.stable_references(root), 1);
    assert_eq!(excluded, [false, true]);
}

#[test]
fn projection_registers_cached_prefix_root_after_loop_slice_change() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    solver.assert(equal(x, 1));
    let project = |solver: &Solver<'_, B64>| {
        let prefix = PathConditions::new(solver).unwrap();
        solver.project_finite_values(&prefix, x, x, vec![bits64(1, 8), bits64(2, 8)])
    };
    let expected = FiniteDomain::Known(vec![bits64(1, 8)]);
    let before = PROJECT_TRANSLATIONS.get();
    assert_eq!(project(&solver), expected);
    assert_eq!(PROJECT_TRANSLATIONS.get() - before, 1);
    let root = solver.finite_prefix.as_ref().unwrap().projection.borrow().assertions[0].unwrap();

    solver.with_deferred_region_queries(|solver| {
        let tx = solver.start_transaction();
        solver.mark_loop_slice();
        assert!(solver.current_loop_slice().is_some());
        let before = PROJECT_TRANSLATIONS.get();
        let projected = project(solver);
        assert_eq!(PROJECT_TRANSLATIONS.get() - before, 0);
        assert_eq!(solver.finite_prefix.as_ref().unwrap().asts.stable_references(root), 1);
        assert_eq!(projected, expected);
        solver.rollback_transaction(tx);
    });
    let before = PROJECT_TRANSLATIONS.get();
    assert_eq!(project(&solver), expected);
    assert_eq!(PROJECT_TRANSLATIONS.get() - before, 0);
}

#[test]
fn projection_rollback_removes_invalid_shared_candidates() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    solver.assert(not(equal(x, 0)));
    solver.assert(not(equal(y, 3)));
    let x_ast = solver.translate_exp(&Exp::Var(x));
    let y_ast = solver.translate_exp(&Exp::Var(y));
    let retained = solver.translate_exp(&bits64(0, 8));
    let allowed = solver.translate_exp(&bits64(1, 8));
    let excludes = |solver: &Solver<'_, B64>, anchor: &Ast, candidate: &Ast| {
        let prefix = PathConditions::new(solver).unwrap();
        prefix.excludes_branch_candidate(solver, &prefix.branch_anchor(solver, anchor), candidate)
    };
    assert!(excludes(&solver, &x_ast, &retained));
    assert!(!excludes(&solver, &y_ast, &allowed));

    for value in [2, 4, 2] {
        let candidate = solver.translate_exp(&bits64(value, 8));
        let tx = solver.start_transaction();
        solver.assert(not(equal(y, 0)));
        solver.assert(not(equal(x, value)));
        solver.assert(not(equal(y, value)));
        assert!(excludes(&solver, &y_ast, &retained));
        assert!(!excludes(&solver, &y_ast, &allowed));
        assert!(excludes(&solver, &x_ast, &candidate));
        assert!(excludes(&solver, &y_ast, &candidate));
        let index = solver.finite_prefix.as_ref().unwrap();
        assert_eq!(index.projection.borrow().ordinary.anchors.test_entry_counts(), (5, 7));
        assert_eq!(index.ordinary_asts.retained_count(), 5);
        assert_eq!(index.ordinary_asts.stable_references(retained.z3_ast), 2);
        assert_eq!(index.ordinary_asts.stable_references(candidate.z3_ast), 2);

        solver.rollback_transaction(tx);
        let index = solver.finite_prefix.as_ref().unwrap();
        assert_eq!(index.projection.borrow().ordinary.anchors.test_entry_counts(), (2, 4));
        assert_eq!(index.ordinary_asts.retained_count(), 4);
        assert_eq!(index.ordinary_asts.stable_references(x_ast.z3_ast), 1);
        assert_eq!(index.ordinary_asts.stable_references(y_ast.z3_ast), 1);
        assert_eq!(index.ordinary_asts.stable_references(retained.z3_ast), 1);
        assert_eq!(index.ordinary_asts.stable_references(allowed.z3_ast), 1);
        assert_eq!(index.ordinary_asts.stable_references(candidate.z3_ast), 0);
        assert!(excludes(&solver, &x_ast, &retained));
        assert!(!excludes(&solver, &y_ast, &allowed));
    }
}

#[test]
fn projection_resumes_after_stop_between_active_guards() {
    use crate::executor::program_control::{interrupted, CheckScope, ProgramControl};

    if !resolver_test("projection_resumes_after_stop_between_active_guards") {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let y = solver.declare_bitvector(8, SourceLoc::unknown());
    let tx = solver.start_transaction_with_guard(Some(equal(x, 1)));
    solver.assert(not(equal(x, 3)));
    solver.with_transaction_condition(&not(equal(x, 2)), |solver| {
        let prefix = PathConditions::new(solver).unwrap();
        let ast = solver.translate_exp(&Exp::Var(x));
        let anchor = prefix.branch_anchor(solver, &ast);
        let zero = solver.translate_exp(&bits64(0, 8));
        {
            let _control = ProgramControl::install();
            let _checks = CheckScope::enter(true);
            prefix_index::AFTER_SPARSE_GUARD.set(Some(|| assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0)));
            assert!(!prefix.excludes_branch_candidate(solver, &anchor, &zero));
            assert!(interrupted());
            let visits = prefix_index::DEFINITION_DEPENDENCY_VISITS.get();
            assert!(prefix.affected_definitions([y]).is_none());
            assert_eq!(prefix_index::DEFINITION_DEPENDENCY_VISITS.get() - visits, 0);
            let translations = PROJECT_TRANSLATIONS.get();
            assert_eq!(solver.project_finite_values(&prefix, x, x, vec![bits64(0, 8)]), FiniteDomain::Unknown);
            assert_eq!(PROJECT_TRANSLATIONS.get() - translations, 0);
        }
        assert_eq!(
            solver.project_finite_values(&prefix, x, x, vec![bits64(0, 8), bits64(1, 8)]),
            FiniteDomain::Known(vec![bits64(1, 8)])
        );
    });
    solver.rollback_transaction(tx);
}

#[test]
fn projection_resumes_sparse_exclusion_after_stopped_full_propagation() {
    use crate::executor::program_control::{interrupted, CheckScope, ProgramControl};

    if !resolver_test("projection_resumes_sparse_exclusion_after_stopped_full_propagation") {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let f = solver.fresh();
    solver.add(Def::DeclareFun(f, vec![Ty::BitVec(8)], Ty::BitVec(8)));
    let call = |arg| Box::new(Exp::App(f, vec![arg]));
    for value in [0, 1] {
        solver.assert(not(Exp::Eq(call(Exp::Var(x)), call(bits64(value, 8)))));
    }
    solver.assert(equal(y, 3));
    let prefix = PathConditions::new(&solver).unwrap();
    let ast = solver.translate_exp(&Exp::Var(x));
    let anchor = prefix.branch_anchor(&solver, &ast);
    let excludes = |value| prefix.excludes_branch_candidate(&solver, &anchor, &solver.translate_exp(&bits64(value, 8)));
    let project = || solver.project_finite_values(&prefix, x, x, vec![bits64(0, 8), bits64(1, 8)]);
    assert!(excludes(0));
    {
        let _control = ProgramControl::install();
        let _checks = CheckScope::enter(true);
        projection::DURING_DEPENDENCY_PROPAGATION.set(Some(|| assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0)));
        assert_eq!(project(), FiniteDomain::Unknown);
        assert!(interrupted());
    }
    assert!(excludes(1));
    assert_eq!(project(), FiniteDomain::Known(Vec::new()));
}

#[test]
fn excludes_branch_candidate_skips_translating_unrelated_assertions() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let from_x = solver.define_bitvector(Exp::Bvxor(Box::new(Exp::Var(x)), Box::new(bits64(1, 8))), info);
    let large = (1..=64).fold(Exp::Var(y), |sum, value| Exp::Bvadd(Box::new(sum), Box::new(bits64(value, 8))));
    let from_y = solver.define_bitvector(large, info);
    let tx = solver.start_transaction();
    solver.assert(equal(from_y, 9));
    solver.assert(not(equal(x, 5)));
    solver.assert(not(equal(from_x, 7)));

    let prefix = PathConditions::new(&solver).unwrap();
    let ast = solver.translate_exp(&Exp::Var(x));
    let anchor = prefix.branch_anchor(&solver, &ast);
    // 先消费相关定义，令候选排除期间的计数只检验无关定义是否被首次读取。
    solver.translate_exp(&Exp::Var(from_x));
    let translations = PROJECT_TRANSLATIONS.get();
    let before = AST_SIMPLIFY_CALLS.get();
    for (value, excluded) in [(5, true), (6, true), (4, false)] {
        let candidate = solver.translate_exp(&bits64(value, 8));
        assert_eq!(prefix.excludes_branch_candidate(&solver, &anchor, &candidate), excluded, "x = {value}");
    }
    assert_eq!(PROJECT_TRANSLATIONS.get() - translations, 2);
    assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0, "候选排除期间不得触发无关定义的首次原生化简");
    solver.translate_exp(&Exp::Var(from_y));
    assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 1, "依赖 y 的定义直到显式读取才触发原生化简");
    solver.rollback_transaction(tx);
}

#[test]
fn projection_filters_function_applications_by_arguments() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let f = solver.fresh();
    let nullary = solver.fresh();
    solver.add(Def::DeclareFun(f, vec![Ty::BitVec(8)], Ty::BitVec(8)));
    solver.add(Def::DeclareFun(nullary, vec![], Ty::Bool));
    let call = |arg| Exp::App(f, vec![arg]);
    let from_y = solver.define_bitvector(call(Exp::Var(y)), info);
    let from_x = solver.define_bitvector(call(Exp::Var(x)), info);
    solver.assert(Exp::App(nullary, vec![]));
    solver.assert(equal(from_y, 9));
    solver.assert(not(Exp::Eq(Box::new(Exp::Var(from_x)), Box::new(call(bits64(0, 8))))));
    let prefix = PathConditions::new(&solver).unwrap();
    let ast = solver.translate_exp(&Exp::Var(x));
    let anchor = prefix.branch_anchor(&solver, &ast);
    let zero = solver.translate_exp(&bits64(0, 8));
    PROJECT_TRANSLATIONS.set(0);
    assert!(prefix.excludes_branch_candidate(&solver, &anchor, &zero));
    assert_eq!(PROJECT_TRANSLATIONS.get(), 1);
}

fn check_projection_after_ordinary_ast_watermark(append_assertion: bool, expected: &[u64]) {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(32, info);
    let y = solver.declare_bitvector(32, info);
    let equal = |value| Exp::Eq(Box::new(Exp::Var(x)), Box::new(bits64(value, 32)));
    solver.assert(Exp::Or(Box::new(equal(0)), Box::new(equal(1))));
    let anchor_ast = solver.translate_exp(&Exp::Var(x));
    let prefix = PathConditions::new(&solver).unwrap();
    let anchor = prefix.branch_anchor(&solver, &anchor_ast);
    for n in 0..32_767 {
        let candidate = solver.translate_exp(&bits64(n, 32));
        assert_eq!(prefix.excludes_branch_candidate(&solver, &anchor, &candidate), n > 1);
    }
    let other = solver.translate_exp(&Exp::Var(y));
    let oldest = solver.translate_exp(&bits64(0, 32));
    let excluded = solver.translate_exp(&bits64(2, 32));
    let allowed = solver.translate_exp(&bits64(1, 32));
    assert!(!prefix.excludes_branch_candidate(&solver, &prefix.branch_anchor(&solver, &other), &allowed));
    let index = solver.finite_prefix.as_ref().unwrap();
    let root = index.projection.borrow().assertions[0];
    assert_eq!(index.ordinary_asts.retained_count(), 32_769);
    assert_eq!(index.ordinary_asts.stable_references(oldest.z3_ast), 1);
    assert_eq!(index.ordinary_asts.stable_references(allowed.z3_ast), 2);

    let tx = solver.start_transaction_with_guard(Some(Exp::Bool(true)));
    let index = solver.finite_prefix.as_ref().unwrap();
    assert_eq!(index.ordinary_asts.retained_count(), 32_768);
    assert_eq!(index.ordinary_asts.stable_references(oldest.z3_ast), 0);
    assert_eq!(index.ordinary_asts.stable_references(allowed.z3_ast), 2);
    assert_eq!(index.ordinary_asts.stable_references(excluded.z3_ast), 1);
    assert_eq!(index.ordinary_asts.stable_references(anchor_ast.z3_ast), 1);
    assert_eq!(index.projection.borrow().assertions[0], root);
    prefix_index::ORDINARY_ANCHOR_CHECKS.set(0);
    let prefix = PathConditions::new(&solver).unwrap();
    assert!(prefix.excludes_branch_candidate(&solver, &anchor, &excluded));
    assert!(!prefix.excludes_branch_candidate(&solver, &anchor, &allowed));
    assert_eq!(prefix_index::ORDINARY_ANCHOR_CHECKS.get(), 0);
    if append_assertion {
        solver.assert(not(equal(1)));
    }
    let prefix = PathConditions::new(&solver).unwrap();
    assert_eq!(prefix.excludes_branch_candidate(&solver, &anchor, &allowed), append_assertion);
    let candidates = (0..3).map(|n| bits64(n, 32)).collect();
    let expected = FiniteDomain::Known(expected.iter().map(|&n| bits64(n, 32)).collect());
    assert_eq!(solver.project_finite_values(&prefix, x, x, candidates), expected);
    solver.rollback_transaction(tx);
    let prefix = PathConditions::new(&solver).unwrap();
    assert!(!prefix.excludes_branch_candidate(&solver, &anchor, &allowed));
    assert!(prefix.excludes_branch_candidate(&solver, &anchor, &excluded));
    assert_eq!(solver.finite_prefix.as_ref().unwrap().projection.borrow().assertions.as_slice(), &[root]);
    let index = solver.finite_prefix.as_mut().unwrap();
    index.invalidate_candidates();
    assert_eq!(index.ordinary_asts.retained_count(), 0);
    assert_eq!(index.asts.stable_references(root.unwrap()), 0);
}

#[test]
fn projection_watermark_preserves_ordinary_roots_without_append() {
    check_projection_after_ordinary_ast_watermark(false, &[0, 1]);
}

#[test]
fn projection_watermark_preserves_ordinary_roots_with_append() {
    check_projection_after_ordinary_ast_watermark(true, &[0]);
}

#[test]
fn projection_related_candidates_share_a_dag_and_reuse_results() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let alias = solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(x)), Box::new(bits64(1, 8))), info);
    let b = solver.declare_const(Ty::Bool, info);
    let shared = Exp::Ite(Box::new(equal(x, 1)), Box::new(Exp::Var(b)), Box::new(Exp::Bool(true)));
    for i in 16..48 {
        solver.assert(Exp::Or(Box::new(shared.clone()), Box::new(equal(x, i))));
    }
    let candidates: Vec<_> = (0..16).map(|v| bits64(v, 8)).collect();
    let check = |solver: &Solver<'_, B64>, target| {
        let prefix = PathConditions::new(solver).unwrap();
        let expected = solver.reference_projection(&prefix, target, x, candidates.clone());
        let (actual, sub, boolean) =
            projection_counts(|| solver.project_finite_values(&prefix, target, x, candidates.clone()));
        assert_eq!(expected, actual);
        (sub, boolean)
    };
    let cold = check(&solver, x);
    let warm = check(&solver, alias);
    let tx = solver.start_transaction();
    solver.assert(not(Exp::Var(b)));
    let appended = check(&solver, alias);
    solver.rollback_transaction(tx);
    let restored = check(&solver, alias);
    eprintln!("相关断言（全量代入、结构判定），首次 {cold:?}，换目标 {warm:?}，追加 {appended:?}，回滚 {restored:?}");
    assert_eq!((cold.0, restored.0), (16, 16), "首轮与回滚后相关候选的全量代入次数");
    assert_eq!((cold.1, restored.1), (32, 0), "首轮与回滚后相关候选的结构判定次数");
    assert_eq!(warm, (16, 0));
    assert_eq!((appended.0, appended.1), (15, 1), "追加断言后的全量代入与结构判定次数");
}

#[test]
fn projection_reuses_nonliteral_without_keeping_its_residual() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    solver.assert(Exp::Or(Box::new(equal(x, 0)), Box::new(equal(y, 4))));
    for with_witness in [false, true] {
        if with_witness {
            assert!(matches!(solver.check_sat(info), Sat));
        }
        let prefix = PathConditions::new(&solver).unwrap();
        for value in 0..4 {
            let candidates = vec![bits64(value, 8)];
            let expected = solver.reference_projection(&prefix, x, x, candidates.clone());
            for warm in [false, true] {
                let (actual, _, boolean) =
                    projection_counts(|| solver.project_finite_values(&prefix, x, x, candidates.clone()));
                assert_eq!(actual, expected);
                if warm {
                    assert_eq!(boolean, 0, "同一候选重复投影，value={value}");
                }
            }
        }
    }
}

#[test]
fn slice_queries_reuse_candidate_facts_across_sibling_guards() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let g = solver.declare_const(Ty::Bool, info);
    let other = solver.declare_bitvector(8, info);
    for n in 0..128 {
        solver.assert(Exp::Or(Box::new(equal(x, n)), Box::new(equal(other, n))));
    }
    let candidates: Vec<_> = (0..4).map(|v| bits64(v, 8)).collect();
    let mut counts = Vec::new();
    for guard in [Exp::Var(g), not(Exp::Var(g)), equal(x, 2)] {
        let tx = solver.start_transaction_with_guard(Some(guard));
        let prefix = PathConditions::new(&solver).unwrap();
        let expected = solver.reference_projection(&prefix, x, x, candidates.clone());
        AST_SIMPLIFY_CALLS.set(0);
        let (actual, sub, _) = projection_counts(|| solver.project_finite_values(&prefix, x, x, candidates.clone()));
        counts.push((sub, AST_SIMPLIFY_CALLS.get()));
        assert_eq!(actual, expected);
        solver.rollback_transaction(tx);
    }
    eprintln!("相邻活动臂的全量代入／化简 {counts:?}");
    assert_eq!(counts[1].1, 0, "兄弟守卫共用候选事实后的原生化简次数");
}

#[test]
fn slice_queries_bound_shared_boolean_dag_once() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let mut both = solver.define_const(Exp::Or(Box::new(equal(x, 3)), Box::new(equal(x, 1))), info);
    for _ in 0..10 {
        both = solver.define_const(Exp::And(Box::new(Exp::Var(both)), Box::new(Exp::Var(both))), info);
    }
    solver.assert(Exp::Var(both));
    let prefix = PathConditions::new(&solver).unwrap();
    let expected = vec![bits64(3, 8), bits64(1, 8)];
    BOUND_NODE_VISITS.set(0);
    assert_eq!(prefix.bounds(&Exp::Var(x)), Some(expected));
    let visits = BOUND_NODE_VISITS.get();
    eprintln!("共享子式上界访问 {visits}");
    assert_eq!(visits, 13, "共享布尔 DAG 的节点访问次数");
}

#[test]
fn budget_cleanup_guard_conflict_walks_deep_shared_dag() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let bit = solver.declare_const(Ty::Bool, info);
    let mut term = bit;
    for _ in 0..512 {
        term = solver.define_const(And(Box::new(Var(term)), Box::new(Var(term))), info);
    }
    let prefix = PathConditions::new(&solver).unwrap();
    let reach = Var(term);
    let guards = [Not(Box::new(Var(bit)))];
    assert!(guard_conflict::contradiction(&prefix, &reach, &guards));
    let reach = Or(Box::new(Var(term)), Box::new(Var(bit)));
    assert!(guard_conflict::contradiction(&prefix, &reach, &guards));
    assert!(!guard_conflict::contradiction(&prefix, &reach, &[Var(bit)]));
}

#[test]
fn budget_review_cyclic_guard_keeps_the_error_leaf() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let g = solver.declare_const(Ty::Bool, info);
    let p = solver.declare_const(Ty::Bool, info);
    solver.add_event(Event::Smt(
        Def::Assert(Eq(Box::new(Var(g)), Box::new(Or(Box::new(Var(g)), Box::new(Var(p)))))),
        DefAttrs { attrs: 16 },
        info,
    ));
    let negated = Not(Box::new(Var(g)));
    assert!(!solver.arm_error_guard_is_dead(&negated));
    assert!(!solver.arm_error_guard_is_dead(&Var(g)));
    let tx = solver.start_transaction();
    solver.with_transaction_condition(&Var(p), |solver| {
        assert!(solver.arm_error_guard_is_dead(&negated));
    });
    solver.rollback_transaction(tx);
}

#[test]
fn active_guard_projection_keeps_unknown_cyclic_guard_candidates() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let g = solver.declare_const(Ty::Bool, loc);
    let p = solver.define_const(equal(x, 4), loc);
    let q = solver.declare_const(Ty::Bool, loc);
    let recurrence = Or(Box::new(Var(g)), Box::new(Var(p)));
    solver.add_event(Event::Smt(Def::Assert(Eq(Box::new(Var(g)), Box::new(recurrence))), DefAttrs { attrs: 16 }, loc));
    let tx = solver.start_transaction_with_guard(Some(not(Var(g))));
    // 先判定仍为未知的内层守卫，外层守卫仍能读取 g 的缩写。
    let inner = solver.start_transaction_with_guard(Some(Distinct(vec![Var(g), Var(q)])));
    let prefix = PathConditions::new(&solver).unwrap();
    let affected = prefix.affected_definitions([x]).unwrap();
    for order in [None, Some(affected.as_ref())] {
        let kept: Vec<_> = [bits64(4, 8), bits64(5, 8)]
            .into_iter()
            .filter(|value| {
                let mut projected = HashMap::from([(x, Some(value.clone()))]);
                !solver.projected_guards_exclude(&prefix, &mut projected, order)
            })
            .collect();
        assert_eq!(kept, [bits64(5, 8)]);
    }
    solver.rollback_transaction(inner);
    solver.rollback_transaction(tx);
}

#[test]
fn budget_review_bound_index_classifies_cyclic_guard_without_cached_shape() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let g = solver.declare_const(Ty::Bool, info);
    let p = solver.declare_const(Ty::Bool, info);
    let other = solver.declare_const(Ty::Bool, info);
    for (sym, expr) in [(g, Or(Box::new(Var(g)), Box::new(Var(p)))), (other, Var(p))] {
        solver.add_event(Event::Smt(Def::Assert(Eq(Box::new(Var(sym)), Box::new(expr))), DefAttrs { attrs: 16 }, info));
    }
    let prefix = PathConditions::new(&solver).unwrap();
    assert!(prefix.index.abbreviation_shape(g, true).is_none());
    let negated = Not(Box::new(Var(g)));
    assert!(matches!(bound_index::classify(&negated, &prefix, false), bound_index::Shape::Check));
    assert_eq!(bound(&negated, &Var(p), &prefix, false, &mut HashMap::new()), None);
}

#[test]
fn budget_review_resolves_pure_alias_cycles() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let a = solver.declare_const(Ty::Bool, info);
    let b = solver.declare_const(Ty::Bool, info);
    for (sym, alias) in [(a, b), (b, a)] {
        solver.add_event(Event::Smt(
            Def::Assert(Eq(Box::new(Var(sym)), Box::new(Var(alias)))),
            DefAttrs { attrs: 32 },
            info,
        ));
    }
    let prefix = PathConditions::new(&solver).unwrap();
    assert_eq!(resolve(&Var(a), &prefix), &Var(a));
    assert_eq!(resolve_guard(&Var(b), &prefix), &Var(b));
}

#[test]
fn budget_review_bound_index_collects_every_deep_conjunction_key() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let words: Vec<_> = (0..4096).map(|_| solver.declare_bitvector(8, info)).collect();
    let mut guard = solver.define_const(equal(words[0], 7), info);
    for &word in &words[1..] {
        guard = solver.define_const(And(Box::new(Var(guard)), Box::new(equal(word, 7))), info);
    }
    let prefix = PathConditions::new(&solver).unwrap();
    let bound_index::Shape::Keys(keys) = bound_index::classify(&Var(guard), &prefix, false) else {
        panic!("合取应收集每个被比项的键");
    };
    assert_eq!(keys.len(), words.len());
    let root = bound_index::Shape::Keys(keys);
    for word in words {
        assert_eq!(root.default_bound(&Var(word), &prefix), None);
    }
}

#[test]
fn budget_cleanup_bound_index_classifies_deep_wide_mask() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let word = solver.declare_bitvector(320, info);
    let other = solver.declare_bitvector(320, info);
    let mask = Bits((0..320).map(|i| (276..=287).contains(&i)).collect());
    let pred = Eq(Box::new(Bvand(Box::new(Var(word)), Box::new(mask))), Box::new(Bits(vec![false; 320])));
    let mut node = solver.define_const(pred.clone(), info);
    for _ in 0..128 {
        node = solver.define_const(And(Box::new(Var(node)), Box::new(Var(node))), info);
    }
    let prefix = PathConditions::new(&solver).unwrap();
    for exp in [pred, Var(node)] {
        let shape = bound_index::classify(&exp, &prefix, false);
        assert_eq!(shape.default_bound(&Extract(287, 276, Box::new(Var(word))), &prefix), None);
        assert_eq!(shape.default_bound(&Extract(287, 276, Box::new(Var(other))), &prefix), Some(None));
    }
}

#[test]
fn slice_queries_reuse_exact_prefix_and_refresh_on_assertion() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    solver.assert(Exp::Or(Box::new(equal(x, 2)), Box::new(equal(x, 1))));
    values(&solver, x, &[2, 1]);
    let (_, sub, _) = projection_counts(|| values(&solver, x, &[2, 1]));
    let tx = solver.start_transaction();
    solver.assert(equal(x, 1));
    values(&solver, x, &[1]);
    solver.rollback_transaction(tx);
    values(&solver, x, &[2, 1]);
    assert_eq!(sub, 0);
}

#[test]
fn slice_queries_joint_combinations_reuse_native_rewrites() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let g = solver.declare_const(Ty::Bool, info);
    for s in [x, y] {
        solver.assert(Exp::Or(Box::new(equal(s, 2)), Box::new(equal(s, 1))));
    }
    for _ in 0..100 {
        let b = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(b));
    }
    let sum = Exp::Bvadd(Box::new(Exp::Var(x)), Box::new(Exp::Var(y)));
    let mut counts = Vec::new();
    for guard in [Exp::Var(g), not(Exp::Var(g)), equal(x, 1)] {
        let tx = solver.start_transaction_with_guard(Some(guard));
        let prefix = PathConditions::new(&solver).unwrap();
        let collect = |v: &mut Vec<_>, mut a: Ast, certified| {
            v.push((a.finite_bits().unwrap(), certified));
            true
        };
        let mut expected = Vec::new();
        solver.reference_combined_values(&prefix, &sum, |a, b| collect(&mut expected, a, b)).unwrap();
        let mut actual = Vec::new();
        AST_SIMPLIFY_CALLS.set(0);
        let (_, sub, _) =
            projection_counts(|| solver.combined_values(&prefix, &sum, |a, b| collect(&mut actual, a, b)).unwrap());
        counts.push((sub, AST_SIMPLIFY_CALLS.get()));
        assert_eq!(actual, expected);
        solver.rollback_transaction(tx);
    }
    eprintln!("联合切片相邻臂的全量代入／化简 {counts:?}");
    // 第一次联合查询也应只代入引用当前锚点的断言：两条上界各有两种局部赋值。
    assert_eq!(counts[0].0, 0, "四组输入对无关断言的代入次数");
    assert_eq!((counts[1].0, counts[1].1), (0, 0), "联合候选的代入与原生化简次数");
}

#[test]
fn slice_queries_append_bounds_in_latest_assertion_order() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    for _ in 0..128 {
        let b = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(b));
    }
    let or = |i, j| Exp::Or(Box::new(equal(x, i)), Box::new(equal(x, j)));
    solver.assert(or(1, 2));
    let bounds = |s: &Solver<B64>| PathConditions::new(s).unwrap().bounds(&Exp::Var(x)).unwrap();
    assert_eq!(bounds(&solver), [bits64(1, 8), bits64(2, 8)]);
    solver.assert(or(2, 1));
    BOUND_NODE_VISITS.set(0);
    assert_eq!(bounds(&solver), [bits64(2, 8), bits64(1, 8)]);
    let visits = BOUND_NODE_VISITS.get();
    eprintln!("追加约束后的上界访问 {visits}");
    assert_eq!(visits, 3, "最后追加有界断言后的访问次数");
}

#[test]
fn slice_queries_bound_guarded_disjunction_short_circuits() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let g = solver.declare_const(Ty::Bool, info);
    let mut body = equal(x, 1);
    for i in 2..60 {
        body = Exp::Or(Box::new(body), Box::new(equal(x, i)));
    }
    let prefix = PathConditions::new(&solver).unwrap();
    let target = Exp::Var(x);
    let or = Exp::Or(Box::new(not(Exp::Var(g))), Box::new(body.clone()));
    let and = Exp::And(Box::new(Exp::Bool(false)), Box::new(body.clone()));
    let ite = Exp::Ite(Box::new(Exp::Var(g)), Box::new(Exp::Var(g)), Box::new(body));
    for (exp, negated, expected_visits) in
        [(or.clone(), false, 3), (not(or), true, 4), (and, false, 2), (ite, false, 2)]
    {
        let expected = reference_bound(&exp, &target, &prefix, negated);
        BOUND_NODE_VISITS.set(0);
        assert_eq!(bound(&exp, &target, &prefix, negated, &mut HashMap::new()), expected);
        let visits = BOUND_NODE_VISITS.get();
        eprintln!("守卫子树访问 {visits}");
        assert_eq!(visits, expected_visits, "守卫子树短路前访问的节点数");
    }
}

#[test]
fn slice_queries_bound_retains_only_stable_assertions_across_guards() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    for _ in 0..100 {
        let b = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(b));
    }
    solver.assert(Exp::Or(Box::new(equal(x, 1)), Box::new(equal(x, 2))));
    let bounds = |s: &Solver<B64>| {
        let prefix = PathConditions::new(s).unwrap();
        let target = Exp::Var(x);
        let expected =
            prefix.assertions().fold(None, |acc, e| intersect(acc, reference_bound(e, &target, &prefix, false)));
        BOUND_NODE_VISITS.set(0);
        let actual = prefix.bounds(&target);
        assert_eq!(actual, expected);
        BOUND_NODE_VISITS.get()
    };
    bounds(&solver);
    let tx = solver.start_transaction_with_guard(Some(equal(x, 2)));
    let visits = bounds(&solver);
    eprintln!("只换守卫后的上界访问 {visits}");
    solver.assert(equal(x, 1));
    bounds(&solver);
    solver.rollback_transaction(tx);
    bounds(&solver);
    let tx = solver.start_transaction_with_guard(Some(equal(x, 1)));
    bounds(&solver);
    solver.rollback_transaction(tx);
    assert_eq!(visits, 1, "跨守卫只保留稳定断言时的节点访问次数");
}

fn reference_bound<B: BV>(exp: &Exp<Sym>, target: &Exp<Sym>, prefix: &PathConditions<'_, B>, negated: bool) -> Bound {
    use Exp::*;
    let visit = |child, negated| reference_bound(child, target, prefix, negated);
    let exp = resolve_guard(exp, prefix);
    match exp {
        Eq(lhs, rhs) | Neq(lhs, rhs) if matches!(exp, Eq(..)) != negated => {
            let (lhs, rhs) = (resolve(lhs, prefix), resolve(rhs, prefix));
            let value = if lhs == target {
                constant(rhs)
            } else if rhs == target {
                constant(lhs)
            } else {
                masked_slice(target, lhs, rhs, prefix).or_else(|| masked_slice(target, rhs, lhs, prefix))
            };
            value.map(|value| vec![value])
        }
        Not(inner) => visit(inner, !negated),
        And(lhs, rhs) | Or(lhs, rhs) => {
            let combine = if matches!(exp, And(..)) != negated { intersect } else { union };
            combine(visit(lhs, negated), visit(rhs, negated))
        }
        Ite(condition, yes, no) => union(
            intersect(visit(condition, false), visit(yes, negated)),
            intersect(visit(condition, true), visit(no, negated)),
        ),
        Bool(value) if *value == negated => Some(Vec::new()),
        _ => None,
    }
}

#[test]
fn slice_queries_mixed_single_and_joint_keep_the_previous_joint_results() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let g = solver.declare_const(Ty::Bool, info);
    for s in [x, y] {
        solver.assert(Exp::Or(Box::new(equal(s, 1)), Box::new(equal(s, 2))));
    }
    for _ in 0..150 {
        let b = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(b));
    }
    let sum = Exp::Bvadd(Box::new(Exp::Var(x)), Box::new(Exp::Var(y)));
    let mut counts = Vec::new();
    for joint in [true, false, false, true] {
        let tx = solver.start_transaction_with_guard(Some(Exp::Var(g)));
        let prefix = PathConditions::new(&solver).unwrap();
        if joint {
            let collect = |v: &mut Vec<_>, mut a: Ast, certified| {
                v.push((a.finite_bits().unwrap(), certified));
                true
            };
            let mut expected = Vec::new();
            solver.reference_combined_values(&prefix, &sum, |a, b| collect(&mut expected, a, b)).unwrap();
            AST_SIMPLIFY_CALLS.set(0);
            let mut actual = Vec::new();
            let (_, sub, _) =
                projection_counts(|| solver.combined_values(&prefix, &sum, |a, b| collect(&mut actual, a, b)).unwrap());
            counts.push((sub, AST_SIMPLIFY_CALLS.get()));
            assert_eq!(actual, expected);
        } else {
            let candidates = vec![bits64(1, 8), bits64(2, 8)];
            let expected = solver.reference_projection(&prefix, x, x, candidates.clone());
            AST_SIMPLIFY_CALLS.set(0);
            let (actual, sub, _) = projection_counts(|| solver.project_finite_values(&prefix, x, x, candidates));
            assert_eq!(actual, expected);
            counts.push((sub, AST_SIMPLIFY_CALLS.get()));
        }
        solver.rollback_transaction(tx);
    }
    eprintln!("交替查询各轮的全量代入／化简 {counts:?}");
    assert_eq!((counts[2].1, counts[3].0, counts[3].1), (0, 0, 0), "单值查询化简次数与联合查询代入及化简次数");
}

#[test]
fn zero_extend_width_under_mask_choices_matches_eager_solver() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let short = solver.declare_const(Ty::Bool, loc);
    let medium = solver.declare_const(Ty::Bool, loc);
    let deep = solver.declare_const(Ty::Bool, loc);
    let width = solver.define_const(
        Ite(
            Box::new(Var(short)),
            Box::new(bits64(27, 8)),
            Box::new(Ite(Box::new(Var(medium)), Box::new(bits64(36, 8)), Box::new(bits64(45, 8)))),
        ),
        loc,
    );
    // 同一模式决定扩展宽度和初始掩码。掩码还受另一选择条件控制。
    let base = solver.define_const(Bvsub(Box::new(Var(width)), Box::new(bits64(9, 8))), loc);
    let mask = solver.define_const(
        Ite(Box::new(Var(deep)), Box::new(Bvsub(Box::new(Var(base)), Box::new(bits64(9, 8)))), Box::new(Var(base))),
        loc,
    );
    let all: Vec<_> = [27, 36, 45].into_iter().map(|n| bits64(n, 8)).collect();
    let unknown_mask = solver.declare_bitvector(8, loc);
    let consumed = [9, 18, 27].map(|n| solver.define_const(equal(mask, n), loc));
    let chosen = Or(Box::new(Var(consumed[0])), Box::new(Or(Box::new(Var(consumed[1])), Box::new(Var(consumed[2])))));
    for guard in [Some(not(chosen)), Some(equal(mask, 27)), Some(equal(unknown_mask, 36)), None] {
        let arm = solver.start_transaction_with_guard(guard.clone());
        let mut actual = all.clone();
        let checks = crate::smt::test_query_count();
        solver.refine_guarded_values(width, &mut actual, |_| false, true);
        assert_eq!(crate::smt::test_query_count(), checks);
        let expected: Vec<_> = all
            .iter()
            .filter(|v| solver.check_sat_with(&Eq(Box::new(Var(width)), Box::new((*v).clone())), loc).is_sat().unwrap())
            .cloned()
            .collect();
        assert_eq!(actual, expected, "掩码选择守卫 {guard:?}");
        solver.rollback_transaction(arm);
    }
}

#[test]
fn joint_rejects_inconsistent_derived_guards_before_rewriting_path() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut s = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = s.declare_bitvector(8, info);
    s.assert(Or(Box::new(equal(x, 1)), Box::new(equal(x, 2))));
    let odd =
        s.define_const(Eq(Box::new(Bvand(Box::new(Var(x)), Box::new(bits64(1, 8)))), Box::new(bits64(1, 8))), info);
    let chosen = Ite(Box::new(Var(odd)), Box::new(bits64(1, 8)), Box::new(bits64(2, 8)));
    for _ in 0..16 {
        let flag = s.declare_const(Ty::Bool, info);
        s.assert(Or(Box::new(Var(flag)), Box::new(Eq(Box::new(Var(x)), Box::new(chosen.clone())))));
    }
    let sum = Bvadd(Box::new(Var(x)), Box::new(chosen));
    let prefix = PathConditions::new(&s).unwrap();
    let mut old = Vec::new();
    let mut new = Vec::new();
    s.reference_combined_values(&prefix, &sum, |mut value, cert| {
        old.push((value.finite_bits().unwrap(), cert));
        true
    })
    .unwrap();
    let (_, subs, _) = projection_counts(|| {
        s.combined_values(&prefix, &sum, |mut value, cert| {
            new.push((value.finite_bits().unwrap(), cert));
            true
        })
        .unwrap()
    });
    eprintln!("派生守卫四组赋值的代入次数 {subs}");
    assert_eq!(new, old);
    assert_eq!(new.len(), 2);
    assert_eq!(subs, 0, "跳过冲突绑定后的断言代入次数");
}

#[test]
fn joint_prunes_definitions_and_assertions_for_each_assignment() {
    use super::arithmetic::{JOINT_RESIDUALS, JOINT_SOURCE_VISITS};
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let branch = solver.declare_const(Ty::Bool, loc);
    let other = solver.declare_bitvector(8, loc);
    let unknown = solver.declare_bitvector(8, loc);
    solver.assert(Or(Box::new(equal(x, 1)), Box::new(equal(x, 2))));
    solver.assert(Or(Box::new(equal(other, 9)), Box::new(equal(other, 10))));
    let offset = |sym| Bvadd(Box::new(Var(sym)), Box::new(bits64(1, 8)));
    let mut tail = unknown;
    for n in 1..=48 {
        tail = solver.define_bitvector(offset(tail), loc);
        solver.assert(Or(Box::new(equal(x, 0)), Box::new(not(equal(tail, n)))));
        solver.assert(not(equal(tail, n + 64)));
    }
    let related = solver.define_bitvector(offset(x), loc);
    let abbreviated = solver.abbreviate_value(related, loc).unwrap();
    solver.assert(not(equal(abbreviated, 3)));
    let expr = Ite(Box::new(Var(branch)), Box::new(Var(x)), Box::new(Var(other)));
    let outcomes = |reference| {
        let prefix = PathConditions::new(&solver).unwrap();
        JOINT_RESIDUALS.set(Some(Vec::new()));
        let mut result = Vec::new();
        let collect = |mut value: Ast, certified| {
            result.push((value.finite_bits().unwrap(), certified));
            true
        };
        if reference {
            solver.reference_combined_values(&prefix, &expr, collect).unwrap();
        } else {
            solver.combined_values(&prefix, &expr, collect).unwrap();
        }
        (result, JOINT_RESIDUALS.take().unwrap())
    };
    let expected = outcomes(true);
    assert!(expected.0.contains(&(bits64(9, 8), false)), "未赋值的一臂仍有普通断言残余");
    assert!(!expected.0.iter().any(|(value, _)| *value == bits64(2, 8)), "相关缩写必须排除候选");
    PROJECT_DEFINITION_VISITS.set(0);
    JOINT_SOURCE_VISITS.set(0);
    assert_eq!(outcomes(false), expected);
    let counts = (PROJECT_DEFINITION_VISITS.get(), JOINT_SOURCE_VISITS.get());
    eprintln!("联合投影访问定义及代入普通断言 {counts:?}");
    assert!(solver.finite_domain_predicate_impossible(&Eq(Box::new(expr), Box::new(bits64(2, 8)))));
    assert_eq!((counts.0, counts.1), (4, 51), "赋值后相关定义和断言的处理次数");
}

#[test]
fn joint_rebuilds_only_expressions_with_replacements() {
    use super::arithmetic::{JOINT_RESIDUALS, JOINT_SOURCE_REBUILDS, JOINT_SOURCE_VISITS};
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let y = solver.declare_bitvector(8, loc);
    solver.assert(Or(Box::new(equal(x, 1)), Box::new(equal(x, 2))));
    let sum = solver.define_bitvector(Bvadd(Box::new(Var(x)), Box::new(Var(y))), loc);
    let mut tail = sum;
    for _ in 0..32 {
        tail = solver.define_bitvector(Bvadd(Box::new(Var(tail)), Box::new(bits64(1, 8))), loc);
    }
    // 原表达式含候选 x，但 y 未赋值，所以尾部及断言没有可替换的直接输入。
    let abbreviation = solver.abbreviate_value(tail, loc).unwrap();
    solver.assert(not(equal(abbreviation, 7)));

    let prefix = PathConditions::new(&solver).unwrap();
    JOINT_RESIDUALS.set(Some(Vec::new()));
    let mut reference = Vec::new();
    solver
        .reference_combined_values(&prefix, &Var(x), |mut value, exact| {
            reference.push((value.finite_bits().unwrap(), exact));
            true
        })
        .unwrap();
    let residuals = JOINT_RESIDUALS.replace(Some(Vec::new())).unwrap();
    PROJECT_DEFINITION_REBUILDS.set(0);
    JOINT_SOURCE_REBUILDS.set(0);
    JOINT_SOURCE_VISITS.set(0);
    let mut actual = Vec::new();
    solver
        .combined_values(&prefix, &Var(x), |mut value, exact| {
            actual.push((value.finite_bits().unwrap(), exact));
            true
        })
        .unwrap();
    assert_eq!(actual, reference);
    assert_eq!(JOINT_RESIDUALS.take().unwrap(), residuals);
    let counts = (PROJECT_DEFINITION_REBUILDS.get(), JOINT_SOURCE_REBUILDS.get(), JOINT_SOURCE_VISITS.get());
    eprintln!("联合投影重建定义、重建及尝试代入普通断言 {counts:?}");
    assert_eq!(counts, (2, 0, 4));
}

#[test]
fn joint_projection_preserves_candidate_order_and_residuals_after_source_rebuild() {
    use super::arithmetic::{JOINT_RESIDUALS, JOINT_SOURCE_REBUILDS};
    use crate::executor::program_control::CheckScope;
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    solver.assert(Or(Box::new(equal(x, 1)), Box::new(equal(x, 2))));
    let sum = solver.define_bitvector(Bvadd(Box::new(Var(x)), Box::new(bits64(1, 8))), loc);
    let abbreviation = solver.abbreviate_value(sum, loc).unwrap();
    solver.assert(not(equal(abbreviation, 7)));

    let _scope = CheckScope::enter(true);
    let prefix = PathConditions::new(&solver).unwrap();
    JOINT_RESIDUALS.set(Some(Vec::new()));
    JOINT_SOURCE_REBUILDS.set(0);
    let mut actual = Vec::new();
    assert_eq!(
        solver.combined_values(&prefix, &Var(x), |mut value, exact| {
            actual.push((value.finite_bits().unwrap(), exact));
            true
        }),
        Some(())
    );
    assert_eq!(actual, [(bits64(1, 8), true), (bits64(2, 8), true)]);
    assert_eq!(JOINT_RESIDUALS.take().unwrap(), ["true", "true"]);
    assert_eq!(JOINT_SOURCE_REBUILDS.get(), 4, "每个候选重建缩写约束及其引用断言");
}

#[test]
fn joint_projection_stops_during_second_assertion_input() {
    use super::arithmetic::{JOINT_SOURCE_REBUILDS, JOINT_SOURCE_VISITS};
    use crate::executor::program_control::{interrupted, stop_after_checks};
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let y = solver.declare_bitvector(8, loc);
    solver.assert(Or(Box::new(equal(x, 1)), Box::new(equal(x, 2))));
    let sum = solver.define_bitvector(Bvadd(Box::new(Var(x)), Box::new(Var(y))), loc);
    // 已赋值的 x 令 changed 为真。取消发生于随后展开的 sum 仍在求值时。
    solver.assert(Or(Box::new(equal(x, 0)), Box::new(equal(sum, 7))));
    let prefix = PathConditions::new(&solver).unwrap();
    let mut values = Vec::new();
    let mut collect = |mut value: Ast, _| {
        values.push(value.finite_bits().unwrap());
        true
    };
    JOINT_SOURCE_VISITS.set(0);
    PROJECT_DEFINITION_VISITS.set(0);
    PROJECT_DEFINITION_REBUILDS.set(0);
    JOINT_SOURCE_REBUILDS.set(0);
    let stopped = stop_after_checks(100, || {
        let result = solver.combined_values(&prefix, &Var(x), &mut collect);
        (result, interrupted())
    });
    assert_eq!(stopped, (None, true));
    assert_eq!(
        (
            JOINT_SOURCE_VISITS.get(),
            PROJECT_DEFINITION_VISITS.get(),
            PROJECT_DEFINITION_REBUILDS.get(),
            JOINT_SOURCE_REBUILDS.get(),
        ),
        (1, 1, 0, 0)
    );
    assert!(values.is_empty());
    assert_eq!(
        solver.combined_values(&prefix, &Var(x), |mut value, _| {
            values.push(value.finite_bits().unwrap());
            true
        }),
        Some(())
    );
    assert_eq!(values, [bits64(1, 8), bits64(2, 8)]);
}

#[test]
fn joint_definition_dependencies_follow_rollback() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    let y = solver.declare_bitvector(8, loc);
    solver.assert(Or(Box::new(equal(x, 1)), Box::new(equal(x, 2))));
    let reused = solver.fresh();
    for (input, rejected) in [(y, false), (x, true), (y, false)] {
        let tx = solver.start_transaction();
        solver.add(Def::DefineConst(reused, Bvadd(Box::new(Var(input)), Box::new(bits64(1, 8)))));
        let abbreviation = solver.abbreviate_value(reused, loc).unwrap();
        solver.assert(not(equal(abbreviation, 3)));
        let prefix = PathConditions::new(&solver).unwrap();
        let dependencies = prefix.affected_definitions([x]).unwrap();
        assert_eq!(dependencies.contains(&abbreviation), rejected);
        let mut values = Vec::new();
        solver
            .combined_values(&prefix, &Var(x), |mut value, _| {
                values.push(value.finite_bits().unwrap());
                true
            })
            .unwrap();
        assert_eq!(values.contains(&bits64(2, 8)), !rejected);
        solver.rollback_transaction(tx);
    }
}

#[test]
fn joint_nested_anchors_match_reference_across_partial_assignments() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut s = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let inner = s.declare_const(Ty::Bool, info);
    let fun = s.fresh();
    s.add(Def::DeclareFun(fun, vec![Ty::Bool], Ty::Bool));
    let outer = App(fun, vec![Var(inner)]);
    s.assert(outer.clone());
    s.assert(not(App(fun, vec![Bool(false)])));
    let choose = |g, a, b| Ite(Box::new(g), Box::new(a), Box::new(b));
    // 内层锚点既在外层锚点里面，也能在外层未赋值时单独被选择。
    let branch = s.declare_const(Ty::Bool, info);
    let mut size =
        choose(Var(branch), choose(outer, bits64(1, 8), bits64(5, 8)), choose(Var(inner), bits64(2, 8), bits64(3, 8)));

    // 独立守卫的数量超过摘要位数，碰撞只能增加工作，不能漏掉代入。
    for _ in 0..129 {
        let guard = s.declare_const(Ty::Bool, info);
        size = choose(Var(guard), bits64(4, 8), size);
    }
    let prefix = PathConditions::new(&s).unwrap();
    let collect = |out: &mut Vec<_>, mut value: Ast, certified| {
        out.push((value.finite_bits().unwrap(), certified));
        true
    };
    let mut old = Vec::new();
    s.reference_combined_values(&prefix, &size, |v, c| collect(&mut old, v, c)).unwrap();
    assert!(old.iter().any(|(v, _)| *v == bits64(2, 8)));
    assert!(!old.iter().any(|(v, _)| *v == bits64(3, 8)));

    let mut new = Vec::new();
    s.combined_values(&prefix, &size, |v, c| collect(&mut new, v, c)).unwrap();
    assert_eq!(new, old);
}

fn resolver_test(name: &str) -> bool {
    resolver_test_options(name, crate::config::RegionOptions::default())
}

fn resolver_test_options(name: &str, options: crate::config::RegionOptions) -> bool {
    let full = format!("smt::finite_domain::tests::{name}");
    if !std::env::args().any(|arg| arg == "--exact") || !std::env::args().any(|arg| arg == full) {
        let result = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &full, "--nocapture"])
            .output()
            .unwrap();
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        return false;
    }
    options.configure();
    true
}

fn guarded_width(solver: &mut Solver<B64>, ty_width: u32, yes: u64, no: u64) -> (Sym, Sym) {
    let site = SourceLoc::unknown();
    let level = solver.declare_const(Ty::Bool, site);
    let input = solver.define_const(
        Exp::Ite(Box::new(Exp::Var(level)), Box::new(bits64(yes, ty_width)), Box::new(bits64(no, ty_width))),
        site,
    );
    let width = solver.define_const(Exp::Bvmul(Box::new(Exp::Var(input)), Box::new(bits64(3, ty_width))), site);
    (level, width)
}

#[test]
fn scalar_unique_width_skips_equal_output_combinations() {
    if !resolver_test("scalar_unique_width_skips_equal_output_combinations") {
        return;
    }
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    for no_smt in [false, true] {
        for deferred in [false, true] {
            for (exclude_other, empty) in [(true, true), (true, false), (false, false)] {
                let run = |enumerate| {
                    let mut config = Config::new();
                    config.solver_options.no_smt = no_smt;
                    let context = Context::new(config);
                    let mut solver = Solver::<B64>::new(&context);
                    let site = SourceLoc::unknown();
                    let lhs = solver.declare_bitvector(32, site);
                    let rhs = solver.declare_bitvector(32, site);
                    let literal = |value| bits64(value, 32);
                    let eq = |sym, value| Eq(Box::new(Var(sym)), Box::new(literal(value)));
                    for (sym, values) in [(lhs, [1, 2, 4, 8]), (rhs, [16, 32, 64, 8])] {
                        solver.assert(
                            values
                                .into_iter()
                                .map(|value| eq(sym, value))
                                .reduce(|a, b| Or(Box::new(a), Box::new(b)))
                                .unwrap(),
                        );
                    }
                    let width = solver.define_bitvector(
                        Bvadd(Box::new(literal(6)), Box::new(Bvand(Box::new(Var(lhs)), Box::new(Var(rhs))))),
                        site,
                    );
                    // 任一输入组合都能与这个未解释谓词同真。全量枚举仍会为每组输入化简它。
                    let predicate = solver.fresh();
                    solver.add(Def::DeclareFun(predicate, vec![Ty::BitVec(32), Ty::BitVec(32)], Ty::Bool));
                    solver.assert(App(predicate, vec![Var(lhs), Var(rhs)]));
                    if exclude_other {
                        solver.assert(not(And(Box::new(eq(lhs, 8)), Box::new(eq(rhs, 8)))));
                    }
                    if empty {
                        solver.assert(Eq(
                            Box::new(Bvadd(Box::new(Var(lhs)), Box::new(Var(rhs)))),
                            Box::new(literal(255)),
                        ));
                    }
                    let check = |solver: &mut Solver<B64>| {
                        STRUCTURAL_BOOLS.set(0);
                        AST_SIMPLIFY_CALLS.set(0);
                        NARROW_CALLS.set(0);
                        if enumerate {
                            assert_eq!(solver.resolve_scalar(width, site), FiniteDomain::Bounded(vec![literal(6)]));
                        } else {
                            let value = crate::primop::proven_symbolic_i128(width, solver, site).unwrap();
                            let expected = (exclude_other && (!empty || (deferred && !no_smt))).then_some(6);
                            assert_eq!(value, expected, "no_smt={no_smt}, deferred={deferred}, empty={empty}");
                            if empty && deferred && !no_smt {
                                let control = solver.define_const(Bool(true), site);
                                let result =
                                    solver.with_region_resume_queries(|s| s.check_region_exit(site, false, control));
                                assert_eq!(result, Some(SmtResult::Unsat));
                            }
                        }
                        (NARROW_CALLS.get(), STRUCTURAL_BOOLS.get(), AST_SIMPLIFY_CALLS.get())
                    };
                    if deferred {
                        solver.with_deferred_region_queries(check)
                    } else {
                        check(&mut solver)
                    }
                };
                let counts = run(false);
                if exclude_other && !empty && deferred && !no_smt {
                    // 完整枚举按阶段收窄就绪断言。单值证明仍跳过同输出的组合。
                    // 分别固定断言收窄、独立标量入口和原生化简次数。
                    assert_eq!(run(true), (64, 34, 53));
                    assert_eq!(counts, (0, 4, 23));
                }
            }
        }
    }
}

#[test]
fn scalar_unique_width_arm_rollback_keeps_both_values() {
    if !resolver_test("scalar_unique_width_arm_rollback_keeps_both_values") {
        return;
    }
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let first = solver.declare_const(Ty::Bool, loc);
    let second = solver.declare_const(Ty::Bool, loc);
    let choose = |guard, yes, no| Ite(Box::new(Var(guard)), Box::new(yes), Box::new(no));
    // 算术值臂使直接候选投影无法给出上界，实际消费方须走联合求值。
    let twice = |value| Bvadd(Box::new(bits64(value, 8)), Box::new(bits64(value, 8)));
    let selected = bits64(6, 8);
    let width = solver.define_bitvector(choose(first, twice(3), choose(second, twice(3), twice(7))), loc);
    solver.with_deferred_region_queries(|s| {
        let arm = s.start_transaction_with_guard(Some(Or(Box::new(Var(first)), Box::new(Var(second)))));
        let prefix = PathConditions::new(s).unwrap();
        // 先只求上界，预热构图会读取的守卫。随后让两个输出都进入候选，验证反证的化简次数。
        assert_eq!(
            s.combined_unique_scalar(&prefix, width, |value| value == &selected),
            Some(FiniteDomain::Bounded(vec![selected.clone()]))
        );
        AST_SIMPLIFY_CALLS.set(0);
        assert_eq!(s.combined_unique_scalar(&prefix, width, |_| true), Some(FiniteDomain::Bounded(vec![selected])));
        assert_eq!(AST_SIMPLIFY_CALLS.get(), 0, "同值组合无需原生化简");
        arithmetic::JOINT_CANDIDATE_VISITS.set(0);
        assert_eq!(crate::primop::proven_symbolic_i128(width, s, loc).unwrap(), Some(6));
        assert_eq!(arithmetic::JOINT_CANDIDATE_VISITS.get(), 1);
        // 同一前缀内，载荷和包含它的复合值可以分别读取相同长度。
        assert_eq!(crate::primop::proven_symbolic_i128(width, s, loc).unwrap(), Some(6));
        assert_eq!(arithmetic::JOINT_CANDIDATE_VISITS.get(), 1, "同一长度只反证一次");
        assert_eq!(s.resolve_scalar(width, loc), FiniteDomain::Known(vec![bits64(6, 8)]));
        s.rollback_transaction(arm);
        assert_eq!(s.resolve_scalar(width, loc), FiniteDomain::Known(vec![bits64(6, 8), bits64(14, 8)]));
    });
    for value in [6, 14] {
        assert_eq!(solver.check_sat_with(&equal(width, value), loc), SmtResult::Sat);
    }
}

#[test]
fn scalar_unique_width_can_reject_the_most_frequent_output() {
    if !resolver_test("scalar_unique_width_can_reject_the_most_frequent_output") {
        return;
    }
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let first = solver.declare_const(Ty::Bool, loc);
    let second = solver.declare_const(Ty::Bool, loc);
    let choose = |guard, yes, no| Ite(Box::new(Var(guard)), Box::new(yes), Box::new(no));
    let twice = |value| Bvadd(Box::new(bits64(value, 8)), Box::new(bits64(value, 8)));
    let width = solver.define_bitvector(choose(first, twice(3), choose(second, twice(3), twice(7))), loc);
    solver.with_deferred_region_queries(|s| {
        let arm = s.start_transaction_with_guard(Some(not(Or(Box::new(Var(first)), Box::new(Var(second))))));
        let prefix = PathConditions::new(s).unwrap();
        arithmetic::JOINT_CANDIDATE_VISITS.set(0);
        assert_eq!(
            s.combined_unique_scalar(&prefix, width, |_| true),
            Some(FiniteDomain::Bounded(vec![bits64(14, 8)]))
        );
        assert_eq!(arithmetic::JOINT_CANDIDATE_VISITS.get(), 3, "每个输入组合至多投影一次");
        s.rollback_transaction(arm);
        let prefix = PathConditions::new(s).unwrap();
        assert_eq!(s.combined_unique_scalar(&prefix, width, |_| true), None, "两个输出均可达时不得给出单值");
        assert_eq!(s.resolve_scalar(width, loc), FiniteDomain::Known(vec![bits64(6, 8), bits64(14, 8)]));
    });
}

#[test]
fn scalar_width_enumeration_keeps_refuted_combinations_out() {
    if !resolver_test("scalar_width_enumeration_keeps_refuted_combinations_out") {
        return;
    }
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let first = solver.declare_const(Ty::Bool, loc);
    let second = solver.declare_const(Ty::Bool, loc);
    let third = solver.declare_const(Ty::Bool, loc);
    let choose = |guard, yes, no| Ite(Box::new(Var(guard)), Box::new(yes), Box::new(no));
    let twice = |value| Bvadd(Box::new(bits64(value, 8)), Box::new(bits64(value, 8)));
    let width = solver
        .define_bitvector(choose(first, twice(3), choose(second, twice(4), choose(third, twice(5), twice(7)))), loc);
    solver.with_deferred_region_queries(|s| {
        let arm = s.start_transaction_with_guard(Some(Or(
            Box::new(Var(first)),
            Box::new(not(Or(Box::new(Var(second)), Box::new(Var(third))))),
        )));
        let prefix = PathConditions::new(s).unwrap();
        arithmetic::JOINT_CANDIDATE_VISITS.set(0);
        let domain = s.finite_domain_for(&prefix, width, Some(&(i128::MIN..=i128::MAX)));
        let visits = arithmetic::JOINT_CANDIDATE_VISITS.get();
        assert_eq!(domain, FiniteDomain::Known(vec![bits64(6, 8), bits64(14, 8)]));
        assert_eq!(visits, 6, "四组反证后，完整枚举只需重新验证未排除的两组");
        s.rollback_transaction(arm);
        assert_eq!(
            s.resolve_scalar(width, loc),
            FiniteDomain::Known(vec![bits64(6, 8), bits64(8, 8), bits64(10, 8), bits64(14, 8)])
        );
    });
}

#[test]
fn scalar_unique_width_stops_before_building_the_graph() {
    if !resolver_test("scalar_unique_width_stops_before_building_the_graph") {
        return;
    }
    use super::arithmetic::GUARD_DECLARATION_VISITS;
    use crate::executor::program_control::{interrupted, CheckScope, ProgramControl};

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let (_, width) = guarded_width(&mut solver, 8, 2, 4);
    let prefix = PathConditions::new(&solver).unwrap();
    let _control = ProgramControl::install();
    let _checks = CheckScope::enter(true);
    assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
    GUARD_DECLARATION_VISITS.set(0);
    assert_eq!(solver.combined_unique_scalar(&prefix, width, |_| true), None);
    assert!(interrupted());
    assert_eq!(GUARD_DECLARATION_VISITS.get(), 0, "收到停止请求后不再构图");
}

#[test]
fn scalar_exclusions_follow_assertions_guards_and_checkpoints() {
    if !resolver_test("scalar_exclusions_follow_assertions_guards_and_checkpoints") {
        return;
    }
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let site = SourceLoc::unknown();
    let input = solver.declare_bitvector(8, site);
    let width = solver.define_const(ZeroExtend(120, Box::new(Var(input))), site);
    let flag = solver.declare_const(Ty::Bool, site);
    let literal = |v| bits64(v, 128);
    let exclude = |v| Neq(Box::new(Var(width)), Box::new(literal(v)));
    let reversed = |v| not(Eq(Box::new(literal(v)), Box::new(Var(width))));
    let all = [4, 16, 8, 2, 1].map(literal).to_vec();
    solver.assert(exclude(4));
    solver.assert(Or(Box::new(Var(flag)), Box::new(exclude(2))));
    let point = checkpoint(&mut solver);
    for s in [&mut solver, &mut Solver::<B64>::from_checkpoint(&ctx, point)] {
        s.with_deferred_region_queries(|s| {
            let check = |s: &mut Solver<B64>, expected: &[u64]| {
                s.set_operand_bound(width, site, all.clone());
                let domain = FiniteDomain::Bounded(expected.iter().copied().map(literal).collect());
                assert_eq!(s.resolve_scalar(width, site), domain);
                assert_eq!(s.resolve_unique_scalar(width, site, true), domain);
            };
            let root = s.start_transaction();
            check(s, &[16, 8, 2, 1]);
            let outer = s.start_transaction_with_guard(Some(reversed(16)));
            check(s, &[8, 2, 1]);
            let inner = s.start_transaction_with_guard(Some(And(Box::new(exclude(16)), Box::new(reversed(8)))));
            s.assert(exclude(4));
            s.assert(Neq(Box::new(literal(2)), Box::new(Var(width))));
            check(s, &[1]);
            // 冻结活动事务后，守卫作为普通前提重放。回到父前缀时不得残留子臂排除。
            let mut replay = ArmReplay::new(&ctx);
            let (child, _) = replay.restore(s.checkpoint_snapshot());
            child.with_deferred_region_queries(|child| {
                let tx = child.start_transaction();
                check(child, &[1]);
                child.rollback_transaction(tx);
            });
            replay.finish();
            s.assert(exclude(1));
            check(s, &[]);
            s.rollback_transaction(inner);
            check(s, &[8, 2, 1]);
            let (parent, _) = replay.restore(s.checkpoint_snapshot());
            parent.with_deferred_region_queries(|parent| {
                let tx = parent.start_transaction();
                check(parent, &[8, 2, 1]);
                parent.rollback_transaction(tx);
            });
            replay.finish();
            s.rollback_transaction(outer);
            check(s, &[16, 8, 2, 1]);
            s.start_transaction_with_guard(Some(Var(flag)));
            s.assert(exclude(8));
            check(s, &[16, 2, 1]);
            s.commit_transaction();
            check(s, &[16, 8, 2, 1]);
            let rebound = s.start_transaction();
            s.add(Def::DefineConst(width, literal(4)));
            assert_eq!(s.resolve_scalar(width, site), FiniteDomain::Unknown);
            s.rollback_transaction(rebound);
            check(s, &[16, 8, 2, 1]);
            s.rollback_transaction(root);
        });
    }
}

#[test]
fn scalar_exclusions_filter_cached_domains_without_promoting_bounds() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let site = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, site);
    solver.assert(not(equal(x, 3)));
    let prefix = PathConditions::new(&solver).unwrap();
    for domain in [FiniteDomain::Known, FiniteDomain::Bounded] {
        prefix.index.domains.borrow_mut().insert(solver.domain_key(x), domain(vec![bits64(3, 8), bits64(0, 8)]));
        assert_eq!(solver.resolve_scalar(x, site), domain(vec![bits64(0, 8)]));
    }
    solver.assert(equal(x, 3));
    assert_eq!(solver.resolve_scalar(x, site), FiniteDomain::Bounded(vec![]));
    assert_eq!(crate::primop::proven_symbolic_i128(x, &mut solver, site).unwrap(), None);
}

#[test]
fn scalar_resolver_arm_scope() {
    if !resolver_test("scalar_resolver_arm_scope") {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let (level, width) = guarded_width(&mut solver, 8, 3, 253);
    let nested = solver.declare_const(Ty::Bool, loc);
    solver.with_deferred_region_queries(|s| {
        let parent = s.start_transaction();
        let valid = s.start_transaction_with_guard(Some(Exp::Var(level)));
        s.set_operand_bound(width, loc, vec![bits64(9, 8)]);
        let inner = s.start_transaction_with_guard(Some(Exp::Var(nested)));
        assert_eq!(s.operand_bound(width), Some(FiniteDomain::Bounded(vec![bits64(9, 8)])));
        s.rollback_transaction(inner);
        s.rollback_transaction(valid);
        assert!(s.operand_bound(width).is_none());
        s.start_transaction_with_guard(Some(not(Exp::Var(level))));
        s.commit_dead_transaction();
        assert!(s.check_candidate_sat_with(&equal(width, 247), loc).is_some_and(|r| r != SmtResult::Sat));
        s.rollback_transaction(parent);
    });
    assert!(solver.check_sat_with(&equal(width, 247), loc).is_sat().unwrap());
}

#[test]
fn scalar_resolver_keeps_translated_assertions_on_guard_switch() {
    if !resolver_test("scalar_resolver_keeps_translated_assertions_on_guard_switch") {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut s = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = s.declare_bitvector(8, loc);
    let flag = s.declare_const(Ty::Bool, loc);
    s.assert(Exp::Or(Box::new(equal(x, 1)), Box::new(equal(x, 2))));
    values(&s, x, &[1, 2]);
    let parent = s.start_transaction();
    for g in [Exp::Var(flag), not(Exp::Var(flag))] {
        let child = s.start_transaction_with_guard(Some(g));
        PROJECT_TRANSLATIONS.set(0);
        values(&s, x, &[1, 2]);
        assert_eq!(PROJECT_TRANSLATIONS.get(), 1, "子臂只翻译新守卫");
        s.rollback_transaction(child);
    }
    s.rollback_transaction(parent);
}

#[test]
fn scalar_resolver_consumers_share_guarded_length() {
    if !resolver_test("scalar_resolver_consumers_share_guarded_length") {
        return;
    }
    use crate::ir::Val;
    use crate::primop::{binary_primops, unary_primops};
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut s = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let (level, width) = guarded_width(&mut s, 128, 3, 1);
    let other = s.declare_const(Ty::Bool, loc);
    let unary = unary_primops();
    let binary = binary_primops();
    s.assert(Var(level));
    // 移位原语允许保留符号量，用模型核对结果与具体移位完全一致。
    for op in ["shiftl", "shiftr", "arith_shiftr"] {
        let bits = Val::Bits(B64::ones(12));
        let result = binary[op](bits.clone(), Val::Symbolic(width), &mut s, loc).unwrap();
        let expected = binary[op](bits, Val::I128(9), &mut s, loc).unwrap();
        let unequal = Neq(
            Box::new(crate::primop_util::smt_value(&result, loc).unwrap()),
            Box::new(crate::primop_util::smt_value(&expected, loc).unwrap()),
        );
        assert!(s.check_sat_with(&unequal, loc).is_unsat().unwrap(), "{op}");
    }
    s.with_deferred_region_queries(|s| {
        let child = s.start_transaction_with_guard(Some(Var(other)));
        for name in [
            "zeros",
            "ones",
            "undefined_bitvector",
            "zero_extend",
            "sign_extend",
            "replicate_bits",
            "sail_truncate",
            "sail_truncateLSB",
            "pow_int",
            "string_take",
            "string_drop",
            "vector_access",
            "vector_init",
            "undefined_vector",
            "subrange_internal",
            "%i->%i64",
        ] {
            PROJECT_TRANSLATIONS.set(0);
            let mut call = |arg| match name {
                "zeros" | "ones" | "undefined_bitvector" => unary[name](arg, s, loc),
                "string_take" | "string_drop" => binary[name](Val::String("abcdefghijk".into()), arg, s, loc),
                "vector_init" | "undefined_vector" => binary[name](arg, Val::Unit, s, loc),
                "subrange_internal" => {
                    crate::primop::subrange_internal(Val::Bits(B64::ones(12)), arg, Val::I128(2), s, loc)
                }
                "%i->%i64" => unary[name](arg, s, loc),
                "vector_access" => {
                    binary[name](Val::Vector((0..12).map(|i| Val::String(i.to_string())).collect()), arg, s, loc)
                }
                "pow_int" => binary[name](Val::I128(2), arg, s, loc),
                "sail_truncate" | "sail_truncateLSB" => binary[name](Val::Bits(B64::ones(12)), arg, s, loc),
                _ => binary[name](Val::Bits(B64::ones(3)), arg, s, loc),
            };
            let actual = call(Val::Symbolic(width)).unwrap();
            let expected = call(Val::I128(9)).unwrap();
            if let Val::Bits(expected_bits) = expected {
                assert_eq!(PROJECT_TRANSLATIONS.get(), 0, "{name} 的长度已由本臂唯一确定");
                s.assert_test_bitvector(&actual, expected_bits);
                continue;
            }
            if name == "undefined_bitvector" {
                assert_eq!(crate::primop_util::length_bits(&actual, s, loc).unwrap(), 9);
            } else if let Val::Symbolic(sym) = actual {
                let result = crate::primop::proven_symbolic_i128(sym, s, loc).unwrap().unwrap();
                assert_eq!(expected, Val::I64(result.try_into().unwrap()), "{name}");
            } else {
                assert_eq!(actual, expected, "{name}");
            }
            assert_eq!(PROJECT_TRANSLATIONS.get(), 0, "{name} 的长度已由本臂唯一确定");
        }
        s.rollback_transaction(child);
    });
}

#[test]
fn scalar_resolver_matches_eager_values_and_reachability() {
    if !resolver_test("scalar_resolver_matches_eager_values_and_reachability") {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let site = SourceLoc::unknown();
    let (level, width) = guarded_width(&mut solver, 8, 3, 253);
    for guard in [None, Some(true), Some(false)] {
        let point = solver.start_transaction();
        if let Some(positive) = guard {
            solver.assert(if positive { Exp::Var(level) } else { not(Exp::Var(level)) });
        }
        let values = |domain| match domain {
            FiniteDomain::Known(values) | FiniteDomain::Bounded(values) => values,
            FiniteDomain::Unknown => panic!("有限夹具必须能得到候选"),
        };
        let baseline = values(solver.finite_domain(width));
        let actual = values(solver.resolve_scalar(width, site));
        assert!(actual.iter().all(|v| baseline.contains(v)));
        for n in [0, 9, 247] {
            let reachable = solver.check_sat_with(&equal(width, n), site).is_sat().unwrap();
            assert_eq!(actual.contains(&bits64(n, 8)), reachable);
        }
        solver.rollback_transaction(point);
    }
}

#[test]
fn scalar_resolver_range_obligation_checks_original_read_domain() {
    if !resolver_test("scalar_resolver_range_obligation_checks_original_read_domain") {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let site = SourceLoc::unknown();
    for reachable_bad in [true, false] {
        let mut s = Solver::<B64>::new(&ctx);
        let input = s.declare_bitvector(64, site);
        let level = s.declare_const(Ty::Bool, site);
        let len =
            s.define_const(Exp::Ite(Box::new(Exp::Var(level)), Box::new(bits64(4, 64)), Box::new(bits64(0, 64))), site);
        // 一个独立的非字面量断言使无见证的候选保持 Bounded。
        s.assert(Exp::Bvult(Box::new(Exp::Var(input)), Box::new(bits64(7, 64))));
        let root = s.start_transaction();
        s.with_deferred_region_queries(|s| {
            if !reachable_bad {
                s.assert(Exp::Var(level));
            }
            let choice = s
                .resolve_scalar_choice(
                    len,
                    Some(OperandBounds::RequireWithin(1..=i128::from(u32::MAX / 8))),
                    true,
                    site,
                )
                .unwrap();
            assert_eq!(choice.values, vec![bits64(4, 64)]);
            if reachable_bad {
                assert_eq!(s.check_deferred_assertions(site), Some(SmtResult::Sat));
            } else {
                assert!(matches!(s.check_deferred_assertions(site), None | Some(SmtResult::Unsat)));
            }
        });
        s.rollback_transaction(root);
        assert!(s.check_sat_with(&not(Exp::Var(level)), site).is_sat().unwrap());
    }
}

#[test]
fn scalar_resolver_read_checks_all_shift_widths() {
    if !resolver_test("scalar_resolver_read_checks_all_shift_widths") {
        return;
    }
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let site = SourceLoc::unknown();
    // 64 位左移的上界包含零与全部二次幂。地址读长只允许前 29 个二次幂。
    let domain: Vec<_> = std::iter::once(bits64(0, 64)).chain((0..64).map(|n| bits64(1 << n, 64))).collect();
    let valid: Vec<_> = (0..29).map(|n| bits64(1 << n, 64)).collect();
    assert_eq!(domain.len() - valid.len(), 36);
    for guarded in [false, true] {
        let mut s = Solver::<B64>::new(&ctx);
        let shift = s.declare_bitvector(64, site);
        let width = s.define_const(Bvshl(Box::new(bits64(1, 64)), Box::new(Var(shift))), site);
        let root = s.start_transaction();
        s.with_deferred_region_queries(|s| {
            if guarded {
                s.assert(Bvult(Box::new(Var(shift)), Box::new(bits64(29, 64))));
            }
            s.set_operand_bound(width, site, domain.clone());
            let choice = s
                .resolve_scalar_choice(
                    width,
                    Some(OperandBounds::RequireWithin(1..=i128::from(u32::MAX / 8))),
                    true,
                    site,
                )
                .unwrap();
            assert_eq!(choice.values, valid);
            if !guarded {
                assert!(choice.requires_checked_replay);
            }
            let checked = s.check_deferred_assertions(site);
            if guarded {
                assert!(matches!(checked, None | Some(SmtResult::Unsat)));
            } else {
                assert_eq!(checked, Some(SmtResult::Sat));
            }
        });
        s.rollback_transaction(root);
    }
}

#[test]
fn scalar_resolver_remapped_arrival_rebuilds_guarded_facts() {
    if !resolver_test("scalar_resolver_remapped_arrival_rebuilds_guarded_facts") {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let site = SourceLoc::unknown();
    let ctx = Context::new(Config::new());
    let mut main = Solver::<B64>::new(&ctx);
    let g = main.declare_const(Ty::Bool, site);
    let point = checkpoint(&mut main);
    let (remote, suffix, layouts) = std::thread::spawn(move || {
        let other = Context::new(Config::new());
        let mut s = Solver::<B64>::from_checkpoint(&other, point);
        let root = s.start_transaction();
        let owner = s.new_logical_arm(None);
        let sym = s.with_logical_arm(owner, |s| {
            let width =
                s.define_const(Exp::Ite(Box::new(Exp::Var(g)), Box::new(bits64(247, 8)), Box::new(bits64(9, 8))), site);
            s.start_transaction_with_guard(Some(Exp::Var(g)));
            s.commit_dead_transaction();
            width
        });
        let packet = (sym, s.export_arm_suffix(owner).unwrap(), s.export_scalar_layouts(sym.as_u32()));
        s.rollback_transaction(root);
        packet
    })
    .join()
    .unwrap();
    let root = main.start_transaction();
    let local = main.declare_bitvector(8, site);
    assert_eq!(local, remote);
    let target = main.fresh();
    let remap = SymRemap::from_pairs([(remote, target)]);
    let mut mapped_guards = HashMap::new();
    let suffix: Vec<_> = suffix
        .into_iter()
        .map(|item| ArmSuffixEvent {
            guard: item.guard.as_ref().map(|guard| guard.remap(&remap, &mut mapped_guards)),
            event: Arc::new(remap.event(&item.event)),
            ..item
        })
        .collect();
    let arm = main.new_logical_arm(None);
    main.import_arm_suffix(arm, suffix);
    main.import_scalar_layouts(layouts.into_iter().map(|(sym, v)| (remap.get(sym), v)).collect());
    assert!(
        matches!(main.resolve_scalar(target,site),FiniteDomain::Known(v)|FiniteDomain::Bounded(v) if v==vec![bits64(9,8)])
    );
    assert!(main.check_sat_with(&equal(local, 247), site).is_sat().unwrap());
    assert!(main.check_sat_with(&equal(target, 247), site).is_unsat().unwrap());
    main.rollback_transaction(root);
    assert!(main.check_sat_with(&Exp::Var(g), site).is_sat().unwrap());
}

#[test]
fn scalar_resolver_only_records_new_predicates() {
    if !resolver_test("scalar_resolver_only_records_new_predicates") {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let site = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, site);
    let flags: Vec<_> = (0..4).map(|_| solver.declare_const(Ty::Bool, site)).collect();
    solver.assert(Exp::Var(flags[0]));
    solver.with_deferred_region_queries(|s| {
        let p = s.start_transaction_with_guard(Some(Exp::Var(flags[1])));
        s.resolve_scalar(x, site);
        super::scalar::PREDICATE_VISITS.set(0);
        for flag in &flags[2..] {
            let child = s.start_transaction_with_guard(Some(Exp::Var(*flag)));
            s.assert(equal(x, 3));
            assert_eq!(s.resolve_scalar(x, site), FiniteDomain::Bounded(vec![bits64(3, 8)]));
            s.rollback_transaction(child);
            assert_eq!(s.resolve_scalar(x, site), FiniteDomain::Unknown);
        }
        assert_eq!(super::scalar::PREDICATE_VISITS.get(), 4, "每个子臂各新增一条断言和一个守卫");
        s.rollback_transaction(p);
    });
}

#[test]
fn scalar_resolver_two_round_range_reference() {
    two_round_range_scope(false);
}

#[test]
fn scalar_resolver_two_round_range_persist() {
    two_round_range_scope(true);
}

fn two_round_range_scope(persist: bool) {
    use super::arithmetic::COMBINED_VALUES_CALLS;
    use crate::smt::test_query_count;
    use Exp::*;
    let name =
        if persist { "scalar_resolver_two_round_range_persist" } else { "scalar_resolver_two_round_range_reference" };
    if !resolver_test(name) {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let site = SourceLoc::unknown();
    let wide = solver.declare_const(Ty::Bool, site);
    let extra = solver.declare_bitvector(8, site);
    solver.assert(Bvult(Box::new(Var(extra)), Box::new(bits64(7, 8))));
    let choose = |guard, yes, no| Ite(Box::new(Var(guard)), Box::new(yes), Box::new(no));
    let mut exponent = bits64(0, 8);
    for n in 1..=3 {
        let guard = solver.declare_const(Ty::Bool, site);
        exponent = choose(guard, bits64(n, 8), exponent);
    }
    exponent = choose(wide, bits64(4, 8), exponent);
    let len = solver.define_const(Bvshl(Box::new(bits64(1, 8)), Box::new(exponent)), site);
    let ram1 = solver.declare_const(Ty::Bool, site);
    let ram2 = solver.declare_const(Ty::Bool, site);
    let ram3 = solver.declare_const(Ty::Bool, site);
    let values = |domain| {
        let (FiniteDomain::Known(mut values) | FiniteDomain::Bounded(mut values)) = domain else {
            panic!("读长应有有限域");
        };
        values.sort_by_key(|v| match v {
            Bits64(bits) => bits.lower_u64(),
            _ => unreachable!(),
        });
        values
    };
    let expected: Vec<_> = [1, 2, 4, 8].map(|v| bits64(v, 8)).into();
    let mut wider = expected.clone();
    wider.push(bits64(16, 8));

    let root = solver.start_transaction();
    solver.with_deferred_region_queries(|s| {
        let consume = |s: &Solver<'_, B64>| {
            let combined = COMBINED_VALUES_CALLS.get();
            let native = test_query_count();
            let domain = if persist { s.resolve_scalar_in_scope(len, site, true) } else { s.resolve_scalar(len, site) };
            let domain = values(domain);
            (domain, COMBINED_VALUES_CALLS.get() - combined, test_query_count() - native)
        };

        s.start_transaction_with_guard(Some(Var(ram1)));
        // 第一轮的局部前提排除 16 字节。父前缀仍允许该值。
        s.assert(not(Var(wide)));
        let first = consume(s);
        assert_eq!(first.0, expected);
        assert!(s.defer_scalar_range(len, &(1..=8), Some(&expected), site));
        assert_eq!(
            PathConditions::new(s).unwrap().bounds(&Var(len)).map(|v| values(FiniteDomain::Bounded(v))),
            Some(expected.clone())
        );
        assert_eq!(s.check_deferred_assertions(site), Some(SmtResult::Unsat));
        s.commit_transaction();
        assert_eq!(PathConditions::new(s).unwrap().bounds(&Var(len)), None);

        let second_round = s.start_transaction_with_guard(Some(Var(ram2)));
        let second = consume(s);
        eprintln!("首轮（联合枚举，原生查询）= {:?}，次轮 = {:?}", (first.1, first.2), (second.1, second.2));
        assert_eq!(second.0, wider);
        s.rollback_transaction(second_round);
        assert_eq!(consume(s).0, wider);
        assert_eq!((first.1, first.2, second.1, second.2), (1, 0, usize::from(!persist), 0));

        let local = s.start_transaction();
        s.assert(not(equal(len, 16)));
        assert_eq!(consume(s).0, expected);
        s.rollback_transaction(local);
        assert_eq!(consume(s).0, wider);

        s.start_transaction_with_guard(Some(Var(ram3)));
        s.assert(not(equal(len, 16)));
        assert_eq!(consume(s).0, expected);
        s.commit_transaction();
        let sibling = s.start_transaction_with_guard(Some(not(Var(ram3))));
        assert_eq!(consume(s).0, wider);
        s.rollback_transaction(sibling);
    });

    let second_only =
        |length| And(Box::new(not(Var(ram1))), Box::new(And(Box::new(Var(ram2)), Box::new(equal(len, length)))));
    for length in [1, 2, 4, 8, 16] {
        assert!(solver.check_sat_with(&second_only(length), site).is_sat().unwrap(), "第 2 轮读长 {length} 字节");
    }
    assert!(solver.check_sat_with(&And(Box::new(Var(ram1)), Box::new(equal(len, 16))), site).is_unsat().unwrap());
    solver.rollback_transaction(root);
}

#[test]
fn scalar_resolver_replays_range_before_assuming_it() {
    let directory = std::env::temp_dir().join(format!("isla-scalar-range-{}", std::process::id()));
    let options = crate::config::RegionOptions { obligation_dump_dir: Some(directory.clone()), ..Default::default() };
    if !resolver_test_options("scalar_resolver_replays_range_before_assuming_it", options) {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let site = SourceLoc::unknown();
    std::fs::create_dir(&directory).unwrap();
    // 两个前缀都有活模型。只有第二个允许零字节请求。
    for expected in [Z3_L_FALSE, Z3_L_TRUE] {
        let mut solver = Solver::<B64>::new(&ctx);
        let length = solver.declare_bitvector(8, site);
        let root = solver.start_transaction_with_guard(Some(equal(length, if expected == Z3_L_FALSE { 4 } else { 0 })));
        solver.with_deferred_region_queries(|s| {
            assert!(s.defer_scalar_range(length, &(1..=8), None, site));
        });
        solver.rollback_transaction(root);
        let paths: Vec<_> = std::fs::read_dir(&directory).unwrap().map(|e| e.unwrap().path()).collect();
        assert_eq!(paths.len(), 1);
        let text = std::ffi::CString::new(std::fs::read(&paths[0]).unwrap()).unwrap();
        let replay = Solver::<B64>::new(&ctx);
        unsafe {
            Z3_solver_from_string(ctx.z3_ctx, replay.z3_solver, text.as_ptr());
            assert_eq!(Z3_solver_check(ctx.z3_ctx, replay.z3_solver), expected);
        }
        std::fs::remove_file(&paths[0]).unwrap();
    }
    std::fs::remove_dir(directory).unwrap();
}

#[test]
fn scalar_resolver_reuses_finite_sets_of_outer_guards() {
    if !resolver_test("scalar_resolver_reuses_finite_sets_of_outer_guards") {
        return;
    }
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut s = Solver::<B64>::new(&ctx);
    let x = s.declare_bitvector(8, SourceLoc::unknown());
    let subject = Exp::Var(x);
    let choices = |a, b| Exp::Or(Box::new(equal(x, a)), Box::new(equal(x, b)));
    let outer = s.start_transaction_with_guard(Some(choices(2, 3)));
    assert_eq!(PathConditions::new(&s).unwrap().bounds(&subject), Some(vec![bits64(2, 8), bits64(3, 8)]));
    for value in [2, 3] {
        let inner = s.start_transaction_with_guard(Some(choices(value, 7)));
        assert_eq!(PathConditions::new(&s).unwrap().bounds(&subject), Some(vec![bits64(value, 8)]));
        s.rollback_transaction(inner);
        BOUND_NODE_VISITS.set(0);
        assert_eq!(PathConditions::new(&s).unwrap().bounds(&subject), Some(vec![bits64(2, 8), bits64(3, 8)]));
        assert_eq!(BOUND_NODE_VISITS.get(), 0, "返回父臂应直接恢复该符号的守卫有限集");
    }
    s.rollback_transaction(outer);
}

#[test]
fn scalar_resolver_certifies_declared_choice_arm_before_publish() {
    if !resolver_test("scalar_resolver_certifies_declared_choice_arm_before_publish") {
        return;
    }
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let site = SourceLoc::unknown();
    for (derived, reachable_extra) in [(false, true), (false, false), (true, true), (true, false)] {
        let mut s = Solver::<B64>::new(&ctx);
        let flag = s.declare_const(Ty::Bool, site);
        let typed = if derived {
            let selector = s.declare_const(Ty::Bool, site);
            let amount =
                s.define_const(Ite(Box::new(Var(selector)), Box::new(bits64(1, 8)), Box::new(bits64(4, 8))), site);
            s.define_const(Bvshl(Box::new(bits64(1, 8)), Box::new(Var(amount))), site)
        } else {
            let input = s.declare_bitvector(8, site);
            s.assert(Or(Box::new(equal(input, 2)), Box::new(equal(input, 16))));
            input
        };
        let shift = s.declare_bitvector(8, site);
        // 另一个值臂含 0、全部单比特值。另一条断言决定其中是否真有额外可达值。
        if !reachable_extra {
            s.assert(Or(Box::new(equal(shift, 1)), Box::new(equal(shift, 4))));
        }
        let alt = Bvshl(Box::new(bits64(1, 8)), Box::new(Var(shift)));
        let val = s.define_const(Ite(Box::new(Var(flag)), Box::new(Var(typed)), Box::new(alt)), site);
        let length = s.define_const(ZeroExtend(8, Box::new(Var(val))), site);
        let root = s.start_transaction();
        s.with_deferred_region_queries(|s| {
            s.set_operand_bound(length, site, [0, 1, 2, 4, 8, 16, 32, 64, 128].map(|v| bits64(v, 16)).into());
            let choice =
                s.resolve_scalar_choice(length, Some(OperandBounds::RequireWithin(1..=64)), true, site).unwrap();
            assert_eq!(choice.values, [bits64(2, 16), bits64(16, 16)]);
            assert!(!choice.requires_checked_replay);
            assert_eq!(
                s.check_deferred_assertions(site),
                Some(if reachable_extra { SmtResult::Sat } else { SmtResult::Unsat })
            );
        });
        s.rollback_transaction(root);
        assert_eq!(
            s.check_sat_with(&Eq(Box::new(Var(length)), Box::new(bits64(32, 16))), site).is_sat().unwrap(),
            reachable_extra
        );
    }
}

#[test]
fn scalar_resolver_rejects_missing_in_range_choice_at_exit() {
    if !resolver_test("scalar_resolver_rejects_missing_in_range_choice_at_exit") {
        return;
    }
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let site = SourceLoc::unknown();
    let mut s = Solver::<B64>::new(&ctx);
    let flag = s.declare_const(Ty::Bool, site);
    let input = s.declare_bitvector(8, site);
    s.assert(Or(Box::new(equal(input, 2)), Box::new(equal(input, 16))));
    let shift = s.declare_bitvector(8, site);
    s.assert(Or(Box::new(equal(shift, 1)), Box::new(Or(Box::new(equal(shift, 4)), Box::new(equal(shift, 5))))));
    // 另一臂只能产生 2、16、32。范围检查无法发现遗漏的 32。
    let alt = Bvshl(Box::new(bits64(1, 8)), Box::new(Var(shift)));
    let val = s.define_const(Ite(Box::new(Var(flag)), Box::new(Var(input)), Box::new(alt)), site);
    let length = s.define_const(ZeroExtend(8, Box::new(Var(val))), site);
    let root = s.start_transaction();
    s.with_deferred_region_queries(|s| {
        s.set_operand_bound(length, site, [0, 1, 2, 4, 8, 16, 32, 64, 128].map(|v| bits64(v, 16)).into());
        let choice = s.resolve_scalar_choice(length, Some(OperandBounds::RequireWithin(1..=64)), true, site).unwrap();
        assert_eq!(choice.values, [bits64(2, 16), bits64(16, 16)]);
        assert!(!choice.requires_checked_replay);
        assert_eq!(s.check_deferred_assertions(site), Some(SmtResult::Sat));
    });
    s.rollback_transaction(root);
}

#[test]
fn narrowing_checks_the_range_before_projecting_unrelated_path_assertions() {
    if !resolver_test("narrowing_checks_the_range_before_projecting_unrelated_path_assertions") {
        return;
    }
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let site = SourceLoc::unknown();
    let x = solver.declare_bitvector(128, site);
    let value = |v| Eq(Box::new(Var(x)), Box::new(bits64(v, 128)));
    let y = solver.declare_bitvector(128, site);
    let result = solver.define_const(Bvadd(Box::new(Var(x)), Box::new(Var(y))), site);
    let guard = solver.start_transaction_with_guard(Some(Or(Box::new(value(4)), Box::new(value(7)))));
    solver.assert(Or(
        Box::new(Eq(Box::new(Var(y)), Box::new(bits64(1, 128)))),
        Box::new(Eq(Box::new(Var(y)), Box::new(bits64(8, 128)))),
    ));
    let before = PROJECT_TRANSLATIONS.get();
    assert!(solver.scalar_domain_within_i64(result, site));
    assert_eq!(PROJECT_TRANSLATIONS.get() - before, 0, "所有算术候选均可表示，无需投影路径断言");
    solver.rollback_transaction(guard);
    assert!(!solver.scalar_domain_within_i64(result, site), "回滚后自由输入可能溢出");
}

#[test]
fn narrowing_proof_handles_deep_definitions_on_a_small_stack() {
    if !resolver_test("narrowing_proof_handles_deep_definitions_on_a_small_stack") {
        return;
    }
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            use Exp::*;
            configure_tastic(Tactic::Qfaufbv);
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let site = SourceLoc::unknown();
            let mut result = solver.declare_bitvector(128, site);
            for _ in 0..5000 {
                result = solver.define_const(Bvadd(Box::new(Var(result)), Box::new(bits64(1, 128))), site);
            }
            solver.assert(Eq(Box::new(Var(result)), Box::new(bits64(7, 128))));
            assert!(!solver.scalar_fits_i64(result), "定义本身无法证明可表示性");
            let narrow = crate::primop::unary_primops()["%i->%i64"];
            assert!(narrow(crate::ir::Val::Symbolic(result), &mut solver, site).is_ok());
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn uncertain_narrowing_checks_the_original_domain_at_region_exit() {
    if !resolver_test("uncertain_narrowing_checks_the_original_domain_at_region_exit") {
        return;
    }
    use crate::ir::Val;
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let site = SourceLoc::unknown();
    for exclude_overflow in [false, true] {
        let mut s = Solver::<B64>::new(&ctx);
        let x = s.declare_bitvector(128, site);
        let (one, high) = (crate::primop_util::smt_i128(1), crate::primop_util::smt_i128(i128::from(i64::MAX)));
        s.assert(Or(
            Box::new(Eq(Box::new(Var(x)), Box::new(one.clone()))),
            Box::new(Eq(Box::new(Var(x)), Box::new(high.clone()))),
        ));
        let y = s.declare_bitvector(128, site);
        s.assert(Or(
            Box::new(Eq(Box::new(Var(y)), Box::new(one.clone()))),
            Box::new(Eq(Box::new(Var(y)), Box::new(crate::primop_util::smt_i128(4)))),
        ));
        let product = s.define_const(Bvmul(Box::new(Var(x)), Box::new(Var(y))), site);
        let tx = s.start_transaction();
        s.with_deferred_region_queries(|s| {
            if exclude_overflow {
                s.assert(Bvslt(Box::new(Var(x)), Box::new(high)));
            }
            let before = arithmetic::COMBINED_VALUES_CALLS.get();
            let narrow = crate::primop::unary_primops()["%i->%i64"];
            assert!(narrow(Val::Symbolic(product), s, site).is_ok());
            assert_eq!(arithmetic::COMBINED_VALUES_CALLS.get() - before, 0, "窄化只需要可表示性，出口能检查剩余候选");
            s.assert_region_exit(Bool(false));
            assert_eq!(
                s.check_deferred_assertions(site),
                Some(if exclude_overflow { SmtResult::Unsat } else { SmtResult::Sat })
            );
        });
        s.rollback_transaction(tx);
    }
}

#[test]
fn scalar_resolver_correlates_read_width_with_loop_count() {
    if !resolver_test("scalar_resolver_correlates_read_width_with_loop_count") {
        return;
    }
    assert_read_width_for_loop_count(false);
}

#[test]
fn scalar_resolver_correlates_read_width_after_guard_abbreviation() {
    if !resolver_test("scalar_resolver_correlates_read_width_after_guard_abbreviation") {
        return;
    }
    assert_read_width_for_loop_count(true);
}

fn assert_read_width_for_loop_count(abbreviate: bool) {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let site = SourceLoc::unknown();
    let define = |solver: &mut Solver<B64>, exp| solver.define_const(exp, site);
    let eq64 = |symbol, value| Eq(Box::new(Var(symbol)), Box::new(bits64(value, 64)));
    let address = solver.declare_bitvector(64, site);
    let ctz = crate::primop::unary_primops()["count_trailing_zeros"];
    let Val::Symbolic(exponent) = ctz(Val::Symbolic(address), &mut solver, site).unwrap() else {
        panic!("符号地址的尾零数必须是符号值");
    };
    let bytes = define(&mut solver, Bvshl(Box::new(bits64(1, 128)), Box::new(Var(exponent))));
    let quotient = define(&mut solver, Bvsdiv(Box::new(bits64(8, 128)), Box::new(Var(bytes))));
    let passthrough = solver.declare_const(Ty::Bool, site);
    let count = define(&mut solver, Ite(Box::new(Var(passthrough)), Box::new(bits64(1, 128)), Box::new(Var(quotient))));
    let size = define(&mut solver, Ite(Box::new(Var(passthrough)), Box::new(bits64(8, 128)), Box::new(Var(bytes))));
    let count = define(&mut solver, Extract(63, 0, Box::new(Var(count))));
    let size = define(&mut solver, Extract(63, 0, Box::new(Var(size))));
    let size = define(&mut solver, SignExtend(64, Box::new(Var(size))));
    let start = test_query_count();
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        for (n, expected) in [(1, 8), (2, 4), (4, 2), (8, 1)] {
            let mut guard = eq64(count, n);
            if abbreviate {
                let success = solver.declare_const(Ty::Bool, site);
                let reach = And(Box::new(guard), Box::new(Var(success)));
                guard = Var(solver.abbreviate_guard(reach, site));
            }
            let slice = solver.start_transaction_with_guard(Some(guard));
            let ram_guard = solver.declare_const(Ty::Bool, site);
            let ram = solver.start_transaction_with_guard(Some(Var(ram_guard)));
            let result = solver
                .resolve_scalar_choice(
                    size,
                    Some(OperandBounds::RequireWithin(1..=i128::from(u32::MAX / 8))),
                    true,
                    site,
                )
                .unwrap();
            assert_eq!(result.values.len(), 1, "片段 {n} 的读取宽度未定");
            assert_eq!(result.values[0], bits64(expected, 128));
            assert!(!result.requires_checked_replay);
            solver.rollback_transaction(ram);
            solver.rollback_transaction(slice);
        }
        solver.rollback_transaction(root);
    });
    assert_eq!(test_query_count(), start);
}

#[test]
fn independent_finite_choices_require_a_shared_witness_for_each_other_input() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    let choices = |v, a, b| Exp::Or(Box::new(equal(v, a)), Box::new(equal(v, b)));
    solver.assert(choices(x, 0, 1));
    solver.assert(choices(y, 2, 3));
    solver.assert(choices(y, 3, 4));
    assert_eq!(solver.finite_domain(x), FiniteDomain::Known(vec![bits64(0, 8), bits64(1, 8)]));
    solver.assert(equal(y, 4));
    assert_eq!(solver.finite_domain(x), FiniteDomain::Known(vec![]));
}

#[test]
fn deep_choice_bounds_retain_both_values_and_open_arms() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let unknown = solver.declare_bitvector(8, SourceLoc::unknown());
    let prefix = PathConditions::new(&solver).unwrap();
    for terminal in [bits64(2, 8), Exp::Var(unknown)] {
        let known = matches!(terminal, Exp::Bits64(_));
        let mut value = terminal;
        for _ in 0..10_001 {
            value = Exp::Ite(Box::new(Exp::Var(flag)), Box::new(bits64(1, 8)), Box::new(value));
        }
        let expected = known.then(|| vec![bits64(1, 8), bits64(2, 8)]);
        assert_eq!(value_bound(&value, &prefix), expected);
        assert_eq!(prefix.bounds(&value), expected);
    }
}

#[test]
fn assertion_bound_only_visits_matching_positions_and_forgets_the_rolled_back_suffix() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let site = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, site);
    let y = solver.declare_bitvector(8, site);
    let flag = solver.declare_const(Ty::Bool, site);
    let subject = Var(x);
    let choices = |first, second| Or(Box::new(equal(x, first)), Box::new(equal(x, second)));

    for n in 0..96 {
        solver.assert(Or(Box::new(And(Box::new(Bool(false)), Box::new(Var(flag)))), Box::new(equal(y, n))));
    }
    solver.assert(choices(4, 2));
    let check = |solver: &Solver<'_, B64>, expected: &[Exp<Sym>], expected_visits| {
        let prefix = PathConditions::new(solver).unwrap();
        let mut memo = HashMap::new();
        let reference = prefix
            .assertions()
            .fold(None, |total, assertion| intersect(total, bound(assertion, &subject, &prefix, false, &mut memo)));
        assert_eq!(reference.as_deref(), Some(expected));
        BOUND_NODE_VISITS.set(0);
        assert_eq!(prefix.assertion_bound(&subject, &subject), reference);
        assert_eq!(BOUND_NODE_VISITS.get(), expected_visits, "仅访问匹配位置的断言节点数");
    };
    let original = [bits64(4, 8), bits64(2, 8)];
    check(&solver, &original, 3);

    let arm = solver.start_transaction();
    solver.assert(choices(2, 4));
    check(&solver, &[bits64(2, 8), bits64(4, 8)], 3);
    solver.rollback_transaction(arm);
    let arm = solver.start_transaction();
    solver.assert(equal(y, 8));
    check(&solver, &original, 3);
    solver.assert(Bool(false));
    check(&solver, &[], 0);
    solver.rollback_transaction(arm);
    check(&solver, &original, 3);
}

#[test]
fn indexed_bounds_match_ordered_full_scan_after_wrapping_and_late_abbreviations() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let site = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, site);
    let y = solver.declare_bitvector(8, site);
    let g = solver.declare_const(Ty::Bool, site);
    let test_slice = Extract(3, 2, Box::new(Var(x)));
    let check = |solver: &Solver<B64>| {
        let prefix = PathConditions::new(solver).unwrap();
        for input in [Var(x), Var(y), test_slice.clone(), Extract(5, 2, Box::new(Var(x))), bits64(2, 8)] {
            let subject = resolve(&input, &prefix);
            let expected = prefix
                .assertions()
                .fold(None, |total, exp| intersect(total, reference_bound(exp, subject, &prefix, false)));
            assert_eq!(prefix.assertion_bound(&input, subject), expected, "{input:?}");
        }
    };
    let mask = Bvand(Box::new(Var(x)), Box::new(bits64(12, 8)));
    let either = Or(
        Box::new(Eq(Box::new(bits64(8, 8)), Box::new(mask))),
        Box::new(Eq(Box::new(test_slice.clone()), Box::new(bits64(1, 2)))),
    );
    solver.assert(either);
    check(&solver);
    solver.assert(Var(g));
    solver.assert(equal(y, 5));
    check(&solver);
    let parent = solver.start_transaction();
    let guard_value = Not(Box::new(Neq(Box::new(bits64(2, 8)), Box::new(Var(x)))));
    solver.add_event(Event::Smt(
        Def::Assert(Eq(Box::new(Var(g)), Box::new(guard_value))),
        DefAttrs { attrs: 16 },
        site,
    ));
    solver.add_event(Event::Smt(Def::Assert(Eq(Box::new(Var(y)), Box::new(Var(x)))), DefAttrs { attrs: 32 }, site));
    check(&solver);
    solver.start_transaction_with_guard(Some(Var(g)));
    let mut deep = Ite(Box::new(Var(g)), Box::new(equal(x, 2)), Box::new(Bool(false)));
    for _ in 0..100 {
        deep = Not(Box::new(deep));
    }
    solver.assert(deep);
    check(&solver);
    solver.commit_transaction();
    check(&solver);
    solver.rollback_transaction(parent);
    check(&solver);
    solver.start_transaction();
    solver.assert(Bool(false));
    check(&solver);
    solver.commit_transaction();
    check(&solver);
    let replay = Solver::from_checkpoint(&ctx, checkpoint(&mut solver));
    check(&replay);
}

#[test]
fn late_source_dependency_walk_skips_unrelated_definitions() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let mut unrelated = solver.declare_bitvector(8, info);
    for _ in 0..128 {
        unrelated = solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(unrelated)), Box::new(bits64(1, 8))), info);
    }
    let source = solver.declare_bitvector(8, info);
    let dependent =
        solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(source)), Box::new(Exp::Var(unrelated))), info);
    let prefix = PathConditions::new(&solver).unwrap();
    let affected = prefix.affected_definitions([source]).unwrap();
    assert!(affected.contains(&dependent));
    assert!(!affected.contains(&unrelated));
    assert_eq!(affected.len(), 2, "只需登记输入和消费该输入的定义");
}

#[test]
fn loop_domain_covers_a_widened_three_bit_field_without_an_equality_assertion() {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let input = solver.declare_bitvector(64, info);
    let last =
        solver.define_bitvector(Exp::ZeroExtend(61, Box::new(Exp::Extract(31, 29, Box::new(Exp::Var(input))))), info);

    assert_eq!(solver.project_loop_domain(last, true), FiniteDomain::Bounded((0..8).map(|n| bits64(n, 64)).collect()),);
}

#[test]
fn loop_domain_projects_guarded_equalities_through_sign_extension() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let input = solver.declare_bitvector(64, info);
    let skip = solver.declare_const(Ty::Bool, info);
    let widened = solver.define_bitvector(SignExtend(64, Box::new(Var(input))), info);
    let endpoint = solver.define_bitvector(Bvsub(Box::new(Var(input)), Box::new(bits64(1, 64))), info);
    let allows = |value| Box::new(Eq(Box::new(Var(widened)), Box::new(bits64(value, 128))));
    let allowed = Box::new(Or(allows(1), allows(8)));
    solver.assert(Or(Box::new(Not(Box::new(Not(Box::new(Var(skip)))))), allowed));

    assert_eq!(solver.project_loop_domain(endpoint, true), FiniteDomain::Unknown);
    let scoped = solver.start_transaction_with_guard(Some(Not(Box::new(Var(skip)))));
    let found = solver.project_loop_domain(endpoint, true);
    let (FiniteDomain::Known(values) | FiniteDomain::Bounded(values)) = found else {
        panic!("活动守卫已推出有限域");
    };
    assert!(values.contains(&bits64(0, 64)));
    assert!(values.contains(&bits64(7, 64)));
    solver.rollback_transaction(scoped);
    assert_eq!(solver.project_loop_domain(endpoint, true), FiniteDomain::Unknown);
}

#[test]
fn loop_domain_projects_a_signed_range_without_losing_negative_endpoints() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let n = solver.declare_bitvector(64, info);
    let last = solver.define_bitvector(Bvsub(Box::new(Var(n)), Box::new(bits64(1, 64))), info);
    solver.assert(Bvsge(Box::new(Var(n)), Box::new(bits64(0, 64))));
    solver.assert(Bvsle(Box::new(Var(n)), Box::new(bits64(2, 64))));

    let (FiniteDomain::Known(mut values) | FiniteDomain::Bounded(mut values)) = solver.project_loop_domain(last, true)
    else {
        panic!("有符号闭区间已给出完整取值");
    };
    values.sort_by_key(|value| match value {
        Bits64(bits) => bits.signed(),
        _ => unreachable!(),
    });
    assert_eq!(values, [bits64(u64::MAX, 64), bits64(0, 64), bits64(1, 64)]);
}

#[test]
fn loop_domain_projects_a_negative_narrow_input_at_its_original_width() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let input = solver.declare_bitvector(8, info);
    let last = solver.define_bitvector(SignExtend(56, Box::new(Var(input))), info);
    solver.assert(Bvsge(Box::new(Var(input)), Box::new(bits64(254, 8))));
    solver.assert(Bvsle(Box::new(Var(input)), Box::new(bits64(1, 8))));

    let (FiniteDomain::Known(values) | FiniteDomain::Bounded(values)) = solver.project_loop_domain(last, true) else {
        panic!("窄输入的负值经过符号扩展后仍可枚举");
    };
    assert_eq!(values, [bits64(u64::MAX - 1, 64), bits64(u64::MAX, 64), bits64(0, 64), bits64(1, 64)]);
}

#[test]
fn loop_domain_projects_coexisting_bounds_through_signed_remainder() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let start = solver.declare_bitvector(64, info);
    let choose = solver.declare_const(Ty::Bool, info);
    let divisor =
        solver.define_bitvector(Ite(Box::new(Var(choose)), Box::new(bits64(2, 64)), Box::new(bits64(4, 64))), info);
    solver.assert(Bvule(Box::new(Var(start)), Box::new(bits64(15, 64))));
    let remainder = solver.define_bitvector(Bvsrem(Box::new(Var(start)), Box::new(Var(divisor))), info);
    let quotient = solver.define_bitvector(Bvsdiv(Box::new(Var(start)), Box::new(Var(divisor))), info);
    for (target, size) in [(remainder, 4), (quotient, 8)] {
        let FiniteDomain::Bounded(mut values) = solver.project_loop_domain(target, true) else {
            panic!("联合投影应给出保守的有限域");
        };
        values.sort_by_key(|value| match value {
            Bits64(bits) => bits.lower_u64(),
            _ => unreachable!(),
        });
        assert_eq!(values, (0..size).map(|n| bits64(n, 64)).collect::<Vec<_>>());
    }

    // 另一臂除数为零时，余数仍是被除数。联合投影必须保留负数原位模式和该臂的取值。
    let signed_start = solver.declare_bitvector(64, info);
    solver.assert(Bvsge(Box::new(Var(signed_start)), Box::new(bits64(u64::MAX - 2, 64))));
    solver.assert(Bvsle(Box::new(Var(signed_start)), Box::new(bits64(2, 64))));
    let divisor =
        solver.define_bitvector(Ite(Box::new(Var(choose)), Box::new(bits64(2, 64)), Box::new(bits64(0, 64))), info);
    let target = solver.define_bitvector(Bvsrem(Box::new(Var(signed_start)), Box::new(Var(divisor))), info);
    let FiniteDomain::Bounded(mut values) = solver.project_loop_domain(target, true) else {
        panic!("须覆盖除零和负数余数");
    };
    values.sort_by_key(|value| match value {
        Bits64(bits) => bits.signed(),
        _ => unreachable!(),
    });
    assert_eq!(values, (-3i64..=2).map(|n| bits64(n as u64, 64)).collect::<Vec<_>>());
}

#[test]
fn loop_domain_projects_trailing_zeros_of_deep_address_selection() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();

    let mut address = solver.declare_bitvector(64, info);
    for _ in 0..40 {
        let choice = solver.declare_const(Ty::Bool, info);
        let other = solver.declare_bitvector(64, info);
        address =
            solver.define_bitvector(Ite(Box::new(Var(choice)), Box::new(Var(other)), Box::new(Var(address))), info);
    }
    let offset = solver.declare_bitvector(64, info);
    let address = solver.define_bitvector(Bvadd(Box::new(Var(address)), Box::new(Var(offset))), info);
    let ctz = crate::primop::unary_primops()["count_trailing_zeros"];
    let Val::Symbolic(exponent) = ctz(Val::Symbolic(address), &mut solver, info).unwrap() else {
        panic!("地址的尾零数仍为符号值");
    };
    let divisor = solver.define_bitvector(Bvshl(Box::new(bits64(1, 128)), Box::new(Var(exponent))), info);
    let quotient = solver.define_bitvector(Bvsdiv(Box::new(bits64(8, 128)), Box::new(Var(divisor))), info);
    let count = solver.define_bitvector(Extract(63, 0, Box::new(Var(quotient))), info);

    let FiniteDomain::Bounded(mut values) = solver.project_loop_domain(count, false) else {
        panic!("深层地址选择只影响尾零数的守卫，段数仍有完整上界");
    };
    values.sort_by_key(|value| match value {
        Bits64(bits) => bits.lower_u64(),
        _ => unreachable!(),
    });
    assert_eq!(values, [0, 1, 2, 4, 8].map(|value| bits64(value, 64)));
}

#[test]
fn loop_domain_projects_symbolic_width_and_trailing_zeros_together() {
    use Exp::*;

    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();

    let width_input = solver.declare_bitvector(64, info);
    let width_shift = ZeroExtend(125, Box::new(Extract(5, 3, Box::new(Var(width_input)))));
    let width = solver.define_bitvector(Bvshl(Box::new(bits64(1, 128)), Box::new(width_shift)), info);
    let address = solver.declare_bitvector(64, info);
    let ctz = crate::primop::unary_primops()["count_trailing_zeros"];
    let Val::Symbolic(exponent) = ctz(Val::Symbolic(address), &mut solver, info).unwrap() else {
        panic!("地址的尾零数必须是符号值");
    };
    let divisor = solver.define_bitvector(Bvshl(Box::new(bits64(1, 128)), Box::new(Var(exponent))), info);
    let quotient = solver.define_bitvector(Bvsdiv(Box::new(Var(width)), Box::new(Var(divisor))), info);
    let aligned = solver.declare_const(Ty::Bool, info);
    let count = solver.define_bitvector(
        Extract(63, 0, Box::new(Ite(Box::new(Var(aligned)), Box::new(bits64(1, 128)), Box::new(Var(quotient))))),
        info,
    );

    let FiniteDomain::Bounded(mut values) = solver.project_loop_domain(count, false) else {
        panic!("应覆盖全部宽度和尾零数组合");
    };
    values.sort_by_key(|value| match value {
        Bits64(bits) => bits.lower_u64(),
        _ => unreachable!(),
    });
    assert_eq!(values, [0, 1, 2, 4, 8, 16, 32, 64, 128].map(|value| bits64(value, 64)));
}

#[test]
fn group_switch_indexes_only_the_changed_suffix() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, loc);
    solver.start_transaction();
    let left = solver.new_logical_arm(None);
    let right = solver.new_logical_arm(None);
    solver.assert(equal(x, 5));
    let mut last = x;
    for _ in 0..128 {
        last = solver.define_bitvector(Exp::Var(last), loc);
    }
    solver.with_logical_arm(left, |s| s.add_event(Event::Instr(Val::I64(10))));
    solver.with_logical_arm(right, |s| {
        s.add_event(Event::Instr(Val::I64(20)));
        s.add_event(Event::Instr(Val::I64(21)));
    });
    let alias = solver.define_bitvector(Exp::Var(last), loc);
    let groups = solver
        .commit_region_groups(&[left, right, right], &crate::executor::stats::ExecutionStats::new(false))
        .unwrap();
    let mut counts = Vec::new();
    for group in groups {
        PREFIX_EVENT_VISITS.set(0);
        solver.select_region_group(group);
        counts.push(PREFIX_EVENT_VISITS.get());
        values(&solver, alias, &[5]);
        let tx = solver.start_transaction();
        solver.assert(equal(x, 6));
        solver.rollback_transaction(tx);
        values(&solver, alias, &[5]);
    }
    assert_eq!(counts, [131, 3, 0]);
}

#[test]
fn finite_domain_for_compact_signed_ranges() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();

    // 1. 紧致正区间 1..=8（含 SignExtend -> Extract -> SignExtend 保值转换链）
    let pos = solver.declare_bitvector(64, loc);
    solver.assert(Bvsgt(Box::new(Var(pos)), Box::new(bits64(0, 64))));
    solver.assert(Bvsle(Box::new(Var(pos)), Box::new(bits64(8, 64))));
    let ext1 = solver.define_bitvector(SignExtend(64, Box::new(Var(pos))), loc);
    let trunc = solver.define_bitvector(Extract(63, 0, Box::new(Var(ext1))), loc);
    let ext2 = solver.define_bitvector(SignExtend(64, Box::new(Var(trunc))), loc);

    let expected_pos64: Vec<_> = (1..=8u64).map(|v| bits64(v, 64)).collect();
    assert_eq!(solver.finite_domain(pos), FiniteDomain::Bounded(expected_pos64));
    let expected_pos128: Vec<_> =
        (1..=8i128).map(|v| Bits((0..128u32).map(|bit| (v >> bit) & 1 == 1).collect())).collect();
    assert_eq!(solver.finite_domain(ext2), FiniteDomain::Bounded(expected_pos128));

    // 2. 含负紧致区间 -2..=2
    let signed_sym = solver.declare_bitvector(64, loc);
    solver.assert(Bvsge(Box::new(Var(signed_sym)), Box::new(Bits64(B64::get_slice_int(64, -2, 0)))));
    solver.assert(Bvsle(Box::new(Var(signed_sym)), Box::new(bits64(2, 64))));
    let expected_signed: Vec<_> = (-2..=2i128).map(|v| Bits64(B64::get_slice_int(64, v, 0))).collect();
    assert_eq!(solver.finite_domain(signed_sym), FiniteDomain::Bounded(expected_signed));

    // 3. 超界区间（跨度 256 > u8::MAX）仍返回 Unknown
    let wide = solver.declare_bitvector(64, loc);
    solver.assert(Bvsge(Box::new(Var(wide)), Box::new(bits64(0, 64))));
    solver.assert(Bvsle(Box::new(Var(wide)), Box::new(bits64(256, 64))));
    assert_eq!(solver.finite_domain(wide), FiniteDomain::Unknown);

    // 4. 无约束窄位宽符号仍返回 Unknown，不被位宽边界误枚举
    let unconstrained_u8 = solver.declare_bitvector(8, loc);
    assert_eq!(solver.finite_domain(unconstrained_u8), FiniteDomain::Unknown);
}
