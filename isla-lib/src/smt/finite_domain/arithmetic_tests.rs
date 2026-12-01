use super::arithmetic::JOINT_ORDINARY_VISITS;
use super::*;
use crate::bitvector::b64::B64;
use Exp::*;

fn integer(value: u64) -> Exp<Sym> {
    bits64(value, 128)
}

fn eq(sym: Sym, value: u64) -> Exp<Sym> {
    Eq(Box::new(Var(sym)), Box::new(integer(value)))
}

fn numeric(domain: FiniteDomain) -> Vec<u64> {
    let (FiniteDomain::Known(values) | FiniteDomain::Bounded(values)) = domain else {
        panic!("表达式应有有限值域");
    };
    let mut values: Vec<_> = values
        .into_iter()
        .map(|value| match value {
            Bits(bits) => bits.iter().enumerate().fold(0, |n, (i, bit)| if *bit { n | (1 << i) } else { n }),
            _ => panic!("应为 128 位整数"),
        })
        .collect();
    values.sort_unstable();
    values
}

#[test]
fn narrow_permission_and_lock_fields_keep_shared_choices() {
    let mut config = Config::new();
    config.solver_options.incremental_choice_dag = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let cfg = solver.declare_bitvector(8, loc);
    let field = |bit| Extract(bit, bit, Box::new(Var(cfg)));
    let equals = |value, expected| Eq(Box::new(value), Box::new(bits64(expected, 1)));

    let first_read = solver.define_bitvector(field(0), loc);
    let second_read = solver.define_bitvector(field(0), loc);
    let write = solver.define_bitvector(field(1), loc);
    let execute = solver.define_bitvector(field(2), loc);
    let locked = solver.define_bitvector(field(7), loc);
    let inconsistent = And(Box::new(equals(Var(first_read), 1)), Box::new(equals(Var(second_read), 0)));
    let independent = And(Box::new(equals(Var(write), 1)), Box::new(equals(Var(execute), 0)));
    let lock_is_set = equals(field(7), 1);
    let inconsistent_lock = And(Box::new(lock_is_set.clone()), Box::new(equals(Var(locked), 0)));

    let start = test_query_count();
    assert!(solver.finite_domain_predicate_impossible(&inconsistent));
    assert!(solver.finite_domain_predicate_impossible(&inconsistent_lock));
    assert!(!solver.finite_domain_predicate_impossible(&independent));
    assert!(!solver.finite_domain_predicate_impossible(&lock_is_set));
    assert!(!solver.finite_domain_predicate_impossible(&Not(Box::new(lock_is_set))));
    assert_eq!(test_query_count(), start);
}

#[test]
fn narrow_address_mode_keeps_all_four_decode_values() {
    let mut config = Config::new();
    config.solver_options.incremental_choice_dag = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let cfg = solver.declare_bitvector(8, loc);
    let mode = solver.define_bitvector(Extract(4, 3, Box::new(Var(cfg))), loc);
    let alias = solver.define_bitvector(Var(mode), loc);
    let decodes_as = |symbol, value| Eq(Box::new(Var(symbol)), Box::new(bits64(value, 2)));
    let start = test_query_count();
    let decodable = (0..4).map(|value| decodes_as(mode, value)).reduce(|a, b| Or(Box::new(a), Box::new(b))).unwrap();
    assert!(solver.finite_domain_predicate_impossible(&Not(Box::new(decodable))));
    for value in 0..4 {
        assert!(!solver.finite_domain_predicate_impossible(&decodes_as(mode, value)));
        let other = (value + 1) % 4;
        let impossible = And(Box::new(decodes_as(mode, value)), Box::new(decodes_as(alias, other)));
        assert!(solver.finite_domain_predicate_impossible(&impossible));
    }
    assert_eq!(solver.finite_domain(mode), FiniteDomain::Unknown);
    assert_eq!(test_query_count(), start);
}

#[test]
fn finite_bitwise_operands_keep_shared_choices_and_exact_values() {
    let mut config = Config::new();
    config.solver_options.incremental_choice_dag = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let operand = solver.declare_bitvector(8, loc);
    let is_value = |operand, value| Eq(Box::new(Var(operand)), Box::new(bits64(value, 8)));
    solver.assert(Or(Box::new(is_value(operand, 3)), Box::new(is_value(operand, 8))));
    let and = Bvand(Box::new(Var(operand)), Box::new(bits64(7, 8)));
    let or = Bvor(Box::new(Var(operand)), Box::new(bits64(4, 8)));
    let shift = Bvlshr(Box::new(or.clone()), Box::new(Var(operand)));
    let start = test_query_count();
    for target in [
        Bvugt(Box::new(and.clone()), Box::new(bits64(3, 8))),
        Bvult(Box::new(or), Box::new(bits64(7, 8))),
        Neq(Box::new(shift.clone()), Box::new(bits64(0, 8))),
    ] {
        assert!(solver.finite_domain_predicate_impossible(&target), "{target:?}");
    }
    let prefix = PathConditions::new(&solver).unwrap();
    let mut values = Vec::new();
    solver
        .combined_values(&prefix, &shift, |mut value, exact| {
            values.push((value.finite_bits().unwrap(), exact));
            true
        })
        .unwrap();
    assert_eq!(values, vec![(bits64(0, 8), true); 2]);
    assert_eq!(test_query_count(), start);
}

#[test]
fn finite_domain_arithmetic_correlates_slice_endpoints() {
    configure_tastic(Tactic::Qfaufbv);
    for no_smt in [true, false] {
        let mut config = Config::new();
        config.solver_options.finite_domain_enumeration = true;
        config.solver_options.no_smt = no_smt;
        let context = Context::new(config);
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let level = solver.declare_bitvector(8, info);
        solver.assert(
            (1..=4)
                .map(|n| Eq(Box::new(Var(level)), Box::new(bits64(n, 8))))
                .reduce(|lhs, rhs| Or(Box::new(lhs), Box::new(rhs)))
                .unwrap(),
        );
        let level = solver.define_const(ZeroExtend(120, Box::new(Var(level))), info);
        let mode = solver.declare_const(Ty::Bool, info);
        let size = solver.define_const(Ite(Box::new(Var(mode)), Box::new(integer(9)), Box::new(integer(10))), info);
        let next = solver.define_const(Bvadd(Box::new(Var(level)), Box::new(integer(1))), info);
        let end = solver.define_const(Bvmul(Box::new(Var(next)), Box::new(Var(size))), info);
        let hi = solver.define_const(Bvsub(Box::new(Var(end)), Box::new(integer(1))), info);
        let lo = solver.define_const(Bvmul(Box::new(Var(level)), Box::new(Var(size))), info);
        let start = test_query_count();
        let mut expected: Vec<_> =
            (1..=4).flat_map(|level| [9, 10].map(|size| ((level + 1) * size - 1, level * size))).collect();
        expected.sort_unstable();
        assert_eq!(numeric(solver.finite_domain(hi)), expected.iter().map(|pair| pair.0).collect::<Vec<_>>());
        let root = solver.start_transaction();
        for (high, low) in expected {
            let arm = solver.start_transaction_with_guard(Some(eq(hi, high)));
            assert_eq!(numeric(solver.finite_domain(lo)), [low]);
            solver.rollback_transaction(arm);
        }
        let impossible = Or(
            Box::new(Bvslt(Box::new(Var(lo)), Box::new(integer(0)))),
            Box::new(Bvsgt(Box::new(Var(lo)), Box::new(Var(hi)))),
        );
        assert_eq!(solver.finite_domain_predicate(&impossible), Some(false));
        let narrow = solver.start_transaction_with_guard(Some(Not(Box::new(eq(hi, 44)))));
        assert!(!numeric(solver.finite_domain(hi)).contains(&44));
        solver.rollback_transaction(narrow);
        solver.rollback_transaction(root);

        let unknown = solver.declare_bitvector(128, info);
        let unbounded = solver.define_const(Bvmul(Box::new(Var(hi)), Box::new(Var(unknown))), info);
        assert!(matches!(solver.finite_domain(unbounded), FiniteDomain::Unknown));
        assert_eq!(test_query_count() - start, 0);
    }
}

#[test]
fn deferred_boolean_proof_skips_narrowing_false_combinations() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    config.solver_options.incremental_choice_dag = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let level = solver.declare_bitvector(128, info);
    solver.assert((1..=4).map(|n| eq(level, n)).reduce(|a, b| Or(Box::new(a), Box::new(b))).unwrap());
    let extra = solver.declare_bitvector(128, info);
    solver.assert(Bvuge(Box::new(Var(extra)), Box::new(integer(3))));
    let lo = solver.define_const(Bvmul(Box::new(Var(level)), Box::new(integer(9))), info);
    let hi = solver.define_const(Bvadd(Box::new(Var(lo)), Box::new(integer(8))), info);
    let impossible = Or(
        Box::new(Bvslt(Box::new(Var(lo)), Box::new(integer(0)))),
        Box::new(Bvsgt(Box::new(Var(lo)), Box::new(Var(hi)))),
    );
    let start = test_query_count();
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        NARROW_CALLS.set(0);
        assert_eq!(solver.check_sat_with_for_bool(&impossible, info), SmtResult::Unsat);
        assert_eq!(NARROW_CALLS.get(), 0, "目标为假的组合无需投影路径断言");
        let mixed = Or(
            Box::new(Bvsge(Box::new(Var(lo)), Box::new(integer(18)))),
            Box::new(Bvslt(Box::new(Var(hi)), Box::new(integer(0)))),
        );
        NARROW_CALLS.set(0);
        assert!(matches!(solver.check_sat_with_for_bool(&mixed, info), SmtResult::Unproven(_)));
        assert_eq!(NARROW_CALLS.get(), 0, "可能取真的组合只化简整份残余合取");
        let possible = eq(lo, 18);
        assert!(matches!(solver.check_sat_with_for_bool(&possible, info), SmtResult::Unproven(_)));
        assert_eq!(solver.finite_domain_predicate(&possible), None);
        let guard = solver.start_transaction_with_guard(Some(Not(Box::new(eq(level, 2)))));
        assert_eq!(solver.check_sat_with_for_bool(&possible, info), SmtResult::Unsat);
        solver.rollback_transaction(guard);
        assert!(matches!(solver.check_sat_with_for_bool(&possible, info), SmtResult::Unproven(_)));
        solver.rollback_transaction(root);
    });
    assert_eq!(test_query_count(), start);
}

#[test]
fn numeric_projection_uses_active_guards_for_carried_read_equalities() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    config.solver_options.incremental_choice_dag = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let level = solver.declare_bitvector(128, info);
    solver.assert((1..=3).map(|n| eq(level, n)).reduce(|a, b| Or(Box::new(a), Box::new(b))).unwrap());
    let projected = Bvmul(Box::new(Var(level)), Box::new(integer(9)));
    let reached = Var(solver.declare_const(Ty::Bool, info));
    let stopped = Not(Box::new(reached.clone()));
    let ram = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8))), info);
    let read = solver.declare_bitvector(8, info);
    let loaded = Select(Box::new(Var(ram)), Box::new(bits64(0x8000, 64)));
    let equality = Eq(Box::new(Var(read)), Box::new(loaded));

    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.start_transaction_with_guard(Some(stopped.clone()));
        solver.assert(equality.clone());
        solver.commit_transaction();
        let certify = |solver: &Solver<B64>| {
            let prefix = PathConditions::new(solver).unwrap();
            let mut outcomes = Vec::new();
            solver
                .combined_values(&prefix, &projected, |_, exact| {
                    outcomes.push(exact);
                    true
                })
                .unwrap();
            outcomes
        };
        let continued = solver.start_transaction_with_guard(Some(reached));
        assert_eq!(certify(solver), [true; 3]);
        solver.rollback_transaction(continued);
        let failed = solver.start_transaction_with_guard(Some(stopped));
        assert_eq!(certify(solver), [false; 3]);
        solver.rollback_transaction(failed);
        assert_eq!(certify(solver), [false; 3]);
        solver.rollback_transaction(root);
    });
}

#[test]
fn finite_domain_arithmetic_keeps_all_combinations_and_folds_comparisons() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    config.solver_options.no_smt = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(128, info);
    let y = solver.declare_bitvector(128, info);
    for sym in [x, y] {
        solver.assert((0..9).map(|n| eq(sym, n)).reduce(|a, b| Or(Box::new(a), Box::new(b))).unwrap());
    }
    let left = solver.define_const(Bvmul(Box::new(Var(x)), Box::new(integer(16))), info);
    let result = solver.define_const(Bvadd(Box::new(Var(left)), Box::new(Var(y))), info);
    let start = test_query_count();
    let expected: Vec<_> = (0..9).flat_map(|a| (0..9).map(move |b| a * 16 + b)).collect();
    let domain = solver.finite_domain(result);
    assert!(matches!(domain, FiniteDomain::Known(_)));
    assert_eq!(numeric(domain), expected);

    let relation = Bvult(Box::new(Var(x)), Box::new(Var(y)));
    let difference = Bvsub(Box::new(Var(y)), Box::new(Var(x)));
    let chosen = solver.define_const(Ite(Box::new(relation.clone()), Box::new(difference), Box::new(integer(0))), info);
    // 残余约束无法认证，但上界仍应覆盖所有可能取值。
    let unrelated = solver.declare_bitvector(128, info);
    solver.assert(Bvuge(Box::new(Var(unrelated)), Box::new(integer(7))));
    solver.assert(Not(Box::new(relation)));
    let domain = solver.finite_domain(chosen);
    assert!(matches!(domain, FiniteDomain::Bounded(_)));
    assert_eq!(numeric(domain), [0]);
    assert_eq!(test_query_count() - start, 0);
}

#[test]
fn i128_to_i64_roundtrip_skips_finite_search() {
    use crate::{ir::Val, primop::unary_primops};

    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let ops = unary_primops();
    let a = solver.declare_const(Ty::Bool, info);
    let b = solver.declare_const(Ty::Bool, info);
    let choose = |g, x, y| Ite(Box::new(Var(g)), Box::new(x), Box::new(y));
    let width = solver.define_const(
        choose(a, bits64(i64::MIN as u64, 64), choose(b, bits64(i64::MAX as u64, 64), bits64(8, 64))),
        info,
    );
    solver.assert(Or(Box::new(Var(a)), Box::new(Var(b))));
    let wide = ops["%i64->%i"](Val::Symbolic(width), &mut solver, info).unwrap();
    BOUND_SEARCHES.set(0);
    AST_SIMPLIFY_CALLS.set(0);
    let before = test_query_count();
    let Val::Symbolic(result) = ops["%i->%i64"](wide, &mut solver, info).unwrap() else {
        panic!("宽度往返转换必须保留符号结果")
    };
    let searches = BOUND_SEARCHES.get();
    eprintln!("有符号往返转换的上界搜索 {} 次、化简 {} 次", searches, AST_SIMPLIFY_CALLS.get());
    assert_eq!(test_query_count(), before);
    assert_eq!(solver.check_sat_with(&Neq(Box::new(Var(result)), Box::new(Var(width))), info), SmtResult::Unsat);
    assert_eq!(searches, 0, "符号扩展后窄回原宽度，无需推导候选");
}

#[test]
fn stage3_choice_dag_matches_reenumeration_through_scope_changes() {
    configure_tastic(Tactic::Qfaufbv);
    let evaluate = |enabled| {
        let mut cfg = Config::new();
        cfg.solver_options.incremental_choice_dag = enabled;
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let pick = solver.declare_const(Ty::Bool, loc);
        let n = solver.declare_bitvector(128, loc);
        solver.assert(Or(Box::new(eq(n, 2)), Box::new(eq(n, 3))));
        let value = solver.define_const(Ite(Box::new(Var(pick)), Box::new(Var(n)), Box::new(integer(7))), loc);
        let summed = solver.define_const(Bvadd(Box::new(Var(value)), Box::new(integer(1))), loc);
        let query = |solver: &Solver<B64>| {
            let feasible = |value| solver.finite_domain_predicate(&eq(summed, value));
            (numeric(solver.finite_domain(summed)), [2, 3, 4, 7, 8].map(feasible))
        };
        let mut results = vec![query(&solver), query(&solver)];
        let parent = solver.start_transaction();
        let left = solver.start_transaction_with_guard(Some(Var(pick)));
        solver.assert(Not(Box::new(eq(n, 2))));
        results.extend([query(&solver), query(&solver)]);
        solver.rollback_transaction(left);
        results.push(query(&solver));
        solver.start_transaction_with_guard(Some(Not(Box::new(Var(pick)))));
        results.extend([query(&solver), query(&solver)]);
        solver.commit_transaction();
        results.push(query(&solver));
        solver.start_transaction_with_guard(Some(Not(Box::new(Var(pick)))));
        solver.commit_dead_transaction();
        results.push(query(&solver));
        solver.rollback_transaction(parent);
        results.push(query(&solver));
        results
    };
    assert_eq!(evaluate(true), evaluate(false));
}

#[test]
fn stage3_choice_dag_reuses_completed_combinations_and_remaps_arrival_bounds() {
    configure_tastic(Tactic::Qfaufbv);
    let mut cfg = Config::new();
    cfg.solver_options.incremental_choice_dag = true;
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let site = SourceLoc::unknown();
    let guard = solver.declare_const(Ty::Bool, site);
    let from = solver.declare_bitvector(128, site);
    let mapped = solver.declare_bitvector(128, site);
    let root = solver.start_transaction();
    solver.start_transaction_with_guard(Some(Var(guard)));
    solver.assert(eq(from, 3));
    solver.assert(eq(mapped, 3));
    assert_eq!(numeric(solver.finite_domain(from)), [3]);
    let mut arrival = solver.arrival_fact_summary([from]).expect("应交付臂内的已知候选");
    Arc::make_mut(&mut arrival).remap_symbols(&SymRemap::from_pairs([(from, mapped)]));
    solver.commit_transaction();
    let start = solver.next_join_symbol();
    let out = solver.define_const(Ite(Box::new(Var(guard)), Box::new(Var(mapped)), Box::new(integer(9))), site);
    solver.install_arrival_choices(start, Some(&arrival), None);
    assert!(PathConditions::new(&solver).unwrap().index.joined_choices.contains_key(&out));

    let collect = |solver: &Solver<B64>, reference: bool| {
        let prefix = PathConditions::new(solver).unwrap();
        let exp = Var(out);
        let mut values = Vec::new();
        let accept = |mut value: Ast<'_>, exact| {
            let pair = (value.finite_bits().unwrap(), exact);
            if !values.contains(&pair) {
                values.push(pair);
            }
            true
        };
        if reference {
            solver.reference_combined_values(&prefix, &exp, accept).unwrap();
        } else {
            solver.combined_values(&prefix, &exp, accept).unwrap();
        }
        values
    };
    // 原枚举需从逻辑式中取得输入上界。整个符号仍可在另一个臂自由取值。
    solver.assert(eq(mapped, 3));
    let expected = collect(&solver, true);
    assert_eq!(collect(&solver, false), expected);
    let before = BOUND_SEARCHES.get();
    assert_eq!(collect(&solver, false), expected);
    assert_eq!(BOUND_SEARCHES.get(), before);
    solver.rollback_transaction(root);
    assert!(!PathConditions::new(&solver).unwrap().index.joined_choices.contains_key(&out));
}

#[test]
fn segment_carry_excludes_previous_bitvector_slice() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    config.solver_options.incremental_choice_dag = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let n = solver.declare_bitvector(64, info);
    let first = solver.define_const(Eq(Box::new(Var(n)), Box::new(bits64(1, 64))), info);
    let fourth = solver.define_const(Eq(Box::new(bits64(4, 64)), Box::new(Var(n))), info);
    let previous = And(Box::new(Var(first)), Box::new(Var(solver.declare_const(Ty::Bool, info))));
    let input = solver.declare_bitvector(128, info);
    solver.assert(Or(Box::new(eq(input, 2)), Box::new(eq(input, 3))));
    let projected = Bvmul(Box::new(Var(input)), Box::new(integer(9)));
    let mem = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8))), info);
    let read = solver.declare_bitvector(8, info);
    let equality = Eq(Box::new(Var(read)), Box::new(Select(Box::new(Var(mem)), Box::new(bits64(0, 64)))));
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.start_transaction_with_guard(Some(previous));
        solver.assert(equality);
        solver.commit_transaction();
        let later = solver.start_transaction_with_guard(Some(Var(fourth)));
        let prefix = PathConditions::new(solver).unwrap();
        let ordinary = prefix.ordinary_suffix(0).last().unwrap();
        let mut facts = prefix.index.arm_facts.borrow_mut();
        facts.update_guards(solver, &prefix);
        assert_eq!(facts.guarded_assertion(ordinary, &prefix).as_ref(), &Bool(true));
        drop(facts);
        let mut outcomes = Vec::new();
        solver
            .combined_values(&prefix, &projected, |_, exact| {
                outcomes.push(exact);
                true
            })
            .unwrap();
        assert_eq!(outcomes.len(), 2);
        assert!(prefix.index.projection.borrow().assertions.last().unwrap().is_none());
        solver.rollback_transaction(later);
        solver.rollback_transaction(root);
    });
}

fn segment_carry_alias(solver: &mut Solver<'_, B64>, guard: Exp<Sym>, info: SourceLoc) -> Sym {
    solver.abbreviate_guard(guard, info)
}

#[test]
fn segment_carry_alias_preserves_pte_facts_and_certification() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    config.solver_options.incremental_choice_dag = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let pte = solver.declare_bitvector(64, info);
    let valid_bit = solver.define_bitvector(Extract(0, 0, Box::new(Var(pte))), info);
    let valid = Eq(Box::new(Var(valid_bit)), Box::new(bits64(1, 1)));
    let enabled = Var(solver.declare_const(Ty::Bool, info));
    let success = And(Box::new(enabled), Box::new(valid.clone()));
    let width = solver.define_const(Ite(Box::new(valid.clone()), Box::new(integer(8)), Box::new(integer(16))), info);
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        let alias = segment_carry_alias(solver, success.clone(), info);
        assert_ne!(solver.translate_exp(&Var(alias)).z3_ast, solver.translate_exp(&success).z3_ast);
        let arm = solver.start_transaction_with_guard(Some(Var(alias)));
        let prefix = PathConditions::new(solver).unwrap();
        assert_eq!(prefix.known_choice(solver, &valid), Some(true));
        let bit = Var(valid_bit);
        assert_eq!(prefix.assertion_bound(&bit, resolve(&bit, &prefix)), Some(vec![bits64(1, 1)]));
        let start = test_query_count();
        assert_eq!(solver.check_sat_with_for_bool(&eq(width, 16), info), SmtResult::Unsat);
        assert_eq!(test_query_count(), start);
        solver.rollback_transaction(arm);
        solver.rollback_transaction(root);
    });
}

#[test]
fn segment_carry_alias_ancestor_rollback_restores_scope() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let pte = solver.declare_bitvector(8, info);
    let valid = Eq(Box::new(Var(pte)), Box::new(bits64(1, 8)));
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        let boundary = solver.start_transaction();
        let alias = segment_carry_alias(solver, valid.clone(), info);
        let continued = solver.start_transaction_with_guard(Some(Var(alias)));
        assert_eq!(PathConditions::new(solver).unwrap().known_choice(solver, &valid), Some(true));
        solver.rollback_transaction(continued);
        assert_eq!(PathConditions::new(solver).unwrap().known_choice(solver, &valid), None);
        solver.commit_transaction();
        solver.rollback_transaction(root);
        assert_eq!(solver.length(pte), Some(8));
        assert!(!solver.decls.contains_key(&alias));
        assert!(solver.transaction_events.is_empty());
        assert_eq!(PathConditions::new(solver).unwrap().known_choice(solver, &valid), None);
        let _ = boundary;
    });
}

#[test]
fn boolean_refutation_checks_active_guard_before_old_assertions() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    config.solver_options.incremental_choice_dag = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let input = solver.declare_bitvector(128, info);
    let parity = solver.define_const(Bvand(Box::new(Var(input)), Box::new(integer(1))), info);
    let start = test_query_count();
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.assert(Or(Box::new(eq(input, 1)), Box::new(eq(input, 2))));
        for n in 0..128 {
            let prior = solver.declare_bitvector(128, info);
            solver.assert(eq(prior, n));
        }
        let target = eq(input, 2);
        let arm = solver.start_transaction_with_guard(Some(Not(Box::new(eq(parity, 0)))));
        JOINT_ORDINARY_VISITS.set(0);
        assert!(solver.finite_domain_predicate_impossible(&target));
        assert_eq!(JOINT_ORDINARY_VISITS.get(), 0, "被活动守卫排除的候选无需投影旧断言");
        solver.rollback_transaction(arm);
        assert!(!solver.finite_domain_predicate_impossible(&target));
        solver.rollback_transaction(root);
    });
    assert_eq!(test_query_count(), start);
}

#[test]
fn boolean_refutation_keeps_joint_residual_check() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    config.solver_options.incremental_choice_dag = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let input = solver.declare_bitvector(128, info);
    let flag = Var(solver.declare_const(Ty::Bool, info));
    solver.assert(Or(Box::new(eq(input, 1)), Box::new(eq(input, 2))));
    let target = eq(input, 2);
    let arm = solver.start_transaction_with_guard(Some(Or(Box::new(flag.clone()), Box::new(eq(input, 1)))));
    assert!(!solver.finite_domain_predicate_impossible(&target));
    let nested = solver.start_transaction_with_guard(Some(Or(Box::new(Not(Box::new(flag))), Box::new(eq(input, 1)))));
    JOINT_ORDINARY_VISITS.set(0);
    assert!(solver.finite_domain_predicate_impossible(&target));
    assert!(JOINT_ORDINARY_VISITS.get() > 0, "两条守卫需合取才能排除候选");
    solver.rollback_transaction(nested);
    assert!(!solver.finite_domain_predicate_impossible(&target));
    solver.rollback_transaction(arm);
}

#[test]
fn boolean_refutation_keeps_candidates_when_only_the_guard_range_decides() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.incremental_choice_dag = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let input = solver.declare_bitvector(128, info);
    let byte = solver.declare_bitvector(8, info);
    let flag = solver.declare_const(Ty::Bool, info);
    solver.assert(Or(Box::new(eq(input, 1)), Box::new(eq(input, 2))));
    solver.assert(Var(flag));
    let extended = ZeroExtend(120, Box::new(Var(byte)));
    let signed_sum = |rhs| Bvslt(Box::new(Bvadd(Box::new(extended.clone()), Box::new(rhs))), Box::new(integer(0)));
    let mut guard = solver.translate_exp(&signed_sum(integer(2)));
    assert_eq!(guard.structural_bool(), Some(false));
    assert_eq!(guard.get_bool_value(), None);
    let arm = solver.start_transaction_with_guard(Some(signed_sum(Var(input))));
    assert!(!solver.finite_domain_predicate_impossible(&eq(input, 2)));
    solver.rollback_transaction(arm);
}

#[test]
fn loop_guard_refutation_visits_only_this_iterations_assertions() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
    config.solver_options.incremental_choice_dag = true;
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let value = solver.declare_bitvector(128, info);
    let enabled = solver.declare_const(Ty::Bool, info);
    solver.with_deferred_region_queries(|solver| {
        let root = solver.start_transaction();
        solver.mark_loop_slice();
        solver.assert(Or(Box::new(eq(value, 1)), Box::new(eq(value, 2))));
        for round in 0..4 {
            let previous = solver.declare_bitvector(128, info);
            solver.assert(eq(previous, round));
            let carry = solver.abbreviate_guard(Var(enabled), info);
            let arm = solver.start_transaction_with_guard(Some(Var(carry)));
            solver.mark_refutation_start();
            let local = solver.declare_bitvector(128, info);
            solver.assert(eq(local, round));
            JOINT_ORDINARY_VISITS.set(0);
            assert!(!solver.finite_domain_predicate_impossible(&eq(value, 2)));
            assert_eq!(JOINT_ORDINARY_VISITS.get(), 1, "第 {round} 轮");
            solver.rollback_transaction(arm);
        }
        solver.rollback_transaction(root);
    });
}
