use super::arithmetic::{
    GUARD_DECLARATION_VISITS, JOINT_CANDIDATE_VISITS, JOINT_ORDINARY_PREPARATIONS, JOINT_ORDINARY_VISITS,
    JOINT_SOURCE_REBUILDS,
};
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
        .map(|value| match &value {
            Bits(bits) => bits.iter().enumerate().fold(0, |n, (i, bit)| if *bit { n | (1 << i) } else { n }),
            _ => panic!("应为 128 位整数"),
        })
        .collect();
    values.sort_unstable();
    values
}

#[test]
fn scalar_upper_accepts_exactly_512_combinations() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for (count, accepted) in [(511u64, true), (512, true), (513, false)] {
        let mut solver = Solver::<B64>::new(&context);
        let mut expression = None;
        let mut offset = 0;
        for width in (0..=9).rev() {
            if count & (1 << width) == 0 {
                continue;
            }
            let value = if width == 0 {
                bits64(offset, 10)
            } else {
                let input = solver.declare_bitvector(width, info);
                Bvadd(Box::new(bits64(offset, 10)), Box::new(ZeroExtend(10 - width, Box::new(Var(input)))))
            };
            expression = Some(match expression {
                Some(previous) => {
                    let guard = solver.declare_const(Ty::Bool, info);
                    Ite(Box::new(Var(guard)), Box::new(previous), Box::new(value))
                }
                None => value,
            });
            offset += 1 << width;
        }
        let target = solver.define_bitvector(expression.unwrap(), info);
        // 每个取值臂的范围互不重叠，恰好覆盖 count 个组合和取值。
        let expected = accepted.then(|| (0..count).collect::<Vec<_>>());
        let actual = solver.bit_length_candidates(target).map(|values| {
            let mut values: Vec<_> = values
                .into_iter()
                .map(|value| match value {
                    Bits64(value) => value.lower_u64(),
                    _ => panic!("应为 10 位常量"),
                })
                .collect();
            values.sort_unstable();
            values
        });
        assert_eq!(actual, expected, "组合数 {count}");
    }
}

#[test]
fn choice_guard_does_not_scan_earlier_boolean_declarations() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let first = solver.declare_const(Ty::Bool, info);
    let alias = solver.define_const(Var(first), info);
    for _ in 0..256 {
        solver.declare_const(Ty::Bool, info);
    }
    let queries = test_query_count();
    for (guard, visits) in [(Var(alias), 2), (Not(Box::new(Var(alias))), 0)] {
        let choice = Ite(Box::new(guard), Box::new(integer(1)), Box::new(integer(2)));
        let impossible = Eq(Box::new(choice.clone()), Box::new(integer(3)));
        let possible = Eq(Box::new(choice), Box::new(integer(1)));
        GUARD_DECLARATION_VISITS.set(0);
        assert!(solver.finite_domain_predicate_impossible(&impossible));
        assert!(!solver.finite_domain_predicate_impossible(&possible));
        assert_eq!(GUARD_DECLARATION_VISITS.get(), visits);
    }
    assert_eq!(test_query_count(), queries);
}

#[test]
fn narrow_permission_and_lock_fields_keep_shared_choices() {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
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
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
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
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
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
fn ordinary_choice_graph_evaluates_bvsrem_and_bvashr() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let x = solver.declare_bitvector(4, loc);
    let d = solver.declare_bitvector(4, loc);
    let equals = |value, expected| Eq(Box::new(value), Box::new(bits64(expected, 4)));
    let x_is = |value| equals(Var(x), value);
    let nonzero = Or(Box::new(x_is(4)), Box::new(x_is(8)));
    solver.assert(Or(Box::new(x_is(0)), Box::new(nonzero)));
    solver.assert(Or(Box::new(equals(Var(d), 2)), Box::new(equals(Var(d), 4))));

    let before = test_query_count();
    let remainder = Bvsrem(Box::new(Var(x)), Box::new(Var(d)));
    assert_eq!(solver.finite_domain_predicate(&equals(remainder.clone(), 0)), Some(true));
    assert_eq!(solver.finite_domain_predicate(&equals(remainder, 1)), Some(false));

    // 四位补码的 8 表示 -8，右移 2 位和 4 位分别得到 -2 和 -1。
    let shifted = solver.define_bitvector(Bvashr(Box::new(Var(x)), Box::new(Var(d))), loc);
    let FiniteDomain::Known(mut values) = solver.finite_domain(shifted) else {
        panic!("算术右移应得到完整有限域");
    };
    values.sort_by_key(|value| match value {
        Bits64(value) => value.lower_u64(),
        _ => panic!("取值应为四位常量"),
    });
    assert_eq!(values, [bits64(0, 4), bits64(1, 4), bits64(14, 4), bits64(15, 4)]);
    assert_eq!(test_query_count(), before);
}

#[test]
fn width_refutation_keeps_address_comparison_without_finite_choices() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let selector = solver.declare_bitvector(2, loc);
    let base_offset = Bvshl(Box::new(ZeroExtend(126, Box::new(Var(selector)))), Box::new(integer(8)));
    let shifted = Bvashr(Box::new(base_offset), Box::new(integer(0)));
    let base =
        solver.define_bitvector(Bvadd(Box::new(bits64(0x9000, 64)), Box::new(Extract(63, 0, Box::new(shifted)))), loc);
    let addr = Bvadd(Box::new(Var(base)), Box::new(bits64(1, 64)));
    let end = Bvadd(Box::new(ZeroExtend(64, Box::new(Var(base)))), Box::new(integer(4)));
    let outside = Not(Box::new(Bvult(Box::new(ZeroExtend(64, Box::new(addr))), Box::new(end))));
    assert_eq!(solver.check_sat_with(&outside, loc), SmtResult::Unsat);

    solver.with_deferred_region_queries(|solver| {
        let slice = solver.start_transaction();
        solver.mark_loop_slice();
        let round = solver.start_transaction();
        solver.mark_refutation_start();
        assert!(!solver.finite_domain_predicate_impossible(&outside));
        solver.rollback_transaction(round);
        assert!(!solver.finite_domain_predicate_impossible(&outside));
        solver.rollback_transaction(slice);
    });
    assert!(!solver.finite_domain_predicate_impossible(&outside));

    let selector_is = |value| Eq(Box::new(Var(selector)), Box::new(bits64(value, 2)));
    solver.assert(Or(Box::new(selector_is(0)), Box::new(selector_is(1))));
    assert_eq!(solver.finite_domain_predicate(&outside), Some(false));
    assert!(solver.finite_domain_predicate_impossible(&outside));
}

#[test]
fn finite_domain_arithmetic_correlates_slice_endpoints() {
    configure_tastic(Tactic::Qfaufbv);
    for no_smt in [true, false] {
        let mut config = Config::new();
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
    let config = Config::new();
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
    let config = Config::new();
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
    let config = Config::new();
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
fn segment_carry_excludes_previous_bitvector_slice() {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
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
    let config = Config::new();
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
    let config = Config::new();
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
    let config = Config::new();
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
        PROJECT_TRANSLATIONS.set(0);
        assert!(solver.finite_domain_predicate_impossible(&target));
        assert_eq!(JOINT_ORDINARY_VISITS.get(), 0, "被活动守卫排除的候选无需投影旧断言");
        assert_eq!(PROJECT_TRANSLATIONS.get(), 1, "旧断言反驳所需的活动守卫翻译次数");
        solver.rollback_transaction(arm);
        assert!(!solver.finite_domain_predicate_impossible(&target));
        solver.rollback_transaction(root);
    });
    assert_eq!(test_query_count(), start);
}

#[test]
fn joint_enumeration_checks_active_guard_before_old_assertions() {
    configure_tastic(Tactic::Qfaufbv);
    for no_smt in [false, true] {
        let mut config = Config::new();
        config.solver_options.no_smt = no_smt;
        let ctx = Context::new(config);
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = solver.declare_bitvector(128, info);
        let parity = solver.define_const(Bvand(Box::new(Var(input)), Box::new(integer(1))), info);
        solver.assert(Or(Box::new(eq(input, 1)), Box::new(eq(input, 2))));
        for n in 0..16 {
            let prior = solver.declare_bitvector(128, info);
            solver.assert(eq(prior, n));
        }
        solver.with_deferred_region_queries(|solver| {
            let arm = solver.start_transaction_with_guard(Some(Not(Box::new(eq(parity, 0)))));
            let prefix = PathConditions::new(solver).unwrap();
            let mut results = Vec::new();
            JOINT_ORDINARY_VISITS.set(0);
            solver
                .combined_values(&prefix, &Var(input), |mut value, exact| {
                    results.push((value.finite_bits().unwrap(), exact));
                    true
                })
                .unwrap();
            assert_eq!(results, vec![(integer(1), false)]);
            assert_eq!(JOINT_ORDINARY_VISITS.get(), 17, "只有通过守卫的候选需要访问普通断言");
            solver.rollback_transaction(arm);
        });
    }
}

#[test]
fn joint_enumeration_excludes_independent_false_before_visiting_candidates() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(128, info);
    let y = solver.declare_bitvector(128, info);
    solver.assert(Or(Box::new(eq(x, 1)), Box::new(eq(x, 2))));
    solver.assert(Or(Box::new(eq(y, 4)), Box::new(eq(y, 8))));
    let sum = Bvadd(Box::new(Var(x)), Box::new(Var(y)));
    let collect = |solver: &Solver<'_, B64>| {
        let prefix = PathConditions::new(solver).unwrap();
        let mut values = Vec::new();
        solver
            .combined_values(&prefix, &sum, |mut value, _| {
                values.push(value.finite_bits().unwrap());
                true
            })
            .unwrap();
        values
    };
    let values = collect(&solver);
    assert_eq!(values.len(), 4);
    for value in [5, 6, 9, 10] {
        assert!(values.contains(&integer(value)));
    }
    let independent = solver.declare_bitvector(8, info);
    solver.assert(Bvult(Box::new(Var(independent)), Box::new(bits64(0, 8))));
    JOINT_CANDIDATE_VISITS.set(0);
    assert!(collect(&solver).is_empty());
    assert_eq!(JOINT_CANDIDATE_VISITS.get(), 0);

    solver.with_deferred_region_queries(|solver| {
        let guard = Bvult(Box::new(Var(independent)), Box::new(bits64(0, 8)));
        let root = solver.start_transaction_with_guard(Some(guard));
        JOINT_CANDIDATE_VISITS.set(0);
        JOINT_ORDINARY_PREPARATIONS.set(0);
        assert!(collect(solver).is_empty());
        assert_eq!(JOINT_CANDIDATE_VISITS.get(), 0);
        assert_eq!(JOINT_ORDINARY_PREPARATIONS.get(), 0);
        solver.rollback_transaction(root);

        // 守卫的奇偶性约束排除两个候选，普通断言应保持未准备状态。
        let parity = solver.define_const(Bvand(Box::new(Var(x)), Box::new(integer(1))), info);
        let root = solver.start_transaction_with_guard(Some(eq(parity, 2)));
        JOINT_CANDIDATE_VISITS.set(0);
        JOINT_ORDINARY_PREPARATIONS.set(0);
        JOINT_SOURCE_REBUILDS.set(0);
        assert!(collect(solver).is_empty());
        assert_eq!(JOINT_CANDIDATE_VISITS.get(), 4);
        assert_eq!(JOINT_ORDINARY_PREPARATIONS.get(), 0);
        assert_eq!(JOINT_SOURCE_REBUILDS.get(), 0);
        solver.rollback_transaction(root);

        // 首个候选通过活动守卫后，独立假断言应结束整个遍历。
        let flag = solver.declare_const(Ty::Bool, info);
        let root = solver.start_transaction_with_guard(Some(Var(flag)));
        JOINT_CANDIDATE_VISITS.set(0);
        assert!(collect(solver).is_empty());
        assert_eq!(JOINT_CANDIDATE_VISITS.get(), 1);
        solver.rollback_transaction(root);
    });
}

#[test]
fn joint_predicate_rechecks_previous_assignment_before_other_choices() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let first = solver.declare_const(Ty::Bool, info);
    let second = solver.declare_const(Ty::Bool, info);
    let choose = |flag, yes, no| Ite(Box::new(Var(flag)), Box::new(integer(yes)), Box::new(no));
    let size = solver.define_bitvector(choose(first, 1, choose(second, 2, integer(3))), info);
    let all = Bvule(Box::new(Var(size)), Box::new(integer(3)));
    let arm = solver.start_transaction_with_guard(Some(Not(Box::new(Or(Box::new(Var(first)), Box::new(Var(second)))))));
    let prefix = PathConditions::new(&solver).unwrap();
    let mut observed = Vec::new();
    solver
        .combined_values(&prefix, &Var(size), |mut value, _| {
            observed.push(value.finite_bits().unwrap());
            true
        })
        .unwrap();
    assert_eq!(observed, vec![integer(3)]);
    JOINT_CANDIDATE_VISITS.set(0);
    assert!(!solver.finite_domain_predicate_impossible(&all));
    assert_eq!(JOINT_CANDIDATE_VISITS.get(), 1, "优先检查上次未被排除的组合");
    solver.rollback_transaction(arm);
    let other = solver.start_transaction_with_guard(Some(Var(first)));
    assert!(solver.finite_domain_predicate_impossible(&eq(size, 3)));
    assert!(!solver.finite_domain_predicate_impossible(&all));
    solver.rollback_transaction(other);
    let prefix = PathConditions::new(&solver).unwrap();
    observed.clear();
    solver
        .combined_values(&prefix, &Var(size), |mut value, _| {
            observed.push(value.finite_bits().unwrap());
            true
        })
        .unwrap();
    assert_eq!(observed, vec![integer(1), integer(2), integer(3)], "完整枚举的顺序不变");
}

#[test]
fn joint_predicate_does_not_reorder_a_whole_subtree_from_a_partial_assignment() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let [first, second, third] = std::array::from_fn(|_| solver.declare_const(Ty::Bool, info));
    let choose = |flag, yes, no| Ite(Box::new(Var(flag)), Box::new(integer(yes)), Box::new(no));
    let previous = solver.define_bitvector(choose(first, 1, integer(2)), info);
    let size = solver.define_bitvector(choose(first, 1, choose(second, 2, choose(third, 3, integer(4)))), info);
    let arm = solver.start_transaction_with_guard(Some(Var(second)));
    // 首次查询留下 first=false，下一次还需要 second，且 second=false 的子树与守卫矛盾。
    assert!(!solver.finite_domain_predicate_impossible(&eq(previous, 2)));
    JOINT_CANDIDATE_VISITS.set(0);
    assert!(!solver.finite_domain_predicate_impossible(&Neq(Box::new(Var(size)), Box::new(integer(2)))));
    assert_eq!(JOINT_CANDIDATE_VISITS.get(), 1, "部分赋值不应把矛盾子树移到可行组合之前");
    solver.rollback_transaction(arm);
}

#[test]
fn joint_enumeration_shares_rewrites_after_a_full_candidate() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let run = |budget| {
        let mut solver = Solver::<B64>::new(&ctx);
        let input = solver.declare_bitvector(128, info);
        let free = solver.declare_bitvector(128, info);
        solver.assert(Or(Box::new(eq(input, 1)), Box::new(eq(input, 2))));
        let sum = Bvadd(Box::new(Var(input)), Box::new(Var(free)));
        for bound in [7, 8] {
            solver.assert(Bvult(Box::new(sum.clone()), Box::new(integer(bound))));
        }
        let prefix = PathConditions::new(&solver).unwrap();
        arithmetic::JOINT_INITIAL_BUDGET.set(budget);
        SUBGRAPH_REBUILDS.set(0);
        let mut values = Vec::new();
        solver
            .combined_values(&prefix, &Var(input), |mut value, certified| {
                assert!(!certified);
                values.push(value.finite_bits().unwrap());
                true
            })
            .unwrap();
        assert_eq!(values.len(), 2);
        assert!(values.contains(&integer(1)) && values.contains(&integer(2)));
        SUBGRAPH_REBUILDS.get()
    };
    let full = run(None);
    assert!(full > 0);
    // 两个候选的依赖相同，首个候选恰好用完一组替换对和节点额度。
    assert_eq!(run(Some(1 + full / 2)), full, "换候选后仍应只重建一次共享加法");
}

#[test]
fn joint_enumeration_checks_first_rewrite_conflicts_before_source_substitution() {
    configure_tastic(Tactic::Qfaufbv);
    for conflicting_literals in [true, false] {
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = solver.declare_bitvector(128, info);
        let flag = solver.declare_const(Ty::Bool, info);
        let later = solver.declare_bitvector(128, info);
        solver.assert(Or(Box::new(eq(input, 1)), Box::new(eq(input, 2))));
        let when_three = |fact| Or(Box::new(eq(input, 3)), Box::new(fact));
        // 按插入的逆序收窄，先得 p，再得 ¬p 或假，最后才是复杂的后续断言。
        solver.assert(when_three(eq(later, 5)));
        if conflicting_literals {
            solver.assert(when_three(Not(Box::new(Var(flag)))));
        } else {
            let increment = Bvadd(Box::new(Var(input)), Box::new(integer(1)));
            solver.assert(Eq(Box::new(increment), Box::new(integer(4))));
        }
        solver.assert(when_three(Var(flag)));
        let prefix = PathConditions::new(&solver).unwrap();
        JOINT_CANDIDATE_VISITS.set(0);
        JOINT_SOURCE_REBUILDS.set(0);
        AFTER_NARROW.set(0);
        solver.combined_values(&prefix, &Var(input), |_, _| panic!("两个候选都应被排除")).unwrap();
        assert_eq!(JOINT_CANDIDATE_VISITS.get(), 2);
        assert_eq!(JOINT_SOURCE_REBUILDS.get(), 0);
        assert_eq!(AFTER_NARROW.get(), 0);
    }
}

#[test]
fn predicate_projection_shares_symbolic_residuals_without_retranslating_definitions() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let input = solver.declare_bitvector(128, info);
    let other = solver.declare_bitvector(128, info);
    solver.assert(Or(Box::new(eq(input, 1)), Box::new(eq(input, 2))));
    let mut sum = other;
    for _ in 0..32 {
        sum = solver.define_bitvector(Bvadd(Box::new(Var(sum)), Box::new(Var(input))), info);
    }
    solver.assert(eq(sum, 64));
    PROJECT_DEFINITION_TRANSLATIONS.set(0);
    assert!(!solver.finite_domain_predicate_impossible(&eq(input, 2)));
    assert_eq!(PROJECT_DEFINITION_TRANSLATIONS.get(), 0, "原生代入已保留整条符号残余");
    // 合取仍须保留候选相关的矛盾，回滚后不得复用旧结论。
    let arm = solver.start_transaction_with_guard(Some(Not(Box::new(eq(sum, 64)))));
    assert!(solver.finite_domain_predicate_impossible(&eq(input, 2)));
    solver.rollback_transaction(arm);
    assert!(!solver.finite_domain_predicate_impossible(&eq(input, 2)));
}

#[test]
fn boolean_refutation_skips_projection_setup_for_false_candidates() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let input = solver.declare_bitvector(128, loc);
    let flag = solver.declare_const(Ty::Bool, loc);
    solver.assert(Or(Box::new(eq(input, 1)), Box::new(eq(input, 2))));
    let increment = Bvadd(Box::new(Var(input)), Box::new(integer(1)));
    let impossible = Eq(Box::new(increment), Box::new(integer(4)));
    let arm = solver.start_transaction_with_guard(Some(Var(flag)));
    PROJECT_TRANSLATIONS.set(0);
    JOINT_ORDINARY_VISITS.set(0);
    assert!(solver.finite_domain_predicate_impossible(&impossible));
    assert_eq!(PROJECT_TRANSLATIONS.get(), 0, "目标恒假时无需翻译活动守卫");
    assert_eq!(JOINT_ORDINARY_VISITS.get(), 0);
    solver.rollback_transaction(arm);
}

#[test]
fn joint_refutation_uses_the_current_compound_guard_after_rebinding() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let memory = Var(solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), loc));
    let address = Var(solver.declare_bitvector(8, loc));
    let read = Select(Box::new(memory), Box::new(address));
    let compare = |n| Eq(Box::new(read.clone()), Box::new(bits64(n, 8)));
    let fixed = compare(1);
    solver.assert(fixed.clone());

    let arm = solver.start_transaction();
    let flag = solver.define_const(fixed, loc);
    let target =
        Eq(Box::new(Ite(Box::new(Var(flag)), Box::new(integer(7)), Box::new(integer(9)))), Box::new(integer(9)));
    for _ in 0..4 {
        assert!(solver.finite_domain_predicate_impossible(&target));
    }
    assert_eq!(solver.check_sat_with(&target, loc), SmtResult::Unsat);
    solver.rollback_transaction(arm);

    let arm = solver.start_transaction();
    solver.add(Def::DefineConst(flag, compare(2)));
    for _ in 0..4 {
        assert!(!solver.finite_domain_predicate_impossible(&target));
    }
    assert_eq!(solver.check_sat_with(&target, loc), SmtResult::Sat);
    solver.rollback_transaction(arm);
}

#[test]
fn joint_refutation_does_not_retain_candidate_conjunctions() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let input = solver.declare_bitvector(128, info);
    let flag = solver.declare_const(Ty::Bool, info);
    solver.assert(Or(Box::new(eq(input, 1)), Box::new(eq(input, 2))));
    solver.assert(Var(flag));
    let atom = solver.translate_exp(&Var(flag));
    let conjunction = Ast::mk_bool(&context, true).mk_and(&atom);
    assert!(conjunction.cached_structural_bool().is_none());
    arithmetic::JOINT_RESIDUALS.set(Some(Vec::new()));
    assert!(!solver.finite_domain_predicate_impossible(&eq(input, 2)));
    let rows = arithmetic::JOINT_RESIDUALS.take().unwrap();
    assert_eq!(rows.len(), 1);
    assert!(rows[0].starts_with("(and true "));
    assert!(conjunction.cached_structural_bool().is_none(), "候选合取不应留在上下文中");
    let arm = solver.start_transaction_with_guard(Some(Not(Box::new(Var(flag)))));
    assert!(solver.finite_domain_predicate_impossible(&eq(input, 2)));
    solver.rollback_transaction(arm);
    assert!(!solver.finite_domain_predicate_impossible(&eq(input, 2)));
}

#[test]
fn boolean_refutation_keeps_joint_residual_check() {
    configure_tastic(Tactic::Qfaufbv);
    let config = Config::new();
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
    let config = Config::new();
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let input = solver.declare_bitvector(128, info);
    let byte = solver.declare_bitvector(8, info);
    let flag = solver.declare_const(Ty::Bool, info);
    solver.assert(Or(Box::new(eq(input, 1)), Box::new(eq(input, 2))));
    solver.assert(Var(flag));
    let extended = ZeroExtend(120, Box::new(Var(byte)));
    // 正阈值让比较保留到区间判定，零阈值会在翻译时按符号位直接折叠。
    let signed_sum = |rhs| Bvsgt(Box::new(Bvadd(Box::new(extended.clone()), Box::new(rhs))), Box::new(integer(300)));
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
    let config = Config::new();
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
