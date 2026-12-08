use super::*;

fn context() -> Context {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.set_param_value("timeout", "10000");
    Context::new(config)
}

fn counterexample(lhs: Exp<Sym>, rhs: Exp<Sym>) -> Exp<Sym> {
    Exp::Neq(Box::new(lhs), Box::new(rhs))
}

fn member(sym: Sym, values: &[i128]) -> Exp<Sym> {
    values
        .iter()
        .map(|value| Exp::Eq(Box::new(Exp::Var(sym)), Box::new(smt_i128(*value))))
        .reduce(|a, b| Exp::Or(Box::new(a), Box::new(b)))
        .unwrap()
}

fn align_reference(input: Sym, width: u32, alignment: Exp<Sym>) -> Exp<Sym> {
    let input = Box::new(Exp::Var(input));
    let unsigned = match width.cmp(&128) {
        std::cmp::Ordering::Less => Exp::ZeroExtend(128 - width, input),
        std::cmp::Ordering::Equal => *input,
        std::cmp::Ordering::Greater => Exp::Extract(127, 0, input),
    };
    let alignment = Box::new(alignment);
    let quotient = Exp::Bvudiv(Box::new(unsigned), alignment.clone());
    smt_int_to_bits(Exp::Bvmul(alignment, Box::new(quotient)), width)
}

fn align_operators(solver: &Solver<B64>) -> (bool, bool, bool) {
    let (mut and, mut div, mut mul) = (false, false, false);
    for (event, _) in solver.trace().events_with_guards_rev() {
        if let Event::Smt(Def::DefineConst(_, exp), ..) = event {
            for term in exp.subexpressions() {
                and |= matches!(term, Exp::Bvand(..));
                div |= matches!(term, Exp::Bvudiv(..));
                mul |= matches!(term, Exp::Bvmul(..));
            }
        }
    }
    (and, div, mul)
}

#[test]
fn align_bits_symbolic_power_of_two_uses_mask_without_div_mul() -> Result<(), ExecError> {
    let ctx = context();
    let info = SourceLoc::unknown();
    for (width, concrete_alignment) in
        [(64, 8i128), (65, 1 << 65), (96, 1 << 70), (127, 1 << 126), (128, 8), (193, 8), (3, 8)]
    {
        let mut solver = Solver::<B64>::new(&ctx);
        let input = solver.declare_bitvector(width, info);
        if width >= 128 {
            let high = Exp::Extract(width - 1, 127, Box::new(Exp::Var(input)));
            let zeros = smt_zeros(i128::from(width - 127));
            assert!(matches!(
                align_bits(Val::Symbolic(input), Val::I128(concrete_alignment), &mut solver, info),
                Err(ExecError::IntegerConversion(condition, _))
                    if condition == Exp::Eq(Box::new(high.clone()), Box::new(zeros.clone()))
            ));
            solver.assert_eq(high, zeros);
        }
        let result = align_bits(Val::Symbolic(input), Val::I128(concrete_alignment), &mut solver, info)?;
        assert_eq!(length_bits(&result, &mut solver, info)?, width);
        let fits = concrete_alignment.trailing_zeros() < width;
        assert_eq!(align_operators(&solver), (fits, false, false), "位宽 {width}");
        if width == 3 {
            assert_eq!(result, Val::Bits(B64::zeros(width)));
        }
        let mismatch =
            counterexample(smt_value(&result, info)?, align_reference(input, width, smt_i128(concrete_alignment)));
        assert_eq!(
            solver.check_sat_with(&mismatch, info),
            SmtResult::Unsat,
            "位宽 {width}，对齐量 {concrete_alignment}"
        );
    }

    for (width, values, from_ite) in
        [(3, &[4, 8][..], true), (3, &[1, 2, 4, 8][..], false), (6, &[1, 2, 4, 8][..], false)]
    {
        let mut solver = Solver::<B64>::new(&ctx);
        let input = solver.declare_bitvector(width, info);
        let alignment = if from_ite {
            let condition = solver.declare_const(Ty::Bool, info);
            solver.define_const(
                Exp::Ite(Box::new(Exp::Var(condition)), Box::new(smt_i128(4)), Box::new(smt_i128(8))),
                info,
            )
        } else {
            let alignment = solver.declare_const(Ty::BitVec(128), info);
            solver.add(Def::Assert(member(alignment, values)));
            alignment
        };
        let result = align_bits(Val::Symbolic(input), Val::Symbolic(alignment), &mut solver, info)?;
        assert_eq!(length_bits(&result, &mut solver, info)?, width);
        assert_eq!(align_operators(&solver), (true, false, false), "位宽 {width}，候选 {values:?}");
        let outside_domain = Exp::Not(Box::new(member(alignment, values)));
        assert_eq!(solver.check_sat_with(&outside_domain, info), SmtResult::Unsat);
        // 按穷尽候选拆分反证，使参考式中的 128 位除数为字面量。
        for value in values {
            let selected = Exp::Eq(Box::new(Exp::Var(alignment)), Box::new(smt_i128(*value)));
            let mismatch = counterexample(smt_value(&result, info)?, align_reference(input, width, smt_i128(*value)));
            let counterexample = Exp::And(Box::new(selected), Box::new(mismatch));
            assert_eq!(solver.check_sat_with(&counterexample, info), SmtResult::Unsat, "位宽 {width}，对齐量 {value}");
        }
    }
    Ok(())
}

#[test]
fn align_bits_non_power_of_two_preserves_original_semantics() -> Result<(), ExecError> {
    let ctx = context();
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let width = 5;
    let input = solver.declare_bitvector(width, info);
    let alignment = solver.declare_const(Ty::BitVec(128), info);
    let active = solver.start_transaction_with_guard(Some(member(alignment, &[2, 4])));
    align_bits(Val::Symbolic(input), Val::Symbolic(alignment), &mut solver, info)?;
    solver.rollback_transaction(active);
    align_bits(Val::Symbolic(input), Val::Symbolic(alignment), &mut solver, info)?;
    assert_eq!(align_operators(&solver), (false, true, true), "撤销臂守卫后对齐量没有有限域");
    solver.add(Def::Assert(member(alignment, &[2, 3, 4])));

    let result = align_bits(Val::Symbolic(input), Val::Symbolic(alignment), &mut solver, info)?;
    assert_eq!(align_operators(&solver), (false, true, true));
    let mismatch = counterexample(smt_value(&result, info)?, align_reference(input, width, Exp::Var(alignment)));
    assert_eq!(solver.check_sat_with(&mismatch, info), SmtResult::Unsat);

    let mut solver = Solver::<B64>::new(&ctx);
    let input = solver.declare_bitvector(width, info);
    let result = align_bits(Val::Symbolic(input), Val::I128(0), &mut solver, info)?;
    assert_eq!(align_operators(&solver), (false, true, true));
    assert_eq!(
        solver.check_sat_with(&counterexample(smt_value(&result, info)?, smt_zeros(i128::from(width))), info),
        SmtResult::Unsat
    );
    assert_eq!(align_bits(Val::Bits(B64::zeros(0)), Val::I128(8), &mut solver, info)?, Val::Bits(B64::zeros(0)));
    Ok(())
}

#[test]
fn ediv_and_emod_i128_power_of_two_use_ashr_and_mask() -> Result<(), ExecError> {
    let ctx = context();
    let info = SourceLoc::unknown();
    for divisor in [1, 2, 4, 8, 1 << 62, 1 << 126] {
        let mut solver = Solver::<B64>::new(&ctx);
        let input = solver.declare_const(Ty::BitVec(128), info);
        let x = Box::new(Exp::Var(input));
        let d = Box::new(smt_i128(divisor));
        let trunc_quotient = Box::new(Exp::Bvsdiv(x.clone(), d.clone()));
        let trunc_remainder = Box::new(Exp::Bvsrem(x.clone(), d.clone()));
        let needs_correction = Box::new(Exp::Bvslt(trunc_remainder.clone(), Box::new(smt_i128(0))));
        // 参考式沿用原定义对正除数的负余数校正。
        let quotient_reference = Exp::Ite(
            needs_correction.clone(),
            Box::new(Exp::Bvsub(trunc_quotient.clone(), Box::new(smt_i128(1)))),
            trunc_quotient,
        );
        let remainder_reference =
            Exp::Ite(needs_correction, Box::new(Exp::Bvadd(trunc_remainder.clone(), d)), trunc_remainder);

        let quotient = ediv_int(Val::Symbolic(input), Val::I128(divisor), &mut solver, info)?;
        let remainder = emod_int(Val::Symbolic(input), Val::I128(divisor), &mut solver, info)?;
        let mut definitions = solver.trace().events_with_guards_rev().filter_map(|(event, _)| match event {
            Event::Smt(Def::DefineConst(_, exp), ..) => Some(exp),
            _ => None,
        });
        let remainder_exp = definitions.next().unwrap();
        let quotient_exp = definitions.next().unwrap();
        if divisor == 1 {
            assert_eq!(quotient_exp, x.as_ref());
            assert_eq!(remainder_exp, &smt_i128(0));
        } else {
            assert!(matches!(quotient_exp, Exp::Bvashr(..)) && matches!(remainder_exp, Exp::Bvand(..)));
        }
        assert!([quotient_exp, remainder_exp]
            .into_iter()
            .flat_map(Exp::subexpressions)
            .all(|term| !matches!(term, Exp::Bvsdiv(..) | Exp::Bvsrem(..))));
        drop(definitions);
        let mismatch = counterexample(smt_value(&quotient, info)?, quotient_reference);
        assert_eq!(solver.check_sat_with(&mismatch, info), SmtResult::Unsat, "除数 {divisor} 的商");
        let mismatch = counterexample(smt_value(&remainder, info)?, remainder_reference);
        assert_eq!(solver.check_sat_with(&mismatch, info), SmtResult::Unsat, "除数 {divisor} 的余数");
    }

    let mut solver = Solver::<B64>::new(&ctx);
    let input = solver.declare_const(Ty::BitVec(128), info);
    let quotient = ediv_int(Val::Symbolic(input), Val::I128(0), &mut solver, info)?;
    let remainder = emod_int(Val::Symbolic(input), Val::I128(0), &mut solver, info)?;
    // 有符号除零返回符号相关的 1 或 -1。原定义还会对负余数把商加 1。
    let negative = Exp::Bvslt(Box::new(Exp::Var(input)), Box::new(smt_i128(0)));
    let quotient_reference = Exp::Ite(Box::new(negative), Box::new(smt_i128(2)), Box::new(smt_i128(-1)));
    let mismatch = counterexample(smt_value(&quotient, info)?, quotient_reference);
    assert_eq!(solver.check_sat_with(&mismatch, info), SmtResult::Unsat);
    let mismatch = counterexample(smt_value(&remainder, info)?, Exp::Var(input));
    assert_eq!(solver.check_sat_with(&mismatch, info), SmtResult::Unsat);
    Ok(())
}
