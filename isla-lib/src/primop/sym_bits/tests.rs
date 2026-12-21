use super::*;
use crate::bitvector::b129::B129;
use crate::bitvector::b64::B64;
use crate::ir::RETURN;
use crate::smt::{checkpoint, Config, Context};

#[test]
fn write_arguments_share_only_the_proven_length() {
    fn check<B: BV>() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = solver.declare_bitvector(128, info);
        solver.assert(binary(
            Exp::Or,
            binary(Exp::Eq, Exp::Var(input), int(8)),
            binary(Exp::Eq, Exp::Var(input), int(9)),
        ));
        let mask = solver.declare_bitvector(128, info);
        solver.assert(binary(
            Exp::Or,
            binary(Exp::Eq, Exp::Var(mask), int(10)),
            binary(Exp::Eq, Exp::Var(mask), int(12)),
        ));
        let len = solver.define_const(binary(Exp::Bvand, Exp::Var(input), Exp::Var(mask)), info);
        let first = solver.declare_bitvector(16, info);
        let last = solver.declare_bitvector(32, info);
        let field = crate::ir::Name::from_u32(1800);
        let request = Val::Struct(
            [(field, Val::Ctor(field, Box::new(Val::SymBits { data: first, len, cap: 16 })))].into_iter().collect(),
        );
        let mut args =
            [request, Val::I128(64), Val::Bits(B::zeros(64)), Val::Unit, Val::SymBits { data: last, len, cap: 32 }];
        let calls = CONCRETE_LENGTH_CALLS.get();
        let projections = Solver::<B>::test_domain_projections();
        assert!(!solver.has_stashed_model());
        concretize_args(&mut args, &mut solver, info).unwrap();
        assert!(solver.has_stashed_model());
        assert_eq!((CONCRETE_LENGTH_CALLS.get() - calls, Solver::<B>::test_domain_projections() - projections), (1, 1));
        let Val::Struct(fields) = &args[0] else { panic!() };
        let Val::Ctor(_, payload) = &fields[&field] else { panic!() };
        for (value, data) in [(payload.as_ref(), first), (&args[4], last)] {
            let Val::Symbolic(actual) = value else { panic!() };
            assert_eq!(solver.length(*actual), Some(8));
            let expected = Exp::Extract(7, 0, Box::new(Exp::Var(data)));
            assert_eq!(solver.check_sat_with(&binary(Exp::Neq, Exp::Var(*actual), expected), info), SmtResult::Unsat);
        }
    }
    check::<B64>();
    check::<B129>();
}

#[test]
fn shared_length_is_certified_again_after_rollback() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let flag = solver.declare_const(Ty::Bool, info);
    let len = solver.define_const(choose(Exp::Var(flag), int(8), int(16)), info);
    let data = solver.declare_bitvector(16, info);
    let original = Val::SymBits { data, len, cap: 16 };
    for (guard, width) in [(Exp::Var(flag), 8), (Exp::Not(Box::new(Exp::Var(flag))), 16)] {
        let tx = solver.start_transaction_with_guard(Some(guard));
        let mut args = [original.clone(), original.clone()];
        let calls = CONCRETE_LENGTH_CALLS.get();
        concretize_args(&mut args, &mut solver, info).unwrap();
        assert_eq!(CONCRETE_LENGTH_CALLS.get() - calls, 1);
        for value in args {
            assert_eq!(length_bits(&value, &mut solver, info).unwrap(), width);
        }
        solver.rollback_transaction(tx);
    }
    assert!(matches!(concretize_args(&mut [original], &mut solver, info),
        Err(ExecError::SymbolicNatural { symbol, .. }) if symbol == len));
}

#[test]
#[should_panic(expected = "符号长度超过容量")]
fn shared_write_length_checks_the_second_capacity() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let len = solver.define_const(int(8), info);
    let mut args = [16, 4].map(|cap| Val::SymBits { data: solver.declare_bitvector(cap, info), len, cap });
    concretize_args(&mut args, &mut solver, info).unwrap();
}

fn write_subrange<B: BV>(args: &[Val<B>], solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let mut frame = LocalFrame::new(RETURN, &[], &crate::ir::Ty::Unit, None, &[]);
    vector_update_subrange(args.to_vec(), solver, &mut frame, info)
}

fn assert_symbolic_update_equivalent<B: BV>(length: u32, index_width: u32) -> Result<(), ExecError> {
    let info = SourceLoc::unknown();
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let oracle_context = Context::new(Config::new());
    let mut solver = Solver::<B>::new(&context);
    let lengths = [0, 8, 16, 32, 64, length];
    let cap = length + 8;
    let choice = solver.declare_const(Ty::BitVec(3), info);
    solver.assert(binary(Exp::Bvult, Exp::Var(choice), bits64(lengths.len() as u64, 3)));
    let raw = solver.declare_bitvector(cap, info);
    let mut len = int(0);
    let mut data = zero(cap);
    for (tag, width) in lengths.into_iter().enumerate().skip(1) {
        let selected = binary(Exp::Eq, Exp::Var(choice), bits64(tag as u64, 3));
        len = choose(selected.clone(), int(width), len);
        data = choose(
            selected,
            Exp::ZeroExtend(cap - width, Box::new(Exp::Extract(width - 1, 0, Box::new(Exp::Var(raw))))),
            data,
        );
    }
    let len = solver.define_const(len, info);
    let data = solver.define_bitvector(data, info);
    let offset = solver.declare_const(Ty::BitVec(3), info);
    let index = solver.define_const(
        choose(
            binary(Exp::Eq, Exp::Var(len), int(length)),
            smt_u64_width(0, index_width),
            Exp::ZeroExtend(index_width - 3, Box::new(Exp::Var(offset))),
        ),
        info,
    );
    let concrete_target = Val::Bits(B::ones(length));
    let symbolic_target = Val::Symbolic(solver.declare_bitvector(length, info));
    for target in [concrete_target, symbolic_target] {
        // 原语从写入值取位宽，此处特意给出与写入范围无关的高端点。
        let args = [target, Val::I128(-99), Val::Symbolic(index), Val::SymBits { data, len, cap }];
        assert!(supports_variadic(vector_update_subrange, &args, &solver));
        for (slot, value) in [
            (0, Val::MixedBits(vec![BitsSegment::Concrete(B::ones(length)), BitsSegment::Symbolic(data)])),
            (1, args[3].clone()),
            (2, Val::I128(0)),
            (3, Val::Bits(B::ones(length))),
            (
                3,
                Val::Guarded(
                    solver.declare_const(Ty::Bool, info),
                    Box::new((args[3].clone(), Val::Bits(B::ones(length)))),
                ),
            ),
        ] {
            let mut unsupported = args.clone();
            unsupported[slot] = value;
            assert!(!supports_variadic(vector_update_subrange, &unsupported, &solver), "操作数 {slot}");
        }
        let before = CONCRETE_LENGTH_CALLS.with(std::cell::Cell::get);
        let actual = write_subrange(&args, &mut solver, info);
        assert_eq!(CONCRETE_LENGTH_CALLS.with(std::cell::Cell::get), before, "符号写入不得具体化位宽");
        let actual = actual?;
        assert_eq!(length_bits(&actual, &mut solver, info)?, length);
        let point = checkpoint(&mut solver);
        for (tag, width) in lengths.into_iter().enumerate() {
            for low in 0..=if width == length { 0 } else { 7 } {
                let mut oracle = Solver::from_checkpoint(&oracle_context, point.clone());
                oracle.assert(binary(Exp::Eq, Exp::Var(choice), bits64(tag as u64, 3)));
                oracle.assert(binary(Exp::Eq, Exp::Var(index), smt_u64_width(low, index_width)));
                assert_eq!(oracle.check_sat(info), SmtResult::Sat);
                let mut fixed = args.clone();
                concretize(&mut fixed[3], &mut oracle, info)?;
                let expected = write_subrange(&fixed, &mut oracle, info)?;
                let different = binary(Exp::Neq, smt_value(&actual, info)?, smt_value(&expected, info)?);
                assert_eq!(oracle.check_sat_with(&different, info), SmtResult::Unsat, "位宽 {width}，低端点 {low}");
            }
        }
    }
    Ok(())
}

fn assert_symbolic_update_bounds<B: BV>(length: u32, index_width: u32) -> Result<(), ExecError> {
    let info = SourceLoc::unknown();
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let oracle_context = Context::new(Config::new());
    // 过宽索引的低位全零，先截断会把非法索引当作合法位置。
    let overwide_index = if index_width == 64 { smt_i64(1 << 32) } else { smt_i128(1 << 64) };
    let negative_index = if index_width == 64 { smt_i64(-1) } else { smt_i128(-1) };
    for (width, bad_width, bad_index) in [
        (0, 0, overwide_index.clone()),
        (8, 8, negative_index),
        (0, 0, smt_u64_width(u64::from(length) + 1, index_width)),
        (length, length + 1, smt_u64_width(0, index_width)),
    ] {
        let mut solver = Solver::<B>::new(&context);
        let guard = solver.declare_const(Ty::Bool, info);
        let len = solver.define_const(choose(Exp::Var(guard), int(width), int(bad_width)), info);
        let cap = length + 1;
        let data = solver.define_bitvector(zero(cap), info);
        let low = if width == 0 { length } else { length - width };
        let index =
            solver.define_const(choose(Exp::Var(guard), smt_u64_width(u64::from(low), index_width), bad_index), info);
        let args = [Val::Bits(B::ones(length)), Val::I128(-99), Val::Symbolic(index), Val::SymBits { len, data, cap }];
        let before = CONCRETE_LENGTH_CALLS.with(std::cell::Cell::get);
        let actual = write_subrange(&args, &mut solver, info);
        assert_eq!(CONCRETE_LENGTH_CALLS.with(std::cell::Cell::get), before, "检查边界不得具体化位宽");
        let Err(ExecError::RetryCondition(valid, _)) = actual else {
            panic!("混合合法和非法输入必须按范围条件重试，实际为 {actual:?}");
        };
        assert_eq!(solver.check_sat_with(&binary(Exp::Neq, valid, Exp::Var(guard)), info), SmtResult::Unsat);
        let point = checkpoint(&mut solver);
        for legal in [true, false] {
            let mut oracle = Solver::from_checkpoint(&oracle_context, point.clone());
            oracle.assert(binary(Exp::Eq, Exp::Var(guard), Exp::Bool(legal)));
            let actual = write_subrange(&args, &mut oracle, info);
            let mut fixed = args.clone();
            concretize(&mut fixed[3], &mut oracle, info)?;
            let expected = write_subrange(&fixed, &mut oracle, info);
            if legal {
                let different = binary(Exp::Neq, smt_value(&actual?, info)?, smt_value(&expected?, info)?);
                assert_eq!(oracle.check_sat_with(&different, info), SmtResult::Unsat);
            } else {
                for result in [actual, expected] {
                    assert!(matches!(result, Err(ExecError::OutOfBounds("vector_update"))), "{result:?}");
                }
            }
        }
        let tx = solver.start_transaction();
        solver.with_deferred_region_queries(|solver| {
            crate::smt::reset_path_smt_stats();
            assert!(write_subrange(&args, solver, info).is_ok());
            assert_eq!(crate::smt::path_smt_stats().calls, 0, "延后模式在退出前不查询 SMT");
            assert_eq!(solver.check_deferred_assertions(info), Some(SmtResult::Sat), "出口义务保留越界反例");
        });
        solver.rollback_transaction(tx);
    }
    Ok(())
}

#[test]
fn update_subrange_preserves_correlated_symbolic_lengths() {
    fn check<B: BV>() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B>::new(&ctx);
        let wide = solver.declare_const(Ty::Bool, info);
        let len = solver.define_const(choose(Exp::Var(wide), int(24), int(8)), info);
        let data = solver.define_bitvector(choose(Exp::Var(wide), bits64(0xabcdef, 24), bits64(0xef, 24)), info);
        let target = Val::<B>::SymBits { len, data, cap: 24 };
        let size = solver.define_const(choose(Exp::Var(wide), int(16), int(8)), info);
        let payload = solver.define_bitvector(choose(Exp::Var(wide), bits64(0x1234, 16), bits64(0x56, 16)), info);
        let update = Val::SymBits { len: size, data: payload, cap: 16 };
        let offset = solver.define_const(choose(Exp::Var(wide), int(8), int(0)), info);
        for (index, expected) in [(Val::I128(0), 0xab1234), (Val::Symbolic(offset), 0x1234ef)] {
            let args = [target.clone(), Val::I128(-99), index, update.clone()];
            assert!(supports_variadic(vector_update_subrange, &args, &solver));
            let before = CONCRETE_LENGTH_CALLS.get();
            let result = write_subrange(&args, &mut solver, info).unwrap();
            assert_eq!(CONCRETE_LENGTH_CALLS.get(), before);
            let Val::SymBits { len: actual, data, cap } = result else { panic!() };
            assert_eq!((actual, cap), (len, 24));
            let expected = choose(Exp::Var(wide), bits64(expected, 24), bits64(0x56, 24));
            assert_eq!(solver.check_sat_with(&binary(Exp::Neq, Exp::Var(data), expected), info), SmtResult::Unsat);
        }
        // 写入长度超过实际长度时必须报错，即使仍在承载容量内。
        solver.assert(Exp::Not(Box::new(Exp::Var(wide))));
        let invalid = [target, Val::I128(15), Val::I64(8), update];
        assert!(matches!(write_subrange(&invalid, &mut solver, info), Err(ExecError::OutOfBounds("vector_update"))));
    }
    check::<B64>();
    check::<B129>();
}

#[test]
fn symbolic_update_subrange_b64() -> Result<(), ExecError> {
    assert_symbolic_update_equivalent::<B64>(64, 64)?;
    assert_symbolic_update_bounds::<B64>(64, 64)
}

#[test]
fn symbolic_update_subrange_b129() -> Result<(), ExecError> {
    assert_symbolic_update_equivalent::<B129>(129, 128)?;
    assert_symbolic_update_bounds::<B129>(129, 128)
}

#[test]
fn same_width_operations_reject_unequal_operands() {
    let info = SourceLoc::unknown();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let choice = solver.declare_const(Ty::Bool, info);
    let len = solver.define_const(choose(Exp::Var(choice), int(2), int(3)), info);
    let data = solver.define_bitvector(zero(3), info);
    let symbolic = solver.declare_bitvector(2, info);
    let mixed = Val::MixedBits(vec![BitsSegment::Symbolic(symbolic), BitsSegment::Concrete(B64::BIT_ZERO)]);
    let narrow = Val::Bits(B64::BIT_ZERO);
    let operations: [(&str, Binary<B64>); 7] = [
        ("and_bits", and_bits),
        ("or_bits", or_bits),
        ("xor_bits", xor_bits),
        ("add_bits", add_bits),
        ("sub_bits", sub_bits),
        ("eq_bits", eq_bits),
        ("neq_bits", neq_bits),
    ];
    for (name, op) in operations {
        let error_message = format!("{name} 的长度或范围无效");
        for wide in
            [Val::Bits(B64::zeros(3)), Val::Symbolic(symbolic), mixed.clone(), Val::SymBits { data, len, cap: 3 }]
        {
            for (left, right) in [(wide.clone(), narrow.clone()), (narrow.clone(), wide)] {
                let result = op(left, right, &mut solver, info);
                assert!(matches!(&result, Err(ExecError::Type(message, _)) if *message == error_message), "{result:?}");
            }
        }
    }
}

#[test]
fn symbolic_length_keeps_range_errors_and_zero_padded_slice() -> Result<(), ExecError> {
    let info = SourceLoc::unknown();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let choice = solver.declare_const(Ty::Bool, info);
    let len = solver.define_const(choose(Exp::Var(choice), int(2), int(3)), info);
    let data = solver.define_bitvector(bits64(0b11, 3), info);
    for bits in [Val::Bits(B64::new(0b11, 2)), Val::SymBits { data, len, cap: 3 }] {
        for extend in [zero_extend as Binary<B64>, sign_extend] {
            assert!(matches!(extend(bits.clone(), Val::I128(1), &mut solver, info), Err(ExecError::Type(..))));
        }
        for (high, low) in [(0, -1), (0, 1), (3, 0)] {
            let result = subrange_internal(bits.clone(), Val::I128(high), Val::I128(low), &mut solver, info);
            assert!(matches!(result, Err(ExecError::Type(..))), "{result:?}");
        }
        let padded = slice_internal(bits, Val::I128(1), Val::I128(4), &mut solver, info)?;
        assert_eq!(length_bits(&padded, &mut solver, info)?, 4);
        let wrong = binary(Exp::Neq, smt_value(&padded, info)?, bits64(1, 4));
        assert_eq!(solver.check_sat_with(&wrong, info), SmtResult::Unsat);
    }

    let length = solver.define_const(choose(Exp::Var(choice), int(2), smt_i128(-1)), info);
    let Err(ExecError::RetryCondition(valid, _)) = zeros(Val::Symbolic(length), &mut solver, info) else {
        panic!("有负长度和合法长度时必须按范围条件重试");
    };
    assert_eq!(solver.check_sat_with(&binary(Exp::Neq, valid, Exp::Var(choice)), info), SmtResult::Unsat);
    Ok(())
}

#[test]
fn signed_and_unsigned_conversion_at_128_and_129_bits() -> Result<(), ExecError> {
    let info = SourceLoc::unknown();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let min = B129::from_u128(1 << 127, 128);
    let max = i128::MAX as u128;
    let cases = [
        (B129::from_u128(max, 128), Some(i128::MAX), Some(i128::MAX)),
        (min, Some(i128::MIN), None),
        (B129::from_u128(max, 129), Some(i128::MAX), Some(i128::MAX)),
        (min.sign_extend(129), Some(i128::MIN), None),
        (min.zero_extend(129), None, None),
        (B129::zeros(129).set_slice(128, B129::BIT_ONE), None, None),
    ];
    for (bits, signed, unsigned) in cases {
        let mut solver = Solver::<B129>::new(&context);
        let choice = solver.declare_const(Ty::Bool, info);
        let len = solver.define_const(choose(Exp::Var(choice), int(bits.len()), int(0)), info);
        let data = solver.define_bitvector(choose(Exp::Var(choice), smt_sbits(bits), zero(bits.len())), info);
        solver.assert(Exp::Var(choice));
        for input in [Val::Bits(bits), Val::SymBits { data, len, cap: bits.len() }] {
            for (convert, expected) in [(sail_signed as Unary<B129>, signed), (sail_unsigned, unsigned)] {
                let result = convert(input.clone(), &mut solver, info);
                match expected {
                    Some(expected) => {
                        let wrong = binary(Exp::Neq, smt_value(&result?, info)?, smt_i128(expected));
                        assert_eq!(solver.check_sat_with(&wrong, info), SmtResult::Unsat, "{input:?}");
                    }
                    None => assert!(matches!(result, Err(ExecError::Overflow)), "{input:?} {result:?}"),
                }
            }
        }
    }
    Ok(())
}

#[test]
fn sym_bits_primitive_equivalence() -> Result<(), ExecError> {
    let info = SourceLoc::unknown();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let oracle_context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let choice = solver.declare_bitvector(2, info);
    let len = solver.define_const(Exp::ZeroExtend(126, Box::new(Exp::Var(choice))), info);
    let make_input = |solver: &mut Solver<B64>| {
        let raw = solver.declare_bitvector(3, info);
        let data = (1..=3).fold(smt_zeros(3), |rest, width| {
            let fixed = if width == 3 {
                Exp::Var(raw)
            } else {
                Exp::ZeroExtend(3 - width, Box::new(Exp::Extract(width - 1, 0, Box::new(Exp::Var(raw)))))
            };
            Exp::Ite(
                Box::new(Exp::Eq(Box::new(Exp::Var(len)), Box::new(smt_i128(i128::from(width))))),
                Box::new(fixed),
                Box::new(rest),
            )
        });
        let data = solver.define_bitvector(data, info);
        (Val::SymBits { data, len, cap: 3 }, raw)
    };
    let (a, raw_a) = make_input(&mut solver);
    let (b, raw_b) = make_input(&mut solver);
    let shift = solver.define_const(Exp::Bvsub(Box::new(Exp::Var(len)), Box::new(smt_i128(2))), info);
    let results = |s: &mut Solver<B64>,
                   a: Val<B64>,
                   b: Val<B64>,
                   n: Val<B64>,
                   shift: Val<B64>,
                   subrange_source,
                   subrange_high: Val<B64>| {
        let fixed = Val::Bits(B64::new(0b101, 3));
        Ok::<_, ExecError>(vec![
            ("zeros", zeros(n.clone(), s, info)?),
            ("ones", ones(n.clone(), s, info)?),
            ("not_bits", not_bits(a.clone(), s, info)?),
            ("zero_extend", zero_extend(a.clone(), Val::I128(4), s, info)?),
            ("sign_extend", sign_extend(a.clone(), Val::I128(4), s, info)?),
            ("zero_extend_dynamic", zero_extend(Val::Bits(B64::zeros(0)), n.clone(), s, info)?),
            ("sign_extend_dynamic", sign_extend(Val::Bits(B64::new(1, 1)), subrange_high.clone(), s, info)?),
            ("sail_truncate", sail_truncate(fixed.clone(), n.clone(), s, info)?),
            ("sail_truncateLSB", sail_truncate_lsb(fixed.clone(), n.clone(), s, info)?),
            ("slice", slice_internal(a.clone(), Val::I128(1), subrange_high.clone(), s, info)?),
            ("subrange", subrange_internal(subrange_source, n.clone(), Val::I128(0), s, info)?),
            ("append", append(a.clone(), b.clone(), s, info)?),
            ("and_bits", and_bits(a.clone(), b.clone(), s, info)?),
            ("or_bits", or_bits(a.clone(), b.clone(), s, info)?),
            ("xor_bits", xor_bits(a.clone(), b.clone(), s, info)?),
            ("add_bits", add_bits(a.clone(), b.clone(), s, info)?),
            ("sub_bits", sub_bits(a.clone(), b.clone(), s, info)?),
            ("add_bits_int", add_bits_int(a.clone(), Val::I128(-1), s, info)?),
            ("sub_bits_int", sub_bits_int(a.clone(), Val::I128(1), s, info)?),
            ("eq_bits", eq_bits(a.clone(), b.clone(), s, info)?),
            ("neq_bits", neq_bits(a.clone(), b.clone(), s, info)?),
            ("shiftl", shiftl(a.clone(), shift.clone(), s, info)?),
            ("shiftr", shiftr(a.clone(), shift.clone(), s, info)?),
            ("arith_shiftr", arith_shiftr(a.clone(), shift, s, info)?),
            ("shift_bits_left", shift_bits_left(a.clone(), b.clone(), s, info)?),
            ("shift_bits_right", shift_bits_right(a.clone(), b, s, info)?),
            ("length", length(a.clone(), s, info)?),
            ("unsigned", sail_unsigned(a.clone(), s, info)?),
            ("signed", sail_signed(a, s, info)?),
        ])
    };
    let n_plus_one = solver.define_const(Exp::Bvadd(Box::new(Exp::Var(len)), Box::new(smt_i128(1))), info);
    let actual = results(
        &mut solver,
        a,
        b,
        Val::Symbolic(len),
        Val::Symbolic(shift),
        Val::Bits(B64::new(0b1101, 4)),
        Val::Symbolic(n_plus_one),
    )?;
    assert!(matches!(actual[0].1, Val::SymBits { cap: 3, .. }));
    assert!(matches!(actual[3].1, Val::Symbolic(_)));
    let point = checkpoint(&mut solver);
    for width in 0..=3 {
        // 参照只接收定长位向量和具体整数，因此独立执行各原语的定长实现。
        let mut oracle = Solver::from_checkpoint(&oracle_context, point.clone());
        oracle.assert(Exp::Eq(Box::new(Exp::Var(len)), Box::new(smt_i128(i128::from(width)))));
        let fixed = |raw, s: &mut Solver<B64>| {
            if width == 0 {
                Val::Bits(B64::zeros(0))
            } else {
                Val::Symbolic(s.define_bitvector(Exp::Extract(width - 1, 0, Box::new(Exp::Var(raw))), info))
            }
        };
        let a = fixed(raw_a, &mut oracle);
        let b = fixed(raw_b, &mut oracle);
        let expected = results(
            &mut oracle,
            a,
            b,
            Val::I128(i128::from(width)),
            Val::I128(i128::from(width) - 2),
            Val::Bits(B64::new(0b1101, 4)),
            Val::I128(i128::from(width) + 1),
        )?;
        for ((name, actual), (_, expected)) in actual.iter().zip(expected) {
            assert!(!is_dynamic(&expected), "{name} 的参照必须保持定长");
            let comparison = match *name {
                "length" | "signed" | "unsigned" | "eq_bits" | "neq_bits" => {
                    Exp::Eq(Box::new(smt_value(actual, info)?), Box::new(smt_value(&expected, info)?))
                }
                _ => match actual {
                    Val::SymBits { data, len, cap } => {
                        let width = length_bits(&expected, &mut oracle, info)?;
                        let expected = if width == 0 {
                            smt_zeros(i128::from(*cap))
                        } else if width < *cap {
                            Exp::ZeroExtend(*cap - width, Box::new(smt_value(&expected, info)?))
                        } else {
                            assert_eq!(width, *cap);
                            smt_value(&expected, info)?
                        };
                        Exp::And(
                            Box::new(Exp::Eq(Box::new(Exp::Var(*len)), Box::new(smt_i128(i128::from(width))))),
                            Box::new(Exp::Eq(Box::new(Exp::Var(*data)), Box::new(expected))),
                        )
                    }
                    actual => {
                        let width = length_bits(actual, &mut oracle, info)?;
                        assert_eq!(width, length_bits(&expected, &mut oracle, info)?);
                        if width == 0 {
                            Exp::Bool(true)
                        } else {
                            Exp::Eq(Box::new(smt_value(actual, info)?), Box::new(smt_value(&expected, info)?))
                        }
                    }
                },
            };
            let result = oracle.check_sat_with(&Exp::Not(Box::new(comparison)), info);
            assert_eq!(result, SmtResult::Unsat, "{name}, 输入宽度 {width}");
        }
    }
    Ok(())
}

#[test]
fn sym_bits_merge_and_constant_collapse() -> Result<(), ExecError> {
    let info = SourceLoc::unknown();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let condition = solver.declare_const(Ty::Bool, info);
    let a = Val::Bits(B64::new(1, 2));
    let b = Val::Bits(B64::new(7, 3));
    let merged = merge_val_mode::<_, true>(condition, &a, &b, &mut solver, info)?;
    assert!(matches!(merged, Val::SymBits { cap: 3, .. }), "{merged:?}");
    let third = solver.declare_const(Ty::Bool, info);
    let empty = Val::Bits(B64::zeros(0));
    let merged = merge_val_mode::<_, true>(third, &merged, &empty, &mut solver, info)?;
    let Val::SymBits { len, data, cap: 3 } = merged else {
        panic!("三个候选应保存为一个值");
    };
    for (select_third, select_left, expected_len, expected_data) in
        [(true, true, 2, 1), (true, false, 3, 7), (false, false, 0, 0)]
    {
        let mut check = Solver::from_checkpoint(&context, checkpoint(&mut solver));
        check.assert(binary(Exp::Eq, Exp::Var(third), Exp::Bool(select_third)));
        check.assert(binary(Exp::Eq, Exp::Var(condition), Exp::Bool(select_left)));
        assert_eq!(check.check_sat(info), SmtResult::Sat);
        assert_eq!(check.check_sat_with(&binary(Exp::Neq, Exp::Var(len), int(expected_len)), info), SmtResult::Unsat);
        assert_eq!(
            check.check_sat_with(&binary(Exp::Neq, Exp::Var(data), bits64(expected_data, 3)), info),
            SmtResult::Unsat
        );
    }
    let complement = solver.define_const(binary(Exp::Bvsub, int(3), Exp::Var(len)), info);
    let rest = zeros(Val::Symbolic(complement), &mut solver, info)?;
    let joined = append(Val::SymBits { len, data, cap: 3 }, rest, &mut solver, info)?;
    assert!(matches!(joined, Val::Symbolic(sym) if solver.length(sym) == Some(3)), "{joined:?}");
    Ok(())
}

#[test]
fn vector_access_preserves_symbolic_element_width() -> Result<(), ExecError> {
    configure_tastic(Tactic::Qfaufbv);
    let info = SourceLoc::unknown();
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let choice = solver.declare_const(Ty::Bool, info);
    let len = solver.define_const(choose(Exp::Var(choice), int(1), int(8)), info);
    let data = solver.define_bitvector(bits64(1, 8), info);
    let element = Val::SymBits { data, len, cap: 8 };
    let vector = Val::Vector(vec![element.clone(), element.clone()]);
    let args = [vector.clone(), Val::I128(1)];
    assert!(supports_binary(vector_access, &args));
    let before = CONCRETE_LENGTH_CALLS.with(std::cell::Cell::get);
    let actual = vector_access(vector, Val::I128(1), &mut solver, info)?;
    assert_eq!(actual, element);
    assert_eq!(CONCRETE_LENGTH_CALLS.with(std::cell::Cell::get), before);
    Ok(())
}

#[test]
fn vector_access_uses_known_lower_bound_without_resolving_length() -> Result<(), ExecError> {
    configure_tastic(Tactic::Qfaufbv);
    let info = SourceLoc::unknown();
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let solver = &mut solver;
    let data = solver.declare_bitvector(16, info);
    let len = solver.declare_const(Ty::BitVec(128), info);
    let bits = Val::SymBits { data, len, cap: 16 };
    let index = Val::I128(0);
    let args = [bits.clone(), index.clone()];
    let before = CONCRETE_LENGTH_CALLS.with(std::cell::Cell::get);
    solver.assert(binary(Exp::Bvule, Exp::Var(len), int(16)));
    let lower_bound = binary(Exp::Bvsle, int(8), Exp::Var(len));
    let arm = solver.start_transaction_with_guard(Some(lower_bound));
    assert!(supports_binary(vector_access::<B64>, &args));
    let actual = vector_access(bits.clone(), index.clone(), solver, info)?;
    assert_eq!(length_bits(&actual, solver, info)?, 1);
    assert_eq!(CONCRETE_LENGTH_CALLS.with(std::cell::Cell::get), before);
    let expected = Exp::Extract(0, 0, Box::new(Exp::Var(data)));
    let different = binary(Exp::Neq, expected, smt_value(&actual, info)?);
    assert_eq!(solver.check_sat_with(&different, info), SmtResult::Unsat);
    assert!(matches!(
        vector_access(bits.clone(), Val::I128(-1), solver, info),
        Err(ExecError::OutOfBounds("vector_access"))
    ));
    assert!(matches!(vector_access(bits.clone(), Val::I128(8), solver, info), Err(ExecError::RetryCondition(..))));
    solver.rollback_transaction(arm);
    assert!(supports_binary(vector_access, &args));
    assert!(matches!(
        concretize(&mut bits.clone(), solver, info),
        Err(ExecError::SymbolicNatural { operation: LENGTH_BOUNDARY, .. }),
    ));
    Ok(())
}

#[test]
fn ordinary_vector_store_preserves_each_element_width() -> Result<(), ExecError> {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let mut frame = LocalFrame::new(RETURN, &[], &crate::ir::Ty::Unit, None, &[]);
    let mut element = |byte| {
        let guard = solver.declare_const(Ty::Bool, info);
        let len = solver.define_const(choose(Exp::Var(guard), int(4), int(8)), info);
        let data = solver.define_bitvector(bits64(byte, 8), info);
        Val::SymBits { data, len, cap: 8 }
    };
    let old = element(3);
    let new = element(7);
    let vector = Val::Vector(vec![old.clone(); 16]);
    for index in [Val::I128(13), Val::I64(13)] {
        let args = vec![vector.clone(), index, new.clone()];
        let written = vector_update(args.clone(), &mut solver, &mut frame, info)?;
        for i in 0..16 {
            let value = vector_access(written.clone(), Val::I128(i), &mut solver, info)?;
            assert_eq!(&value, if i == 13 { &new } else { &old });
        }
        assert!(supports_variadic(vector_update, &args, &solver), "普通向量存储不消费元素的位宽");
    }
    let invalid = vec![vector, Val::I128(16), new];
    assert!(matches!(vector_update(invalid, &mut solver, &mut frame, info), Err(ExecError::OutOfBounds(_))));
    Ok(())
}

#[test]
fn dynamic_bit_read_and_write_check_actual_length_before_shifting() -> Result<(), ExecError> {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let choice = solver.declare_const(Ty::Bool, info);
    let len = solver.define_const(choose(Exp::Var(choice), int(4), int(8)), info);
    let data = solver.define_bitvector(bits64(2, 8), info);
    let index = solver.declare_const(Ty::BitVec(128), info);
    let bits = Val::SymBits { data, len, cap: 8 };
    let idx = Val::Symbolic(index);
    let mut frame = LocalFrame::new(RETURN, &[], &crate::ir::Ty::Unit, None, &[]);
    let update_args = vec![bits.clone(), idx.clone(), Val::Bits(B64::BIT_ONE)];
    assert!(supports_binary(vector_access, &[bits.clone(), idx.clone()]));
    assert!(supports_variadic(vector_update, &update_args, &solver));
    assert!(matches!(vector_access(bits.clone(), idx.clone(), &mut solver, info), Err(ExecError::RetryCondition(..))));
    assert!(matches!(
        vector_update(update_args.clone(), &mut solver, &mut frame, info),
        Err(ExecError::RetryCondition(..))
    ));
    for (short, i, valid) in [(true, 3, true), (true, 4, false), (false, 4, true), (false, 256, false)] {
        let mut check = Solver::from_checkpoint(&ctx, checkpoint(&mut solver));
        check.assert_eq(Exp::Var(choice), Exp::Bool(short));
        check.assert_eq(Exp::Var(index), int(i));
        let read = vector_access(bits.clone(), idx.clone(), &mut check, info);
        let write = vector_update(update_args.clone(), &mut check, &mut frame, info);
        if valid {
            let read = smt_value(&read?, info)?;
            assert_eq!(check.check_sat_with(&binary(Exp::Neq, read, bits64(0, 1)), info), SmtResult::Unsat);
            let Val::SymBits { data, len: updated_len, .. } = write? else { panic!("更新须保留符号宽度") };
            assert_eq!(updated_len, len);
            assert_eq!(
                check.check_sat_with(&binary(Exp::Neq, Exp::Var(data), bits64(2 | 1 << i, 8)), info),
                SmtResult::Unsat
            );
        } else {
            assert!(matches!(read, Err(ExecError::OutOfBounds("vector_access"))));
            assert!(matches!(write, Err(ExecError::OutOfBounds("vector_update"))));
        }
    }
    Ok(())
}

#[test]
fn fill_uses_arm_length_bounds_without_selecting_a_width() -> Result<(), ExecError> {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let len = solver.declare_const(Ty::BitVec(128), info);
    let bounds =
        binary(Exp::And, binary(Exp::Bvsle, int(8), Exp::Var(len)), binary(Exp::Bvsle, Exp::Var(len), int(16)));
    let branch = solver.start_transaction_with_guard(Some(bounds));
    let value = solver.with_deferred_region_queries(|solver| {
        let value = zeros(Val::Symbolic(len), solver, info)?;
        not_bits(value, solver, info)
    })?;
    let Val::SymBits { data, len: result_len, cap: 16 } = value else {
        panic!("取反后的位向量应保留符号长度");
    };
    assert_eq!(len, result_len);
    for width in [8, 9, 15, 16] {
        let check = solver.start_transaction();
        solver.assert_eq(Exp::Var(len), int(width));
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        let wrong = binary(Exp::Neq, Exp::Var(data), bits64((1 << width) - 1, 16));
        assert_eq!(solver.check_sat_with(&wrong, info), SmtResult::Unsat);
        solver.rollback_transaction(check);
    }
    solver.rollback_transaction(branch);
    assert!(matches!(zeros(Val::Symbolic(len), &mut solver, info), Err(ExecError::SymbolicLength("zeros", _, _))));
    Ok(())
}

#[test]
fn output_capacity_simplifies_unhandled_shift_before_sizing() -> Result<(), ExecError> {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let input = solver.declare_bitvector(32, info);
    let shifted = binary(Exp::Bvlshr, Exp::Var(input), bits64(30, 32));
    let len = solver.define_const(Exp::ZeroExtend(96, Box::new(shifted)), info);
    assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", &mut solver, info)?, Some(3));
    let diff = binary(Exp::Bvsub, Exp::Var(input), Exp::Var(input));
    let len = solver.define_const(Exp::ZeroExtend(96, Box::new(diff)), info);
    assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", &mut solver, info)?, Some(1));
    Ok(())
}

#[test]
fn output_capacity_skips_guard_simplification() -> Result<(), ExecError> {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let input = solver.declare_bitvector(64, info);
    let mut guard = Exp::Bool(false);
    for i in 0..128 {
        let matches = binary(Exp::Eq, Exp::Var(input), bits64(i, 64));
        guard = binary(Exp::Or, guard, matches);
    }
    let level = choose(guard, bits64(0, 16), bits64(3, 16));
    let product = binary(Exp::Bvmul, level, bits64(9, 16));
    let base = Exp::Extract(7, 0, Box::new(product));
    let sign = Exp::Extract(7, 7, Box::new(base.clone()));
    let extended = binary(Exp::Concat, sign.clone(), binary(Exp::Concat, sign, base));
    let len = solver.define_const(Exp::SignExtend(118, Box::new(extended)), info);
    let before = crate::smt::AST_SIMPLIFY_CALLS.get();
    assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", &mut solver, info)?, Some(27));
    assert_eq!(crate::smt::AST_SIMPLIFY_CALLS.get() - before, 0);
    for construct in [zeros, ones] {
        let before = crate::smt::AST_SIMPLIFY_CALLS.get();
        let filled = construct(Val::Symbolic(len), &mut solver, info)?;
        assert_eq!(crate::smt::AST_SIMPLIFY_CALLS.get() - before, 0);
        assert!(matches!(filled, Val::SymBits { cap: 27, len: result, .. } if result == len));
    }
    assert_eq!(output_width_cap(&int(0), 0, "测试", &mut solver, info)?, Some(1));
    let wide = Exp::ZeroExtend(64, Box::new(Exp::Var(input)));
    assert_eq!(output_width_cap(&wide, 0, "测试", &mut solver, info)?, None);
    Ok(())
}

#[test]
fn fill_folds_singleton_capacity_to_fixed_bits() -> Result<(), ExecError> {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let guard = solver.declare_const(Ty::Bool, info);
    let choice = choose(Exp::Var(guard), int(2), int(9));
    let base = binary(Exp::Bvmul, choice, int(0));
    for width in [0, 5] {
        let len = solver.define_const(binary(Exp::Bvadd, base.clone(), int(width)), info);
        let before = crate::smt::AST_SIMPLIFY_CALLS.get();
        assert_eq!(zeros(Val::Symbolic(len), &mut solver, info)?, Val::Bits(B64::zeros(width)));
        assert_eq!(ones(Val::Symbolic(len), &mut solver, info)?, Val::Bits(B64::ones(width)));
        assert_eq!(crate::smt::AST_SIMPLIFY_CALLS.get() - before, 0);
    }
    Ok(())
}

#[test]
fn deferred_capacity_preserves_negative_counterexample() -> Result<(), ExecError> {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let field = solver.declare_bitvector(2, info);
    let shift = Exp::ZeroExtend(126, Box::new(Exp::Var(field)));
    let len = solver.define_const(binary(Exp::Bvsub, binary(Exp::Bvshl, int(1), shift), int(2)), info);
    let tx = solver.start_transaction();
    solver.with_deferred_region_queries(|solver| {
        let before = Solver::<B64>::test_domain_projections();
        assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", solver, info)?, Some(6));
        assert_eq!(Solver::<B64>::test_domain_projections() - before, 0);
        assert_eq!(solver.check_deferred_assertions(info), Some(SmtResult::Sat));
        Ok::<_, ExecError>(())
    })?;
    solver.rollback_transaction(tx);
    // 普通路径不能借用延迟区域的定义上界。有作用域上界时仍须重试负数分支。
    assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", &mut solver, info)?, None);
    solver.assert(binary(Exp::Bvsle, Exp::Var(len), int(6)));
    assert!(matches!(
        output_width_cap(&Exp::Var(len), 0, "测试", &mut solver, info),
        Err(ExecError::RetryCondition(..))
    ));
    Ok(())
}

#[test]
fn deferred_capacity_requires_complete_definition() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let guard = solver.declare_const(Ty::Bool, info);
    let unknown = solver.declare_bitvector(128, info);
    let len = solver.define_const(choose(Exp::Var(guard), int(4), Exp::Var(unknown)), info);
    let tx = solver.start_transaction();
    solver.with_deferred_region_queries(|solver| {
        let before = Solver::<B64>::test_domain_projections();
        assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", solver, info).unwrap(), None);
        assert_eq!(Solver::<B64>::test_domain_projections() - before, 1);
        // 补全另一臂的约束后，原路径投影仍可证明容量。
        solver.assert(binary(
            Exp::Or,
            binary(Exp::Eq, Exp::Var(unknown), int(0)),
            binary(Exp::Eq, Exp::Var(unknown), int(9)),
        ));
        assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", solver, info).unwrap(), Some(9));
    });
    solver.rollback_transaction(tx);
}

#[test]
fn deferred_capacity_retries_after_interruption() {
    use crate::executor::program_control::{interrupted, stop_after_checks};
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let field = solver.declare_bitvector(7, info);
    let input = Exp::ZeroExtend(121, Box::new(Exp::Var(field)));
    let shift = binary(Exp::Bvsrem, input, int(5));
    let len = solver.define_const(binary(Exp::Bvsub, binary(Exp::Bvshl, int(1), shift), int(1)), info);
    let filled = solver.with_deferred_region_queries(|solver| {
        let before = Solver::<B64>::test_domain_projections();
        let stopped = stop_after_checks(40, || {
            let cap = output_width_cap(&Exp::Var(len), 0, "测试", solver, info).unwrap();
            (cap, interrupted())
        });
        assert_eq!(stopped, (None, true));
        let filled = ones(Val::Symbolic(len), solver, info).unwrap();
        assert_eq!(Solver::<B64>::test_domain_projections() - before, 0);
        assert!(matches!(filled, Val::SymBits { len: result, cap: 15, .. } if result == len));
        filled
    });
    for (value, width) in [(0, 0), (1, 1), (2, 3), (3, 7), (4, 15), (5, 0)] {
        let tx = solver.start_transaction();
        solver.assert_eq(Exp::Var(field), bits64(value, 7));
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        assert_eq!(Model::new(&solver).get_val(&filled).unwrap(), Val::Bits(B64::ones(width)));
        solver.rollback_transaction(tx);
    }
}

#[test]
fn deferred_capacity_intersects_complete_definition_with_exclusions() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let field = solver.declare_bitvector(2, info);
    let shift = Exp::ZeroExtend(126, Box::new(Exp::Var(field)));
    let len = solver.define_const(binary(Exp::Bvshl, int(1), shift), info);
    solver.with_deferred_region_queries(|solver| {
        let tx = solver.start_transaction();
        for (excluded, expected) in [(8, Some(4)), (4, Some(2)), (2, None), (1, None)] {
            solver.assert(binary(Exp::Neq, Exp::Var(len), int(excluded)));
            assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", solver, info).unwrap(), expected);
        }
        solver.rollback_transaction(tx);
        let tx = solver.start_transaction();
        solver.set_operand_bound(len, info, vec![int(1), int(2)]);
        assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", solver, info).unwrap(), Some(2));
        solver.set_retry_bound(len, info, vec![int(2)]);
        assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", solver, info).unwrap(), None);
        solver.rollback_transaction(tx);
        let tx = solver.start_transaction_with_guard(Some(binary(Exp::Neq, Exp::Var(len), int(8))));
        solver.assert(binary(Exp::Bvsle, Exp::Var(len), int(8)));
        assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", solver, info).unwrap(), Some(4));
        solver.rollback_transaction(tx);
        assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", solver, info).unwrap(), Some(8));
    });
}

#[test]
fn deferred_capacity_keeps_discrete_exclusions_and_empty_domain() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let len = solver.declare_bitvector(128, info);
    solver.with_deferred_region_queries(|solver| {
        let tx = solver.start_transaction();
        solver.set_operand_bound(len, info, vec![int(0), int(4), int(8)]);
        for (excluded, expected) in [(8, Some(4)), (4, None), (0, None)] {
            solver.assert(binary(Exp::Neq, Exp::Var(len), int(excluded)));
            assert_eq!(output_width_cap(&Exp::Var(len), 0, "测试", solver, info).unwrap(), expected);
        }
        assert_eq!(solver.resolve_scalar(len, info), crate::smt::FiniteDomain::Bounded(vec![]));
        solver.rollback_transaction(tx);
    });
}

#[test]
fn fill_capacity_from_a_scaled_signed_field_preserves_each_width() -> Result<(), ExecError> {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let input = solver.declare_bitvector(64, info);
    let field = solver.define_const(Exp::Extract(2, 0, Box::new(Exp::Var(input))), info);
    let signed = solver.define_const(Exp::SignExtend(125, Box::new(Exp::Var(field))), info);
    let shift =
        solver.define_const(choose(binary(Exp::Bvslt, Exp::Var(signed), int(0)), int(0), Exp::Var(signed)), info);
    let scale = solver.define_const(binary(Exp::Bvshl, int(1), Exp::Var(shift)), info);
    let groups = solver.define_const(binary(Exp::Bvmul, Exp::Var(scale), int(128)), info);
    let n = solver.define_const(binary(Exp::Bvsdiv, Exp::Var(groups), int(32)), info);
    let word = solver.define_const(Exp::Extract(63, 0, Box::new(Exp::Var(n))), info);
    let n = solver.define_const(Exp::SignExtend(64, Box::new(Exp::Var(word))), info);
    solver.start_transaction();
    let value = solver.with_deferred_region_queries(|solver| {
        let before = Solver::<B64>::test_domain_projections();
        let filled = zeros(Val::Symbolic(n), solver, info)?;
        assert_eq!(Solver::<B64>::test_domain_projections() - before, 0);
        not_bits(filled, solver, info)
    })?;
    solver.commit_transaction();
    let Val::SymBits { cap, .. } = value else { panic!("应按字段全域确定容量") };
    assert_eq!(cap, 32);
    for i in 0..8 {
        let arm = solver.start_transaction();
        solver.assert_eq(Exp::Var(field), bits64(i, 3));
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        let n = if i < 4 { 4 << i } else { 4 };
        assert_eq!(Model::new(&solver).get_val(&value)?, Val::Bits(B64::ones(n)));
        solver.rollback_transaction(arm);
    }
    Ok(())
}

#[test]
fn bitwise_and_proves_equal_computed_widths_without_checking_the_path() -> Result<(), ExecError> {
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::bitwise_and_proves_equal_computed_widths_without_checking_the_path"
    )) {
        return Ok(());
    }
    configure_tastic(Tactic::Default);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let short = solver.declare_const(Ty::Bool, info);
    let size = solver.define_const(choose(Exp::Var(short), bits64(8, 64), bits64(13, 64)), info);
    let offset = |n| binary(Exp::Bvsub, Exp::Var(size), bits64(n, 64));
    let signed = |term| Exp::SignExtend(64, Box::new(term));
    let hi = solver.define_const(signed(offset(1)), info);
    let other_len = solver.define_const(signed(offset(2)), info);

    let left =
        subrange_internal(Val::Bits(B64::new(0b10110100, 16)), Val::Symbolic(hi), Val::I128(2), &mut solver, info)?;
    let right = zero_extend(Val::Bits(B64::zeros(2)), Val::Symbolic(other_len), &mut solver, info)?;
    let right = not_bits(right, &mut solver, info)?;
    solver.assert(binary(Exp::Bvslt, Exp::Var(other_len), int(12)));
    for state in [(false, 1), (true, 0)] {
        if state.0 {
            assert_eq!(solver.check_sat(info), SmtResult::Sat);
        }
        assert_eq!((solver.last_check_was_sat(), solver.asserts_since_check()), state);
        let before = crate::smt::test_query_count();
        let result = and_bits(left.clone(), right.clone(), &mut solver, info)?;
        assert_eq!(crate::smt::test_query_count() - before, 0);
        assert_eq!((solver.last_check_was_sat(), solver.asserts_since_check()), (false, 0));

        for (guard, width) in [(true, 6), (false, 11)] {
            let transaction =
                solver.start_transaction_with_guard(Some(binary(Exp::Eq, Exp::Var(short), Exp::Bool(guard))));
            solver.assert_test_bitvector(&result, B64::new(0b101101, width));
            solver.rollback_transaction(transaction);
        }
    }

    let mismatch = solver.define_const(signed(offset(1)), info);
    let mismatch = zeros(Val::Symbolic(mismatch), &mut solver, info)?;
    assert!(matches!(and_bits(left, mismatch, &mut solver, info), Err(ExecError::Type(_, _))));
    Ok(())
}

#[test]
fn width_equality_checks_signed_wraparound_before_extension() -> Result<(), ExecError> {
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::width_equality_checks_signed_wraparound_before_extension"
    )) {
        return Ok(());
    }
    configure_tastic(Tactic::Default);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let wraps = solver.declare_const(Ty::Bool, info);
    let size = solver.define_const(choose(Exp::Var(wraps), bits64(127, 8), bits64(126, 8)), info);
    let signed = |term| Exp::SignExtend(120, Box::new(term));
    let left = binary(Exp::Bvadd, signed(Exp::Var(size)), int(1));
    let right = signed(binary(Exp::Bvadd, Exp::Var(size), bits64(1, 8)));
    let Err(ExecError::RetryCondition(equal, _)) = require(binary(Exp::Eq, left, right), "and_bits", &mut solver, info)
    else {
        panic!("只有未回绕的臂等宽，必须按条件重试");
    };
    assert_eq!(solver.check_sat_with(&binary(Exp::Eq, equal, Exp::Var(wraps)), info), SmtResult::Unsat);
    Ok(())
}

#[test]
fn bitwise_and_uses_range_query_for_independent_width_inputs() -> Result<(), ExecError> {
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::bitwise_and_uses_range_query_for_independent_width_inputs"
    )) {
        return Ok(());
    }
    configure_tastic(Tactic::Default);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let info = SourceLoc::unknown();
    let mut size = bits64(8, 64);
    for _ in 0..16 {
        let guard = solver.declare_const(Ty::Bool, info);
        let increment = choose(Exp::Var(guard), bits64(1, 64), bits64(0, 64));
        size = Exp::Var(solver.define_const(binary(Exp::Bvadd, size, increment), info));
    }
    let signed_offset = |n| Exp::SignExtend(64, Box::new(binary(Exp::Bvsub, size.clone(), bits64(n, 64))));
    let len = solver.define_const(binary(Exp::Bvsub, signed_offset(1), int(1)), info);
    let other_len = solver.define_const(signed_offset(2), info);
    let cap = 22;
    let data = solver.define_bitvector(bits64(0b101101, cap), info);
    let left = Val::SymBits { data, len, cap };
    let data = solver.define_bitvector(low_mask(cap, Exp::Var(other_len)), info);
    let right = Val::SymBits { data, len: other_len, cap };
    let before = crate::smt::test_query_count();
    let result = and_bits(left, right, &mut solver, info)?;
    assert_eq!(crate::smt::test_query_count() - before, 1);
    let Val::SymBits { data, len, cap } = result else { panic!("结果必须保留符号位宽") };
    assert_eq!(cap, 22);
    let different_width = binary(Exp::Neq, Exp::Var(len), Exp::Var(other_len));
    let different_data = binary(Exp::Neq, Exp::Var(data), bits64(0b101101, cap));
    assert_eq!(solver.check_sat_with(&binary(Exp::Or, different_width, different_data), info), SmtResult::Unsat);
    Ok(())
}

#[test]
fn concretize_drops_unsat_deferred_arm_when_length_exceeds_cap_or_is_negative() {
    fn check<B: BV>() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), info);
        // 通过位掩码约束可行路径上 0 <= len <= 31，但 arm_facts 不会提前收窄该区间，
        // 从而让延迟区域内的不可满足分支推导出单值 64 或 -8。
        solver.assert(binary(Exp::Eq, binary(Exp::Bvand, Exp::Var(len), smt_i128(!31)), int(0)));
        let data32 = solver.declare_bitvector(32, info);
        let data64 = solver.declare_bitvector(64, info);

        // 延迟区域内的不可满足分支若推导出超容量或负长度，必须按死路径丢弃而非 panic。
        for impossible in [int(64), smt_i128(-8)] {
            let dead = solver.start_transaction_with_guard(Some(binary(Exp::Eq, Exp::Var(len), impossible)));
            let result = solver.with_deferred_region_queries(|solver| {
                let mut val = Val::SymBits { data: data32, len, cap: 32 };
                concretize(&mut val, solver, info)
            });
            assert!(matches!(result, Err(ExecError::SolverDroppedPath)), "{result:?}");
            solver.rollback_transaction(dead);
        }

        // 共享长度缓存命中第二个更小容量时同样须检查死分支。
        let dead = solver.start_transaction_with_guard(Some(binary(Exp::Eq, Exp::Var(len), int(64))));
        let result = solver.with_deferred_region_queries(|solver| {
            let mut args = [Val::SymBits { data: data64, len, cap: 64 }, Val::SymBits { data: data32, len, cap: 32 }];
            concretize_args(&mut args, solver, info)
        });
        assert!(matches!(result, Err(ExecError::SolverDroppedPath)), "{result:?}");
        solver.rollback_transaction(dead);
    }
    check::<B64>();
    check::<B129>();
}

#[test]
#[should_panic(expected = "符号长度超过容量")]
fn concretize_still_panics_on_sat_deferred_arm_when_length_exceeds_cap() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let len = solver.declare_const(Ty::BitVec(128), info);
    let data = solver.declare_bitvector(32, info);
    let feasible = solver.start_transaction_with_guard(Some(binary(Exp::Eq, Exp::Var(len), int(64))));
    let _ = solver.with_deferred_region_queries(|solver| {
        let mut val = Val::SymBits { data, len, cap: 32 };
        concretize(&mut val, solver, info)
    });
    solver.rollback_transaction(feasible);
}
