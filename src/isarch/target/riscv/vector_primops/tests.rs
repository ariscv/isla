use super::*;
use isla_lib::bitvector::b129::B129;
use isla_lib::primop::{length, vector_access, vector_update};
use isla_lib::smt::{smtlib::Ty, Config, Context, Model, SmtResult};

#[test]
fn isla_read_vreg_splits_concrete_registers() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let zero = Val::Bits(B64::zeros(64));
    let args = vec![
        Val::I128(4),
        Val::I128(16),
        Val::I128(0),
        Val::Bits(B64::new(0x1122_3344_5566_7788, 64)),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero,
    ];

    match isla_read_vreg_internal(args, &mut solver, SourceLoc::unknown())? {
        Val::Vector(values) => {
            assert_eq!(values[0], Val::Bits(B64::new(0x7788, 16)));
            assert_eq!(values[1], Val::Bits(B64::new(0x5566, 16)));
            assert_eq!(values[2], Val::Bits(B64::new(0x3344, 16)));
            assert_eq!(values[3], Val::Bits(B64::new(0x1122, 16)));
        }
        value => panic!("expected vector result, got {:?}", value),
    }

    Ok(())
}

#[test]
fn isla_read_vreg_splits_symbolic_registers() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let vreg = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
    let zero = Val::Bits(B64::zeros(64));
    let args = vec![
        Val::I128(8),
        Val::I128(8),
        Val::I128(0),
        Val::Symbolic(vreg),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero,
    ];

    match isla_read_vreg_internal(args, &mut solver, SourceLoc::unknown())? {
        Val::Vector(values) => {
            assert_eq!(values.len(), 8);
            for value in values {
                match value {
                    Val::Symbolic(sym) => assert_eq!(solver.length(sym), Some(8)),
                    value => panic!("expected symbolic 8-bit element, got {:?}", value),
                }
            }
        }
        value => panic!("expected vector result, got {:?}", value),
    }

    Ok(())
}

#[test]
fn read_vreg_deferred_keeps_count_width_and_register_data() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let info = SourceLoc::unknown();
    let mut config = Config::new();
    config.solver_options = isla_lib::smt::SolverOptions { no_smt: false, ..Default::default() };
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let count = solver.declare_const(Ty::BitVec(128), info);
    let wide = solver.declare_const(Ty::Bool, info);
    let sew =
        solver.define_const(Exp::Ite(Box::new(Exp::Var(wide)), Box::new(smt_i128(16)), Box::new(smt_i128(8))), info);
    let reg = solver.declare_bitvector(32, info);
    solver.assert(Exp::Bvule(Box::new(Exp::Var(count)), Box::new(smt_i128(3))));
    let mut args = vec![Val::Symbolic(count), Val::Symbolic(sew), Val::I128(0), Val::Symbolic(reg)];
    args.extend((1..8).map(|_| Val::Bits(B64::new(0x12345678, 32))));
    solver.start_transaction();
    let result = solver.with_deferred_region_queries(|solver| {
        let result = isla_read_vreg_internal(args, solver, info)?;
        assert_eq!(solver.check_deferred_assertions(info), Some(SmtResult::Unsat));
        Ok::<_, ExecError>(result)
    })?;
    solver.commit_transaction();
    for (wide_value, n, expected) in
        [(false, 0, vec![]), (false, 3, vec![0x44, 0x33, 0x22]), (true, 3, vec![0x3344, 0x1122, 0x5678])]
    {
        let arm = solver.start_transaction();
        solver.assert_eq(Exp::Var(reg), bits64(0x11223344, 32));
        solver.assert_eq(Exp::Var(wide), Exp::Bool(wide_value));
        solver.assert_eq(Exp::Var(count), smt_i128(n));
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        let width = if wide_value { 16 } else { 8 };
        let expected: Vec<_> = expected.into_iter().map(|v| Val::Bits(B64::new(v, width))).collect();
        assert_eq!(Model::new(&solver).get_val(&result)?, Val::Vector(expected.clone()));
        assert_eq!(length(result.clone(), &mut solver, info)?, Val::Symbolic(count));
        if n == 0 {
            assert!(matches!(
                vector_access(result.clone(), Val::I128(0), &mut solver, info),
                Err(ExecError::OutOfBounds("vector_access"))
            ));
        } else {
            let idx = solver.declare_const(Ty::BitVec(1), info);
            let lane = vector_access(result.clone(), Val::Symbolic(idx), &mut solver, info)?;
            let mut frame = LocalFrame::new(isla_lib::ir::RETURN, &[], &isla_lib::ir::Ty::Unit, None, &[]);
            let updated = vector_update(
                vec![result.clone(), Val::Symbolic(idx), Val::Bits(B64::zeros(width))],
                &mut solver,
                &mut frame,
                info,
            )?;
            for selected in 0..2 {
                let branch = solver.start_transaction();
                solver.assert_eq(Exp::Var(idx), bits64(selected, 1));
                assert_eq!(solver.check_sat(info), SmtResult::Sat);
                assert_eq!(Model::new(&solver).get_val(&lane)?, expected[selected as usize]);
                let mut after = expected.clone();
                after[selected as usize] = Val::Bits(B64::zeros(width));
                assert_eq!(Model::new(&solver).get_val(&updated)?, Val::Vector(after));
                solver.rollback_transaction(branch);
            }
        }
        solver.rollback_transaction(arm);
    }
    Ok(())
}

#[test]
fn read_vreg_deferred_invalid_layout_has_an_exit_counterexample() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let info = SourceLoc::unknown();
    let mut config = Config::new();
    config.solver_options = isla_lib::smt::SolverOptions { no_smt: false, ..Default::default() };
    let ctx = Context::new(config);
    for control in 0..3 {
        let mut solver = Solver::<B64>::new(&ctx);
        let invalid = solver.declare_const(Ty::Bool, info);
        let mut controls = vec![Val::I128(1), Val::I128(16), Val::I128(31)];
        let bad = [17, 9, 32][control];
        let good = concrete_i128_arg(&controls[control]).unwrap();
        controls[control] = Val::Symbolic(solver.define_const(
            Exp::Ite(Box::new(Exp::Var(invalid)), Box::new(smt_i128(bad)), Box::new(smt_i128(good))),
            info,
        ));
        controls.extend((0..8).map(|_| Val::Bits(B64::zeros(32))));
        let arm = solver.start_transaction();
        solver.with_deferred_region_queries(|solver| -> Result<(), ExecError> {
            isla_read_vreg_internal(controls, solver, info)?;
            assert_eq!(solver.check_deferred_assertions(info), Some(SmtResult::Sat));
            Ok(())
        })?;
        solver.rollback_transaction(arm);
    }
    Ok(())
}

#[test]
fn isla_read_vreg_requires_unique_symbolic_num_elem() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let num_elem = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
    let zero = Val::Bits(B64::zeros(64));
    let args = vec![
        Val::Symbolic(num_elem),
        Val::I128(32),
        Val::I128(0),
        Val::Bits(B64::new(0x1122_3344_5566_7788, 64)),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero.clone(),
        zero,
    ];

    assert!(matches!(
        isla_read_vreg_internal(args.clone(), &mut solver, SourceLoc::unknown()),
        Err(ExecError::SymbolicLength("isla_read_vreg", _, _))
    ));
    solver.assert_eq(Exp::Var(num_elem), smt_i128(2));
    match isla_read_vreg_internal(args, &mut solver, SourceLoc::unknown())? {
        Val::Vector(values) => {
            assert_eq!(values.len(), 2);
            assert_eq!(values[0], Val::Bits(B64::new(0x5566_7788, 32)));
            assert_eq!(values[1], Val::Bits(B64::new(0x1122_3344, 32)));
        }
        value => panic!("expected vector result, got {:?}", value),
    }

    Ok(())
}

#[test]
fn isla_init_mask_builds_concrete_active_mask() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let args = vec![Val::I128(8), Val::I128(2), Val::I128(5), Val::I128(6), Val::Bits(B64::new(0b1111_0001, 8))];

    match isla_init_mask_internal(args, &mut solver, SourceLoc::unknown())? {
        Val::Bits(bits) => assert_eq!(bits, B64::new(0b0011_0000, 8)),
        value => panic!("expected concrete mask bits, got {:?}", value),
    }

    Ok(())
}

#[test]
fn isla_init_mask_builds_concrete_b129_high_mask() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B129>::new(&ctx);
    let vm = B129::zeros(128).set_slice(127, B129::BIT_ONE);
    let args = vec![Val::I128(128), Val::I128(127), Val::I128(127), Val::I128(128), Val::Bits(vm)];

    match isla_init_mask_internal(args, &mut solver, SourceLoc::unknown())? {
        Val::Bits(bits) => assert_eq!(bits, vm),
        value => panic!("expected concrete mask bits, got {:?}", value),
    }

    Ok(())
}

#[test]
fn isla_init_mask_builds_symbolic_mask_with_fixed_width() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let start = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
    let end = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
    let real_num_elem = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
    let args = vec![
        Val::I128(4),
        Val::Symbolic(start),
        Val::Symbolic(end),
        Val::Symbolic(real_num_elem),
        Val::Bits(B64::new(0b1111, 4)),
    ];

    match isla_init_mask_internal(args, &mut solver, SourceLoc::unknown())? {
        Val::Symbolic(mask) => assert_eq!(solver.length(mask), Some(4)),
        value => panic!("expected symbolic mask, got {:?}", value),
    }

    Ok(())
}

#[test]
fn isla_fixed_rounding_incr_handles_concrete_modes() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let elem = Val::Bits(B64::new(0b10110, 5));

    assert_eq!(
        isla_fixed_rounding_incr_internal(
            vec![elem.clone(), Val::I128(2), Val::Bits(B64::new(0b00, 2))],
            &mut solver,
            SourceLoc::unknown(),
        )?,
        Val::Bits(B64::BIT_ONE)
    );
    assert_eq!(
        isla_fixed_rounding_incr_internal(
            vec![elem.clone(), Val::I128(2), Val::Bits(B64::new(0b01, 2))],
            &mut solver,
            SourceLoc::unknown(),
        )?,
        Val::Bits(B64::BIT_ONE)
    );
    assert_eq!(
        isla_fixed_rounding_incr_internal(
            vec![elem.clone(), Val::I128(2), Val::Bits(B64::new(0b10, 2))],
            &mut solver,
            SourceLoc::unknown(),
        )?,
        Val::Bits(B64::BIT_ZERO)
    );
    assert_eq!(
        isla_fixed_rounding_incr_internal(
            vec![elem, Val::I128(2), Val::Bits(B64::new(0b11, 2))],
            &mut solver,
            SourceLoc::unknown(),
        )?,
        Val::Bits(B64::BIT_ZERO)
    );

    Ok(())
}

#[test]
fn isla_fixed_rounding_incr_builds_symbolic_bit() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let shift = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
    let mode = solver.declare_const(Ty::BitVec(2), SourceLoc::unknown());

    match isla_fixed_rounding_incr_internal(
        vec![Val::Bits(B64::new(0b10110, 5)), Val::Symbolic(shift), Val::Symbolic(mode)],
        &mut solver,
        SourceLoc::unknown(),
    )? {
        Val::Symbolic(result) => assert_eq!(solver.length(result), Some(1)),
        value => panic!("expected symbolic rounding increment, got {:?}", value),
    }

    Ok(())
}

#[test]
fn isla_mask_from_low_bits_handles_concrete_fill_and_source() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);

    let masked = isla_mask_from_low_bits_internal(
        vec![
            Val::I128(3),
            Val::Bits(B64::BIT_ZERO),
            Val::Bits(B64::BIT_ONE),
            Val::Bits(B64::new(0b10101, 8)),
            Val::Bits(B64::new(0, 5)),
        ],
        &mut solver,
        SourceLoc::unknown(),
    )?;
    assert_eq!(masked, Val::Bits(B64::new(0b11101, 5)));

    let unmasked = isla_mask_from_low_bits_internal(
        vec![
            Val::I128(3),
            Val::Bits(B64::BIT_ONE),
            Val::Bits(B64::BIT_ZERO),
            Val::Bits(B64::new(0b10101, 8)),
            Val::Bits(B64::new(0, 5)),
        ],
        &mut solver,
        SourceLoc::unknown(),
    )?;
    assert_eq!(unmasked, Val::Bits(B64::new(0, 5)));

    Ok(())
}

#[test]
fn isla_mask_from_low_bits_requires_unique_len_without_template() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let num_elem = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
    let vm = solver.declare_const(Ty::BitVec(1), SourceLoc::unknown());

    let args =
        vec![Val::Symbolic(num_elem), Val::Symbolic(vm), Val::Bits(B64::BIT_ONE), Val::Bits(B64::new(0b10101, 8))];
    assert!(matches!(
        isla_mask_from_low_bits_internal(args.clone(), &mut solver, SourceLoc::unknown()),
        Err(ExecError::SymbolicLength("isla_mask_from_low_bits", _, _))
    ));
    solver.assert_eq(Exp::Var(num_elem), smt_i128(3));
    match isla_mask_from_low_bits_internal(args, &mut solver, SourceLoc::unknown())? {
        Val::Symbolic(mask) => assert_eq!(solver.length(mask), Some(3)),
        value => panic!("预期三位符号掩码，实际为 {value:?}"),
    }

    Ok(())
}

#[test]
fn isla_mask_from_low_bits_builds_symbolic_width_preserving_mask() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let num_elem = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
    let vm = solver.declare_const(Ty::BitVec(1), SourceLoc::unknown());

    match isla_mask_from_low_bits_internal(
        vec![
            Val::Symbolic(num_elem),
            Val::Symbolic(vm),
            Val::Bits(B64::BIT_ONE),
            Val::Bits(B64::new(0b10101, 8)),
            Val::Bits(B64::new(0, 5)),
        ],
        &mut solver,
        SourceLoc::unknown(),
    )? {
        Val::Symbolic(mask) => assert_eq!(solver.length(mask), Some(5)),
        value => panic!("expected symbolic mask, got {:?}", value),
    }

    Ok(())
}

#[test]
fn isla_masktypei_result_merges_body_elements() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let vs2 = Val::Vector(vec![
        Val::Bits(B64::new(0x10, 8)),
        Val::Bits(B64::new(0x11, 8)),
        Val::Bits(B64::new(0x12, 8)),
        Val::Bits(B64::new(0x13, 8)),
        Val::Bits(B64::new(0x14, 8)),
        Val::Bits(B64::new(0x15, 8)),
    ]);
    let vd = Val::Vector(vec![
        Val::Bits(B64::new(0x30, 8)),
        Val::Bits(B64::new(0x31, 8)),
        Val::Bits(B64::new(0x32, 8)),
        Val::Bits(B64::new(0x33, 8)),
        Val::Bits(B64::new(0x34, 8)),
        Val::Bits(B64::new(0x35, 8)),
    ]);
    let args = vec![
        Val::I128(6),
        Val::I128(1),
        Val::I128(4),
        Val::I128(5),
        Val::Bits(B64::new(0b010100, 6)),
        Val::Bits(B64::new(0xaa, 8)),
        vs2,
        vd,
    ];

    match isla_masktypei_result_internal(args, &mut solver, SourceLoc::unknown())? {
        Val::Vector(values) => {
            assert_eq!(values[0], Val::Bits(B64::new(0x30, 8)));
            assert_eq!(values[1], Val::Bits(B64::new(0x11, 8)));
            assert_eq!(values[2], Val::Bits(B64::new(0xaa, 8)));
            assert_eq!(values[3], Val::Bits(B64::new(0x13, 8)));
            assert_eq!(values[4], Val::Bits(B64::new(0xaa, 8)));
            assert_eq!(values[5], Val::Bits(B64::new(0x35, 8)));
        }
        value => panic!("expected vector result, got {:?}", value),
    }

    Ok(())
}

#[test]
fn isla_masktypev_result_merges_body_elements() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let vs1 = Val::Vector(vec![
        Val::Bits(B64::new(0x20, 8)),
        Val::Bits(B64::new(0x21, 8)),
        Val::Bits(B64::new(0x22, 8)),
        Val::Bits(B64::new(0x23, 8)),
        Val::Bits(B64::new(0x24, 8)),
        Val::Bits(B64::new(0x25, 8)),
    ]);
    let vs2 = Val::Vector(vec![
        Val::Bits(B64::new(0x10, 8)),
        Val::Bits(B64::new(0x11, 8)),
        Val::Bits(B64::new(0x12, 8)),
        Val::Bits(B64::new(0x13, 8)),
        Val::Bits(B64::new(0x14, 8)),
        Val::Bits(B64::new(0x15, 8)),
    ]);
    let vd = Val::Vector(vec![
        Val::Bits(B64::new(0x30, 8)),
        Val::Bits(B64::new(0x31, 8)),
        Val::Bits(B64::new(0x32, 8)),
        Val::Bits(B64::new(0x33, 8)),
        Val::Bits(B64::new(0x34, 8)),
        Val::Bits(B64::new(0x35, 8)),
    ]);
    let args =
        vec![Val::I128(6), Val::I128(1), Val::I128(4), Val::I128(5), Val::Bits(B64::new(0b010100, 6)), vs1, vs2, vd];

    match isla_masktypev_result_internal(args, &mut solver, SourceLoc::unknown())? {
        Val::Vector(values) => {
            assert_eq!(values[0], Val::Bits(B64::new(0x30, 8)));
            assert_eq!(values[1], Val::Bits(B64::new(0x11, 8)));
            assert_eq!(values[2], Val::Bits(B64::new(0x22, 8)));
            assert_eq!(values[3], Val::Bits(B64::new(0x13, 8)));
            assert_eq!(values[4], Val::Bits(B64::new(0x24, 8)));
            assert_eq!(values[5], Val::Bits(B64::new(0x35, 8)));
        }
        value => panic!("expected vector result, got {:?}", value),
    }

    Ok(())
}

#[test]
fn isla_pack_vreg_packs_elements_little_endian_per_register() -> Result<(), ExecError> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let values = (0x11u64..=0x18).map(|value| Val::Bits(B64::new(value, 8))).collect::<Vec<_>>();
    let args = vec![Val::I128(8), Val::I128(32), Val::Vector(values)];

    match isla_pack_vreg_internal(args, &mut solver, SourceLoc::unknown())? {
        Val::Vector(registers) => {
            assert_eq!(registers[0], Val::Bits(B64::new(0x1413_1211, 32)));
            assert_eq!(registers[1], Val::Bits(B64::new(0x1817_1615, 32)));
            assert_eq!(registers[2], Val::Bits(B64::new(0, 32)));
        }
        value => panic!("expected packed register vector, got {:?}", value),
    }

    Ok(())
}

use isla_lib::config::ISAConfig;
use isla_lib::executor::{
    execute_ir_function_with_checkpoint_and_limits, execute_ir_function_with_limits, ExecutionOptions, Run, TaskState,
};
use isla_lib::ir::{
    Bindings, Def as IrDef, Exp as IrExp, IRTypeInfo, Instr, Loc, Name, Symtab, Ty as IrTy, UVal, RETURN,
};
use isla_lib::primop::{self, Variadic};
use std::collections::HashMap;
use std::sync::Mutex;

fn info() -> SourceLoc {
    SourceLoc::unknown()
}

fn test_name(index: u32) -> Name {
    Name::from_u32(1000 + index)
}

fn model_primitives() -> HashMap<String, Variadic<B64>> {
    vector_primops().map(|(name, definition)| (name, definition.implementation)).collect()
}

fn retry_test_config(symtab: &Symtab, type_info: &IRTypeInfo) -> ISAConfig<B64> {
    let mut config =
        ISAConfig::parse(include_str!("../../../../../test/linearize/base.toml"), None, symtab, type_info).unwrap();
    config.model_primops.extend(vector_primops());
    config
}

fn run_all_with_bindings(
    branch: Name,
    body: Vec<Instr<Name, B64>>,
    ret_ty: IrTy<Name>,
    limits: ExecutionOptions,
    lets: Bindings<B64>,
) -> Vec<Val<B64>> {
    let mut symtab = Symtab::new();
    symtab.intern("zpc");
    let entry = symtab.intern("zentry");
    let mut defs = vec![IrDef::Val(entry, vec![IrTy::Bool], ret_ty), IrDef::Fn(entry, vec![branch], body)];
    let type_info = IRTypeInfo::new(&defs);
    let config = retry_test_config(&symtab, &type_info);
    let arch = isla_lib::init::initialize_architecture(
        &mut defs,
        symtab,
        type_info,
        &config,
        isla_lib::ir::AssertionMode::Optimistic,
        false,
    );
    let collected = Mutex::new(Vec::new());
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let condition = solver.declare_const(Ty::Bool, info());
    execute_ir_function_with_checkpoint_and_limits(
        "zentry",
        &[Val::Symbolic(condition)],
        &arch.shared_state,
        &arch.regs,
        &lets,
        &collected,
        &|_, _, result, _, mut solver, collected| {
            let value = match result {
                Ok((Run::Finished(value), _)) => value,
                Err((error, _)) => panic!("原语重试失败：{error}"),
                _ => panic!("原语重试路径没有正常返回"),
            };
            let point = isla_lib::smt::checkpoint(&mut solver);
            let verify = Context::new(Config::new());
            for direction in [false, true] {
                let mut solver = Solver::from_checkpoint(&verify, point.clone());
                solver.assert_eq(Exp::Var(condition), Exp::Bool(direction));
                if solver.check_sat(info()).is_sat().unwrap() {
                    let concrete = Model::new(&solver).get_val(&value).unwrap();
                    collected.lock().unwrap().push((direction, concrete));
                }
            }
        },
        isla_lib::smt::checkpoint(&mut solver),
        None,
        TaskState::new().with_execution_options(limits),
    );
    let mut results = collected.into_inner().unwrap();
    results.sort_by_key(|(direction, _)| *direction);
    let results: [(bool, Val<B64>); 2] = results.try_into().unwrap();
    let [(false, no), (true, yes)] = results else {
        panic!("两个输入必须各完成一次");
    };
    vec![no, yes]
}

#[test]
fn vector_layout_is_only_available_through_explicit_registration() {
    let defaults = primop::variadic_primops::<B64>();
    let declarations: HashMap<_, _> = vector_primops::<B64>().collect();
    assert_eq!(declarations.len(), 7);
    for (name, effect, operands) in [
        ("isla_read_vreg", Effect::Pure, &[0, 1, 2][..]),
        ("isla_pack_vreg", Effect::Pure, &[0, 1][..]),
        ("isla_init_mask", Effect::Pure, &[][..]),
        ("isla_masktypei_result", Effect::Pure, &[][..]),
        ("isla_masktypev_result", Effect::Pure, &[][..]),
        ("isla_mask_from_low_bits", Effect::WritesState, &[0][..]),
        ("isla_fixed_rounding_incr", Effect::WritesState, &[][..]),
    ] {
        assert!(!defaults.contains_key(name));
        assert_eq!(primop::effect(name), None);
        assert_eq!(declarations[name].effect, effect);
        assert_eq!(declarations[name].retry_operands, operands);
    }
}
#[test]
fn read_vreg_retries_merged_vrid() {
    for enabled in [false, true] {
        let branch = test_name(400);
        let data = test_name(401);
        let vrid = test_name(402);
        let mut args = vec![IrExp::I128(1), IrExp::I128(8), IrExp::Id(vrid)];
        args.push(IrExp::Bits(B64::new(0x1234, 64)));
        args.extend((1..8).map(|_| IrExp::Bits(B64::zeros(64))));
        let results = run_all_with_bindings(
            branch,
            vec![
                Instr::Goto(1),
                Instr::Decl(data, IrTy::Bits(8), info()),
                Instr::Decl(vrid, IrTy::I128, info()),
                Instr::Jump(IrExp::Id(branch), 6, info()),
                Instr::Copy(Loc::Id(data), IrExp::Bits(B64::new(0, 8)), info()),
                Instr::Goto(7),
                Instr::Copy(Loc::Id(data), IrExp::Bits(B64::new(1, 8)), info()),
                Instr::PrimopUnary(Loc::Id(vrid), primop::unary_primops()["sail_unsigned"], IrExp::Id(data), info()),
                Instr::PrimopVariadic(Loc::Id(RETURN), model_primitives()["isla_read_vreg"], args, info()),
                Instr::End,
            ],
            IrTy::Vector(Box::new(IrTy::Bits(8))),
            ExecutionOptions::default().with_path_merging(enabled),
            HashMap::default(),
        );
        assert_eq!(results, vec![Val::Vector(vec![Val::Bits(B64::new(0x34, 8))]); 2]);
    }
}

#[test]
fn pack_vreg_symbolic_sew_preserves_legal_paths() {
    for enabled in [false, true] {
        let branch = test_name(330);
        let data = test_name(331);
        let sew = test_name(332);
        let vector = test_name(333);
        let mut lets = HashMap::default();
        lets.insert(vector, UVal::Init(Val::Vector(vec![])));
        let results = run_all_with_bindings(
            branch,
            vec![
                Instr::Goto(1),
                Instr::Decl(data, IrTy::Bits(8), info()),
                Instr::Decl(sew, IrTy::I128, info()),
                Instr::Jump(IrExp::Id(branch), 6, info()),
                Instr::Copy(Loc::Id(data), IrExp::Bits(B64::new(8, 8)), info()),
                Instr::Goto(7),
                Instr::Copy(Loc::Id(data), IrExp::Bits(B64::new(16, 8)), info()),
                Instr::PrimopUnary(Loc::Id(sew), primop::unary_primops()["sail_unsigned"], IrExp::Id(data), info()),
                Instr::PrimopVariadic(
                    Loc::Id(RETURN),
                    model_primitives()["isla_pack_vreg"],
                    vec![IrExp::Id(sew), IrExp::I128(64), IrExp::Id(vector)],
                    info(),
                ),
                Instr::End,
            ],
            IrTy::Vector(Box::new(IrTy::Bits(64))),
            ExecutionOptions::default().with_path_merging(enabled),
            lets,
        );
        assert_eq!(results, vec![Val::Vector(vec![Val::Bits(B64::zeros(64)); 8]); 2]);
    }
}

#[test]
fn read_vreg_symbolic_sew_preserves_legal_paths() {
    for enabled in [false, true] {
        let branch = test_name(320);
        let data = test_name(321);
        let sew = test_name(322);
        let vector = test_name(323);
        let mut args = vec![IrExp::I128(1), IrExp::Id(sew), IrExp::I128(0)];
        args.push(IrExp::Bits(B64::new(0xab34, 64)));
        args.extend((1..8).map(|_| IrExp::Bits(B64::zeros(64))));
        let results = run_all_with_bindings(
            branch,
            vec![
                Instr::Goto(1),
                Instr::Decl(data, IrTy::Bits(8), info()),
                Instr::Decl(sew, IrTy::I128, info()),
                Instr::Decl(vector, IrTy::Vector(Box::new(IrTy::AnyBits)), info()),
                Instr::Jump(IrExp::Id(branch), 7, info()),
                Instr::Copy(Loc::Id(data), IrExp::Bits(B64::new(8, 8)), info()),
                Instr::Goto(8),
                Instr::Copy(Loc::Id(data), IrExp::Bits(B64::new(16, 8)), info()),
                Instr::PrimopUnary(Loc::Id(sew), primop::unary_primops()["sail_unsigned"], IrExp::Id(data), info()),
                Instr::PrimopVariadic(Loc::Id(vector), model_primitives()["isla_read_vreg"], args, info()),
                Instr::Copy(Loc::Id(RETURN), IrExp::Id(vector), info()),
                Instr::End,
            ],
            IrTy::Vector(Box::new(IrTy::AnyBits)),
            ExecutionOptions::default().with_path_merging(enabled),
            HashMap::default(),
        );
        assert_eq!(
            results,
            [Val::Vector(vec![Val::Bits(B64::new(0x34, 8))]), Val::Vector(vec![Val::Bits(B64::new(0xab34, 16))])]
        );
    }
}

#[test]
fn read_vreg_length_after_merge() {
    for enabled in [false, true] {
        let branch = test_name(310);
        let data = test_name(311);
        let length = test_name(312);
        let vector = test_name(313);
        let unary = primop::unary_primops::<B64>();
        let variadic = model_primitives();
        let mut args = vec![IrExp::Id(length), IrExp::I128(32), IrExp::I128(0)];
        args.extend((0..8).map(|_| IrExp::Bits(B64::new(0, 64))));
        let results = run_all_with_bindings(
            branch,
            vec![
                Instr::Goto(1),
                Instr::Decl(data, IrTy::Bits(8), info()),
                Instr::Decl(length, IrTy::I128, info()),
                Instr::Decl(vector, IrTy::Vector(Box::new(IrTy::Bits(32))), info()),
                Instr::Jump(IrExp::Id(branch), 7, info()),
                Instr::Copy(Loc::Id(data), IrExp::Bits(B64::new(1, 8)), info()),
                Instr::Goto(8),
                Instr::Copy(Loc::Id(data), IrExp::Bits(B64::new(2, 8)), info()),
                Instr::PrimopUnary(Loc::Id(length), unary["sail_unsigned"], IrExp::Id(data), info()),
                Instr::PrimopVariadic(Loc::Id(vector), variadic["isla_read_vreg"], args, info()),
                Instr::PrimopUnary(Loc::Id(RETURN), unary["length"], IrExp::Id(vector), info()),
                Instr::End,
            ],
            IrTy::I128,
            ExecutionOptions::default().with_path_merging(enabled),
            HashMap::default(),
        );
        let mut lengths = Vec::new();
        for result in results {
            match result {
                Val::I128(n) => lengths.push(n),
                _ => panic!("执行结果异常"),
            }
        }
        lengths.sort_unstable();
        assert_eq!(lengths, vec![1, 2], "必须保留两个真实的候选长度");
    }
}

#[test]
fn mask_width_after_merge() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let source = info();
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let condition = solver.declare_const(Ty::Bool, source);
    let checkpoint = isla_lib::smt::checkpoint(&mut solver);
    let mut symtab = Symtab::new();
    symtab.intern("zpc");
    let entry = symtab.intern("zentry");
    let branch = test_name(310);
    let data = test_name(311);
    let length = test_name(312);
    let mask = test_name(313);
    let unary = primop::unary_primops::<B64>();
    let mut defs = vec![
        IrDef::Val(entry, vec![IrTy::Bool], IrTy::AnyBits),
        IrDef::Fn(
            entry,
            vec![branch],
            vec![
                Instr::Decl(data, IrTy::Bits(8), source),
                Instr::Decl(length, IrTy::I128, source),
                Instr::Decl(mask, IrTy::AnyBits, source),
                Instr::Jump(IrExp::Id(branch), 6, source),
                Instr::Copy(Loc::Id(data), IrExp::Bits(B64::new(1, 8)), source),
                Instr::Goto(7),
                Instr::Copy(Loc::Id(data), IrExp::Bits(B64::new(2, 8)), source),
                Instr::PrimopUnary(Loc::Id(length), unary["sail_unsigned"], IrExp::Id(data), source),
                Instr::PrimopVariadic(
                    Loc::Id(mask),
                    model_primitives()["isla_mask_from_low_bits"],
                    vec![
                        IrExp::Id(length),
                        IrExp::Bits(B64::BIT_ZERO),
                        IrExp::Bits(B64::BIT_ZERO),
                        IrExp::Bits(B64::new(3, 8)),
                    ],
                    source,
                ),
                Instr::Copy(Loc::Id(RETURN), IrExp::Id(mask), source),
                Instr::End,
            ],
        ),
    ];
    let type_info = IRTypeInfo::new(&defs);
    let config = retry_test_config(&symtab, &type_info);
    let arch = isla_lib::init::initialize_architecture(
        &mut defs,
        symtab,
        type_info,
        &config,
        isla_lib::ir::AssertionMode::Optimistic,
        false,
    );
    for enabled in [false, true] {
        let coverage = Mutex::new(Vec::new());
        execute_ir_function_with_checkpoint_and_limits(
            "zentry",
            &[Val::Symbolic(condition)],
            &arch.shared_state,
            &arch.regs,
            &arch.lets,
            &coverage,
            &|_, _, result, _, mut solver, coverage| {
                let Ok((Run::Finished(value), _)) = result else { panic!("掩码夹具须正常返回") };
                let (direction, expected) = match primop::length(value.clone(), &mut solver, source).unwrap() {
                    Val::I128(1) => (false, bits64(1, 1)),
                    Val::I128(2) => (true, bits64(3, 2)),
                    width => panic!("掩码位宽异常：{width:?}"),
                };
                // 证明返回值和位宽只对应预期的分支，并确认该分支可达。
                assert_eq!(solver.check_sat(source), SmtResult::Sat);
                let wrong_branch = Exp::Eq(Box::new(Exp::Var(condition)), Box::new(Exp::Bool(!direction)));
                let actual = smt_value(&value, source).unwrap();
                let wrong_mask = Exp::Neq(Box::new(actual), Box::new(expected));
                let counterexample = Exp::Or(Box::new(wrong_branch), Box::new(wrong_mask));
                assert_eq!(solver.check_sat_with(&counterexample, source), SmtResult::Unsat);
                coverage.lock().unwrap().push(direction);
            },
            checkpoint.clone(),
            None,
            TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(enabled)),
        );
        let mut coverage = coverage.into_inner().unwrap();
        coverage.sort_unstable();
        assert_eq!(coverage, [false, true]);
    }
}

#[test]
fn configured_function_replacement_builds_source_mask() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let model = r#"
            register zPC : %i64
            val zmask = "isla_init_mask" : (%i, %i, %i, %i, %bv) -> %bv
            val zsource : (%i, %i, %i, %i, %bv) -> %bv
            fn zsource(zn, zstart, zend, zreal, zvm) {
                return = 0x00;
                end;
            }
        "#;
    let replacement = r#"
[function_replacements]
source = """
fn zsource(zn, zstart, zend, zreal, zvm) {
    return = zmask(zn, zstart, zend, zreal, zvm);
    end;
}
"""
"#;
    let mut symtab = Symtab::new();
    let mut defs =
        isla_lib::ir_parser::IrParser::new().parse(&mut symtab, isla_lib::ir_lexer::new_ir_lexer(model)).unwrap();
    let type_info = IRTypeInfo::new(&defs);
    let base = include_str!("../../../../../test/linearize/base.toml").replace("pc = \"pc\"", "pc = \"PC\"");
    let mut config = ISAConfig::parse(&format!("{base}\n{replacement}"), None, &symtab, &type_info).unwrap();
    config.model_primops.extend(vector_primops::<B64>());
    let arch = isla_lib::init::initialize_architecture(
        &mut defs,
        symtab,
        type_info,
        &config,
        isla_lib::ir::AssertionMode::Pessimistic,
        false,
    );
    for (start, end, real, mask, expected) in
        [(1, 4, 4, 0xff, 0x0e), (0, 3, 8, 0x55, 0x05), (3, 7, 8, 0x55, 0x50), (0, -1, 8, 0xff, 0x00)]
    {
        let result = Mutex::new(None);
        execute_ir_function_with_limits(
            "zsource",
            &[Val::I128(8), Val::I128(start), Val::I128(end), Val::I128(real), Val::Bits(B64::new(mask, 8))],
            &arch.shared_state,
            &arch.regs,
            &arch.lets,
            &result,
            &|_, _, execution, _, _, result| {
                let Ok((Run::Finished(value), _)) = execution else { panic!("掩码替换函数应正常返回") };
                *result.lock().unwrap() = Some(value);
            },
            TaskState::new(),
        );
        assert_eq!(result.into_inner().unwrap(), Some(Val::Bits(B64::new(expected, 8))));
    }
}
