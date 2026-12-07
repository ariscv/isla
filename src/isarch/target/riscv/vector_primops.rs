//! Sail RISC-V 向量模型的显式原语注册与布局实现。
use isla_lib::bitvector::{b64::B64, BV};
use isla_lib::error::ExecError;
use isla_lib::error::LengthRetry;
use isla_lib::executor::LocalFrame;
use isla_lib::ir::{Def as IrDef, Name, Val};
use isla_lib::primop::{
    concrete_bit, concrete_i128_arg, concretize_proven_i128, expect_bits_arg, expect_concrete_len, expect_i128_arg,
    expect_vector_arg, int_exp_128, mask_bit_condition, select_value, smt_zeros, symbolic_bit, Condition, Effect,
    ModelPrimop,
};
use isla_lib::primop_util::{length_bits, smt_i128, smt_value};
use isla_lib::smt::{
    smtlib::{bits64, Def, Exp},
    Solver, Sym,
};
use isla_lib::source_loc::SourceLoc;
use std::collections::HashMap;

#[cfg(test)]
mod tests;

pub(crate) fn legacy_vector_primops<B: BV>(defs: &[IrDef<Name, B>]) -> HashMap<String, ModelPrimop<B>> {
    let provider: HashMap<_, _> = vector_primops().collect();
    if defs.iter().any(|def| matches!(def, IrDef::Extern(_, false, binding, ..) if provider.contains_key(binding))) {
        provider
    } else {
        HashMap::new()
    }
}

pub fn vector_primops<B: BV>() -> impl Iterator<Item = (String, ModelPrimop<B>)> {
    [
        (
            "isla_read_vreg",
            ModelPrimop { implementation: isla_read_vreg, effect: Effect::Pure, retry_operands: &[0, 1, 2] },
        ),
        ("isla_init_mask", ModelPrimop { implementation: isla_init_mask, effect: Effect::Pure, retry_operands: &[] }),
        (
            "isla_fixed_rounding_incr",
            ModelPrimop { implementation: isla_fixed_rounding_incr, effect: Effect::WritesState, retry_operands: &[] },
        ),
        (
            "isla_mask_from_low_bits",
            ModelPrimop { implementation: isla_mask_from_low_bits, effect: Effect::WritesState, retry_operands: &[0] },
        ),
        (
            "isla_masktypei_result",
            ModelPrimop { implementation: isla_masktypei_result, effect: Effect::Pure, retry_operands: &[] },
        ),
        (
            "isla_masktypev_result",
            ModelPrimop { implementation: isla_masktypev_result, effect: Effect::Pure, retry_operands: &[] },
        ),
        (
            "isla_pack_vreg",
            ModelPrimop { implementation: isla_pack_vreg, effect: Effect::Pure, retry_operands: &[0, 1] },
        ),
    ]
    .into_iter()
    .map(|(name, definition)| (name.into(), definition))
}

fn vreg_element<B: BV>(
    reg: Val<B>,
    offset: u32,
    sew: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match reg {
        Val::Bits(bits) => match bits.slice(offset, sew) {
            Some(element) => Ok(Val::Bits(element)),
            None => Err(ExecError::Type(format!("isla_read_vreg concrete slice {} {}", offset, sew), info)),
        },
        Val::Symbolic(reg) => {
            solver.define_bitvector(Exp::Extract(offset + sew - 1, offset, Box::new(Exp::Var(reg))), info).into()
        }
        value => Err(ExecError::Type(format!("isla_read_vreg element {:?}", value), info)),
    }
}

fn isla_read_vreg_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 11 {
        return Err(ExecError::Type(format!("isla_read_vreg expected 11 arguments, got {}", args.len()), info));
    }

    let [num_elem_arg, sew_arg, vrid_arg] = std::array::from_fn(|i| args[i].clone());
    let regs = args
        .into_iter()
        .skip(3)
        .map(|arg| expect_bits_arg(arg, "isla_read_vreg register", solver, info))
        .collect::<Result<Vec<_>, _>>()?;

    let vlen = length_bits(&regs[0], solver, info)?;
    for reg in &regs[1..] {
        if length_bits(reg, solver, info)? != vlen {
            return Err(ExecError::Type("isla_read_vreg register width mismatch".to_string(), info));
        }
    }

    if solver.region_queries_deferred()
        && [&num_elem_arg, &sew_arg, &vrid_arg].iter().any(|v| matches!(v, Val::Symbolic(_)))
    {
        return read_symbolic_layout(num_elem_arg, sew_arg, vrid_arg, &regs, vlen, solver, info);
    }
    let sew = expect_concrete_len(sew_arg, "isla_read_vreg", solver, info)?;
    let sew = u32::try_from(sew).map_err(|_| ExecError::Overflow)?;
    let vrid = concretize_proven_i128(vrid_arg, solver, info)?;
    if matches!(vrid, Val::Symbolic(_)) {
        return Err(ExecError::SymbolicLength("isla_read_vreg", info, LengthRetry::Registered));
    }
    let vrid = usize::try_from(expect_i128_arg(&vrid, "isla_read_vreg vrid", solver, info)?)
        .map_err(|_| ExecError::Overflow)?;

    if !matches!(sew, 8 | 16 | 32 | 64) {
        return Err(ExecError::Type(format!("isla_read_vreg invalid SEW {}", sew), info));
    }

    if vlen == 0 || vlen % sew != 0 {
        return Err(ExecError::Type(format!("isla_read_vreg invalid VLEN {} for SEW {}", vlen, sew), info));
    }
    let elem_per_reg = (vlen / sew) as usize;
    let max_num_elem = elem_per_reg * regs.len();
    let num_elem = expect_concrete_len(num_elem_arg, "isla_read_vreg", solver, info)?;
    if num_elem > max_num_elem || vrid >= 32 {
        return Err(ExecError::Type(format!("isla_read_vreg out of range num_elem={} vrid={}", num_elem, vrid), info));
    }

    let mut result = Vec::with_capacity(num_elem);
    for i in 0..num_elem {
        let reg_index = i / elem_per_reg;
        let elem_index = i % elem_per_reg;
        result.push(vreg_element(regs[reg_index].clone(), (elem_index as u32) * sew, sew, solver, info)?);
    }

    Ok(Val::Vector(result))
}

fn isla_read_vreg<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_read_vreg_internal(args, solver, info)
}

fn bool_bit_exp(cond: Exp<Sym>) -> Exp<Sym> {
    Exp::Ite(Box::new(cond), Box::new(Exp::Bits64(B64::BIT_ONE)), Box::new(Exp::Bits64(B64::BIT_ZERO)))
}

fn bits_nonzero_exp<B: BV>(bits: &Val<B>, high: u32, low: u32, info: SourceLoc) -> Result<Exp<Sym>, ExecError> {
    if high < low {
        return Ok(Exp::Bool(false));
    }
    let width = high - low + 1;
    let slice = if high == low {
        symbolic_bit(bits, low, info)?
    } else {
        Exp::Extract(high, low, Box::new(smt_value(bits, info)?))
    };
    Ok(Exp::Neq(Box::new(slice), Box::new(smt_zeros(i128::from(width)))))
}

fn bits_eq_u64<B: BV>(
    bits: &Val<B>,
    expected: u64,
    width: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Exp<Sym>, ExecError> {
    let actual_width = length_bits(bits, solver, info)?;
    if actual_width != width {
        return Err(ExecError::Type(format!("bits_eq_u64 width {} != {}", actual_width, width), info));
    }
    Ok(Exp::Eq(Box::new(smt_value(bits, info)?), Box::new(bits64(expected, width))))
}

fn fixed_rounding_incr_for_shift<B: BV>(
    vec_elem: &Val<B>,
    shift: u32,
    rounding_mode: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Exp<Sym>, ExecError> {
    if shift == 0 {
        return Ok(Exp::Bits64(B64::BIT_ZERO));
    }

    let round_bit = symbolic_bit(vec_elem, shift - 1, info)?;
    let sticky_before_round = if shift == 1 {
        Exp::Bits64(B64::BIT_ZERO)
    } else {
        bool_bit_exp(bits_nonzero_exp(vec_elem, shift - 2, 0, info)?)
    };
    let sticky_through_round = bool_bit_exp(bits_nonzero_exp(vec_elem, shift - 1, 0, info)?);
    let next_bit = symbolic_bit(vec_elem, shift, info)?;

    let rnu = round_bit.clone();
    let rne =
        Exp::Bvand(Box::new(round_bit), Box::new(Exp::Bvor(Box::new(sticky_before_round), Box::new(next_bit.clone()))));
    let rtz = Exp::Bits64(B64::BIT_ZERO);
    let rod = Exp::Bvand(Box::new(Exp::Bvnot(Box::new(next_bit))), Box::new(sticky_through_round));

    Ok(Exp::Ite(
        Box::new(bits_eq_u64(rounding_mode, 0, 2, solver, info)?),
        Box::new(rnu),
        Box::new(Exp::Ite(
            Box::new(bits_eq_u64(rounding_mode, 1, 2, solver, info)?),
            Box::new(rne),
            Box::new(Exp::Ite(Box::new(bits_eq_u64(rounding_mode, 2, 2, solver, info)?), Box::new(rtz), Box::new(rod))),
        )),
    ))
}

fn concrete_low_nonzero<B: BV>(bits: B, high: u32) -> Result<bool, ExecError> {
    for bit in 0..=high {
        if concrete_bit(bits, bit)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn fixed_rounding_incr_concrete<B: BV>(vec_elem: B, shift: i128, rounding_mode: B) -> Result<Val<B>, ExecError> {
    if shift < 0 || shift >= i128::from(vec_elem.len()) {
        return Err(ExecError::Overflow);
    }
    if shift == 0 {
        return Ok(Val::Bits(B::BIT_ZERO));
    }

    let shift = u32::try_from(shift).map_err(|_| ExecError::Overflow)?;
    let increment = match rounding_mode.unsigned() {
        0 => concrete_bit(vec_elem, shift - 1)?,
        1 => {
            concrete_bit(vec_elem, shift - 1)?
                && ((shift != 1 && concrete_low_nonzero(vec_elem, shift - 2)?) || concrete_bit(vec_elem, shift)?)
        }
        2 => false,
        3 => !concrete_bit(vec_elem, shift)? && concrete_low_nonzero(vec_elem, shift - 1)?,
        _ => return Err(ExecError::Overflow),
    };

    Ok(Val::Bits(if increment { B::BIT_ONE } else { B::BIT_ZERO }))
}

fn isla_fixed_rounding_incr_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 3 {
        return Err(ExecError::Type(
            format!("isla_fixed_rounding_incr expected 3 arguments, got {}", args.len()),
            info,
        ));
    }

    let vec_elem = expect_bits_arg(args[0].clone(), "isla_fixed_rounding_incr vec_elem", solver, info)?;
    let shift_amount = concretize_proven_i128(args[1].clone(), solver, info)?;
    let rounding_mode = expect_bits_arg(args[2].clone(), "isla_fixed_rounding_incr rounding_mode", solver, info)?;
    let len = length_bits(&vec_elem, solver, info)?;
    if len == 0 {
        return Err(ExecError::Type("isla_fixed_rounding_incr empty vec_elem".to_string(), info));
    }

    if let (Val::Bits(vec_elem_bits), Some(shift), Val::Bits(rounding_mode_bits)) =
        (&vec_elem, concrete_i128_arg(&shift_amount), &rounding_mode)
    {
        return fixed_rounding_incr_concrete(*vec_elem_bits, shift, *rounding_mode_bits);
    }

    let shift_exp = int_exp_128(&shift_amount, solver, "isla_fixed_rounding_incr shift_amount", info)?;
    solver.add(Def::Assert(Exp::Bvsge(Box::new(shift_exp.clone()), Box::new(smt_i128(0)))));
    solver.add(Def::Assert(Exp::Bvslt(Box::new(shift_exp.clone()), Box::new(smt_i128(i128::from(len))))));

    let mut exp = Exp::Bits64(B64::BIT_ZERO);
    for shift in (0..len).rev() {
        exp = Exp::Ite(
            Box::new(Exp::Eq(Box::new(shift_exp.clone()), Box::new(smt_i128(i128::from(shift))))),
            Box::new(fixed_rounding_incr_for_shift(&vec_elem, shift, &rounding_mode, solver, info)?),
            Box::new(exp),
        );
    }

    solver.define_bitvector(exp, info).into()
}

fn isla_fixed_rounding_incr<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_fixed_rounding_incr_internal(args, solver, info)
}

fn isla_init_mask_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 5 {
        return Err(ExecError::Type(format!("isla_init_mask expected 5 arguments, got {}", args.len()), info));
    }

    let num_elem = concrete_i128_arg(&args[0]);
    let start_element = concrete_i128_arg(&args[1]);
    let end_element = concrete_i128_arg(&args[2]);
    let real_num_elem = concrete_i128_arg(&args[3]);
    let vm_val = expect_bits_arg(args[4].clone(), "isla_init_mask vm", solver, info)?;
    let len = length_bits(&vm_val, solver, info)?;

    if let Some(num_elem) = num_elem {
        if num_elem < 0 || num_elem as u32 != len {
            return Err(ExecError::Type(format!("isla_init_mask num_elem {} != mask length {}", num_elem, len), info));
        }
    }

    if len == 0 {
        return Ok(Val::Bits(B::zeros(0)));
    }

    if let (Some(start_element), Some(end_element), Some(real_num_elem), Val::Bits(vm_bits)) =
        (start_element, end_element, real_num_elem, &vm_val)
    {
        let mut bits = vec![false; len as usize];
        for i in 0..len {
            let index = i128::from(i);
            bits[i as usize] =
                start_element <= index && index <= end_element && index < real_num_elem && concrete_bit(*vm_bits, i)?;
        }

        if len <= B::MAX_WIDTH {
            let mut value = B::zeros(len);
            for (i, bit) in bits.iter().enumerate() {
                if *bit {
                    value = value.set_slice(i as u32, B::BIT_ONE);
                }
            }
            return Ok(Val::Bits(value));
        }

        return solver.define_bitvector(Exp::Bits(bits), info).into();
    }

    let start_element = int_exp_128(&args[1], solver, "isla_init_mask start", info)?;
    let end_element = int_exp_128(&args[2], solver, "isla_init_mask end", info)?;
    let real_num_elem = int_exp_128(&args[3], solver, "isla_init_mask real_num_elem", info)?;

    let mut exp = None;
    for i in (0..len).rev() {
        let index = smt_i128(i128::from(i));
        let active = Exp::And(
            Box::new(Exp::And(
                Box::new(Exp::Bvsle(Box::new(start_element.clone()), Box::new(index.clone()))),
                Box::new(Exp::Bvsle(Box::new(index.clone()), Box::new(end_element.clone()))),
            )),
            Box::new(Exp::And(
                Box::new(Exp::Bvslt(Box::new(index), Box::new(real_num_elem.clone()))),
                Box::new(Exp::Eq(Box::new(symbolic_bit(&vm_val, i, info)?), Box::new(Exp::Bits64(B64::BIT_ONE)))),
            )),
        );
        let bit = Exp::Ite(Box::new(active), Box::new(Exp::Bits64(B64::BIT_ONE)), Box::new(Exp::Bits64(B64::BIT_ZERO)));
        exp = Some(match exp {
            Some(acc) => Exp::Concat(Box::new(acc), Box::new(bit)),
            None => bit,
        });
    }

    solver.define_bitvector(exp.expect("non-empty mask expression"), info).into()
}

fn isla_init_mask<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_init_mask_internal(args, solver, info)
}

fn isla_mask_from_low_bits_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 4 && args.len() != 5 {
        return Err(ExecError::Type(
            format!("isla_mask_from_low_bits expected 4 or 5 arguments, got {}", args.len()),
            info,
        ));
    }

    let num_elem_arg = concretize_proven_i128(args[0].clone(), solver, info)?;
    let num_elem_concrete = concrete_i128_arg(&num_elem_arg);
    let num_elem = int_exp_128(&num_elem_arg, solver, "isla_mask_from_low_bits num_elem", info)?;
    let vm = expect_bits_arg(args[1].clone(), "isla_mask_from_low_bits vm", solver, info)?;
    let fill = expect_bits_arg(args[2].clone(), "isla_mask_from_low_bits fill", solver, info)?;
    let source = expect_bits_arg(args[3].clone(), "isla_mask_from_low_bits source", solver, info)?;
    let source_len = length_bits(&source, solver, info)?;
    let len = if args.len() == 5 {
        let width_template = expect_bits_arg(args[4].clone(), "isla_mask_from_low_bits width_template", solver, info)?;
        length_bits(&width_template, solver, info)?
    } else if let Some(num_elem) = num_elem_concrete {
        if num_elem < 0 {
            return Err(ExecError::Type(
                format!("isla_mask_from_low_bits num_elem {} out of width {}", num_elem, source_len),
                info,
            ));
        }
        u32::try_from(num_elem).map_err(|_| ExecError::Overflow)?
    } else {
        return Err(ExecError::SymbolicLength("isla_mask_from_low_bits", info, LengthRetry::Registered));
    };

    if length_bits(&vm, solver, info)? != 1 {
        return Err(ExecError::Type("isla_mask_from_low_bits vm must be one bit".to_string(), info));
    }
    if length_bits(&fill, solver, info)? != 1 {
        return Err(ExecError::Type("isla_mask_from_low_bits fill must be one bit".to_string(), info));
    }
    if len == 0 {
        return Ok(Val::Bits(B::zeros(0)));
    }

    if source_len < len {
        return Err(ExecError::Type(
            format!("isla_mask_from_low_bits source width {} < result width {}", source_len, len),
            info,
        ));
    }

    if let (Some(num_elem), Val::Bits(vm_bits), Val::Bits(fill_bits), Val::Bits(source_bits)) =
        (num_elem_concrete, &vm, &fill, &source)
    {
        if num_elem < 0 || num_elem > i128::from(len) {
            return Err(ExecError::Type(
                format!("isla_mask_from_low_bits num_elem {} out of width {}", num_elem, len),
                info,
            ));
        }
        let fill_is_one = concrete_bit(*fill_bits, 0)?;
        let vm_enabled = concrete_bit(*vm_bits, 0)?;
        let mut bits = B::zeros(len);
        for i in 0..len {
            let use_fill = vm_enabled || i128::from(i) >= num_elem;
            let bit_is_one = if use_fill { fill_is_one } else { concrete_bit(*source_bits, i)? };
            if bit_is_one {
                bits = bits.set_slice(i, B::BIT_ONE);
            }
        }
        return Ok(Val::Bits(bits));
    }

    solver.add(Def::Assert(Exp::Bvsge(Box::new(num_elem.clone()), Box::new(smt_i128(0)))));
    solver.add(Def::Assert(Exp::Bvsle(Box::new(num_elem.clone()), Box::new(smt_i128(i128::from(len))))));

    let vm_enabled = Exp::Eq(Box::new(symbolic_bit(&vm, 0, info)?), Box::new(Exp::Bits64(B64::BIT_ONE)));
    let fill_bit = symbolic_bit(&fill, 0, info)?;

    let mut exp = None;
    for i in (0..len).rev() {
        let outside_low_bits = Exp::Bvsle(Box::new(num_elem.clone()), Box::new(smt_i128(i128::from(i))));
        let use_fill = Exp::Or(Box::new(vm_enabled.clone()), Box::new(outside_low_bits));
        let bit = Exp::Ite(Box::new(use_fill), Box::new(fill_bit.clone()), Box::new(symbolic_bit(&source, i, info)?));
        exp = Some(match exp {
            Some(acc) => Exp::Concat(Box::new(acc), Box::new(bit)),
            None => bit,
        });
    }

    solver.define_bitvector(exp.expect("non-empty mask expression"), info).into()
}

fn isla_mask_from_low_bits<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_mask_from_low_bits_internal(args, solver, info)
}

fn active_body_condition<B: BV>(
    index: u32,
    start_element: &Val<B>,
    end_element: &Val<B>,
    real_num_elem: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Condition, ExecError> {
    if let (Some(start_element), Some(end_element), Some(real_num_elem)) =
        (concrete_i128_arg(start_element), concrete_i128_arg(end_element), concrete_i128_arg(real_num_elem))
    {
        let index = i128::from(index);
        return Ok(Condition::Concrete(start_element <= index && index <= end_element && index < real_num_elem));
    }

    let index = smt_i128(i128::from(index));
    Ok(Condition::Symbolic(Exp::And(
        Box::new(Exp::And(
            Box::new(Exp::Bvsle(
                Box::new(int_exp_128(start_element, solver, "isla_masktypei_result start", info)?),
                Box::new(index.clone()),
            )),
            Box::new(Exp::Bvsle(
                Box::new(index.clone()),
                Box::new(int_exp_128(end_element, solver, "isla_masktypei_result end", info)?),
            )),
        )),
        Box::new(Exp::Bvslt(
            Box::new(index),
            Box::new(int_exp_128(real_num_elem, solver, "isla_masktypei_result real_num_elem", info)?),
        )),
    )))
}

fn isla_masktypei_result_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 8 {
        return Err(ExecError::Type(format!("isla_masktypei_result expected 8 arguments, got {}", args.len()), info));
    }

    let num_elem = concrete_i128_arg(&args[0]);
    let vm_val = expect_bits_arg(args[4].clone(), "isla_masktypei_result vm", solver, info)?;
    let imm_val = expect_bits_arg(args[5].clone(), "isla_masktypei_result imm", solver, info)?;
    let vs2_val = expect_vector_arg(args[6].clone(), "isla_masktypei_result vs2", solver, info)?;
    let vd_val = expect_vector_arg(args[7].clone(), "isla_masktypei_result vd", solver, info)?;
    let len = length_bits(&vm_val, solver, info)? as usize;

    if let Some(num_elem) = num_elem {
        if num_elem < 0 || num_elem as usize != len {
            return Err(ExecError::Type(
                format!("isla_masktypei_result num_elem {} != mask length {}", num_elem, len),
                info,
            ));
        }
    }
    if vs2_val.len() != len || vd_val.len() != len {
        return Err(ExecError::Type(
            format!("isla_masktypei_result length mismatch mask={} vs2={} vd={}", len, vs2_val.len(), vd_val.len()),
            info,
        ));
    }

    let mut result = Vec::with_capacity(len);
    for i in 0..len {
        let body = active_body_condition(i as u32, &args[1], &args[2], &args[3], solver, info)?;
        let body_value = match body {
            Condition::Concrete(false) => vd_val[i].clone(),
            Condition::Concrete(true) => {
                select_value(mask_bit_condition(&vm_val, i as u32, solver, info)?, &imm_val, &vs2_val[i], solver, info)?
            }
            condition @ Condition::Symbolic(_) => {
                let merged = select_value(
                    mask_bit_condition(&vm_val, i as u32, solver, info)?,
                    &imm_val,
                    &vs2_val[i],
                    solver,
                    info,
                )?;
                select_value(condition, &merged, &vd_val[i], solver, info)?
            }
        };
        result.push(body_value);
    }

    Ok(Val::Vector(result))
}

fn isla_masktypei_result<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_masktypei_result_internal(args, solver, info)
}

fn isla_masktypev_result_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 8 {
        return Err(ExecError::Type(format!("isla_masktypev_result expected 8 arguments, got {}", args.len()), info));
    }

    let num_elem = concrete_i128_arg(&args[0]);
    let vm_val = expect_bits_arg(args[4].clone(), "isla_masktypev_result vm", solver, info)?;
    let vs1_val = expect_vector_arg(args[5].clone(), "isla_masktypev_result vs1", solver, info)?;
    let vs2_val = expect_vector_arg(args[6].clone(), "isla_masktypev_result vs2", solver, info)?;
    let vd_val = expect_vector_arg(args[7].clone(), "isla_masktypev_result vd", solver, info)?;
    let len = length_bits(&vm_val, solver, info)? as usize;

    if let Some(num_elem) = num_elem {
        if num_elem < 0 || num_elem as usize != len {
            return Err(ExecError::Type(
                format!("isla_masktypev_result num_elem {} != mask length {}", num_elem, len),
                info,
            ));
        }
    }
    if vs1_val.len() != len || vs2_val.len() != len || vd_val.len() != len {
        return Err(ExecError::Type(
            format!(
                "isla_masktypev_result length mismatch mask={} vs1={} vs2={} vd={}",
                len,
                vs1_val.len(),
                vs2_val.len(),
                vd_val.len()
            ),
            info,
        ));
    }

    let mut result = Vec::with_capacity(len);
    for i in 0..len {
        let body = active_body_condition(i as u32, &args[1], &args[2], &args[3], solver, info)?;
        let body_value = match body {
            Condition::Concrete(false) => vd_val[i].clone(),
            Condition::Concrete(true) => select_value(
                mask_bit_condition(&vm_val, i as u32, solver, info)?,
                &vs1_val[i],
                &vs2_val[i],
                solver,
                info,
            )?,
            condition @ Condition::Symbolic(_) => {
                let merged = select_value(
                    mask_bit_condition(&vm_val, i as u32, solver, info)?,
                    &vs1_val[i],
                    &vs2_val[i],
                    solver,
                    info,
                )?;
                select_value(condition, &merged, &vd_val[i], solver, info)?
            }
        };
        result.push(body_value);
    }

    Ok(Val::Vector(result))
}

fn isla_masktypev_result<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_masktypev_result_internal(args, solver, info)
}

fn pack_vreg_bits<B: BV>(elements: &[Val<B>], solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let mut concrete = Some(B::zeros(0));
    let mut exp = None;

    for element in elements.iter().rev() {
        let element_bits = expect_bits_arg(element.clone(), "isla_pack_vreg element", solver, info)?;
        if let (Some(acc), Val::Bits(bits)) = (concrete, &element_bits) {
            concrete = acc.append(*bits);
        } else {
            concrete = None;
        }

        let element_exp = smt_value(&element_bits, info)?;
        exp = Some(match exp {
            Some(acc) => Exp::Concat(Box::new(acc), Box::new(element_exp)),
            None => element_exp,
        });
    }

    match concrete {
        Some(bits) => Ok(Val::Bits(bits)),
        None => solver.define_bitvector(exp.expect("packed vreg has at least one element"), info).into(),
    }
}

fn pack_vreg_values<B: BV>(
    sew: u32,
    vlen: u32,
    values: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if !matches!(sew, 8 | 16 | 32 | 64) || vlen == 0 || vlen % sew != 0 {
        return Err(ExecError::Type(format!("isla_pack_vreg invalid SEW/VLEN {}/{}", sew, vlen), info));
    }

    let elem_per_reg = (vlen / sew) as usize;
    let zero = Val::Bits(B::zeros(sew));
    let mut registers = Vec::with_capacity(8);

    for reg in 0..8 {
        let mut elements = Vec::with_capacity(elem_per_reg);
        for i in 0..elem_per_reg {
            let index = reg * elem_per_reg + i;
            elements.push(values.get(index).cloned().unwrap_or_else(|| zero.clone()));
        }
        registers.push(pack_vreg_bits(&elements, solver, info)?);
    }

    Ok(Val::Vector(registers))
}

fn isla_pack_vreg_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 3 {
        return Err(ExecError::Type(format!("isla_pack_vreg expected 3 arguments, got {}", args.len()), info));
    }

    let sew = expect_concrete_len(args[0].clone(), "isla_pack_vreg", solver, info)?;
    let sew = u32::try_from(sew).map_err(|_| ExecError::Overflow)?;
    let vlen = expect_concrete_len(args[1].clone(), "isla_pack_vreg", solver, info)?;
    let vlen = u32::try_from(vlen).map_err(|_| ExecError::Overflow)?;
    let values = expect_vector_arg(args[2].clone(), "isla_pack_vreg vector", solver, info)?;

    pack_vreg_values(sew, vlen, values, solver, info)
}

fn isla_pack_vreg<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_pack_vreg_internal(args, solver, info)
}

/// 寄存器参数已经求值。各 SEW 布局只参与纯切片，合法输入在出口按元素数和
/// 寄存器宽度联合认证。每个元素保留同一个 SEW 符号，元素数只存一次。
fn read_symbolic_layout<B: BV>(
    count: Val<B>,
    sew: Val<B>,
    vrid: Val<B>,
    regs: &[Val<B>],
    vlen: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let count = concretize_proven_i128(count, solver, info)?;
    let sew = concretize_proven_i128(sew, solver, info)?;
    let count_exp = int_exp_128(&count, solver, "isla_read_vreg count", info)?;
    let sew_exp = int_exp_128(&sew, solver, "isla_read_vreg SEW", info)?;
    let vrid_exp = int_exp_128(&vrid, solver, "isla_read_vreg vrid", info)?;
    let known_width = concrete_i128_arg(&sew);
    let known_count = concrete_i128_arg(&count);
    let mut layouts = Vec::new();
    let mut valid = Exp::Bool(false);
    for width in [8, 16, 32, 64] {
        if vlen == 0 || vlen % width != 0 || known_width.is_some_and(|s| s != i128::from(width)) {
            continue;
        }
        let per_reg = (vlen / width) as usize;
        let capacity = per_reg * regs.len();
        if known_count.is_some_and(|c| c < 0 || c > capacity as i128) {
            continue;
        }
        let selected = Exp::Eq(Box::new(sew_exp.clone()), Box::new(smt_i128(i128::from(width))));
        let fits = Exp::Bvule(Box::new(count_exp.clone()), Box::new(smt_i128(capacity as i128)));
        let layout = Exp::And(Box::new(selected.clone()), Box::new(fits));
        valid = Exp::Or(Box::new(valid), Box::new(layout));
        layouts.push((width, selected, per_reg, capacity));
    }
    let Some(&(cap, _, _, _)) = layouts.last() else {
        return Err(ExecError::Type("isla_read_vreg invalid vector layout".to_string(), info));
    };
    let valid_id = Exp::Bvult(Box::new(vrid_exp), Box::new(smt_i128(32)));
    assert!(solver.defer_safety_check(&Exp::And(Box::new(valid_id), Box::new(valid)), "vreg_layout", info));

    let mut capacity = layouts[0].3;
    if let Some(n) = known_count {
        capacity = usize::try_from(n).expect("合法布局的元素数非负");
    } else if let Exp::Var(n) = count_exp {
        if let Some(max) = solver.structural_unsigned_upper(n) {
            capacity = capacity.min(usize::try_from(max).unwrap_or(usize::MAX));
        }
    }
    let element_len = if layouts.len() > 1 {
        Some(match sew_exp {
            Exp::Var(s) => s,
            e => solver.define_const(e, info),
        })
    } else {
        None
    };
    let mut slots = Vec::with_capacity(capacity);
    for i in 0..capacity {
        if let [(width, _, per_reg, _)] = layouts.as_slice() {
            slots.push(vreg_element(regs[i / per_reg].clone(), (i % per_reg) as u32 * width, *width, solver, info)?);
            continue;
        }
        let mut data = smt_zeros(i128::from(cap));
        for (width, selected, per_reg, limit) in &layouts {
            // 该布局中的此槽不可见，不从寄存器组越界读取。
            if i >= *limit {
                continue;
            }
            let v = vreg_element(regs[i / per_reg].clone(), (i % per_reg) as u32 * width, *width, solver, info)?;
            let element = smt_value(&v, info)?;
            let padded = if cap == *width { element } else { Exp::ZeroExtend(cap - width, Box::new(element)) };
            data = Exp::Ite(Box::new(selected.clone()), Box::new(padded), Box::new(data));
        }
        slots.push(Val::SymBits { data: solver.define_bitvector(data, info), len: element_len.unwrap(), cap });
    }
    if known_count.is_some() && element_len.is_none() {
        Ok(Val::Vector(slots))
    } else {
        let len = match count_exp {
            Exp::Var(s) => s,
            e => solver.define_const(e, info),
        };
        Ok(Val::VectorPrefix { len, slots })
    }
}
