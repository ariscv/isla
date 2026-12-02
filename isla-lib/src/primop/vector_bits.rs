//! 有限全域查表和 exclusive 前缀计数。接口只描述数学运算，表由调用者提供。
use super::*;

/// K位无符号索引选择2^K项中的一项，vector下标0对应索引0。
/// 要求K>0、表长恰为2^K、表项为同一正位宽；域不匹配直接报类型错误。
/// 直接按索引位建立平衡选择树，不经过Sail整数转换或索引范围查询。
pub(super) fn lookup_bits<B: BV>(
    index: Val<B>,
    table: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let index = expect_bits_arg(index, "lookup_bits index", solver, info)?;
    let width = length_bits(&index, solver, info)?;
    let table = expect_vector_arg(table, "lookup_bits table", solver, info)?;
    if width == 0 || width >= usize::BITS || table.len() != (1usize << width) {
        return Err(ExecError::Type(
            "lookup_bits requires exactly 2^K entries for a positive K-bit index".to_string(),
            info,
        ));
    }
    let mut values = table
        .into_iter()
        .map(|value| expect_bits_arg(value, "lookup_bits entry", solver, info))
        .collect::<Result<Vec<_>, _>>()?;
    let output_width = length_bits(&values[0], solver, info)?;
    if output_width == 0 {
        return Err(ExecError::Type("lookup_bits requires positive-width entries".to_string(), info));
    }
    for value in &values[1..] {
        if length_bits(value, solver, info)? != output_width {
            return Err(ExecError::Type("lookup_bits requires equal-width entries".to_string(), info));
        }
    }
    if let Val::Bits(index) = index {
        return Ok(values.swap_remove(index.lower_u64() as usize));
    }
    let index = smt_value(&index, info)?;
    for bit in 0..width {
        let cond = solver.define_const(
            Exp::Eq(Box::new(Exp::Extract(bit, bit, Box::new(index.clone()))), Box::new(smt_u64_width(1, 1))),
            info,
        );
        values = values
            .chunks_exact(2)
            .map(|pair| {
                if pair[0] == pair[1] {
                    Ok(pair[0].clone())
                } else {
                    Ok(Val::Symbolic(solver.define_bitvector(
                        Exp::Ite(
                            Box::new(Exp::Var(cond)),
                            Box::new(smt_value(&pair[1], info)?),
                            Box::new(smt_value(&pair[0], info)?),
                        ),
                        info,
                    )))
                }
            })
            .collect::<Result<Vec<_>, ExecError>>()?;
    }
    Ok(values.pop().expect("全域二叉选择最终恰有一个结果"))
}

/// 输出p[i]=sum(q[0..i]) mod 2^M（不包含q[i]）。q可以是零宽，M必须为正。
/// 共享ceil(log2(N+1))位前缀；只在输出处截断或零扩展，不添加输入约束。
pub(super) fn prefix_popcount<B: BV>(
    bits: Val<B>,
    output_width: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let bits = expect_bits_arg(bits, "prefix_popcount", solver, info)?;
    let output_width = concretize_proven_i128(output_width, solver, info)?;
    let (output_width, dynamic_width) = match output_width {
        Val::Symbolic(_) => {
            let width = int_exp_128(&output_width, solver, "prefix_popcount output width", info)?;
            let Some(cap) = sym_bits::output_width_cap(&width, 1, "prefix_popcount", solver, info)? else {
                return Err(ExecError::SymbolicLength("prefix_popcount", info));
            };
            (cap, Some(width))
        }
        value => {
            let width = expect_i128_arg(&value, "prefix_popcount output width", solver, info)?;
            let width = u32::try_from(width)
                .ok()
                .filter(|width| *width > 0)
                .ok_or_else(|| ExecError::Type("prefix_popcount requires a positive output width".to_string(), info))?;
            (width, None)
        }
    };
    let n = length_bits(&bits, solver, info)?;
    let mut result = Vec::with_capacity(n as usize);
    if let Val::Bits(bits) = bits {
        let mut count = 0u64;
        for i in 0..n {
            if output_width <= B::MAX_WIDTH {
                let truncated = if output_width < 64 { count & (u64::MAX >> (64 - output_width)) } else { count };
                result.push(Val::Bits(B::new(truncated, output_width)));
            } else {
                result.push(Val::Symbolic(
                    solver
                        .define_bitvector(Exp::ZeroExtend(output_width - 32, Box::new(smt_u64_width(count, 32))), info),
                ));
            }
            count += bits.slice(i, 1).expect("已检查前缀输入位宽").lower_u64();
        }
    } else if n > 0 {
        let count_width = (u32::BITS - n.leading_zeros()).max(1);
        let input = smt_value(&bits, info)?;
        let mut count = solver.define_bitvector(smt_zeros(count_width.into()), info);
        for i in 0..n {
            let output = if output_width < count_width {
                Exp::Extract(output_width - 1, 0, Box::new(Exp::Var(count)))
            } else if output_width > count_width {
                Exp::ZeroExtend(output_width - count_width, Box::new(Exp::Var(count)))
            } else {
                Exp::Var(count)
            };
            result.push(Val::Symbolic(solver.define_bitvector(output, info)));
            if i + 1 < n {
                let bit = Exp::Extract(i, i, Box::new(input.clone()));
                let increment = if count_width == 1 { bit } else { Exp::ZeroExtend(count_width - 1, Box::new(bit)) };
                count = solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(count)), Box::new(increment)), info);
            }
        }
    }
    if let Some(width) = dynamic_width {
        for value in &mut result {
            *value = sym_bits::with_output_width(smt_value(value, info)?, width.clone(), output_width, solver, info)?;
        }
    }
    Ok(Val::Vector(result))
}

/// 寄存器参数已经求值。各 SEW 布局只参与纯切片，合法输入在出口按元素数和
/// 寄存器宽度联合认证。每个元素保留同一个 SEW 符号，元素数只存一次。
pub(super) fn read_symbolic_layout<B: BV>(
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
    assert!(solver.defer_safety_check(&Exp::And(Box::new(valid_id), Box::new(valid)), true, "vreg_layout", info));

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
