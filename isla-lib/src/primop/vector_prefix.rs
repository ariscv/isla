//! 固定容量的元素槽只保存一次；实际向量长度由当前输入决定。
use super::*;
use crate::primop_util::{merge_terms::MergeTerms, merge_val_mode};

/// 按输入索引的原始位宽检查有效长度。范围成立后才用索引选取承载槽。
pub(super) fn checked_index<B: BV>(
    len: Sym,
    index: &Val<B>,
    operation: &'static str,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<(Exp<Sym>, u32), ExecError> {
    let (index, width) = match index {
        Val::Symbolic(s) => {
            (Exp::Var(*s), solver.length(*s).ok_or_else(|| ExecError::Type(format!("{operation} index"), info))?)
        }
        Val::I64(i) => (smt_i128(i128::from(*i)), 128),
        Val::I128(i) => (smt_i128(*i), 128),
        _ => return Err(ExecError::Type(format!("{operation} index {index:?}"), info)),
    };
    let zero_extend = |exp, by| if by == 0 { exp } else { Exp::ZeroExtend(by, Box::new(exp)) };
    let valid = Exp::Bvult(
        Box::new(zero_extend(index.clone(), 128u32.saturating_sub(width))),
        Box::new(zero_extend(Exp::Var(len), width.saturating_sub(128))),
    );
    check_range(valid, ExecError::OutOfBounds(operation), solver, info)?;
    Ok((index, width))
}

pub(super) fn access<B: BV>(
    len: Sym,
    mut slots: Vec<Val<B>>,
    index: Val<B>,
    update: Option<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let operation = if update.is_some() { "vector_update" } else { "vector_access" };
    let (exp, width) = checked_index(len, &index, operation, solver, info)?;
    if let Some(i) = concrete_i128_arg(&index) {
        let slot = usize::try_from(i).ok().and_then(|i| slots.get_mut(i)).ok_or(ExecError::OutOfBounds(operation))?;
        if let Some(value) = update {
            *slot = value;
            return Ok(Val::VectorPrefix { len, slots });
        }
        return Ok(slot.clone());
    }
    let reachable = bitvec_value_count(width).map_or(slots.len(), |n| n.min(slots.len()));
    if reachable == 0 {
        return Err(ExecError::OutOfBounds(operation));
    }
    let mut read = slots[0].clone();
    for (i, slot) in slots[..reachable].iter_mut().enumerate() {
        if update.is_none() && (i == 0 || *slot == read) {
            continue;
        }
        let hit = solver.define_const(Exp::Eq(Box::new(exp.clone()), Box::new(smt_u64_width(i as u64, width))), info);
        if let Some(value) = &update {
            *slot = merge_val_mode::<B, true>(hit, value, slot, solver, info)?;
        } else {
            read = merge_val_mode::<B, true>(hit, slot, &read, solver, info)?;
        }
    }
    if update.is_some() {
        Ok(Val::VectorPrefix { len, slots })
    } else {
        Ok(read)
    }
}

pub(crate) fn merge<B: BV, const CONCRETE: bool>(
    guard: Sym,
    a: &Val<B>,
    b: &Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    fn parts<B>(v: &Val<B>) -> Result<(Exp<Sym>, &[Val<B>]), ExecError> {
        match v {
            Val::Vector(v) => Ok((smt_i128(v.len() as i128), v)),
            Val::VectorPrefix { len, slots } => Ok((Exp::Var(*len), slots)),
            _ => Err(ExecError::IncompatibleMerge),
        }
    }
    let (al, av) = parts(a)?;
    let (bl, bv) = parts(b)?;
    let len = if al == bl {
        let Exp::Var(s) = al else { unreachable!("一方必须是符号长度的向量") };
        s
    } else {
        solver.define_join(Exp::Ite(Box::new(Exp::Var(guard)), Box::new(al), Box::new(bl)), false, info)
    };
    let mut slots = Vec::with_capacity(av.len().max(bv.len()));
    for (left, right) in av.iter().zip(bv) {
        slots.push(merge_val_mode::<B, CONCRETE>(guard, left, right, solver, info)?);
    }
    let common = slots.len();
    slots.extend_from_slice(&av[common..]);
    slots.extend_from_slice(&bv[common..]);
    Ok(Val::VectorPrefix { len, slots })
}
