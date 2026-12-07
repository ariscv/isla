//! 普通向量与带守卫写日志向量的下标语义。日志按写入时序保存。
use super::*;
use crate::error::LengthRetry;
use crate::ir::{OverlayVector, VectorIndex, VectorWrite};
use crate::primop::{bitvec_value_count, proven_symbolic_i128, smt_u64_width};
use std::sync::Arc;

// 达到阈值后求出每个槽的等价值，下一次符号写从新基值开始。
const MAX_WRITES: usize = 32;

fn parts<B>(value: &Val<B>) -> (&[Val<B>], &[VectorWrite<B>]) {
    match value {
        Val::Vector(base) => (base, &[]),
        Val::OverlayVector(v) => (&v.base, &v.writes),
        _ => unreachable!("此处只处理普通向量和写日志向量"),
    }
}

fn checked_width<B: BV>(
    n: Sym,
    len: usize,
    op: &'static str,
    retry: LengthRetry,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<u32, ExecError> {
    if len == 0 && retry == LengthRetry::VectorAccess {
        return Err(ExecError::OutOfBounds(op));
    }
    let width = solver.length(n).expect("向量索引必须具有位宽");
    if retry == LengthRetry::VectorUpdate {
        assert!(matches!(width, 64 | 128), "向量写索引必须是 64 位或 128 位整数");
    }
    if len == 0 {
        return Err(ExecError::OutOfBounds(op));
    }
    let len = u64::try_from(len).unwrap();
    let in_bounds = if width < 64 && len >= (1u64 << width) {
        Exp::Bool(true)
    } else {
        Exp::Bvult(Box::new(Exp::Var(n)), Box::new(smt_u64_width(len, width)))
    };
    if !solver.range_check_handled(&in_bounds, info)
        && solver.check_sat_with_for_range(&Exp::Not(Box::new(in_bounds.clone())), info).is_sat()?
    {
        if !solver.check_sat_with_for_range(&in_bounds, info).is_sat()? {
            return Err(ExecError::OutOfBounds(op));
        }
        return Err(ExecError::SymbolicLength(op, info, retry));
    }
    Ok(width)
}

fn same_index<B: BV>(a: VectorIndex, b: VectorIndex, solver: &dyn MergeTerms<B>) -> Exp<Sym> {
    use VectorIndex::*;
    match (a, b) {
        (Concrete(a), Concrete(b)) => Exp::Bool(a == b),
        (Symbolic(a), Symbolic(b)) if a == b => Exp::Bool(true),
        (Symbolic(a), Symbolic(b)) => {
            let wa = solver.length(a).unwrap();
            let wb = solver.length(b).unwrap();
            let extend = |sym, extra| {
                if extra == 0 {
                    Exp::Var(sym)
                } else {
                    Exp::ZeroExtend(extra, Box::new(Exp::Var(sym)))
                }
            };
            let a = extend(a, wb.saturating_sub(wa));
            let b = extend(b, wa.saturating_sub(wb));
            if wa.min(wb) == 1 {
                return Exp::Eq(Box::new(a), Box::new(b));
            }
            // 将最低位单独交给布尔传播；高位仍完整比较，包括不同位宽时补的零。
            let equal_slice = |high, low| {
                Exp::Eq(
                    Box::new(Exp::Extract(high, low, Box::new(a.clone()))),
                    Box::new(Exp::Extract(high, low, Box::new(b.clone()))),
                )
            };
            Exp::And(Box::new(equal_slice(wa.max(wb) - 1, 1)), Box::new(equal_slice(0, 0)))
        }
        (Concrete(i), Symbolic(n)) | (Symbolic(n), Concrete(i)) => {
            let width = solver.length(n).unwrap();
            if bitvec_value_count(width).is_some_and(|size| i >= size) {
                Exp::Bool(false)
            } else {
                Exp::Eq(Box::new(Exp::Var(n)), Box::new(smt_u64_width(i.try_into().unwrap(), width)))
            }
        }
    }
}

fn guarded(condition: Exp<Sym>, guard: Option<Sym>) -> Exp<Sym> {
    match (condition, guard) {
        (condition, None) => condition,
        (Exp::Bool(false), _) => Exp::Bool(false),
        (Exp::Bool(true), Some(g)) => Exp::Var(g),
        (condition, Some(g)) => Exp::And(Box::new(Exp::Var(g)), Box::new(condition)),
    }
}

fn condition_sym<B: BV>(condition: Exp<Sym>, solver: &mut dyn MergeTerms<B>, info: SourceLoc) -> Sym {
    match condition {
        Exp::Var(sym) => sym,
        _ => solver.define_const(condition, info),
    }
}

fn read_at<B: BV>(
    base: &[Val<B>],
    writes: &[VectorWrite<B>],
    index: VectorIndex,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    // 相同下标上的无条件覆盖会截断旧历史，也避免读取从未观察到的基值。
    if let Some((write, older)) = writes.split_last() {
        let hit = guarded(same_index(index, write.index, solver), write.guard);
        if hit == Exp::Bool(true) {
            return Ok(write.value.clone());
        }
        let previous = read_at(base, older, index, solver, info)?;
        if previous == write.value || hit == Exp::Bool(false) {
            return Ok(previous);
        }
        return build_ite_terms(condition_sym(hit, solver, info), &write.value, &previous, solver, info);
    }
    match index {
        VectorIndex::Concrete(i) => Ok(base[i].clone()),
        VectorIndex::Symbolic(n) => {
            let width = solver.length(n).unwrap();
            let count = bitvec_value_count(width).map_or(base.len(), |count| count.min(base.len()));
            let mut values = base[..count].iter().enumerate().rev();
            let default = values.next().unwrap().1;
            let mut result = default.clone();
            for (i, item) in values {
                if item != default {
                    let cond = same_index(index, VectorIndex::Concrete(i), solver);
                    result = build_ite_terms(condition_sym(cond, solver, info), item, &result, solver, info)?;
                }
            }
            Ok(result)
        }
    }
}

pub(crate) fn materialize<B: BV>(
    v: &OverlayVector<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Vec<Val<B>>, ExecError> {
    (0..v.base.len()).map(|i| read_at(&v.base, &v.writes, VectorIndex::Concrete(i), solver, info)).collect()
}

/// 外部值沿用普通向量表示；结构体、构造子和嵌套向量中的写日志也须展开。
pub(crate) fn materialize_overlays<B: BV>(
    value: &mut Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<(), ExecError> {
    project_overlays::<B, false>(value, solver, info)
}

/// 将发布的普通槽保存在这份执行值上，随后的读事件可以复用同一批定义。
pub(crate) fn prepare_register_event<B: BV>(
    value: &mut Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<(), ExecError> {
    project_overlays::<B, true>(value, solver, info)
}

fn project_overlays<B: BV, const KEEP_LOG: bool>(
    value: &mut Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<(), ExecError> {
    match value {
        Val::OverlayVector(vector) => {
            if let Some(slots) = &vector.published {
                if !KEEP_LOG {
                    *value = Val::Vector(slots.as_ref().clone());
                }
            } else {
                let mut slots = materialize(vector, solver, info)?;
                for slot in &mut slots {
                    materialize_overlays(slot, solver, info)?;
                }
                if KEEP_LOG {
                    vector.published = Some(Arc::new(slots));
                } else {
                    *value = Val::Vector(slots);
                }
            }
        }
        Val::Guarded(_, values) => {
            project_overlays::<B, KEEP_LOG>(&mut values.0, solver, info)?;
            project_overlays::<B, KEEP_LOG>(&mut values.1, solver, info)?;
        }
        Val::Struct(fields) | Val::SymbolicCtor(_, fields) => {
            for value in fields.values_mut() {
                project_overlays::<B, KEEP_LOG>(value, solver, info)?;
            }
        }
        Val::Vector(values) | Val::List(values) | Val::VectorPrefix { slots: values, .. } => {
            for value in values {
                project_overlays::<B, KEEP_LOG>(value, solver, info)?;
            }
        }
        Val::Ctor(_, payload) => project_overlays::<B, KEEP_LOG>(payload, solver, info)?,
        _ => (),
    }
    Ok(())
}

fn bounded<B: BV>(
    v: Box<OverlayVector<B>>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if v.writes.len() > MAX_WRITES {
        Ok(Val::Vector(materialize(&v, solver, info)?))
    } else {
        Ok(Val::OverlayVector(v))
    }
}

pub(crate) fn read<B: BV>(
    v: Val<B>,
    n: Val<B>,
    keep_choices: bool,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let (base, writes) = parts(&v);
    let index = match n {
        Val::I128(n) => {
            let i =
                usize::try_from(n).ok().filter(|i| *i < base.len()).ok_or(ExecError::OutOfBounds("vector_access"))?;
            VectorIndex::Concrete(i)
        }
        Val::Symbolic(n) => {
            let width = checked_width(n, base.len(), "vector_access", LengthRetry::VectorAccess, solver, info)?;
            let count = bitvec_value_count(width).map_or(base.len(), |count| count.min(base.len()));
            if let Val::OverlayVector(v) = &v {
                // 追加或汇合时已检查过整组载荷；后续符号读只投影基值与日志。
                let base = if v.uniform_base { &base[..1] } else { base };
                return read_at(base, writes, VectorIndex::Symbolic(n), solver, info);
            }
            if base[..count].iter().all(|item| item == &base[0]) {
                return Ok(base[0].clone());
            }
            let candidates: Vec<_> = base[..count].iter().collect();
            if vector_ite_compatible(&candidates, solver) {
                VectorIndex::Symbolic(n)
            } else if candidates.iter().any(|v| v.contains_overlay_vector()) {
                let mut v = v;
                materialize_overlays(&mut v, solver, info)?;
                return read(v, Val::Symbolic(n), keep_choices, solver, info);
            } else if keep_choices {
                // 原始下标已检查；最后一个槽覆盖所有剩余合法值。
                let mut result = base[count - 1].clone();
                for (i, item) in base[..count - 1].iter().enumerate().rev() {
                    if item != &base[count - 1] {
                        let hit = same_index(VectorIndex::Symbolic(n), VectorIndex::Concrete(i), solver);
                        result = Val::Guarded(condition_sym(hit, solver, info), Box::new((item.clone(), result)));
                    }
                }
                return Ok(result);
            } else {
                let unsigned = if width < 128 {
                    solver.define_const(Exp::ZeroExtend(128 - width, Box::new(Exp::Var(n))), info)
                } else {
                    n
                };
                let i = proven_symbolic_i128(unsigned, solver, info)?.ok_or(ExecError::SymbolicLength(
                    "vector_access",
                    info,
                    LengthRetry::VectorAccess,
                ))?;
                let i = usize::try_from(i)
                    .ok()
                    .filter(|i| *i < base.len())
                    .ok_or(ExecError::OutOfBounds("vector_access"))?;
                VectorIndex::Concrete(i)
            }
        }
        n => return Err(ExecError::Type(format!("vector_access {:?} {:?}", v, n), info)),
    };
    read_at(base, writes, index, solver, info)
}

pub(crate) fn update<B: BV>(
    mut v: Val<B>,
    n: &Val<B>,
    value: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let (base, _) = parts(&v);
    let index = match n.clone().widen_int() {
        Val::I128(n) => {
            let i =
                usize::try_from(n).ok().filter(|i| *i < base.len()).ok_or(ExecError::OutOfBounds("vector_update"))?;
            if let Val::Vector(base) = &mut v {
                base[i] = value;
                return Ok(v);
            }
            VectorIndex::Concrete(i)
        }
        Val::Symbolic(n) => {
            checked_width(n, base.len(), "vector_update", LengthRetry::VectorUpdate, solver, info)?;
            VectorIndex::Symbolic(n)
        }
        _ => return Err(ExecError::Type(format!("vector_update (index) {:?}", n), info)),
    };

    let (base, writes) = parts(&v);
    let uniform_base = match &v {
        Val::OverlayVector(v) => v.uniform_base,
        _ => base.iter().all(|item| item == &base[0]),
    };
    let distinct_base = if uniform_base { &base[..1] } else { base };
    let alternatives: Vec<_> =
        distinct_base.iter().chain(writes.iter().map(|w| &w.value)).chain(std::iter::once(&value)).collect();
    if alternatives.iter().all(|item| **item == value) {
        return Ok(v);
    }
    if !vector_ite_compatible(&alternatives, solver) {
        if alternatives.iter().any(|v| v.contains_overlay_vector()) {
            let mut value = value;
            materialize_overlays(&mut v, solver, info)?;
            materialize_overlays(&mut value, solver, info)?;
            return update(v, n, value, solver, info);
        }
        // 向量可能含不相容的具体元素。保持逐槽更新与具体化索引的既有语义。
        let mut dense = match v {
            Val::Vector(slots) => slots,
            Val::OverlayVector(v) => materialize(&v, solver, info)?,
            _ => unreachable!(),
        };
        match index {
            VectorIndex::Concrete(i) => dense[i] = value,
            VectorIndex::Symbolic(_) if dense.iter().all(|slot| vector_ite_compatible(&[slot, &value], solver)) => {
                for (i, slot) in dense.iter_mut().enumerate() {
                    if *slot != value {
                        let hit = same_index(index, VectorIndex::Concrete(i), solver);
                        *slot = build_vector_ite(condition_sym(hit, solver, info), &value, slot, solver, info)?;
                    }
                }
            }
            VectorIndex::Symbolic(n) => {
                let i = proven_symbolic_i128(n, solver, info)?.ok_or(ExecError::SymbolicLength(
                    "vector_update",
                    info,
                    LengthRetry::VectorUpdate,
                ))?;
                dense[usize::try_from(i).unwrap()] = value;
            }
        }
        return Ok(Val::Vector(dense));
    }
    let mut overlay = match v {
        Val::OverlayVector(v) => v,
        Val::Vector(base) => {
            Box::new(OverlayVector { published: None, uniform_base, base: Arc::new(base), writes: Vec::new() })
        }
        _ => unreachable!(),
    };
    overlay.published = None;
    overlay.writes.push(VectorWrite { index, guard: None, value });
    bounded(overlay, solver, info)
}

// 严格区域汇合拒绝两个不同的具体整数。先前的符号下标写可能已把某槽
// 变成 SMT 整数，只比较写日志中的字面值会把原本可合并的向量逐槽展开。
fn integer_literal_at<'a, B: BV>(slot: usize, base: &'a [Val<B>], writes: &'a [VectorWrite<B>]) -> Option<&'a Val<B>> {
    let literal = |v: &'a Val<B>| match v {
        Val::I64(_) | Val::I128(_) => Some(v),
        _ => None,
    };
    let mut value = literal(&base[slot]);
    for write in writes {
        match write.index {
            VectorIndex::Concrete(index) if index != slot => continue,
            VectorIndex::Concrete(_) if write.guard.is_none() => value = literal(&write.value),
            _ if value != Some(&write.value) => value = None,
            _ => (),
        }
    }
    value
}

pub(super) fn merge<B: BV>(
    b: Sym,
    left: &Val<B>,
    right: &Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
    merge_payload: fn(Sym, &Val<B>, &Val<B>, &mut dyn MergeTerms<B>, SourceLoc) -> Result<Val<B>, ExecError>,
    strict: bool,
) -> Result<Val<B>, ExecError> {
    let (lb, lw) = parts(left);
    let (rb, rw) = parts(right);
    if lb.len() != rb.len() {
        return Err(ExecError::NoSymbolicType);
    }
    let vector = match (left, right) {
        (Val::OverlayVector(v), _) | (_, Val::OverlayVector(v)) => v,
        _ => unreachable!(),
    };
    let base = &vector.base;
    let uniform_base = vector.uniform_base;
    let distinct_base = if uniform_base { &base[..1] } else { &base[..] };
    let mut alternatives: Vec<_> = distinct_base.iter().collect();
    alternatives.extend(lw.iter().chain(rw).map(|w| &w.value));
    let compatible = (std::ptr::eq(lb, rb) || lb == rb)
        && (vector_ite_compatible_mode(&alternatives, solver, strict)
            || (strict
                && alternatives.iter().all(|v| matches!(v, Val::I64(_) | Val::I128(_) | Val::Symbolic(_)))
                && vector_ite_compatible_mode(&alternatives, solver, false)
                && (0..lb.len()).all(|i| match (integer_literal_at(i, lb, lw), integer_literal_at(i, rb, rw)) {
                    (Some(left), Some(right)) => left == right,
                    _ => true,
                })));
    if !compatible {
        let dense = |v: &Val<B>, solver: &mut dyn MergeTerms<B>| -> Result<Val<B>, ExecError> {
            match v {
                Val::OverlayVector(v) => Ok(Val::Vector(materialize(v, solver, info)?)),
                v => Ok(v.clone()),
            }
        };
        return build_ite_with::<B, false>(
            b,
            &dense(left, solver)?,
            &dense(right, solver)?,
            solver,
            info,
            merge_payload,
        );
    }
    let common = lw.iter().zip(rw).take_while(|(l, r)| l == r).count();
    let mut writes = lw[..common].to_vec();
    for (entries, guard) in [(&lw[common..], Exp::Var(b)), (&rw[common..], Exp::Not(Box::new(Exp::Var(b))))] {
        if entries.is_empty() {
            continue;
        }
        let branch = condition_sym(guard, solver, info);
        for entry in entries {
            let mut entry = entry.clone();
            entry.guard = Some(condition_sym(guarded(Exp::Var(branch), entry.guard), solver, info));
            writes.push(entry);
        }
    }
    bounded(Box::new(OverlayVector { published: None, base: Arc::clone(base), uniform_base, writes }), solver, info)
}
