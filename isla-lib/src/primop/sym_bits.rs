//! 用定长 SMT 位向量承载 Sail 变长位向量，长度以上的位始终为零。
use super::*;
use crate::primop_util::merge_terms::MergeTerms;

pub(crate) const LENGTH_BOUNDARY: &str = "sym_bits_length";

#[cfg(test)]
thread_local! {
    static CONCRETE_LENGTH_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(crate) fn concrete_length<B: BV>(
    len: Sym,
    cap: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<u32, ExecError> {
    #[cfg(test)]
    CONCRETE_LENGTH_CALLS.with(|count| count.set(count.get() + 1));
    match concretize_proven_i128(Val::Symbolic(len), solver, info)? {
        Val::I128(len) => {
            let Ok(len) = u32::try_from(len) else {
                solver.check_domain_error_path(info)?;
                panic!("符号长度必须能表示为非负 u32");
            };
            if len > cap {
                solver.check_domain_error_path(info)?;
                panic!("符号长度超过容量");
            }
            Ok(len)
        }
        Val::Symbolic(len) => Err(ExecError::SymbolicNatural {
            symbol: len,
            minimum: 0,
            maximum: cap,
            operation: LENGTH_BOUNDARY,
            range_established: true,
            location: info,
        }),
        _ => unreachable!("符号长度必须是整数"),
    }
}

/// 边界只拆分位宽，承载数据仍保留原有符号关系。
pub(crate) fn concretize<B: BV>(value: &mut Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<(), ExecError> {
    concretize_args(std::slice::from_mut(value), solver, info)
}

/// 一次遍历只查询守卫、定义新载荷，不修改已有绑定或路径断言。重试时重新认证。
pub(crate) fn concretize_args<B: BV>(
    args: &mut [Val<B>],
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<(), ExecError> {
    let mut lengths = HashMap::new();
    for value in args {
        concretize_value(value, solver, info, &mut lengths)?;
    }
    Ok(())
}

fn concretize_value<B: BV>(
    value: &mut Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
    lengths: &mut HashMap<Sym, u32>,
) -> Result<(), ExecError> {
    let mut length = |len: Sym, cap: u32| -> Result<u32, ExecError> {
        if let Some(&concrete) = lengths.get(&len) {
            if concrete > cap {
                solver.check_domain_error_path(info)?;
                panic!("符号长度超过容量");
            }
            return Ok(concrete);
        }
        let concrete = concrete_length(len, cap, solver, info)?;
        lengths.insert(len, concrete);
        Ok(concrete)
    };
    match value {
        Val::OverlayVector(_) if value.contains_sym_bits() => {
            crate::primop_util::materialize_overlays(value, solver, info)?;
            concretize_value(value, solver, info, lengths)?;
        }
        Val::VectorPrefix { len, slots } => {
            let cap = u32::try_from(slots.len()).expect("向量容量超出符号长度的范围");
            let length = length(*len, cap)?;
            slots.truncate(length as usize);
            *value = Val::Vector(std::mem::take(slots));
            concretize_value(value, solver, info, lengths)?;
        }
        Val::SymBits { data, len, cap } => {
            let length = length(*len, *cap)?;
            *value = if length == 0 {
                Val::Bits(B::zeros(0))
            } else if length == *cap {
                Val::Symbolic(*data)
            } else {
                Val::Symbolic(solver.define_bitvector(Exp::Extract(length - 1, 0, Box::new(Exp::Var(*data))), info))
            };
        }
        Val::Guarded(guard, values) if values.0.contains_sym_bits() || values.1.contains_sym_bits() => {
            let selected = prove_boundary_guard(Exp::Var(*guard), solver, info)?;
            *value = if selected { values.0.clone() } else { values.1.clone() };
            concretize_value(value, solver, info, lengths)?;
        }
        Val::SymbolicCtor(tag, fields) if fields.values().any(Val::contains_sym_bits) => {
            let mut inactive = Vec::new();
            let mut active = None;
            for (ctor, payload) in fields.iter_mut().filter(|(_, payload)| payload.contains_sym_bits()) {
                let guard = Exp::Eq(Box::new(Exp::Var(*tag)), Box::new(ctor.to_smt()));
                if solver.path_implies_tag(*tag, *ctor) || prove_boundary_guard(guard, solver, info)? {
                    concretize_value(payload, solver, info, lengths)?;
                    active = Some(Val::Ctor(*ctor, Box::new(payload.clone())));
                    break;
                }
                inactive.push(*ctor);
            }
            if let Some(active) = active {
                *value = active;
                return Ok(());
            }
            for ctor in inactive {
                fields.remove(&ctor);
            }
            if fields.is_empty() {
                return Err(ExecError::SolverDroppedPath);
            }
        }
        Val::Struct(fields) => {
            for value in fields.values_mut() {
                concretize_value(value, solver, info, lengths)?;
            }
        }
        Val::Vector(values) | Val::List(values) => {
            for value in values {
                concretize_value(value, solver, info, lengths)?;
            }
        }
        Val::Ctor(_, value) => concretize_value(value, solver, info, lengths)?,
        _ => (),
    }
    Ok(())
}

// 动态载荷的范围约束只在持有该载荷的守卫下成立。
fn prove_boundary_guard<B: BV>(guard: Exp<Sym>, solver: &mut Solver<B>, info: SourceLoc) -> Result<bool, ExecError> {
    if let Some(selected) = solver.structural_bool(&guard) {
        return Ok(selected);
    }
    if solver.no_smt() {
        return Err(ExecError::Smt(solver.no_smt_cannot_continue(LENGTH_BOUNDARY, info)));
    }
    let opposite = Exp::Not(Box::new(guard.clone()));
    // 即使跳过普通分支查询，出口也须知道哪个载荷有意义。
    let selected = !solver.check_sat_with_for_range(&guard, info).is_unsat()?;
    let rejected = !solver.check_sat_with_for_range(&opposite, info).is_unsat()?;
    match (selected, rejected) {
        (true, false) => Ok(true),
        (false, true) => Ok(false),
        (false, false) => Err(ExecError::SolverDroppedPath),
        (true, true) => Err(ExecError::RetryCondition(guard, info)),
    }
}

#[cfg(test)]
mod tests;

type Term = Exp<Sym>;
type BinaryTerm = fn(Box<Term>, Box<Term>) -> Term;

pub(crate) fn is_dynamic<B>(value: &Val<B>) -> bool {
    matches!(value, Val::SymBits { .. })
}

fn binary(op: BinaryTerm, left: Term, right: Term) -> Term {
    op(Box::new(left), Box::new(right))
}

fn choose(guard: Term, yes: Term, no: Term) -> Term {
    if yes == no {
        yes
    } else {
        Exp::Ite(Box::new(guard), Box::new(yes), Box::new(no))
    }
}

fn int(n: u32) -> Term {
    smt_i128(i128::from(n))
}

fn zero(width: u32) -> Term {
    if width <= 64 {
        smt_zeros(i128::from(width))
    } else {
        Exp::ZeroExtend(width - 1, Box::new(bits64(0, 1)))
    }
}

fn resize(data: Term, width: u32, target: u32) -> Term {
    assert!(target > 0);
    match width.cmp(&target) {
        std::cmp::Ordering::Less if width == 0 => zero(target),
        std::cmp::Ordering::Less => Exp::ZeroExtend(target - width, Box::new(data)),
        std::cmp::Ordering::Equal => data,
        std::cmp::Ordering::Greater => Exp::Extract(target - 1, 0, Box::new(data)),
    }
}

fn low_mask(cap: u32, len: Term) -> Term {
    let one = smt_u64_width(1, cap);
    // SMT 左移达到位宽时得到零，减一便是全一。smt_shift 会先处理过宽的移位量。
    let shifted = smt_shift(one.clone(), cap, len, 128, Exp::Bvshl, zero(cap));
    binary(Exp::Bvsub, shifted, one)
}

fn masked(data: Term, cap: u32, len: Term) -> Term {
    binary(Exp::Bvand, data, low_mask(cap, len))
}

struct Word {
    data: Term,
    len: Term,
    cap: u32,
}

impl Word {
    fn from_value<B: BV>(value: &Val<B>, solver: &dyn MergeTerms<B>, info: SourceLoc) -> Result<Self, ExecError> {
        if let Val::SymBits { data, len, cap } = value {
            return Ok(Self { data: Exp::Var(*data), len: Exp::Var(*len), cap: *cap });
        }
        if let Some(width) = merge_bit_width(value, solver, info)? {
            if matches!(value, Val::Bits(_) | Val::MixedBits(_) | Val::Symbolic(_)) {
                let data = if width == 0 { zero(1) } else { smt_value(value, info)? };
                return Ok(Self { data, len: int(width), cap: width.max(1) });
            }
        }
        Err(ExecError::Type(format!("需要位向量，实际为 {value:?}"), info))
    }

    fn low(&self, cap: u32) -> Term {
        resize(self.data.clone(), self.cap, cap)
    }

    fn sign(&self) -> Term {
        let index = binary(Exp::Bvsub, self.len.clone(), int(1));
        let shifted = smt_shift(self.data.clone(), self.cap, index, 128, Exp::Bvlshr, zero(self.cap));
        binary(Exp::Eq, Exp::Extract(0, 0, Box::new(shifted)), bits64(1, 1))
    }

    fn sign_extended(&self, cap: u32) -> Term {
        let data = self.low(cap);
        let fill = Exp::Bvnot(Box::new(low_mask(cap, self.len.clone())));
        binary(Exp::Bvor, data, choose(self.sign(), fill, zero(cap)))
    }
}

fn constant_length(len: &Term) -> Option<i128> {
    match len {
        Exp::Bits(bits) => i128_from_model_bits(bits),
        Exp::Bits64(bits) => Some(bits.signed()),
        _ => None,
    }
}

fn finish<B: BV>(
    data: Term,
    len: Term,
    cap: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let (constant, len) = match len {
        Exp::Var(sym) => (solver.structural_i128(sym), Some(sym)),
        other => match constant_length(&other) {
            Some(value) => (Some(value), None),
            None => {
                let sym = solver.define_const(other, info);
                (solver.structural_i128(sym), Some(sym))
            }
        },
    };
    if let Some(length) = constant {
        let Ok(length) = u32::try_from(length) else {
            solver.check_domain_error_path(info)?;
            panic!("已验证的位宽必须能表示为 u32");
        };
        if length > cap {
            solver.check_domain_error_path(info)?;
            panic!("已验证的位宽超过容量");
        }
        return if length == 0 {
            Ok(Val::Bits(B::zeros(0)))
        } else {
            let data = resize(data, cap, length);
            if let Exp::Var(sym) = data {
                Ok(Val::Symbolic(sym))
            } else {
                solver.define_bitvector(data, info).into()
            }
        };
    }
    let data = match data {
        Exp::Var(sym) => sym,
        expr => solver.define_bitvector(expr, info),
    };
    Ok(Val::SymBits { data, len: len.expect("符号长度必须有定义"), cap })
}

pub(super) fn length_or_range_error(operation: &str, info: SourceLoc) -> ExecError {
    ExecError::Type(format!("{operation} 的长度或范围无效"), info)
}

fn require<B: BV>(condition: Term, operation: &str, solver: &mut Solver<B>, info: SourceLoc) -> Result<(), ExecError> {
    match solver.structural_bool(&condition) {
        Some(true) => return Ok(()),
        Some(false) => return Err(length_or_range_error(operation, info)),
        None => (),
    }
    if (solver.no_smt() && solver.finite_domain_predicate(&condition) == Some(true))
        || solver.range_check_handled(&condition, info)
    {
        return Ok(());
    }
    if let Exp::Eq(left, right) = &condition {
        if solver.prove_equal_bit_width(left, right) {
            return Ok(());
        }
    }
    let counterexample = Exp::Not(Box::new(condition.clone()));
    if solver.check_sat_with_for_range(&counterexample, info).is_unsat()? {
        return Ok(());
    }
    if solver.check_sat_with_for_range(&condition, info).is_unsat()? {
        return Err(length_or_range_error(operation, info));
    }
    Err(ExecError::RetryCondition(condition, info))
}

fn width_cap((min, max): (i128, i128)) -> Option<(i128, u32)> {
    Some((min, u32::try_from(max).ok()?.max(1)))
}

fn cap_for<B: BV>(len: &Term, solver: &Solver<B>) -> Option<(i128, u32)> {
    width_cap(constant_length(len).map(|n| (n, n)).or_else(|| solver.structural_int_bounds(len))?)
}

fn candidate_width_cap(values: &[Term]) -> Option<(i128, u32)> {
    let mut values = values.iter().map(constant_length);
    let first = values.next()??;
    let (min, max) = values.try_fold((first, first), |(min, max), n| {
        let n = n?;
        Some((min.min(n), max.max(n)))
    })?;
    // 空域和单值仍交给原有的可行性与具体化流程认证。
    width_cap((min, max)).filter(|_| min < max)
}

/// 在当前路径已登记的宽度范围内构造载荷。有限候选允许包含不可行项，
/// 这里仅取覆盖全部候选的容量，不把候选当作新的路径假设。
fn scoped_width_cap<B: BV>(len: &Term, solver: &Solver<B>, info: SourceLoc) -> Option<(i128, u32)> {
    let Exp::Var(sym) = len else { return cap_for(len, solver) };
    if let Some(range) = solver.known_signed_range(*sym).filter(|range| range.start() < range.end()) {
        let cap = width_cap(range.into_inner());
        if solver.region_queries_deferred() {
            if let Some(values) = solver.scoped_bit_length_candidates(*sym, info, cap.is_some()) {
                return candidate_width_cap(&values);
            }
        }
        if cap.is_some() {
            return cap;
        }
    }
    if crate::executor::program_control::stopping() {
        return None;
    }
    // 定义不足时仍保留原先化简后可证明的范围，最后才投影整个前缀。
    cap_for(len, solver).or_else(|| match solver.resolve_scalar(*sym, info) {
        crate::smt::FiniteDomain::Known(values) | crate::smt::FiniteDomain::Bounded(values) => {
            candidate_width_cap(&values)
        }
        crate::smt::FiniteDomain::Unknown => None,
    })
}

pub(super) fn output_width_cap<B: BV>(
    len: &Term,
    minimum: u32,
    operation: &str,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<u32>, ExecError> {
    let bounds = constant_length(len).map(|n| (n, n)).or_else(|| solver.capacity_int_bounds(len));
    checked_width_cap(len, bounds, minimum, operation, solver, info)
}

fn checked_width_cap<B: BV>(
    len: &Term,
    bounds: Option<(i128, i128)>,
    minimum: u32,
    operation: &str,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<u32>, ExecError> {
    let cap = bounds.and_then(width_cap).or_else(|| scoped_width_cap(len, solver, info));
    let Some((min, cap)) = cap.filter(|_| !crate::executor::program_control::stopping()) else {
        return Ok(None);
    };
    if min < i128::from(minimum) {
        require(binary(Exp::Bvsge, len.clone(), int(minimum)), operation, solver, info)?;
    }
    Ok(Some(cap))
}

pub(super) fn with_output_width<B: BV>(
    data: Term,
    len: Term,
    cap: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    finish(masked(data, cap, len.clone()), len, cap, solver, info)
}

pub(super) fn fill<B: BV>(
    len: &Val<B>,
    ones: bool,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<Val<B>>, ExecError> {
    if !matches!(len, Val::Symbolic(_)) {
        return Ok(None);
    }
    let len = int_exp_128(len, solver, "位向量构造", info)?;
    let bounds = solver.capacity_int_bounds(&len).filter(|&range| width_cap(range).is_some());
    let Some(cap) = checked_width_cap(&len, bounds, 0, "位向量构造", solver, info)? else { return Ok(None) };
    if let Some((min, max)) = bounds {
        if min == max {
            let width = u32::try_from(min).unwrap();
            if width <= B::MAX_WIDTH {
                return Ok(Some(Val::Bits(if ones { B::ones(width) } else { B::zeros(width) })));
            }
            let data = if ones { Exp::Bvnot(Box::new(zero(width))) } else { zero(width) };
            return Ok(Some(Val::Symbolic(solver.define_bitvector(data, info))));
        }
        // 区间已覆盖所有值臂。构造掩码也只需保留长度表达式，无须读取守卫。
        return Ok(Some(solver.with_raw_operands(|solver| {
            let len = match len {
                Exp::Var(sym) => sym,
                other => solver.define_const(other, info),
            };
            let data = if ones { low_mask(cap, Exp::Var(len)) } else { zero(cap) };
            let data = solver.define_bitvector(data, info);
            Val::SymBits { data, len, cap }
        })));
    }
    let data = if ones { low_mask(cap, len.clone()) } else { zero(cap) };
    Ok(Some(finish(data, len, cap, solver, info)?))
}

pub(super) fn bit_not<B: BV>(value: &Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let word = Word::from_value(value, solver, info)?;
    finish(masked(Exp::Bvnot(Box::new(word.data)), word.cap, word.len.clone()), word.len, word.cap, solver, info)
}

pub(super) fn bit_binary<B: BV>(
    left: &Val<B>,
    right: &Val<B>,
    op: BinaryTerm,
    modular: bool,
    operation: &str,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let left = Word::from_value(left, solver, info)?;
    let right = Word::from_value(right, solver, info)?;
    if left.len != right.len {
        require(binary(Exp::Eq, left.len.clone(), right.len.clone()), operation, solver, info)?;
    }
    let cap = left.cap.max(right.cap);
    let data = binary(op, left.low(cap), right.low(cap));
    let data = if modular { masked(data, cap, left.len.clone()) } else { data };
    finish(data, left.len, cap, solver, info)
}

pub(super) fn compare<B: BV>(
    left: &Val<B>,
    right: &Val<B>,
    same_width_operation: Option<&str>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let left = Word::from_value(left, solver, info)?;
    let right = Word::from_value(right, solver, info)?;
    let cap = left.cap.max(right.cap);
    let data_equal = binary(Exp::Eq, left.low(cap), right.low(cap));
    if left.len == right.len {
        return try_concretize_bool_exp(data_equal, solver, info);
    }
    let same_width = binary(Exp::Eq, left.len, right.len);
    let result = if let Some(operation) = same_width_operation {
        require(same_width, operation, solver, info)?;
        data_equal
    } else {
        binary(Exp::And, same_width, data_equal)
    };
    try_concretize_bool_exp(result, solver, info)
}

pub(super) fn extend<B: BV>(
    value: &Val<B>,
    len: &Val<B>,
    signed: bool,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<Val<B>>, ExecError> {
    if !is_dynamic(value) && !matches!(len, Val::Symbolic(_)) {
        return Ok(None);
    }
    let len = int_exp_128(len, solver, "extension", info)?;
    let Some((_, cap)) = cap_for(&len, solver) else { return Ok(None) };
    let word = Word::from_value(value, solver, info)?;
    if len != word.len {
        require(binary(Exp::Bvsge, len.clone(), word.len.clone()), "extension", solver, info)?;
    }
    let data = if signed { masked(word.sign_extended(cap), cap, len.clone()) } else { word.low(cap) };
    Ok(Some(finish(data, len, cap, solver, info)?))
}

pub(super) fn slice<B: BV>(
    value: &Val<B>,
    from: &Val<B>,
    len: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<Val<B>>, ExecError> {
    if !is_dynamic(value) && !matches!(len, Val::Symbolic(_)) {
        return Ok(None);
    }
    let len = int_exp_128(len, solver, "slice", info)?;
    let Some((min, cap)) = cap_for(&len, solver) else { return Ok(None) };
    if min < 0 {
        require(binary(Exp::Bvsge, len.clone(), int(0)), "slice", solver, info)?;
    }
    let word = Word::from_value(value, solver, info)?;
    let from = int_exp_128(from, solver, "slice", info)?;
    Ok(Some(extract(word, from, len, cap, solver, info)?))
}

fn extract<B: BV>(
    word: Word,
    from: Term,
    len: Term,
    cap: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let data = if constant_length(&from) == Some(0) {
        word.data
    } else {
        smt_shift(word.data, word.cap, from, 128, Exp::Bvlshr, zero(word.cap))
    };
    finish(masked(resize(data, word.cap, cap), cap, len.clone()), len, cap, solver, info)
}

pub(super) fn truncate_lsb<B: BV>(
    value: &Val<B>,
    len: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<Val<B>>, ExecError> {
    if !is_dynamic(value) && !matches!(len, Val::Symbolic(_)) {
        return Ok(None);
    }
    let word = Word::from_value(value, solver, info)?;
    let len = int_exp_128(len, solver, "sail_truncateLSB", info)?;
    let valid =
        binary(Exp::And, binary(Exp::Bvsge, len.clone(), int(0)), binary(Exp::Bvsle, len.clone(), word.len.clone()));
    require(valid, "sail_truncateLSB", solver, info)?;
    let cap = cap_for(&len, solver).map_or(word.cap, |(_, cap)| cap.min(word.cap));
    let from = binary(Exp::Bvsub, word.len.clone(), len.clone());
    Ok(Some(extract(word, from, len, cap, solver, info)?))
}

pub(super) fn subrange<B: BV>(
    value: &Val<B>,
    high: &Val<B>,
    low: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<Val<B>>, ExecError> {
    if !is_dynamic(value) && !matches!((high, low), (Val::Symbolic(_), _) | (_, Val::Symbolic(_))) {
        return Ok(None);
    }
    let word = Word::from_value(value, solver, info)?;
    let high = int_exp_128(high, solver, "subrange", info)?;
    let low = int_exp_128(low, solver, "subrange", info)?;
    let valid = binary(
        Exp::And,
        binary(Exp::Bvsge, low.clone(), int(0)),
        binary(
            Exp::And,
            binary(Exp::Bvsle, low.clone(), high.clone()),
            binary(Exp::Bvslt, high.clone(), word.len.clone()),
        ),
    );
    require(valid, "subrange", solver, info)?;
    let len = binary(Exp::Bvadd, binary(Exp::Bvsub, high, low.clone()), int(1));
    let cap = cap_for(&len, solver).map_or(word.cap, |(_, cap)| cap.min(word.cap));
    Ok(Some(extract(word, low, len, cap, solver, info)?))
}

pub(super) fn supports_update_subrange<B: BV>(args: &[Val<B>], solver: &Solver<B>) -> bool {
    let [target, Val::I64(_) | Val::I128(_) | Val::Symbolic(_), index, Val::SymBits { .. }] = args else {
        return false;
    };
    // 目标与写入值的长度可能来自同一选择。保留两者的实际长度，按原始索引检查边界。
    match index {
        Val::I64(_) | Val::I128(_) => return is_dynamic(target),
        Val::Symbolic(index)
            if matches!(solver.length(*index), Some(64 | 128)) && !solver.is_sail_bitvector(*index) =>
        {
            ()
        }
        _ => return false,
    }
    match target {
        Val::Bits(_) | Val::SymBits { .. } => true,
        Val::Symbolic(target) => solver.length(*target).is_some(),
        _ => false,
    }
}

pub(super) fn update_subrange<B: BV>(
    target: &Val<B>,
    index: &Val<B>,
    update: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let target = Word::from_value(target, solver, info)?;
    let update = Word::from_value(update, solver, info)?;
    let index = int_exp_128(index, solver, "vector_update", info)?;
    let max_index = binary(Exp::Bvsub, target.len.clone(), update.len.clone());
    let in_bounds = binary(Exp::Bvule, index.clone(), max_index);
    let in_bounds = if constant_length(&target.len).is_some_and(|width| i128::from(update.cap) <= width) {
        in_bounds
    } else {
        let fits = binary(Exp::Bvule, update.len.clone(), target.len.clone());
        // 长度可能超过目标时，单独约束长度，防止差值下溢放行错误的位置。
        binary(Exp::And, fits, in_bounds)
    };
    check_range(in_bounds, ExecError::OutOfBounds("vector_update"), solver, info)?;

    let shift = |data| smt_shift(data, target.cap, index.clone(), 128, Exp::Bvshl, zero(target.cap));
    let mask = shift(low_mask(target.cap, update.len.clone()));
    let kept = binary(Exp::Bvand, target.data, Exp::Bvnot(Box::new(mask.clone())));
    let written = binary(Exp::Bvand, shift(update.low(target.cap)), mask);
    finish(binary(Exp::Bvor, kept, written), target.len, target.cap, solver, info)
}

pub(super) fn concat<B: BV>(
    left: &Val<B>,
    right: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let left = Word::from_value(left, solver, info)?;
    let right = Word::from_value(right, solver, info)?;
    let len = binary(Exp::Bvadd, left.len.clone(), right.len.clone());
    let cap = match (cap_for(&len, solver), left.cap.checked_add(right.cap)) {
        (Some((_, cap)), Some(sum)) => cap.min(sum),
        (Some((_, cap)), None) => cap,
        (None, Some(sum)) => sum,
        (None, None) => {
            require(binary(Exp::Bvsle, len.clone(), int(u32::MAX)), "append", solver, info)?;
            u32::MAX
        }
    };
    let shifted = smt_shift(left.low(cap), cap, right.len.clone(), 128, Exp::Bvshl, zero(cap));
    finish(binary(Exp::Bvor, shifted, right.low(cap)), len, cap, solver, info)
}

pub(super) fn add_int<B: BV>(
    bits: &Val<B>,
    n: &Val<B>,
    op: BinaryTerm,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let word = Word::from_value(bits, solver, info)?;
    let n = int_exp_128(n, solver, "位向量与整数的加减", info)?;
    let data = binary(op, word.data, smt_int_to_bits(n, word.cap));
    finish(masked(data, word.cap, word.len.clone()), word.len, word.cap, solver, info)
}

pub(super) fn to_int<B: BV>(
    value: &Val<B>,
    signed: bool,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let word = Word::from_value(value, solver, info)?;
    let data = if signed { word.sign_extended(word.cap) } else { word.data.clone() };
    // 容量较短时，符号扩展直接在 128 位结果中完成。
    let integer = if signed && word.cap < 128 { word.sign_extended(128) } else { resize(data.clone(), word.cap, 128) };
    let valid = if signed && word.cap > 128 {
        Some(binary(Exp::Eq, data, Exp::SignExtend(word.cap - 128, Box::new(integer.clone()))))
    } else if !signed && word.cap >= 128 {
        Some(binary(Exp::Eq, Exp::Extract(word.cap - 1, 127, Box::new(data)), zero(word.cap - 127)))
    } else {
        None
    };
    if let Some(valid) = valid {
        if solver.structural_bool(&valid) != Some(true)
            && !solver.range_check_handled(&valid, info)
            && solver.check_sat_with_for_range(&Exp::Not(Box::new(valid.clone())), info).is_sat()?
        {
            return if solver.check_sat_with_for_range(&valid, info).is_sat()? {
                Err(ExecError::IntegerConversion(valid, info))
            } else {
                Err(ExecError::Overflow)
            };
        }
    }
    solver.define_const(integer, info).into()
}

#[derive(Clone, Copy)]
pub(super) enum Shift {
    Left,
    Right,
    ArithmeticRight,
}

pub(super) fn shift<B: BV>(
    bits: &Val<B>,
    amount: &Val<B>,
    direction: Shift,
    bit_amount: bool,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let word = Word::from_value(bits, solver, info)?;
    let (amount, amount_width, signed) = match amount {
        Val::I128(_) | Val::I64(_) if !bit_amount => (int_exp_128(amount, solver, "移位", info)?, 128, true),
        Val::Symbolic(sym) if !bit_amount && !solver.is_sail_bitvector(*sym) => {
            let width = solver.length(*sym).expect("整数移位量必须是位向量");
            (Exp::Var(*sym), width, width == 128)
        }
        amount => {
            let amount = Word::from_value(amount, solver, info)?;
            (amount.data, amount.cap, false)
        }
    };
    let shift = |direction, amount: Term| {
        let (op, data, saturated): (BinaryTerm, _, _) = match direction {
            Shift::Left => (Exp::Bvshl, word.data.clone(), zero(word.cap)),
            Shift::Right => (Exp::Bvlshr, word.data.clone(), zero(word.cap)),
            Shift::ArithmeticRight => (
                Exp::Bvashr,
                word.sign_extended(word.cap),
                choose(word.sign(), Exp::Bvnot(Box::new(zero(word.cap))), zero(word.cap)),
            ),
        };
        let data = smt_shift(data, word.cap, amount, amount_width, op, saturated);
        if matches!(direction, Shift::Right) {
            data
        } else {
            masked(data, word.cap, word.len.clone())
        }
    };
    let positive = shift(direction, amount.clone());
    let data = if signed {
        let neg_dir = if matches!(direction, Shift::Left) { Shift::Right } else { Shift::Left };
        let negative = shift(neg_dir, Exp::Bvneg(Box::new(amount.clone())));
        choose(binary(Exp::Bvslt, amount, int(0)), negative, positive)
    } else {
        positive
    };
    finish(data, word.len, word.cap, solver, info)
}

pub(crate) fn merge<B: BV>(
    guard: Sym,
    left: &Val<B>,
    right: &Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if left == right {
        return Ok(left.clone());
    }
    fn word<B: BV>(value: &Val<B>, solver: &dyn MergeTerms<B>, info: SourceLoc) -> Result<Word, ExecError> {
        if let Val::Guarded(guard, values) = value {
            let left = word(&values.0, solver, info)?;
            let right = word(&values.1, solver, info)?;
            Ok(select(*guard, left, right))
        } else {
            Word::from_value(value, solver, info)
        }
    }

    fn select(guard: Sym, left: Word, right: Word) -> Word {
        let cap = left.cap.max(right.cap);
        let data = choose(Exp::Var(guard), left.low(cap), right.low(cap));
        let len = choose(Exp::Var(guard), left.len, right.len);
        Word { data, len, cap }
    }

    let word = select(guard, word(left, solver, info)?, word(right, solver, info)?);
    if let Some(len) = constant_length(&word.len) {
        let len = u32::try_from(len).expect("合并后的位宽必须能表示为非负 u32");
        assert!(len <= word.cap);
        if len == 0 {
            return Ok(Val::Bits(B::zeros(0)));
        }
        return Ok(Val::Symbolic(solver.define_join(word.low(len), true, info)));
    }
    let cap = word.cap;
    let len = solver.define_join(word.len, false, info);
    let data = solver.define_join(word.data, true, info);
    Ok(Val::SymBits { data, len, cap })
}

pub(super) fn proven_bit_index<B: BV>(bits: &Val<B>, index: &Val<B>, solver: &Solver<B>) -> Option<(Sym, u32)> {
    let (Val::SymBits { data, len, cap }, Val::I128(index)) = (bits, index) else { return None };
    let index = u32::try_from(*index).ok()?;
    if index >= *cap {
        return None;
    }
    let in_bounds = |min| i128::from(index) < min;
    (solver.known_signed_range(*len).is_some_and(|range| in_bounds(*range.start()))
        || solver.structural_int_bounds(&Exp::Var(*len)).is_some_and(|(min, _)| in_bounds(min)))
    .then_some((*data, index))
}

/// 其余原语在执行前走同一个位宽具体化入口，包括字符串、RAM 和宿主向量。
pub(crate) fn supports_unary<B: BV>(f: Unary<B>) -> bool {
    [length::<B> as Unary<B>, not_bits, sail_unsigned, sail_signed, string_of_bits, decimal_string_of_bits]
        .iter()
        .any(|&candidate| std::ptr::fn_addr_eq(f, candidate))
}

pub(crate) fn supports_binary<B: BV>(f: Binary<B>, args: &[Val<B>]) -> bool {
    if std::ptr::fn_addr_eq(f, vector_access::<B> as Binary<B>) {
        let [bits, index] = args else { unreachable!("二元原语须有两个操作数") };
        return (is_dynamic(bits) || matches!(bits, Val::VectorPrefix { .. } | Val::Vector(_) | Val::OverlayVector(_)))
            && matches!(index, Val::I128(_) | Val::I64(_) | Val::Symbolic(_));
    }
    [
        eq_bits::<B> as Binary<B>,
        neq_bits,
        eq_anything,
        neq_anything,
        and_bits,
        or_bits,
        xor_bits,
        add_bits,
        sub_bits,
        add_bits_int,
        sub_bits_int,
        zero_extend,
        sign_extend,
        sail_truncate,
        sail_truncate_lsb,
        append,
        shiftl,
        shiftr,
        arith_shiftr,
        shift_bits_left,
        shift_bits_right,
    ]
    .iter()
    .any(|&candidate| std::ptr::fn_addr_eq(f, candidate))
}

pub(crate) fn supports_variadic<B: BV>(f: Variadic<B>, args: &[Val<B>], solver: &Solver<B>) -> bool {
    [super::slice::<B> as Variadic<B>, super::subrange].iter().any(|&candidate| std::ptr::fn_addr_eq(f, candidate))
        || (std::ptr::fn_addr_eq(f, vector_update::<B> as Variadic<B>)
            && matches!(
                args,
                [Val::SymBits { .. } | Val::VectorPrefix { .. }, Val::I128(_) | Val::I64(_) | Val::Symbolic(_), _]
                    | [Val::Vector(_), Val::I128(_) | Val::I64(_), _]
            ))
        || (std::ptr::fn_addr_eq(f, vector_update_subrange::<B> as Variadic<B>)
            && supports_update_subrange(args, solver))
}
