//! 从当前路径提取位向量的有限值域。只化简表达式，不做 SMT 查询。
use super::*;
use crate::executor::program_control::{self, checks_enabled};
use std::ops::RangeInclusive;

mod arithmetic;
mod batch;
mod bound_index;
pub(super) mod ground;
mod guard_conflict;
mod prefix_index;
pub(super) mod projection;
mod rewrites;
mod scalar;
pub(super) mod singleton;
#[cfg(test)]
mod singleton_tests;
pub(crate) use ground::TraceGroundEvaluator;
use prefix_index::{BranchCandidates, Candidate, PathConditions, ProjectionCache, TraceEventLookup};
pub(super) use prefix_index::{DefinitionInputs, PrefixIndex, PrefixRewindAction, TraceEvents, BUFFERED};
use projection::{AnchorProjection, ProjectedFact, ProjectionPurpose};
pub(super) use scalar::UnresolvedLayout;
pub(crate) use scalar::{OperandBounds, ScalarChoice, ScalarLayout};

// 仅布尔反证沿用逻辑查询的限时。其他有限域调用方仍将中止解释为整场停止。
thread_local! {
    static BOOL_DEADLINE: Cell<Option<Instant>> = const { Cell::new(None) };
}

fn bool_expired() -> bool {
    BOOL_DEADLINE.get().is_some_and(|until| Instant::now() >= until)
}

struct BoolDeadlineGuard(Option<Instant>);

impl BoolDeadlineGuard {
    fn enter() -> Self {
        Self(BOOL_DEADLINE.replace(z3_timeout::query_deadline().map(|deadline| deadline.until)))
    }
}

impl Drop for BoolDeadlineGuard {
    fn drop(&mut self) {
        BOOL_DEADLINE.set(self.0);
    }
}

fn stopping() -> bool {
    program_control::stopping() || bool_expired()
}

#[derive(Clone)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum FiniteDomain {
    Known(Vec<Exp<Sym>>),
    /// 包含全部可行取值，个别候选还可能被残余约束排除。
    Bounded(Vec<Exp<Sym>>),
    Unknown,
}

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
struct DomainKey {
    sym: Sym,
    has_model: bool,
    deferred: bool,
    unique_only: bool,
}

// 穷尽上界只在取得它的重试前缀或保存点内有效。
pub(super) struct OperandBound {
    sym: Sym,
    site: SourceLoc,
    values: Vec<Exp<Sym>>,
}

// 完整枚举对常量形状有严格要求，整场中止时调用方须放弃整组候选。
fn required_constant<T>(value: Option<T>, invariant: &str) -> Option<T> {
    assert!(value.is_some() || stopping(), "{invariant}");
    value
}

type Bound = Option<Vec<Exp<Sym>>>;

/// 只有正合取中的不等式可以直接排除取值。按当前 AST 的身份归组，
/// 不依赖符号编号、位域来源或固定宽度，也不枚举尚未出现的值。
pub(super) unsafe fn exhausted_by_disequalities(ctx: Z3_context, roots: &[Z3_ast]) -> Result<bool, SmtError> {
    let terms = query::flatten_connective(ctx, roots, decl_kind::AND).ok_or(SmtError::ProgramStopped)?;
    let mut excluded = ahash::AHashMap::<Z3_ast, ahash::AHashSet<u128>>::new();
    for &term in &terms {
        z3_timeout::check_query()?;
        let Some((app, kind)) = rewrite::application(ctx, term) else { continue };
        let comparison = match kind {
            decl_kind::NOT => {
                let Some((eq, decl_kind::EQ)) = rewrite::application(ctx, Z3_get_app_arg(ctx, app, 0)) else {
                    continue;
                };
                eq
            }
            decl_kind::DISTINCT if Z3_get_app_num_args(ctx, app) == 2 => app,
            _ => continue,
        };
        let lhs = Z3_get_app_arg(ctx, comparison, 0);
        let rhs = Z3_get_app_arg(ctx, comparison, 1);
        let (input, constant) = if rewrite::is_bitvector_numeral(ctx, lhs) { (rhs, lhs) } else { (lhs, rhs) };
        let Some(value) = rewrite::bitvector_numeral_u128(ctx, constant) else { continue };
        let width = Z3_get_bv_sort_size(ctx, Z3_get_sort(ctx, constant));
        let Some(size) = 1usize.checked_shl(width).filter(|&size| size <= terms.len()) else { continue };
        let values = excluded.entry(input).or_default();
        values.insert(value);
        if values.len() == size {
            return Ok(true);
        }
    }
    Ok(false)
}

// 小字段的结果本身就有完整上界，即使产生它的宽输入没有有限候选。
fn narrow_width_bound(width: u32) -> Bound {
    matches!(width, 1 | 2).then(|| (0..1 << width).map(|value| bits64(value, width)).collect())
}

fn intersect(lhs: Bound, rhs: Bound) -> Bound {
    match (lhs, rhs) {
        (Some(mut lhs), Some(rhs)) => {
            let mut kept = 0;
            for index in 0..lhs.len() {
                if bool_expired() {
                    return None;
                }
                if rhs.contains(&lhs[index]) {
                    lhs.swap(kept, index);
                    kept += 1;
                }
            }
            lhs.truncate(kept);
            Some(lhs)
        }
        (lhs, rhs) => lhs.or(rhs),
    }
}

fn union(lhs: Bound, rhs: Bound) -> Bound {
    let (mut lhs, rhs) = (lhs?, rhs?);
    for value in rhs {
        if bool_expired() {
            return None;
        }
        if !lhs.contains(&value) {
            lhs.push(value);
        }
    }
    Some(lhs)
}

fn resolve<'a, 'prefix: 'a, B: BV>(
    exp: &'a Exp<Sym>,
    prefix: &PathConditions<'prefix, B, impl TraceEventLookup<'prefix, B>>,
) -> &'a Exp<Sym> {
    resolve_aliases(exp, |sym| prefix.definition(sym))
}

// 只在布尔前提中沿缩写查找源表达式。原生翻译和候选锚点保留真实声明。
fn resolve_guard<'a, 'prefix: 'a, B: BV>(
    exp: &'a Exp<Sym>,
    prefix: &PathConditions<'prefix, B, impl TraceEventLookup<'prefix, B>>,
) -> &'a Exp<Sym> {
    resolve_aliases(exp, |sym| prefix.definition(sym).or_else(|| prefix.guard_abbreviation(sym)))
}

fn resolve_aliases<'a>(original: &'a Exp<Sym>, definition: impl Fn(Sym) -> Option<&'a Exp<Sym>>) -> &'a Exp<Sym> {
    let mut exp = original;
    let mut visited = ahash::AHashSet::new();
    while let Exp::Var(sym) = exp {
        if stopping() {
            return original;
        }
        let Some(next) = definition(*sym) else { break };
        if matches!(next, Exp::Var(_)) && !visited.insert(*sym) {
            // 等式仍在前缀中，保留原符号供完整查询使用。
            return original;
        }
        exp = next;
    }
    exp
}

fn append_direct_inputs(exp: &Exp<Sym>, inputs: &mut Vec<Sym>) -> std::ops::Range<usize> {
    const LINEAR_INPUT_LIMIT: usize = 32;
    let start = inputs.len();
    let mut seen: Option<ahash::AHashSet<Sym>> = None;
    // 函数应用的实参由子表达式遍历覆盖。函数声明与自由常量声明分别绑定。
    for term in exp.subexpressions() {
        let Exp::Var(sym) = term else { continue };
        let new = match &mut seen {
            Some(seen) => seen.insert(*sym),
            None => !inputs[start..].contains(sym),
        };
        if new {
            inputs.push(*sym);
            if inputs.len() - start == LINEAR_INPUT_LIMIT {
                seen = Some(inputs[start..].iter().copied().collect());
            }
        }
    }
    start..inputs.len()
}

fn implies_equality<B: BV>(
    guard: &Exp<Sym>,
    lhs: &Exp<Sym>,
    rhs: &Exp<Sym>,
    prefix: &PathConditions<'_, B>,
    mut negated: bool,
    visited: &mut HashSet<(*const Exp<Sym>, bool)>,
) -> bool {
    if stopping() {
        return false;
    }
    let mut guard = resolve_guard(guard, prefix);
    while let Exp::Not(inner) = guard {
        if stopping() || !visited.insert((guard, negated)) {
            return false;
        }
        negated = !negated;
        guard = resolve_guard(inner, prefix);
    }
    match guard {
        Exp::Eq(a, b) | Exp::Neq(a, b) if matches!(guard, Exp::Neq(..)) == negated => {
            (&**a == lhs && &**b == rhs) || (&**b == lhs && &**a == rhs)
        }
        Exp::And(a, b) | Exp::Or(a, b) if matches!(guard, Exp::Or(..)) == negated => {
            visited.insert((guard, negated))
                && (implies_equality(a, lhs, rhs, prefix, negated, visited)
                    || implies_equality(b, lhs, rhs, prefix, negated, visited))
        }
        _ => false,
    }
}

fn constant(exp: &Exp<Sym>) -> Option<Exp<Sym>> {
    match exp {
        Exp::Bits(bits) if bits.len() <= 64 => {
            let value = bits.iter().rev().fold(0, |word, bit| (word << 1) | u64::from(*bit));
            Some(bits64(value, bits.len() as u32))
        }
        Exp::Bits(_) | Exp::Bits64(_) => Some(exp.clone()),
        _ => None,
    }
}

// 小的无符号闭区间可作为现有有限域投影的锚点。合取取交，析取须两侧都覆盖。
fn unsigned_anchor_upper<B: BV>(
    exp: &Exp<Sym>,
    target: &Exp<Sym>,
    prefix: &PathConditions<'_, B>,
    guard_holds: impl Fn(&Exp<Sym>) -> bool + Copy,
    memo: &mut ahash::AHashMap<*const Exp<Sym>, Option<Option<u8>>>,
) -> Option<u8> {
    use Exp::*;
    if stopping() {
        return None;
    }
    let exp = resolve_guard(exp, prefix);
    let key = std::ptr::from_ref(exp);
    if let Some(cached) = memo.get(&key) {
        return cached.flatten();
    }
    // 外层 None 表示正在访问，完成后记录已证明的上界或未知。
    memo.insert(key, None);
    let result = stacker::maybe_grow(32 * 1024, 1024 * 1024, || {
        let literal = |value| match resolve(value, prefix) {
            Bits64(bits) => u8::try_from(bits.lower_u64()).ok(),
            Bits(bits) if bits.iter().skip(8).all(|bit| !bit) => {
                Some(bits.iter().take(8).rev().fold(0, |value, bit| (value << 1) | u8::from(*bit)))
            }
            _ => None,
        };
        let matches_anchor = |operand| {
            let mut operand = resolve(operand, prefix);
            while let ZeroExtend(_, inner) | SignExtend(_, inner) = operand {
                // 扩展只添加高位，扩展后的无符号上界也覆盖原位模式。
                operand = resolve(inner, prefix);
            }
            operand == target
        };
        let mut upper = |operand| unsigned_anchor_upper(operand, target, prefix, guard_holds, memo);
        match exp {
            And(a, b) => match (upper(a), upper(b)) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
            Or(a, b) => {
                let right = upper(b)?;
                if let Not(guard) = resolve_guard(a, prefix) {
                    if guard_holds(guard) {
                        return Some(right);
                    }
                }
                Some(upper(a)?.max(right))
            }
            Not(inner) => match resolve_guard(inner, prefix) {
                Not(value) => upper(value),
                _ => None,
            },
            Bool(false) => Some(0),
            Bvule(a, b) | Eq(a, b) if matches_anchor(a) => literal(b),
            Bvuge(a, b) | Eq(a, b) if matches_anchor(b) => literal(a),
            Bvult(a, b) if matches_anchor(a) => literal(b)?.checked_sub(1),
            Bvugt(a, b) if matches_anchor(b) => literal(a)?.checked_sub(1),
            _ => None,
        }
    });
    memo.insert(key, Some(result));
    result
}

// 掩码覆盖目标切片的每一位时，等式给出切片的唯一候选。
fn masked_slice<B: BV>(
    target: &Exp<Sym>,
    masked: &Exp<Sym>,
    result: &Exp<Sym>,
    prefix: &PathConditions<'_, B>,
) -> Option<Exp<Sym>> {
    let Exp::Extract(high, low, source) = target else { return None };
    let Exp::Bvand(lhs, rhs) = masked else { return None };
    let (lhs, rhs, source) = (resolve(lhs, prefix), resolve(rhs, prefix), resolve(source, prefix));
    let mask = if lhs == source {
        rhs
    } else if rhs == source {
        lhs
    } else {
        return None;
    };
    match mask {
        Exp::Bits64(bits) if bits.extract(*high, *low).is_some_and(|slice| slice == B64::ones(slice.len())) => (),
        Exp::Bits(bits) if bits.get(*low as usize..=*high as usize)?.iter().all(|bit| *bit) => (),
        _ => return None,
    }
    match result {
        Exp::Bits64(bits) => bits.extract(*high, *low).map(Exp::Bits64),
        Exp::Bits(bits) => constant(&Exp::Bits(bits.get(*low as usize..=*high as usize)?.to_vec())),
        _ => None,
    }
}

// 只识别能产生有限上界的布尔形式。排除项与其他谓词在代入候选后检查。
fn bound<B: BV>(
    exp: &Exp<Sym>,
    target: &Exp<Sym>,
    prefix: &PathConditions<'_, B>,
    negated: bool,
    memo: &mut HashMap<(Sym, bool), Bound>,
) -> Bound {
    use Exp::*;
    // 调用栈只随 Rust 函数调用增长；守卫定义可以任意深，故把待完成的运算保存在堆上。
    #[derive(Clone, Copy)]
    enum Input<'a> {
        Predicate(&'a Exp<Sym>, bool),
        Arm { guard: &'a Exp<Sym>, inverted: bool, value: &'a Exp<Sym>, negated: bool },
    }
    enum Step<'a> {
        Visit(Input<'a>),
        Cache(Sym, bool),
        Then { intersection: bool, right: Input<'a> },
        Combine { intersection: bool, left: Bound },
    }
    use Input::*;
    use Step::*;

    let mut steps = vec![Visit(Predicate(exp, negated))];
    let mut visiting = ahash::AHashSet::new();
    let mut result = None;
    while let Some(step) = steps.pop() {
        if stopping() {
            return None;
        }
        match step {
            Visit(Predicate(exp, negated)) => {
                if let Var(sym) = exp {
                    if let Some(cached) = memo.get(&(*sym, negated)) {
                        result = cached.clone();
                        continue;
                    }
                    if visiting.contains(&(*sym, negated)) {
                        result = None;
                        continue;
                    }
                    if let Some(answer) = prefix
                        .index
                        .abbreviation_shape(*sym, negated)
                        .and_then(|shape| shape.default_bound(target, prefix))
                    {
                        result = answer;
                        continue;
                    }
                    visiting.insert((*sym, negated));
                    steps.push(Cache(*sym, negated));
                }
                #[cfg(test)]
                BOUND_NODE_VISITS.set(BOUND_NODE_VISITS.get() + 1);
                let exp = resolve_guard(exp, prefix);
                match exp {
                    Eq(lhs, rhs) | Neq(lhs, rhs) if matches!(exp, Eq(..)) != negated => {
                        let (lhs, rhs) = (resolve(lhs, prefix), resolve(rhs, prefix));
                        let value = if lhs == target {
                            constant(rhs)
                        } else if rhs == target {
                            constant(lhs)
                        } else {
                            masked_slice(target, lhs, rhs, prefix).or_else(|| masked_slice(target, rhs, lhs, prefix))
                        };
                        result = value.map(|value| vec![value]);
                    }
                    Not(inner) => steps.push(Visit(Predicate(inner, !negated))),
                    And(lhs, rhs) | Or(lhs, rhs) => {
                        steps.push(Then {
                            intersection: matches!(exp, And(..)) != negated,
                            right: Predicate(rhs, negated),
                        });
                        steps.push(Visit(Predicate(lhs, negated)));
                    }
                    Ite(guard, yes, no) => {
                        steps.push(Then {
                            intersection: false,
                            right: Arm { guard, inverted: true, value: no, negated },
                        });
                        steps.push(Visit(Arm { guard, inverted: false, value: yes, negated }));
                    }
                    Bool(value) if *value == negated => result = Some(Vec::new()),
                    _ => result = None,
                }
            }
            Visit(Arm { guard, inverted, value, negated }) => {
                steps.push(Then { intersection: true, right: Predicate(value, negated) });
                steps.push(Visit(Predicate(guard, inverted)));
            }
            Cache(sym, negated) => {
                assert!(visiting.remove(&(sym, negated)));
                memo.insert((sym, negated), result.clone());
            }
            Then { intersection, right } => {
                // 空集与任意域的交仍为空集，未知上界与任意域的并仍未知。
                if (intersection && result.as_ref().is_some_and(Vec::is_empty)) || (!intersection && result.is_none()) {
                    continue;
                }
                steps.push(Combine { intersection, left: result.take() });
                steps.push(Visit(right));
            }
            Combine { intersection, left } => {
                result = if intersection { intersect(left, result) } else { union(left, result) };
            }
        }
    }
    result
}

// 一次查询内的定义和活动守卫不变。按共享子项记忆上界，兄弟臂及回滚后的查询另算。
#[derive(Default)]
struct ValueBoundSearch {
    values: ahash::AHashMap<*const Exp<Sym>, Bound>,
    contextual: ahash::AHashMap<(Option<Sym>, *const Exp<Sym>), Bound>,
}

impl ValueBoundSearch {
    // ITE 的两个值臂即使没有显式断言，也可能给出有限上界。
    fn value<B: BV>(&mut self, exp: &Exp<Sym>, prefix: &PathConditions<'_, B>) -> Bound {
        self.search(exp, prefix, false)
    }

    fn bound<B: BV>(&mut self, exp: &Exp<Sym>, prefix: &PathConditions<'_, B>) -> Bound {
        self.search(exp, prefix, true)
    }

    fn search<B: BV>(&mut self, root: &Exp<Sym>, prefix: &PathConditions<'_, B>, with_assertions: bool) -> Bound {
        enum Step<'a> {
            Visit(&'a Exp<Sym>),
            Union(Option<Sym>, *const Exp<Sym>),
        }
        let mut pending = vec![Step::Visit(root)];
        let mut results = Vec::new();
        while let Some(step) = pending.pop() {
            if bool_expired() {
                return None;
            }
            let (symbol, key, result) = match step {
                Step::Visit(input) => {
                    let subject = resolve(input, prefix);
                    let key = std::ptr::from_ref(subject);
                    // 断言索引保留输入的符号身份，结构上界按解析后的节点共享。
                    let symbol = if let Exp::Var(sym) = input { Some(*sym) } else { None };
                    let direct = if with_assertions {
                        if let Some(cached) = self.contextual.get(&(symbol, key)) {
                            results.push(cached.clone());
                            continue;
                        }
                        #[cfg(test)]
                        BOUND_SEARCHES.set(BOUND_SEARCHES.get() + 1);
                        intersect(self.value(subject, prefix), prefix.assertion_bound(input, subject))
                    } else {
                        if !matches!(subject, Exp::Ite(..)) {
                            results.push(constant(subject).map(|v| vec![v]));
                            continue;
                        }
                        if let Some(cached) = self.values.get(&key) {
                            results.push(cached.clone());
                            continue;
                        }
                        #[cfg(test)]
                        BOUND_VALUE_VISITS.set(BOUND_VALUE_VISITS.get() + 1);
                        None
                    };
                    if direct.is_none() {
                        if let Exp::Ite(_, yes, no) = subject {
                            pending.extend([Step::Union(symbol, key), Step::Visit(no), Step::Visit(yes)]);
                            continue;
                        }
                    }
                    (symbol, key, direct)
                }
                Step::Union(symbol, key) => {
                    let right = results.pop().unwrap();
                    let left = results.pop().unwrap();
                    (symbol, key, union(left, right))
                }
            };
            if with_assertions {
                self.contextual.insert((symbol, key), result.clone());
            } else {
                self.values.insert(key, result.clone());
            }
            results.push(result);
        }
        results.pop().unwrap()
    }
}

fn value_bound<B: BV>(exp: &Exp<Sym>, prefix: &PathConditions<'_, B>) -> Bound {
    ValueBoundSearch::default().value(exp, prefix)
}

impl<B: BV> PathConditions<'_, B> {
    // 收集公式显式给出的有限集合。构图可另用窄结果的位宽补全上界。
    fn bounds(&self, subject: &Exp<Sym>) -> Bound {
        ValueBoundSearch::default().bound(subject, self)
    }

    /// 每条断言都是一个自由位向量的显式取值集合时，各变量可独立选取见证。
    /// 同一变量的多条断言须取交集。派生变量和跨变量约束仍交给原投影。
    fn independent_choices(&self) -> Option<HashMap<Sym, Vec<Exp<Sym>>>> {
        let mut domains = HashMap::<Sym, Vec<Exp<Sym>>>::new();
        for assertion in self.assertions() {
            let mut symbol = None;
            let mut values = Vec::new();
            let mut pending = vec![assertion];
            while let Some(term) = pending.pop() {
                if stopping() {
                    return None;
                }
                match term {
                    Exp::Or(left, right) => pending.extend([left.as_ref(), right.as_ref()]),
                    Exp::Eq(left, right) => {
                        let (sym, literal) = match (left.as_ref(), right.as_ref()) {
                            (Exp::Var(sym), literal) | (literal, Exp::Var(sym)) => (*sym, constant(literal)?),
                            _ => return None,
                        };
                        if self.definition(sym).is_some() || symbol.replace(sym).is_some_and(|old| old != sym) {
                            return None;
                        }
                        values.push(literal);
                    }
                    _ => return None,
                }
            }
            domains.entry(symbol?).and_modify(|domain| domain.retain(|v| values.contains(v))).or_insert(values);
        }
        Some(domains)
    }

    fn comparison_subjects<'a>(&'a self, exp: &'a Exp<Sym>, subjects: &mut Vec<&'a Exp<Sym>>) {
        use Exp::*;
        // 分支两侧检查同一完整谓词。一个定义通过多个布尔臂到达时，
        // 同一操作数的候选和判定一致；保留从左向右第一次出现的位置。
        let mut visited = HashSet::new();
        let mut symbols = HashSet::new();
        let mut pending = vec![exp];
        while let Some(next) = pending.pop() {
            if stopping() {
                return;
            }
            let node = resolve(next, self);
            if !visited.insert(std::ptr::from_ref(node)) {
                continue;
            }
            match node {
                Eq(lhs, rhs) | Neq(lhs, rhs) => {
                    for (symbolic, concrete) in [(lhs, rhs), (rhs, lhs)] {
                        if constant(resolve(concrete, self)).is_some()
                            && constant(resolve(symbolic, self)).is_none()
                            && !matches!(&**symbolic, Var(sym) if !symbols.insert(*sym))
                        {
                            subjects.push(symbolic);
                        }
                    }
                }
                Not(inner) => pending.push(inner),
                And(lhs, rhs) | Or(lhs, rhs) => {
                    pending.push(rhs);
                    pending.push(lhs);
                }
                Ite(condition, yes, no) => {
                    pending.push(no);
                    pending.push(yes);
                    pending.push(condition);
                }
                _ => (),
            }
        }
    }
}

// structural_bool 可能替换 AST。字面量必须用化简后的残余式识别。
struct ProjectionLiterals {
    values: HashMap<Sym, bool>,
    only_literals: bool,
}

impl ProjectionLiterals {
    fn new() -> Self {
        Self { values: HashMap::new(), only_literals: true }
    }

    fn record(&mut self, literal: Option<(Sym, bool)>, common: &HashMap<Sym, bool>) -> bool {
        if let Some((sym, positive)) = literal {
            if let Some(previous) = common.get(&sym) {
                return *previous == positive;
            }
            return self.values.insert(sym, positive).is_none_or(|previous| previous == positive);
        }
        self.only_literals = false;
        true
    }
}

impl<'ctx> Ast<'ctx> {
    fn substitute(&self, old: &Self, new: &Self) -> Option<Self> {
        self.substitute_many(&[old.z3_ast], &[new.z3_ast])
    }

    pub(super) fn substitute_and_simplify(&self, bindings: &[(Self, Self)]) -> Option<Self> {
        let mut result = self.substitute_bindings(bindings)?;
        result.simplify().then_some(result)
    }

    pub(super) fn substitute_bindings(&self, bindings: &[(Self, Self)]) -> Option<Self> {
        let (from, to): (Vec<_>, Vec<_>) = bindings.iter().map(|(term, value)| (term.z3_ast, value.z3_ast)).unzip();
        self.substitute_many(&from, &to)
    }

    pub(super) fn substitute_many(&self, old: &[Z3_ast], new: &[Z3_ast]) -> Option<Self> {
        if old.is_empty() {
            return Some(self.clone());
        }
        if self.can_substitute_with_checks() {
            #[cfg(test)]
            PROJECT_SUBSTITUTIONS.set(PROJECT_SUBSTITUTIONS.get() + 1);
            assert_eq!(old.len(), new.len());
            let replacements: Vec<_> = old.iter().copied().zip(new.iter().copied()).collect();
            // self 持有的根活过下方的一次性改写表。
            let mut dependencies = rewrites::InputDependencies::with_root_lifetime(
                old.iter().copied().enumerate(),
                rewrites::RootLifetime::OutlivesCache,
            );
            return rewrites::SubgraphRewrites::new(self.ctx)
                .substitute(self, &replacements, &mut dependencies, false)
                .map(|(ast, _)| ast);
        }
        unsafe { Self::substitute_many_native(self.ctx, self.z3_ast, old, new) }
    }

    fn substitute_many_with_shared(
        &self,
        old: &[Z3_ast],
        new: &[Z3_ast],
        replacements: &[rewrites::Replacement],
        shared_deps: &rewrites::InputDependencies,
        shared_subgraphs: &rewrites::SubgraphRewrites<'ctx>,
    ) -> Option<Self> {
        if old.is_empty() {
            return Some(self.clone());
        }
        if self.can_substitute_with_checks() {
            #[cfg(test)]
            PROJECT_SUBSTITUTIONS.set(PROJECT_SUBSTITUTIONS.get() + 1);
            debug_assert_eq!(old.len(), new.len());
            debug_assert!(replacements.iter().copied().eq(old.iter().copied().zip(new.iter().copied())));
            return shared_subgraphs.substitute_once(self, replacements, shared_deps);
        }
        unsafe { Self::substitute_many_native(self.ctx, self.z3_ast, old, new) }
    }

    fn can_substitute_with_checks(&self) -> bool {
        let z3 = self.ctx.z3_ctx;
        // Z3 5.4 的 expr_safe_replace 不检查取消。逐节点代入可及时停止，量词仍由 Z3 处理绑定。
        unsafe {
            (checks_enabled()
                || z3_timeout::effective_local_deadline().is_some()
                || BOOL_DEADLINE.get().is_some()
                || z3_timeout::optional_bool_deadline().is_some())
                && Z3_is_app(z3, self.z3_ast)
                && Z3_get_app_num_args(z3, projection::ast_as_app_unchecked(z3, self.z3_ast)) > 0
        }
    }

    // 调用方须保活根和替换对中的 AST，且它们都属于 ctx。
    unsafe fn substitute_many_native(ctx: &'ctx Context, root: Z3_ast, old: &[Z3_ast], new: &[Z3_ast]) -> Option<Self> {
        #[cfg(test)]
        PROJECT_SUBSTITUTIONS.set(PROJECT_SUBSTITUTIONS.get() + 1);
        assert_eq!(old.len(), new.len());
        let z3 = ctx.z3_ctx;
        let z3_ast = z3_timeout::program_call(z3, || {
            Z3_substitute(z3, root, old.len().try_into().unwrap(), old.as_ptr(), new.as_ptr())
        })?;
        Some(witness_shadow::owned_ast(ctx, z3_ast))
    }

    fn finite_bits(&mut self) -> Option<Exp<Sym>> {
        let unbounded = self.ctx.has_unbounded_rewriting();
        let literal = unsafe { Z3_is_numeral_ast(self.ctx.z3_ctx, self.z3_ast) };
        if !unbounded || !literal {
            self.simplify_small().then_some(())?;
        }
        let width = unsafe {
            let ctx = self.ctx.z3_ctx;
            let sort = Z3_get_sort(ctx, self.z3_ast);
            if Z3_get_sort_kind(ctx, sort) != SortKind::BV || !Z3_is_numeral_ast(ctx, self.z3_ast) {
                return None;
            }
            Z3_get_bv_sort_size(ctx, sort)
        };
        if width <= 64 {
            return Some(bits64(self.get_numeral_u64().expect("位向量常量必须能读取"), width));
        }
        if unbounded {
            let text = unsafe { CStr::from_ptr(Z3_get_numeral_string(self.ctx.z3_ctx, self.z3_ast)) };
            let value = num_bigint::BigUint::parse_bytes(text.to_bytes(), 10).expect("位向量常量应为十进制整数");
            return Some(Exp::Bits((0..width).map(|bit| value.bit(u64::from(bit))).collect()));
        }
        let mut bits = Vec::with_capacity(width as usize);
        for low in (0..width).step_by(64) {
            let size = (width - low).min(64);
            let mut part = self.extract(low + size - 1, low);
            part.simplify().then_some(())?;
            let word = part.get_numeral_u64().expect("常量的位向量切片必须能读取");
            bits.extend((0..size).map(|index| word >> index & 1 != 0));
        }
        Some(Exp::Bits(bits))
    }
}

#[derive(Default)]
pub(super) struct LoopSlice(RefCell<scalar::ArmFacts>);

impl<'ctx, B: BV> Solver<'ctx, B> {
    /// 当前继续帧的保存点及其子层可以用新增前提作不可达反证。
    pub(crate) fn mark_refutation_start(&mut self) {
        if let Some(prefix) = PathConditions::new(self) {
            let start = prefix.ordinary_assertion_count();
            self.savepoints.last_mut().expect("继续帧必须有保存点").refutation_start = Some(start);
        }
    }

    pub(crate) fn mark_loop_slice(&mut self) {
        if !self.region_queries_deferred() {
            return;
        }
        let Some(prefix) = PathConditions::new(self) else { return };
        let mut slice = LoopSlice::default();
        slice.0.get_mut().update_guards(self, &prefix);
        // 只登记进入该片时已成立的前提，后续的临时分支条件不改变前缀视图。
        self.savepoints.last_mut().expect("循环片必须有保存点").loop_slice = Some(Box::new(slice));
    }

    pub(super) fn assertion_excluded_by_loop_slice(&self, exp: &Exp<Sym>) -> bool {
        let Some((_, slice)) = self.current_loop_slice() else { return false };
        PathConditions::new(self).is_some_and(|prefix| slice.0.borrow_mut().excludes_guarded_assertion(exp, &prefix))
    }

    /// 前缀索引同时覆盖已发布和事务内的定义。存在重绑时不能按当前符号解释旧表达式。
    pub(super) fn prefix_definition(&self, symbol: Sym) -> Option<&Exp<Sym>> {
        PathConditions::new(self)?.definition(symbol)
    }

    /// 只接受由表达式定义确定的位向量常量，不读取当前求解模型。
    pub(crate) fn structural_bitvector(&self, exp: &Exp<Sym>) -> Option<B> {
        match &self.translate_exp(exp).finite_bits()? {
            Exp::Bits64(bits) => Some(B::new(bits.lower_u64(), bits.len())),
            Exp::Bits(bits) => Some(model_bits_to_bv(bits).unwrap()),
            _ => unreachable!("结构常量必须是位向量"),
        }
    }

    pub(crate) fn structural_bits(&self, sym: Sym) -> Option<Vec<bool>> {
        match self.translate_exp(&Exp::Var(sym)).finite_bits()? {
            Exp::Bits(ref mut bits) => Some(std::mem::take(bits)),
            Exp::Bits64(bits) => Some(bits.to_vec()),
            _ => unreachable!("结构常量必须是位向量"),
        }
    }

    pub(crate) fn path_implies_tag(&self, tag: Sym, ctor: Name) -> bool {
        self.path_implies_equality(&Exp::Var(tag), &ctor.to_smt())
    }

    /// 只复用当前路径已断言的等式，路径可满足性另行判定。
    pub(crate) fn path_implies_equality(&self, lhs: &Exp<Sym>, rhs: &Exp<Sym>) -> bool {
        if self.transaction_invalid() {
            return false;
        }
        let Some(prefix) = PathConditions::new(self) else { return false };
        let mut visited = HashSet::new();
        let implied = prefix.path_guards().any(|guard| implies_equality(guard, lhs, rhs, &prefix, false, &mut visited));
        implied
    }

    /// 比较活动臂或已发布路径的最近守卫。两棵 AST 相同只证明蕴含。
    pub(crate) fn latest_guard_matches(&self, condition: &Exp<Sym>) -> bool {
        if self.transaction_invalid() {
            return false;
        }
        let Some(prefix) = PathConditions::new(self) else { return false };
        let Some(guard) = prefix.path_guards().next() else { return false };
        // 例如标签为 ite(g, A, B) 时，tag ≠ B 和 tag = A 都能化简为 g。
        let mut asserted = self.translate_exp(guard);
        let mut target = self.translate_exp(condition);
        asserted.simplify();
        target.simplify();
        asserted.z3_ast == target.z3_ast
    }

    pub(crate) fn arm_error_guard_is_dead(&self, reach: &Exp<Sym>) -> bool {
        PathConditions::new(self)
            .is_some_and(|prefix| guard_conflict::contradiction(&prefix, reach, &self.transaction_conditions))
            || self.structural_bool(reach) == Some(false)
    }

    /// 条件在所有剩余候选中同值时才折叠。只证明蕴含，完整前缀仍由原入口认证。
    pub(crate) fn finite_domain_bool(&self, exp: &Exp<Sym>) -> Option<bool> {
        #[cfg(test)]
        BOOL_PROOF_CALLS.set(BOOL_PROOF_CALLS.get() + 1);
        let _reset = BoolDeadlineGuard::enter();
        if stopping() {
            return None;
        }
        let prefix = PathConditions::new(self)?;
        if let Some(truth) = prefix.excluded_slice_comparison(exp) {
            return Some(truth);
        }
        let mut subjects = Vec::new();
        prefix.comparison_subjects(exp, &mut subjects);
        if stopping() || subjects.is_empty() {
            return None;
        }
        let predicate = self.translate_exp(exp);

        // 两侧仍分别化简各自的谓词。共享候选及排除结果，空域时两侧均可判死。
        let mut branch_exp = exp;
        while let Exp::Not(inner) = branch_exp {
            if stopping() {
                return None;
            }
            branch_exp = inner;
        }
        let mut cache = prefix.index.branch.borrow_mut();
        if cache.as_ref().is_none_or(|entry| &entry.predicate != branch_exp) {
            *cache = Some(BranchCandidates { predicate: branch_exp.clone(), subjects: Vec::new() });
        }
        let prepared = &mut cache.as_mut().unwrap().subjects;
        for (index, subject) in subjects.into_iter().enumerate() {
            if stopping() {
                return None;
            }
            if index == prepared.len() {
                let candidates = prefix.bounds(subject).and_then(|values| {
                    values
                        .into_iter()
                        .map(|value| (!stopping()).then_some(Candidate { value, excluded: None }))
                        .collect()
                });
                // 未完成的上界不能作为无候选或未知上界发布给下一次查询。
                if stopping() {
                    return None;
                }
                prepared.push(candidates);
            }
            let Some(candidates) = &mut prepared[index] else { continue };
            let ast = self.translate_exp(subject);
            let anchor = prefix.branch_anchor(self, &ast);
            let mut result = None;
            let mut undecided = false;
            let mut anchor_dependency = None;
            let mut independent_truth = None;
            for candidate in candidates {
                if stopping() {
                    return None;
                }
                let value = self.translate_exp(&candidate.value);
                let excluded = match candidate.excluded {
                    Some(excluded) => excluded,
                    None => {
                        let excluded = prefix.excludes_branch_candidate(self, &anchor, &value);
                        if stopping() {
                            return None;
                        }
                        *candidate.excluded.insert(excluded)
                    }
                };
                if excluded {
                    continue;
                }
                let depends_on_anchor = match anchor_dependency {
                    Some(found) => found,
                    None => {
                        let found = projection::may_contain_anchor(&predicate, &ast)?;
                        anchor_dependency = Some(found);
                        found
                    }
                };
                let truth = if depends_on_anchor {
                    let mut substituted = predicate.substitute(&ast, &value)?;
                    if stopping() {
                        return None;
                    }
                    substituted.structural_bool()
                } else {
                    *independent_truth.get_or_insert_with(|| predicate.clone().structural_bool())
                };
                match truth {
                    Some(current) if result.is_none() || result == Some(current) => result = Some(current),
                    _ => {
                        undecided = true;
                        break;
                    }
                }
            }
            if !undecided {
                return result.or(Some(false));
            }
        }
        None
    }

    /// 在需要证明原语联合边界时，按同一组输入检查整个谓词。
    pub(crate) fn finite_domain_predicate(&self, exp: &Exp<Sym>) -> Option<bool> {
        let prefix = PathConditions::new(self)?;
        let mut answer = None;
        self.combined_values(&prefix, exp, |mut value, _| {
            let Some(current) = required_constant(value.structural_bool(), "有限域谓词必须为布尔常量")
            else {
                return false;
            };
            if answer.is_some_and(|previous| previous != current) {
                answer = None;
                false
            } else {
                answer = Some(current);
                true
            }
        })?;
        answer
    }

    pub(crate) fn note_finite_domain_use(&self, category: &'static str, info: SourceLoc) {
        if self.no_smt() && crate::config::RegionOptions::current().progress {
            no_smt::record(category, info);
        }
    }

    pub(crate) fn set_operand_bound(&mut self, sym: Sym, site: SourceLoc, values: Vec<Exp<Sym>>) {
        let arm = self.savepoints.last_mut().expect("操作数上界必须属于活动重试臂");
        arm.operand_bound = Some(Box::new(OperandBound { sym, site, values }));
    }

    /// 普通重试没有专用保存点。余集与新断言同属当前前缀，安装求解模型不改变这个上界。
    pub(crate) fn set_retry_bound(&mut self, sym: Sym, site: SourceLoc, values: Vec<Exp<Sym>>) {
        let index = self.finite_prefix.as_mut().expect("有限域重试必须有前缀索引");
        index.retry_bound = Some(Box::new(OperandBound { sym, site, values }));
    }

    pub(crate) fn operand_bound(&self, sym: Sym) -> Option<FiniteDomain> {
        let bound = self
            .savepoints
            .iter()
            .rev()
            .filter_map(|arm| arm.operand_bound.as_deref())
            .find(|bound| bound.sym == sym)?;
        if !self.region_queries_deferred() {
            return None;
        }
        PathConditions::new(self)?; // 符号已重绑时重新推导。
        Some(FiniteDomain::Bounded(bound.values.clone()))
    }

    /// 返回定义和当前前缀约束覆盖的全部候选，个别候选可能不可行。
    pub(crate) fn finite_value_candidates(&self, sym: Sym) -> Option<Vec<Exp<Sym>>> {
        PathConditions::new(self)?.bounds(&Exp::Var(sym))
    }

    #[cfg(test)]
    pub(crate) fn finite_domain(&self, sym: Sym) -> FiniteDomain {
        let Some(prefix) = PathConditions::new(self) else { return FiniteDomain::Unknown };
        self.finite_domain_for(&prefix, sym, None)
    }

    fn domain_key(&self, sym: Sym) -> DomainKey {
        DomainKey {
            sym,
            has_model: self.has_stashed_model(),
            deferred: self.region_queries_deferred(),
            unique_only: false,
        }
    }

    fn finite_domain_for(
        &self,
        prefix: &PathConditions<'_, B>,
        sym: Sym,
        unique_range: Option<&RangeInclusive<i128>>,
    ) -> FiniteDomain {
        let key = self.domain_key(sym);
        if let Some(answer) = prefix.index.domains.borrow().get(&key) {
            return answer.clone();
        }
        // 异值反证只给唯一值消费方提供上界。它与完整域共用前缀失效规则，
        // 关闭 SMT 时仍须在调用当下确认前缀可行性。
        let unique_key = DomainKey { unique_only: true, ..key };
        if unique_range.is_some() && self.validates_candidates() {
            if let Some(answer) = prefix.index.domains.borrow().get(&unique_key) {
                return answer.clone();
            }
        }
        #[cfg(test)]
        DOMAIN_PROJECTIONS.set(DOMAIN_PROJECTIONS.get() + 1);
        let mut answer = self.projected_finite_domain(prefix, sym);
        let mut unique_only = false;
        if matches!(answer, FiniteDomain::Unknown) && !stopping() {
            (answer, unique_only) = self.combined_finite_domain(prefix, sym, unique_range);
        }
        if matches!(answer, FiniteDomain::Unknown) && !stopping() {
            answer = self.compact_signed_range_domain(prefix, sym);
            unique_only = false;
        }
        if stopping() {
            return FiniteDomain::Unknown;
        }
        if self.decls.contains_key(&sym) && (!unique_only || self.validates_candidates()) {
            prefix.index.domains.borrow_mut().insert(if unique_only { unique_key } else { key }, answer.clone());
        }
        answer
    }

    fn signed_range_literals(width: u32, lower: i128, upper: i128) -> Bound {
        if !(1..=128).contains(&width) {
            return None;
        }
        let signed_max = i128::MAX >> (128 - width);
        let lower = lower.max(!signed_max);
        let upper = upper.min(signed_max);
        if !upper.checked_sub(lower).is_some_and(|span| (0..=i128::from(u8::MAX)).contains(&span)) {
            return None;
        }
        let literal = |value: i128| {
            if width <= 64 {
                Exp::Bits64(B64::get_slice_int(width, value, 0))
            } else {
                Exp::Bits((0..width).map(|bit| value >> bit & 1 == 1).collect())
            }
        };
        Some((lower..=upper).map(literal).collect())
    }

    /// 当精确投影与组合图均无结果时，复用当前前缀已证明的紧致有符号小区间（跨度 <= 255），
    /// 并沿保值位宽转换（Var / SignExtend / 非负 ZeroExtend / 不越界低位 Extract）传播区间。
    fn compact_signed_range_domain(&self, prefix: &PathConditions<'_, B>, sym: Sym) -> FiniteDomain {
        enum PreservingCast {
            Identity,
            SignExtend,
            ZeroExtend,
            LowExtract(u32),
        }

        let Some(width) = self.length(sym).filter(|width| (1..=128).contains(width)) else {
            return FiniteDomain::Unknown;
        };
        prefix.index.arm_facts.borrow_mut().update(self, prefix);
        let facts = prefix.index.arm_facts.borrow();

        let mut chain = Vec::new();
        let mut seen = HashSet::new();
        let mut cur = sym;
        while seen.insert(cur) {
            let Some(def) = prefix.definition(cur) else { break };
            let next = match def {
                Exp::Var(inner) => Some((*inner, PreservingCast::Identity)),
                Exp::SignExtend(_, inner) => match inner.as_ref() {
                    Exp::Var(src) => Some((*src, PreservingCast::SignExtend)),
                    _ => None,
                },
                Exp::ZeroExtend(_, inner) => match inner.as_ref() {
                    Exp::Var(src) => Some((*src, PreservingCast::ZeroExtend)),
                    _ => None,
                },
                Exp::Extract(hi, 0, inner) => match inner.as_ref() {
                    Exp::Var(src) => hi.checked_add(1).map(|w| (*src, PreservingCast::LowExtract(w))),
                    _ => None,
                },
                _ => None,
            };
            let Some((inner, cast)) = next else { break };
            chain.push((cur, cast));
            cur = inner;
        }

        let src_range = facts.signed_range(cur);
        let mut lo = *src_range.start();
        let mut hi = *src_range.end();
        for (node, cast) in chain.into_iter().rev() {
            let preserved = match cast {
                PreservingCast::Identity | PreservingCast::SignExtend => true,
                PreservingCast::ZeroExtend => lo >= 0,
                PreservingCast::LowExtract(w) if (1..=128).contains(&w) => {
                    let w_max = i128::MAX >> (128 - w);
                    lo >= !w_max && hi <= w_max
                }
                PreservingCast::LowExtract(_) => false,
            };
            if !preserved {
                lo = i128::MIN;
                hi = i128::MAX;
            }
            let node_range = facts.signed_range(node);
            lo = lo.max(*node_range.start());
            hi = hi.min(*node_range.end());
        }
        drop(facts);

        if lo == i128::MIN && hi == i128::MAX {
            return FiniteDomain::Unknown;
        }
        Self::signed_range_literals(width, lo, hi).map_or(FiniteDomain::Unknown, FiniteDomain::Bounded)
    }

    pub(crate) fn project_loop_domain(&self, target: Sym, project_assertions: bool) -> FiniteDomain {
        if project_assertions {
            let domain = self.project_loop_input_domain(target);
            if !matches!(domain, FiniteDomain::Unknown) {
                return domain;
            }
        }
        if stopping() {
            return FiniteDomain::Unknown;
        }
        // 只在精确投影未得到结果时使用定义的结构上界。
        // 位宽规则与断言无关，所得候选仍须由调用方检查或带守卫交付。
        if let Some((width, upper)) =
            self.length(target).zip(self.structural_unsigned_upper(target).and_then(|upper| u8::try_from(upper).ok()))
        {
            return FiniteDomain::Bounded((0..=upper).map(|value| bits64(u64::from(value), width)).collect());
        }
        let Some(prefix) = PathConditions::new(self) else { return FiniteDomain::Unknown };
        self.loop_choice_upper(&prefix, target).map_or(FiniteDomain::Unknown, FiniteDomain::Bounded)
    }

    /// 已成立的小区间用作投影输入。候选仍保留原位宽及补码。
    fn loop_input_bound(&self, prefix: &PathConditions<'_, B>, source: Sym) -> Bound {
        let width = self.length(source).filter(|width| (1..=128).contains(width))?;
        let signed = self.known_signed_range(source).expect("循环投影使用同一个有效前缀");
        if let Some(values) = Self::signed_range_literals(width, *signed.start(), *signed.end()) {
            return Some(values);
        }
        let anchor = Exp::Var(source);
        let mut memo = ahash::AHashMap::new();
        let upper = prefix
            .assertions()
            .filter_map(|exp| {
                unsigned_anchor_upper(
                    exp,
                    &anchor,
                    prefix,
                    |guard| prefix.known_choice(self, guard) == Some(true),
                    &mut memo,
                )
            })
            .min()?;
        let upper = upper.min(u8::MAX >> (8 - width.min(8)));
        Some((0..=upper).map(|value| bits64(u64::from(value), width)).collect())
    }

    /// 循环控制量可由未离散化的外部输入计算。先取该输入已证明的小区间，再投影实际控制量。
    fn project_loop_input_domain(&self, target: Sym) -> FiniteDomain {
        let Some(prefix) = PathConditions::new(self) else { return FiniteDomain::Unknown };
        let mut pending = vec![target];
        let mut seen = HashSet::new();
        while let Some(source) = pending.pop() {
            if stopping() {
                break;
            }
            if !seen.insert(source) {
                continue;
            }
            if let Some(definition) = prefix.definition(source) {
                let mut dependencies: Vec<_> = definition.variables().into_iter().collect();
                dependencies.sort_by_key(|sym| sym.as_u32());
                pending.extend(dependencies);
                continue;
            }
            let Some(candidates) = self.loop_input_bound(&prefix, source) else { continue };
            let domain = self.project_finite_values(&prefix, target, source, candidates);
            if !matches!(domain, FiniteDomain::Unknown) {
                return domain;
            }
        }
        FiniteDomain::Unknown
    }

    #[cfg(test)]
    pub(crate) fn test_domain_projections() -> usize {
        DOMAIN_PROJECTIONS.get()
    }

    #[cfg(test)]
    pub(crate) fn test_split_recomputations() -> usize {
        SPLIT_RECOMPUTATIONS.get()
    }

    fn projected_finite_domain(&self, prefix: &PathConditions<'_, B>, sym: Sym) -> FiniteDomain {
        #[cfg(test)]
        if self.region_queries_deferred()
            && self.transaction_conditions.last().is_some_and(|guard| {
                // 嵌套片段把当前拆分条件接到祖先守卫之后。
                let tail = if let Exp::And(_, tail) = guard { tail.as_ref() } else { guard };
                matches!(tail, Exp::Eq(a, b) | Exp::Neq(a, b) if **a == Exp::Var(sym) && constant(b).is_some())
            })
        {
            SPLIT_RECOMPUTATIONS.set(SPLIT_RECOMPUTATIONS.get() + 1);
        }
        let mut pending = vec![sym];
        let mut seen = HashSet::new();
        let mut best = FiniteDomain::Unknown;
        while let Some(subject) = pending.pop() {
            if stopping() {
                return FiniteDomain::Unknown;
            }
            if !seen.insert(subject) {
                continue;
            }
            let source = Exp::Var(subject);
            if let Some(definition) = prefix.definition(subject) {
                let mut dependencies: Vec<_> = definition.variables().into_iter().collect();
                dependencies.sort_by_key(|dep| dep.as_u32());
                pending.extend(dependencies);
            }
            let Some(candidates) = prefix.bounds(&source) else { continue };
            match self.project_finite_values(prefix, sym, subject, candidates) {
                known @ FiniteDomain::Known(_) => return known,
                bounded @ FiniteDomain::Bounded(_) if matches!(best, FiniteDomain::Unknown) => best = bounded,
                FiniteDomain::Bounded(mut values) => {
                    let FiniteDomain::Bounded(previous) = &mut best else { unreachable!() };
                    if values.len() < previous.len() {
                        std::mem::swap(previous, &mut values);
                    }
                    if self.region_queries_deferred() {
                        // 各锚点都覆盖全部可行值。取交集保证一个锚点缩短后，
                        // 不会因它取代了原先较短的上界而重新引入另一锚点已排除的值。
                        previous.retain(|value| values.contains(value));
                    }
                }
                FiniteDomain::Unknown => (),
            }
        }
        best
    }

    /// 原生化简可能把锚点改写到不再是目标的子表达式。沿原定义逐层代入已知值。
    fn project_finite_definition_with_dependencies(
        &self,
        sym: Sym,
        prefix: &PathConditions<'_, B>,
        projected: &mut HashMap<Sym, Option<Exp<Sym>>>,
        dependencies: Option<&ahash::AHashSet<Sym>>,
    ) -> Option<Exp<Sym>> {
        if stopping() {
            return None;
        }
        if let Some(value) = projected.get(&sym) {
            return value.clone();
        }
        enum Step<'a> {
            Visit(Sym),
            Project(Sym, &'a Exp<Sym>, &'a [Sym]),
        }
        let mut pending = vec![Step::Visit(sym)];
        let mut visiting = ahash::AHashSet::new();
        let mut updates = HashMap::new();
        let mut residuals = ahash::AHashSet::new();
        let mut cache_entries = Vec::new();
        while let Some(step) = pending.pop() {
            if stopping() {
                return None;
            }
            match step {
                Step::Visit(current) => {
                    if projected.contains_key(&current) || visiting.contains(&current) {
                        continue;
                    }
                    if !updates.contains_key(&current) {
                        let (_, definitions) = ground::eval_candidate(
                            ground::CandidateNode::Symbol(current),
                            |input| updates.get(&input).or_else(|| projected.get(&input)),
                            |input| {
                                let definition = prefix.definition(input)?;
                                if dependencies.is_some_and(|affected| !affected.contains(&input))
                                    && !matches!(definition, Exp::Bool(_) | Exp::Bits(_) | Exp::Bits64(_))
                                {
                                    return None;
                                }
                                #[cfg(test)]
                                PROJECT_DEFINITION_VISITS.set(PROJECT_DEFINITION_VISITS.get() + 1);
                                Some(definition)
                            },
                        );
                        for (input, value) in definitions {
                            if value.is_none() {
                                residuals.insert(input);
                            }
                            updates.insert(input, value);
                        }
                        updates.entry(current).or_insert(None);
                    }
                    if !residuals.remove(&current) {
                        continue;
                    }
                    let definition = prefix.definition(current).expect("符号残余必须引用定义");
                    let inputs = prefix.definition_inputs(current).expect("定义必须已登记直接输入");
                    visiting.insert(current);
                    pending.push(Step::Project(current, definition, inputs));
                    pending.extend(inputs.iter().rev().copied().map(Step::Visit));
                }
                Step::Project(current, definition, inputs) => {
                    let assigned = |input| updates.get(input).or_else(|| projected.get(input)).unwrap().as_ref();
                    if inputs.iter().any(|input| assigned(input).is_some()) {
                        #[cfg(test)]
                        PROJECT_DEFINITION_REBUILDS.set(PROJECT_DEFINITION_REBUILDS.get() + 1);
                        let expression = definition
                            .map_var(&mut |input| {
                                Ok::<_, std::convert::Infallible>(assigned(input).cloned().unwrap_or(Exp::Var(*input)))
                            })
                            .unwrap();
                        let cacheable = self.ctx.has_unbounded_rewriting() && self.replay_mode == ReplayMode::None;
                        if cacheable {
                            let cache = prefix.index.definitions.borrow();
                            if let Some((_, value)) = cache
                                .get(&current)
                                .and_then(|entries| entries.iter().rev().find(|(expr, _)| expr == &expression))
                            {
                                updates.insert(current, value.clone());
                                visiting.remove(&current);
                                continue;
                            }
                        }
                        #[cfg(test)]
                        PROJECT_DEFINITION_TRANSLATIONS.set(PROJECT_DEFINITION_TRANSLATIONS.get() + 1);
                        let mut ast = self.translate_exp(&expression);
                        let z3 = self.ctx.z3_ctx;
                        let sort = unsafe { Z3_get_sort_kind(z3, Z3_get_sort(z3, ast.z3_ast)) };
                        let value = match sort {
                            SortKind::Bool => ast.structural_bool().map(Exp::Bool),
                            SortKind::BV => ast.finite_bits(),
                            _ => None,
                        };
                        if stopping() {
                            return None;
                        }
                        // 自由常量已证为非具体值。其他符号残余仍可能受原生引用数影响。
                        let free = || unsafe {
                            rewrite::application(z3, ast.z3_ast).is_some_and(|(app, kind)| {
                                Z3_get_app_num_args(z3, app) == 0 && kind == decl_kind::UNINTERPRETED
                            })
                        };
                        if cacheable && (value.is_some() || free()) {
                            cache_entries.push((current, expression, value.clone()));
                        }
                        updates.insert(current, value);
                    }
                    visiting.remove(&current);
                }
            }
        }
        if stopping() {
            return None;
        }
        for input in residuals {
            updates.remove(&input);
        }
        if !cache_entries.is_empty() {
            let mut cache = prefix.index.definitions.borrow_mut();
            for (current, expression, value) in cache_entries {
                cache.entry(current).or_default().push((expression, value));
            }
        }
        projected.extend(updates);
        projected[&sym].clone()
    }

    #[cfg(test)]
    fn project_finite_definition(
        &self,
        sym: Sym,
        prefix: &PathConditions<'_, B>,
        projected: &mut HashMap<Sym, Option<Exp<Sym>>>,
    ) -> Option<Exp<Sym>> {
        self.project_finite_definition_with_dependencies(sym, prefix, projected, None)
    }

    /// 只把本候选已求出的值代回活动比较。两个操作数可能经过单独的位宽转换。
    fn project_order_guard(
        &self,
        guard: &Exp<Sym>,
        prefix: &PathConditions<'_, B>,
        projected: &mut HashMap<Sym, Option<Exp<Sym>>>,
        dependencies: Option<&ahash::AHashSet<Sym>>,
    ) -> Option<bool> {
        use Exp::*;
        let mut atom = resolve(guard, prefix);
        let mut negated = false;
        while let Not(inner) = atom {
            negated = !negated;
            atom = resolve(inner, prefix);
        }
        if !matches!(
            atom,
            Bvsgt(..) | Bvsge(..) | Bvslt(..) | Bvsle(..) | Bvugt(..) | Bvuge(..) | Bvult(..) | Bvule(..)
        ) {
            return None;
        }
        self.project_guard(atom, projected, |sym| {
            if dependencies.is_some_and(|affected| !affected.contains(&sym)) {
                return None;
            }
            let definition = prefix.definition(sym)?;
            let mut operand = definition;
            // 顺序比较只沿别名与位宽转换读取候选中已求值的操作数。
            while let SignExtend(_, inner) | ZeroExtend(_, inner) | Extract(_, _, inner) = operand {
                operand = inner;
            }
            if !matches!(operand, Var(_)) {
                return None;
            }
            #[cfg(test)]
            PROJECT_DEFINITION_VISITS.set(PROJECT_DEFINITION_VISITS.get() + 1);
            Some(definition)
        })
        .map(|truth| truth != negated)
    }

    fn project_guard<'a>(
        &self,
        guard: &Exp<Sym>,
        projected: &mut HashMap<Sym, Option<Exp<Sym>>>,
        mut definition: impl FnMut(Sym) -> Option<&'a Exp<Sym>>,
    ) -> Option<bool> {
        let (value, definitions) = ground::eval_candidate(
            ground::CandidateNode::Expression(guard),
            |sym| projected.get(&sym).filter(|value| value.is_some()),
            |sym| -> Option<&Exp<Sym>> { definition(sym) },
        );
        // 未知定义仍需由符号残余路径求值。这里只复用已经确定的值。
        projected.extend(definitions.into_iter().filter(|(_, value)| value.is_some()));
        match value {
            Some(Exp::Bool(truth)) => Some(truth),
            None => None,
            _ => panic!("活动守卫必须为布尔式"),
        }
    }

    fn projected_guards_exclude(
        &self,
        prefix: &PathConditions<'_, B>,
        projected: &mut HashMap<Sym, Option<Exp<Sym>>>,
        order_dependencies: Option<&ahash::AHashSet<Sym>>,
    ) -> bool {
        self.transaction_conditions.iter().rev().any(|guard| {
            if stopping() {
                return true;
            }
            #[cfg(test)]
            PROJECT_GUARD_VISITS.set(PROJECT_GUARD_VISITS.get() + 1);
            // 候选投影可读取缩写的来源，原生翻译仍使用独立常量。
            let guard = match guard {
                Exp::Var(sym) => prefix.guard_abbreviation(*sym).unwrap_or(guard),
                _ => guard,
            };
            let truth = order_dependencies
                .and_then(|affected| self.project_order_guard(guard, prefix, projected, Some(affected)))
                .or_else(|| {
                    if stopping() {
                        return None;
                    }
                    self.project_guard(guard, projected, |sym| {
                        prefix.definition(sym).or_else(|| prefix.guard_abbreviation(sym))
                    })
                });
            if let Some(truth) = truth {
                return !truth;
            }
            if stopping() {
                return true;
            }
            let mut inputs = Vec::new();
            append_direct_inputs(guard, &mut inputs);
            for sym in inputs {
                self.project_finite_definition_with_dependencies(sym, prefix, projected, None);
                if stopping() {
                    return true;
                }
            }
            let substituted = guard
                .map_var(&mut |sym| {
                    Ok::<_, std::convert::Infallible>(
                        projected.get(sym).and_then(Option::as_ref).cloned().unwrap_or(Exp::Var(*sym)),
                    )
                })
                .unwrap();
            self.translate_exp(&substituted).structural_bool() == Some(false)
        })
    }

    fn translate_projection_assertion(&self, exp: &Exp<Sym>) -> Ast<'ctx> {
        #[cfg(test)]
        PROJECT_TRANSLATIONS.set(PROJECT_TRANSLATIONS.get() + 1);
        self.translate_exp(exp)
    }

    fn project_finite_values(
        &self,
        prefix: &PathConditions<'_, B>,
        target: Sym,
        source: Sym,
        candidates: Vec<Exp<Sym>>,
    ) -> FiniteDomain {
        // 对派生锚点代入时保留原等式，防止把它错误地当成独立自由变量。
        let source_var = Exp::Var(source);
        let free = matches!(resolve(&source_var, prefix), Exp::Var(_));
        let anchor = self.translate_exp(&source_var);
        let target_ast = self.translate_exp(&Exp::Var(target));
        if candidates.is_empty() {
            return FiniteDomain::Known(Vec::new());
        }
        // 已化简的锚点可能等于第一个候选。选第一个非恒等代入来判依赖，
        // 全部相等时只复用本次的公共结果，不向依赖缓存登记“无关”。
        let probe = candidates.iter().map(|c| self.translate_exp(c)).find(|c| c.z3_ast != anchor.z3_ast);
        let mut bool_atoms = Vec::new();
        let mut bool_literals = HashMap::new();
        for sym in prefix.bool_symbols() {
            let atom = self.constant_binding(sym).unwrap().ast();
            let negative = Ast::mk_not(&atom);
            bool_literals.insert(atom.z3_ast, (sym, true));
            bool_literals.insert(negative.z3_ast, (sym, false));
            bool_atoms.push(negative);
        }
        let mut cache = prefix.index.projection.borrow_mut();
        if prefix.translate_projection_suffix(self, &mut cache).is_none() {
            return FiniteDomain::Unknown;
        }
        let ProjectionCache {
            assertions,
            visible_assertions,
            guards,
            ordinary,
            active,
            projected: assertion_results,
            ..
        } = &mut *cache;
        let asts = &prefix.index.asts;
        let ordinary = &mut ordinary.anchors.get_or_insert(&prefix.index.ordinary_asts, &anchor, false).projection;
        let active = &mut active.anchors.get_or_insert(asts, &anchor, true).projection;
        let mut common = ProjectionLiterals::new();
        let empty = HashMap::new();
        let mut dependent = Vec::new();
        let mut independent_residual = false;
        for (key, is_guard) in visible_assertions
            .iter()
            .rev()
            .map(|&index| (assertions[index].unwrap(), false))
            .chain(guards.iter().map(|key| (key.expect("完整投影必须已翻译全部守卫"), true)))
        {
            let facts = if is_guard { &mut *active } else { &mut *ordinary };
            if stopping() {
                return FiniteDomain::Unknown;
            }
            if let Some(probe) = &probe {
                let Some(related) = facts.contains_anchor(key, &anchor, probe) else {
                    return FiniteDomain::Unknown;
                };
                if related {
                    dependent.push((key, is_guard));
                    continue;
                }
            }
            let (truth, residual) = prefix.index.rewrites.for_assertion(is_guard).simplified(asts.get(key));
            let residual = &residual.z3_ast;
            match truth {
                Some(false) => return FiniteDomain::Known(Vec::new()),
                Some(true) => (),
                None if common.record(bool_literals.get(residual).copied(), &empty) => {
                    independent_residual |= !is_guard && !bool_literals.contains_key(residual);
                }
                None => return FiniteDomain::Known(Vec::new()),
            }
        }

        let independent_choices = if !common.only_literals && prefix.definition(source).is_none() {
            prefix.independent_choices()
        } else {
            None
        };
        if independent_choices.as_ref().is_some_and(|domains| domains.values().any(Vec::is_empty)) {
            return FiniteDomain::Known(Vec::new());
        }
        let mut pruned_by_guard = false;
        let mut admissible = Vec::new();
        let mut exact = true;
        let mut definition_dependencies = None;
        let mut related_assertions = None;
        'candidate: for candidate in candidates {
            if stopping() {
                return FiniteDomain::Unknown;
            }
            let independent_witness = independent_choices
                .as_ref()
                .is_some_and(|domains| domains.get(&source).is_none_or(|choices| choices.contains(&candidate)));
            let value = self.translate_exp(&candidate);
            let binding = (!free).then(|| Ast::mk_eq(&anchor, &value));
            let mut rebuilt = HashMap::new();
            let path_facts = dependent.iter().map(|&(key, is_guard)| {
                let facts = if is_guard { &mut *active } else { &mut *ordinary };
                prefix.index.rewrites.for_assertion(is_guard).single(anchor.z3_ast, value.z3_ast, key, || {
                    facts.project_assertion(asts, key, &anchor, &value, &mut rebuilt, ProjectionPurpose::Exact)
                })
            });
            let mut literals = ProjectionLiterals::new();
            let mut can_reuse_witness = self.has_stashed_model();
            for fact in path_facts.chain(binding.into_iter().map(|mut eq| {
                Some(ProjectedFact {
                    truth: eq.structural_bool(),
                    literal: bool_literals.get_key_value(&eq.z3_ast).map(|(&key, _)| key),
                    unchanged: false,
                })
            })) {
                let Some(fact) = fact else { return FiniteDomain::Unknown };
                match fact.truth {
                    Some(false) => continue 'candidate,
                    Some(true) => (),
                    None => {
                        can_reuse_witness &= fact.unchanged;
                        let literal = fact.literal.and_then(|key| bool_literals.get(&key)).copied();
                        if !literals.record(literal, &common.values) {
                            continue 'candidate;
                        }
                    }
                }
            }
            let Some(mut target_value) = target_ast.substitute(&anchor, &value) else { return FiniteDomain::Unknown };
            let value = match target_value.finite_bits() {
                Some(value) => value,
                None if !free => {
                    let mut projected = HashMap::from([(source, Some(candidate))]);
                    let Some(definition_dependencies) =
                        definition_dependencies.get_or_insert_with(|| prefix.affected_definitions([source]))
                    else {
                        return FiniteDomain::Unknown;
                    };
                    let Some(value) = self.project_finite_definition_with_dependencies(
                        target,
                        prefix,
                        &mut projected,
                        Some(definition_dependencies),
                    ) else {
                        return FiniteDomain::Unknown;
                    };
                    if stopping() {
                        return FiniteDomain::Unknown;
                    }
                    if self.region_queries_deferred() {
                        let excluded =
                            self.projected_guards_exclude(prefix, &mut projected, Some(definition_dependencies));
                        if stopping() {
                            return FiniteDomain::Unknown;
                        }
                        if excluded {
                            pruned_by_guard = true;
                            continue 'candidate;
                        }
                    }
                    // 重试的排除式可能引用遭化简的目标。先在原表达式中代入，再判是否必假。
                    let related_assertions = related_assertions.get_or_insert_with(|| {
                        prefix
                            .assertions()
                            .enumerate()
                            .filter_map(|(i, assertion)| {
                                let index = prefix.ordinary_assertion_count().checked_sub(i + 1);
                                let mut inputs: Vec<_> = assertion
                                    .variables()
                                    .into_iter()
                                    .filter(|sym| definition_dependencies.contains(sym))
                                    .collect();
                                inputs.sort_unstable_by_key(|sym| sym.as_u32());
                                (!inputs.is_empty()).then_some((index, assertion, inputs))
                            })
                            .collect::<Vec<_>>()
                    });
                    for (index, assertion, inputs) in related_assertions.iter() {
                        // 同锚点的兄弟定义可以随它变化，但本候选只给目标和活动守卫的依赖赋值。
                        if !inputs.iter().any(|sym| matches!(projected.get(sym), Some(Some(_)))) {
                            continue;
                        }
                        #[cfg(test)]
                        PROJECT_ASSERTION_VISITS.set(PROJECT_ASSERTION_VISITS.get() + 1);
                        // 普通断言的位置随前缀截断。只按本式实际替换的符号和值复用，
                        // 活动守卫和原始重放仍用当前表达式重新判定。
                        let cache_index = index
                            .filter(|_| self.ctx.has_unbounded_rewriting() && self.replay_mode == ReplayMode::None);
                        let assignments = cache_index.map(|_| {
                            inputs
                                .iter()
                                .filter_map(|sym| {
                                    projected.get(sym).and_then(Option::as_ref).map(|v| (*sym, v.clone()))
                                })
                                .collect::<Vec<_>>()
                        });
                        if let (Some(index), Some(assigned)) = (cache_index, assignments.as_ref()) {
                            if let Some(entry) = assertion_results.get(index).and_then(|entries| {
                                entries.iter().rev().find(|entry| {
                                    entry.saw_floating_point == self.floating_point_seen.get()
                                        && entry.assignments == *assigned
                                })
                            }) {
                                if entry.excluded {
                                    continue 'candidate;
                                }
                                continue;
                            }
                        }
                        #[cfg(test)]
                        PROJECT_ASSERTION_TRANSLATIONS.set(PROJECT_ASSERTION_TRANSLATIONS.get() + 1);
                        let substituted = assertion
                            .map_var(&mut |sym| {
                                Ok::<_, std::convert::Infallible>(match projected.get(sym) {
                                    Some(Some(value)) => value.clone(),
                                    _ => Exp::Var(*sym),
                                })
                            })
                            .unwrap();
                        let excluded = self.translate_exp(&substituted).structural_bool() == Some(false);
                        if let (Some(index), Some(assignments)) = (cache_index, assignments) {
                            if self.ctx.has_unbounded_rewriting() && !stopping() {
                                assertion_results.insert(
                                    index,
                                    prefix_index::ProjectedAssertion {
                                        assignments,
                                        saw_floating_point: self.floating_point_seen.get(),
                                        excluded,
                                    },
                                );
                            }
                        }
                        if excluded {
                            continue 'candidate;
                        }
                    }
                    value
                }
                None => return FiniteDomain::Unknown,
            };
            exact &= (common.only_literals && literals.only_literals) || can_reuse_witness || independent_witness;
            if !admissible.contains(&value) {
                admissible.push(value);
            }
        }
        if pruned_by_guard && !exact && !independent_residual {
            // 守卫判假只能排除候选。其余候选均有结构见证，才可把上界升级为精确域。
            drop(cache);
            let mut witnessed = Vec::new();
            self.combined_values(prefix, &Exp::Var(target), |mut value, certified| {
                if certified {
                    let Some(value) = required_constant(value.finite_bits(), "有限域表达式必须为位向量常量")
                    else {
                        return false;
                    };
                    if admissible.contains(&value) && !witnessed.contains(&value) {
                        witnessed.push(value);
                    }
                }
                witnessed.len() < admissible.len()
            });
            exact = witnessed.len() == admissible.len();
        }
        if exact {
            FiniteDomain::Known(admissible)
        } else {
            FiniteDomain::Bounded(admissible)
        }
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static BOOL_PROOF_CALLS: Cell<usize> = const { Cell::new(0) };
    static PREFIX_EVENT_VISITS: Cell<usize> = const { Cell::new(0) };
    static PROJECT_TRANSLATIONS: Cell<usize> = const { Cell::new(0) };
    static PROJECT_DEFINITION_REBUILDS: Cell<usize> = const { Cell::new(0) };
    static PROJECT_DEFINITION_TRANSLATIONS: Cell<usize> = const { Cell::new(0) };
    static PROJECT_GUARD_VISITS: Cell<usize> = const { Cell::new(0) };
    static PROJECT_DEFINITION_VISITS: Cell<usize> = const { Cell::new(0) };
    static PROJECT_ASSERTION_TRANSLATIONS: Cell<usize> = const { Cell::new(0) };
    static PROJECT_ASSERTION_VISITS: Cell<usize> = const { Cell::new(0) };
    pub(super) static PROJECT_SUBSTITUTIONS: Cell<usize> = const { Cell::new(0) };
    pub(super) static STRUCTURAL_BOOLS: Cell<usize> = const { Cell::new(0) };
    static BOUND_NODE_VISITS: Cell<usize> = const { Cell::new(0) };
    static SPLIT_RECOMPUTATIONS: Cell<usize> = const { Cell::new(0) };
    static DOMAIN_PROJECTIONS: Cell<usize> = const { Cell::new(0) };
    static NARROW_CALLS: Cell<usize> = const { Cell::new(0) };
    static SUBGRAPH_SUBSTITUTIONS: Cell<usize> = const { Cell::new(0) };
    static SUBGRAPH_REBUILDS: Cell<usize> = const { Cell::new(0) };
    static AFTER_NARROW: Cell<usize> = const { Cell::new(0) };
    static BOUND_VALUE_VISITS: Cell<usize> = const { Cell::new(0) };
    static BOUND_SEARCHES: Cell<usize> = const { Cell::new(0) };
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod branch_tests;

#[cfg(test)]
mod arithmetic_tests;

#[cfg(test)]
mod ground_tests;

#[cfg(test)]
mod incremental_rewrite_tests;
