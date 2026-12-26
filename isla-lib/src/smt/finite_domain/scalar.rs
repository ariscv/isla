//! 具体整数消费者共用的结构证明和随臂事实。所有域都是当前前缀下的结论。
use super::*;
use std::borrow::Cow;

// 前缀索引沿用这一入口。标量解析始终启用。
pub(super) const fn enabled() -> bool {
    true
}

enum PriorFact {
    Constant(Sym, Option<Exp<Sym>>),
    Range(Sym, Option<RangeInclusive<i128>>),
    Exclusion(Sym),
}

#[derive(Default)]
struct Facts {
    marks: Vec<usize>,
    undo: Vec<PriorFact>,
    constants: HashMap<Sym, Exp<Sym>>,
    ranges: HashMap<Sym, RangeInclusive<i128>>,
    exclusions: HashMap<Sym, Vec<Exp<Sym>>>,
}

pub(super) fn signed(value: &Exp<Sym>) -> Option<i128> {
    match value {
        Exp::Bits64(bits) => Some(bits.signed()),
        Exp::Bits(bits) => crate::primop::i128_from_model_bits(bits),
        _ => None,
    }
}

#[cfg(test)]
thread_local! { pub(super) static PREDICATE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }

impl Facts {
    fn heap_bytes(&self) -> usize {
        use crate::executor::stats::memory_stats::{exp_heap_bytes, map_bytes};
        use std::mem::size_of;
        self.marks.capacity() * size_of::<usize>()
            + self.undo.capacity() * size_of::<PriorFact>()
            + self
                .undo
                .iter()
                .filter_map(|prior| match prior {
                    PriorFact::Constant(_, Some(value)) => Some(exp_heap_bytes(value)),
                    _ => None,
                })
                .sum::<usize>()
            + map_bytes::<Sym, Exp<Sym>>(self.constants.capacity())
            + self.constants.values().map(exp_heap_bytes).sum::<usize>()
            + map_bytes::<Sym, RangeInclusive<i128>>(self.ranges.capacity())
            + map_bytes::<Sym, Vec<Exp<Sym>>>(self.exclusions.capacity())
            + self
                .exclusions
                .values()
                .map(|values| {
                    values.capacity() * size_of::<Exp<Sym>>() + values.iter().map(exp_heap_bytes).sum::<usize>()
                })
                .sum::<usize>()
    }

    fn constant(&mut self, sym: Sym, value: Exp<Sym>) {
        self.undo.push(PriorFact::Constant(sym, self.constants.insert(sym, value)));
    }

    fn intersect(&mut self, sym: Sym, lo: i128, hi: i128) {
        let range = self.ranges.get(&sym).map_or(lo..=hi, |r| lo.max(*r.start())..=hi.min(*r.end()));
        self.undo.push(PriorFact::Range(sym, self.ranges.insert(sym, range)));
    }

    fn truncate(&mut self, depth: usize) {
        if let Some(&start) = self.marks.get(depth) {
            self.marks.truncate(depth);
            for prior in self.undo.drain(start..).rev() {
                match prior {
                    PriorFact::Constant(sym, Some(v)) => {
                        self.constants.insert(sym, v);
                    }
                    PriorFact::Constant(sym, None) => {
                        self.constants.remove(&sym);
                    }
                    PriorFact::Range(sym, Some(r)) => {
                        self.ranges.insert(sym, r);
                    }
                    PriorFact::Range(sym, None) => {
                        self.ranges.remove(&sym);
                    }
                    PriorFact::Exclusion(sym) => {
                        let values = self.exclusions.get_mut(&sym).unwrap();
                        values.pop().unwrap();
                        if values.is_empty() {
                            self.exclusions.remove(&sym);
                        }
                    }
                }
            }
        }
    }

    fn record<B: BV>(&mut self, predicate: &Exp<Sym>, prefix: &PathConditions<'_, B>, solver: &Solver<B>) {
        #[cfg(test)]
        PREDICATE_VISITS.set(PREDICATE_VISITS.get() + 1);
        self.marks.push(self.undo.len());
        use Exp::*;
        let mut pending = vec![(predicate, true)];
        let mut seen = HashSet::new();
        while let Some((exp, truth)) = pending.pop() {
            match exp {
                Var(sym) => {
                    if seen.insert((*sym, truth)) {
                        self.constant(*sym, Bool(truth));
                        pending.extend(
                            prefix.definition(*sym).or_else(|| prefix.guard_abbreviation(*sym)).map(|exp| (exp, truth)),
                        );
                    }
                }
                Not(inner) => pending.push((inner, !truth)),
                And(a, b) if truth => pending.extend([(a.as_ref(), truth), (b.as_ref(), truth)]),
                Or(a, b) if !truth => pending.extend([(a.as_ref(), truth), (b.as_ref(), truth)]),
                Eq(a, b) | Neq(a, b) => {
                    let equal = matches!(exp, Eq(..)) == truth;
                    for (symbol, value) in [(a, b), (b, a)] {
                        if let Var(sym) = **symbol {
                            let value = resolve(value, prefix);
                            if let Bool(value) = value {
                                if equal {
                                    pending.push((symbol, *value));
                                }
                            } else if let Some(v) = constant(value) {
                                if equal {
                                    self.constant(sym, v);
                                    continue;
                                }
                                let width = match &v {
                                    Bits64(bits) => bits.len(),
                                    Bits(bits) => u32::try_from(bits.len()).unwrap(),
                                    _ => unreachable!(),
                                };
                                if solver.length(sym) == Some(width) {
                                    let values = self.exclusions.entry(sym).or_default();
                                    // 只有首次插入才登记撤销，内层重复项不能撤回外层事实。
                                    if !values.contains(&v) {
                                        values.push(v);
                                        self.undo.push(PriorFact::Exclusion(sym));
                                    }
                                }
                            }
                        }
                    }
                }
                Bvsle(a, b) | Bvslt(a, b) | Bvsge(a, b) | Bvsgt(a, b) => {
                    let (lo, hi) = if matches!(exp, Bvsle(..) | Bvslt(..)) { (a, b) } else { (b, a) };
                    let (lo, hi) = if truth { (lo, hi) } else { (hi, lo) };
                    let strict = matches!(exp, Bvslt(..) | Bvsgt(..)) == truth;
                    if let (Var(sym), Some(v)) = (&**lo, signed(resolve(hi, prefix))) {
                        if let Some(v) = v.checked_sub(i128::from(strict)) {
                            self.intersect(*sym, i128::MIN, v);
                        }
                    }
                    if let (Some(v), Var(sym)) = (signed(resolve(lo, prefix)), &**hi) {
                        if let Some(v) = v.checked_add(i128::from(strict)) {
                            self.intersect(*sym, v, i128::MAX);
                        }
                    }
                }
                _ => (),
            }
        }
    }
}

#[derive(Default)]
pub(super) struct ArmFacts {
    ordinary: Facts,
    guards: Facts,
    derived: HashMap<Sym, Option<Exp<Sym>>>,
    guard_truths: HashMap<Sym, Option<bool>>,
}

impl ArmFacts {
    pub(super) fn heap_bytes(&self) -> usize {
        use crate::executor::stats::memory_stats::{exp_heap_bytes, map_bytes};
        self.ordinary.heap_bytes()
            + self.guards.heap_bytes()
            + map_bytes::<Sym, Option<bool>>(self.guard_truths.capacity())
            + map_bytes::<Sym, Option<Exp<Sym>>>(self.derived.capacity())
            + self.derived.values().flatten().map(exp_heap_bytes).sum::<usize>()
    }

    pub(super) fn signed_range(&self, sym: Sym) -> RangeInclusive<i128> {
        let mut min = i128::MIN;
        let mut max = i128::MAX;
        for range in [self.ordinary.ranges.get(&sym), self.guards.ranges.get(&sym)].into_iter().flatten() {
            min = min.max(*range.start());
            max = max.min(*range.end());
        }
        min..=max
    }

    fn retain_in_scope(&self, sym: Sym, range: &RangeInclusive<i128>, values: &mut Vec<Exp<Sym>>) {
        let ordinary = self.ordinary.exclusions.get(&sym);
        let guards = self.guards.exclusions.get(&sym);
        values.retain(|v| {
            signed(v).is_none_or(|v| range.contains(&v))
                && !ordinary.is_some_and(|excluded| excluded.contains(v))
                && !guards.is_some_and(|excluded| excluded.contains(v))
        });
    }

    pub(super) fn truncate_guards(&mut self, depth: usize) {
        self.guards.truncate(depth);
        self.derived.clear();
        self.guard_truths.clear();
    }

    pub(super) fn truncate_assertions(&mut self, depth: usize) {
        self.ordinary.truncate(depth);
        self.derived.clear();
    }

    pub(super) fn choice<B: BV>(
        &mut self,
        exp: &Exp<Sym>,
        solver: &Solver<'_, B>,
        prefix: &PathConditions<'_, B>,
    ) -> Option<bool> {
        self.update(solver, prefix);
        let mut result = self.evaluate(exp, solver);
        while let Err(Some(sym)) = result {
            self.value(sym, solver, prefix);
            result = self.evaluate(exp, solver);
        }
        match result {
            Ok(Exp::Bool(truth)) => Some(truth),
            _ => None,
        }
    }

    pub(super) fn update_guards<B: BV>(&mut self, solver: &Solver<'_, B>, prefix: &PathConditions<'_, B>) {
        for guard in &solver.transaction_conditions[self.guards.marks.len()..] {
            self.guards.record(guard, prefix, solver);
            self.derived.clear();
            self.guard_truths.clear();
        }
    }

    /// 只有仍在作用域内的布尔前提可以化简普通断言的守卫。
    /// 前提本身仍参加枚举和认证，产生的条件残余不写回原路径。
    pub(super) fn guarded_assertion<'a, B: BV>(
        &mut self,
        assertion: &'a Exp<Sym>,
        prefix: &PathConditions<'_, B>,
    ) -> Cow<'a, Exp<Sym>> {
        use Exp::*;
        let mut tail = assertion;
        let mut antecedents = Vec::new();
        let mut changed = false;
        while let Or(left, next) = tail {
            let Not(guard) = left.as_ref() else { break };
            let remainder = self.guard_remainder(guard, prefix);
            match remainder.as_ref() {
                Bool(false) => return Cow::Owned(Bool(true)),
                Bool(true) => changed = true,
                _ => {
                    changed |= matches!(remainder, Cow::Owned(_));
                    antecedents.push(remainder);
                }
            }
            tail = next;
        }
        if !changed {
            return Cow::Borrowed(assertion);
        }
        antecedents.into_iter().rev().fold(Cow::Borrowed(tail), |body, guard| {
            Cow::Owned(Or(Box::new(Not(Box::new(guard.into_owned()))), Box::new(body.into_owned())))
        })
    }

    pub(super) fn excludes_guarded_assertion<B: BV>(
        &mut self,
        mut assertion: &Exp<Sym>,
        prefix: &PathConditions<'_, B>,
    ) -> bool {
        while let Exp::Or(left, next) = assertion {
            let Exp::Not(guard) = left.as_ref() else { break };
            if self.guard_truth(guard, prefix) == Some(false) {
                return true;
            }
            assertion = next;
        }
        false
    }

    fn guard_truth<B: BV>(&mut self, guard: &Exp<Sym>, prefix: &PathConditions<'_, B>) -> Option<bool> {
        use Exp::*;
        enum Step<'a> {
            Visit(&'a Exp<Sym>),
            Cache(Sym),
            Negate,
            Right(bool, &'a Exp<Sym>),
            Combine(bool, Option<bool>),
        }
        let mut pending = vec![Step::Visit(guard)];
        let mut result = None;
        while let Some(step) = pending.pop() {
            result = match step {
                Step::Cache(sym) => {
                    self.guard_truths.insert(sym, result);
                    result
                }
                Step::Negate => result.map(|value: bool| !value),
                Step::Right(decisive, right) => {
                    if result != Some(decisive) {
                        pending.push(Step::Combine(decisive, result));
                        pending.push(Step::Visit(right));
                    }
                    continue;
                }
                Step::Combine(decisive, left) => {
                    if result == Some(decisive) || left == result {
                        result
                    } else {
                        None
                    }
                }
                Step::Visit(exp) => match exp {
                    Bool(value) => Some(*value),
                    Var(sym) => {
                        if let Some(Bool(truth)) = self.guards.constants.get(sym) {
                            Some(*truth)
                        } else if let Some(&truth) = self.guard_truths.get(sym) {
                            truth
                        } else {
                            pending.push(Step::Cache(*sym));
                            if let Some(def) = prefix.definition(*sym).or_else(|| prefix.guard_abbreviation(*sym)) {
                                pending.push(Step::Visit(def));
                            }
                            None
                        }
                    }
                    Eq(left, right) | Neq(left, right) => {
                        let bits = |exp: &Exp<Sym>| {
                            if let Var(sym) = exp {
                                if let Some(value) = self.guards.constants.get(sym) {
                                    return constant(value);
                                }
                            }
                            constant(resolve(exp, prefix))
                        };
                        bits(left).zip(bits(right)).map(|(a, b)| (a == b) == matches!(exp, Eq(..)))
                    }
                    Not(inner) => {
                        pending.extend([Step::Negate, Step::Visit(inner)]);
                        continue;
                    }
                    And(left, right) | Or(left, right) => {
                        pending.extend([Step::Right(matches!(exp, Or(..)), right), Step::Visit(left)]);
                        continue;
                    }
                    _ => None,
                },
            };
        }
        result
    }

    fn guard_remainder<'a, B: BV>(&mut self, guard: &'a Exp<Sym>, prefix: &PathConditions<'_, B>) -> Cow<'a, Exp<Sym>> {
        use Exp::*;
        enum Step<'a> {
            Visit(&'a Exp<Sym>),
            Negate(&'a Exp<Sym>),
            Right(&'a Exp<Sym>, &'a Exp<Sym>),
            Combine(&'a Exp<Sym>, Cow<'a, Exp<Sym>>),
        }
        let mut pending = vec![Step::Visit(guard)];
        let mut result = Cow::Borrowed(guard);
        while let Some(step) = pending.pop() {
            result = match step {
                Step::Visit(exp) => match exp {
                    Not(inner) => {
                        pending.extend([Step::Negate(exp), Step::Visit(inner)]);
                        continue;
                    }
                    And(left, right) => {
                        pending.extend([Step::Right(exp, right), Step::Visit(left)]);
                        continue;
                    }
                    _ => self.guard_truth(exp, prefix).map_or(Cow::Borrowed(exp), |truth| Cow::Owned(Bool(truth))),
                },
                Step::Negate(exp) => match result {
                    Cow::Owned(Bool(truth)) => Cow::Owned(Bool(!truth)),
                    Cow::Owned(inner) => Cow::Owned(Not(Box::new(inner))),
                    Cow::Borrowed(_) => Cow::Borrowed(exp),
                },
                Step::Right(exp, right) => {
                    if matches!(result.as_ref(), Bool(false)) {
                        Cow::Owned(Bool(false))
                    } else {
                        pending.extend([Step::Combine(exp, result), Step::Visit(right)]);
                        Cow::Borrowed(right)
                    }
                }
                Step::Combine(exp, left) => match (left.as_ref(), result.as_ref()) {
                    (_, Bool(false)) => Cow::Owned(Bool(false)),
                    (Bool(true), _) => Cow::Owned(result.into_owned()),
                    (_, Bool(true)) => Cow::Owned(left.into_owned()),
                    _ if matches!(left, Cow::Owned(_)) || matches!(result, Cow::Owned(_)) => {
                        Cow::Owned(And(Box::new(left.into_owned()), Box::new(result.into_owned())))
                    }
                    _ => Cow::Borrowed(exp),
                },
            }
        }
        result
    }

    pub(super) fn update<B: BV>(&mut self, solver: &Solver<B>, prefix: &PathConditions<'_, B>) {
        for assertion in prefix.ordinary_suffix(self.ordinary.marks.len()) {
            self.ordinary.record(assertion, prefix, solver);
            self.derived.clear();
        }
        self.update_guards(solver, prefix);
    }

    // 左值尚待计算时把它放到显式栈顶。未知值也记忆，避免同一输入经共享定义反复展开。
    fn value<B: BV>(&mut self, sym: Sym, solver: &Solver<B>, prefix: &PathConditions<'_, B>) -> Option<Exp<Sym>> {
        let mut pending = vec![sym];
        while let Some(&next) = pending.last() {
            if !self.derived.contains_key(&next) {
                let facts = self.guards.constants.get(&next).or_else(|| self.ordinary.constants.get(&next));
                let answer = if let Some(value) = facts {
                    Some(value.clone())
                } else if let Some(def) = prefix.definition(next) {
                    match self.evaluate(def, solver) {
                        Ok(value) => Some(value),
                        Err(Some(input)) => {
                            pending.push(input);
                            continue;
                        }
                        Err(None) => None,
                    }
                } else {
                    None
                };
                self.derived.insert(next, answer);
            }
            pending.pop();
        }
        self.derived[&sym].clone()
    }

    fn evaluate<B: BV>(&self, exp: &Exp<Sym>, solver: &Solver<B>) -> Result<Exp<Sym>, Option<Sym>> {
        use Exp::*;
        let known = |s: &Sym| self.derived.get(s).ok_or(Some(*s))?.clone().ok_or(None);
        let mut current = exp;
        let mut choices = Vec::new();
        loop {
            let value = match current {
                Bool(_) | Bits(_) | Bits64(_) | Enum(_) => current.clone(),
                Var(sym) => known(sym)?,
                Ite(guard, yes, no) => {
                    choices.push((yes.as_ref(), no.as_ref()));
                    current = guard;
                    continue;
                }
                Eq(..) | Neq(..) | And(..) | Or(..) | Not(..) | Bvadd(..) | Bvsub(..) | Bvmul(..) | Bvshl(..)
                | Bvand(..) | Bvor(..) | Bvlshr(..) | Bvashr(..) | Bvxor(..) | Bvneg(..) | Bvnot(..)
                | SignExtend(..) | ZeroExtend(..) | Extract(..) | Concat(..) | Bvult(..) | Bvule(..) | Bvugt(..)
                | Bvuge(..) | Bvslt(..) | Bvsle(..) | Bvsgt(..) | Bvsge(..) => {
                    let value = current.map_var(&mut |s| known(s))?;
                    let concrete = if solver.ctx.has_unbounded_rewriting() {
                        ground::eval_projected(&value, |_| None)
                    } else {
                        None
                    };
                    concrete
                        .or_else(|| {
                            let mut ast = solver.translate_exp(&value);
                            ast.finite_bits().or_else(|| ast.structural_bool().map(Bool))
                        })
                        .ok_or(None)?
                }
                _ => return Err(None),
            };
            let Some((yes, no)) = choices.pop() else { return Ok(value) };
            let Bool(truth) = value else { return Err(None) };
            current = if truth { yes } else { no };
        }
    }
}

pub(crate) enum OperandBounds {
    Established(RangeInclusive<i128>),
    RequireWithin(RangeInclusive<i128>),
}

pub(crate) struct ScalarChoice {
    pub(crate) values: Vec<Exp<Sym>>,
    pub(crate) bounded: bool,
    pub(crate) restricted: bool,
    pub(crate) requires_checked_replay: bool,
}

impl<B: BV> Solver<'_, B> {
    /// 只移交导入后仍成立的定义级范围；带守卫的事实经已重命名的断言后缀进入接收端。
    pub(crate) fn export_scalar_layouts(&self, start: u32) -> Vec<(Sym, ScalarLayout)> {
        PathConditions::new(self).map_or_else(Vec::new, |p| {
            p.index.layouts.iter().filter(|(sym, _)| sym.as_u32() >= start).map(|(&sym, &r)| (sym, r)).collect()
        })
    }

    pub(crate) fn import_scalar_layouts(&mut self, layouts: Vec<(Sym, ScalarLayout)>) {
        if layouts.is_empty() || PathConditions::new(self).is_none() {
            return;
        }
        let index = self.finite_prefix.as_mut().unwrap();
        for (sym, layout) in layouts {
            // 未导入的局部定义（例如已经撤销的片段）不得变成接收端事实。
            if index.has_binding(sym) {
                index.layouts.insert(sym, layout);
            }
        }
    }

    /// 用输入声明或值臂的有限运算结果提出候选。仍须在原前缀证明其覆盖所有值臂。
    fn finite_arm_values(&self, sym: Sym, fits: impl Fn(&Exp<Sym>) -> bool) -> Vec<Exp<Sym>> {
        #[derive(Clone, Copy, Hash, PartialEq, Eq)]
        enum Cast {
            Extract(u32, u32),
            Signed(u32),
            Unsigned(u32),
        }
        let Some(prefix) = PathConditions::new(self) else { return Vec::new() };
        let root = Exp::Var(sym);
        let mut pending = vec![(&root, false, Vec::new())];
        let mut seen = HashSet::new();
        let mut values = Vec::new();
        while let Some((exp, in_choice, mut casts)) = pending.pop() {
            match exp {
                Exp::Var(s) => {
                    if !seen.insert((*s, in_choice, casts.clone())) {
                        continue;
                    }
                    let definition = prefix.definition(*s);
                    if let Some(def) = definition {
                        if !in_choice
                            || matches!(
                                def,
                                Exp::Var(_)
                                    | Exp::Ite(..)
                                    | Exp::Extract(..)
                                    | Exp::SignExtend(..)
                                    | Exp::ZeroExtend(..)
                            )
                        {
                            pending.push((def, in_choice, casts));
                            continue;
                        }
                    }
                    if in_choice && self.length(*s).is_some() {
                        let candidates = if definition.is_some() {
                            self.loop_choice_upper(&prefix, *s)
                        } else {
                            prefix.assertion_bound(exp, exp)
                        };
                        let start = values.len();
                        for value in candidates.unwrap_or_default() {
                            let mut ast = self.translate_exp(&value);
                            for cast in casts.iter().rev() {
                                ast = match *cast {
                                    Cast::Extract(hi, lo) => ast.extract(hi, lo),
                                    Cast::Signed(n) => ast.sign_extend(n),
                                    Cast::Unsigned(n) => ast.zero_extend(n),
                                };
                            }
                            let Some(value) = required_constant(ast.finite_bits(), "有限值臂的位宽转换应得到常量")
                            else {
                                return Vec::new();
                            };
                            // 宽松的算术上界本身若已越界，不能拿它的局部子集充当该臂的完整候选。
                            if definition.is_some() && !fits(&value) {
                                values.truncate(start);
                                break;
                            }
                            if !values.contains(&value) {
                                values.push(value);
                            }
                        }
                    }
                }
                Exp::Ite(_, a, b) => {
                    pending.push((b, true, casts.clone()));
                    pending.push((a, true, casts));
                }
                Exp::Extract(hi, lo, x) => {
                    casts.push(Cast::Extract(*hi, *lo));
                    pending.push((x, in_choice, casts));
                }
                Exp::SignExtend(n, x) | Exp::ZeroExtend(n, x) => {
                    casts.push(if matches!(exp, Exp::SignExtend(..)) { Cast::Signed(*n) } else { Cast::Unsigned(*n) });
                    pending.push((x, in_choice, casts));
                }
                _ => (),
            }
        }
        values
    }

    pub(crate) fn resolve_scalar_choice(
        &mut self,
        sym: Sym,
        bounds: Option<OperandBounds>,
        consumer: bool,
        site: SourceLoc,
    ) -> Result<ScalarChoice, SmtError> {
        let missing = |candidates: Option<Vec<Exp<Sym>>>, width| SmtError::FiniteDomain {
            source_loc: site,
            symbol: sym,
            width,
            candidates: candidates.map(|v| {
                v.into_iter()
                    .map(|v| match &v {
                        Exp::Bits64(b) => b.to_string(),
                        Exp::Bits(bits) => {
                            let mut text = Vec::new();
                            crate::simplify::write_bits(&mut text, &bits).unwrap();
                            String::from_utf8(text).unwrap()
                        }
                        _ => unreachable!("有限域只能包含位向量常量"),
                    })
                    .collect()
            }),
        };
        let width = self.length(sym).expect("具体化输入必须是位向量");
        let persist = consumer && matches!(&bounds, Some(OperandBounds::RequireWithin(_)));
        let domain = self.resolve_scalar_in_scope(sym, site, persist);
        let bounded = matches!(domain, FiniteDomain::Bounded(_));
        let mut restricted = false;
        let mut requires_checked_replay = false;
        let values = match domain {
            FiniteDomain::Unknown => return Err(missing(None, width)),
            FiniteDomain::Known(values) => values,
            FiniteDomain::Bounded(values) if values.is_empty() => values,
            FiniteDomain::Bounded(mut values) => {
                let Some(bounds) = bounds else {
                    return Err(missing(Some(values), width));
                };
                let established = matches!(bounds, OperandBounds::Established(_));
                let range = match bounds {
                    OperandBounds::Established(r) | OperandBounds::RequireWithin(r) => r,
                };
                let fits = |v: &Exp<Sym>| signed(v).is_some_and(|v| range.contains(&v));
                let original = values.len();
                if established {
                    values.retain(fits);
                } else if !values.iter().all(fits) {
                    let can_defer = consumer
                        && !self.no_smt()
                        && self.region_queries_deferred()
                        && (1..=128).contains(&width)
                        && values.iter().any(fits);
                    let diagnostics = can_defer && crate::executor::stats::merge_diagnostics::enabled();
                    if diagnostics {
                        eprintln!(
                            "{}",
                            serde_json::json!({
                                "kind":"scalar_range_check", "location":site, "symbol":sym.as_u32(),
                                "candidates":original, "outside":values.iter().filter(|v| !fits(v)).count(),
                                "attempt":crate::executor::stats::merge_diagnostics::root_attempt(),
                            })
                        );
                    }
                    let input_values = if can_defer { self.finite_arm_values(sym, fits) } else { Vec::new() };
                    let proposed: Vec<_> =
                        values.iter().filter(|v| fits(v) && input_values.contains(v)).cloned().collect();
                    let use_input = !proposed.is_empty() && values.iter().any(|v| fits(v) && !input_values.contains(v));
                    // 当前域已经过全栈推导。若能把剩余问题表为值臂有限集的补集，
                    // 直接在原前缀登记该反例，避免为同一义务再展开比较操作数的联合枚举。
                    if !use_input {
                        self.refine_guarded_values(sym, &mut values, fits, !can_defer);
                    }
                    if !values.iter().all(fits) {
                        if !can_defer || !values.iter().any(fits) {
                            return Err(missing(Some(values), width));
                        }
                        let allowed: Vec<_> = values.iter().filter(|v| fits(v)).cloned().collect();
                        // 在加入任何假设前冻结反例。若用值臂提出了更小的候选集，
                        // 出口验证也必须排除合法范围内遗漏的候选，否则撤销整个推演。
                        let membership = use_input.then_some(proposed.as_slice());
                        if !self.defer_scalar_range(sym, &range, membership, site) {
                            return Err(missing(Some(values), width));
                        }
                        requires_checked_replay = !use_input && allowed.len() > 1;
                        values = if use_input { proposed } else { allowed };
                        if diagnostics {
                            eprintln!(
                                "{}",
                                serde_json::json!({
                                    "kind":"scalar_range_obligation", "location":site, "symbol":sym.as_u32(),
                                    "retained":values.len(), "input_domain_obligation":use_input, "requires_checked_replay":requires_checked_replay, "attempt":crate::executor::stats::merge_diagnostics::root_attempt(),
                                })
                            );
                        }
                    }
                }
                restricted = original != values.len();
                values
            }
        };
        Ok(ScalarChoice { values, bounded, restricted, requires_checked_replay })
    }

    pub(crate) fn defer_scalar_range(
        &mut self,
        sym: Sym,
        range: &RangeInclusive<i128>,
        membership: Option<&[Exp<Sym>]>,
        site: SourceLoc,
    ) -> bool {
        use Exp::*;
        let width = self.length(sym).expect("范围参数必须有位宽");
        if !(1..=128).contains(&width) || !self.region_queries_deferred() {
            return false;
        }
        let max = i128::MAX >> (128 - width);
        let lo = (*range.start()).max(!max);
        let hi = (*range.end()).min(max);
        if lo > hi {
            return false;
        }
        let bits = |n: i128| {
            if width <= 64 {
                bits64(n as u64, width)
            } else {
                Bits((0..width).map(|i| (n >> i) & 1 == 1).collect())
            }
        };
        let condition = And(
            Box::new(Bvsle(Box::new(bits(lo)), Box::new(Var(sym)))),
            Box::new(Bvsle(Box::new(Var(sym)), Box::new(bits(hi)))),
        );
        let condition = if let Some(values) = membership {
            // 平衡析取树对任意大小的显式类型域都适用。
            fn member(sym: Sym, values: &[Exp<Sym>]) -> Exp<Sym> {
                if let [value] = values {
                    return Eq(Box::new(Var(sym)), Box::new(value.clone()));
                }
                let (first, second) = values.split_at(values.len() / 2);
                Or(Box::new(member(sym, first)), Box::new(member(sym, second)))
            }
            assert!(!values.is_empty());
            And(Box::new(condition), Box::new(member(sym, values)))
        } else {
            condition
        };
        if let Some(directory) = &crate::config::RegionOptions::current().obligation_dump_dir {
            // 必须在登记义务前捕获原始前缀，否则范围假设会排除自己的反例。
            static NEXT_DUMP: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let ordinal = NEXT_DUMP.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let attempt = crate::executor::stats::merge_diagnostics::root_attempt().unwrap_or(0);
            let pid = std::process::id();
            let path = directory.join(format!("scalar-range-{pid}-{attempt}-{}-{ordinal}.smt2", sym.as_u32()));
            let goal = SmtDumpRequest::CheckSatWith(Not(Box::new(condition.clone())));
            let replay = timeout_dump_from_checkpoint(self.checkpoint_snapshot(), goal);
            let text = replay.materialize().expect("生成标量范围反例回放失败");
            std::fs::create_dir_all(directory).expect("创建义务目录失败");
            let temporary = path.with_extension("tmp");
            std::fs::write(&temporary, text.as_bytes()).expect("写出标量范围反例失败");
            std::fs::rename(temporary, path).expect("发布标量范围反例失败");
        }
        self.defer_safety_check(&condition, "range_obligation", site)
    }

    pub(crate) fn scalar_fits_i64(&self, sym: Sym) -> bool {
        if PathConditions::new(self)
            .and_then(|p| p.index.layouts.get(&sym).copied())
            .is_some_and(|r| r.signed_bits <= 64)
        {
            return true;
        }
        self.structural_fits_i64(sym)
    }

    pub(crate) fn scalar_domain_within_i64(&self, sym: Sym, site: SourceLoc) -> bool {
        let fits = |value: &Exp<Sym>| signed(value).is_some_and(|n| i64::try_from(n).is_ok());
        if self.ctx.has_unbounded_rewriting() {
            if let Some(prefix) = PathConditions::new(self) {
                if self.choice_values_within(&prefix, sym, fits) {
                    return true;
                }
                // 此处只需可表示性。出口可检查原到达域中的溢出，生成条件后再加入正常路径。
                if prefix.definition(sym).is_some() && self.region_queries_deferred() && !self.no_smt() {
                    return false;
                }
            }
        }
        match self.resolve_scalar(sym, site) {
            FiniteDomain::Known(values) | FiniteDomain::Bounded(values) => values.iter().all(fits),
            _ => false,
        }
    }

    /// 当前作用域已登记的范围，无候选投影或 SMT 查询。
    pub(crate) fn known_signed_range(&self, sym: Sym) -> Option<RangeInclusive<i128>> {
        let prefix = PathConditions::new(self)?;
        let mut facts = prefix.index.arm_facts.borrow_mut();
        facts.update(self, &prefix);
        Some(facts.signed_range(sym))
    }

    /// 已有重试子域时保留标量解析的优先级。完整定义也须与当前臂的范围和排除项求交。
    pub(crate) fn scoped_bit_length_candidates(&self, sym: Sym, site: SourceLoc, has_range_cap: bool) -> Bound {
        let prefix = PathConditions::new(self)?;
        if prefix.index.retry_bound.as_ref().is_some_and(|bound| bound.sym == sym && bound.site == site)
            || self.savepoints.iter().any(|arm| arm.operand_bound.as_ref().is_some_and(|bound| bound.sym == sym))
        {
            return match self.resolve_scalar(sym, site) {
                FiniteDomain::Known(values) | FiniteDomain::Bounded(values) => Some(values),
                FiniteDomain::Unknown => None,
            };
        }
        let mut facts = prefix.index.arm_facts.borrow_mut();
        facts.update(self, &prefix);
        // 连续范围已足够时，仅在有离散排除的情况下枚举完整定义。
        if has_range_cap && !facts.ordinary.exclusions.contains_key(&sym) && !facts.guards.exclusions.contains_key(&sym)
        {
            return None;
        }
        let range = facts.signed_range(sym);
        drop(facts);
        let mut values = self.bit_length_candidates(sym)?;
        prefix.index.arm_facts.borrow().retain_in_scope(sym, &range, &mut values);
        Some(values)
    }

    pub(crate) fn resolve_scalar(&self, sym: Sym, site: SourceLoc) -> FiniteDomain {
        self.resolve_scalar_in_scope(sym, site, false)
    }

    pub(crate) fn resolve_scalar_in_scope(&self, sym: Sym, site: SourceLoc, persist: bool) -> FiniteDomain {
        self.resolve_scalar_domain(sym, site, persist, false)
    }

    pub(crate) fn resolve_unique_scalar(&self, sym: Sym, site: SourceLoc, persist: bool) -> FiniteDomain {
        self.resolve_scalar_domain(sym, site, persist, true)
    }

    fn resolve_scalar_domain(&self, sym: Sym, site: SourceLoc, persist: bool, unique: bool) -> FiniteDomain {
        let Some(prefix) = PathConditions::new(self) else { return FiniteDomain::Unknown };
        let mut facts = prefix.index.arm_facts.borrow_mut();
        facts.update(self, &prefix);
        let value = facts.value(sym, self, &prefix).and_then(|v| constant(&v));
        let range = facts.signed_range(sym);
        drop(facts);
        let mut domain = if let Some(v) = value {
            // 结构常量只证明取值，前缀可行性仍由调用方按执行模式认证。
            FiniteDomain::Bounded(vec![v])
        } else {
            self.scalar_candidates(&prefix, sym, site, persist, unique.then_some(&range))
        };
        // 投影也会访问臂事实。等投影结束再借用，所有来源共用同一次求交。
        if let FiniteDomain::Known(values) | FiniteDomain::Bounded(values) = &mut domain {
            prefix.index.arm_facts.borrow().retain_in_scope(sym, &range, values);
        }
        domain
    }

    fn scalar_candidates(
        &self,
        prefix: &PathConditions<'_, B>,
        sym: Sym,
        site: SourceLoc,
        persist: bool,
        unique_range: Option<&RangeInclusive<i128>>,
    ) -> FiniteDomain {
        if let Some(bound) = &prefix.index.retry_bound {
            if bound.sym == sym && bound.site == site {
                return FiniteDomain::Bounded(bound.values.clone());
            }
        }
        let domain = || self.finite_domain_for(prefix, sym, unique_range);
        let inherited = self.operand_bound(sym);
        // 同条重试的子域由互补守卫保证穷尽；其它位置还需与当前前缀取交。
        let own = self
            .savepoints
            .last()
            .and_then(|arm| arm.operand_bound.as_ref())
            .is_some_and(|b| b.sym == sym && b.site == site);
        match inherited {
            Some(domain) if own => domain,
            Some(FiniteDomain::Bounded(mut values)) => match domain() {
                FiniteDomain::Known(mut exact) => {
                    exact.retain(|v| values.contains(v));
                    FiniteDomain::Known(exact)
                }
                FiniteDomain::Bounded(upper) => {
                    values.retain(|v| upper.contains(v));
                    FiniteDomain::Bounded(values)
                }
                FiniteDomain::Unknown => FiniteDomain::Bounded(values),
            },
            _ if persist && self.region_queries_deferred() => {
                let key = self.domain_key(sym);
                let current = prefix.index.domains.borrow().get(&key).cloned();
                if let Some(domain) = current {
                    domain
                } else if let Some(values) = prefix.scalar_upper(self, sym) {
                    FiniteDomain::Bounded(values)
                } else {
                    let domain = domain();
                    if matches!(domain, FiniteDomain::Bounded(_)) {
                        if let Some(count) = self
                            .savepoints
                            .last()
                            .and_then(|savepoint| prefix.scalar_proof_prefix(sym, savepoint.events_len))
                        {
                            if let Some(values) = self.scalar_definition_upper(prefix, sym, count) {
                                prefix.remember_scalar_upper(sym, count, values);
                            }
                        }
                    }
                    domain
                }
            }
            _ => domain(),
        }
    }
}

// 第二项是有符号表示所需位数的上界。每个定义只合并直接操作数的摘要。
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq))]
#[derive(Debug)]
pub(crate) struct ScalarLayout {
    width: u32,
    signed_bits: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::smt) enum UnresolvedLayout {
    Absent,
    Dynamic,
}

impl ScalarLayout {
    pub(in crate::smt) fn full(width: u32) -> Self {
        Self { width, signed_bits: width }
    }

    pub(super) fn definition(exp: &Exp<Sym>, known: &ahash::AHashMap<Sym, Self>) -> Option<Self> {
        Self::evaluate(exp, &|sym| known.get(&sym).copied().ok_or(()), ()).ok()
    }

    pub(in crate::smt) fn static_definition(exp: &Exp<Sym>) -> Result<Self, UnresolvedLayout> {
        Self::evaluate(exp, &|_| Err(UnresolvedLayout::Dynamic), UnresolvedLayout::Absent)
    }

    fn evaluate<E: Copy + Eq>(exp: &Exp<Sym>, lookup: &impl Fn(Sym) -> Result<Self, E>, absent: E) -> Result<Self, E> {
        use Exp::*;
        #[derive(Clone, Copy)]
        enum BinaryKind {
            Ite,
            Bvmul,
            BvaddSub,
        }
        enum Frame<'a, E> {
            SignExtend(u32),
            ZeroExtend(u32),
            BinaryRight(&'a Exp<Sym>, BinaryKind),
            BinaryFinish(Result<ScalarLayout, E>, BinaryKind),
        }
        let mut stack: Vec<Frame<'_, E>> = Vec::new();
        let mut current = exp;
        'descend: loop {
            let mut result = match current {
                Var(sym) => lookup(*sym),
                Bits(bits) => u32::try_from(bits.len()).map_err(|_| absent).map(|width| {
                    let signed_bits = signed(current)
                        .map_or(width, |n| 129 - if n < 0 { n.leading_ones() } else { n.leading_zeros() });
                    Self { width, signed_bits }
                }),
                Bits64(bits) => {
                    let width = bits.len();
                    let signed_bits = signed(current)
                        .map_or(width, |n| 129 - if n < 0 { n.leading_ones() } else { n.leading_zeros() });
                    Ok(Self { width, signed_bits })
                }
                SignExtend(n, x) => {
                    stack.push(Frame::SignExtend(*n));
                    current = x;
                    continue 'descend;
                }
                ZeroExtend(n, x) => {
                    stack.push(Frame::ZeroExtend(*n));
                    current = x;
                    continue 'descend;
                }
                Extract(hi, lo, _) => Ok(Self::full(hi - lo + 1)),
                Ite(_, a, b) => {
                    stack.push(Frame::BinaryRight(b, BinaryKind::Ite));
                    current = a;
                    continue 'descend;
                }
                Bvmul(a, b) => {
                    stack.push(Frame::BinaryRight(b, BinaryKind::Bvmul));
                    current = a;
                    continue 'descend;
                }
                Bvadd(a, b) | Bvsub(a, b) => {
                    stack.push(Frame::BinaryRight(b, BinaryKind::BvaddSub));
                    current = a;
                    continue 'descend;
                }
                _ => Err(absent),
            };

            while let Some(frame) = stack.pop() {
                match frame {
                    Frame::SignExtend(n) => {
                        result = result.and_then(|x| {
                            let width = x.width.checked_add(n).ok_or(absent)?;
                            Ok(Self { width, signed_bits: x.signed_bits })
                        });
                    }
                    Frame::ZeroExtend(n) => {
                        result = result.and_then(|x| {
                            let width = x.width.checked_add(n).ok_or(absent)?;
                            Ok(Self { width, signed_bits: x.width.saturating_add(1).min(width) })
                        });
                    }
                    Frame::BinaryRight(b, kind) => {
                        // 任一值臂确定无布局时，另一值臂即使依赖绑定也不能产生结果。
                        if matches!(result, Err(reason) if reason == absent) {
                            continue;
                        }
                        stack.push(Frame::BinaryFinish(result, kind));
                        current = b;
                        continue 'descend;
                    }
                    Frame::BinaryFinish(a, kind) => {
                        result = match (a, result) {
                            (Ok(a), Ok(b)) => {
                                let max = a.signed_bits.max(b.signed_bits);
                                let signed_bits = match kind {
                                    BinaryKind::Ite => max,
                                    BinaryKind::Bvmul => a.signed_bits.saturating_add(b.signed_bits),
                                    BinaryKind::BvaddSub => max.saturating_add(1),
                                };
                                Ok(Self { width: a.width, signed_bits: signed_bits.min(a.width) })
                            }
                            (_, Err(b_err)) => Err(b_err),
                            (Err(a_err), Ok(_)) => Err(a_err),
                        };
                    }
                }
            }
            return result;
        }
    }
}

#[cfg(test)]
impl PrefixIndex<'_> {
    pub(in crate::smt) fn test_layout(&self, sym: Sym) -> Option<(u32, u32)> {
        self.layouts.get(&sym).map(|layout| (layout.width, layout.signed_bits))
    }
}

#[cfg(test)]
#[test]
fn static_scalar_layout_matches_definition_rules() {
    use Exp::*;
    use UnresolvedLayout::{Absent, Dynamic};
    let input = Sym::from_u32(0);
    let boxed = Box::new;
    let bits = |value| boxed(bits64(value, 8));
    let layouts = ahash::AHashMap::from_iter([(input, ScalarLayout { width: 8, signed_bits: 3 })]);
    let fixed = |width, signed_bits| ScalarLayout { width, signed_bits };
    for (exp, frozen, active) in [
        (Extract(5, 2, boxed(Var(input))), Ok(fixed(4, 4)), Some(fixed(4, 4))),
        (Ite(boxed(Var(input)), bits(0), bits(5)), Ok(fixed(8, 4)), Some(fixed(8, 4))),
        (Ite(boxed(Bool(true)), bits(0), boxed(Var(input))), Err(Dynamic), Some(fixed(8, 3))),
        (Ite(boxed(Bool(true)), boxed(Var(input)), boxed(Bool(false))), Err(Absent), None),
        (Concat(boxed(Var(input)), bits(1)), Err(Absent), None),
        (Bvand(bits(1), boxed(Var(input))), Err(Absent), None),
        (ZeroExtend(8, bits(1)), Ok(fixed(16, 9)), Some(fixed(16, 9))),
        (SignExtend(8, bits(255)), Ok(fixed(16, 1)), Some(fixed(16, 1))),
        (ZeroExtend(u32::MAX, bits(1)), Err(Absent), None),
        (Bvadd(bits(2), bits(5)), Ok(fixed(8, 5)), Some(fixed(8, 5))),
        (Bvsub(boxed(Var(input)), bits(1)), Err(Dynamic), Some(fixed(8, 4))),
        (Bvmul(bits(3), bits(7)), Ok(fixed(8, 7)), Some(fixed(8, 7))),
        (Var(input), Err(Dynamic), Some(fixed(8, 3))),
        (Bits(vec![true; 128]), Ok(fixed(128, 1)), Some(fixed(128, 1))),
        (Bool(true), Err(Absent), None),
    ] {
        assert_eq!(ScalarLayout::static_definition(&exp), frozen, "{exp:?}");
        assert_eq!(ScalarLayout::definition(&exp, &layouts), active, "{exp:?}");
    }
    assert_eq!(ScalarLayout::definition(&Var(input), &Default::default()), None);

    // 深层表达式在 256 KiB 线程栈上必须由显式工作栈完成求值而不栈溢出。
    let mut deep = bits64(1, 8);
    for _ in 0..1024 {
        deep = Bvadd(Box::new(deep), Box::new(bits64(1, 8)));
    }
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            assert_eq!(ScalarLayout::static_definition(&deep), Ok(fixed(8, 8)));
            assert_eq!(ScalarLayout::definition(&deep, &Default::default()), Some(fixed(8, 8)));
        })
        .unwrap();
    handle.join().unwrap();
}

#[cfg(test)]
#[test]
fn deep_scalar_guards_and_choices_retain_short_circuit_semantics() {
    configure_tastic(Tactic::Qfaufbv);
    use Exp::*;
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<crate::bitvector::b64::B64>::new(&ctx);
    let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let prefix = PathConditions::new(&solver).unwrap();
    let mut facts = ArmFacts::default();
    let mut disjunction = Bool(false);
    let mut conjunction = Var(sym);
    let mut choice = Bool(true);
    for _ in 0..10_001 {
        disjunction = Or(Box::new(disjunction), Box::new(Bool(false)));
        conjunction = And(Box::new(conjunction), Box::new(Bool(true)));
        choice = Ite(Box::new(choice), Box::new(Bool(true)), Box::new(Var(sym)));
    }
    assert_eq!(facts.guard_truth(&disjunction, &prefix), Some(false));
    assert_eq!(facts.guard_remainder(&conjunction, &prefix).as_ref(), &Var(sym));
    assert_eq!(facts.evaluate(&choice, &solver), Ok(Bool(true)));
}
