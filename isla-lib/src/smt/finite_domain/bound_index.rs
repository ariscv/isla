//! 普通断言对不同被比项的上界。命中索引后仍由原 bound 核对结构并生成候选。
use super::*;
use ahash::{AHashMap, AHashSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Term {
    Exact(u64),
    Masked { source: u64, low: u32, high: u32 },
}

fn fingerprint(exp: &Exp<Sym>) -> u64 {
    let mut hash = ahash::AHasher::default();
    for node in exp.subexpressions().take(24) {
        std::mem::discriminant(node).hash(&mut hash);
        match node {
            Exp::Var(sym) => sym.hash(&mut hash),
            Exp::Bits64(bits) => bits.hash(&mut hash),
            Exp::Extract(high, low, _) => (high, low).hash(&mut hash),
            _ => (),
        }
    }
    hash.finish()
}

// 未命中等式时只有 None 和空域。把等式从 None 收紧为有限候选，不能扩大空域。
// 哈希碰撞只增加必查位置。中断时保留原查询。
#[derive(Clone, Debug)]
pub(super) enum Shape {
    Empty,
    Check,
    Unbounded,
    Keys(Arc<AHashSet<Term>>),
}

impl Shape {
    fn combine(self, rhs: Self, intersection: bool) -> Self {
        use Shape::*;
        match (self, rhs) {
            (Empty, other) | (other, Empty) => {
                if intersection {
                    Empty
                } else {
                    other
                }
            }
            (Check, other) | (other, Check) => {
                if intersection {
                    Check
                } else {
                    other
                }
            }
            (Unbounded, other) | (other, Unbounded) => {
                if intersection {
                    other
                } else {
                    Unbounded
                }
            }
            (Keys(a), Keys(b)) => {
                if Arc::ptr_eq(&a, &b) {
                    return Keys(a);
                }
                let (mut smaller, mut larger) = if a.len() <= b.len() { (a, b) } else { (b, a) };
                if intersection {
                    // 小集合并入大集合，独占的大集合沿合取链转移。
                    let keys = Arc::make_mut(&mut larger);
                    for &key in smaller.iter() {
                        if stopping() {
                            return Check;
                        }
                        keys.insert(key);
                    }
                    Keys(larger)
                } else {
                    // 一个切片可同时命中自身及掩码源两个键。并域要求两侧均有界，
                    // 有掩码时查较小的一侧，避免交键漏掉异键的同一切片。
                    if !smaller.iter().chain(larger.iter()).any(|k| matches!(k, Term::Masked { .. })) {
                        Arc::make_mut(&mut smaller).retain(|key| larger.contains(key));
                    }
                    if smaller.is_empty() {
                        Unbounded
                    } else {
                        Keys(smaller)
                    }
                }
            }
        }
    }

    pub(super) fn default_bound<B: BV>(&self, target: &Exp<Sym>, prefix: &PathConditions<'_, B>) -> Option<Bound> {
        match self {
            Shape::Empty => Some(Some(Vec::new())),
            Shape::Check => None,
            Shape::Unbounded => Some(None),
            Shape::Keys(keys) => {
                if keys.contains(&Term::Exact(fingerprint(target))) {
                    return None;
                }
                if let Exp::Extract(high, low, source) = target {
                    let source = fingerprint(resolve(source, prefix));
                    if keys.iter().any(
                        |key| matches!(key,Term::Masked {source:s,low:a,high:b} if s==&source && a<=low && high<=b),
                    ) {
                        return None;
                    }
                }
                Some(None)
            }
        }
    }
}

pub(super) fn classify<'a, B: BV>(
    exp: &Exp<Sym>,
    prefix: &PathConditions<'a, B, impl TraceEventLookup<'a, B>>,
    negated: bool,
) -> Shape {
    use Exp::*;
    enum Step<'a> {
        Predicate(&'a Exp<Sym>, bool),
        Arm { guard: &'a Exp<Sym>, inverted: bool, value: &'a Exp<Sym>, negated: bool },
        Finish(Key),
        Join(bool),
    }
    type Key = (*const Exp<Sym>, bool);
    enum State {
        Visiting,
        Done(usize),
    }
    enum Operation {
        Value(Shape),
        Combine { intersection: bool, left: usize, right: usize },
    }
    use Step::*;

    // 先按后序记录结构与消费次数，再求值。回边保留原查询，合取链的每层结果可直接转移。
    let mut pending = vec![Predicate(exp, negated)];
    let mut memo = AHashMap::new();
    let mut graph: Vec<(Operation, usize)> = Vec::new();
    let mut stack = Vec::new();
    while let Some(step) = pending.pop() {
        if stopping() {
            return Shape::Check;
        }
        let operation = match step {
            Predicate(exp, negated) => {
                let term = resolve(exp, prefix);
                if let Var(sym) = term {
                    if let Some(shape) = prefix.index.abbreviation_shape(*sym, negated) {
                        stack.push(graph.len());
                        graph.push((Operation::Value(shape.clone()), 0));
                        continue;
                    }
                }
                let exp = resolve_guard(term, prefix);
                if matches!(exp, Not(..) | And(..) | Or(..) | Ite(..)) {
                    let key = (exp as *const _, negated);
                    match memo.entry(key) {
                        std::collections::hash_map::Entry::Occupied(entry) => match *entry.get() {
                            State::Visiting => {
                                stack.push(graph.len());
                                graph.push((Operation::Value(Shape::Check), 0));
                                continue;
                            }
                            State::Done(node) => {
                                stack.push(node);
                                continue;
                            }
                        },
                        std::collections::hash_map::Entry::Vacant(entry) => {
                            entry.insert(State::Visiting);
                            pending.push(Finish(key));
                        }
                    }
                }
                Operation::Value(match exp {
                    Eq(lhs, rhs) | Neq(lhs, rhs) if matches!(exp, Eq(..)) != negated => {
                        let (lhs, rhs) = (resolve(lhs, prefix), resolve(rhs, prefix));
                        let mut keys = AHashSet::new();
                        for (field, known) in [(lhs, rhs), (rhs, lhs)] {
                            if matches!(known, Bits64(_) | Bits(_)) {
                                keys.insert(Term::Exact(fingerprint(field)));
                                if let Bvand(a, b) = field {
                                    let (a, b) = (resolve(a, prefix), resolve(b, prefix));
                                    for (source, mask) in [(a, b), (b, a)] {
                                        let bits;
                                        let mask = match mask {
                                            Bits64(value) => {
                                                bits = value.to_vec();
                                                &bits
                                            }
                                            Bits(value) => value,
                                            _ => continue,
                                        };
                                        let source = fingerprint(source);
                                        let mut first = None;
                                        for (i, set) in mask.iter().copied().chain([false]).enumerate() {
                                            if stopping() {
                                                return Shape::Check;
                                            }
                                            if set {
                                                first.get_or_insert(i as u32);
                                            } else if let Some(low) = first.take() {
                                                keys.insert(Term::Masked { source, low, high: i as u32 - 1 });
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if keys.is_empty() {
                            Shape::Unbounded
                        } else {
                            Shape::Keys(Arc::new(keys))
                        }
                    }
                    Bool(v) if *v == negated => Shape::Empty,
                    Not(child) => {
                        pending.push(Predicate(child, !negated));
                        continue;
                    }
                    And(a, b) | Or(a, b) => {
                        pending.extend([
                            Join(matches!(exp, And(..)) != negated),
                            Predicate(b, negated),
                            Predicate(a, negated),
                        ]);
                        continue;
                    }
                    Ite(guard, yes, no) => {
                        pending.extend([
                            Join(false),
                            Arm { guard, inverted: true, value: no, negated },
                            Arm { guard, inverted: false, value: yes, negated },
                        ]);
                        continue;
                    }
                    _ => Shape::Unbounded,
                })
            }
            Arm { guard, inverted, value, negated } => {
                pending.extend([Join(true), Predicate(value, negated), Predicate(guard, inverted)]);
                continue;
            }
            Finish(key) => {
                memo.insert(key, State::Done(*stack.last().unwrap()));
                continue;
            }
            Join(intersection) => {
                let right = stack.pop().unwrap();
                let left = stack.pop().unwrap();
                graph[left].1 += 1;
                graph[right].1 += 1;
                Operation::Combine { intersection, left, right }
            }
        };
        stack.push(graph.len());
        graph.push((operation, 0));
    }
    let root = stack.pop().unwrap();
    assert!(stack.is_empty());
    drop(memo);

    let mut values: Vec<(Option<Shape>, usize)> = Vec::with_capacity(graph.len());
    for (op, uses) in graph {
        if stopping() {
            return Shape::Check;
        }
        let mut consume = |index| {
            let (value, remaining): &mut (Option<Shape>, usize) = &mut values[index];
            *remaining -= 1;
            if *remaining == 0 {
                value.take().unwrap()
            } else {
                value.as_ref().unwrap().clone()
            }
        };
        let shape = match op {
            Operation::Value(shape) => shape,
            Operation::Combine { intersection, left, right } => consume(left).combine(consume(right), intersection),
        };
        values.push((Some(shape), uses));
    }
    values[root].0.take().unwrap()
}

#[derive(Default)]
pub(super) struct BoundIndex {
    roots: Vec<Shape>,
    by_term: ahash::AHashMap<Term, Vec<usize>>,
    mask_ranges: ahash::AHashMap<u64, Vec<(u32, u32)>>,
    check: Vec<usize>,
    empty: Vec<usize>,
    // 在旧声明上补缩写后，保守重读可能用到该声明的已登记前缀。
    check_before: usize,
}

impl BoundIndex {
    pub(super) fn push(&mut self, shape: Shape) {
        let i = self.roots.len();
        match &shape {
            Shape::Empty => self.empty.push(i),
            Shape::Check => self.check.push(i),
            Shape::Unbounded => (),
            Shape::Keys(keys) => {
                for k in keys.iter() {
                    let positions = self.by_term.entry(*k).or_default();
                    if positions.is_empty() {
                        if let Term::Masked { source, low, high } = *k {
                            self.mask_ranges.entry(source).or_default().push((low, high));
                        }
                    }
                    positions.push(i);
                }
            }
        }
        self.roots.push(shape);
    }

    pub(super) fn changed_binding(&mut self) {
        self.check_before = self.roots.len();
    }

    pub(super) fn truncate(&mut self, keep: usize) {
        self.check_before = keep.min(self.check_before);
        while self.roots.len() > keep {
            let i = self.roots.len() - 1;
            match self.roots.pop().unwrap() {
                Shape::Empty => assert_eq!(self.empty.pop(), Some(i)),
                Shape::Check => assert_eq!(self.check.pop(), Some(i)),
                Shape::Unbounded => (),
                Shape::Keys(keys) => {
                    for &key in keys.iter() {
                        let list = self.by_term.get_mut(&key).unwrap();
                        assert_eq!(list.pop(), Some(i));
                        if list.is_empty() {
                            self.by_term.remove(&key);
                            if let Term::Masked { source, low, high } = key {
                                let ranges = self.mask_ranges.get_mut(&source).unwrap();
                                ranges.retain(|range| *range != (low, high));
                                if ranges.is_empty() {
                                    self.mask_ranges.remove(&source);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    pub(super) fn fold<B: BV>(
        &self,
        prefix: &PathConditions<'_, B>,
        subject: &Exp<Sym>,
        start: usize,
        memo: &mut HashMap<(Sym, bool), Bound>,
    ) -> Bound {
        let indexed = start.max(self.check_before);
        if self.empty.last().is_some_and(|&i| i >= indexed) {
            return Some(Vec::new());
        }
        let mut positions = Vec::new();
        let mut append = |list: &[usize]| positions.extend_from_slice(&list[list.partition_point(|&i| i < indexed)..]);
        append(&self.check);
        if let Some(list) = self.by_term.get(&Term::Exact(fingerprint(subject))) {
            append(list);
        }
        if let Exp::Extract(high, low, source) = subject {
            let source = fingerprint(resolve(source, prefix));
            if let Some(ranges) = self.mask_ranges.get(&source) {
                for &(a, b) in ranges {
                    if bool_expired() {
                        return None;
                    }
                    if a <= *low && *high <= b {
                        append(&self.by_term[&Term::Masked { source, low: a, high: b }]);
                    }
                }
            }
        }
        positions.sort_unstable();
        positions.dedup();
        let mut result = None;
        for i in positions.into_iter().rev().chain((start..self.check_before).rev()) {
            if bool_expired() {
                return None;
            }
            let exp = prefix.ordinary_assertion(i);
            result = intersect(result, bound(exp, subject, prefix, false, memo));
            if result.as_ref().is_some_and(Vec::is_empty) {
                break;
            }
        }
        result
    }

    pub(super) fn heap_bytes(&self) -> usize {
        use std::mem::size_of;
        self.roots.capacity() * size_of::<Shape>()
            + crate::executor::stats::memory_stats::map_bytes::<Term, Vec<usize>>(self.by_term.capacity())
            + crate::executor::stats::memory_stats::map_bytes::<u64, Vec<(u32, u32)>>(self.mask_ranges.capacity())
            + self.mask_ranges.values().map(Vec::capacity).sum::<usize>() * size_of::<(u32, u32)>()
            + (self.check.capacity() + self.empty.capacity() + self.by_term.values().map(Vec::capacity).sum::<usize>())
                * size_of::<usize>()
            + self
                .roots
                .iter()
                .map(|s| {
                    if let Shape::Keys(keys) = s {
                        crate::executor::stats::memory_stats::map_bytes::<Term, ()>(keys.capacity())
                    } else {
                        0
                    }
                })
                .sum::<usize>()
    }
}
