//! 普通断言对不同被比项的上界。命中索引后仍由原 bound 核对结构并生成候选。
use super::*;
use std::hash::{Hash, Hasher};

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
// 哈希碰撞只增加必查位置。对不能在预算内分类的子式保留原查询。
#[derive(Clone, Debug)]
pub(super) enum Shape {
    Empty,
    Check,
    Keys(Vec<Term>),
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
            (Keys(mut a), Keys(b)) => {
                if intersection {
                    for k in b {
                        if !a.contains(&k) {
                            a.push(k);
                        }
                    }
                } else if a.iter().chain(&b).any(|k| matches!(k, Term::Masked { .. })) {
                    // 一个切片可同时命中自身及掩码源两个键。并域要求两侧均有界，
                    // 查较短一侧即可覆盖全部命中，直接交键会漏掉异键的同一切片。
                    if b.len() < a.len() {
                        a = b;
                    }
                } else {
                    a.retain(|k| b.contains(k));
                }
                Keys(a)
            }
        }
    }

    pub(super) fn default_bound<B: BV>(&self, target: &Exp<Sym>, prefix: &PathConditions<'_, B>) -> Option<Bound> {
        match self {
            Shape::Empty => Some(Some(Vec::new())),
            Shape::Check => None,
            Shape::Keys(keys) => {
                if keys.is_empty() {
                    return Some(None);
                }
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

    fn terminal(&self, intersection: bool) -> bool {
        (intersection && matches!(self, Self::Empty))
            || (!intersection && matches!(self, Self::Keys(keys) if keys.is_empty()))
    }
}

pub(super) fn classify<'a, B: BV>(
    exp: &Exp<Sym>,
    prefix: &PathConditions<'a, B, impl TraceEventLookup<'a, B>>,
    negated: bool,
) -> Shape {
    fn walk<'a, B: BV>(
        exp: &Exp<Sym>,
        prefix: &PathConditions<'a, B, impl TraceEventLookup<'a, B>>,
        negated: bool,
        budget: &mut usize,
    ) -> Shape {
        use Exp::*;
        if *budget == 0 {
            return Shape::Check;
        }
        *budget -= 1;
        let term = resolve(exp, prefix);
        if let Exp::Var(sym) = term {
            if let Some(shape) = prefix.index.abbreviation_shape(*sym, negated) {
                return shape.clone();
            }
        }
        let exp = resolve_guard(term, prefix);
        let mut descend = |child, negated| walk(child, prefix, negated, budget);
        match exp {
            Eq(lhs, rhs) | Neq(lhs, rhs) if matches!(exp, Eq(..)) != negated => {
                let (lhs, rhs) = (resolve(lhs, prefix), resolve(rhs, prefix));
                let mut keys = Vec::new();
                for (field, known) in [(lhs, rhs), (rhs, lhs)] {
                    if matches!(known, Bits64(_) | Bits(_)) {
                        keys.push(Term::Exact(fingerprint(field)));
                        if let Bvand(a, b) = field {
                            let (a, b) = (resolve(a, prefix), resolve(b, prefix));
                            for (source, mask) in [(a, b), (b, a)] {
                                let bits;
                                let mask = match mask {
                                    Bits64(value) => {
                                        bits = value.to_vec();
                                        &bits
                                    }
                                    Bits(value) if value.len() <= 256 => value,
                                    Bits(_) => return Shape::Check,
                                    _ => continue,
                                };
                                let source = fingerprint(source);
                                let mut first = None;
                                for (i, set) in mask.iter().copied().chain([false]).enumerate() {
                                    if set {
                                        first.get_or_insert(i as u32);
                                    } else if let Some(low) = first.take() {
                                        keys.push(Term::Masked { source, low, high: i as u32 - 1 });
                                    }
                                }
                            }
                        }
                    }
                }
                keys.dedup();
                Shape::Keys(keys)
            }
            Bool(v) if *v == negated => Shape::Empty,
            Not(child) => descend(child, !negated),
            And(a, b) | Or(a, b) => {
                let intersection = matches!(exp, And(..)) != negated;
                let left = descend(a, negated);
                if left.terminal(intersection) {
                    left
                } else {
                    left.combine(descend(b, negated), intersection)
                }
            }
            Ite(guard, yes, no) => {
                let yes = descend(guard, false).combine(descend(yes, negated), true);
                if yes.terminal(false) {
                    return yes;
                }
                let no = descend(guard, true).combine(descend(no, negated), true);
                yes.combine(no, false)
            }
            _ => Shape::Keys(Vec::new()),
        }
    }
    walk(exp, prefix, negated, &mut 96)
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
            Shape::Keys(keys) => {
                for k in keys {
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
                Shape::Keys(keys) => {
                    for key in keys {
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
                .map(|s| if let Shape::Keys(k) = s { k.capacity() * size_of::<Term>() } else { 0 })
                .sum::<usize>()
    }
}
