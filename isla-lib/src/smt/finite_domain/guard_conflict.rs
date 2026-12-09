//! 从失败守卫与活动臂条件中传播布尔字面量。
use super::prefix_index::{slice_comparison, Slice};
use super::*;
use ahash::{AHashMap, AHashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Atom {
    Symbol(Sym),
    Bit(Slice),
    Expression(*const Exp<Sym>),
}

#[derive(Clone, Copy)]
enum Evaluation {
    Visiting,
    Done(Option<bool>),
}

struct Facts<'a, 'p, B> {
    prefix: &'p PathConditions<'a, B>,
    values: HashMap<Atom, bool>,
    clauses: Vec<(&'a Exp<Sym>, bool)>,
    required: AHashSet<(*const Exp<Sym>, bool)>,
    evaluated: AHashMap<*const Exp<Sym>, Evaluation>,
}

impl<'a, B: BV> Facts<'a, '_, B> {
    fn atom(&self, exp: &'a Exp<Sym>) -> (Atom, bool) {
        if let Exp::Var(sym) = exp {
            return (Atom::Symbol(*sym), true);
        }
        if let Exp::Eq(..) | Exp::Neq(..) = exp {
            if let Some((slice, value, equal)) =
                slice_comparison(exp, |exp| resolve(exp, self.prefix), |sym| self.prefix.definition(sym))
            {
                if value.len() == 1 {
                    return (Atom::Bit(slice), equal == (value == B64::BIT_ONE));
                }
            }
        }
        (Atom::Expression(exp), true)
    }

    // 只展开必须同时成立的分量。尚有选择的子句留待字面量登记之后检查。
    fn require(&mut self, exp: &'a Exp<Sym>, expected: bool) -> Option<bool> {
        use Exp::*;
        let mut pending = vec![(exp, expected)];
        while let Some((exp, expected)) = pending.pop() {
            if stopping() {
                return None;
            }
            let exp = resolve_guard(exp, self.prefix);
            if !self.required.insert((exp as *const _, expected)) {
                continue;
            }
            match exp {
                Bool(value) if *value != expected => return Some(true),
                Bool(_) => (),
                Not(inner) => pending.push((inner, !expected)),
                And(a, b) | Or(a, b) if matches!(exp, And(..)) == expected => {
                    pending.extend([(b.as_ref(), expected), (a.as_ref(), expected)]);
                }
                Ite(g, a, b) if matches!(resolve_guard(a, self.prefix), Bool(value) if *value != expected) => {
                    pending.extend([(b.as_ref(), expected), (g.as_ref(), false)]);
                }
                Ite(g, a, b) if matches!(resolve_guard(b, self.prefix), Bool(value) if *value != expected) => {
                    pending.extend([(a.as_ref(), expected), (g.as_ref(), true)]);
                }
                And(..) | Or(..) | Ite(..) => self.clauses.push((exp, expected)),
                _ => {
                    let (atom, positive) = self.atom(exp);
                    let value = expected == positive;
                    if self.values.insert(atom, value).is_some_and(|previous| previous != value) {
                        return Some(true);
                    }
                }
            }
        }
        Some(false)
    }

    fn evaluate(&mut self, exp: &'a Exp<Sym>) -> Option<bool> {
        use Exp::*;
        enum Step<'a> {
            Visit(&'a Exp<Sym>),
            Cache(*const Exp<Sym>),
            Negate,
            Right(&'a Exp<Sym>, bool),
            Combine(Option<bool>, bool),
            Choose(&'a Exp<Sym>, &'a Exp<Sym>),
            OtherArm(&'a Exp<Sym>),
        }
        use Step::*;
        let mut pending = vec![Visit(exp)];
        let mut result = None;
        while let Some(step) = pending.pop() {
            if stopping() {
                return None;
            }
            match step {
                Visit(exp) => {
                    let exp = resolve_guard(exp, self.prefix);
                    let key = exp as *const _;
                    if let Some(state) = self.evaluated.get(&key) {
                        result = match state {
                            Evaluation::Visiting => None,
                            Evaluation::Done(known) => *known,
                        };
                        continue;
                    }
                    self.evaluated.insert(key, Evaluation::Visiting);
                    pending.push(Cache(key));
                    match exp {
                        Bool(value) => result = Some(*value),
                        Not(inner) => pending.extend([Negate, Visit(inner)]),
                        And(a, b) | Or(a, b) => pending.extend([Right(b, matches!(exp, Or(..))), Visit(a)]),
                        Ite(g, a, b) => pending.extend([Choose(a, b), Visit(g)]),
                        _ => {
                            let (atom, positive) = self.atom(exp);
                            result = self.values.get(&atom).map(|value| *value == positive);
                        }
                    }
                }
                Cache(key) => {
                    self.evaluated.insert(key, Evaluation::Done(result));
                }
                Negate => result = result.map(|value| !value),
                Right(right, decisive) => {
                    if result != Some(decisive) {
                        pending.extend([Combine(result, decisive), Visit(right)]);
                    }
                }
                Combine(left, decisive) => {
                    if result != Some(decisive) && result != left {
                        result = None;
                    }
                }
                Choose(yes, no) => match result {
                    Some(value) => pending.push(Visit(if value { yes } else { no })),
                    None => pending.extend([OtherArm(no), Visit(yes)]),
                },
                OtherArm(no) => {
                    if let Some(value) = result {
                        // 与已知臂相反或未知时，整个选择的值仍未知。
                        pending.extend([Combine(result, value), Visit(no)]);
                    }
                }
            }
        }
        result
    }
}

pub(super) fn contradiction<'a, B: BV>(
    prefix: &PathConditions<'a, B>,
    reach: &'a Exp<Sym>,
    guards: &'a [Exp<Sym>],
) -> bool {
    let mut facts = Facts {
        prefix,
        values: HashMap::new(),
        clauses: Vec::new(),
        required: AHashSet::new(),
        evaluated: AHashMap::new(),
    };
    for exp in std::iter::once(reach).chain(guards.iter().rev()) {
        match facts.require(exp, true) {
            Some(true) => return true,
            Some(false) => (),
            None => return false,
        }
    }
    for (exp, expected) in std::mem::take(&mut facts.clauses) {
        if facts.evaluate(exp).is_some_and(|value| value != expected) {
            return true;
        }
        if stopping() {
            break;
        }
    }
    false
}
