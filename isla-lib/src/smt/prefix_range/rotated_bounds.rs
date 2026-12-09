//! 在同一模坐标下相交由查询蕴涵的无符号区间。
use super::*;
use rewrite::bitvector_numeral_u128;

struct Bound<'ctx> {
    word: Ast<'ctx>,
    upper: u128,
    strict: bool,
    positive: bool,
}

impl<'ctx> Bound<'ctx> {
    fn new(term: &Ast<'ctx>) -> Option<Self> {
        let positive = !term.rewrite_kind(DeclKind::NOT);
        let term = if positive { term.clone() } else { term.rewrite_args().pop().unwrap() };
        let (word, bound, strict) = if term.rewrite_kind(DeclKind::AND) {
            let (word, mut bound, strict) = split_unsigned_bound(&term)?;
            if !bound.simplify_native() {
                return None;
            }
            (word, bound, strict)
        } else {
            let strict = term.rewrite_kind(DeclKind::ULT);
            if !strict && !term.rewrite_kind(DeclKind::ULEQ) {
                return None;
            }
            let [word, bound] = <[_; 2]>::try_from(term.rewrite_args()).ok().unwrap();
            (word, bound, strict)
        };
        if word.bv_width().unwrap() > u128::BITS {
            return None;
        }
        let upper = unsafe { bitvector_numeral_u128(term.ctx.z3_ctx, bound.z3_ast)? };
        Some(Self { word, upper, strict, positive })
    }

    fn interval(&self, mask: u128) -> Option<(u128, u128)> {
        match (self.positive, self.strict) {
            (true, false) => Some((0, self.upper)),
            (true, true) => Some((0, self.upper.checked_sub(1)?)),
            (false, false) if self.upper < mask => Some((self.upper + 1, mask)),
            (false, false) => None,
            (false, true) => Some((self.upper, mask)),
        }
    }
}

pub(in crate::smt) struct RotatedBounds<'ctx> {
    target: Z3_ast,
    bound: Bound<'ctx>,
    premises: Vec<Bound<'ctx>>,
}

impl<'ctx> RotatedBounds<'ctx> {
    pub(in crate::smt) fn new(target: &Ast<'ctx>) -> Option<Self> {
        let inner =
            if target.rewrite_kind(DeclKind::NOT) { target.rewrite_args().pop().unwrap() } else { target.clone() };
        if !target.ctx.has_unbounded_rewriting() || !inner.rewrite_kind(DeclKind::AND) {
            return None;
        }
        let bound = Bound::new(target)?;
        if !bound.word.rewrite_kind(DeclKind::BADD) && !bound.word.rewrite_kind(DeclKind::BSUB) {
            return None;
        }
        Some(Self { target: target.z3_ast, bound, premises: Vec::new() })
    }

    pub(in crate::smt) unsafe fn collect(&mut self, term: Z3_ast, kind: u32) {
        if term == self.target
            || ![DeclKind::ULEQ, DeclKind::ULT, DeclKind::NOT, DeclKind::AND].map(|kind| kind as u32).contains(&kind)
        {
            return;
        }
        let term = witness_shadow::owned_ast(self.bound.word.ctx, term);
        if let Some(bound) = Bound::new(&term).filter(|bound| bound.word.bv_width() == self.bound.word.bv_width()) {
            self.premises.push(bound);
        }
    }

    pub(in crate::smt) fn contradictory(&self, known: impl Fn(Z3_ast, u32) -> Option<(i128, i128)>) -> bool {
        let width = self.bound.word.bv_width().unwrap();
        let mask = crate::bitvector::bzhi_u128(u128::MAX, width);
        let Some(initial) = self.bound.interval(mask) else { return true };
        let mut possible = vec![initial];
        for bound in &self.premises {
            if stopping() {
                return false;
            }
            let Some((lower, upper)) = bound.interval(mask) else { return true };
            let mut difference = bound.word.mk_bvsub(&self.bound.word);
            if !difference.simplify_native() {
                return false;
            }
            let Some((min, max)) = difference.structural_signed_bounds(&known) else { continue };
            // word = 目标坐标 + difference。用差值的上下界扩大原区间，再按原位宽求模。
            if (upper - lower).checked_add(max.abs_diff(min)).is_none_or(|width| width >= mask) {
                continue;
            }
            let first = lower.wrapping_sub(max as u128) & mask;
            let last = upper.wrapping_sub(min as u128) & mask;
            let ranges =
                if first <= last { [Some((first, last)), None] } else { [Some((0, last)), Some((first, mask))] };
            possible = possible
                .into_iter()
                .flat_map(|(lo, hi)| {
                    ranges.into_iter().flatten().map(move |(first, last)| (lo.max(first), hi.min(last)))
                })
                .filter(|(lo, hi)| lo <= hi)
                .collect();
            if possible.is_empty() {
                return true;
            }
        }
        false
    }
}
