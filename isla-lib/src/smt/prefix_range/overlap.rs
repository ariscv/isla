//! 由严格夹逼和低位同余排除区间内点。
use super::super::arithmetic::zero_remainder_operands;
use super::super::witness_shadow::owned_ast;
use super::*;
use crate::smt::rewrite::{bitvector_numeral_u128, is_bitvector_numeral};
use ahash::AHashSet;
use num_bigint::BigUint;

mod exclusion;
pub(in crate::smt) use exclusion::GuardedLeaves;

const NOT: u32 = DeclKind::NOT as u32;
const OR: u32 = DeclKind::OR as u32;
const EQ: u32 = DeclKind::EQ as u32;
const ITE: u32 = DeclKind::ITE as u32;

#[cfg(test)]
thread_local! {
    static OR_EXPANSIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static PAIR_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[derive(Clone, Copy)]
struct Comparison {
    left: Z3_ast,
    right: Z3_ast,
    signed: bool,
}

impl Comparison {
    unsafe fn strict(ctx: Z3_context, app: Z3_app, op: u32, negated: bool) -> Option<Self> {
        use DeclKind::*;
        let (signed, reverse) = match (op, negated) {
            (op, false) if op == ULT as u32 => (false, false),
            (op, false) if op == UGT as u32 => (false, true),
            (op, true) if op == ULEQ as u32 => (false, true),
            (op, true) if op == UGEQ as u32 => (false, false),
            (op, false) if op == SLT as u32 => (true, false),
            (op, false) if op == SGT as u32 => (true, true),
            (op, true) if op == SLEQ as u32 => (true, true),
            (op, true) if op == SGEQ as u32 => (true, false),
            _ => return None,
        };
        let index = u32::from(reverse);
        Some(Self { left: Z3_get_app_arg(ctx, app, index), right: Z3_get_app_arg(ctx, app, 1 - index), signed })
    }

    unsafe fn pair(self, ctx: Z3_context, other: Self) -> Option<Overlap> {
        if self.signed != other.signed {
            return None;
        }
        let (start, middle, end) = if self.right == other.left {
            (self.left, self.right, other.right)
        } else if other.right == self.left {
            (other.left, self.left, self.right)
        } else {
            return None;
        };
        let (sum, op) = application(ctx, end)?;
        if op != DeclKind::BADD as u32 || Z3_get_app_num_args(ctx, sum) != 2 {
            return None;
        }
        let left = Z3_get_app_arg(ctx, sum, 0);
        let right = Z3_get_app_arg(ctx, sum, 1);
        let start = zero_base(ctx, start);
        let step = if zero_base(ctx, left) == start {
            right
        } else if zero_base(ctx, right) == start {
            left
        } else {
            return None;
        };
        Some(Overlap { start, middle, end, step, signed: self.signed })
    }
}

/// 保留化简前的比较，使命题与已断言的比较可以直接共用操作数。
pub(in crate::smt) struct OverlapTarget<'ctx> {
    goal: Ast<'ctx>,
    comparison: Comparison,
}

impl<'ctx> OverlapTarget<'ctx> {
    pub(in crate::smt) fn new(goal: &Ast<'ctx>) -> Option<Self> {
        if !goal.ctx.has_unbounded_rewriting() {
            return None;
        }
        unsafe {
            let ctx = goal.ctx.z3_ctx;
            let (mut app, mut op) = application(ctx, goal.z3_ast)?;
            let negated = op == NOT;
            if negated {
                (app, op) = application(ctx, Z3_get_app_arg(ctx, app, 0))?;
            }
            let comparison = Comparison::strict(ctx, app, op, negated)?;
            Some(Self { goal: goal.clone(), comparison })
        }
    }

    /// 若起点上界与模差上界的和仍在位宽内，则终点不能小于起点。
    pub(in crate::smt) unsafe fn refutes_unsigned_wrap(
        &self,
        leaves: &[(Z3_app, u32)],
        domain_upper: impl Fn(Z3_ast) -> Option<u128>,
    ) -> bool {
        let Comparison { left: end, right: start, signed } = self.comparison;
        let context = self.goal.ctx;
        let ctx = context.z3_ctx;
        let width = bitvector_width(ctx, start);
        if signed || width > u128::BITS || !application(ctx, end).is_some_and(|(_, op)| op == DeclKind::BADD as u32) {
            return false;
        }
        let mask = crate::bitvector::bzhi_u128(u128::MAX, width);
        let mut upper = mask;
        for &(app, op) in leaves {
            if stopping() {
                return false;
            }
            if op == DeclKind::ULEQ as u32 && Z3_get_app_arg(ctx, app, 0) == start {
                if let Some(value) = bitvector_numeral_u128(ctx, Z3_get_app_arg(ctx, app, 1)) {
                    upper = upper.min(value);
                }
            } else if op == EQ {
                let Some((field, literal, _)) = bitvector_constant_operand(ctx, app) else { continue };
                let Some((word, lo, hi)) = extract_bitfield(ctx, field) else { continue };
                if word == start && hi + 1 == width {
                    let high = bitvector_numeral_u128(ctx, literal).expect("上位段常量必须能用原位宽表示");
                    upper = upper.min((high << lo) | crate::bitvector::bzhi_u128(u128::MAX, lo));
                }
            }
        }
        if upper == mask {
            return false;
        }
        let fits = |delta: &Ast<'ctx>| {
            domain_upper(delta.z3_ast)
                .or_else(|| delta.structural_unsigned_upper())
                .is_some_and(|step| step <= mask - upper)
        };
        let mut delta = owned_ast(context, end).mk_bvsub(&owned_ast(context, start));
        if !delta.simplify_native() || stopping() {
            return false;
        }
        if fits(&delta) {
            return true;
        }
        // 两个条件值分别与共同偏移消去，取两边均满足的上界。
        let choice = if delta.rewrite_kind(DeclKind::ITE) {
            Some(delta.clone())
        } else if delta.rewrite_kind(DeclKind::BADD) {
            delta.rewrite_args().into_iter().find(|term| term.rewrite_kind(DeclKind::ITE))
        } else {
            None
        };
        let Some(choice) = choice else { return false };
        choice.rewrite_args().into_iter().skip(1).all(|arm| {
            !stopping()
                && delta
                    .substitute_many(&[choice.z3_ast], &[arm.z3_ast])
                    .is_some_and(|mut step| step.simplify_native() && fits(&step))
        })
    }

    /// 与有限域共用前缀遍历，仅在否定的析取及其必真子项中寻找配对。
    pub(in crate::smt) unsafe fn collect(
        &self,
        root: Z3_app,
        op: u32,
        seen: &mut AHashSet<Z3_app>,
        pairs: &mut Vec<Overlap>,
    ) {
        let ctx = self.goal.ctx.z3_ctx;
        if let Some(other) = Comparison::strict(ctx, root, op, false) {
            pairs.extend(self.comparison.pair(ctx, other));
        } else if op == NOT {
            let Some((app, op)) = application(ctx, Z3_get_app_arg(ctx, root, 0)) else { return };
            if op != OR {
                if let Some(other) = Comparison::strict(ctx, app, op, true) {
                    pairs.extend(self.comparison.pair(ctx, other));
                }
                return;
            }
            let mut pending = vec![app];
            while let Some(or) = pending.pop() {
                if stopping() {
                    return;
                }
                if !seen.insert(or) {
                    continue;
                }
                #[cfg(test)]
                OR_EXPANSIONS.set(OR_EXPANSIONS.get() + 1);
                for i in 0..Z3_get_app_num_args(ctx, or) {
                    if stopping() {
                        return;
                    }
                    let Some((app, op)) = application(ctx, Z3_get_app_arg(ctx, or, i)) else { continue };
                    if op == OR {
                        pending.push(app);
                    } else if let Some(other) = Comparison::strict(ctx, app, op, true) {
                        pairs.extend(self.comparison.pair(ctx, other));
                    }
                }
            }
        }
    }
}

/// 只去掉保持整个无符号值的扩展。
unsafe fn zero_base(ctx: Z3_context, mut node: Z3_ast) -> Z3_ast {
    while let Some((app, op)) = application(ctx, node) {
        if stopping() {
            break;
        }
        if op == DeclKind::ZERO_EXT as u32 {
            node = Z3_get_app_arg(ctx, app, 0);
        } else if op == DeclKind::CONCAT as u32 {
            let last = Z3_get_app_num_args(ctx, app) - 1;
            if !(0..last).all(|i| !stopping() && is_zero(ctx, Z3_get_app_arg(ctx, app, i))) {
                break;
            }
            node = Z3_get_app_arg(ctx, app, last);
        } else {
            break;
        }
    }
    node
}

unsafe fn is_zero(ctx: Z3_context, ast: Z3_ast) -> bool {
    let mut number = 0;
    is_bitvector_numeral(ctx, ast) && Z3_get_numeral_uint64(ctx, ast, &mut number) && number == 0
}

/// 去掉不影响所需低位的包装。
unsafe fn low_base(ctx: Z3_context, mut node: Z3_ast, bits: u32) -> Z3_ast {
    while let Some((app, op)) = application(ctx, node) {
        if stopping() {
            break;
        }
        let inner = if op == DeclKind::ZERO_EXT as u32 || op == DeclKind::SIGN_EXT as u32 {
            Z3_get_app_arg(ctx, app, 0)
        } else if op == DeclKind::CONCAT as u32 {
            Z3_get_app_arg(ctx, app, Z3_get_app_num_args(ctx, app) - 1)
        } else if let Some((inner, 0, _)) = extract_bitfield(ctx, node) {
            inner
        } else {
            break;
        };
        if bitvector_width(ctx, inner) < bits {
            break;
        }
        node = inner;
    }
    node
}

unsafe fn literal_power(ctx: Z3_context, node: Z3_ast) -> Option<u32> {
    if stopping() || !is_bitvector_numeral(ctx, node) {
        return None;
    }
    let mut number = 0u64;
    if Z3_get_numeral_uint64(ctx, node, &mut number) {
        return number.is_power_of_two().then(|| number.trailing_zeros());
    }
    if stopping() {
        return None;
    }
    let text = rewrite::Z3_get_numeral_binary_string(ctx, node);
    if stopping() {
        return None;
    }
    let binary = CStr::from_ptr(text).to_bytes();
    let power = binary[0] == b'1' && binary[1..].iter().all(|&bit| !stopping() && bit == b'0');
    (power && !stopping()).then(|| u32::try_from(binary.len() - 1).unwrap())
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in crate::smt) struct Overlap {
    start: Z3_ast,
    middle: Z3_ast,
    end: Z3_ast,
    step: Z3_ast,
    signed: bool,
}

impl Overlap {
    /// 严格夹逼成立所需的条件。恒假表示已找到局部反证。
    pub(in crate::smt) unsafe fn necessary_condition<'ctx>(
        self,
        context: &'ctx Context,
        leaves: &[(Z3_app, u32)],
        derived: &[Ast<'_>],
        guarded_leaves: &mut GuardedLeaves<'_, 'ctx>,
        domain_power: impl Fn(Z3_ast) -> Option<u32>,
    ) -> Option<Ast<'ctx>> {
        #[cfg(test)]
        PAIR_CHECKS.set(PAIR_CHECKS.get() + 1);
        let ctx = context.z3_ctx;
        let step = zero_base(ctx, self.step);
        let excluded = || Ast::mk_bool(context, false);
        let mut check = |term, condition: Option<Z3_ast>| {
            let term = zero_base(ctx, term);
            if stopping() {
                return None;
            }
            if is_zero(ctx, term) {
                return Some(excluded());
            }
            let power = literal_power(ctx, term);
            if stopping() {
                return None;
            }
            let bits = power.or_else(|| domain_power(term))?;
            let width = bitvector_width(ctx, self.step);
            if bits >= width - u32::from(self.signed) {
                return None;
            }
            if bits == 0 {
                return Some(excluded());
            }
            let aligned = |app| self.start_aligned(ctx, bits, app);
            let mut start_aligned = condition.is_some_and(|guard| self.alignment_guard(ctx, term, bits, guard));
            if !start_aligned {
                for ast in derived {
                    if stopping() {
                        return None;
                    }
                    if ast.rewrite_kind(DeclKind::EQ) && aligned(Z3_to_app(ctx, ast.z3_ast)) {
                        start_aligned = true;
                        break;
                    }
                }
            }
            if !start_aligned {
                for &(app, op) in leaves {
                    if stopping() {
                        return None;
                    }
                    if op == EQ && aligned(app) {
                        start_aligned = true;
                        break;
                    }
                }
            }
            if !start_aligned {
                start_aligned = zero_suffix_condition(context, self.start, bits, leaves)
                    .is_some_and(|condition| condition.get_bool_value() == Some(true));
            }
            if !start_aligned || stopping() {
                return None;
            }
            let aligned = zero_suffix_condition(context, self.middle, bits, leaves)?;
            let excluded_by_guard =
                aligned.get_bool_value() == Some(true) || self.guard_excluded(context, &aligned, guarded_leaves)?;
            if stopping() {
                return None;
            }
            Some(if excluded_by_guard { excluded() } else { aligned.mk_not() })
        };
        // 正步长回绕时右端点小于左端点。未回绕时，两个同余点之间
        // 的最小正距离至少为 2^bits，严格夹逼的宽度不超过这个距离。
        if let Some((app, ITE)) = application(ctx, step) {
            let guard = Z3_get_app_arg(ctx, app, 0);
            let yes = check(Z3_get_app_arg(ctx, app, 1), Some(guard));
            if stopping() {
                return None;
            }
            let no = check(Z3_get_app_arg(ctx, app, 2), None);
            if stopping() {
                return None;
            }
            match (yes, no) {
                (None, None) => None,
                (Some(yes), Some(no)) if yes.z3_ast == no.z3_ast => Some(yes),
                (yes, no) => {
                    let unconstrained = || Ast::mk_bool(context, true);
                    let mut condition = owned_ast(context, guard)
                        .ite(&yes.unwrap_or_else(unconstrained), &no.unwrap_or_else(unconstrained));
                    condition.simplify_small().then_some(condition)
                }
            }
        } else {
            check(step, None)
        }
    }

    unsafe fn start_aligned(&self, ctx: Z3_context, bits: u32, equality: Z3_app) -> bool {
        let Some((operand, constant, _)) = bitvector_constant_operand(ctx, equality) else { return false };
        if !is_zero(ctx, constant) || bitvector_width(ctx, operand) < bits {
            return false;
        }
        low_base(ctx, operand, bits) == low_base(ctx, self.start, bits)
    }

    unsafe fn alignment_guard(&self, ctx: Z3_context, step: Z3_ast, bits: u32, guard: Z3_ast) -> bool {
        let Some((app, EQ)) = application(ctx, guard) else { return false };
        let Some((_, dividend, divisor)) = zero_remainder_operands(ctx, app) else { return false };
        let step_bits = bits + 1;
        bitvector_width(ctx, divisor) >= step_bits
            && bitvector_width(ctx, step) >= step_bits
            && bitvector_width(ctx, dividend) >= bits
            && low_base(ctx, divisor, step_bits) == low_base(ctx, step, step_bits)
            && low_base(ctx, dividend, bits) == low_base(ctx, self.start, bits)
    }
}

/// 从保留低位的运算向下传播零后缀要求。位移量只需保留能索引结果的低位。
unsafe fn structural_suffix_zero(ctx: &Context, term: Z3_ast, bits: u32) -> bool {
    use DeclKind::*;
    let z3 = ctx.z3_ctx;
    let mut pending = vec![(term, bits)];
    let mut seen = AHashSet::new();
    while let Some((term, bits)) = pending.pop() {
        if stopping() {
            return false;
        }
        if bits == 0 || !seen.insert((term, bits)) {
            continue;
        }
        let bits = bits.min(bitvector_width(z3, term));
        let term = low_base(z3, term, bits);
        let Some((app, op)) = application(z3, term) else { return false };
        let arg = |i| Z3_get_app_arg(z3, app, i);
        let count = || Z3_get_app_num_args(z3, app);
        match op {
            op if op == BNUM as u32 => {
                if stopping() {
                    return false;
                }
                let text = rewrite::Z3_get_numeral_binary_string(z3, term);
                if stopping() {
                    return false;
                }
                let binary = CStr::from_ptr(text).to_bytes();
                if binary.iter().rev().take(bits as usize).any(|&bit| stopping() || bit != b'0') || stopping() {
                    return false;
                }
            }
            op if op == ITE as u32 => pending.extend([(arg(1), bits), (arg(2), bits)]),
            op if op == CONCAT as u32 => {
                let mut remaining = bits;
                for i in (0..count()).rev() {
                    if stopping() {
                        return false;
                    }
                    let child = arg(i);
                    let take = remaining.min(bitvector_width(z3, child));
                    pending.push((child, take));
                    remaining -= take;
                    if remaining == 0 {
                        break;
                    }
                }
            }
            op if op == ZERO_EXT as u32 || op == SIGN_EXT as u32 => pending.push((arg(0), bits)),
            op if [BADD, BSUB, BOR, BXOR].iter().any(|&kind| op == kind as u32) => {
                for i in 0..count() {
                    if stopping() {
                        return false;
                    }
                    pending.push((arg(i), bits));
                }
            }
            op if op == BMUL as u32 && count() == 2 => {
                let Some((value, factor, _)) = bitvector_constant_operand(z3, app) else { return false };
                if is_zero(z3, factor) {
                    continue;
                }
                let Some(zeros) = literal_power(z3, factor) else { return false };
                pending.push((value, bits.saturating_sub(zeros)));
            }
            op if op == BSHL as u32 => {
                let width = bitvector_width(z3, term);
                let count_bits = (u32::BITS - (width - 1).leading_zeros()).max(1);
                let mut count = owned_ast(ctx, arg(1)).extract(count_bits - 1, 0);
                if !count.simplify_small() || !is_bitvector_numeral(z3, count.z3_ast) {
                    return false;
                }
                let mut amount = 0;
                assert!(Z3_get_numeral_uint64(z3, count.z3_ast, &mut amount));
                // 截掉的高位若有 1，实际位移量已不小于整个结果的位宽。
                pending.push((arg(0), bits.saturating_sub(u32::try_from(amount).unwrap())));
            }
            _ => return false,
        }
    }
    true
}

/// 返回足以使低位为零的条件。守卫未被前缀固定时，保留使低位为零的臂。
unsafe fn zero_suffix_condition<'ctx>(
    ctx: &'ctx Context,
    term: Z3_ast,
    bits: u32,
    leaves: &[(Z3_app, u32)],
) -> Option<Ast<'ctx>> {
    let always = || Ast::mk_bool(ctx, true);
    let structural = structural_suffix_zero(ctx, term, bits);
    if stopping() {
        return None;
    }
    if structural {
        return Some(always());
    }
    let z3 = ctx.z3_ctx;
    let value = owned_ast(ctx, term);
    let mut suffix = if bits < bitvector_width(z3, term) { value.extract(bits - 1, 0) } else { value };
    if !suffix.simplify_small() || stopping() {
        return None;
    }
    if is_bitvector_numeral(z3, suffix.z3_ast) {
        return is_zero(z3, suffix.z3_ast).then(always);
    }
    // 截取后只为同一个守卫的两臂代入布尔值。同一守卫的多次出现必须同步取值。
    let mut pending = vec![suffix.z3_ast];
    let mut seen = AHashSet::new();
    let mut guard = None;
    while let Some(node) = pending.pop() {
        if stopping() {
            return None;
        }
        if !seen.insert(node) {
            continue;
        }
        let Some((app, op)) = application(z3, node) else { continue };
        let start = u32::from(op == ITE);
        if op == ITE {
            let condition = Z3_get_app_arg(z3, app, 0);
            if guard.replace(condition).is_some_and(|previous| previous != condition) {
                return None;
            }
        }
        for i in start..Z3_get_app_num_args(z3, app) {
            if stopping() {
                return None;
            }
            pending.push(Z3_get_app_arg(z3, app, i));
        }
    }
    let guard = guard?;
    let mut known = None;
    for &(app, op) in leaves {
        if stopping() {
            return None;
        }
        if let Some(truth) = guard_value(z3, guard, app, op) {
            known = Some(truth);
            break;
        }
    }
    if stopping() {
        return None;
    }
    let branch_zero = |truth| {
        if stopping() {
            return false;
        }
        let numeral = Ast::mk_bool(ctx, truth);
        suffix
            .substitute_many(&[guard], &[numeral.z3_ast])
            .is_some_and(|mut branch| branch.simplify_small() && !stopping() && is_zero(z3, branch.z3_ast))
    };
    if let Some(truth) = known {
        return branch_zero(truth).then(always);
    }
    let branches = (branch_zero(false), branch_zero(true));
    if stopping() {
        return None;
    }
    match branches {
        (true, true) => Some(always()),
        (true, false) => Some(owned_ast(ctx, guard).mk_not()),
        (false, true) => Some(owned_ast(ctx, guard)),
        (false, false) => None,
    }
}

/// 从确定的布尔选择或包含目标位段的相等式读取守卫值。
unsafe fn guard_value(ctx: Z3_context, guard: Z3_ast, mut app: Z3_app, mut op: u32) -> Option<bool> {
    let mut truth = true;
    loop {
        if stopping() {
            return None;
        }
        if Z3_app_to_ast(ctx, app) == guard {
            return Some(truth);
        }
        match op {
            NOT => truth = !truth,
            ITE => {
                let yes = Z3_get_bool_value(ctx, Z3_get_app_arg(ctx, app, 1));
                let no = Z3_get_bool_value(ctx, Z3_get_app_arg(ctx, app, 2));
                if yes == Z3_L_UNDEF || no == Z3_L_UNDEF || yes == no {
                    return None;
                }
                truth ^= yes == Z3_L_FALSE;
            }
            _ => break,
        }
        (app, op) = application(ctx, Z3_get_app_arg(ctx, app, 0))?;
    }
    if op != EQ || !truth {
        return None;
    }
    let (guard_app, EQ) = application(ctx, guard)? else { return None };
    let (value, known, _) = bitvector_constant_operand(ctx, app)?;
    let (bitfield, expected, _) = bitvector_constant_operand(ctx, guard_app)?;
    let (base, lo, hi) = extract_bitfield(ctx, value)?;
    let (guard_base, guard_lo, guard_hi) = extract_bitfield(ctx, bitfield)?;
    let low = lo.max(guard_lo);
    let high = hi.min(guard_hi);
    if base != guard_base || low > high {
        return None;
    }
    let read = |node| {
        if stopping() {
            return None;
        }
        let text = rewrite::Z3_get_numeral_binary_string(ctx, node);
        if stopping() {
            return None;
        }
        let digits = CStr::from_ptr(text).to_bytes();
        if stopping() {
            return None;
        }
        let value = BigUint::parse_bytes(digits, 2).expect("位向量字面量必须是二进制整数");
        (!stopping()).then_some(value)
    };
    let known = read(known)?;
    let expected = read(expected)?;
    let mask = (BigUint::from(1u8) << (high - low + 1)) - 1u8;
    if stopping() {
        return None;
    }
    let left = (known >> (low - lo)) & &mask;
    if stopping() {
        return None;
    }
    let right = (expected >> (low - guard_lo)) & mask;
    if stopping() {
        return None;
    }
    let equal = left == right;
    if stopping() {
        return None;
    }
    if !equal {
        Some(false)
    } else {
        (lo <= guard_lo && guard_hi <= hi).then_some(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::smt::finite_domain::singleton::{boolean_proof_assumptions, SingletonOutcome};

    #[test]
    fn shared_negated_disjunctions_expand_once_and_check_each_overlap_once() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let start = solver.declare_bitvector(8, info);
        let middle = solver.declare_bitvector(8, info);
        let step = solver.declare_bitvector(8, info);
        let start = solver.translate_exp(&Exp::Var(start));
        let middle = solver.translate_exp(&Exp::Var(middle));
        let step = solver.translate_exp(&Exp::Var(step));
        let end = start.mk_bvadd(&step);
        let goal = start.mk_bvult(&middle);
        let target = OverlapTarget::new(&goal).unwrap();
        let mut boolean = || {
            let sym = solver.declare_const(smtlib::Ty::Bool, info);
            solver.translate_exp(&Exp::Var(sym))
        };
        // 两个比较在否定后都表示 middle < end。
        let shared = middle.mk_bvuge(&end).mk_or(&end.mk_bvule(&middle)).mk_or(&boolean()).mk_or(&boolean());
        let premise = shared
            .mk_or(&boolean())
            .mk_not()
            .mk_and(&shared.mk_or(&boolean()).mk_not())
            .mk_and(&shared.mk_or(&boolean()).mk_not())
            .mk_and(&shared.mk_or(&boolean()).mk_not());

        OR_EXPANSIONS.set(0);
        PAIR_CHECKS.set(0);
        let outcome = boolean_proof_assumptions(&ctx, [premise.z3_ast], Some(&target));
        assert!(matches!(outcome, SingletonOutcome::Assumptions(assumptions) if assumptions.is_empty()));
        // 共享项三个析取节点，四个外层析取各有一个节点。
        assert_eq!((OR_EXPANSIONS.get(), PAIR_CHECKS.get()), (7, 1));
    }
}
