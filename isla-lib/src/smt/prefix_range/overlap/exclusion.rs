//! 从条件不相交断言排除严格夹逼的必要守卫。
use super::*;
use ahash::AHashMap;

const AND_MASK: u32 = DeclKind::BAND as u32;
const COMPLEMENT: u32 = DeclKind::BNOT as u32;
const ADD: u32 = DeclKind::BADD as u32;

#[cfg(test)]
thread_local! {
    static GUARD_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(in crate::smt) struct GuardedLeaves<'leaves, 'ctx> {
    leaves: &'leaves [Z3_app],
    facts: AHashMap<Z3_app, GuardFact<'ctx>>,
}

impl<'leaves, 'ctx> GuardedLeaves<'leaves, 'ctx> {
    pub(in crate::smt) fn new(leaves: &'leaves [Z3_app]) -> Self {
        Self { leaves, facts: AHashMap::new() }
    }
}

struct GuardFact<'ctx> {
    equality: Ast<'ctx>,
    truth: AHashMap<Z3_ast, (Option<bool>, Ast<'ctx>)>,
    intervals: [Option<IntervalIndex<'ctx>>; 2],
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum End {
    Exact(Z3_ast),
    Step(Z3_ast),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct IntervalKey {
    middle: Z3_ast,
    scale: u32,
    width: u32,
    start: Z3_ast,
    end: End,
}

#[derive(Default)]
struct IntervalIndex<'ctx> {
    raw: AHashSet<IntervalKey>,
    simplified: AHashSet<IntervalKey>,
    retained: Vec<Ast<'ctx>>,
}

impl<'ctx> IntervalIndex<'ctx> {
    unsafe fn build(
        context: &'ctx Context,
        leaves: &[Z3_app],
        fact: &mut GuardFact<'ctx>,
        signed: bool,
    ) -> Option<Self> {
        let ctx = context.z3_ctx;
        let mut index = Self::default();
        for &leaf in leaves {
            if stopping() {
                return None;
            }
            let Some((lhs, rhs)) = disjoint_comparisons(context, Z3_app_to_ast(ctx, leaf), fact, signed) else {
                continue;
            };
            for ((end, lower), (upper, start)) in [(lhs, rhs), (rhs, lhs)] {
                if stopping() {
                    return None;
                }
                let width = bitvector_width(ctx, end);
                if bitvector_width(ctx, start) != width {
                    continue;
                }
                let Some((middle, scale)) = mask_interval_value(context, lower, upper, signed, fact) else {
                    continue;
                };
                let step = if let Some((sum, ADD)) =
                    application(ctx, end).filter(|&(app, _)| Z3_get_app_num_args(ctx, app) == 2)
                {
                    let lhs = Z3_get_app_arg(ctx, sum, 0);
                    let rhs = Z3_get_app_arg(ctx, sum, 1);
                    [(lhs, rhs), (rhs, lhs)]
                        .into_iter()
                        .find_map(|(base, step)| (base == start).then(|| End::Step(zero_base(ctx, step))))
                } else {
                    None
                };
                let raw_start = zero_base(ctx, start);
                let simplified_start = simplified(context, start);
                let normalized = simplified_start.as_ref().map(|start| zero_base(ctx, start.z3_ast));
                for end in [Some(End::Exact(end)), step].into_iter().flatten() {
                    let key = IntervalKey { middle: middle.z3_ast, scale, width, start: raw_start, end };
                    index.raw.insert(key);
                    if let Some(start) = normalized {
                        index.simplified.insert(IntervalKey { start, ..key });
                    }
                }
                // 查找键引用化简后的节点，由索引持有对应 AST。
                index.retained.push(middle);
                index.retained.extend(simplified_start);
            }
        }
        (!stopping()).then_some(index)
    }
}

impl Overlap {
    pub(super) unsafe fn guard_excluded<'ctx>(
        &self,
        context: &'ctx Context,
        aligned: &Ast<'_>,
        guarded: &mut GuardedLeaves<'_, 'ctx>,
    ) -> Option<bool> {
        if stopping() {
            return None;
        }
        let ctx = context.z3_ctx;
        if guarded.leaves.is_empty() {
            return Some(false);
        }
        let Some((not, NOT)) = application(ctx, aligned.z3_ast) else { return Some(false) };
        let guard = Z3_get_app_arg(ctx, not, 0);
        let Some((equality, EQ)) = application(ctx, guard) else { return Some(false) };
        if bitvector_constant_operand(ctx, equality).is_none() {
            return Some(false);
        }
        let Some((middle, scale)) = scaled(ctx, self.middle) else { return (!stopping()).then_some(false) };
        let fact = guarded.facts.entry(equality).or_insert_with(|| GuardFact {
            equality: owned_ast(context, guard),
            truth: AHashMap::new(),
            intervals: [None, None],
        });
        let Some(middle) = selected_value(context, middle, fact) else { return (!stopping()).then_some(false) };
        // 各配对共用同一前提下解析出的区间。按端点和步长索引，重复查询无需扫描条件断言。
        let signed = usize::from(self.signed);
        if fact.intervals[signed].is_none() {
            fact.intervals[signed] = Some(IntervalIndex::build(context, guarded.leaves, fact, self.signed)?);
        }
        let intervals = fact.intervals[signed].as_ref().unwrap();
        let width = bitvector_width(ctx, self.end);
        let ends = [End::Exact(self.end), End::Step(zero_base(ctx, self.step))];
        let key = |start, end| IntervalKey { middle: middle.z3_ast, scale, width, start, end };
        if stopping() {
            return None;
        }
        if ends.iter().any(|&end| intervals.raw.contains(&key(self.start, end))) {
            return Some(true);
        }
        let matches = !intervals.simplified.is_empty()
            && simplified(context, self.start).is_some_and(|start| {
                let start = zero_base(ctx, start.z3_ast);
                ends.iter().any(|&end| intervals.simplified.contains(&key(start, end)))
            });
        (!stopping()).then_some(matches)
    }
}

unsafe fn simplified(context: &Context, term: Z3_ast) -> Option<Ast<'_>> {
    if stopping() {
        return None;
    }
    let mut value = owned_ast(context, term);
    (value.simplify_small() && !stopping()).then_some(value)
}

unsafe fn scaled(ctx: Z3_context, term: Z3_ast) -> Option<(Z3_ast, u32)> {
    let (app, op) = application(ctx, term)?;
    if op == DeclKind::BMUL as u32 && Z3_get_app_num_args(ctx, app) == 2 {
        let (operand, factor, _) = bitvector_constant_operand(ctx, app)?;
        Some((zero_base(ctx, operand), literal_power(ctx, factor)?))
    } else {
        Some((zero_base(ctx, term), 0))
    }
}

/// 按前提缓存每个守卫的判定。条件已确定时只访问被选中的臂。
unsafe fn truth_under<'ctx>(context: &'ctx Context, root: Z3_ast, fact: &mut GuardFact<'ctx>) -> Option<bool> {
    enum Visit {
        Enter(Z3_ast),
        Negate(Z3_ast),
        Select(Z3_ast, Z3_app),
        Record(Z3_ast),
    }

    let ctx = context.z3_ctx;
    let equality = Z3_to_app(ctx, fact.equality.z3_ast);
    let mut pending = vec![Visit::Enter(root)];
    let mut value = None;
    while let Some(visit) = pending.pop() {
        if stopping() {
            return None;
        }
        let term = match visit {
            Visit::Enter(term) => {
                if let Some(&(cached, _)) = fact.truth.get(&term) {
                    value = cached;
                    continue;
                }
                #[cfg(test)]
                GUARD_VISITS.set(GUARD_VISITS.get() + 1);
                value = guard_value(ctx, term, equality, EQ);
                if stopping() {
                    return None;
                }
                if value.is_none() {
                    match application(ctx, term) {
                        Some((app, op @ (NOT | ITE))) => {
                            let resume = if op == NOT { Visit::Negate(term) } else { Visit::Select(term, app) };
                            pending.push(resume);
                            pending.push(Visit::Enter(Z3_get_app_arg(ctx, app, 0)));
                            continue;
                        }
                        Some(_) => {
                            value = match Z3_get_bool_value(ctx, term) {
                                Z3_L_TRUE => Some(true),
                                Z3_L_FALSE => Some(false),
                                _ => None,
                            };
                        }
                        None => (),
                    }
                }
                term
            }
            Visit::Negate(term) => {
                value = value.map(|truth| !truth);
                term
            }
            Visit::Select(term, app) => {
                if let Some(condition) = value {
                    pending.push(Visit::Record(term));
                    pending.push(Visit::Enter(Z3_get_app_arg(ctx, app, if condition { 1 } else { 2 })));
                    continue;
                }
                term
            }
            Visit::Record(term) => term,
        };
        // 化简可能生成新的守卫；缓存持有引用，避免节点释放后地址被重用。
        fact.truth.insert(term, (value, owned_ast(context, term)));
    }
    value
}

unsafe fn disjoint_comparisons<'ctx>(
    context: &'ctx Context,
    mut term: Z3_ast,
    fact: &mut GuardFact<'ctx>,
    signed: bool,
) -> Option<((Z3_ast, Z3_ast), (Z3_ast, Z3_ast))> {
    let ctx = context.z3_ctx;
    let comparison = |term| {
        use DeclKind::*;
        let (app, op) = application(ctx, term)?;
        let (le, ge) = if signed { (SLEQ, SGEQ) } else { (ULEQ, UGEQ) };
        if op != le as u32 && op != ge as u32 {
            return None;
        }
        let index = u32::from(op == ge as u32);
        Some((Z3_get_app_arg(ctx, app, index), Z3_get_app_arg(ctx, app, 1 - index)))
    };
    let mut remaining = 32;
    while remaining != 0 && !stopping() {
        remaining -= 1;
        let (app, op) = application(ctx, term)?;
        let arg = |i| Z3_get_app_arg(ctx, app, i);
        if op == OR && Z3_get_app_num_args(ctx, app) == 2 {
            return Some((comparison(arg(0))?, comparison(arg(1))?));
        }
        if op != ITE {
            return None;
        }
        let truth = truth_under(context, arg(0), fact);
        if stopping() {
            return None;
        }
        if let Some(truth) = truth {
            term = arg(if truth { 1 } else { 2 });
        } else if Z3_get_bool_value(ctx, arg(1)) == Z3_L_TRUE {
            if Z3_get_bool_value(ctx, arg(2)) == Z3_L_FALSE {
                term = arg(0);
            } else {
                return Some((comparison(arg(0))?, comparison(arg(2))?));
            }
        } else {
            return None;
        }
    }
    None
}

unsafe fn selected_value<'ctx>(context: &'ctx Context, term: Z3_ast, fact: &mut GuardFact<'ctx>) -> Option<Ast<'ctx>> {
    let ctx = context.z3_ctx;
    let value = simplified(context, term)?;
    if let Some((app, ITE)) = application(ctx, value.z3_ast) {
        let truth = truth_under(context, Z3_get_app_arg(ctx, app, 0), fact)?;
        if stopping() {
            return None;
        }
        Some(value.rewrite_child(app, if truth { 1 } else { 2 }))
    } else {
        Some(value)
    }
}

/// 若 l = x & ~m，且 u = l + m + 1，则 l <= x < u。
/// l 与 m 的置位互不相交，其和等于 x | m。扩宽后再缩放，保证比较不回绕。
unsafe fn mask_interval_value<'ctx>(
    context: &'ctx Context,
    lower: Z3_ast,
    upper: Z3_ast,
    signed: bool,
    fact: &mut GuardFact<'ctx>,
) -> Option<(Ast<'ctx>, u32)> {
    let ctx = context.z3_ctx;
    let width = bitvector_width(ctx, upper);
    let (Some((lower, low_scale)), Some((upper, high_scale))) = (scaled(ctx, lower), scaled(ctx, upper)) else {
        return None;
    };
    if low_scale != high_scale {
        return None;
    }
    let (app, AND_MASK) = application(ctx, lower)? else { return None };
    if Z3_get_app_num_args(ctx, app) != 2 {
        return None;
    }
    let a = Z3_get_app_arg(ctx, app, 0);
    let b = Z3_get_app_arg(ctx, app, 1);
    let (x, mask) = match (application(ctx, a), application(ctx, b)) {
        (Some((not, COMPLEMENT)), _) => (b, Z3_get_app_arg(ctx, not, 0)),
        (_, Some((not, COMPLEMENT))) => (a, Z3_get_app_arg(ctx, not, 0)),
        _ => return None,
    };
    let source_width = bitvector_width(ctx, x);
    // 缩放前，右端点最大可达 2^source_width。
    if source_width.saturating_add(low_scale) >= width - u32::from(signed) {
        return None;
    }
    let sum_width = bitvector_width(ctx, upper);
    if sum_width <= source_width {
        return None;
    }
    let mut todo = vec![upper];
    let mut count = 0;
    let mut has_lower = false;
    let mut has_mask = false;
    let mut has_one = false;
    while let Some(term) = todo.pop() {
        if stopping() {
            return None;
        }
        if let Some((app, ADD)) = application(ctx, term) {
            let arity = Z3_get_app_num_args(ctx, app);
            if count + todo.len() + arity as usize > 3 {
                return None;
            }
            todo.extend((0..arity).map(|i| Z3_get_app_arg(ctx, app, i)));
            continue;
        }
        count += 1;
        let base = zero_base(ctx, term);
        if base == lower && !has_lower {
            has_lower = true;
        } else if base == mask && !has_mask {
            has_mask = true;
        } else if !has_one
            && (literal_power(ctx, base) == Some(0)
                || extract_bitfield(ctx, base).is_some_and(|(inner, _, _)| is_bitvector_numeral(ctx, inner))
                    && simplified(context, base).is_some_and(|value| literal_power(ctx, value.z3_ast) == Some(0)))
        {
            has_one = true;
        } else {
            return None;
        }
    }
    if has_lower && has_mask && has_one {
        Some((selected_value(context, x, fact)?, low_scale))
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_guard_chain_is_visited_once_across_top_level_ites() {
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&context);
        let word = solver.declare_bitvector(8, info);
        let word = solver.translate_exp(&Exp::Var(word));
        let fact = word.mk_eq(&Ast::mk_bv_u64(&context, 8, 0));
        let no = Ast::mk_bool(&context, false);
        let yes = Ast::mk_bool(&context, true);
        let mut chain = fact.clone();
        for _ in 0..4096 {
            chain = chain.ite(&yes, &no);
        }
        GUARD_VISITS.set(0);
        unsafe {
            let mut fact = GuardFact { equality: fact, truth: AHashMap::new(), intervals: [None, None] };
            for value in 1..=4 {
                let bound = Ast::mk_bv_u64(&context, 8, value);
                let disjoint = word.mk_bvule(&bound).mk_or(&bound.mk_bvule(&word));
                let guard = fact.equality.ite(&chain, &disjoint);
                let leaf = guard.ite(&disjoint, &yes);
                assert_eq!(
                    disjoint_comparisons(&context, leaf.z3_ast, &mut fact, false),
                    Some(((word.z3_ast, bound.z3_ast), (bound.z3_ast, word.z3_ast)))
                );
            }
        }
        // 4096 个共享条件、一个前提等式、一个恒真分支和四个外层守卫各访问一次。
        assert_eq!(GUARD_VISITS.get(), 4102);
    }
}
