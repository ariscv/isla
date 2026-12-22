//! 在有符号整数区间内证明位向量算术的结果位宽，再用模运算重建低位。
use super::{
    application, bitvector_width, extract_bitfield, sign_extension_base, sort_kind_raw, Ast, Context, Sort, SortKind,
    Z3_app, Z3_ast, Z3_context, Z3_dec_ref, Z3_get_app_arg, Z3_get_app_num_args, Z3_get_numeral_string,
    Z3_get_numeral_uint64, Z3_get_sort, Z3_inc_ref, Z3_is_app,
};
use crate::smt::finite_domain::singleton::{self, DivisorDomains};
use crate::smt::witness_shadow::owned_ast;
use crate::smt::z3_timeout::rewrite_stopped as stopping;
use ahash::AHashMap;
use num_bigint::{BigInt, Sign};
use std::ffi::{CStr, CString};

use crate::smt::decl_kind::{
    self, BADD as ADD, BMUL as MUL, BNEG as NEG, BSUB as SUB, EQ, ITE, SGEQ as SGE, SGT, SLEQ as SLE, SLT, UGEQ as UGE,
    UGT, ULEQ as ULE, ULT,
};

// 键和值都持有原生引用，以免 Z3 回收并复用地址。相同的键和值共用一个引用。
#[derive(Default)]
pub(in crate::smt) struct LoweredTerms(AHashMap<Z3_ast, Z3_ast>);

impl LoweredTerms {
    #[cfg(has_bitwuzla)]
    pub(in crate::smt) fn submitted(&self, original: Z3_ast) -> Z3_ast {
        self.0.get(&original).copied().unwrap_or(original)
    }

    pub(in crate::smt) fn clear(&mut self, z3: Z3_context) {
        for (input, output) in self.0.drain() {
            unsafe {
                if output != input {
                    Z3_dec_ref(z3, output);
                }
                Z3_dec_ref(z3, input);
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Shape {
    Opaque,
    Literal,
    Extend { base: Z3_ast, signed: bool },
    ZeroPrefix { suffix_width: u32 },
    Operation { app: Z3_app, kind: u32, first: u32, arity: u32 },
}

impl Shape {
    unsafe fn of(z3: Z3_context, node: Z3_ast) -> Self {
        let Some((app, kind)) = application(z3, node) else { return Self::Opaque };
        let arg = |i| Z3_get_app_arg(z3, app, i);
        match kind {
            decl_kind::BNUM => Self::Literal,
            decl_kind::ZERO_EXT => Self::Extend { base: arg(0), signed: false },
            decl_kind::SIGN_EXT => Self::Extend { base: arg(0), signed: true },
            decl_kind::CONCAT => {
                let prefix = arg(0);
                let arity = Z3_get_app_num_args(z3, app);
                let mut value = 0;
                if super::is_bitvector_numeral(z3, prefix)
                    && Z3_get_numeral_uint64(z3, prefix, &mut value)
                    && value == 0
                {
                    if arity == 2 {
                        return Self::Extend { base: arg(1), signed: false };
                    }
                    return Self::ZeroPrefix { suffix_width: bitvector_width(z3, node) - bitvector_width(z3, prefix) };
                }
                if let Some((base, Some(bit))) = sign_extension_base(z3, node) {
                    let top = bitvector_width(z3, base) - 1;
                    let (source, sign_index) =
                        extract_bitfield(z3, base).map_or((base, top), |(source, _, hi)| (source, hi));
                    let field = extract_bitfield(z3, bit);
                    if (top == 0 && base == bit)
                        || field == Some((base, top, top))
                        || field == Some((source, sign_index, sign_index))
                    {
                        return Self::Extend { base, signed: true };
                    }
                }
                Self::Opaque
            }
            ADD | SUB | NEG | ITE => {
                Self::Operation { app, kind, first: u32::from(kind == ITE), arity: Z3_get_app_num_args(z3, app) }
            }
            MUL if Z3_get_app_num_args(z3, app) == 2
                && (super::is_bitvector_numeral(z3, arg(0)) || super::is_bitvector_numeral(z3, arg(1))) =>
            {
                Self::Operation { app, kind, first: 0, arity: 2 }
            }
            _ => Self::Opaque,
        }
    }

    fn children(self, z3: Z3_context) -> impl Iterator<Item = Z3_ast> {
        let (base, app, range) = match self {
            Self::Extend { base, .. } => (Some(base), std::ptr::null_mut(), 0..0),
            Self::Operation { app, first, arity, .. } => (None, app, first..arity),
            _ => (None, std::ptr::null_mut(), 0..0),
        };
        base.into_iter().chain(range.map(move |i| unsafe { Z3_get_app_arg(z3, app, i) }))
    }
}

// 区间描述当前位宽下的有符号取值。None 表示该位宽的任意位模式。
struct Bounds {
    min: BigInt,
    max: BigInt,
}

fn power_of_two(exponent: u32) -> BigInt {
    BigInt::from(1u8) << exponent
}

impl Bounds {
    fn full(width: u32, signed: bool) -> Self {
        let limit = power_of_two(width - u32::from(signed));
        let min = if signed { -&limit } else { BigInt::default() };
        Self { min, max: limit - 1u8 }
    }

    fn nonnegative(&self) -> bool {
        self.min.sign() != Sign::Minus
    }

    fn width(&self, signed: bool) -> u64 {
        if signed {
            let negative_bits = if self.nonnegative() { 0 } else { (!&self.min).bits() };
            let positive_bits = if self.max.sign() == Sign::Minus { 0 } else { self.max.bits() };
            negative_bits.max(positive_bits) + 1
        } else {
            assert!(self.nonnegative());
            self.max.bits().max(1)
        }
    }
}

struct Node {
    shape: Shape,
    bounds: Option<Bounds>,
}

#[derive(Default)]
pub(in crate::smt) struct Analysis<'ctx> {
    nodes: AHashMap<Z3_ast, Node>,
    projections: AHashMap<u32, AHashMap<Z3_ast, Ast<'ctx>>>,
}

impl<'ctx> Analysis<'ctx> {
    unsafe fn shape(&self, z3: Z3_context, node: Z3_ast) -> Shape {
        self.nodes.get(&node).map_or_else(|| Shape::of(z3, node), |entry| entry.shape)
    }

    unsafe fn visit(&mut self, z3: Z3_context, root: Z3_ast, shape: Shape) -> Option<&Bounds> {
        if self.nodes.contains_key(&root) {
            return self.nodes[&root].bounds.as_ref();
        }
        let mut pending = vec![(root, Some(shape), false)];
        while let Some((node, shape, ready)) = pending.pop() {
            if stopping() {
                return None;
            }
            if self.nodes.contains_key(&node) {
                continue;
            }
            let shape = shape.unwrap_or_else(|| Shape::of(z3, node));
            if ready || matches!(shape, Shape::Opaque | Shape::Literal | Shape::ZeroPrefix { .. }) {
                let bounds = self.bounds(z3, node, shape);
                self.nodes.insert(node, Node { shape, bounds });
            } else {
                pending.push((node, Some(shape), true));
                pending.extend(shape.children(z3).map(|child| (child, None, false)));
            }
        }
        self.nodes[&root].bounds.as_ref()
    }

    unsafe fn bounds(&self, z3: Z3_context, node: Z3_ast, shape: Shape) -> Option<Bounds> {
        let width = || bitvector_width(z3, node);
        let bounds = match shape {
            Shape::Opaque => return None,
            Shape::Literal => {
                let text = CStr::from_ptr(Z3_get_numeral_string(z3, node)).to_bytes();
                let mut value = BigInt::parse_bytes(text, 10).expect("位向量字面量必须可解析");
                if value.bits() == u64::from(width()) {
                    value -= power_of_two(width());
                }
                return Some(Bounds { min: value.clone(), max: value });
            }
            Shape::Extend { base, signed } => {
                let source_width = bitvector_width(z3, base);
                match self.nodes[&base].bounds.as_ref() {
                    Some(base) if signed || base.nonnegative() => {
                        Bounds { min: base.min.clone(), max: base.max.clone() }
                    }
                    Some(base) if base.max.sign() == Sign::Minus => {
                        let offset = power_of_two(source_width);
                        Bounds { min: &base.min + &offset, max: &base.max + &offset }
                    }
                    _ => Bounds::full(source_width, signed),
                }
            }
            Shape::ZeroPrefix { suffix_width } => Bounds::full(suffix_width, false),
            Shape::Operation { kind, .. } => {
                let mut children = shape.children(z3).map(|child| self.nodes[&child].bounds.as_ref());
                let left = children.next().unwrap()?;
                if kind == NEG {
                    Bounds { min: -&left.max, max: -&left.min }
                } else {
                    let right = children.next().unwrap()?;
                    match kind {
                        ADD => {
                            let mut sum = Bounds { min: &left.min + &right.min, max: &left.max + &right.max };
                            for term in children {
                                let term = term?;
                                sum.min += &term.min;
                                sum.max += &term.max;
                            }
                            sum
                        }
                        SUB => Bounds { min: &left.min - &right.max, max: &left.max - &right.min },
                        MUL => {
                            let [first, second] = if left.min == left.max { [left, right] } else { [right, left] };
                            debug_assert_eq!(first.min, first.max);
                            let min = &first.min * &second.min;
                            let max = &first.min * &second.max;
                            if first.nonnegative() {
                                Bounds { min, max }
                            } else {
                                Bounds { min: max, max: min }
                            }
                        }
                        ITE => Bounds {
                            min: std::cmp::min(&left.min, &right.min).clone(),
                            max: std::cmp::max(&left.max, &right.max).clone(),
                        },
                        _ => unreachable!(),
                    }
                }
            }
        };
        // 若数学结果可能跨越原位宽的符号边界，整数区间不能直接代表模运算结果。
        (bounds.width(true) <= u64::from(width())).then_some(bounds)
    }

    /// 低 k 位投影与模 2^k 的算术及选择可交换。保留选择条件与所有共享子项。
    unsafe fn project<const N: usize>(
        &mut self,
        ctx: &'ctx Context,
        roots: [Z3_ast; N],
        width: u32,
    ) -> Option<[Ast<'ctx>; N]> {
        let z3 = ctx.z3_ctx;
        let outputs = self.projections.entry(width).or_default();
        let mut pending = roots.map(|node| (node, false)).to_vec();
        while let Some((node, ready)) = pending.pop() {
            if stopping() {
                return None;
            }
            if outputs.contains_key(&node) {
                continue;
            }
            if bitvector_width(z3, node) == width {
                outputs.insert(node, owned_ast(ctx, node));
                continue;
            }
            let shape = self.nodes[&node].shape;
            let output = match shape {
                Shape::Extend { base, signed } => {
                    let source_width = bitvector_width(z3, base);
                    if source_width < width {
                        let base = owned_ast(ctx, base);
                        if signed {
                            base.sign_extend(width - source_width)
                        } else {
                            base.zero_extend(width - source_width)
                        }
                    } else if ready {
                        Ast::clone(&outputs[&base])
                    } else {
                        pending.push((node, true));
                        pending.push((base, false));
                        continue;
                    }
                }
                Shape::Operation { app, kind, .. } if ready => {
                    let mut children = shape.children(z3).map(|child| &outputs[&child]);
                    let left = children.next().unwrap();
                    match kind {
                        ADD => {
                            children.try_fold(left.clone(), |sum, term| (!stopping()).then(|| sum.mk_bvadd(term)))?
                        }
                        SUB => left.mk_bvsub(children.next().unwrap()),
                        MUL => {
                            let right = children.next().unwrap();
                            owned_ast(ctx, super::Z3_mk_bvmul(z3, left.z3_ast, right.z3_ast))
                        }
                        NEG => left.mk_bvneg(),
                        ITE => owned_ast(
                            ctx,
                            super::Z3_mk_ite(
                                z3,
                                Z3_get_app_arg(z3, app, 0),
                                left.z3_ast,
                                children.next().unwrap().z3_ast,
                            ),
                        ),
                        _ => unreachable!(),
                    }
                }
                Shape::Operation { .. } => {
                    pending.push((node, true));
                    pending.extend(shape.children(z3).map(|child| (child, false)));
                    continue;
                }
                Shape::Literal => {
                    let value = &self.nodes[&node].bounds.as_ref().unwrap().min & (power_of_two(width) - 1u8);
                    if let Ok(value) = u64::try_from(&value) {
                        Ast::mk_bv_u64(ctx, width, value)
                    } else {
                        let decimal = CString::new(value.to_str_radix(10)).unwrap();
                        let sort = Sort::bitvec(ctx, width);
                        owned_ast(ctx, super::Z3_mk_numeral(z3, decimal.as_ptr(), sort.z3_sort))
                    }
                }
                _ => owned_ast(ctx, super::Z3_mk_extract(z3, width - 1, 0, node)),
            };
            outputs.insert(node, output);
        }
        Some(roots.map(|root| outputs[&root].clone()))
    }

    pub(in crate::smt) unsafe fn rewrite(
        &mut self,
        ctx: &'ctx Context,
        node: Z3_ast,
        app: Z3_app,
        kind: u32,
    ) -> Option<Ast<'ctx>> {
        let z3 = ctx.z3_ctx;
        let arithmetic = matches!(kind, ADD | SUB);
        let comparison = matches!(kind, EQ | SLE | SLT | SGE | SGT | ULE | ULT | UGE | UGT);
        if !arithmetic && !comparison {
            return None;
        }

        let [left, right] = [0, 1].map(|i| Z3_get_app_arg(z3, app, i));
        if kind == EQ && sort_kind_raw(z3, Z3_get_sort(z3, left)) != SortKind::BV as u32 {
            return None;
        }
        if kind == EQ {
            for (wide, extended) in [(left, right), (right, left)] {
                let Some((product, MUL)) = application(z3, wide) else { continue };
                let Shape::Extend { base, signed: true } = self.shape(z3, extended) else { continue };
                let Some((low_product, MUL)) = application(z3, base) else { continue };
                let half = bitvector_width(z3, base) / 2;
                if half == 0 || Z3_get_app_num_args(z3, product) != 2 || Z3_get_app_num_args(z3, low_product) != 2 {
                    continue;
                }
                let factors = [0, 1].map(|index| Z3_get_app_arg(z3, product, index));
                let low = [0, 1].map(|index| Z3_get_app_arg(z3, low_product, index));
                let matches_low = |factor, part| {
                    if let Some((app, decl_kind::CONCAT | decl_kind::SIGN_EXT | decl_kind::ZERO_EXT)) =
                        application(z3, factor)
                    {
                        if Z3_get_app_arg(z3, app, Z3_get_app_num_args(z3, app) - 1) == part {
                            return true;
                        }
                    }
                    extract_bitfield(z3, part) == Some((factor, 0, bitvector_width(z3, base) - 1))
                };
                if [low, [low[1], low[0]]]
                    .into_iter()
                    .any(|parts| matches_low(factors[0], parts[0]) && matches_low(factors[1], parts[1]))
                {
                    let extra = bitvector_width(z3, wide) - half;
                    let [first, second] = factors.map(|factor| {
                        let value = owned_ast(ctx, factor);
                        value.mk_eq(&value.extract(half - 1, 0).sign_extend(extra))
                    });
                    return Some(first.mk_and(&second).mk_or(&owned_ast(ctx, node)));
                }
            }
        }
        let left_shape = self.shape(z3, left);
        if matches!(left_shape, Shape::Opaque) {
            return None;
        }
        let right_shape = self.shape(z3, right);
        if matches!(right_shape, Shape::Opaque)
            || (matches!(left_shape, Shape::Literal) && matches!(right_shape, Shape::Literal))
        {
            return None;
        }
        // 一位已经是最小位宽，无须构造区间。
        let width = bitvector_width(z3, left);
        if width == 1 {
            return None;
        }
        if arithmetic {
            let shape = Shape::Operation { app, kind, first: 0, arity: Z3_get_app_num_args(z3, app) };
            let bounds = self.visit(z3, node, shape)?;
            let signed = !bounds.nonnegative();
            let narrow = u32::try_from(bounds.width(signed)).unwrap();
            if narrow >= width {
                return None;
            }
            let [low] = self.project(ctx, [node], narrow)?;
            return Some(if signed { low.sign_extend(width - narrow) } else { low.zero_extend(width - narrow) });
        }

        let left_bounds = self.visit(z3, left, left_shape)?;
        let left_unsigned = left_bounds.nonnegative().then(|| left_bounds.width(false));
        let left_signed = left_bounds.width(true);
        let right_bounds = self.visit(z3, right, right_shape)?;

        // 同一种扩展在无符号顺序下也严格递增。只要可能为负，就为两侧都保留符号位。
        let (narrow, signed) = match (left_unsigned, right_bounds.nonnegative()) {
            (Some(left), true) => (left.max(right_bounds.width(false)), false),
            _ => (left_signed.max(right_bounds.width(true)), true),
        };
        if narrow >= u64::from(width) {
            return None;
        }
        let [a, b] = self.project(ctx, [left, right], u32::try_from(narrow).unwrap())?;
        Some(match kind {
            EQ => a.mk_eq(&b),
            SLE if signed => a.mk_bvsle(&b),
            SLT if signed => a.mk_bvslt(&b),
            SGE if signed => a.mk_bvsge(&b),
            SGT if signed => a.mk_bvsgt(&b),
            SLE | ULE => a.mk_bvule(&b),
            SLT | ULT => a.mk_bvult(&b),
            SGE | UGE => a.mk_bvuge(&b),
            SGT | UGT => a.mk_bvugt(&b),
            _ => unreachable!(),
        })
    }
}

/// 原生提交使用等价式。调用方在遍历期间保活原始断言，供结构判定和见证修补使用。
pub(in crate::smt) unsafe fn lower<'ctx>(ctx: &'ctx Context, roots: &[Z3_ast]) -> Option<Vec<Ast<'ctx>>> {
    if roots.is_empty() || !ctx.has_unbounded_rewriting() || ctx.config.proof || ctx.config.unsat_core || stopping() {
        return None;
    }
    lower_terms(ctx, roots, &mut ctx.lowered_terms.borrow_mut().0, true)
}

unsafe fn lower_terms<'ctx>(
    ctx: &'ctx Context,
    roots: &[Z3_ast],
    outputs: &mut AHashMap<Z3_ast, Z3_ast>,
    cache_in_context: bool,
) -> Option<Vec<Ast<'ctx>>> {
    let z3 = ctx.z3_ctx;
    let mut pending = Vec::new();
    for &root in roots {
        if stopping() {
            return None;
        }
        if !outputs.contains_key(&root) {
            pending.push((root, false));
        }
    }
    // 已被改写替换的中间输入也必须保活，区间和投影表用其地址作为键。
    let mut rebuilt_inputs = Vec::new();
    let mut local_outputs = Vec::new();
    let mut analysis = Analysis::default();
    let mut args = Vec::new();
    while let Some((node, ready)) = pending.pop() {
        if stopping() {
            return None;
        }
        if outputs.contains_key(&node) || !Z3_is_app(z3, node) {
            continue;
        }
        let app = super::ast_as_app_unchecked(z3, node);
        let arity = Z3_get_app_num_args(z3, app);
        if arity == 0 {
            continue;
        }
        if !ready {
            pending.push((node, true));
            for i in 0..arity {
                if stopping() {
                    return None;
                }
                pending.push((Z3_get_app_arg(z3, app, i), false));
            }
            continue;
        }
        args.clear();
        let mut changed = false;
        for i in 0..arity {
            if stopping() {
                return None;
            }
            let child = Z3_get_app_arg(z3, app, i);
            let output = outputs.get(&child).copied().unwrap_or(child);
            changed |= output != child;
            args.push(output);
        }
        let rebuilt =
            if changed { Some(owned_ast(ctx, super::Z3_update_term(z3, node, arity, args.as_ptr()))) } else { None };
        let kind = super::decl_kind_raw(z3, super::Z3_get_app_decl(z3, app));
        let input = rebuilt.as_ref().map_or(node, |term| term.z3_ast);
        let input_app = if changed { super::ast_as_app_unchecked(z3, input) } else { app };
        let rewritten = if matches!(kind, ADD | SUB | EQ | SLE | SLT | SGE | SGT | ULE | ULT | UGE | UGT) {
            let rewritten = analysis.rewrite(ctx, input, input_app, kind);
            if stopping() {
                return None;
            }
            rewritten.inspect(|_| super::hit(4))
        } else {
            None
        };
        // 先保留有效位宽分析的输入形状，再统一方向。父节点直接看到共享的严格比较。
        let rewritten = match &rewritten {
            Some(term) if matches!(kind, SLE | SLT | SGE | SGT | ULE | ULT | UGE | UGT) => {
                let (app, op) = application(z3, term.z3_ast).unwrap();
                super::range::rewrite(ctx, app, op).or(rewritten)
            }
            Some(_) => rewritten,
            None => super::range::rewrite(ctx, input_app, kind),
        };
        let output = if rewritten.is_some() {
            rebuilt_inputs.extend(rebuilt);
            rewritten
        } else {
            rebuilt
        };
        let output_ast = output.as_ref().map_or(node, |term| term.z3_ast);
        if cache_in_context {
            Z3_inc_ref(z3, node);
            if output_ast != node {
                Z3_inc_ref(z3, output_ast);
            }
        } else {
            local_outputs.extend(output);
        }
        outputs.insert(node, output_ast);
    }

    (!stopping() && roots.iter().any(|root| outputs.get(root).is_some_and(|output| output != root)))
        .then(|| roots.iter().map(|&root| owned_ast(ctx, outputs.get(&root).copied().unwrap_or(root))).collect())
}

pub(in crate::smt) unsafe fn lower_with_prefix<'ctx>(
    ctx: &'ctx Context,
    roots: &[Z3_ast],
    prefix: impl IntoIterator<Item = Z3_ast>,
) -> Option<Vec<Ast<'ctx>>> {
    let rewritten = singleton::lower_zero_remainders(ctx, roots, prefix);
    lower_after_zero_remainders(ctx, roots, rewritten)
}

/// 可中断提交可能只安装批次的前几条。除数域只能由批次之前已安装的断言提供。
pub(in crate::smt) unsafe fn lower_native_batch<'ctx>(
    ctx: &'ctx Context,
    roots: &[Z3_ast],
    prefix: impl IntoIterator<Item = Z3_ast>,
) -> Option<Vec<Ast<'ctx>>> {
    let rewritten = singleton::lower_zero_remainders_in_batch(ctx, roots, &mut DivisorDomains::default(), |_| prefix);
    lower_after_zero_remainders(ctx, roots, rewritten)
}

pub(in crate::smt) unsafe fn lower_in_batch<'ctx, I: IntoIterator<Item = Z3_ast>>(
    ctx: &'ctx Context,
    root: Z3_ast,
    domains: &mut DivisorDomains,
    prefix_from: impl FnOnce(usize) -> I,
) -> Option<Ast<'ctx>> {
    let roots = [root];
    let rewritten = singleton::lower_zero_remainders_in_batch(ctx, &roots, domains, |scanned| {
        prefix_from(scanned).into_iter().chain(roots)
    });
    lower_after_zero_remainders(ctx, &roots, rewritten).map(|mut terms| terms.pop().unwrap())
}

unsafe fn lower_after_zero_remainders<'ctx>(
    ctx: &'ctx Context,
    roots: &[Z3_ast],
    rewritten: Option<Vec<Ast<'ctx>>>,
) -> Option<Vec<Ast<'ctx>>> {
    let Some(mut rewritten) = rewritten else { return lower(ctx, roots) };
    if let [term] = rewritten.as_slice() {
        let lowered = lower_terms(ctx, &[term.z3_ast], &mut AHashMap::new(), false);
        return (!stopping()).then(|| lowered.unwrap_or(rewritten));
    }
    // 同批中未发生代入的根仍是无前提改写。与逐条提交一样，在上下文中记录它们，
    // 供增量后端识别稳定断言。依赖前缀的根和中间项只在本次调用内持有。
    let mut stable = Vec::new();
    let mut dependent = Vec::new();
    for (index, term) in rewritten.iter().enumerate() {
        if stopping() {
            return None;
        }
        if term.z3_ast == roots[index] {
            stable.push(index);
        } else {
            dependent.push(index);
        }
    }
    for (indices, cache) in [(stable, true), (dependent, false)] {
        if indices.is_empty() {
            continue;
        }
        let terms: Vec<_> = indices.iter().map(|&index| rewritten[index].z3_ast).collect();
        let lowered = if cache { lower(ctx, &terms) } else { lower_terms(ctx, &terms, &mut AHashMap::new(), false) };
        if let Some(lowered) = lowered {
            for (index, term) in indices.into_iter().zip(lowered) {
                rewritten[index] = term;
            }
        }
    }
    (!stopping()).then_some(rewritten)
}

/// 返回是否已安装完整批次。中断的批次不能用于求解或保存为可复用的基础层。
pub(in crate::smt) unsafe fn assert_all(ctx: &Context, solver: super::Z3_solver, roots: &[Z3_ast]) -> bool {
    let lowered = lower_with_prefix(ctx, roots, std::iter::empty());
    for (index, &original) in roots.iter().enumerate() {
        if stopping() {
            return false;
        }
        let assertion = lowered.as_ref().map_or(original, |terms| terms[index].z3_ast);
        super::Z3_solver_assert(ctx.z3_ctx, solver, assertion);
    }
    true
}
