//! 在有符号整数区间内证明位向量算术的结果位宽，再用模运算重建低位。
use super::{
    application, bitvector_width, extract_bitfield, sign_extension_base, sort_kind_raw, stopping, Ast, Context,
    DeclKind, Sort, SortKind, Z3_app, Z3_ast, Z3_context, Z3_get_app_arg, Z3_get_app_num_args, Z3_get_numeral_string,
    Z3_get_numeral_uint64, Z3_get_sort,
};
use crate::smt::witness_shadow::owned_ast;
use ahash::AHashMap;
use num_bigint::{BigInt, Sign};
use std::ffi::{CStr, CString};

const ADD: u32 = DeclKind::BADD as u32;
const SUB: u32 = DeclKind::BSUB as u32;
const MUL: u32 = DeclKind::BMUL as u32;
const NEG: u32 = DeclKind::BNEG as u32;
const ITE: u32 = DeclKind::ITE as u32;
const EQ: u32 = DeclKind::EQ as u32;
const SLE: u32 = DeclKind::SLEQ as u32;
const SLT: u32 = DeclKind::SLT as u32;
const SGE: u32 = DeclKind::SGEQ as u32;
const SGT: u32 = DeclKind::SGT as u32;
const ULE: u32 = DeclKind::ULEQ as u32;
const ULT: u32 = DeclKind::ULT as u32;
const UGE: u32 = DeclKind::UGEQ as u32;
const UGT: u32 = DeclKind::UGT as u32;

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
            k if k == DeclKind::BNUM as u32 => Self::Literal,
            k if k == DeclKind::ZERO_EXT as u32 => Self::Extend { base: arg(0), signed: false },
            k if k == DeclKind::SIGN_EXT as u32 => Self::Extend { base: arg(0), signed: true },
            k if k == DeclKind::CONCAT as u32 => {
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
struct Analysis(AHashMap<Z3_ast, Node>);

impl Analysis {
    unsafe fn visit(&mut self, z3: Z3_context, root: Z3_ast, shape: Shape) -> Option<&Bounds> {
        let mut pending = vec![(root, shape, false)];
        while let Some((node, shape, ready)) = pending.pop() {
            if self.0.contains_key(&node) {
                continue;
            }
            if stopping() {
                return None;
            }
            if ready {
                let bounds = self.bounds(z3, node, shape);
                self.0.insert(node, Node { shape, bounds });
            } else {
                pending.push((node, shape, true));
                for child in shape.children(z3) {
                    if !self.0.contains_key(&child) {
                        pending.push((child, Shape::of(z3, child), false));
                    }
                }
            }
        }
        self.0[&root].bounds.as_ref()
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
                match self.0[&base].bounds.as_ref() {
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
                let mut children = shape.children(z3).map(|child| self.0[&child].bounds.as_ref());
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
    unsafe fn project<'ctx, const N: usize>(&self, ast: &Ast<'ctx>, roots: [Z3_ast; N], width: u32) -> [Ast<'ctx>; N] {
        let ctx = ast.ctx;
        let z3 = ctx.z3_ctx;
        let mut outputs = AHashMap::new();
        let mut pending = roots.map(|node| (node, false)).to_vec();
        while let Some((node, ready)) = pending.pop() {
            if outputs.contains_key(&node) {
                continue;
            }
            if bitvector_width(z3, node) == width {
                outputs.insert(node, owned_ast(ctx, node));
                continue;
            }
            let shape = self.0[&node].shape;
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
                        ADD => children.fold(left.clone(), |sum, term| sum.mk_bvadd(term)),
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
                    let value = &self.0[&node].bounds.as_ref().unwrap().min & (power_of_two(width) - 1u8);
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
        roots.map(|root| outputs[&root].clone())
    }
}

pub(in crate::smt) unsafe fn rewrite<'ctx>(ast: &Ast<'ctx>, app: Z3_app, kind: u32) -> Option<Ast<'ctx>> {
    let z3 = ast.ctx.z3_ctx;
    let arithmetic = matches!(kind, ADD | SUB);
    let comparison = matches!(kind, EQ | SLE | SLT | SGE | SGT | ULE | ULT | UGE | UGT);
    if !arithmetic && !comparison {
        return None;
    }

    let [left, right] = [0, 1].map(|i| Z3_get_app_arg(z3, app, i));
    if kind == EQ && sort_kind_raw(z3, Z3_get_sort(z3, left)) != SortKind::BV as u32 {
        return None;
    }
    let left_shape = Shape::of(z3, left);
    if matches!(left_shape, Shape::Opaque) {
        return None;
    }
    let right_shape = Shape::of(z3, right);
    if matches!(right_shape, Shape::Opaque)
        || (matches!(left_shape, Shape::Literal) && matches!(right_shape, Shape::Literal))
    {
        return None;
    }
    let width = bitvector_width(z3, left);
    let mut analysis = Analysis::default();
    if arithmetic {
        let shape = Shape::Operation { app, kind, first: 0, arity: Z3_get_app_num_args(z3, app) };
        let bounds = analysis.visit(z3, ast.z3_ast, shape)?;
        let signed = !bounds.nonnegative();
        let narrow = u32::try_from(bounds.width(signed)).unwrap();
        if narrow >= width {
            return None;
        }
        let [low] = analysis.project(ast, [ast.z3_ast], narrow);
        return Some(if signed { low.sign_extend(width - narrow) } else { low.zero_extend(width - narrow) });
    }

    let left_bounds = analysis.visit(z3, left, left_shape)?;
    let left_unsigned = left_bounds.nonnegative().then(|| left_bounds.width(false));
    let left_signed = left_bounds.width(true);
    let right_bounds = analysis.visit(z3, right, right_shape)?;

    // 同一种扩展在无符号顺序下也严格递增。只要可能为负，就为两侧都保留符号位。
    let (narrow, signed) = match (left_unsigned, right_bounds.nonnegative()) {
        (Some(left), true) => (left.max(right_bounds.width(false)), false),
        _ => (left_signed.max(right_bounds.width(true)), true),
    };
    if narrow >= u64::from(width) {
        return None;
    }
    let [a, b] = analysis.project(ast, [left, right], u32::try_from(narrow).unwrap());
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

/// 原生提交使用等价式。调用方在遍历期间保活原始断言，供结构判定和见证修补使用。
pub(in crate::smt) unsafe fn lower<'ctx>(ctx: &'ctx Context, roots: &[Z3_ast]) -> Option<Vec<Ast<'ctx>>> {
    if roots.is_empty() || !ctx.has_unbounded_rewriting() || ctx.config.proof || ctx.config.unsat_core {
        return None;
    }

    let z3 = ctx.z3_ctx;
    let mut outputs: AHashMap<Z3_ast, Option<Ast<'ctx>>> = AHashMap::new();
    let mut pending: Vec<_> = roots.iter().map(|&root| (root, false)).collect();
    let mut args = Vec::new();
    while let Some((node, ready)) = pending.pop() {
        if outputs.contains_key(&node) {
            continue;
        }
        if stopping() {
            return None;
        }
        let Some((app, kind)) = application(z3, node) else {
            outputs.insert(node, None);
            continue;
        };
        let arity = Z3_get_app_num_args(z3, app);
        if arity == 0 {
            outputs.insert(node, None);
            continue;
        }
        if !ready {
            pending.push((node, true));
            pending.extend((0..arity).map(|i| (Z3_get_app_arg(z3, app, i), false)));
            continue;
        }
        args.clear();
        let mut changed = false;
        for i in 0..arity {
            let child = Z3_get_app_arg(z3, app, i);
            let rewritten = outputs[&child].as_ref();
            changed |= rewritten.is_some();
            args.push(rewritten.map_or(child, |term| term.z3_ast));
        }
        let rebuilt =
            if changed { Some(owned_ast(ctx, super::Z3_update_term(z3, node, arity, args.as_ptr()))) } else { None };
        let rewritten = if matches!(kind, ADD | SUB | EQ | SLE | SLT | SGE | SGT | ULE | ULT | UGE | UGT) {
            let input = rebuilt.as_ref().cloned().unwrap_or_else(|| owned_ast(ctx, node));
            let app = super::ast_as_app_unchecked(z3, input.z3_ast);
            rewrite(&input, app, kind).inspect(|_| super::hit(4))
        } else {
            None
        };
        outputs.insert(node, rewritten.or(rebuilt));
    }

    roots.iter().any(|root| outputs[root].is_some()).then(|| {
        roots.iter().map(|&root| outputs[&root].as_ref().cloned().unwrap_or_else(|| owned_ast(ctx, root))).collect()
    })
}

pub(in crate::smt) unsafe fn assert_all(ctx: &Context, solver: super::Z3_solver, roots: &[Z3_ast]) {
    let lowered = lower(ctx, roots);
    for (index, &original) in roots.iter().enumerate() {
        let assertion = lowered.as_ref().map_or(original, |terms| terms[index].z3_ast);
        super::Z3_solver_assert(ctx.z3_ctx, solver, assertion);
    }
}
