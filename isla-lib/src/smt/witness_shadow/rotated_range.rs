//! 旋转无符号区间的见证试值。
use super::*;

pub(super) struct RotatedTarget<'ast, 'ctx> {
    target: &'ast Ast<'ctx>,
    comparisons: Vec<Comparison>,
}

struct Comparison {
    value: Z3_ast,
    bound: Z3_ast,
    width: u32,
    strict: bool,
    positive: bool,
}

impl<'ast, 'ctx> RotatedTarget<'ast, 'ctx> {
    pub(super) fn new(target: &'ast Ast<'ctx>) -> Self {
        let z3 = target.ctx.z3_ctx;
        let mut comparisons = Vec::new();
        let mut pending = vec![(target.z3_ast, true)];
        let mut seen = HashSet::new();
        for _ in 0..BITFIELD_TRAVERSAL_MAX_NODES {
            if program_control::stopping() {
                break;
            }
            let Some((term, positive)) = pending.pop() else { break };
            if !seen.insert((term, positive)) {
                continue;
            }
            unsafe {
                let Some((app, kind)) = application(z3, term) else { continue };
                let arg = |index| Z3_get_app_arg(z3, app, index);
                if kind == DeclKind::NOT as u32 {
                    pending.push((arg(0), !positive));
                } else if kind == DeclKind::AND as u32 || kind == DeclKind::OR as u32 {
                    let remaining = BITFIELD_TRAVERSAL_MAX_NODES.saturating_sub(pending.len());
                    pending.extend((0..Z3_get_app_num_args(z3, app)).take(remaining).rev().map(|i| (arg(i), positive)));
                } else if kind == DeclKind::ITE as u32 {
                    pending.extend([(arg(2), positive), (arg(1), positive)]);
                } else if kind == DeclKind::ULEQ as u32 || kind == DeclKind::ULT as u32 {
                    let value = arg(0);
                    let Some((_, op)) = application(z3, value) else { continue };
                    // 第一次读取定义时，减去常量可能已归一化成加法，减零也可能已折叠。
                    if ![DeclKind::BSUB, DeclKind::BADD, DeclKind::BOR].map(|kind| kind as u32).contains(&op) {
                        continue;
                    }
                    let width = rewrite::bitvector_width(z3, value);
                    if width <= u128::BITS {
                        comparisons.push(Comparison {
                            value,
                            bound: arg(1),
                            strict: kind == DeclKind::ULT as u32,
                            positive,
                            width,
                        });
                    }
                }
            }
        }
        Self { target, comparisons }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.comparisons.is_empty()
    }

    pub(super) unsafe fn repair(&self, root: &Ast<'ctx>, source: Z3_model) -> Option<ModelCopy<'ctx>> {
        let ctx = root.ctx;
        let z3 = ctx.z3_ctx;
        let values = std::cell::RefCell::new(HashMap::new());
        let bits = |node| {
            if let Some(&value) = values.borrow().get(&node) {
                return value;
            }
            let value = bitvector_numeral_u128(z3, node).or_else(|| {
                let concrete = concretize_bv(ctx, source, node)?;
                bitvector_numeral_u128(z3, concrete.z3_ast)
            });
            values.borrow_mut().insert(node, value);
            value
        };
        let mut budget = 32;
        let mut seen = HashSet::new();
        for comparison in &self.comparisons {
            if budget == 0 || program_control::stopping() {
                return None;
            }
            let Comparison { value, bound, width, strict, positive } = *comparison;
            let mask = crate::bitvector::bzhi_u128(u128::MAX, width);
            let (Some(bound), Some(old)) = (bits(bound), bits(value)) else { continue };
            let bounds = match (positive, strict) {
                (true, false) => Some((0, bound)),
                (true, true) => bound.checked_sub(1).map(|hi| (0, hi)),
                (false, false) if bound < mask => Some((bound + 1, mask)),
                (false, true) => Some((bound, mask)),
                _ => None,
            };
            let Some((lo, hi)) = bounds else { continue };
            let length = hi - lo;
            let old_offset = old.wrapping_sub(lo) & mask;
            // 在旋转坐标内选点，跨模数边界时也保持低位余数。
            let mut offsets = Vec::with_capacity(16);
            let adaptive = length.checked_ilog2().unwrap_or(0).max(1);
            let aligned = old.trailing_zeros().min(width);
            for low_width in [adaptive, aligned, adaptive / 2, 1] {
                if low_width == 0 {
                    continue;
                }
                let low_mask = crate::bitvector::bzhi_u128(u128::MAX, low_width);
                let first = old_offset & low_mask;
                if first <= length {
                    let last = length - ((length - first) & low_mask);
                    let midpoint = ((length / 2) & !low_mask) | first;
                    offsets.extend([first, last, midpoint.min(last)]);
                }
            }
            offsets.extend([0, length, length / 2, old_offset.min(length)]);
            for offset in offsets {
                if budget == 0 || program_control::stopping() {
                    return None;
                }
                let desired = lo + offset;
                if desired == old || !seen.insert((value, desired)) {
                    continue;
                }
                let mut nodes = BITFIELD_TRAVERSAL_MAX_NODES;
                if let Some(found) =
                    invert_value(ctx, source, value, desired, &bits, &mut nodes, &mut budget, &mut |copy| {
                        if evaluate_bool(ctx, copy.model, self.target.z3_ast, true) == Some(true)
                            && evaluate_bool(ctx, copy.model, root.z3_ast, true) == Some(true)
                        {
                            Some(copy)
                        } else {
                            None
                        }
                    })
                {
                    return Some(found);
                }
            }
        }
        None
    }
}

/// 沿一条数据依赖反演，保留当前模型中未参与该依赖的位。
unsafe fn invert_value<'ctx>(
    ctx: &'ctx Context,
    source: Z3_model,
    term: Z3_ast,
    desired: u128,
    bits: &impl Fn(Z3_ast) -> Option<u128>,
    nodes: &mut usize,
    budget: &mut usize,
    accept: &mut dyn FnMut(ModelCopy<'ctx>) -> Option<ModelCopy<'ctx>>,
) -> Option<ModelCopy<'ctx>> {
    *nodes = nodes.checked_sub(1)?;
    if *budget == 0 || program_control::stopping() {
        return None;
    }
    let z3 = ctx.z3_ctx;
    let (app, kind) = application(z3, term)?;
    let width = rewrite::bitvector_width(z3, term);
    let mask = crate::bitvector::bzhi_u128(u128::MAX, width);
    let desired = desired & mask;
    let arg = |index| Z3_get_app_arg(z3, app, index);
    if bitfield(ctx, term, 0).is_some() {
        let value = if let Ok(desired) = u64::try_from(desired) {
            Ast::mk_bv_u64(ctx, width, desired)
        } else {
            let bits: [bool; 128] = std::array::from_fn(|bit| desired >> bit & 1 != 0);
            Ast::mk_bv(ctx, width, &bits)
        };
        let eq = owned_ast(ctx, term).mk_eq(&value);
        return repair_equality(&eq, source, None, budget, |copy, _| accept(copy));
    }
    let descend = |child,
                   value,
                   nodes: &mut usize,
                   budget: &mut usize,
                   accept: &mut dyn FnMut(ModelCopy<'ctx>) -> Option<ModelCopy<'ctx>>| {
        if *nodes == 0 || *budget == 0 || program_control::stopping() {
            return None;
        }
        if bits(child) == Some(value & crate::bitvector::bzhi_u128(u128::MAX, rewrite::bitvector_width(z3, child))) {
            None
        } else {
            invert_value(ctx, source, child, value, bits, nodes, budget, accept)
        }
    };
    if let Some((inner, lo, _)) = extract_bitfield(z3, term) {
        let old = bits(inner)?;
        return descend(inner, (old & !(mask << lo)) | desired << lo, nodes, budget, accept);
    }
    if kind == DeclKind::ITE as u32 {
        let active = evaluate_bool(ctx, source, arg(0), false)?;
        return descend(arg(if active { 1 } else { 2 }), desired, nodes, budget, accept);
    }
    if kind == DeclKind::ZERO_EXT as u32 || kind == DeclKind::SIGN_EXT as u32 {
        return descend(arg(0), desired, nodes, budget, accept);
    }
    if kind == DeclKind::BNOT as u32 {
        return descend(arg(0), !desired, nodes, budget, accept);
    }
    if kind == DeclKind::BSHL as u32 || kind == DeclKind::BLSHR as u32 {
        let shift = u32::try_from(bits(arg(1))?).ok()?;
        if shift >= width {
            return None;
        }
        let old = bits(arg(0))?;
        let inverse = if kind == DeclKind::BSHL as u32 {
            desired >> shift | old & !(mask >> shift)
        } else {
            desired << shift | old & crate::bitvector::bzhi_u128(u128::MAX, shift)
        };
        return descend(arg(0), inverse, nodes, budget, accept);
    }
    let arity = Z3_get_app_num_args(z3, app);
    if kind == DeclKind::CONCAT as u32 {
        let mut end = width;
        for i in 0..arity {
            let child = arg(i);
            end -= rewrite::bitvector_width(z3, child);
            if let Some(found) = descend(child, desired >> end, nodes, budget, accept) {
                return Some(found);
            }
        }
        return None;
    }
    if kind == DeclKind::BADD as u32 || kind == DeclKind::BSUB as u32 {
        let delta = desired.wrapping_sub(bits(term)?);
        for i in 0..arity {
            if program_control::stopping() || *nodes == 0 || *budget == 0 {
                return None;
            }
            let child = arg(i);
            if bitvector_numeral_u128(z3, child).is_some() {
                continue;
            }
            let Some(old) = bits(child) else { continue };
            let inverse =
                if kind == DeclKind::BSUB as u32 && i == 1 { old.wrapping_sub(delta) } else { old.wrapping_add(delta) };
            if let Some(found) = descend(child, inverse, nodes, budget, accept) {
                return Some(found);
            }
        }
    } else if kind == DeclKind::BOR as u32 || kind == DeclKind::BAND as u32 {
        // 在另一侧已固定的位上保留旧值，剩余位由本侧反演。
        let is_or = kind == DeclKind::BOR as u32;
        if arity > 8 {
            return None;
        }
        for i in 0..arity {
            if program_control::stopping() || *nodes == 0 || *budget == 0 {
                return None;
            }
            let child = arg(i);
            if bitvector_numeral_u128(z3, child).is_some() {
                continue;
            }
            let mut locked = 0;
            for j in (0..i).chain(i + 1..arity) {
                let sibling = bits(arg(j))?;
                locked |= if is_or { sibling } else { !sibling };
            }
            let Some(old) = bits(child) else { continue };
            let inverse = (desired & !locked) | (old & locked);
            if let Some(found) = descend(child, inverse, nodes, budget, accept) {
                return Some(found);
            }
        }
    }
    None
}
