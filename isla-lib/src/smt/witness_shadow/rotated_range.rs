//! 旋转无符号区间的见证试值。
use super::*;

pub(super) struct RotatedTarget<'ast, 'ctx> {
    target: &'ast Ast<'ctx>,
    comparisons: Vec<Comparison<'ctx>>,
}

struct Comparison<'ctx> {
    value: Z3_ast,
    bound: Ast<'ctx>,
    width: u32,
    strict: bool,
    positive: bool,
}

impl<'ast, 'ctx> RotatedTarget<'ast, 'ctx> {
    pub(super) fn new(target: &'ast Ast<'ctx>) -> Self {
        let z3 = target.ctx.z3_ctx;
        let mut comparisons = Vec::new();
        let mut pending = vec![(target.z3_ast, true)];
        let mut seen = ahash::AHashSet::new();
        while let Some((term, positive)) = pending.pop() {
            if z3_timeout::check_query().is_err() {
                break;
            }
            if !seen.insert((term, positive)) {
                continue;
            }
            unsafe {
                let Some((app, kind)) = application(z3, term) else { continue };
                let arg = |index| Z3_get_app_arg(z3, app, index);
                if kind == decl_kind::NOT {
                    pending.push((arg(0), !positive));
                } else if kind == decl_kind::AND || kind == decl_kind::OR {
                    if kind == decl_kind::AND {
                        let conjunction = owned_ast(target.ctx, term);
                        if let Some((word, bound, strict)) = prefix_range::split_unsigned_bound(&conjunction) {
                            let width = word.bv_width().unwrap();
                            if width <= u128::BITS && rotated_operand(z3, word.z3_ast) {
                                comparisons.push(Comparison { value: word.z3_ast, bound, width, strict, positive });
                            }
                        }
                    }
                    for i in (0..Z3_get_app_num_args(z3, app)).rev() {
                        if z3_timeout::check_query().is_err() {
                            return Self { target, comparisons };
                        }
                        pending.push((arg(i), positive));
                    }
                } else if kind == decl_kind::ITE {
                    pending.extend([(arg(2), positive), (arg(1), positive)]);
                } else if kind == decl_kind::ULEQ || kind == decl_kind::ULT {
                    let value = arg(0);
                    // 第一次读取定义时，减去常量可能已归一化成加法，减零也可能已折叠。
                    if !rotated_operand(z3, value) {
                        continue;
                    }
                    let width = rewrite::bitvector_width(z3, value);
                    if width <= u128::BITS {
                        comparisons.push(Comparison {
                            value,
                            bound: owned_ast(target.ctx, arg(1)),
                            strict: kind == decl_kind::ULT,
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
        let mut rejected = None;
        'comparisons: for comparison in &self.comparisons {
            if budget == 0 || z3_timeout::check_query().is_err() {
                break;
            }
            let Comparison { value, ref bound, width, strict, positive } = *comparison;
            let mask = crate::bitvector::bzhi_u128(u128::MAX, width);
            let (Some(bound), Some(old)) = (bits(bound.z3_ast), bits(value)) else { continue };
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
                if budget == 0 || z3_timeout::check_query().is_err() {
                    break 'comparisons;
                }
                let desired = lo + offset;
                if desired == old || !seen.insert((value, desired)) {
                    continue;
                }
                if let Some(found) = invert_value(ctx, source, value, desired, &bits, &mut budget, &mut |copy| {
                    let copy = verify_or_complete_array_reads(ctx, copy, self.target.z3_ast)?;
                    if let Some(verified) = verify_array_reads(ctx, copy.model, root.z3_ast) {
                        let verified = verify_or_complete_array_reads(ctx, verified, root.z3_ast)?;
                        return (evaluate_bool(ctx, verified.model, root.z3_ast, true) == Some(true))
                            .then_some(verified);
                    }
                    if rejected.is_none() {
                        rejected = Some(copy);
                    }
                    None
                }) {
                    return Some(found);
                }
            }
        }
        // 每份源模型至多展开一次完整前提，以修补已通过目标验真的候选。
        let copy = rejected?;
        let premises = std::cell::OnceCell::new();
        let first = repairable_premise(root, copy.model, &premises)?;
        boolean_definition(ctx, first)?;
        let conjuncts = premises.get().expect("旋转候选的查询前提必须已展开");
        let (repaired, _) = repair_boolean_definitions(ctx, copy.model, conjuncts.iter().copied())?;
        verify_or_complete_array_reads(root.ctx, repaired, root.z3_ast)
    }
}

unsafe fn rotated_operand(z3: Z3_context, value: Z3_ast) -> bool {
    application(z3, value).is_some_and(|(_, op)| [decl_kind::BSUB, decl_kind::BADD, decl_kind::BOR].contains(&op))
}

/// 沿一条数据依赖反演，保留当前模型中未参与该依赖的位。
unsafe fn invert_value<'ctx>(
    ctx: &'ctx Context,
    source: Z3_model,
    term: Z3_ast,
    desired: u128,
    bits: &impl Fn(Z3_ast) -> Option<u128>,
    budget: &mut usize,
    accept: &mut dyn FnMut(ModelCopy<'ctx>) -> Option<ModelCopy<'ctx>>,
) -> Option<ModelCopy<'ctx>> {
    enum Operation {
        Concat { end: u32 },
        Add { delta: u128, subtract: bool },
        Bitwise { is_or: bool },
    }
    enum Step {
        Visit(Z3_ast, u128),
        Operands { app: Z3_app, index: u32, arity: u32, desired: u128, operation: Operation },
    }
    let z3 = ctx.z3_ctx;
    let mut pending = vec![Step::Visit(term, desired)];
    let mut seen = ahash::AHashSet::new();
    'search: while let Some(step) = pending.pop() {
        let (child, inverse) = match step {
            Step::Visit(term, desired) => {
                if *budget == 0 || z3_timeout::check_query().is_err() {
                    return None;
                }
                let Some((app, kind)) = application(z3, term) else { continue };
                let width = rewrite::bitvector_width(z3, term);
                let mask = crate::bitvector::bzhi_u128(u128::MAX, width);
                let desired = desired & mask;
                if !seen.insert((term, desired)) {
                    continue;
                }
                let arg = |index| Z3_get_app_arg(z3, app, index);
                if bitfield(ctx, term).is_some() {
                    let value = if let Ok(desired) = u64::try_from(desired) {
                        Ast::mk_bv_u64(ctx, width, desired)
                    } else {
                        let bits: [bool; 128] = std::array::from_fn(|bit| desired >> bit & 1 != 0);
                        Ast::mk_bv(ctx, width, &bits)
                    };
                    let eq = owned_ast(ctx, term).mk_eq(&value);
                    if let Some(found) = repair_equality(&eq, source, None, budget, |copy, _| accept(copy)) {
                        return Some(found);
                    }
                    continue;
                }
                if let Some((inner, lo, _)) = extract_bitfield(z3, term) {
                    let Some(old) = bits(inner) else { continue };
                    (inner, (old & !(mask << lo)) | desired << lo)
                } else if kind == decl_kind::ITE {
                    let Some(active) = evaluate_bool(ctx, source, arg(0), false) else { continue };
                    (arg(if active { 1 } else { 2 }), desired)
                } else if kind == decl_kind::ZERO_EXT || kind == decl_kind::SIGN_EXT {
                    (arg(0), desired)
                } else if kind == decl_kind::BNOT {
                    (arg(0), !desired)
                } else if kind == decl_kind::BSHL || kind == decl_kind::BLSHR {
                    let Some(shift) = bits(arg(1)).and_then(|shift| u32::try_from(shift).ok()) else { continue };
                    if shift >= width {
                        continue;
                    }
                    let child = arg(0);
                    let Some(old) = bits(child) else { continue };
                    let inverse = if kind == decl_kind::BSHL {
                        desired >> shift | old & !(mask >> shift)
                    } else {
                        desired << shift | old & crate::bitvector::bzhi_u128(u128::MAX, shift)
                    };
                    (child, inverse)
                } else {
                    let arity = Z3_get_app_num_args(z3, app);
                    let operation = if kind == decl_kind::CONCAT {
                        Operation::Concat { end: width }
                    } else if kind == decl_kind::BADD || kind == decl_kind::BSUB {
                        let Some(old) = bits(term) else { continue };
                        Operation::Add { delta: desired.wrapping_sub(old), subtract: kind == decl_kind::BSUB }
                    } else if arity <= 8 && (kind == decl_kind::BOR || kind == decl_kind::BAND) {
                        Operation::Bitwise { is_or: kind == decl_kind::BOR }
                    } else {
                        continue;
                    };
                    pending.push(Step::Operands { app, index: 0, arity, desired, operation });
                    continue;
                }
            }
            Step::Operands { app, index, arity, desired, mut operation } => {
                if *budget == 0 || z3_timeout::check_query().is_err() {
                    return None;
                }
                let arg = |index| Z3_get_app_arg(z3, app, index);
                let child = arg(index);
                let inverse = match &mut operation {
                    Operation::Concat { end } => {
                        *end -= rewrite::bitvector_width(z3, child);
                        Some(desired >> *end)
                    }
                    _ if bitvector_numeral_u128(z3, child).is_some() => None,
                    Operation::Add { delta, subtract } => bits(child).map(|old| {
                        if *subtract && index == 1 {
                            old.wrapping_sub(*delta)
                        } else {
                            old.wrapping_add(*delta)
                        }
                    }),
                    Operation::Bitwise { is_or } => {
                        // 在其他操作数已固定的位上保留旧值。
                        let mut locked = 0;
                        for sibling in (0..index).chain(index + 1..arity) {
                            let Some(sibling) = bits(arg(sibling)) else { continue 'search };
                            locked |= if *is_or { sibling } else { !sibling };
                        }
                        bits(child).map(|old| (desired & !locked) | (old & locked))
                    }
                };
                // 当前操作数的子树先访问，未尝试的同级操作数留在栈中。
                if index + 1 < arity {
                    pending.push(Step::Operands { app, index: index + 1, arity, desired, operation });
                }
                let Some(inverse) = inverse else { continue };
                (child, inverse)
            }
        };
        if *budget == 0 || z3_timeout::check_query().is_err() {
            return None;
        }
        let mask = crate::bitvector::bzhi_u128(u128::MAX, rewrite::bitvector_width(z3, child));
        if bits(child) != Some(inverse & mask) {
            pending.push(Step::Visit(child, inverse));
        }
    }
    None
}
