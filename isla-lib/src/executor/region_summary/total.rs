//! 死臂也可能求值。只传播在所有来边均成立的事实，无法证明全定义时返回 None。
use super::*;
use LocalSlot::*;

#[derive(Copy, Clone, PartialEq, Eq)]
pub(in crate::executor) enum LocalSlot {
    Uninit,
    Init,
    Scalar,
    I64(i64),
    Int(i64),
    FixedBits(u32),
    Vector(u32),
    Struct(Name),
    Union(Name),
    Constructor(Name),
}

impl LocalSlot {
    pub(super) fn initialized(ty: &Ty<Name>) -> Self {
        match ty {
            Ty::Bit => FixedBits(1),
            Ty::Bits(width) => FixedBits(*width),
            Ty::FixedVector(len, _) => Vector(*len),
            Ty::Struct(name) => Struct(*name),
            Ty::Union(name) => Union(*name),
            Ty::Bool | Ty::I64 | Ty::I128 | Ty::Unit | Ty::Enum(_) => Scalar,
            _ => Init,
        }
    }

    pub(super) fn common(self, other: Self) -> Self {
        match (self, other) {
            (a, b) if a == b => a,
            (Uninit, _) | (_, Uninit) => Uninit,
            (Scalar | I64(_) | Int(_), Scalar | I64(_) | Int(_)) => Scalar,
            _ => Init,
        }
    }

    fn width(self) -> Option<u32> {
        match self {
            FixedBits(w) if w > 0 => Some(w),
            _ => None,
        }
    }

    fn nat(self) -> Option<u32> {
        match self {
            Int(n) => u32::try_from(n).ok(),
            _ => None,
        }
    }

    fn slice(self, start: u32, len: u32) -> Option<Self> {
        (start.checked_add(len)? <= self.width()?).then_some(FixedBits(len))
    }

    fn access(self, index: Self) -> Option<Self> {
        match self {
            Vector(n) if index.nat()? < n => Some(Init),
            _ => self.slice(index.nat()?, 1),
        }
    }

    fn equal(self, other: Self) -> Option<Self> {
        match self.common(other) {
            Scalar | Int(_) | I64(_) | FixedBits(1..) => Some(Scalar),
            _ => None,
        }
    }
}

/// 反查某个错误标签能否到达解包点。遇到赋值或区域入口就失去此前的证明。
/// 外层解包已经递归验证，因此内层可同时利用外层标签及本层的排除条件。
pub(super) fn excludes_tag<B: BV>(
    body: &[Instr<Name, B>],
    cfg: &RegionCfg,
    start: usize,
    pc: usize,
    value: &Exp<Name>,
    wanted: Name,
    other: Option<Name>,
) -> bool {
    fn projection(mut value: &Exp<Name>) -> Option<(Name, Vec<Name>)> {
        let mut path = vec![];
        while let Exp::Unwrap(tag, inner) = value {
            path.push(*tag);
            value = inner;
        }
        let Exp::Id(name) = value else { return None };
        path.reverse();
        Some((*name, path))
    }
    let Some((root, path)) = projection(value) else { return false };
    let mut pending = vec![pc];
    let mut visited = HashSet::new();
    while let Some(at) = pending.pop() {
        if at == start {
            return false;
        }
        if !visited.insert(at) {
            continue;
        }
        for pred in cfg.predecessors(at) {
            match &body[pred] {
                Instr::Jump(Exp::Kind(tag, base), target, _) if *target != pred + 1 => {
                    // Kind 为真表示不匹配。没有联合类型信息时只能使用显式的同标签守卫。
                    if let Some((name, prefix)) = projection(base) {
                        if name == root && path.starts_with(&prefix) {
                            let expected = path.get(prefix.len()).copied().or(other);
                            let mismatch = *target == at;
                            if expected.map_or(!mismatch && *tag == wanted, |t| (t != *tag) != mismatch) {
                                continue;
                            }
                        }
                    }
                }
                Instr::Decl(name, ..) | Instr::Init(name, ..) if *name == root => return false,
                instr if instruction_operands(instr).1.is_some_and(|loc| loc.id() == root) => return false,
                _ => (),
            }
            pending.push(pred);
        }
    }
    true
}

pub(super) fn total_expression(
    exp: &Exp<Name>,
    slots: &HashMap<Name, LocalSlot>,
    types: &crate::ir::IRTypeInfo,
    excludes: &impl Fn(&Exp<Name>, Name, Option<Name>) -> bool,
) -> Option<LocalSlot> {
    let eval = |arg| total_expression(arg, slots, types, excludes);
    match exp {
        // 局部绑定和寄存器读另由 local_effects 按当前程序点检查。
        Exp::Id(name) => slots.get(name).copied().or_else(|| types.enum_members.contains_key(name).then_some(Scalar)),
        Exp::Bool(_) | Exp::Unit => Some(Scalar),
        Exp::Bits(bits) => Some(FixedBits(bits.len())),
        Exp::String(_) | Exp::Ref(_) => Some(Init),
        Exp::I64(n) => Some(I64(*n)),
        Exp::I128(n) => Some(i64::try_from(*n).map_or(Scalar, Int)),
        Exp::Undefined(_) => None,
        Exp::Struct(name, fields) => fields.iter().all(|(_, value)| eval(value).is_some()).then_some(Struct(*name)),
        Exp::Field(base, field) => {
            let Struct(name) = eval(base)? else { return None };
            Some(LocalSlot::initialized(types.structs.get(&name)?.get(field)?))
        }
        Exp::Kind(_, value) => eval(value).map(|_| Scalar),
        Exp::Unwrap(tag, value) => {
            let source = eval(value)?;
            if let Union(name) = source {
                if let Some(variants) = types.unions.get(&name) {
                    let (_, payload) = variants.iter().find(|(ctor, _)| ctor == tag)?;
                    return variants
                        .iter()
                        .all(|(ctor, _)| ctor == tag || excludes(value, *tag, Some(*ctor)))
                        .then(|| LocalSlot::initialized(payload));
                }
            }
            (source == Constructor(*tag) || excludes(value, *tag, None)).then_some(Init)
        }
        Exp::Call(op, args) => {
            let args = args.iter().map(eval).collect::<Option<Vec<_>>>()?;
            match (op, args.as_slice()) {
                (Op::Not | Op::IsEmpty, [_])
                | (Op::And | Op::Or | Op::Gt | Op::Gteq | Op::Lt | Op::Lteq | Op::Add | Op::Sub, [_, _]) => {
                    Some(Scalar)
                }
                (Op::Eq | Op::Neq, [a, b]) => a.equal(*b),
                (Op::Bvnot, [a]) => a.width().map(FixedBits),
                (Op::Bvor | Op::Bvxor | Op::Bvand | Op::Bvadd | Op::Bvsub | Op::Bvmul, [a, b]) if a == b => {
                    a.width().map(FixedBits)
                }
                (Op::Concat, [a, b]) => a.width()?.checked_add(b.width()?).map(FixedBits),
                (Op::Bvaccess, [a, index]) => a.access(*index),
                (Op::ZeroExtend(len), [a]) if *len >= a.width()? => Some(FixedBits(*len)),
                (Op::Signed(64) | Op::Unsigned(64), [a]) if a.width()? <= 64 => Some(Scalar),
                (Op::Slice(len), [a, I64(start) | Int(start)]) => a.slice(u32::try_from(*start).ok()?, *len),
                (Op::SetSlice, [a, I64(start), update]) => {
                    a.slice(u32::try_from(*start).ok()?, update.width()?)?;
                    Some(*a)
                }
                _ => None,
            }
        }
    }
}

pub(super) fn unary(name: &str, a: LocalSlot) -> Option<LocalSlot> {
    match name {
        "not" | "bit_to_bool" | "neg_int" | "undefined_unit" | "sail_putchar" | "sleep_request" | "wakeup_request" => {
            Some(Scalar)
        }
        "%i64->%i" => Some(match a {
            I64(n) => Int(n),
            _ => Scalar,
        }),
        "%i->%i64" => match a {
            Int(n) => Some(I64(n)),
            _ => None,
        },
        "isla_bool_to_bit" | "one_if" | "zero_if" => Some(FixedBits(1)),
        "not_bits" | "isla_reverse_bits" | "isla_cpop" => a.width().map(FixedBits),
        "isla_cpopw" if a.width()? >= 32 => Some(a),
        "isla_brev8" | "isla_rev8" if a.width()? % 8 == 0 => Some(a),
        "sail_unsigned" if a.width()? < 128 => Some(Scalar),
        "sail_signed" if a.width()? <= 128 => Some(Scalar),
        "count_leading_zeros" | "count_trailing_zeros" | "isla_count_ones" => a.width().map(|_| Scalar),
        "length" => match a {
            FixedBits(n) | Vector(n) => Some(Int(n.into())),
            _ => Some(Scalar),
        },
        "zeros" | "ones" => a.nat().map(FixedBits),
        "hex_str" | "dec_str" | "string_of_int" | "string_of_bits" | "decimal_string_of_bits" => Some(Init),
        "round_nearest_ties_to_even"
        | "round_nearest_ties_to_away"
        | "round_toward_positive"
        | "round_toward_negative"
        | "round_toward_zero"
        | "fp16_nan"
        | "fp32_nan"
        | "fp64_nan"
        | "fp128_nan"
        | "fp16_inf"
        | "fp32_inf"
        | "fp64_inf"
        | "fp128_inf"
        | "fp16_negative_inf"
        | "fp32_negative_inf"
        | "fp64_negative_inf"
        | "fp128_negative_inf"
        | "fp16_zero"
        | "fp32_zero"
        | "fp64_zero"
        | "fp128_zero"
        | "fp16_negative_zero"
        | "fp32_negative_zero"
        | "fp64_negative_zero"
        | "fp128_negative_zero"
        | "fp_abs"
        | "fp_neg" => Some(Init),
        "fp_is_normal" | "fp_is_subnormal" | "fp_is_zero" | "fp_is_infinite" | "fp_is_nan" | "fp_is_negative"
        | "fp_is_positive" => Some(Scalar),
        "fp16_from_ieee" if a == FixedBits(16) => Some(Init),
        "fp32_from_ieee" if a == FixedBits(32) => Some(Init),
        "fp64_from_ieee" if a == FixedBits(64) => Some(Init),
        "fp128_from_ieee" if a == FixedBits(128) => Some(Init),
        "fp16_to_ieee" => Some(FixedBits(16)),
        "fp32_to_ieee" => Some(FixedBits(32)),
        "fp64_to_ieee" => Some(FixedBits(64)),
        "fp128_to_ieee" => Some(FixedBits(128)),
        _ => None,
    }
}

pub(super) fn binary(name: &str, a: LocalSlot, b: LocalSlot) -> Option<LocalSlot> {
    match name {
        "and_bool" | "strict_and_bool" | "or_bool" | "strict_or_bool" | "eq_bool" | "eq_int" | "lt" | "lteq" | "gt"
        | "gteq" | "add_int" | "sub_int" | "mult_int" | "min_int" | "max_int" | "print_int" | "prerr_int"
        | "print_bits" | "prerr_bits" => Some(Scalar),
        "eq_anything" => a.equal(b),
        "eq_bits" | "eq_bit" | "neq_bits" | "lt_bits_u" | "lteq_bits_u" | "gt_bits_u" | "gteq_bits_u" if a == b => {
            a.width().map(|_| Scalar)
        }
        // B129 的具体值比较调用 signed()，第 129 位不一定是符号扩展。
        "lt_bits_s" | "lteq_bits_s" | "gt_bits_s" | "gteq_bits_s" if a == b && a.width()? <= 128 => Some(Scalar),
        "and_bits" | "or_bits" | "xor_bits" | "add_bits" | "sub_bits" if a == b => a.width().map(FixedBits),
        "add_bits_int" | "sub_bits_int" | "shiftl" | "shiftr" | "arith_shiftr" => a.width().map(FixedBits),
        "shift_bits_left" | "shift_bits_right" if b.width().is_some() => a.width().map(FixedBits),
        "append" | "append_64" => a.width()?.checked_add(b.width()?).map(FixedBits),
        "zero_extend" | "sign_extend" if b.nat()? >= a.width()? => Some(FixedBits(b.nat()?)),
        "sail_truncate" | "sail_truncateLSB" => a.slice(0, b.nat()?),
        "vector_access" => a.access(b),
        "cons" | "concat_str" => Some(Init),
        "eq_string" => Some(Scalar),
        "prefix_popcount" if b.nat()? > 0 => a.width().map(Vector),
        "align_bits" if a.width()? < 128 && b.nat()? > 0 => Some(a),
        "carryless_mul" | "isla_carryless_mul" if a == b => a.width()?.checked_mul(2).map(FixedBits),
        "isla_clmul" | "isla_clmulh" | "isla_clmulr" | "isla_carryless_mulr"
            if a == b && a.width()?.checked_mul(2).is_some() =>
        {
            Some(a)
        }
        "isla_xperm4" if a == b && a.width()? % 4 == 0 => Some(a),
        "isla_xperm8" if a == b && a.width()? % 8 == 0 => Some(a),
        "fp_sqrt"
        | "fp_round_to_integral"
        | "fp16_convert"
        | "fp32_convert"
        | "fp64_convert"
        | "fp128_convert"
        | "fp_rem"
        | "fp_min"
        | "fp_max" => Some(Init),
        "fp16_from_signed"
        | "fp32_from_signed"
        | "fp64_from_signed"
        | "fp128_from_signed"
        | "fp16_from_unsigned"
        | "fp32_from_unsigned"
        | "fp64_from_unsigned"
        | "fp128_from_unsigned" => b.width().map(|_| Init),
        "fp_lteq" | "fp_lt" | "fp_gteq" | "fp_gt" | "fp_eq" => Some(Scalar),
        "fp_to_signed16" | "fp_to_unsigned16" | "fp32_to_bf16" => Some(FixedBits(16)),
        "fp_to_signed32" | "fp_to_unsigned32" => Some(FixedBits(32)),
        "fp_to_signed64" | "fp_to_unsigned64" => Some(FixedBits(64)),
        "fp_to_signed128" | "fp_to_unsigned128" => Some(FixedBits(128)),
        _ => None,
    }
}

pub(super) fn variadic(name: &str, args: &[LocalSlot]) -> Option<LocalSlot> {
    match (name, args) {
        ("slice", [a, start, len]) => a.slice(start.nat()?, len.nat()?),
        ("vector_subrange", [a, hi, lo]) if hi.nat()? < a.width()? => {
            Some(FixedBits(hi.nat()?.checked_sub(lo.nat()?)? + 1))
        }
        ("vector_update", [a @ Vector(n), index, _]) if index.nat()? < *n => Some(*a),
        ("vector_update", [a, index, FixedBits(1)]) => a.slice(index.nat()?, 1).map(|_| *a),
        ("bitvector_update", [a, I64(index), FixedBits(1)]) => a.slice(u32::try_from(*index).ok()?, 1).map(|_| *a),
        ("vector_update_subrange", [a, hi, lo, update])
            if hi.nat()?.checked_sub(lo.nat()?)?.checked_add(1)? == update.width()? =>
        {
            a.slice(lo.nat()?, update.width()?).map(|_| *a)
        }
        ("set_slice", [_, _, a, start, update]) => a.slice(start.nat()?, update.width()?).map(|_| *a),
        ("get_slice_int", [len, _, start]) => FixedBits(128).slice(start.nat()?, len.nat()?),
        ("set_slice_int", [_, _, start, update]) => FixedBits(128).slice(start.nat()?, update.width()?).map(|_| Scalar),
        ("isla_mux2", [FixedBits(1), a, b]) if a == b => a.width().map(FixedBits),
        ("ite", [_, a, b]) => a.equal(*b).map(|_| a.common(*b)),
        ("isla_select_int", [_, _, _]) | ("platform_barrier", _) => Some(Scalar),
        ("fp_add" | "fp_sub" | "fp_mul" | "fp_div", [_, _, _]) | ("fp_fma", [_, _, _, _]) => Some(Init),
        _ => None,
    }
}
