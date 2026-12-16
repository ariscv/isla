//! 格式化只记录源值。相等比较尽量直接比较源位向量，拼接边界不同时才比较编码后的字节。
use super::*;
use crate::ir::TextFormat;

fn unsigned(bits: &[bool]) -> num_bigint::BigUint {
    let bytes: Vec<u8> = bits
        .chunks(8)
        .map(|chunk| chunk.iter().enumerate().fold(0, |value, (bit, set)| value | (u8::from(*set) << bit)))
        .collect();
    num_bigint::BigUint::from_bytes_le(&bytes)
}

pub(crate) fn render(fmt: TextFormat, bits: &[bool]) -> String {
    match fmt {
        TextFormat::Bits => {
            let mut bytes = Vec::new();
            crate::simplify::write_bits_prefix(&mut bytes, "0", true, bits).unwrap();
            String::from_utf8(bytes).unwrap()
        }
        TextFormat::Hex => format!("0x{:x}", unsigned(bits)),
        TextFormat::Decimal => {
            let mut n = num_bigint::BigInt::from(unsigned(bits));
            if bits.last() == Some(&true) {
                n -= num_bigint::BigInt::from(1) << bits.len();
            }
            n.to_string()
        }
    }
}

pub(super) fn is_string<B>(val: &Val<B>) -> bool {
    match val {
        Val::String(_) | Val::FormattedString(..) | Val::StringConcat(_) => true,
        Val::Guarded(_, pair) => is_string(&pair.0) && is_string(&pair.1),
        _ => false,
    }
}

pub(super) fn concretize<B: BV>(value: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if matches!(value, Val::String(_)) || !is_string(&value) {
        return Ok(value);
    }
    if let Val::FormattedString(fmt, sym, width @ 1..=128, None) = value {
        // 延后查询的区域仍可通过有限域证明唯一值。保留原位宽和补码格式。
        if let Some(n) = proven_symbolic_i128(sym, solver, info)? {
            let Exp::Bits(ref bits) = smt_i128::<Sym>(n) else { unreachable!() };
            return Ok(Val::String(render(fmt, &bits[..width as usize])));
        }
        return Ok(value);
    }
    concretize_unique_scalar(value, solver, info)
}

pub(super) fn format<B: BV>(
    value: Val<B>,
    fmt: TextFormat,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match replace_mixed_bits(value, solver, info)? {
        Val::SymBits { data, len, cap } => Ok(Val::FormattedString(fmt, data, cap, Some(len))),
        Val::Symbolic(sym) => {
            let width = solver.length(sym).ok_or_else(|| ExecError::Type("格式化要求位向量".into(), info))?;
            Ok(match solver.structural_bits(sym) {
                Some(bits) => Val::String(render(fmt, &bits)),
                None => Val::FormattedString(fmt, sym, width, None),
            })
        }
        Val::Guarded(g, pair) => {
            Ok(Val::Guarded(g, Box::new((format(pair.0, fmt, solver, info)?, format(pair.1, fmt, solver, info)?))))
        }
        Val::Bits(bits) => Ok(Val::String(render(fmt, &bits.to_vec()))),
        Val::I64(n) => Ok(Val::String(if fmt == TextFormat::Hex { format!("0x{n:x}") } else { n.to_string() })),
        Val::I128(n) => Ok(Val::String(if fmt == TextFormat::Hex { format!("0x{n:x}") } else { n.to_string() })),
        value => Err(ExecError::Type(format!("文本格式化不支持 {value:?}"), info)),
    }
}

/// 反解后再按原格式渲染，检查符号位、前导零、前缀和位宽。
fn parse(fmt: TextFormat, width: u32, text: &str) -> Option<Vec<bool>> {
    use num_bigint::BigInt;
    let n = match fmt {
        TextFormat::Bits => {
            let digits = text.strip_prefix(if width % 4 == 0 { "0x" } else { "0b" })?;
            let radix = if text.starts_with("0x") { 16 } else { 2 };
            BigInt::parse_bytes(digits.as_bytes(), radix)?
        }
        TextFormat::Hex => BigInt::parse_bytes(text.strip_prefix("0x")?.as_bytes(), 16)?,
        TextFormat::Decimal => text.parse().ok()?,
    };
    let bits: Vec<_> = (0..width).map(|i| n.bit(u64::from(i))).collect();
    (render(fmt, &bits) == text).then_some(bits)
}

pub(super) fn equal<B: BV>(
    lhs: &Val<B>,
    rhs: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    use Val::*;
    let expr = match (lhs, rhs) {
        _ if lhs == rhs => return Ok(Bool(true)),
        (FormattedString(fmt, sym, w, None), String(literal))
        | (String(literal), FormattedString(fmt, sym, w, None)) => {
            let Some(bits) = parse(*fmt, *w, literal) else {
                return Ok(Bool(false));
            };
            Exp::Eq(Box::new(Exp::Var(*sym)), Box::new(Exp::Bits(bits)))
        }
        (FormattedString(a, x, n, l), FormattedString(b, y, m, r)) if a == b && n == m && l == r => {
            Exp::Eq(Box::new(Exp::Var(*x)), Box::new(Exp::Var(*y)))
        }
        (FormattedString(TextFormat::Bits, data, cap, Some(len)), String(literal))
        | (String(literal), FormattedString(TextFormat::Bits, data, cap, Some(len))) => {
            let width = if let Some(digits) = literal.strip_prefix("0b") {
                digits.len()
            } else if let Some(digits) = literal.strip_prefix("0x") {
                digits.len().saturating_mul(4)
            } else {
                return Ok(Bool(false));
            };
            if width > *cap as usize {
                return Ok(Bool(false));
            }
            let mut bits = if width == 0 && literal == "0x" {
                vec![]
            } else if let Some(bits) = parse(TextFormat::Bits, width as u32, literal) {
                bits
            } else {
                return Ok(Bool(false));
            };
            bits.resize(*cap as usize, false);
            let equal = Exp::Eq(Box::new(Exp::Var(*data)), Box::new(Exp::Bits(bits)));
            let width = Exp::Eq(Box::new(Exp::Var(*len)), Box::new(smt_i128(width as i128)));
            Exp::And(Box::new(width), Box::new(equal))
        }
        (StringConcat(pair), String(s)) | (String(s), StringConcat(pair)) => {
            if let String(prefix) = &pair.0 {
                let Some(rest) = s.strip_prefix(prefix) else { return Ok(Bool(false)) };
                return eq_string(pair.1.clone(), String(rest.into()), solver, info);
            }
            if let String(suffix) = &pair.1 {
                let Some(rest) = s.strip_suffix(suffix) else { return Ok(Bool(false)) };
                return eq_string(pair.0.clone(), String(rest.into()), solver, info);
            }
            packed_equal(lhs, rhs, solver, info)
        }
        _ => packed_equal(lhs, rhs, solver, info),
    };
    solver.define_const(expr, info).into()
}

// 数据靠低位存放，左侧补零。实际字节数单独保存，保留开头的 NUL。
struct Packed {
    data: Exp<Sym>,
    capacity: u32,
    length: Exp<Sym>,
}

fn extend(exp: Exp<Sym>, from: u32, to: u32) -> Exp<Sym> {
    if from == to {
        exp
    } else if from < to {
        Exp::ZeroExtend(to - from, Box::new(exp))
    } else {
        Exp::Extract(to - 1, 0, Box::new(exp))
    }
}

impl Packed {
    fn literal(text: &str) -> Self {
        let mut bits: Vec<_> = text.bytes().rev().flat_map(|byte| (0..8).map(move |i| byte >> i & 1 != 0)).collect();
        if bits.is_empty() {
            bits.resize(8, false);
        }
        Self { capacity: bits.len().try_into().unwrap(), data: Exp::Bits(bits), length: bits64(text.len() as u64, 32) }
    }

    fn join(self, right: Self) -> Self {
        let cap = self.capacity.checked_add(right.capacity).unwrap();
        let shift = Exp::Bvshl(Box::new(extend(right.length.clone(), 32, cap)), Box::new(bits64(3, cap)));
        let left = Exp::Bvshl(Box::new(extend(self.data, self.capacity, cap)), Box::new(shift));
        Self {
            capacity: cap,
            data: Exp::Bvor(Box::new(left), Box::new(extend(right.data, right.capacity, cap))),
            length: Exp::Bvadd(Box::new(self.length), Box::new(right.length)),
        }
    }

    fn select(g: Exp<Sym>, yes: Self, no: Self) -> Self {
        let capacity = yes.capacity.max(no.capacity);
        Self {
            data: Exp::Ite(
                Box::new(g.clone()),
                Box::new(extend(yes.data, yes.capacity, capacity)),
                Box::new(extend(no.data, no.capacity, capacity)),
            ),
            length: Exp::Ite(Box::new(g), Box::new(yes.length), Box::new(no.length)),
            capacity,
        }
    }
}

fn packed<B: BV>(v: &Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Packed {
    use Exp::*;
    let (fmt, source, width, length) = match v {
        Val::String(s) => return Packed::literal(s),
        Val::StringConcat(pair) => return packed(&pair.0, solver, info).join(packed(&pair.1, solver, info)),
        Val::Guarded(g, pair) => {
            return Packed::select(Var(*g), packed(&pair.0, solver, info), packed(&pair.1, solver, info))
        }
        Val::FormattedString(fmt, sym, w, len) => (*fmt, *sym, *w, *len),
        _ => unreachable!("文本编码要求字符串"),
    };
    if let Some(len) = length {
        // 两种前缀的选择只依赖长度。第 i 个字符的存在条件直接引用该长度。
        if fmt == TextFormat::Bits {
            let mut enc = |step: u32| {
                let mut digits = Packed::literal(if step == 4 { "0x" } else { "0b" });
                for i in (0..width.div_ceil(step)).rev() {
                    let low = i * step;
                    let high = (low + step).min(width) - 1;
                    let digit = extend(Extract(high, low, Box::new(Var(source))), high - low + 1, 8);
                    let offset = Ite(
                        Box::new(Bvult(Box::new(digit.clone()), Box::new(bits64(10, 8)))),
                        Box::new(bits64(48, 8)),
                        Box::new(bits64(55, 8)),
                    );
                    let byte =
                        Packed { data: Bvadd(Box::new(digit), Box::new(offset)), capacity: 8, length: bits64(1, 32) };
                    let present = Bvugt(Box::new(Var(len)), Box::new(smt_i128(low as i128)));
                    digits = digits.join(Packed::select(present, byte, Packed::literal("")));
                    digits.data = Var(solver.define_bitvector(digits.data, info));
                    digits.length = Var(solver.define_bitvector(digits.length, info));
                }
                digits
            };
            let hex = Eq(Box::new(Extract(1, 0, Box::new(Var(len)))), Box::new(bits64(0, 2)));
            return Packed::select(hex, enc(4), enc(1));
        }
        // 将有效位的符号位移到承载宽度最高位，再算术右移回原位。
        let shift = extend(Bvsub(Box::new(smt_i128(width as i128)), Box::new(Var(len))), 128, width);
        let signed = Bvashr(Box::new(Bvshl(Box::new(Var(source)), Box::new(shift.clone()))), Box::new(shift));
        let source = solver.define_bitvector(signed, info);
        return packed(&Val::<B>::FormattedString(fmt, source, width, None), solver, info);
    }
    let decimal = fmt == TextFormat::Decimal;
    let fixed = fmt == TextFormat::Bits;
    let hex = !decimal && (!fixed || width % 4 == 0);
    let step = if hex { 4 } else { 1 };
    let radix = if decimal { 10 } else { 1 << step };
    let negative = Bvslt(Box::new(Var(source)), Box::new(bits64(0, width)));
    let prefix = match fmt {
        TextFormat::Bits => Packed::literal(if hex { "0x" } else { "0b" }),
        TextFormat::Hex => Packed::literal("0x"),
        TextFormat::Decimal => Packed::select(negative.clone(), Packed::literal("-"), Packed::literal("")),
    };
    // 至少四位才能表示除数 10。绝对值用无符号数，可容纳最负数的幅度。
    let w = width.max(4);
    let value = if decimal {
        Ite(Box::new(negative), Box::new(Bvneg(Box::new(Var(source)))), Box::new(Var(source)))
    } else {
        Var(source)
    };
    let mut value = solver.define_bitvector(extend(value, width, w), info);
    let count =
        if decimal { ((u64::from(width) * 30103).div_ceil(100000)).max(1) as u32 } else { width.div_ceil(step) };
    let mut digits = Vec::new();
    for i in 0..count {
        let digit = if decimal {
            Bvurem(Box::new(Var(value)), Box::new(bits64(radix, w)))
        } else {
            Extract(step - 1, 0, Box::new(Var(value)))
        };
        let digit = extend(digit, if decimal { w } else { step }, 8);
        let base = if hex {
            Ite(
                Box::new(Bvult(Box::new(digit.clone()), Box::new(bits64(10, 8)))),
                Box::new(bits64(48, 8)),
                Box::new(bits64(if fixed { 55 } else { 87 }, 8)),
            )
        } else {
            bits64(48, 8)
        };
        let byte = Packed { data: Bvadd(Box::new(digit), Box::new(base)), capacity: 8, length: bits64(1, 32) };
        digits.push(if fixed || i == 0 {
            byte
        } else {
            Packed::select(Neq(Box::new(Var(value)), Box::new(bits64(0, w))), byte, Packed::literal(""))
        });
        if i + 1 < count {
            let next = if decimal {
                Bvudiv(Box::new(Var(value)), Box::new(bits64(radix, w)))
            } else {
                Bvlshr(Box::new(Var(value)), Box::new(bits64(u64::from(step), w)))
            };
            value = solver.define_bitvector(next, info);
        }
    }
    digits.into_iter().rev().fold(prefix, |out, digit| {
        let mut joined = out.join(digit);
        // 长二进制串逐位记录定义，避免翻译嵌套移位时耗尽调用栈。
        joined.data = Var(solver.define_bitvector(joined.data, info));
        joined.length = Var(solver.define_bitvector(joined.length, info));
        joined
    })
}

fn packed_equal<B: BV>(a: &Val<B>, b: &Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Exp<Sym> {
    let a = packed(a, solver, info);
    let b = packed(b, solver, info);
    let width = a.capacity.max(b.capacity);
    Exp::And(
        Box::new(Exp::Eq(Box::new(a.length), Box::new(b.length))),
        Box::new(Exp::Eq(Box::new(extend(a.data, a.capacity, width)), Box::new(extend(b.data, b.capacity, width)))),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b129::B129;
    use crate::smt::{configure_tastic, Config, Context, SmtResult, Tactic};

    #[test]
    fn sail_text_format_matches_concrete_symbolic_and_concatenated_bytes() -> Result<(), ExecError> {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        let info = SourceLoc::unknown();
        let wide = format!("0b{}", "1".repeat(129));
        for (value, fmt, expected) in [
            (B129::new(0xab, 8), TextFormat::Bits, "0xAB"),
            (B129::ones(129), TextFormat::Bits, wide.as_str()),
            (B129::new(0xf6, 8), TextFormat::Hex, "0xf6"),
        ] {
            let bits = value.to_vec();
            assert_eq!(render(fmt, &bits), expected);
            let sym = solver.declare_bitvector(value.len(), info);
            let text = format(Val::Symbolic(sym), fmt, &mut solver, info)?;
            let literal = Val::String(expected.to_owned());
            let comparison = eq_string(text.clone(), literal.clone(), &mut solver, info)?;
            solver.assert_eq(Exp::Var(sym), Exp::Bits(bits));
            assert_eq!(solver.check_sat(info), SmtResult::Sat);
            assert_eq!(crate::smt::Model::new(&mut solver).get_val(&comparison)?, Val::Bool(true));
            let packed = packed_equal(&text, &literal, &mut solver, info);
            assert_eq!(solver.check_sat_with(&Exp::Not(Box::new(packed)), info), SmtResult::Unsat);
        }
        Ok(())
    }
}
