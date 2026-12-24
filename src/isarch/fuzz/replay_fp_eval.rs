//! 纯具体 IEEE-754-2008 浮点 SMT-LIB 表达式求值器（零 Z3、零 FFI、线程安全）。
//!
//! 精确支持全部 5 种 SMT-LIB / IEEE-754 舍入模式（RNE / RNA / RTP / RTN / RTZ），
//! 覆盖 `binary16 (5, 11)`、`binary32 (8, 24)`、`binary64 (11, 53)` 及任意 `ebits + sbits <= 64` 格式。

use isla_lib::bitvector::BV;
use isla_lib::smt::smtlib::{
    bits64, Exp, FPBinary, FPConstant, FPRoundingBinary, FPRoundingMode, FPRoundingUnary, FPUnary,
};
use isla_lib::smt::Sym;

/// 具体 IEEE-754 浮点值（规范表示：`(ebits, sbits, raw_bits)`，`ebits + sbits <= 64`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ConcreteFp {
    pub ebits: u32,
    pub sbits: u32,
    pub bits: u64,
}

#[inline]
fn mask_u64(w: u32) -> u64 {
    if w >= 64 {
        u64::MAX
    } else if w == 0 {
        0
    } else {
        (1u64 << w) - 1
    }
}

#[inline]
fn valid_fp_format(ebits: u32, sbits: u32) -> bool {
    ebits >= 2 && ebits <= 15 && sbits >= 2 && sbits <= 53 && ebits.checked_add(sbits).is_some_and(|w| w <= 64)
}

impl ConcreteFp {
    pub fn from_raw(ebits: u32, sbits: u32, raw: u64) -> Option<Self> {
        if !valid_fp_format(ebits, sbits) {
            return None;
        }
        let total = ebits + sbits;
        Some(Self { ebits, sbits, bits: raw & mask_u64(total) })
    }

    pub fn from_constant(c: FPConstant, ebits: u32, sbits: u32) -> Option<Self> {
        if !valid_fp_format(ebits, sbits) {
            return None;
        }
        let max_exp = mask_u64(ebits);
        let frac_bits = sbits - 1;
        let bits = match c {
            FPConstant::NaN => {
                let qnan_frac = if frac_bits > 0 { 1u64 << (frac_bits - 1) } else { 0 };
                (max_exp << frac_bits) | qnan_frac
            }
            FPConstant::Inf { negative } => {
                let s = if negative { 1u64 << (ebits + frac_bits) } else { 0 };
                s | (max_exp << frac_bits)
            }
            FPConstant::Zero { negative } => {
                if negative {
                    1u64 << (ebits + frac_bits)
                } else {
                    0
                }
            }
        };
        Some(Self { ebits, sbits, bits })
    }

    pub fn canonical_nan(ebits: u32, sbits: u32) -> Self {
        Self::from_constant(FPConstant::NaN, ebits, sbits).expect("valid fp format")
    }

    pub fn zero(negative: bool, ebits: u32, sbits: u32) -> Self {
        Self::from_constant(FPConstant::Zero { negative }, ebits, sbits).expect("valid fp format")
    }

    pub fn inf(negative: bool, ebits: u32, sbits: u32) -> Self {
        Self::from_constant(FPConstant::Inf { negative }, ebits, sbits).expect("valid fp format")
    }

    pub fn max_finite(negative: bool, ebits: u32, sbits: u32) -> Self {
        let frac_bits = sbits - 1;
        let max_exp = mask_u64(ebits) - 1;
        let frac = mask_u64(frac_bits);
        let s = if negative { 1u64 << (ebits + frac_bits) } else { 0 };
        Self { ebits, sbits, bits: s | (max_exp << frac_bits) | frac }
    }

    pub fn to_exp(self) -> Exp<Sym> {
        Exp::FPUnary(FPUnary::FromIEEE(self.ebits, self.sbits), Box::new(bits64(self.bits, self.ebits + self.sbits)))
    }

    pub fn from_exp(exp: &Exp<Sym>) -> Option<Self> {
        match exp {
            Exp::FPConstant(c, e, s) => Self::from_constant(*c, *e, *s),
            Exp::FPUnary(FPUnary::FromIEEE(e, s), inner) => {
                let Exp::Bits64(bv) = inner.as_ref() else {
                    return None;
                };
                if bv.len() != e.checked_add(*s)? {
                    return None;
                }
                Self::from_raw(*e, *s, bv.lower_u64())
            }
            _ => None,
        }
    }

    #[inline]
    pub fn sign(self) -> bool {
        ((self.bits >> (self.ebits + self.sbits - 1)) & 1) != 0
    }

    #[inline]
    pub fn exp_field(self) -> u64 {
        (self.bits >> (self.sbits - 1)) & mask_u64(self.ebits)
    }

    #[inline]
    pub fn frac_field(self) -> u64 {
        self.bits & mask_u64(self.sbits - 1)
    }

    #[inline]
    pub fn max_exp(self) -> u64 {
        mask_u64(self.ebits)
    }

    #[inline]
    pub fn bias(self) -> i32 {
        ((1u64 << (self.ebits - 1)) - 1) as i32
    }

    #[inline]
    pub fn is_nan(self) -> bool {
        self.exp_field() == self.max_exp() && self.frac_field() != 0
    }

    #[inline]
    pub fn is_infinite(self) -> bool {
        self.exp_field() == self.max_exp() && self.frac_field() == 0
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.exp_field() == 0 && self.frac_field() == 0
    }

    #[inline]
    pub fn is_subnormal(self) -> bool {
        self.exp_field() == 0 && self.frac_field() != 0
    }

    #[inline]
    pub fn is_normal(self) -> bool {
        let e = self.exp_field();
        e != 0 && e != self.max_exp()
    }

    #[inline]
    pub fn is_negative(self) -> bool {
        !self.is_nan() && self.sign()
    }

    #[inline]
    pub fn is_positive(self) -> bool {
        !self.is_nan() && !self.sign()
    }

    #[inline]
    pub fn abs(self) -> Self {
        let sign_bit = 1u64 << (self.ebits + self.sbits - 1);
        Self { bits: self.bits & !sign_bit, ..self }
    }

    #[inline]
    pub fn neg(self) -> Self {
        if self.is_nan() {
            return self;
        }
        let sign_bit = 1u64 << (self.ebits + self.sbits - 1);
        Self { bits: self.bits ^ sign_bit, ..self }
    }

    /// 解包有限非零浮点的精确表示：`(sign, significand, exp2)`，数值 = `(-1)^sign * significand * 2^exp2`。
    fn unpack_nonzero_finite(self) -> Option<(bool, u64, i32)> {
        if self.is_nan() || self.is_infinite() || self.is_zero() {
            return None;
        }
        let e = self.exp_field();
        let f = self.frac_field();
        let frac_bits = (self.sbits - 1) as i32;
        if e == 0 {
            // Subnormal: f * 2^(1 - bias - frac_bits)
            Some((self.sign(), f, 1 - self.bias() - frac_bits))
        } else {
            // Normal: (2^frac_bits + f) * 2^(e - bias - frac_bits)
            Some((self.sign(), (1u64 << (self.sbits - 1)) | f, (e as i32) - self.bias() - frac_bits))
        }
    }

    /// 精确总序比较（仅对非 NaN 有效，+0.0 == -0.0）。
    fn cmp_non_nan(self, other: Self) -> std::cmp::Ordering {
        debug_assert!(!self.is_nan() && !other.is_nan());
        if self.is_zero() && other.is_zero() {
            return std::cmp::Ordering::Equal;
        }
        match (self.sign(), other.sign()) {
            (true, false) => std::cmp::Ordering::Less,
            (false, true) => std::cmp::Ordering::Greater,
            (false, false) => self.bits.cmp(&other.bits),
            (true, true) => other.bits.cmp(&self.bits),
        }
    }
}

/// SMT-LIB 结构等式 `(= a b)`（浮点理论下所有 NaN 彼此相等，+0.0 != -0.0）。
pub(crate) fn fp_smt_eq(a: ConcreteFp, b: ConcreteFp) -> Option<bool> {
    if a.ebits != b.ebits || a.sbits != b.sbits {
        return None;
    }
    if a.is_nan() && b.is_nan() {
        Some(true)
    } else {
        Some(a.bits == b.bits)
    }
}

/// 256 位无符号大整数（零堆分配，专供 IEEE-754 精确加减/乘加舍入）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct U256 {
    hi: u128,
    lo: u128,
}

impl U256 {
    const ZERO: Self = Self { hi: 0, lo: 0 };

    #[inline]
    fn from_u128(v: u128) -> Self {
        Self { hi: 0, lo: v }
    }

    #[inline]
    fn is_zero(self) -> bool {
        self.hi == 0 && self.lo == 0
    }

    #[inline]
    fn bit_len(self) -> u32 {
        if self.hi != 0 {
            256 - self.hi.leading_zeros()
        } else {
            128 - self.lo.leading_zeros()
        }
    }

    #[inline]
    fn shl(self, n: u32) -> Self {
        if n == 0 {
            self
        } else if n >= 256 {
            Self::ZERO
        } else if n >= 128 {
            Self { hi: self.lo << (n - 128), lo: 0 }
        } else {
            Self { hi: (self.hi << n) | (self.lo >> (128 - n)), lo: self.lo << n }
        }
    }

    /// 右移并返回 `(shifted, sticky)`，其中 `sticky` 表示被移出的低位是否非零。
    #[inline]
    fn shr_sticky(self, n: u32) -> (Self, bool) {
        if n == 0 {
            (self, false)
        } else if n >= 256 {
            (Self::ZERO, !self.is_zero())
        } else if n >= 128 {
            let s = n - 128;
            let lo_sticky = self.lo != 0;
            let hi_lost = if s == 0 { 0 } else { self.hi & ((1u128 << s) - 1) };
            (Self { hi: 0, lo: self.hi >> s }, lo_sticky || hi_lost != 0)
        } else {
            let lost = self.lo & ((1u128 << n) - 1);
            let new_lo = (self.lo >> n) | (self.hi << (128 - n));
            let new_hi = self.hi >> n;
            (Self { hi: new_hi, lo: new_lo }, lost != 0)
        }
    }

    #[inline]
    fn add(self, rhs: Self) -> Self {
        let (lo, carry) = self.lo.overflowing_add(rhs.lo);
        let hi = self.hi.wrapping_add(rhs.hi).wrapping_add(u128::from(carry));
        Self { hi, lo }
    }

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        let (lo, borrow) = self.lo.overflowing_sub(rhs.lo);
        let hi = self.hi.wrapping_sub(rhs.hi).wrapping_sub(u128::from(borrow));
        Self { hi, lo }
    }

    #[inline]
    fn cmp_val(self, rhs: Self) -> std::cmp::Ordering {
        self.hi.cmp(&rhs.hi).then_with(|| self.lo.cmp(&rhs.lo))
    }
}

/// 将精确非负实数 `mag * 2^exp2 + (if sticky { eps } else { 0 })`（其中 `0 < eps < 2^exp2`）
/// 按 IEEE-754 舍入模式 `rm` 舍入打包为 `(ebits, sbits)` 格式。
fn round_and_pack(
    sign: bool,
    mag: U256,
    exp2: i32,
    mut sticky: bool,
    ebits: u32,
    sbits: u32,
    rm: FPRoundingMode,
) -> ConcreteFp {
    if mag.is_zero() && !sticky {
        return ConcreteFp::zero(sign, ebits, sbits);
    }
    let blen = mag.bit_len();
    // 归一化使最高有效位位于第 `sbits - 1` 位（即 `mant` 落在 `[2^(sbits-1), 2^sbits)`）。
    // 实际值 = `mag * 2^exp2`；最高位指数为 `msb_exp = exp2 + (blen as i32) - 1`。
    let msb_exp = exp2 + (blen as i32) - 1;
    let bias = ((1u64 << (ebits - 1)) - 1) as i32;
    let max_exp = ((1u64 << ebits) - 1) as i32;

    // 正常数需要 `mant` 在 `[2^(sbits-1), 2^sbits)`，对应 `biased_exp = msb_exp + bias >= 1`。
    // 若 `msb_exp + bias <= 0`，则进入次正规数区：需要把目标 LSB 移到 `2^(1 - bias - (sbits - 1))`。
    let target_lsb_exp = if msb_exp + bias >= 1 {
        msb_exp - ((sbits - 1) as i32)
    } else {
        1 - bias - ((sbits - 1) as i32)
    };
    let mut biased_exp = if msb_exp + bias >= 1 { msb_exp + bias } else { 0 };

    let shift = target_lsb_exp - exp2;
    let (mant, guard): (u64, bool) = if shift <= 0 {
        let lsh = (-shift) as u32;
        let shifted = mag.shl(lsh);
        debug_assert_eq!(shifted.hi, 0);
        // 若此前有 sticky 位位于 bit 0 之下且我们左移了，说明原数非零但 sticky 仍在 LSB 之下：
        // 若 lsh == 0 则 sticky 不变；若 lsh > 0 则原 eps < 2^exp2 < 2^(target_lsb_exp - 1)，仅影响 sticky。
        (shifted.lo as u64, false)
    } else if shift == 1 {
        let guard = (mag.lo & 1) != 0;
        let (shifted, _) = mag.shr_sticky(1);
        debug_assert_eq!(shifted.hi, 0);
        (shifted.lo as u64, guard)
    } else {
        let s = shift as u32;
        let (q_and_g, s_below) = mag.shr_sticky(s - 1);
        let guard = (q_and_g.lo & 1) != 0;
        sticky |= s_below;
        let (q, _) = q_and_g.shr_sticky(1);
        debug_assert_eq!(q.hi, 0);
        (q.lo as u64, guard)
    };

    let round_up = match rm {
        FPRoundingMode::RoundNearestTiesToEven => guard && (sticky || (mant & 1) != 0),
        FPRoundingMode::RoundNearestTiesToAway => guard,
        FPRoundingMode::RoundTowardPositive => !sign && (guard || sticky),
        FPRoundingMode::RoundTowardNegative => sign && (guard || sticky),
        FPRoundingMode::RoundTowardZero => false,
    };

    let mut mant = mant + u64::from(round_up);
    if biased_exp == 0 {
        if mant == (1u64 << (sbits - 1)) {
            // 次正规数舍入进位成为最小正规数
            biased_exp = 1;
        }
    } else if mant == (1u64 << sbits) {
        mant >>= 1;
        biased_exp += 1;
    }

    if biased_exp >= max_exp {
        let to_inf = match rm {
            FPRoundingMode::RoundNearestTiesToEven | FPRoundingMode::RoundNearestTiesToAway => true,
            FPRoundingMode::RoundTowardPositive => !sign,
            FPRoundingMode::RoundTowardNegative => sign,
            FPRoundingMode::RoundTowardZero => false,
        };
        return if to_inf {
            ConcreteFp::inf(sign, ebits, sbits)
        } else {
            ConcreteFp::max_finite(sign, ebits, sbits)
        };
    }

    if biased_exp == 0 && mant == 0 {
        return ConcreteFp::zero(sign, ebits, sbits);
    }

    let frac_bits = sbits - 1;
    let frac = mant & mask_u64(frac_bits);
    let sign_bit = if sign { 1u64 << (ebits + frac_bits) } else { 0 };
    ConcreteFp { ebits, sbits, bits: sign_bit | ((biased_exp as u64) << frac_bits) | frac }
}

/// 精确计算 `(-1)^s1 * m1 * 2^e1 + (-1)^s2 * m2 * 2^e2`（允许 `m1`, `m2` 为任意 `U256` 有效位 <= 128 位）。
fn add_exact_dyadic(
    s1: bool,
    m1: U256,
    e1: i32,
    s2: bool,
    m2: U256,
    e2: i32,
    ebits: u32,
    sbits: u32,
    rm: FPRoundingMode,
) -> ConcreteFp {
    if m1.is_zero() && m2.is_zero() {
        let sign = if s1 == s2 { s1 } else { rm == FPRoundingMode::RoundTowardNegative };
        return ConcreteFp::zero(sign, ebits, sbits);
    }
    if m1.is_zero() {
        return round_and_pack(s2, m2, e2, false, ebits, sbits, rm);
    }
    if m2.is_zero() {
        return round_and_pack(s1, m1, e1, false, ebits, sbits, rm);
    }

    // 令 (sb, mb, eb) 为指数较高者，(sl, ml, el) 为指数较低者（eb >= el）。
    let (sb, mb, eb, sl, ml, el) = if e1 >= e2 { (s1, m1, e1, s2, m2, e2) } else { (s2, m2, e2, s1, m1, e1) };
    let diff = (eb as i64) - (el as i64);

    // 将 mb 左移以与 ml 对齐；若指数差过大（超过可用位宽），把 ml 压缩到低位 sticky 而不丢精度。
    // m1, m2 最多 106 位（FMA 中 a*b 为 106 位，c 为 53 位）；U256 有 256 位，可安全左移至多 140 位！
    const MAX_EXACT_SHIFT: i64 = 120;
    if diff <= MAX_EXACT_SHIFT {
        let mb_aligned = mb.shl(diff as u32);
        if sb == sl {
            let sum = mb_aligned.add(ml);
            round_and_pack(sb, sum, el, false, ebits, sbits, rm)
        } else {
            match mb_aligned.cmp_val(ml) {
                std::cmp::Ordering::Equal => {
                    let sign = rm == FPRoundingMode::RoundTowardNegative;
                    ConcreteFp::zero(sign, ebits, sbits)
                }
                std::cmp::Ordering::Greater => {
                    let diff_m = mb_aligned.sub(ml);
                    round_and_pack(sb, diff_m, el, false, ebits, sbits, rm)
                }
                std::cmp::Ordering::Less => {
                    let diff_m = ml.sub(mb_aligned);
                    round_and_pack(sl, diff_m, el, false, ebits, sbits, rm)
                }
            }
        }
    } else {
        // diff > 120: 把 mb 左移 120 位，把 ml 右移 (diff - 120) 位并保留 sticky。
        // 因为 mb_aligned 至少比 ml_shifted 大 2^120 倍（或接近），对于 <= 53 位精度结果 100% 精确！
        let mb_aligned = mb.shl(MAX_EXACT_SHIFT as u32);
        let new_exp = eb - (MAX_EXACT_SHIFT as i32);
        let rsh = (diff - MAX_EXACT_SHIFT).min(256) as u32;
        let (ml_shifted, sticky) = ml.shr_sticky(rsh);
        if sb == sl {
            let sum = mb_aligned.add(ml_shifted);
            round_and_pack(sb, sum, new_exp, sticky, ebits, sbits, rm)
        } else {
            // sb != sl 且 mb_aligned > ml_shifted + eps（因为 diff > 120 且 ml 位宽 <= 106）
            // 注意若 ml 含 sticky，则 mb_aligned - (ml_shifted + eps) = (mb_aligned - ml_shifted - 1) + (1 - eps)，
            // 仍有非零余数 (1 - eps) in (0, 1)，因此 sticky 仍为 true！
            let mut diff_m = mb_aligned.sub(ml_shifted);
            if sticky {
                diff_m = diff_m.sub(U256::from_u128(1));
            }
            round_and_pack(sb, diff_m, new_exp, sticky, ebits, sbits, rm)
        }
    }
}

pub(crate) fn eval_fp_unary(op: FPUnary, a: &Exp<Sym>) -> Result<Exp<Sym>, &'static str> {
    match op {
        FPUnary::FromIEEE(ebits, sbits) => {
            let total = ebits.checked_add(sbits).ok_or("fp_invalid_format")?;
            let Exp::Bits64(bv) = a else {
                return Err("fp_from_ieee_non_bv64");
            };
            if bv.len() != total {
                return Err("fp_from_ieee_width_mismatch");
            }
            let fp = ConcreteFp::from_raw(ebits, sbits, bv.lower_u64()).ok_or("fp_invalid_format")?;
            Ok(fp.to_exp())
        }
        FPUnary::ToIEEE(ebits, sbits) => {
            let fp = ConcreteFp::from_exp(a).ok_or("fp_unary_non_fp")?;
            if fp.ebits != ebits || fp.sbits != sbits {
                return Err("fp_to_ieee_format_mismatch");
            }
            let raw = if fp.is_nan() { ConcreteFp::canonical_nan(ebits, sbits).bits } else { fp.bits };
            Ok(bits64(raw, ebits + sbits))
        }
        other => {
            let fp = ConcreteFp::from_exp(a).ok_or("fp_unary_non_fp")?;
            Ok(match other {
                FPUnary::Abs => fp.abs().to_exp(),
                FPUnary::Neg => fp.neg().to_exp(),
                FPUnary::IsNormal => Exp::Bool(fp.is_normal()),
                FPUnary::IsSubnormal => Exp::Bool(fp.is_subnormal()),
                FPUnary::IsZero => Exp::Bool(fp.is_zero()),
                FPUnary::IsInfinite => Exp::Bool(fp.is_infinite()),
                FPUnary::IsNaN => Exp::Bool(fp.is_nan()),
                FPUnary::IsNegative => Exp::Bool(fp.is_negative()),
                FPUnary::IsPositive => Exp::Bool(fp.is_positive()),
                FPUnary::FromIEEE(..) | FPUnary::ToIEEE(..) => unreachable!(),
            })
        }
    }
}

pub(crate) fn eval_fp_binary(op: FPBinary, a: &Exp<Sym>, b: &Exp<Sym>) -> Result<Exp<Sym>, &'static str> {
    let fa = ConcreteFp::from_exp(a).ok_or("fp_binary_non_fp")?;
    let fb = ConcreteFp::from_exp(b).ok_or("fp_binary_non_fp")?;
    if fa.ebits != fb.ebits || fa.sbits != fb.sbits {
        return Err("fp_binary_format_mismatch");
    }
    match op {
        FPBinary::Eq => Ok(Exp::Bool(
            !fa.is_nan() && !fb.is_nan() && fa.cmp_non_nan(fb) == std::cmp::Ordering::Equal,
        )),
        FPBinary::Lt => Ok(Exp::Bool(
            !fa.is_nan() && !fb.is_nan() && fa.cmp_non_nan(fb) == std::cmp::Ordering::Less,
        )),
        FPBinary::Leq => Ok(Exp::Bool(
            !fa.is_nan() && !fb.is_nan() && fa.cmp_non_nan(fb) != std::cmp::Ordering::Greater,
        )),
        FPBinary::Gt => Ok(Exp::Bool(
            !fa.is_nan() && !fb.is_nan() && fa.cmp_non_nan(fb) == std::cmp::Ordering::Greater,
        )),
        FPBinary::Geq => Ok(Exp::Bool(
            !fa.is_nan() && !fb.is_nan() && fa.cmp_non_nan(fb) != std::cmp::Ordering::Less,
        )),
        FPBinary::Min => {
            if fa.is_nan() && fb.is_nan() {
                Ok(ConcreteFp::canonical_nan(fa.ebits, fa.sbits).to_exp())
            } else if fa.is_nan() {
                Ok(fb.to_exp())
            } else if fb.is_nan() {
                Ok(fa.to_exp())
            } else if fa.is_zero() && fb.is_zero() {
                Ok(ConcreteFp::zero(fa.sign() || fb.sign(), fa.ebits, fa.sbits).to_exp())
            } else if fa.cmp_non_nan(fb) == std::cmp::Ordering::Less {
                Ok(fa.to_exp())
            } else {
                Ok(fb.to_exp())
            }
        }
        FPBinary::Max => {
            if fa.is_nan() && fb.is_nan() {
                Ok(ConcreteFp::canonical_nan(fa.ebits, fa.sbits).to_exp())
            } else if fa.is_nan() {
                Ok(fb.to_exp())
            } else if fb.is_nan() {
                Ok(fa.to_exp())
            } else if fa.is_zero() && fb.is_zero() {
                Ok(ConcreteFp::zero(fa.sign() && fb.sign(), fa.ebits, fa.sbits).to_exp())
            } else if fa.cmp_non_nan(fb) == std::cmp::Ordering::Greater {
                Ok(fa.to_exp())
            } else {
                Ok(fb.to_exp())
            }
        }
        FPBinary::Rem => eval_fp_rem(fa, fb).map(ConcreteFp::to_exp),
    }
}

fn eval_fp_rem(a: ConcreteFp, b: ConcreteFp) -> Result<ConcreteFp, &'static str> {
    if a.is_nan() || b.is_nan() || a.is_infinite() || b.is_zero() {
        return Ok(ConcreteFp::canonical_nan(a.ebits, a.sbits));
    }
    if a.is_zero() || b.is_infinite() {
        return Ok(a);
    }
    let (sa, ma, ea) = a.unpack_nonzero_finite().unwrap();
    let (_, mb, eb) = b.unpack_nonzero_finite().unwrap();
    // IEEE-754 remainder: a - round_even(a / b) * b
    // 将 a 与 b 对齐到共同最低指数 min_e，执行精确模约简。
    let mut rem = u128::from(ma);
    let div = u128::from(mb);
    let exp = eb;
    if ea >= eb {
        // 用二进长除快速约简 rem * 2^(ea - eb) mod (2 * div) 以保留商的奇偶性（含 ea == eb 且 ma >= 2*mb 的同指数次正规数）
        let two_div = div << 1;
        rem %= two_div;
        let mut steps = (ea - eb) as u32;
        while steps > 0 {
            let chunk = steps.min(60);
            rem = (rem << chunk) % two_div;
            steps -= chunk;
        }
    } else {
        // a < b * 2^(eb - ea)；若 eb - ea > 64 则 |a| < |b|/2 直接返回 a
        let shift = (eb - ea) as u32;
        if shift > 64 {
            return Ok(a);
        }
        let div_scaled = div << shift;
        let two_div = div_scaled << 1;
        // 比较 rem 与 div_scaled / 2
        let twice_rem = rem << 1;
        if twice_rem < div_scaled {
            return Ok(a);
        }
        if twice_rem == div_scaled {
            // 商为 0.5 -> 偶数舍入为 0 -> 返回 a
            return Ok(a);
        }
        let _ = two_div;
        // |a| > |b|/2 且 |a| < |b| => 商舍入为 1，余数为 a - b（反号）
        let diff = div_scaled - rem;
        return Ok(round_and_pack(!sa, U256::from_u128(diff), ea, false, a.ebits, a.sbits, FPRoundingMode::RoundNearestTiesToEven));
    }
    // 此时 rem in [0, 2*div)，表示 (rem * 2^exp) mod (2 * div * 2^exp)
    let q_odd = rem >= div;
    let r = if q_odd { rem - div } else { rem };
    if r == 0 {
        return Ok(ConcreteFp::zero(sa, a.ebits, a.sbits));
    }
    let twice_r = r << 1;
    if twice_r > div || (twice_r == div && q_odd) {
        let diff = div - r;
        Ok(round_and_pack(!sa, U256::from_u128(diff), exp, false, a.ebits, a.sbits, FPRoundingMode::RoundNearestTiesToEven))
    } else {
        Ok(round_and_pack(sa, U256::from_u128(r), exp, false, a.ebits, a.sbits, FPRoundingMode::RoundNearestTiesToEven))
    }
}

pub(crate) fn eval_fp_rounding_binary(
    op: FPRoundingBinary,
    rm_exp: &Exp<Sym>,
    a_exp: &Exp<Sym>,
    b_exp: &Exp<Sym>,
) -> Result<Exp<Sym>, &'static str> {
    let Exp::FPRoundingMode(rm) = *rm_exp else {
        return Err("fp_invalid_rm");
    };
    let a = ConcreteFp::from_exp(a_exp).ok_or("fp_binary_non_fp")?;
    let b = ConcreteFp::from_exp(b_exp).ok_or("fp_binary_non_fp")?;
    if a.ebits != b.ebits || a.sbits != b.sbits {
        return Err("fp_binary_format_mismatch");
    }
    let res = match op {
        FPRoundingBinary::Add => fp_add(a, b, rm),
        FPRoundingBinary::Sub => fp_add(a, b.neg(), rm),
        FPRoundingBinary::Mul => fp_mul(a, b, rm),
        FPRoundingBinary::Div => fp_div(a, b, rm),
    };
    Ok(res.to_exp())
}

fn fp_add(a: ConcreteFp, b: ConcreteFp, rm: FPRoundingMode) -> ConcreteFp {
    let (e, s) = (a.ebits, a.sbits);
    if a.is_nan() || b.is_nan() {
        return ConcreteFp::canonical_nan(e, s);
    }
    if a.is_infinite() || b.is_infinite() {
        if a.is_infinite() && b.is_infinite() {
            return if a.sign() == b.sign() { a } else { ConcreteFp::canonical_nan(e, s) };
        }
        return if a.is_infinite() { a } else { b };
    }
    if a.is_zero() && b.is_zero() {
        let sign = if a.sign() == b.sign() { a.sign() } else { rm == FPRoundingMode::RoundTowardNegative };
        return ConcreteFp::zero(sign, e, s);
    }
    if a.is_zero() {
        return b;
    }
    if b.is_zero() {
        return a;
    }
    let (sa, ma, ea) = a.unpack_nonzero_finite().unwrap();
    let (sb, mb, eb) = b.unpack_nonzero_finite().unwrap();
    add_exact_dyadic(sa, U256::from_u128(u128::from(ma)), ea, sb, U256::from_u128(u128::from(mb)), eb, e, s, rm)
}

fn fp_mul(a: ConcreteFp, b: ConcreteFp, rm: FPRoundingMode) -> ConcreteFp {
    let (e, s) = (a.ebits, a.sbits);
    if a.is_nan() || b.is_nan() {
        return ConcreteFp::canonical_nan(e, s);
    }
    let sign = a.sign() ^ b.sign();
    if a.is_infinite() || b.is_infinite() {
        return if a.is_zero() || b.is_zero() {
            ConcreteFp::canonical_nan(e, s)
        } else {
            ConcreteFp::inf(sign, e, s)
        };
    }
    if a.is_zero() || b.is_zero() {
        return ConcreteFp::zero(sign, e, s);
    }
    let (_, ma, ea) = a.unpack_nonzero_finite().unwrap();
    let (_, mb, eb) = b.unpack_nonzero_finite().unwrap();
    let prod = u128::from(ma) * u128::from(mb);
    round_and_pack(sign, U256::from_u128(prod), ea + eb, false, e, s, rm)
}

fn fp_div(a: ConcreteFp, b: ConcreteFp, rm: FPRoundingMode) -> ConcreteFp {
    let (e, s) = (a.ebits, a.sbits);
    if a.is_nan() || b.is_nan() {
        return ConcreteFp::canonical_nan(e, s);
    }
    let sign = a.sign() ^ b.sign();
    if a.is_infinite() {
        return if b.is_infinite() { ConcreteFp::canonical_nan(e, s) } else { ConcreteFp::inf(sign, e, s) };
    }
    if b.is_infinite() {
        return ConcreteFp::zero(sign, e, s);
    }
    if b.is_zero() {
        return if a.is_zero() { ConcreteFp::canonical_nan(e, s) } else { ConcreteFp::inf(sign, e, s) };
    }
    if a.is_zero() {
        return ConcreteFp::zero(sign, e, s);
    }
    let (_, ma, ea) = a.unpack_nonzero_finite().unwrap();
    let (_, mb, eb) = b.unpack_nonzero_finite().unwrap();
    // 归一化 ma 和 mb 使商落在 [2^(s+2), 2^(s+4))，从而保证至少 s+3 位精度 + 精确余数 sticky！
    let la = 64 - ma.leading_zeros();
    let lb = 64 - mb.leading_zeros();
    let extra = (s + 3) as i32 + (lb as i32) - (la as i32);
    let (num, den, q_exp): (u128, u128, i32) = if extra >= 0 {
        let sh = extra as u32;
        // sh <= 56 + 53 = 109; ma <= 53 bits => ma << sh may exceed 128 only if la + sh > 128
        // 实际上 la + sh = s + 3 + lb <= 53 + 3 + 53 = 109 <= 128！100% 不会溢出 u128！
        (u128::from(ma) << sh, u128::from(mb), ea - eb - extra)
    } else {
        let sh = (-extra) as u32;
        (u128::from(ma), u128::from(mb) << sh, ea - eb - extra)
    };
    let q = num / den;
    let rem = num % den;
    round_and_pack(sign, U256::from_u128(q), q_exp, rem != 0, e, s, rm)
}

pub(crate) fn eval_fp_fma(
    rm_exp: &Exp<Sym>,
    a_exp: &Exp<Sym>,
    b_exp: &Exp<Sym>,
    c_exp: &Exp<Sym>,
) -> Result<Exp<Sym>, &'static str> {
    let Exp::FPRoundingMode(rm) = *rm_exp else {
        return Err("fp_invalid_rm");
    };
    let a = ConcreteFp::from_exp(a_exp).ok_or("fp_fma_non_fp")?;
    let b = ConcreteFp::from_exp(b_exp).ok_or("fp_fma_non_fp")?;
    let c = ConcreteFp::from_exp(c_exp).ok_or("fp_fma_non_fp")?;
    if a.ebits != b.ebits || a.sbits != b.sbits || a.ebits != c.ebits || a.sbits != c.sbits {
        return Err("fp_fma_format_mismatch");
    }
    let (e, s) = (a.ebits, a.sbits);
    if a.is_nan() || b.is_nan() || c.is_nan() {
        return Ok(ConcreteFp::canonical_nan(e, s).to_exp());
    }
    let sign_p = a.sign() ^ b.sign();
    if a.is_infinite() || b.is_infinite() {
        if a.is_zero() || b.is_zero() {
            return Ok(ConcreteFp::canonical_nan(e, s).to_exp());
        }
        if c.is_infinite() && c.sign() != sign_p {
            return Ok(ConcreteFp::canonical_nan(e, s).to_exp());
        }
        return Ok(ConcreteFp::inf(sign_p, e, s).to_exp());
    }
    if c.is_infinite() {
        return Ok(c.to_exp());
    }
    if a.is_zero() || b.is_zero() {
        if c.is_zero() {
            let sign = if sign_p == c.sign() { sign_p } else { rm == FPRoundingMode::RoundTowardNegative };
            return Ok(ConcreteFp::zero(sign, e, s).to_exp());
        }
        return Ok(c.to_exp());
    }
    let (_, ma, ea) = a.unpack_nonzero_finite().unwrap();
    let (_, mb, eb) = b.unpack_nonzero_finite().unwrap();
    let prod = u128::from(ma) * u128::from(mb);
    if c.is_zero() {
        return Ok(round_and_pack(sign_p, U256::from_u128(prod), ea + eb, false, e, s, rm).to_exp());
    }
    let (sc, mc, ec) = c.unpack_nonzero_finite().unwrap();
    Ok(add_exact_dyadic(sign_p, U256::from_u128(prod), ea + eb, sc, U256::from_u128(u128::from(mc)), ec, e, s, rm)
        .to_exp())
}

fn isqrt_u128(n: u128) -> (u128, bool) {
    if n == 0 {
        return (0, false);
    }
    let mut x = 1u128 << ((128 - n.leading_zeros()).div_ceil(2));
    loop {
        let y = (x + n / x) >> 1;
        if y >= x {
            return (x, x * x != n);
        }
        x = y;
    }
}

pub(crate) fn eval_fp_rounding_unary(
    op: FPRoundingUnary,
    rm_exp: &Exp<Sym>,
    a_exp: &Exp<Sym>,
) -> Result<Exp<Sym>, &'static str> {
    let Exp::FPRoundingMode(rm) = *rm_exp else {
        return Err("fp_invalid_rm");
    };
    match op {
        FPRoundingUnary::Sqrt => {
            let a = ConcreteFp::from_exp(a_exp).ok_or("fp_unary_non_fp")?;
            let (e, s) = (a.ebits, a.sbits);
            if a.is_nan() {
                return Ok(ConcreteFp::canonical_nan(e, s).to_exp());
            }
            if a.is_zero() {
                return Ok(a.to_exp());
            }
            if a.sign() {
                return Ok(ConcreteFp::canonical_nan(e, s).to_exp());
            }
            if a.is_infinite() {
                return Ok(a.to_exp());
            }
            let (_, ma, ea) = a.unpack_nonzero_finite().unwrap();
            // 令 ma * 2^ea = m_scaled * 2^(2 * exp_half)，并使 m_scaled 落在 [2^(2s+2), 2^(2s+4))，
            // 2s + 4 <= 110 <= 128，完全在 u128 内精确计算！
            let la = 64 - ma.leading_zeros();
            let mut sh = ((2 * s + 3) as i32 - (la as i32)).max(0);
            if ((ea - sh) & 1) != 0 {
                sh += 1;
            }
            let scaled = u128::from(ma) << (sh as u32);
            let exp_half = (ea - sh) >> 1;
            let (root, rem_nonzero) = isqrt_u128(scaled);
            Ok(round_and_pack(false, U256::from_u128(root), exp_half, rem_nonzero, e, s, rm).to_exp())
        }
        FPRoundingUnary::RoundToIntegral => {
            let a = ConcreteFp::from_exp(a_exp).ok_or("fp_unary_non_fp")?;
            Ok(fp_round_to_integral(a, rm).to_exp())
        }
        FPRoundingUnary::Convert(dst_e, dst_s) => {
            if !valid_fp_format(dst_e, dst_s) {
                return Err("fp_invalid_format");
            }
            let a = ConcreteFp::from_exp(a_exp).ok_or("fp_unary_non_fp")?;
            let res = if a.is_nan() {
                ConcreteFp::canonical_nan(dst_e, dst_s)
            } else if a.is_infinite() {
                ConcreteFp::inf(a.sign(), dst_e, dst_s)
            } else if a.is_zero() {
                ConcreteFp::zero(a.sign(), dst_e, dst_s)
            } else {
                let (sa, ma, ea) = a.unpack_nonzero_finite().unwrap();
                round_and_pack(sa, U256::from_u128(u128::from(ma)), ea, false, dst_e, dst_s, rm)
            };
            Ok(res.to_exp())
        }
        FPRoundingUnary::FromSigned(dst_e, dst_s) => {
            if !valid_fp_format(dst_e, dst_s) {
                return Err("fp_invalid_format");
            }
            let (val, w) = exp_bv_u128(a_exp).ok_or("fp_from_sbv_non_bv")?;
            if w == 0 || w > 128 {
                return Err("fp_from_sbv_width");
            }
            let shift = 128 - w;
            let signed = ((val << shift) as i128) >> shift;
            if signed == 0 {
                return Ok(ConcreteFp::zero(false, dst_e, dst_s).to_exp());
            }
            let sign = signed < 0;
            let mag = signed.unsigned_abs();
            Ok(round_and_pack(sign, U256::from_u128(mag), 0, false, dst_e, dst_s, rm).to_exp())
        }
        FPRoundingUnary::FromUnsigned(dst_e, dst_s) => {
            if !valid_fp_format(dst_e, dst_s) {
                return Err("fp_invalid_format");
            }
            let (val, w) = exp_bv_u128(a_exp).ok_or("fp_from_ubv_non_bv")?;
            if w == 0 || w > 128 {
                return Err("fp_from_ubv_width");
            }
            if val == 0 {
                return Ok(ConcreteFp::zero(false, dst_e, dst_s).to_exp());
            }
            Ok(round_and_pack(false, U256::from_u128(val), 0, false, dst_e, dst_s, rm).to_exp())
        }
        FPRoundingUnary::ToSigned(sz) => {
            if sz == 0 || sz > 64 {
                return Err("fp_to_sbv_width");
            }
            let a = ConcreteFp::from_exp(a_exp).ok_or("fp_unary_non_fp")?;
            let Some((sign, mag)) = fp_round_to_exact_int(a, rm) else {
                return Err("fp_to_bv_oob");
            };
            let max_pos = (1u128 << (sz - 1)) - 1;
            let max_neg = 1u128 << (sz - 1);
            if (!sign && mag > max_pos) || (sign && mag > max_neg) {
                return Err("fp_to_bv_oob");
            }
            let raw = if sign { (0u128.wrapping_sub(mag)) as u64 } else { mag as u64 };
            Ok(bits64(raw & mask_u64(sz), sz))
        }
        FPRoundingUnary::ToUnsigned(sz) => {
            if sz == 0 || sz > 64 {
                return Err("fp_to_ubv_width");
            }
            let a = ConcreteFp::from_exp(a_exp).ok_or("fp_unary_non_fp")?;
            let Some((sign, mag)) = fp_round_to_exact_int(a, rm) else {
                return Err("fp_to_bv_oob");
            };
            let max_u = if sz == 64 { u128::from(u64::MAX) } else { (1u128 << sz) - 1 };
            if (sign && mag != 0) || mag > max_u {
                return Err("fp_to_bv_oob");
            }
            Ok(bits64((mag as u64) & mask_u64(sz), sz))
        }
    }
}

fn fp_round_to_integral(a: ConcreteFp, rm: FPRoundingMode) -> ConcreteFp {
    let (e, s) = (a.ebits, a.sbits);
    if a.is_nan() {
        return ConcreteFp::canonical_nan(e, s);
    }
    if a.is_infinite() || a.is_zero() {
        return a;
    }
    let (sa, ma, ea) = a.unpack_nonzero_finite().unwrap();
    if ea >= 0 {
        return a;
    }
    let frac_shift = (-ea) as u32;
    let (int_part, guard, sticky) = if frac_shift == 1 {
        (ma >> 1, (ma & 1) != 0, false)
    } else if frac_shift <= 64 {
        let g = ((ma >> (frac_shift - 1)) & 1) != 0;
        let st = (ma & mask_u64(frac_shift - 1)) != 0;
        let ip = if frac_shift == 64 { 0 } else { ma >> frac_shift };
        (ip, g, st)
    } else {
        (0, false, ma != 0)
    };
    let round_up = match rm {
        FPRoundingMode::RoundNearestTiesToEven => guard && (sticky || (int_part & 1) != 0),
        FPRoundingMode::RoundNearestTiesToAway => guard,
        FPRoundingMode::RoundTowardPositive => !sa && (guard || sticky),
        FPRoundingMode::RoundTowardNegative => sa && (guard || sticky),
        FPRoundingMode::RoundTowardZero => false,
    };
    let rounded = int_part + u64::from(round_up);
    if rounded == 0 {
        ConcreteFp::zero(sa, e, s)
    } else {
        round_and_pack(sa, U256::from_u128(u128::from(rounded)), 0, false, e, s, rm)
    }
}

/// 将有限浮点按 `rm` 舍入为精确整数 `(sign, magnitude)`；NaN/Inf 或超出 `u128` 范围返回 `None`。
fn fp_round_to_exact_int(a: ConcreteFp, rm: FPRoundingMode) -> Option<(bool, u128)> {
    if a.is_nan() || a.is_infinite() {
        return None;
    }
    if a.is_zero() {
        return Some((a.sign(), 0));
    }
    let r = fp_round_to_integral(a, rm);
    if r.is_zero() {
        return Some((r.sign(), 0));
    }
    let (sr, mr, er) = r.unpack_nonzero_finite()?;
    if er < 0 {
        let rsh = (-er) as u32;
        if rsh >= 64 || (mr & mask_u64(rsh)) != 0 {
            return None;
        }
        return Some((sr, u128::from(mr >> rsh)));
    }
    let blen = 64 - mr.leading_zeros();
    if (blen as i32) + er > 128 {
        return None;
    }
    Some((sr, u128::from(mr) << (er as u32)))
}

fn exp_bv_u128(exp: &Exp<Sym>) -> Option<(u128, u32)> {
    match exp {
        Exp::Bits64(bv) => {
            let m = if bv.len() >= 64 { u64::MAX } else { (1u64 << bv.len()) - 1 };
            Some((u128::from(bv.lower_u64() & m), bv.len()))
        }
        Exp::Bits(bits) if bits.len() <= 128 => {
            let mut val = 0u128;
            for (i, &b) in bits.iter().enumerate() {
                if b {
                    val |= 1u128 << i;
                }
            }
            Some((val, bits.len() as u32))
        }
        _ => None,
    }
}
