//! 不依赖路径前提的 AST 等价改写，有 SMT 与无 SMT 共用。
use super::*;
use crate::executor::program_control::stopping;
use ahash::AHashSet;
use num_bigint::BigUint;
use serde::{Deserialize, Deserializer};
use std::collections::hash_map::Entry;
use std::sync::atomic::{AtomicU64, Ordering};

pub(super) mod choice;
pub(super) mod narrow;
mod range;
mod word;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BvRewrite(u8);

impl Default for BvRewrite {
    fn default() -> Self {
        Self::ALL
    }
}

impl BvRewrite {
    const NONE: Self = Self(0);
    const ALL: Self = Self(7);

    pub fn enabled(self) -> bool {
        self.0 != 0
    }
    pub fn parse(value: &str) -> Result<Self, String> {
        match value {
            "true" => Ok(Self::ALL),
            "false" => Ok(Self::NONE),
            _ => {
                let mut bits = 0;
                for rule in value.split(',') {
                    bits |= match rule {
                        "data-ite-eq" => 1,
                        "mask-and" => 2,
                        "sign-bound" => 4,
                        _ => {
                            return Err(format!(
                                "未知 bv_rewrite 规则 {rule}；支持 data-ite-eq,mask-and,sign-bound 或 true/false"
                            ))
                        }
                    };
                }
                Ok(Self(bits))
            }
        }
    }
}

impl<'de> Deserialize<'de> for BvRewrite {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Setting {
            Bool(bool),
            Rules(Vec<String>),
        }
        match Setting::deserialize(d)? {
            Setting::Bool(b) => Ok(if b { Self::ALL } else { Self::NONE }),
            Setting::Rules(rules) if rules.is_empty() => Ok(Self::NONE),
            Setting::Rules(rules) => Self::parse(&rules.join(",")).map_err(serde::de::Error::custom),
        }
    }
}

static HITS: [AtomicU64; 5] = [const { AtomicU64::new(0) }; 5];
fn hit(index: usize) {
    HITS[index].fetch_add(1, Ordering::Relaxed);
}
pub(super) fn record_sdiv_pow2() {
    hit(3);
}
pub fn diagnostics() -> serde_json::Value {
    serde_json::json!({"kind":"bv_rewrite_hits", "data-ite-eq":HITS[0].load(Ordering::Relaxed),
        "mask-and":HITS[1].load(Ordering::Relaxed), "sign-bound":HITS[2].load(Ordering::Relaxed),
        "sdiv-pow2":HITS[3].load(Ordering::Relaxed), "effective-width":HITS[4].load(Ordering::Relaxed)})
}

// 现用 Z3 在新运算加入后存在 z3-sys 未覆盖的枚举值。通过整数读取避免
// 对未解释函数等节点构造无效的 Rust enum；算子编号统一取自链接库对应的头文件。
extern "C" {
    #[link_name = "Z3_get_decl_kind"]
    pub(super) fn decl_kind_raw(ctx: Z3_context, decl: Z3_func_decl) -> u32;
    #[link_name = "Z3_get_sort_kind"]
    pub(super) fn sort_kind_raw(ctx: Z3_context, sort: Z3_sort) -> u32;
    pub(super) fn Z3_get_array_arity(ctx: Z3_context, sort: Z3_sort) -> u32;
    pub(super) fn Z3_get_numeral_binary_string(ctx: Z3_context, node: Z3_ast) -> *const std::ffi::c_char;
}

/// 调用方须保证 `Z3_is_app(ctx, node)` 为真。Z3 的 `Z3_to_app` 对应用节点只做指针类型转换。
#[inline]
pub(super) unsafe fn ast_as_app_unchecked(ctx: Z3_context, node: Z3_ast) -> Z3_app {
    let _ = ctx;
    debug_assert!(Z3_is_app(ctx, node));
    let app = node.cast();
    debug_assert_eq!(app, Z3_to_app(ctx, node));
    app
}

pub(super) unsafe fn application(ctx: Z3_context, node: Z3_ast) -> Option<(Z3_app, u32)> {
    // Z3_is_app 也接纳数值。用原生声明种类识别运算符和字面量，避免查找数值排序时争用全局符号表。
    Z3_is_app(ctx, node).then(|| {
        let app = ast_as_app_unchecked(ctx, node);
        (app, decl_kind_raw(ctx, Z3_get_app_decl(ctx, app)))
    })
}

pub(super) unsafe fn is_bitvector_numeral(ctx: Z3_context, node: Z3_ast) -> bool {
    application(ctx, node).is_some_and(|(_, kind)| kind == decl_kind::BNUM)
}

pub(super) unsafe fn is_zero(ctx: Z3_context, ast: Z3_ast) -> bool {
    let mut number = 0;
    is_bitvector_numeral(ctx, ast) && Z3_get_numeral_uint64(ctx, ast, &mut number) && number == 0
}

pub(super) unsafe fn literal_power(ctx: Z3_context, node: Z3_ast) -> Option<u32> {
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
    let text = Z3_get_numeral_binary_string(ctx, node);
    if stopping() {
        return None;
    }
    let binary = CStr::from_ptr(text).to_bytes();
    let power = binary[0] == b'1' && binary[1..].iter().all(|&bit| !stopping() && bit == b'0');
    (power && !stopping()).then(|| u32::try_from(binary.len() - 1).unwrap())
}

pub(super) unsafe fn bitvector_numeral_u128(z3: Z3_context, ast: Z3_ast) -> Option<u128> {
    if !is_bitvector_numeral(z3, ast) {
        return None;
    }
    let width = Z3_get_bv_sort_size(z3, Z3_get_sort(z3, ast));
    if width > 128 {
        return None;
    }
    let mut value = 0;
    if width <= 64 {
        assert!(Z3_get_numeral_uint64(z3, ast, &mut value), "至多 64 位的位向量字面量必须能转换为 u64");
        return Some(value.into());
    }
    let text = CStr::from_ptr(Z3_get_numeral_string(z3, ast)).to_str().expect("位向量字面量必须是 UTF-8");
    Some(text.parse().expect("至多 128 位的位向量字面量必须能转换为 u128"))
}

/// 返回截取的操作数、低位索引和高位索引。
pub(super) unsafe fn extract_bitfield(ctx: Z3_context, ast: Z3_ast) -> Option<(Z3_ast, u32, u32)> {
    let (app, kind) = application(ctx, ast)?;
    if kind != decl_kind::EXTRACT {
        return None;
    }
    let decl = Z3_get_app_decl(ctx, app);
    let hi = u32::try_from(Z3_get_decl_int_parameter(ctx, decl, 0)).unwrap();
    let lo = u32::try_from(Z3_get_decl_int_parameter(ctx, decl, 1)).unwrap();
    Some((Z3_get_app_arg(ctx, app, 0), lo, hi))
}

impl<'ctx> Ast<'ctx> {
    pub(super) fn rewrite_decl_kind(&self) -> Option<u32> {
        unsafe { application(self.ctx.z3_ctx, self.z3_ast).map(|(_, kind)| kind) }
    }

    pub(super) fn rewrite_kind(&self, kind: u32) -> bool {
        self.rewrite_decl_kind() == Some(kind)
    }

    /// 调用方须保证当前 AST 是应用节点。
    pub(super) fn rewrite_args(&self) -> Vec<Self> {
        unsafe {
            let app = ast_as_app_unchecked(self.ctx.z3_ctx, self.z3_ast);
            (0..Z3_get_app_num_args(self.ctx.z3_ctx, app)).map(|i| self.rewrite_child(app, i)).collect()
        }
    }

    pub(super) unsafe fn rewrite_child(&self, app: Z3_app, i: u32) -> Self {
        let z3_ast = Z3_get_app_arg(self.ctx.z3_ctx, app, i);
        Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
        Ast { ctx: self.ctx, z3_ast }
    }

    /// 返回扩展前的值和符号位，也识别 Z3 化简生成的重复位拼接。
    pub(super) fn sign_extension_parts(&self) -> Option<(Self, Self)> {
        unsafe {
            let z3 = self.ctx.z3_ctx;
            let (base, repeated) = sign_extension_base(z3, self.z3_ast)?;
            let width = bitvector_width(z3, base);
            if bitvector_width(z3, self.z3_ast) == width {
                return None;
            }
            let (base, sign) = sign_bit(self.ctx, base, width);
            repeated.is_none_or(|node| node == sign.z3_ast).then_some((base, sign))
        }
    }
}

pub(super) unsafe fn bitvector_width(z3: Z3_context, node: Z3_ast) -> u32 {
    Z3_get_bv_sort_size(z3, Z3_get_sort(z3, node))
}

/// 返回从最高位起必为零的连续位数下界。
pub(super) unsafe fn leading_zeros_lower_bound(z3: Z3_context, node: Z3_ast, depth: u8) -> u32 {
    let mut memo = ahash::AHashMap::new();
    leading_zeros_lower_bound_memo(z3, node, depth, &mut memo)
}

unsafe fn leading_zeros_lower_bound_memo(
    z3: Z3_context,
    node: Z3_ast,
    depth: u8,
    memo: &mut ahash::AHashMap<Z3_ast, u32>,
) -> u32 {
    if depth == 0 {
        return 0;
    }
    if let Some(&cached) = memo.get(&node) {
        return cached;
    }
    let Some((app, kind)) = application(z3, node) else { return 0 };
    let width = bitvector_width(z3, node);
    let arg = |i| Z3_get_app_arg(z3, app, i);
    let count = || Z3_get_app_num_args(z3, app);
    let result = match kind {
        decl_kind::BNUM => {
            let bits = CStr::from_ptr(Z3_get_numeral_binary_string(z3, node)).to_bytes();
            if bits.iter().all(|&bit| bit == b'0') {
                width
            } else {
                width.saturating_sub(bits.len() as u32)
            }
        }
        decl_kind::ZERO_EXT => {
            let child = arg(0);
            match width.checked_sub(bitvector_width(z3, child)) {
                Some(ext) => ext.saturating_add(leading_zeros_lower_bound_memo(z3, child, depth - 1, memo)).min(width),
                None => 0,
            }
        }
        decl_kind::CONCAT => {
            let mut zeros: u32 = 0;
            for i in 0..count() {
                let child = arg(i);
                let child_zeros = leading_zeros_lower_bound_memo(z3, child, depth - 1, memo);
                zeros = zeros.saturating_add(child_zeros);
                if child_zeros != bitvector_width(z3, child) {
                    break;
                }
            }
            zeros.min(width)
        }
        decl_kind::BMUL if count() == 2 => {
            let (lhs, rhs) = (arg(0), arg(1));
            let pair = if is_bitvector_numeral(z3, lhs) {
                Some((lhs, rhs))
            } else if is_bitvector_numeral(z3, rhs) {
                Some((rhs, lhs))
            } else {
                None
            };
            if let Some((constant, value)) = pair {
                let bits = CStr::from_ptr(Z3_get_numeral_binary_string(z3, constant)).to_bytes();
                if bits.iter().all(|&bit| bit == b'0') {
                    width
                } else {
                    // 二的幂相当于左移。其余常量按其二进制位数给出乘积增长的保守上界。
                    let power_of_two = bits[0] == b'1' && bits[1..].iter().all(|&bit| bit == b'0');
                    let growth = bits.len() as u32 - u32::from(power_of_two);
                    leading_zeros_lower_bound_memo(z3, value, depth - 1, memo).saturating_sub(growth)
                }
            } else {
                0
            }
        }
        decl_kind::BSHL | decl_kind::BLSHR if count() == 2 => {
            let amount = arg(1);
            if !is_bitvector_numeral(z3, amount) {
                0
            } else {
                let mut shift = 0;
                // 无法用 u64 表示的非负常量必大于位宽，两种逻辑移位均得到零。
                if !Z3_get_numeral_uint64(z3, amount, &mut shift) || shift >= u64::from(width) {
                    width
                } else {
                    let zeros = leading_zeros_lower_bound_memo(z3, arg(0), depth - 1, memo);
                    if kind == decl_kind::BSHL {
                        zeros.saturating_sub(shift as u32)
                    } else {
                        zeros.saturating_add(shift as u32).min(width)
                    }
                }
            }
        }
        decl_kind::BAND => {
            let mut best = 0;
            for i in 0..count() {
                best = best.max(leading_zeros_lower_bound_memo(z3, arg(i), depth - 1, memo));
            }
            best
        }
        decl_kind::BOR | decl_kind::BXOR => {
            let mut best = width;
            for i in 0..count() {
                best = best.min(leading_zeros_lower_bound_memo(z3, arg(i), depth - 1, memo));
            }
            best
        }
        decl_kind::BADD => {
            let arity = count();
            if arity == 2 {
                let lhs = leading_zeros_lower_bound_memo(z3, arg(0), depth - 1, memo);
                let rhs = leading_zeros_lower_bound_memo(z3, arg(1), depth - 1, memo);
                if lhs == width || rhs == width {
                    lhs.min(rhs)
                } else {
                    lhs.min(rhs).saturating_sub(1)
                }
            } else {
                assert!(arity >= 2, "位向量加法至少应有两个操作数");
                // 若加数至多占 b 位，其无符号值至多为 2^b - 1。先对整数上界求和，
                // 上界达到结果位宽时，仅凭这些上界无法保证任何前导零。
                let mut upper_sum = BigUint::default();
                let mut overflowed = false;
                for i in 0..arity {
                    let bits = width - leading_zeros_lower_bound_memo(z3, arg(i), depth - 1, memo);
                    if bits == width {
                        overflowed = true;
                        break;
                    }
                    if bits != 0 {
                        upper_sum += (BigUint::from(1u8) << bits) - 1u8;
                        if upper_sum.bits() >= u64::from(width) {
                            overflowed = true;
                            break;
                        }
                    }
                }
                if overflowed {
                    0
                } else {
                    width - upper_sum.bits() as u32
                }
            }
        }
        decl_kind::ITE => {
            let lhs = leading_zeros_lower_bound_memo(z3, arg(1), depth - 1, memo);
            let rhs = leading_zeros_lower_bound_memo(z3, arg(2), depth - 1, memo);
            lhs.min(rhs)
        }
        _ => 0,
    };
    memo.insert(node, result);
    result
}

enum BvConstSign {
    Zero,
    Positive,
    Negative,
}

unsafe fn bv_const_sign(z3: Z3_context, node: Z3_ast) -> Option<BvConstSign> {
    if !is_bitvector_numeral(z3, node) {
        return None;
    }
    let bits = CStr::from_ptr(Z3_get_numeral_binary_string(z3, node)).to_bytes();
    Some(if bits.iter().all(|&bit| bit == b'0') {
        BvConstSign::Zero
    } else if bits.len() as u32 == bitvector_width(z3, node) && bits[0] == b'1' {
        BvConstSign::Negative
    } else {
        BvConstSign::Positive
    })
}

unsafe fn sign_bit(ctx: &Context, base: Z3_ast, width: u32) -> (Ast<'_>, Ast<'_>) {
    Z3_inc_ref(ctx.z3_ctx, base);
    let base = Ast { ctx, z3_ast: base };
    let mut sign = base.extract(width - 1, width - 1);
    sign.simplify();
    (base, sign)
}

unsafe fn concat_application(z3: Z3_context, node: Z3_ast) -> Option<Z3_app> {
    let (app, kind) = application(z3, node)?;
    (kind == decl_kind::CONCAT).then_some(app)
}

// 把最宽的子树留到循环末尾，递归处理的子树至多为当前位宽的一半。
unsafe fn repeated_concat_bit(z3: Z3_context, mut node: Z3_ast, bit: Z3_ast, visited: &mut AHashSet<Z3_ast>) -> bool {
    loop {
        if stopping() {
            return false;
        }
        if node == bit || !visited.insert(node) {
            return true;
        }
        let Some(app) = concat_application(z3, node) else { return false };
        let count = Z3_get_app_num_args(z3, app);
        let mut largest = Z3_get_app_arg(z3, app, 0);
        let mut width = bitvector_width(z3, largest);
        for i in 1..count {
            let mut next = Z3_get_app_arg(z3, app, i);
            let next_width = bitvector_width(z3, next);
            if next_width > width {
                std::mem::swap(&mut largest, &mut next);
                width = next_width;
            }
            if !repeated_concat_bit(z3, next, bit, visited) {
                return false;
            }
        }
        node = largest;
    }
}

pub(super) unsafe fn sign_extension_base(z3: Z3_context, node: Z3_ast) -> Option<(Z3_ast, Option<Z3_ast>)> {
    let (mut app, kind) = application(z3, node)?;
    if kind == decl_kind::SIGN_EXT {
        return Some((Z3_get_app_arg(z3, app, 0), None));
    }
    if kind != decl_kind::CONCAT {
        return None;
    }

    // 拼接最左侧的叶子必须是一位，其余高位叶子必须与它相同。
    let mut prefix = Z3_get_app_arg(z3, app, 0);
    while let Some(inner) = concat_application(z3, prefix) {
        if stopping() {
            return None;
        }
        prefix = Z3_get_app_arg(z3, inner, 0);
    }
    if bitvector_width(z3, prefix) != 1 {
        return None;
    }
    let mut visited = AHashSet::new();
    loop {
        if stopping() {
            return None;
        }
        let last = Z3_get_app_num_args(z3, app) - 1;
        for i in 0..last {
            if !repeated_concat_bit(z3, Z3_get_app_arg(z3, app, i), prefix, &mut visited) {
                return None;
            }
        }
        let base = Z3_get_app_arg(z3, app, last);
        match concat_application(z3, base) {
            Some(inner) => app = inner,
            None => return Some((base, Some(prefix))),
        }
    }
}

/// 只访问新构造节点。子节点已从同一个翻译入口通过，DefineConst 的 AST
/// 也保留这些结果。有符号比较只在固定深度内分析前导零。分配 ITE 相等判断时
/// 以两操作数的 AST 为记忆化键，结果持有引用直到整次展开结束。
pub(super) fn apply(ast: Ast<'_>, rules: BvRewrite) -> Ast<'_> {
    if !rules.enabled() {
        return ast;
    }
    let z3 = ast.ctx.z3_ctx;
    unsafe {
        use decl_kind::{SGEQ, SGT, SLEQ, SLT};
        let Some((app, kind)) = application(z3, ast.z3_ast) else { return ast };
        let arg = |i| Z3_get_app_arg(z3, app, i);
        match kind {
            decl_kind::EQ if rules.0 & 1 != 0 => {
                let is_ite = |node| application(z3, node).is_some_and(|(_, kind)| kind == decl_kind::ITE);
                let (left, right) = (arg(0), arg(1));
                // 只分配有限数据相等判断，避免任意位向量 ITE 比较的交叉乘积。
                if (is_ite(left) || is_ite(right))
                    && sort_kind_raw(z3, Z3_get_sort(z3, left)) == SortKind::Datatype as u32
                {
                    // 等式根在改写返回前保活两侧及其全部后代。
                    let result = data_equal(ast.ctx, left, right);
                    hit(0);
                    return result;
                }
            }
            decl_kind::BNOT if rules.0 & 2 != 0 => {
                if let Some((a, b)) = mask_and_operands(z3, arg(0)) {
                    let z3_ast = Z3_mk_bvand(z3, a, b);
                    Z3_inc_ref(z3, z3_ast);
                    hit(1);
                    return Ast { ctx: ast.ctx, z3_ast };
                }
            }
            decl_kind::ULEQ if rules.0 & 4 != 0 => {
                let (value, constant) = (arg(0), arg(1));
                if let Some(sign) = sign_bound(ast.ctx, value, constant) {
                    hit(2);
                    return sign.mk_eq(&Ast::mk_bv_u64(ast.ctx, 1, 0));
                }
            }
            SLEQ | SLT | SGEQ | SGT if rules.0 & 4 != 0 => {
                // 交换操作数处理大于等于，再用小于等于的补集处理严格比较。
                let (lhs, rhs) = if matches!(kind, SLT | SGEQ) { (arg(1), arg(0)) } else { (arg(0), arg(1)) };
                let negated = matches!(kind, SLT | SGT);
                let non_negative = |node| leading_zeros_lower_bound(z3, node, 8) >= 1;
                if matches!(bv_const_sign(z3, lhs), Some(BvConstSign::Zero | BvConstSign::Negative))
                    && non_negative(rhs)
                {
                    hit(2);
                    return Ast::mk_bool(ast.ctx, !negated);
                }
                if matches!(bv_const_sign(z3, rhs), Some(BvConstSign::Negative)) && non_negative(lhs) {
                    hit(2);
                    return Ast::mk_bool(ast.ctx, negated);
                }
            }
            _ => (),
        }
    }
    ast
}

unsafe fn mask_and_operands(z3: Z3_context, inner: Z3_ast) -> Option<(Z3_ast, Z3_ast)> {
    let (app, kind) = application(z3, inner)?;
    if kind != decl_kind::BOR || Z3_get_app_num_args(z3, app) != 2 {
        return None;
    }
    let (lhs, rhs) = (Z3_get_app_arg(z3, app, 0), Z3_get_app_arg(z3, app, 1));
    let ((lhs, lhs_kind), (rhs, rhs_kind)) = (application(z3, lhs)?, application(z3, rhs)?);
    let (not, xor) = match (lhs_kind, rhs_kind) {
        (decl_kind::BNOT, decl_kind::BXOR) => (lhs, rhs),
        (decl_kind::BXOR, decl_kind::BNOT) => (rhs, lhs),
        _ => return None,
    };
    if Z3_get_app_num_args(z3, xor) != 2 {
        return None;
    }
    let a = Z3_get_app_arg(z3, not, 0);
    let (x, y) = (Z3_get_app_arg(z3, xor, 0), Z3_get_app_arg(z3, xor, 1));
    if x == a {
        Some((a, y))
    } else {
        (y == a).then_some((a, x))
    }
}

unsafe fn sign_bound(ctx: &Context, value: Z3_ast, constant: Z3_ast) -> Option<Ast<'_>> {
    let z3 = ctx.z3_ctx;
    if !is_bitvector_numeral(z3, constant) {
        return None;
    }
    let (base, repeated) = sign_extension_base(z3, value)?;
    let (m, n) = (bitvector_width(z3, base), bitvector_width(z3, value));
    if m == n {
        return None;
    }
    // 区间为 [2^(m-1)-1, 2^(n-1))。宽常量直接比较二进制位，避免分配大整数。
    let in_range = if n <= 64 {
        let mut c = 0;
        assert!(Z3_get_numeral_uint64(z3, constant, &mut c));
        ((1u64 << (m - 1)) - 1..1u64 << (n - 1)).contains(&c)
    } else {
        let bits = CStr::from_ptr(Z3_get_numeral_binary_string(z3, constant)).to_bytes();
        let len = bits.len() as u32;
        len < n && (m == 1 || len >= m || (len == m - 1 && bits.iter().all(|&bit| bit == b'1')))
    };
    if !in_range {
        return None;
    }
    if let Some(prefix) = repeated {
        if !matches_concat_sign(ctx, base, m - 1, prefix) {
            return None;
        }
        Z3_inc_ref(z3, prefix);
        Some(Ast { ctx, z3_ast: prefix })
    } else {
        Some(sign_bit(ctx, base, m).1)
    }
}

// 原生化简仍决定哪种符号位形态能命中。两次原生调用各自的返回值由 Z3
// 临时保活，在下次构造节点前完成比较。base 和 prefix 由输入拼接保活。
unsafe fn matches_concat_sign(ctx: &Context, base: Z3_ast, top: u32, prefix: Z3_ast) -> bool {
    let z3 = ctx.z3_ctx;
    let default = SMT_CONFIG.get().is_some_and(|config| config.tactic == Tactic::Default);
    let params = (!default).then(|| bv_simplify_params(z3));
    let raw = Z3_mk_extract(z3, top, top, base);
    let raw_matches = raw == prefix;
    let verified = ctx.has_unbounded_rewriting()
        && ctx.small_simplifications.borrow().outputs.get(&(raw, default)).is_some_and(|output| output.verified);
    let matches = if verified {
        raw_matches
    } else {
        AST_SIMPLIFY_CALLS.set(AST_SIMPLIFY_CALLS.get() + 1);
        let _cost_scope =
            crate::executor::stats::region_cost::Scope::enter(crate::executor::stats::region_cost::Category::Simplify);
        match z3_timeout::program_call(z3, || match params {
            Some(params) => Z3_simplify_ex(z3, raw, params),
            None => Z3_simplify(z3, raw),
        }) {
            Some(sign) => {
                assert!(!sign.is_null(), "Z3 化简未完成：{:?}", ctx.error());
                sign == prefix
            }
            None => raw_matches,
        }
    };
    if let Some(params) = params {
        Z3_params_dec_ref(z3, params);
    }
    matches
}

/// 调用方须在整个遍历期间保活 `ctx` 中的两个操作数。
unsafe fn data_equal<'ctx>(ctx: &'ctx Context, a: Z3_ast, b: Z3_ast) -> Ast<'ctx> {
    let z3 = ctx.z3_ctx;
    distribute_equality(
        ctx,
        a,
        b,
        &mut ahash::AHashMap::new(),
        || false,
        |left, right| {
            if ctx.has_unbounded_rewriting() && is_enum_member_raw(z3, left) && is_enum_member_raw(z3, right) {
                Ast::mk_bool(ctx, left == right)
            } else {
                let mut eq = witness_shadow::owned_ast(ctx, Z3_mk_eq(z3, left, right));
                eq.simplify_small();
                eq
            }
        },
        |guard, yes, no| witness_shadow::owned_ast(ctx, Z3_mk_ite(z3, guard, yes.z3_ast, no.z3_ast)),
    )
    .expect("数据相等改写不能中断")
}

/// 调用方在记忆表的整个生命周期内保活两个操作数及其后代。
unsafe fn distribute_equality<'ctx>(
    ctx: &'ctx Context,
    a: Z3_ast,
    b: Z3_ast,
    memo: &mut ahash::AHashMap<(Z3_ast, Z3_ast), Ast<'ctx>>,
    stopped: impl Fn() -> bool,
    leaf: impl Fn(Z3_ast, Z3_ast) -> Ast<'ctx>,
    join: impl Fn(Z3_ast, &Ast<'ctx>, &Ast<'ctx>) -> Ast<'ctx>,
) -> Option<Ast<'ctx>> {
    type Key = (Z3_ast, Z3_ast);
    enum Step {
        Visit(Z3_ast, Z3_ast),
        Join(Key, Z3_ast, Key, Key),
    }
    let z3 = ctx.z3_ctx;
    let ite = |node| application(z3, node).and_then(|(app, kind)| (kind == decl_kind::ITE).then_some(app));
    let root = (a, b);
    let mut pending = vec![Step::Visit(a, b)];
    while let Some(step) = pending.pop() {
        if stopped() {
            return None;
        }
        match step {
            Step::Join(key, guard, yes, no) => {
                memo.insert(key, join(guard, &memo[&yes], &memo[&no]));
            }
            Step::Visit(left, right) => {
                let key = (left, right);
                if memo.contains_key(&key) {
                    continue;
                }
                #[cfg(test)]
                choice::CHOICE_COMPARISONS.set(choice::CHOICE_COMPARISONS.get() + 1);
                let (guard, yes, no) = if let Some(app) = ite(left) {
                    let [guard, yes, no] = [0, 1, 2].map(|i| Z3_get_app_arg(z3, app, i));
                    (guard, (yes, right), (no, right))
                } else if let Some(app) = ite(right) {
                    let [guard, yes, no] = [0, 1, 2].map(|i| Z3_get_app_arg(z3, app, i));
                    (guard, (left, yes), (left, no))
                } else {
                    memo.insert(key, leaf(left, right));
                    continue;
                };
                pending.push(Step::Join(key, guard, yes, no));
                pending.push(Step::Visit(no.0, no.1));
                pending.push(Step::Visit(yes.0, yes.1));
            }
        }
    }
    Some(memo[&root].clone())
}

// Datatype 等号的两侧若均为零元构造子，Z3 只检查构造子身份。
pub(super) unsafe fn is_enum_member_raw(z3: Z3_context, node: Z3_ast) -> bool {
    application(z3, node)
        .is_some_and(|(app, kind)| kind == decl_kind::DT_CONSTRUCTOR && Z3_get_app_num_args(z3, app) == 0)
}

const SMALL_REWRITE_LIMIT: usize = 8_192;
type SmallRewriteKey = (Z3_ast, bool);

#[derive(Default)]
struct SmallRewriteOutput {
    cached_inputs: usize,
    verified: bool,
}

#[derive(Default)]
pub(super) struct SmallSimplifications {
    entries: ahash::AHashMap<SmallRewriteKey, Z3_ast>,
    insertion_order: VecDeque<SmallRewriteKey>,
    // 原生输出由 entries 持有。记录共享输出的输入数，保留复验标记直到最后一条被淘汰。
    outputs: ahash::AHashMap<SmallRewriteKey, SmallRewriteOutput>,
}

impl SmallSimplifications {
    pub(super) fn clear(&mut self, z3: Z3_context) {
        self.outputs.clear();
        self.insertion_order.clear();
        for ((input, _), output) in self.entries.drain() {
            release_small_rewrite(z3, input, output);
        }
    }

    fn evict_oldest(&mut self, z3: Z3_context) {
        let key = self.insertion_order.pop_front().unwrap();
        let output = self.entries.remove(&key).unwrap();
        if let Entry::Occupied(mut tracked) = self.outputs.entry((output, key.1)) {
            tracked.get_mut().cached_inputs -= 1;
            if tracked.get().cached_inputs == 0 {
                tracked.remove();
            }
        }
        release_small_rewrite(z3, key.0, output);
    }
}

fn release_small_rewrite(z3: Z3_context, input: Z3_ast, output: Z3_ast) {
    unsafe {
        Z3_dec_ref(z3, input);
        Z3_dec_ref(z3, output);
    }
}

impl Ast<'_> {
    // 对可独立取真、假的原子与其否定，两侧都无须先化简来判定为非恒值。
    pub(super) fn is_open_branch_atom(&self) -> bool {
        let z3 = self.ctx.z3_ctx;
        unsafe {
            let app = |term| Z3_is_app(z3, term).then(|| ast_as_app_unchecked(z3, term));
            let kind = |node| decl_kind_raw(z3, Z3_get_app_decl(z3, node));
            let Some(mut node) = app(self.z3_ast) else { return false };
            if kind(node) == decl_kind::NOT {
                let Some(inner) = app(Z3_get_app_arg(z3, node, 0)) else { return false };
                node = inner;
            }
            let is_variable = |node| Z3_get_app_num_args(z3, node) == 0 && kind(node) == decl_kind::UNINTERPRETED;
            if Z3_get_app_num_args(z3, node) == 0 {
                return Z3_get_sort_kind(z3, Z3_get_sort(z3, self.z3_ast)) == SortKind::Bool && is_variable(node);
            }
            if kind(node) != decl_kind::EQ {
                return false;
            }
            let lhs = Z3_get_app_arg(z3, node, 0);
            let rhs = Z3_get_app_arg(z3, node, 1);
            if lhs == rhs || !matches!(Z3_get_sort_kind(z3, Z3_get_sort(z3, lhs)), SortKind::Bool | SortKind::BV) {
                return false;
            }
            let lhs_var = app(lhs).is_some_and(is_variable);
            let rhs_var = app(rhs).is_some_and(is_variable);
            let literal = |term| is_bitvector_numeral(z3, term) || Z3_get_bool_value(z3, term) != Z3_L_UNDEF;
            // 非空自由位向量切片可取其位宽内的任何值。只对常量比较
            // 使用这个结论；同一变量的两个切片可能重叠。
            let free_slice = |term| {
                app(term).is_some_and(|slice| {
                    kind(slice) == decl_kind::EXTRACT && app(Z3_get_app_arg(z3, slice, 0)).is_some_and(is_variable)
                })
            };
            (lhs_var && (rhs_var || literal(rhs)))
                || (rhs_var && literal(lhs))
                || (literal(rhs) && free_slice(lhs))
                || (literal(lhs) && free_slice(rhs))
        }
    }

    pub(super) fn simplify_with_verified_fixpoint(&mut self) -> bool {
        if !self.ctx.has_unbounded_rewriting() {
            return self.simplify_native();
        }
        let default_params = SMT_CONFIG.get().is_some_and(|config| config.tactic == Tactic::Default);
        let key = (self.z3_ast, default_params);
        let verified = self.ctx.small_simplifications.borrow().outputs.get(&key).map(|output| output.verified);
        if verified == Some(true) {
            return true;
        }
        if !self.simplify_native() {
            return false;
        }
        if verified == Some(false) && self.z3_ast == key.0 {
            self.ctx.small_simplifications.borrow_mut().outputs.get_mut(&key).unwrap().verified = true;
        }
        true
    }

    pub(super) fn zero_extension_slice(&self, hi: u32, lo: u32) -> Option<Self> {
        let width = self.bv_width()?;
        if hi < lo || hi >= width {
            return None;
        }
        let zeros = unsafe { leading_zeros_lower_bound(self.ctx.z3_ctx, self.z3_ast, 8) };
        (lo >= width - zeros).then(|| Ast::mk_bv_u64(self.ctx, hi - lo + 1, 0))
    }

    /// 两条臂都是叶子时，先复用选择条件的化简。不缓存 ITE 本身：
    /// 额外持有一个 ITE 引用可能改变后续 extract 的原生结果。
    pub(super) fn simplify_terminal_choice(&self) -> Option<Self> {
        if !self.ctx.has_unbounded_rewriting() || !self.rewrite_kind(decl_kind::ITE) {
            return None;
        }
        let [mut guard, mut left, mut right]: [Self; 3] =
            self.rewrite_args().try_into().unwrap_or_else(|_| unreachable!("ITE 应有三个操作数"));
        let z3 = self.ctx.z3_ctx;
        let leaf = |a: &Self| unsafe {
            Z3_is_app(z3, a.z3_ast) && Z3_get_app_num_args(z3, ast_as_app_unchecked(z3, a.z3_ast)) == 0
        };
        let sort = unsafe { Z3_get_sort_kind(z3, Z3_get_sort(z3, left.z3_ast)) };
        if !matches!(sort, SortKind::Bool | SortKind::BV | SortKind::Datatype) || !leaf(&left) || !leaf(&right) {
            return None;
        }
        // 仅接纳变量、字面量，以及变量切片与字面量的相等比较。这样的条件
        // 在独立调用和 ITE 子项中的化简不依赖父节点或引用数。
        let selector = if guard.rewrite_kind(decl_kind::NOT) { guard.rewrite_args().remove(0) } else { guard.clone() };
        if !leaf(&selector) {
            if !selector.rewrite_kind(decl_kind::EQ) {
                return None;
            }
            let args = selector.rewrite_args();
            if !args.iter().any(|arg| unsafe { is_bitvector_numeral(z3, arg.z3_ast) })
                || !args.iter().all(|arg| {
                    arg.bv_width().is_some()
                        && (leaf(arg) || (arg.rewrite_kind(decl_kind::EXTRACT) && leaf(&arg.rewrite_args()[0])))
                })
            {
                return None;
            }
            // 一位条件可直接还原测试位；同宽时 (a=b ? a : b) 可化为 b。
            // 在处理条件前将这两类留给完整的原生改写。
            if sort == SortKind::BV && (args[0].bv_width() == Some(1) || args[0].bv_width() == left.bv_width()) {
                return None;
            }
        }
        if sort == SortKind::Bool && (left.get_bool_value().is_none() || right.get_bool_value().is_none()) {
            return None;
        }
        if sort == SortKind::Datatype
            && unsafe { !(is_enum_member_raw(z3, left.z3_ast) && is_enum_member_raw(z3, right.z3_ast)) }
        {
            return None;
        }
        if left.z3_ast == right.z3_ast {
            return Some(left);
        }
        if !leaf(&guard) && !guard.simplify_small() {
            return None;
        }
        if let Some(truth) = guard.get_bool_value() {
            return Some(if truth { left } else { right });
        }
        if guard.rewrite_kind(decl_kind::NOT) {
            guard = guard.rewrite_args().remove(0);
            std::mem::swap(&mut left, &mut right);
        }
        if sort == SortKind::Bool {
            return Some(if left.get_bool_value() == Some(true) { guard } else { guard.mk_not() });
        }
        Some(guard.ite(&left, &right))
    }

    /// 在首次读定义、数据相等和扩展检查中共用小式子的精确输入。
    pub(super) fn simplify_small(&mut self) -> bool {
        if !self.ctx.has_unbounded_rewriting() {
            return self.simplify_native();
        }
        let default_params = SMT_CONFIG.get().is_some_and(|config| config.tactic == Tactic::Default);
        let key = (self.z3_ast, default_params);
        let z3 = self.ctx.z3_ctx;
        let mut table = self.ctx.small_simplifications.borrow_mut();
        if let Some(&result) = table.entries.get(&key) {
            unsafe {
                Z3_inc_ref(z3, result);
                Z3_dec_ref(z3, self.z3_ast);
            }
            self.z3_ast = result;
            return true;
        }
        if !small_rewrite_input(z3, self.z3_ast) {
            return self.simplify_native();
        }
        let original = self.clone();
        if !self.simplify_native() {
            return false;
        }
        let output = (self.z3_ast, default_params);
        if small_rewrite_input(z3, self.z3_ast) {
            let tracked = table.outputs.entry(output).or_default();
            tracked.verified |= key == output && tracked.cached_inputs != 0;
            tracked.cached_inputs += 1;
        }
        // 保留至多 8,192 对小输入和结果。大图仍走原生入口，避免占用长根的缓存空间。
        if table.entries.len() == SMALL_REWRITE_LIMIT {
            table.evict_oldest(z3);
        }
        unsafe { Z3_inc_ref(z3, self.z3_ast) };
        std::mem::forget(original);
        table.entries.insert(key, self.z3_ast);
        table.insertion_order.push_back(key);
        true
    }
}

// 只允许无需依赖共享引用数即可化简的小型 BV／布尔式。排除 ITE、除法、
// 绑定器及非原子数据项，避免重用受 Z3 引用数启发式影响的结构。
fn small_rewrite_input(z3: Z3_context, root: Z3_ast) -> bool {
    use decl_kind::*;
    let mut pending = [root; 16];
    let mut count = 1;
    // 只检查少量节点。失败后沿用同一个化简调用，预算和表达式结果保持原有语义。
    for _ in 0..pending.len() {
        if count == 0 {
            return true;
        }
        count -= 1;
        let term = pending[count];
        unsafe {
            let Some((app, kind)) = application(z3, term) else {
                return false;
            };
            let arity = Z3_get_app_num_args(z3, app) as usize;
            match kind {
                BNUM => (),
                DT_CONSTRUCTOR => {
                    if arity != 0 {
                        return false;
                    }
                }
                decl_kind::UNINTERPRETED => {
                    let sort = sort_kind_raw(z3, Z3_get_sort(z3, term));
                    if arity != 0
                        || ![SortKind::Bool, SortKind::BV, SortKind::Datatype].map(|kind| kind as u32).contains(&sort)
                    {
                        return false;
                    }
                }
                k if [
                    TRUE, FALSE, NOT, AND, OR, EQ, BADD, BSUB, BMUL, BNOT, BAND, BOR, BXOR, CONCAT, EXTRACT, ZERO_EXT,
                    SIGN_EXT, ULEQ, ULT, SLEQ, SLT,
                ]
                .contains(&k) =>
                {
                    if count + arity > pending.len() {
                        return false;
                    }
                    for i in 0..arity {
                        pending[count + i] = Z3_get_app_arg(z3, app, i as u32);
                    }
                    count += arity;
                }
                _ => return false,
            }
        }
    }
    count == 0
}
