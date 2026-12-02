//! 不依赖路径前提的 AST 等价改写，有 SMT 与无 SMT 共用。
use super::*;
use serde::{Deserialize, Deserializer};
use std::sync::atomic::{AtomicU64, Ordering};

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

static HITS: [AtomicU64; 3] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
fn hit(index: usize) {
    HITS[index].fetch_add(1, Ordering::Relaxed);
}
pub fn diagnostics() -> serde_json::Value {
    serde_json::json!({"kind":"bv_rewrite_hits", "data-ite-eq":HITS[0].load(Ordering::Relaxed),
        "mask-and":HITS[1].load(Ordering::Relaxed), "sign-bound":HITS[2].load(Ordering::Relaxed)})
}

// 现用 Z3 在新运算加入后存在 z3-sys 未覆盖的枚举值。通过整数读取避免
// 对未解释函数等节点构造无效的 Rust enum；这里只匹配稳定的基础运算编号。
extern "C" {
    #[link_name = "Z3_get_decl_kind"]
    pub(super) fn decl_kind_raw(ctx: Z3_context, decl: Z3_func_decl) -> u32;
}

pub(super) unsafe fn application(ctx: Z3_context, node: Z3_ast) -> Option<(Z3_app, u32)> {
    (Z3_get_ast_kind(ctx, node) == AstKind::App).then(|| {
        let app = Z3_to_app(ctx, node);
        (app, decl_kind_raw(ctx, Z3_get_app_decl(ctx, app)))
    })
}

impl<'ctx> Ast<'ctx> {
    pub(super) fn rewrite_decl_kind(&self) -> Option<u32> {
        unsafe {
            let ctx = self.ctx.z3_ctx;
            // 这些改写只匹配运算符。Z3_is_app 也接纳数值，随后的声明种类检查会排除它们。
            Z3_is_app(ctx, self.z3_ast).then(|| decl_kind_raw(ctx, Z3_get_app_decl(ctx, Z3_to_app(ctx, self.z3_ast))))
        }
    }

    pub(super) fn rewrite_kind(&self, kind: DeclKind) -> bool {
        self.rewrite_decl_kind() == Some(kind as u32)
    }

    pub(super) fn rewrite_args(&self) -> Vec<Self> {
        unsafe {
            let app = Z3_to_app(self.ctx.z3_ctx, self.z3_ast);
            (0..Z3_get_app_num_args(self.ctx.z3_ctx, app))
                .map(|i| {
                    let node = Z3_get_app_arg(self.ctx.z3_ctx, app, i);
                    Z3_inc_ref(self.ctx.z3_ctx, node);
                    Ast { ctx: self.ctx, z3_ast: node }
                })
                .collect()
        }
    }
    fn rewrite_width(&self) -> u32 {
        unsafe { Z3_get_bv_sort_size(self.ctx.z3_ctx, Z3_get_sort(self.ctx.z3_ctx, self.z3_ast)) }
    }

    /// 返回扩展前的值和符号位，也识别 Z3 化简生成的重复位拼接。
    pub(super) fn sign_extension_parts(&self) -> Option<(Self, Self)> {
        if self.rewrite_kind(DeclKind::SIGN_EXT) {
            let base = self.rewrite_args().remove(0);
            if self.rewrite_width() == base.rewrite_width() {
                return None;
            }
            let top = base.rewrite_width() - 1;
            let mut sign = base.extract(top, top);
            sign.simplify();
            return Some((base, sign));
        }
        if !self.rewrite_kind(DeclKind::CONCAT) {
            return None;
        }
        let mut pending = self.rewrite_args();
        let mut parts = Vec::new();
        while let Some(part) = pending.pop() {
            if part.rewrite_kind(DeclKind::CONCAT) {
                pending.extend(part.rewrite_args());
            } else {
                parts.push(part);
            }
        }
        let mut parts = parts.into_iter();
        let base = parts.next().expect("拼接应有操作数");
        let top = base.rewrite_width() - 1;
        let mut sign = base.extract(top, top);
        sign.simplify();
        parts.all(|part| part.z3_ast == sign.z3_ast).then_some((base, sign))
    }
}

/// 只访问新构造节点。子节点已从同一个翻译入口通过，DefineConst 的 AST
/// 也保留这些结果；不反复遍历展开后的历史 DAG。只有分配 ITE 相等判断时
/// 访问其数据 DAG，记忆化键为两操作数的 AST，结果持有引用直到整次展开结束。
pub(super) fn apply(ast: Ast<'_>, rules: BvRewrite) -> Ast<'_> {
    if !rules.enabled() {
        return ast;
    }
    let kind = ast.rewrite_decl_kind();
    if rules.0 & 1 != 0 && kind == Some(DeclKind::EQ as u32) {
        let args = ast.rewrite_args();
        let sort = unsafe { Z3_get_sort_kind(ast.ctx.z3_ctx, Z3_get_sort(ast.ctx.z3_ctx, args[0].z3_ast)) };
        // 只分配有限数据相等判断，避免任意位向量 ITE 比较的交叉乘积。
        if sort == SortKind::Datatype && (args[0].rewrite_kind(DeclKind::ITE) || args[1].rewrite_kind(DeclKind::ITE)) {
            let mut memo = HashMap::new();
            let result = data_equal(&args[0], &args[1], &mut memo);
            hit(0);
            return result;
        }
    }
    if rules.0 & 2 != 0 && kind == Some(DeclKind::BNOT as u32) {
        let inner = ast.rewrite_args().remove(0);
        if inner.rewrite_kind(DeclKind::BOR) {
            let terms = inner.rewrite_args();
            if terms.len() == 2 {
                for (not, xor) in [(&terms[0], &terms[1]), (&terms[1], &terms[0])] {
                    if not.rewrite_kind(DeclKind::BNOT) && xor.rewrite_kind(DeclKind::BXOR) {
                        let a = not.rewrite_args().remove(0);
                        let xs = xor.rewrite_args();
                        if xs.len() == 2 {
                            for i in 0..2 {
                                if xs[i].z3_ast == a.z3_ast {
                                    hit(1);
                                    return a.mk_bvand(&xs[1 - i]);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if rules.0 & 4 != 0 && kind == Some(DeclKind::ULEQ as u32) {
        let args = ast.rewrite_args();
        let value = &args[0];
        let constant = &args[1];
        if unsafe { Z3_is_numeral_ast(ast.ctx.z3_ctx, constant.z3_ast) } {
            if let Some((base, sign)) = value.sign_extension_parts() {
                let m = base.rewrite_width();
                let n = value.rewrite_width();
                // 用任意精度整数核对常量，不引入额外 SMT 查询。
                let c = unsafe { CStr::from_ptr(Z3_get_numeral_string(ast.ctx.z3_ctx, constant.z3_ast)) };
                let c = num_bigint::BigUint::parse_bytes(c.to_bytes(), 10).expect("位向量常量应为十进制整数");
                let one = num_bigint::BigUint::from(1u8);
                let lower = (&one << (m - 1)) - &one;
                let top = &one << (n - 1);
                if lower <= c && c < top {
                    hit(2);
                    return sign.mk_eq(&Ast::mk_bv_u64(ast.ctx, 1, 0));
                }
            }
        }
    }
    ast
}

fn data_equal<'ctx>(a: &Ast<'ctx>, b: &Ast<'ctx>, memo: &mut HashMap<(Z3_ast, Z3_ast), Ast<'ctx>>) -> Ast<'ctx> {
    type Key = (Z3_ast, Z3_ast);
    enum Step<'ctx> {
        Visit(Ast<'ctx>, Ast<'ctx>),
        Join(Key, Ast<'ctx>, Key, Key),
    }
    let root = (a.z3_ast, b.z3_ast);
    let mut pending = vec![Step::Visit(a.clone(), b.clone())];
    while let Some(step) = pending.pop() {
        match step {
            Step::Join(key, guard, yes, no) => {
                let value = guard.ite(&memo[&yes], &memo[&no]);
                memo.insert(key, value);
            }
            Step::Visit(left, right) => {
                let key = (left.z3_ast, right.z3_ast);
                if memo.contains_key(&key) {
                    continue;
                }
                let (guard, yes, no) = if left.rewrite_kind(DeclKind::ITE) {
                    let [guard, yes, no]: [_; 3] = left.rewrite_args().try_into().ok().unwrap();
                    (guard, (yes, right.clone()), (no, right))
                } else if right.rewrite_kind(DeclKind::ITE) {
                    let [guard, yes, no]: [_; 3] = right.rewrite_args().try_into().ok().unwrap();
                    (guard, (left.clone(), yes), (left, no))
                } else {
                    let value = if left.ctx.has_unbounded_rewriting() && is_enum_member(&left) && is_enum_member(&right)
                    {
                        Ast::mk_bool(left.ctx, left.z3_ast == right.z3_ast)
                    } else {
                        let mut eq = left.mk_eq(&right);
                        eq.simplify_small();
                        eq
                    };
                    memo.insert(key, value);
                    continue;
                };
                pending.push(Step::Join(key, guard, (yes.0.z3_ast, yes.1.z3_ast), (no.0.z3_ast, no.1.z3_ast)));
                pending.push(Step::Visit(no.0, no.1));
                pending.push(Step::Visit(yes.0, yes.1));
            }
        }
    }
    memo[&root].clone()
}

// Datatype 等号的两侧若均为零元构造子，Z3 只检查构造子身份。
fn is_enum_member(ast: &Ast<'_>) -> bool {
    unsafe {
        let z3 = ast.ctx.z3_ctx;
        Z3_get_ast_kind(z3, ast.z3_ast) == AstKind::App
            && Z3_get_app_num_args(z3, Z3_to_app(z3, ast.z3_ast)) == 0
            && ast.rewrite_kind(DeclKind::DT_CONSTRUCTOR)
    }
}

#[derive(Default)]
pub(super) struct SmallSimplifications {
    entries: ahash::AHashMap<(Z3_ast, bool), Z3_ast>,
    // 原生输出由 entries 持有。复验过同一输出且结构恒等后才标记。
    outputs: ahash::AHashMap<(Z3_ast, bool), bool>,
    uninterpreted_kind: Option<u32>,
}

impl SmallSimplifications {
    pub(super) fn uninterpreted_kind(&mut self, z3: Z3_context) -> u32 {
        // z3-sys 的编号早于当前 libz3，通过未解释常量读取本库的实际值。
        *self.uninterpreted_kind.get_or_insert_with(|| unsafe {
            let sort = Z3_mk_bool_sort(z3);
            let constant = Z3_mk_fresh_const(z3, ptr::null(), sort);
            decl_kind_raw(z3, Z3_get_app_decl(z3, Z3_to_app(z3, constant)))
        })
    }

    pub(super) fn clear(&mut self, z3: Z3_context) {
        self.outputs.clear();
        for ((input, _), output) in self.entries.drain() {
            unsafe {
                Z3_dec_ref(z3, input);
                Z3_dec_ref(z3, output);
            }
        }
    }
}

impl Ast<'_> {
    // 对可独立取真、假的原子与其否定，两侧都无须先化简来判定为非恒值。
    pub(super) fn is_open_branch_atom(&self) -> bool {
        let z3 = self.ctx.z3_ctx;
        unsafe {
            let app = |term| (Z3_get_ast_kind(z3, term) == AstKind::App).then(|| Z3_to_app(z3, term));
            let kind = |node| decl_kind_raw(z3, Z3_get_app_decl(z3, node));
            let Some(mut node) = app(self.z3_ast) else { return false };
            if kind(node) == DeclKind::NOT as u32 {
                let Some(inner) = app(Z3_get_app_arg(z3, node, 0)) else { return false };
                node = inner;
            }
            let is_variable = |node| {
                Z3_get_app_num_args(z3, node) == 0
                    && kind(node) == self.ctx.small_simplifications.borrow_mut().uninterpreted_kind(z3)
            };
            if Z3_get_app_num_args(z3, node) == 0 {
                return Z3_get_sort_kind(z3, Z3_get_sort(z3, self.z3_ast)) == SortKind::Bool && is_variable(node);
            }
            if kind(node) != DeclKind::EQ as u32 {
                return false;
            }
            let lhs = Z3_get_app_arg(z3, node, 0);
            let rhs = Z3_get_app_arg(z3, node, 1);
            if lhs == rhs || !matches!(Z3_get_sort_kind(z3, Z3_get_sort(z3, lhs)), SortKind::Bool | SortKind::BV) {
                return false;
            }
            let lhs_var = app(lhs).is_some_and(is_variable);
            let rhs_var = app(rhs).is_some_and(is_variable);
            let literal = |term| Z3_is_numeral_ast(z3, term) || Z3_get_bool_value(z3, term) != Z3_L_UNDEF;
            // 非空自由位向量切片可取其位宽内的任何值。只对常量比较
            // 使用这个结论；同一变量的两个切片可能重叠。
            let free_slice = |term| {
                app(term).is_some_and(|slice| {
                    kind(slice) == DeclKind::EXTRACT as u32
                        && app(Z3_get_app_arg(z3, slice, 0)).is_some_and(is_variable)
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
        let verified = self.ctx.small_simplifications.borrow().outputs.get(&key).copied();
        if verified == Some(true) {
            return true;
        }
        if !self.simplify_native() {
            return false;
        }
        if verified == Some(false) && self.z3_ast == key.0 {
            self.ctx.small_simplifications.borrow_mut().outputs.insert(key, true);
        }
        true
    }

    pub(super) fn zero_extension_slice(&self, hi: u32, lo: u32) -> Option<Self> {
        if !self.rewrite_kind(DeclKind::ZERO_EXT) || hi < lo || hi >= self.bv_width()? {
            return None;
        }
        let base = self.rewrite_args().remove(0);
        (lo >= base.bv_width()?).then(|| Ast::mk_bv_u64(self.ctx, hi - lo + 1, 0))
    }

    /// 两条臂都是叶子时，先复用选择条件的化简。不缓存 ITE 本身：
    /// 额外持有一个 ITE 引用可能改变后续 extract 的原生结果。
    pub(super) fn simplify_terminal_choice(&self) -> Option<Self> {
        if !self.ctx.has_unbounded_rewriting() || !self.rewrite_kind(DeclKind::ITE) {
            return None;
        }
        let [mut guard, mut left, mut right]: [Self; 3] =
            self.rewrite_args().try_into().unwrap_or_else(|_| unreachable!("ITE 应有三个操作数"));
        let z3 = self.ctx.z3_ctx;
        let leaf =
            |a: &Self| unsafe { Z3_is_app(z3, a.z3_ast) && Z3_get_app_num_args(z3, Z3_to_app(z3, a.z3_ast)) == 0 };
        let sort = unsafe { Z3_get_sort_kind(z3, Z3_get_sort(z3, left.z3_ast)) };
        if !matches!(sort, SortKind::Bool | SortKind::BV | SortKind::Datatype) || !leaf(&left) || !leaf(&right) {
            return None;
        }
        // 仅接纳变量、字面量，以及变量切片与字面量的相等比较。这样的条件
        // 在独立调用和 ITE 子项中的化简不依赖父节点或引用数。
        let selector = if guard.rewrite_kind(DeclKind::NOT) { guard.rewrite_args().remove(0) } else { guard.clone() };
        if !leaf(&selector) {
            if !selector.rewrite_kind(DeclKind::EQ) {
                return None;
            }
            let args = selector.rewrite_args();
            if !args.iter().any(|arg| unsafe { Z3_is_numeral_ast(z3, arg.z3_ast) })
                || !args.iter().all(|arg| {
                    arg.bv_width().is_some()
                        && (leaf(arg) || (arg.rewrite_kind(DeclKind::EXTRACT) && leaf(&arg.rewrite_args()[0])))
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
        if sort == SortKind::Datatype && !(is_enum_member(&left) && is_enum_member(&right)) {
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
        if guard.rewrite_kind(DeclKind::NOT) {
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
        let uninterpreted_kind = table.uninterpreted_kind(z3);
        if !small_rewrite_input(z3, self.z3_ast, uninterpreted_kind) {
            return self.simplify_native();
        }
        let original = self.clone();
        if !self.simplify_native() {
            return false;
        }
        // 保留至多 8,192 对小输入和结果。大图仍走原生入口，避免占用长根的缓存空间。
        const SMALL_REWRITE_LIMIT: usize = 8_192;
        if table.entries.len() >= SMALL_REWRITE_LIMIT {
            table.clear(z3);
        }
        unsafe { Z3_inc_ref(z3, self.z3_ast) };
        std::mem::forget(original);
        table.entries.insert(key, self.z3_ast);
        let output = (self.z3_ast, default_params);
        if let Some(unchanged) = table.outputs.get_mut(&key) {
            *unchanged |= key == output;
        }
        if small_rewrite_input(z3, self.z3_ast, uninterpreted_kind) {
            table.outputs.entry(output).or_insert(false);
        }
        true
    }
}

// 只允许无需依赖共享引用数即可化简的小型 BV／布尔式。排除 ITE、除法、
// 绑定器及非原子数据项，避免重用受 Z3 引用数启发式影响的结构。
fn small_rewrite_input(z3: Z3_context, root: Z3_ast, uninterpreted_kind: u32) -> bool {
    use DeclKind::*;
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
            if Z3_get_ast_kind(z3, term) == AstKind::Numeral {
                if Z3_get_sort_kind(z3, Z3_get_sort(z3, term)) != SortKind::BV {
                    return false;
                }
                continue;
            }
            if Z3_get_ast_kind(z3, term) != AstKind::App {
                return false;
            }
            let app = Z3_to_app(z3, term);
            let arity = Z3_get_app_num_args(z3, app) as usize;
            let kind = decl_kind_raw(z3, Z3_get_app_decl(z3, app));
            let sort = Z3_get_sort_kind(z3, Z3_get_sort(z3, term));
            match kind {
                k if k == DT_CONSTRUCTOR as u32 => {
                    if arity != 0 {
                        return false;
                    }
                }
                k if k == uninterpreted_kind => {
                    if arity != 0 || !matches!(sort, SortKind::Bool | SortKind::BV | SortKind::Datatype) {
                        return false;
                    }
                }
                k if [
                    TRUE, FALSE, NOT, AND, OR, EQ, BADD, BSUB, BMUL, BNOT, BAND, BOR, BXOR, CONCAT, EXTRACT, ZERO_EXT,
                    SIGN_EXT, ULEQ, ULT, SLEQ, SLT,
                ]
                .into_iter()
                .any(|op| k == op as u32) =>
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
