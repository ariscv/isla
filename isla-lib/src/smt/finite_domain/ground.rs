//! 用 Isla 的位向量运算求值。查看原生 AST 时只读取节点和字面量，不构造代入式。
use super::*;
use crate::bitvector::b129::B129;
use std::cell::Cell;
use std::hash::Hash;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    Bool(bool),
    Bits(B129),
}

impl Value {
    fn boolean(self) -> Option<bool> {
        match self {
            Self::Bool(value) => Some(value),
            _ => None,
        }
    }

    fn bits(self) -> Option<B129> {
        match self {
            Self::Bits(value) => Some(value),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
enum Op {
    Not,
    And,
    Or,
    Eq,
    Neq,
    Ite,
    Bvnot,
    Bvneg,
    Bvand,
    Bvor,
    Bvxor,
    Bvnand,
    Bvnor,
    Bvxnor,
    Bvadd,
    Bvsub,
    Bvmul,
    Bvshl,
    Bvlshr,
    Bvashr,
    Bvult,
    Bvule,
    Bvugt,
    Bvuge,
    Bvslt,
    Bvsle,
    Bvsgt,
    Bvsge,
    Extract(u32, u32),
    ZeroExtend(u32),
    SignExtend(u32),
    Concat,
}

enum Term<K> {
    Constant(Value),
    Alias(K),
    Unary(Op, K),
    Binary(Op, K, K),
    Ite(K, K, K),
    Many(Op, Vec<K>),
}

enum Step<K> {
    Visit(K),
    Apply(K, Op, usize),
    Select(K, K, K),
    Save(K),
}

fn evaluate<K: Copy, I: Hash + Eq>(
    root: K,
    key: impl Fn(K) -> I,
    mut term: impl FnMut(K) -> Option<Term<K>>,
    mut skip: impl FnMut(K),
) -> Option<Value> {
    let mut pending = vec![Step::Visit(root)];
    let mut values = Vec::new();
    let mut memo = ahash::AHashMap::<I, Option<Value>>::new();
    while let Some(step) = pending.pop() {
        if stopping() {
            return None;
        }
        match step {
            Step::Visit(node) => {
                if let Some(&value) = memo.get(&key(node)) {
                    values.push(value.expect("有限域求值的定义链含环"));
                    continue;
                }
                match term(node)? {
                    Term::Constant(value) => {
                        memo.insert(key(node), Some(value));
                        values.push(value);
                    }
                    Term::Alias(target) => {
                        memo.insert(key(node), None);
                        pending.push(Step::Save(node));
                        pending.push(Step::Visit(target));
                    }
                    Term::Unary(op, a) => {
                        pending.push(Step::Apply(node, op, 1));
                        pending.push(Step::Visit(a));
                    }
                    Term::Binary(op, a, b) => {
                        pending.push(Step::Apply(node, op, 2));
                        pending.push(Step::Visit(b));
                        pending.push(Step::Visit(a));
                    }
                    Term::Ite(guard, yes, no) => {
                        pending.push(Step::Select(node, yes, no));
                        pending.push(Step::Visit(guard));
                    }
                    Term::Many(op, nodes) => {
                        pending.push(Step::Apply(node, op, nodes.len()));
                        pending.extend(nodes.into_iter().rev().map(Step::Visit));
                    }
                }
            }
            Step::Apply(node, op, count) => {
                let start = values.len() - count;
                let value = op.apply(&values[start..])?;
                values.truncate(start);
                memo.insert(key(node), Some(value));
                values.push(value);
            }
            Step::Select(node, yes, no) => {
                let guard = values.pop().expect("ITE 守卫必须已求值").boolean()?;
                let (chosen, unchosen) = if guard { (yes, no) } else { (no, yes) };
                skip(unchosen);
                pending.push(Step::Save(node));
                pending.push(Step::Visit(chosen));
            }
            Step::Save(node) => {
                memo.insert(key(node), Some(*values.last().unwrap()));
            }
        }
    }
    values.pop()
}

impl Op {
    fn apply(self, args: &[Value]) -> Option<Value> {
        use Op::*;
        if matches!(self, And | Or) {
            let absorbing = matches!(self, Or);
            let mut result = !absorbing;
            for arg in args {
                if arg.boolean()? == absorbing {
                    result = absorbing;
                }
            }
            return Some(Value::Bool(result));
        }
        if matches!(self, Not | Eq | Neq) {
            return Some(match self {
                Not => Value::Bool(!args[0].boolean()?),
                Eq => Value::Bool(args[0] == args[1]),
                Neq => Value::Bool(args[0] != args[1]),
                _ => unreachable!(),
            });
        }
        let a = args[0].bits()?;
        let width = a.len();
        match self {
            Bvnot => return Some(Value::Bits(!a)),
            Bvneg => return Some(Value::Bits(-a)),
            Extract(hi, lo) => return a.extract(hi, lo).map(Value::Bits),
            ZeroExtend(len) if width + len <= B129::MAX_WIDTH => return Some(Value::Bits(a.zero_extend(width + len))),
            SignExtend(len) if width + len <= B129::MAX_WIDTH => return Some(Value::Bits(a.sign_extend(width + len))),
            SignExtend(_) | ZeroExtend(_) => return None,
            Concat => {
                let mut result = a;
                for arg in &args[1..] {
                    result = result.append(arg.bits()?)?;
                }
                return Some(Value::Bits(result));
            }
            _ => (),
        }
        let b = args[1].bits()?;
        let unsigned = || a.unsigned_cmp(b);
        // 翻转符号位后，补码的有符号顺序与无符号顺序相同，包括 129 位。
        let sign = B129::BIT_ONE.zero_extend(width) << B129::new(u64::from(width - 1), width);
        let signed = || (a ^ sign).unsigned_cmp(b ^ sign);
        Some(match self {
            Bvand => Value::Bits(args[1..].iter().try_fold(a, |acc, arg| Some(acc & arg.bits()?))?),
            Bvor => Value::Bits(args[1..].iter().try_fold(a, |acc, arg| Some(acc | arg.bits()?))?),
            Bvxor => Value::Bits(args[1..].iter().try_fold(a, |acc, arg| Some(acc ^ arg.bits()?))?),
            Bvnand => Value::Bits(!(a & b)),
            Bvnor => Value::Bits(!(a | b)),
            Bvxnor => Value::Bits(!(a ^ b)),
            Bvadd => Value::Bits(args[1..].iter().try_fold(a, |acc, arg| Some(acc + arg.bits()?))?),
            Bvsub => Value::Bits(a - b),
            Bvmul => Value::Bits(args[1..].iter().try_fold(a, |acc, arg| Some(acc.wrapping_mul(arg.bits()?)))?),
            Bvshl => Value::Bits(a << b),
            Bvlshr => Value::Bits(a >> b),
            Bvashr => {
                if a & sign == B129::zeros(width) {
                    Value::Bits(a >> b)
                } else {
                    Value::Bits(!(!a >> b))
                }
            }
            Bvult => Value::Bool(unsigned().is_lt()),
            Bvule => Value::Bool(unsigned().is_le()),
            Bvugt => Value::Bool(unsigned().is_gt()),
            Bvuge => Value::Bool(unsigned().is_ge()),
            Bvslt => Value::Bool(signed().is_lt()),
            Bvsle => Value::Bool(signed().is_le()),
            Bvsgt => Value::Bool(signed().is_gt()),
            Bvsge => Value::Bool(signed().is_ge()),
            _ => unreachable!("应已处理此运算"),
        })
    }

    fn accepts_many(self) -> bool {
        matches!(
            self,
            Self::And | Self::Or | Self::Bvand | Self::Bvor | Self::Bvxor | Self::Bvadd | Self::Bvmul | Self::Concat
        )
    }

    unsafe fn from_application(z3: Z3_context, app: Z3_app, kind: u32) -> Option<Self> {
        let parameter = |decl, i| u32::try_from(Z3_get_decl_int_parameter(z3, decl, i)).expect("位宽参数应为非负数");
        macro_rules! operations {
            ($( $decl:ident => $op:expr ),+ $(,)?) => {
                match kind {
                    $(kind if kind == DeclKind::$decl as u32 => Some($op),)+
                    _ => None,
                }
            };
        }
        operations!(
            NOT => Op::Not, AND => Op::And, OR => Op::Or, EQ => Op::Eq, IFF => Op::Eq, ITE => Op::Ite,
            BNOT => Op::Bvnot, BNEG => Op::Bvneg, BAND => Op::Bvand, BOR => Op::Bvor,
            BXOR => Op::Bvxor, BNAND => Op::Bvnand, BNOR => Op::Bvnor, BXNOR => Op::Bvxnor,
            BADD => Op::Bvadd, BSUB => Op::Bvsub, BMUL => Op::Bvmul,
            BSHL => Op::Bvshl, BLSHR => Op::Bvlshr, BASHR => Op::Bvashr,
            ULT => Op::Bvult, ULEQ => Op::Bvule, UGT => Op::Bvugt, UGEQ => Op::Bvuge,
            SLT => Op::Bvslt, SLEQ => Op::Bvsle, SGT => Op::Bvsgt, SGEQ => Op::Bvsge,
            EXTRACT => {
                let decl = Z3_get_app_decl(z3, app);
                Op::Extract(parameter(decl, 0), parameter(decl, 1))
            },
            ZERO_EXT => Op::ZeroExtend(parameter(Z3_get_app_decl(z3, app), 0)),
            SIGN_EXT => Op::SignExtend(parameter(Z3_get_app_decl(z3, app), 0)),
            CONCAT => Op::Concat,
        )
    }

    fn accepts_arity(self, arity: u32) -> bool {
        if matches!(self, Self::Ite) {
            return arity == 3;
        }
        match arity {
            0 => false,
            1 => matches!(
                self,
                Self::Not | Self::Bvnot | Self::Bvneg | Self::Extract(..) | Self::ZeroExtend(_) | Self::SignExtend(_)
            ),
            2 => true,
            _ => self.accepts_many(),
        }
    }
}

/// 使用本候选的符号赋值及已有定义。缺少具体输入时不产生判定。
pub(super) fn eval_assertion<'a>(
    exp: &'a Exp<Sym>,
    assignment: impl Fn(Sym) -> Option<&'a Exp<Sym>>,
    definition: impl Fn(Sym) -> Option<&'a Exp<Sym>>,
) -> Option<bool> {
    eval_value(exp, assignment, definition)?.boolean()
}

/// 投影需要保留布尔值和位向量的完整位宽，具体操作共用已有求值器。
pub(super) fn eval_projected<'a>(
    exp: &'a Exp<Sym>,
    assignment: impl Fn(Sym) -> Option<&'a Exp<Sym>>,
) -> Option<Exp<Sym>> {
    Some(match eval_value(exp, assignment, |_| None)? {
        Value::Bool(truth) => Exp::Bool(truth),
        Value::Bits(bits) => crate::primop_util::smt_sbits(bits),
    })
}

fn eval_value<'a>(
    exp: &'a Exp<Sym>,
    assignment: impl Fn(Sym) -> Option<&'a Exp<Sym>>,
    definition: impl Fn(Sym) -> Option<&'a Exp<Sym>>,
) -> Option<Value> {
    use Exp::*;
    evaluate(
        exp,
        |node| node as *const Exp<Sym>,
        |node| {
            let unary = |op, a: &'a Exp<Sym>| Some(Term::Unary(op, a));
            let binary = |op, a: &'a Exp<Sym>, b: &'a Exp<Sym>| Some(Term::Binary(op, a, b));
            match node {
                Var(sym) => Some(Term::Alias(assignment(*sym).or_else(|| definition(*sym))?)),
                Bool(b) => Some(Term::Constant(Value::Bool(*b))),
                Bits64(b) if !b.is_empty() => Some(Term::Constant(Value::Bits(B129::new(b.lower_u64(), b.len())))),
                Bits(bits) if (1..=129).contains(&bits.len()) => {
                    let low = bits.iter().take(128).rev().fold(0u128, |word, &bit| (word << 1) | u128::from(bit));
                    let value = B129::from_u128(low, bits.len() as u32);
                    let value = if bits.get(128) == Some(&true) { value.set_slice(128, B129::BIT_ONE) } else { value };
                    Some(Term::Constant(Value::Bits(value)))
                }
                Not(a) => unary(Op::Not, a),
                And(a, b) => binary(Op::And, a, b),
                Or(a, b) => binary(Op::Or, a, b),
                Eq(a, b) => binary(Op::Eq, a, b),
                Neq(a, b) => binary(Op::Neq, a, b),
                Ite(a, b, c) => Some(Term::Ite(a, b, c)),
                Bvnot(a) => unary(Op::Bvnot, a),
                Bvneg(a) => unary(Op::Bvneg, a),
                Bvand(a, b) => binary(Op::Bvand, a, b),
                Bvor(a, b) => binary(Op::Bvor, a, b),
                Bvxor(a, b) => binary(Op::Bvxor, a, b),
                Bvnand(a, b) => binary(Op::Bvnand, a, b),
                Bvnor(a, b) => binary(Op::Bvnor, a, b),
                Bvxnor(a, b) => binary(Op::Bvxnor, a, b),
                Bvadd(a, b) => binary(Op::Bvadd, a, b),
                Bvsub(a, b) => binary(Op::Bvsub, a, b),
                Bvmul(a, b) => binary(Op::Bvmul, a, b),
                Bvshl(a, b) => binary(Op::Bvshl, a, b),
                Bvlshr(a, b) => binary(Op::Bvlshr, a, b),
                Bvashr(a, b) => binary(Op::Bvashr, a, b),
                Bvult(a, b) => binary(Op::Bvult, a, b),
                Bvule(a, b) => binary(Op::Bvule, a, b),
                Bvugt(a, b) => binary(Op::Bvugt, a, b),
                Bvuge(a, b) => binary(Op::Bvuge, a, b),
                Bvslt(a, b) => binary(Op::Bvslt, a, b),
                Bvsle(a, b) => binary(Op::Bvsle, a, b),
                Bvsgt(a, b) => binary(Op::Bvsgt, a, b),
                Bvsge(a, b) => binary(Op::Bvsge, a, b),
                Extract(hi, lo, a) => unary(Op::Extract(*hi, *lo), a),
                ZeroExtend(n, a) => unary(Op::ZeroExtend(*n), a),
                SignExtend(n, a) => unary(Op::SignExtend(*n), a),
                Concat(a, b) => binary(Op::Concat, a, b),
                _ => None,
            }
        },
        |_| (),
    )
}

// 读绑定时，其直接操作数已经翻译。只读取已存在的常量，不遍历长定义 DAG。
pub(in crate::smt) fn fold_shallow<'ctx>(input: &Ast<'ctx>) -> Option<Ast<'ctx>> {
    let z3 = input.ctx.z3_ctx;
    let value = unsafe {
        let (app, kind) = rewrite::application(z3, input.z3_ast)?;
        match kind {
            k if k == DeclKind::TRUE as u32 || k == DeclKind::FALSE as u32 => return Some(input.clone()),
            k if k == DeclKind::BNUM as u32 => {
                let width = Z3_get_bv_sort_size(z3, Z3_get_sort(z3, input.z3_ast));
                return (width <= B129::MAX_WIDTH).then(|| input.clone());
            }
            _ => (),
        }
        let op = Op::from_application(z3, app, kind)?;
        let arity = Z3_get_app_num_args(z3, app);
        if arity > 3 || !op.accepts_arity(arity) {
            return None;
        }
        let evaluator = AstEvaluator::new(input.ctx);
        let arg = |i| Z3_get_app_arg(z3, app, i);
        if kind == DeclKind::EQ as u32 && arg(0) == arg(1) {
            return Some(Ast::mk_bool(input.ctx, true));
        }
        if kind == DeclKind::ITE as u32 {
            let chosen = if arg(1) == arg(2) {
                arg(1)
            } else {
                match evaluator.constant(arg(0)) {
                    Some(Value::Bool(true)) => arg(1),
                    Some(Value::Bool(false)) => arg(2),
                    _ => return None,
                }
            };
            // 选中的复合臂本身仍可能被原生化简，只有字面量可直接返回。
            evaluator.constant(chosen)?;
            Z3_inc_ref(z3, chosen);
            return Some(Ast { ctx: input.ctx, z3_ast: chosen });
        }
        let mut values = [Value::Bool(false); 3];
        let values = &mut values[..arity as usize];
        for (i, value) in values.iter_mut().enumerate() {
            *value = evaluator.constant(arg(i as u32))?;
        }
        op.apply(values)?
    };
    match value {
        Value::Bool(truth) => Some(Ast::mk_bool(input.ctx, truth)),
        Value::Bits(bits) if bits.len() <= 64 => Some(Ast::mk_bv_u64(input.ctx, bits.len(), bits.lower_u64())),
        Value::Bits(bits) => {
            let raw: Vec<_> = (0..bits.len()).map(|i| bits.slice(i, 1) == Some(B129::BIT_ONE)).collect();
            Some(Ast::mk_bv(input.ctx, bits.len(), &raw))
        }
    }
}

/// 无符号移位量。超过 u32 的值对 Z3 支持的任意位宽都越界。
pub(in crate::smt) fn ground_shift_amount(ctx: &Context, root: Z3_ast) -> Option<u32> {
    let Value::Bits(value) = AstEvaluator::new(ctx).project_value(root, None, &mut 64)? else { return None };
    Some(if value.len() - value.leading_zeros() > 32 { u32::MAX } else { value.lower_u64() as u32 })
}

pub(super) struct AstEvaluator<'a> {
    ctx: &'a Context,
}

impl<'a> AstEvaluator<'a> {
    pub(super) fn new(ctx: &'a Context) -> Self {
        Self { ctx }
    }

    /// 原定义已经展开在 AST 中。按与 Z3 代入相同的节点身份匹配锚点。
    /// 第二个返回值表示是否命中了与原节点不同的替换值。
    pub(super) fn evaluate(&self, root: Z3_ast, replacements: &[(Z3_ast, Z3_ast)]) -> Option<(bool, bool)> {
        for (i, (anchor, _)) in replacements.iter().enumerate() {
            if replacements[..i].iter().any(|(previous, _)| previous == anchor) {
                return None;
            }
        }
        let changed = Cell::new(false);
        let has_changes = replacements.iter().any(|&(anchor, value)| anchor != value);
        let mut skipped = Vec::new();
        let truth = evaluate(
            root,
            |node| node,
            |node| unsafe {
                if let Some(&(_, value)) = replacements.iter().find(|&&(anchor, _)| anchor == node) {
                    // 同时替换以匹配的节点为边界，恒等替换也不向其子树继续代入。
                    changed.set(changed.get() || value != node);
                    return self.constant(value).map(Term::Constant);
                }
                self.term(node, u32::MAX)
            },
            |node| {
                if has_changes && !changed.get() {
                    skipped.push(node);
                }
            },
        )?
        .boolean()?;
        // 命中标记覆盖整个同时代入式。求值已命中时，无需检查跳过的子图。
        let changed = changed.get() || (!skipped.is_empty() && self.skipped_replacements_hit(skipped, replacements)?);
        Some((truth, changed))
    }

    fn skipped_replacements_hit(&self, mut pending: Vec<Z3_ast>, replacements: &[(Z3_ast, Z3_ast)]) -> Option<bool> {
        let z3 = self.ctx.z3_ctx;
        let mut seen = ahash::AHashSet::new();
        while let Some(node) = pending.pop() {
            if stopping() {
                return None;
            }
            if !seen.insert(node) {
                continue;
            }
            if let Some(&(_, value)) = replacements.iter().find(|&&(anchor, _)| anchor == node) {
                if value != node {
                    return Some(true);
                }
                continue;
            }
            unsafe {
                match projection::ast_children(z3, node) {
                    projection::AstChildren::Application(app, arity) => {
                        pending.extend((0..arity).map(|i| Z3_get_app_arg(z3, app, i)));
                    }
                    projection::AstChildren::Opaque if Z3_get_ast_kind(z3, node) == AstKind::Quantifier => {
                        pending.push(Z3_get_quantifier_body(z3, node));
                        for i in 0..Z3_get_quantifier_num_patterns(z3, node) {
                            let pattern = Z3_get_quantifier_pattern_ast(z3, node, i);
                            pending.extend(
                                (0..Z3_get_pattern_num_terms(z3, pattern)).map(|i| Z3_get_pattern(z3, pattern, i)),
                            );
                        }
                        pending.extend(
                            (0..Z3_get_quantifier_num_no_patterns(z3, node))
                                .map(|i| Z3_get_quantifier_no_pattern_ast(z3, node, i)),
                        );
                    }
                    projection::AstChildren::Leaf | projection::AstChildren::Opaque => (),
                }
            }
        }
        Some(false)
    }

    unsafe fn constant(&self, node: Z3_ast) -> Option<Value> {
        let z3 = self.ctx.z3_ctx;
        let (_, kind) = rewrite::application(z3, node)?;
        self.constant_with_kind(node, kind)
    }

    unsafe fn constant_with_kind(&self, node: Z3_ast, kind: u32) -> Option<Value> {
        let z3 = self.ctx.z3_ctx;
        match kind {
            k if k == DeclKind::TRUE as u32 => Some(Value::Bool(true)),
            k if k == DeclKind::FALSE as u32 => Some(Value::Bool(false)),
            k if k == DeclKind::BNUM as u32 => {
                let width = Z3_get_bv_sort_size(z3, Z3_get_sort(z3, node));
                let bits = match width {
                    1..=64 => {
                        let mut bits = 0;
                        assert!(Z3_get_numeral_uint64(z3, node, &mut bits));
                        B129::new(bits, width)
                    }
                    65..=128 => {
                        let bits = CStr::from_ptr(Z3_get_numeral_string(z3, node)).to_str().unwrap().parse().unwrap();
                        B129::from_u128(bits, width)
                    }
                    129 => {
                        let bits = num_bigint::BigUint::parse_bytes(
                            CStr::from_ptr(Z3_get_numeral_string(z3, node)).to_bytes(),
                            10,
                        )
                        .unwrap();
                        let mut words = bits.iter_u64_digits();
                        let low = u128::from(words.next().unwrap_or(0)) | (u128::from(words.next().unwrap_or(0)) << 64);
                        let value = B129::from_u128(low, width);
                        if words.next() == Some(1) {
                            value.set_slice(128, B129::BIT_ONE)
                        } else {
                            value
                        }
                    }
                    _ => return None,
                };
                Some(Value::Bits(bits))
            }
            _ => None,
        }
    }

    unsafe fn term(&self, node: Z3_ast, max_arity: u32) -> Option<Term<Z3_ast>> {
        let z3 = self.ctx.z3_ctx;
        let (app, kind) = rewrite::application(z3, node)?;
        if kind == DeclKind::BNUM as u32 || kind == DeclKind::TRUE as u32 || kind == DeclKind::FALSE as u32 {
            return self.constant_with_kind(node, kind).map(Term::Constant);
        }
        let op = Op::from_application(z3, app, kind)?;
        let arity = Z3_get_app_num_args(z3, app);
        if arity > max_arity || !op.accepts_arity(arity) {
            return None;
        }
        let arg = |i| Z3_get_app_arg(z3, app, i);
        Some(match arity {
            1 => Term::Unary(op, arg(0)),
            2 => Term::Binary(op, arg(0), arg(1)),
            3 if matches!(op, Op::Ite) => Term::Ite(arg(0), arg(1), arg(2)),
            n => Term::Many(op, (0..n).map(arg).collect()),
        })
    }
}

impl AstEvaluator<'_> {
    /// 守卫只负责选择，每个取值臂及其运算输入都必须能由字面量确定。
    /// 只读定义，不使用路径断言或自由位向量的位宽推断取值。
    fn has_concrete_value_arms(&self, root: Z3_ast) -> bool {
        let mut seen = ahash::AHashSet::new();
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            if stopping() {
                return false;
            }
            if !seen.insert(node) {
                continue;
            }
            match unsafe { self.term(node, u32::MAX) } {
                Some(Term::Constant(_)) => (),
                Some(Term::Alias(value) | Term::Unary(_, value)) => pending.push(value),
                Some(Term::Binary(_, a, b) | Term::Ite(_, a, b)) => pending.extend([a, b]),
                Some(Term::Many(_, values)) => pending.extend(values),
                _ => return false,
            }
        }
        true
    }

    /// 只把由字面量、已选条件臂和吸收元直接算出的值当作稳定的投影。
    pub(super) fn projected_literal(&self, root: Z3_ast) -> Option<Exp<Sym>> {
        let value = self.project_value(root, None, &mut 64)?;
        Some(match value {
            Value::Bool(truth) => Exp::Bool(truth),
            Value::Bits(bits) => crate::primop_util::smt_sbits(bits),
        })
    }

    pub(super) fn has_witness(&self, root: Z3_ast, desired: bool) -> bool {
        [false, true]
            .into_iter()
            .any(|fill| self.project_value(root, Some(fill), &mut 64).and_then(Value::boolean) == Some(desired))
    }

    /// 两组具体赋值得到不同结果，就能证明残余在任何引用状态下都不是常量。
    pub(super) fn varies(&self, root: Z3_ast) -> bool {
        let Some(first) = self.project_value(root, Some(false), &mut 64) else { return false };
        self.project_value(root, Some(true), &mut 64).is_some_and(|other| first != other)
    }

    // 探测预算只限制求证开销。未得到证明时，调用者继续执行原生投影。
    fn project_value(&self, root: Z3_ast, fill: Option<bool>, remaining: &mut usize) -> Option<Value> {
        *remaining = remaining.checked_sub(1)?;
        let z3 = self.ctx.z3_ctx;
        let term = unsafe { self.term(root, 64) };
        let mut value = |node| self.project_value(node, fill, remaining);
        let Some(term) = term else {
            let fill = fill?;
            unsafe {
                if !Z3_is_app(z3, root) {
                    return None;
                }
                let app = Z3_to_app(z3, root);
                if Z3_get_app_num_args(z3, app) != 0
                    || rewrite::decl_kind_raw(z3, Z3_get_app_decl(z3, app))
                        != self.ctx.small_simplifications.borrow_mut().uninterpreted_kind(z3)
                {
                    return None;
                }
                let sort = Z3_get_sort(z3, root);
                return match Z3_get_sort_kind(z3, sort) {
                    SortKind::Bool => Some(Value::Bool(fill)),
                    SortKind::BV => {
                        let width = Z3_get_bv_sort_size(z3, sort);
                        (width <= B129::MAX_WIDTH)
                            .then(|| Value::Bits(if fill { B129::ones(width) } else { B129::zeros(width) }))
                    }
                    _ => None,
                };
            }
        };
        match term {
            Term::Constant(v) => Some(v),
            Term::Alias(node) => value(node),
            Term::Unary(op, a) => op.apply(&[value(a)?]),
            Term::Ite(cond, a, b) => {
                let chosen = if a == b || value(cond)?.boolean()? { a } else { b };
                value(chosen)
            }
            Term::Binary(Op::Eq, a, b) if a == b => Some(Value::Bool(true)),
            Term::Binary(op @ (Op::And | Op::Or), a, b) => {
                let absorbing = matches!(op, Op::Or);
                let first = value(a).and_then(Value::boolean);
                if first == Some(absorbing) {
                    return Some(Value::Bool(absorbing));
                }
                let second = value(b)?.boolean()?;
                (first.is_some() || second == absorbing).then_some(Value::Bool(second))
            }
            Term::Binary(op, a, b) => op.apply(&[value(a)?, value(b)?]),
            Term::Many(op, nodes) => {
                let args: Vec<_> = nodes.into_iter().map(value).collect::<Option<_>>()?;
                op.apply(&args)
            }
        }
    }
}

impl<B: BV> Solver<'_, B> {
    pub(crate) fn has_concrete_value_arms(&self, sym: Sym) -> bool {
        let ast = self.constant_binding(sym).unwrap().current_ast();
        AstEvaluator::new(self.ctx).has_concrete_value_arms(ast.z3_ast)
    }
}
