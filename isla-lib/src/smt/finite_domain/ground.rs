//! 用 Isla 的位向量运算求值。查看原生 AST 时只读取节点和字面量，不构造代入式。
use super::*;
use crate::bitvector::b129::B129;
use std::cell::Cell;
use std::hash::Hash;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Value {
    Bool(bool),
    Bits(B129),
    Enum(EnumMember),
}

impl Value {
    fn expression(self) -> Exp<Sym> {
        match self {
            Self::Bool(truth) => Exp::Bool(truth),
            Self::Bits(bits) => crate::primop_util::smt_sbits(bits),
            Self::Enum(member) => Exp::Enum(member),
        }
    }

    pub(crate) fn boolean(self) -> Option<bool> {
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

    pub(crate) fn as_u64(self, width: u32) -> Option<u64> {
        (width <= 64).then(|| self.bits().filter(|b| b.len() == width).map(B129::lower_u64)).flatten()
    }

    pub(crate) fn extract_byte(self, offset: u32) -> Option<u8> {
        Some(self.bits()?.extract(8 * offset + 7, 8 * offset)?.lower_u64() as u8)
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
    Bvudiv,
    Bvsdiv,
    Bvurem,
    Bvsrem,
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
    Apply(Op, usize),
    ShortCircuit(Op, K),
    Select(K, K),
    Save(K),
}

fn evaluate<const PARTIAL: bool, K: Copy, I: Hash + Eq>(
    root: K,
    key: impl Fn(K) -> I,
    mut term: impl FnMut(K) -> Option<Term<K>>,
    mut skip: impl FnMut(K),
    memo: &mut ahash::AHashMap<I, Option<Option<Value>>>,
) -> Result<Option<Value>, SmtError> {
    let mut pending = vec![Step::Visit(root)];
    let mut values = Vec::new();
    while let Some(step) = pending.pop() {
        if program_control::stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if bool_expired() {
            return Ok(None);
        }
        match step {
            Step::Visit(node) => {
                if let Some(&value) = memo.get(&key(node)) {
                    // 循环缩写的回边视为未知，其他操作数仍可能决定当前表达式。
                    values.push(if PARTIAL { value.flatten() } else { value.expect("有限域 AST 含环") });
                    continue;
                }
                memo.insert(key(node), None);
                pending.push(Step::Save(node));
                match term(node) {
                    None if PARTIAL => values.push(None),
                    None => return Ok(None),
                    Some(Term::Constant(value)) => {
                        values.push(Some(value));
                    }
                    Some(Term::Alias(target)) => {
                        pending.push(Step::Visit(target));
                    }
                    Some(Term::Unary(op, a)) => {
                        pending.push(Step::Apply(op, 1));
                        pending.push(Step::Visit(a));
                    }
                    Some(Term::Binary(op @ (Op::And | Op::Or), a, b)) if PARTIAL => {
                        pending.push(Step::ShortCircuit(op, b));
                        pending.push(Step::Visit(a));
                    }
                    Some(Term::Binary(op, a, b)) => {
                        pending.push(Step::Apply(op, 2));
                        pending.push(Step::Visit(b));
                        pending.push(Step::Visit(a));
                    }
                    Some(Term::Ite(guard, yes, no)) => {
                        pending.push(Step::Select(yes, no));
                        pending.push(Step::Visit(guard));
                    }
                    Some(Term::Many(op, nodes)) => {
                        pending.push(Step::Apply(op, nodes.len()));
                        pending.extend(nodes.into_iter().rev().map(Step::Visit));
                    }
                }
            }
            Step::Apply(op, count) => {
                let start = values.len() - count;
                let args = &values[start..];
                let value = match op {
                    Op::Ite => args[0].filter(|yes| Some(*yes) == args[1]),
                    Op::And | Op::Or if PARTIAL => {
                        let absorbing = Some(Value::Bool(matches!(op, Op::Or)));
                        if args.contains(&absorbing) {
                            absorbing
                        } else {
                            args[0].and(args[1])
                        }
                    }
                    _ if count <= 2 => {
                        let mut concrete = [Value::Bool(false); 2];
                        args.iter()
                            .zip(&mut concrete)
                            .try_for_each(|(arg, value)| arg.map(|arg| *value = arg))
                            .and_then(|()| op.apply(&concrete[..count]))
                    }
                    _ => args.iter().copied().collect::<Option<Vec<_>>>().and_then(|args| op.apply(&args)),
                };
                if !PARTIAL && value.is_none() {
                    return Ok(None);
                }
                values.truncate(start);
                values.push(value);
            }
            Step::ShortCircuit(op, right) => {
                let absorbing = Some(Value::Bool(matches!(op, Op::Or)));
                if values.last() != Some(&absorbing) {
                    pending.push(Step::Apply(op, 2));
                    pending.push(Step::Visit(right));
                }
            }
            Step::Select(yes, no) => {
                let guard = values.pop().expect("ITE 守卫必须已求值").and_then(Value::boolean);
                if let Some(guard) = guard {
                    let (chosen, unchosen) = if guard { (yes, no) } else { (no, yes) };
                    skip(unchosen);
                    pending.push(Step::Visit(chosen));
                } else if PARTIAL {
                    pending.push(Step::Apply(Op::Ite, 2));
                    pending.push(Step::Visit(no));
                    pending.push(Step::Visit(yes));
                } else {
                    return Ok(None);
                }
            }
            Step::Save(node) => {
                memo.insert(key(node), Some(*values.last().unwrap()));
            }
        }
    }
    Ok(values.pop().expect("求值栈必须保留根节点结果"))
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
            Bvudiv => Value::Bits(a.unsigned_div_rem(b).0),
            Bvsdiv => Value::Bits(a.signed_div_rem(b).0),
            Bvurem => Value::Bits(a.unsigned_div_rem(b).1),
            Bvsrem => Value::Bits(a.signed_div_rem(b).1),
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
                    $(decl_kind::$decl => Some($op),)+
                    _ => None,
                }
            };
        }
        operations!(
            NOT => Op::Not, AND => Op::And, OR => Op::Or, EQ => Op::Eq, IFF => Op::Eq, ITE => Op::Ite,
            BNOT => Op::Bvnot, BNEG => Op::Bvneg, BAND => Op::Bvand, BOR => Op::Bvor,
            BXOR => Op::Bvxor, BNAND => Op::Bvnand, BNOR => Op::Bvnor, BXNOR => Op::Bvxnor,
            BADD => Op::Bvadd, BSUB => Op::Bvsub, BMUL => Op::Bvmul,
            BUDIV => Op::Bvudiv, BUDIV_I => Op::Bvudiv, BSDIV => Op::Bvsdiv, BSDIV_I => Op::Bvsdiv,
            BUREM => Op::Bvurem, BUREM_I => Op::Bvurem, BSREM => Op::Bvsrem, BSREM_I => Op::Bvsrem,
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

impl<B: BV> Checkpoint<B> {
    /// 只在已知入口值能证伪某条断言时排除路径。未绑定符号、未支持的运算和
    /// 同名重绑都不能当作冲突。整个检查点共用一次求值表，不跨输入保留。
    pub fn refutes_input(&self, mut input: impl FnMut(Sym, &Ty) -> Option<Exp<Sym>>) -> Result<bool, SmtError> {
        if program_control::stopping() {
            return Err(SmtError::ProgramStopped);
        }
        let Some(trace) = self.trace() else { return Ok(false) };
        let mut seen = ahash::AHashSet::new();
        let mut definitions = ahash::AHashMap::new();
        let mut assigned = ahash::AHashMap::new();
        let mut assertions = Vec::new();
        for event in trace.events_rev() {
            if program_control::stopping() {
                return Err(SmtError::ProgramStopped);
            }
            if event.defines().is_some_and(|symbol| !seen.insert(symbol)) {
                return Ok(false);
            }
            match event {
                Event::Smt(Def::DeclareConst(symbol, ty), ..) => {
                    if let Some(value) = input(*symbol, ty) {
                        assigned.insert(*symbol, value);
                    }
                }
                Event::Smt(Def::DefineConst(symbol, exp), ..) => {
                    definitions.insert(*symbol, exp);
                }
                Event::Smt(Def::Assert(exp), attrs, _) => {
                    if attrs.is_abbreviation() {
                        let (symbol, rhs) = abbreviation_parts(exp);
                        definitions.insert(symbol, rhs);
                    }
                    assertions.push(exp);
                }
                _ => (),
            }
        }
        let mut memo = ahash::AHashMap::new();
        for root in assertions.into_iter().rev() {
            let value = evaluate::<true, _, _>(
                root,
                |node| node as *const Exp<Sym>,
                |exp| exp_term(exp, |node| node, |sym| assigned.get(&sym).or_else(|| definitions.get(&sym).copied())),
                |_| (),
                &mut memo,
            )?;
            if value == Some(Value::Bool(false)) {
                return Ok(true);
            }
        }
        if program_control::stopping() {
            return Err(SmtError::ProgramStopped);
        }
        Ok(false)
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
    eval_value(exp, assignment, |_| None).map(Value::expression)
}

fn eval_value<'a>(
    exp: &'a Exp<Sym>,
    assignment: impl Fn(Sym) -> Option<&'a Exp<Sym>>,
    definition: impl Fn(Sym) -> Option<&'a Exp<Sym>>,
) -> Option<Value> {
    evaluate::<true, _, _>(
        exp,
        |node| node as *const Exp<Sym>,
        |exp| exp_term(exp, |node| node, |sym| assignment(sym).or_else(|| definition(sym))),
        |_| (),
        &mut ahash::AHashMap::new(),
    )
    .ok()
    .flatten()
}

#[derive(Clone, Copy)]
pub(super) enum CandidateNode<'a> {
    Expression(&'a Exp<Sym>),
    Symbol(Sym),
}

/// 只读取本候选的赋值与定义。缺失和未支持的子表达式保留为未知。
/// 按符号登记实际访问的定义，供调用者直接复用共享节点的具体值。
pub(super) fn eval_candidate<'a>(
    root: CandidateNode<'a>,
    assigned: impl Fn(Sym) -> Option<&'a Option<Exp<Sym>>>,
    mut definition: impl FnMut(Sym) -> Option<&'a Exp<Sym>>,
) -> (Option<Exp<Sym>>, Vec<(Sym, Option<Exp<Sym>>)>) {
    use CandidateNode::{Expression, Symbol};
    let mut memo = ahash::AHashMap::new();
    let key = |node| match node {
        Expression(exp) => (exp as *const Exp<Sym>, None),
        Symbol(sym) => (std::ptr::null(), Some(sym)),
    };
    let mut visited = Vec::new();
    let Ok(value) = evaluate::<true, _, _>(
        root,
        key,
        |node| match node {
            Expression(exp) => exp_term(exp, Expression, |sym| Some(Symbol(sym))),
            Symbol(sym) => {
                let exp = match assigned(sym) {
                    Some(value) => value.as_ref()?,
                    None => {
                        let exp = definition(sym)?;
                        visited.push(sym);
                        exp
                    }
                };
                Some(Term::Alias(Expression(exp)))
            }
        },
        |_| (),
        &mut memo,
    ) else {
        return (None, Vec::new());
    };
    if stopping() {
        return (None, Vec::new());
    }
    let definitions =
        visited.into_iter().map(|sym| (sym, memo[&key(Symbol(sym))].unwrap().map(Value::expression))).collect();
    (value.map(Value::expression), definitions)
}

/// 基于已提交路径轨迹做惰性具体传播求值；缺失输入、环回边与不支持算子一律返回 `None`。
pub(crate) struct TraceGroundEvaluator<'a> {
    definitions: ahash::AHashMap<Sym, &'a Exp<Sym>>,
    assigned: ahash::AHashMap<Sym, Value>,
}

impl<'a> TraceGroundEvaluator<'a> {
    pub(crate) fn from_trace<B: BV>(trace: &'a Trace<B>) -> Result<Option<Self>, SmtError> {
        if program_control::stopping() {
            return Err(SmtError::ProgramStopped);
        }
        let mut seen = ahash::AHashSet::new();
        let mut definitions = ahash::AHashMap::new();
        let mut unit_equations = ahash::AHashMap::new();
        let mut assigned = ahash::AHashMap::new();
        for event in trace.events_rev() {
            if program_control::stopping() {
                return Err(SmtError::ProgramStopped);
            }
            if event.defines().is_some_and(|symbol| !seen.insert(symbol)) {
                return Ok(None);
            }
            match event {
                Event::Smt(Def::DefineConst(symbol, exp), ..) => {
                    definitions.insert(*symbol, exp);
                }
                Event::Smt(Def::Assert(exp), attrs, _) => {
                    if attrs.is_abbreviation() {
                        let (symbol, rhs) = abbreviation_parts(exp);
                        if definitions.insert(symbol, rhs).is_some() {
                            return Ok(None);
                        }
                    } else {
                        match exp {
                            Exp::Var(sym) => {
                                if let Some(prev) = assigned.insert(*sym, Value::Bool(true)) {
                                    if prev != Value::Bool(true) {
                                        return Ok(None);
                                    }
                                }
                            }
                            Exp::Not(inner) if matches!(**inner, Exp::Var(_)) => {
                                let Exp::Var(sym) = **inner else { unreachable!() };
                                if let Some(prev) = assigned.insert(sym, Value::Bool(false)) {
                                    if prev != Value::Bool(false) {
                                        return Ok(None);
                                    }
                                }
                            }
                            Exp::Eq(lhs, rhs) if matches!(**lhs, Exp::Var(_)) => {
                                let Exp::Var(sym) = **lhs else { unreachable!() };
                                unit_equations.entry(sym).or_insert(&**rhs);
                            }
                            _ => (),
                        }
                    }
                }
                _ => (),
            }
        }
        for (sym, rhs) in unit_equations {
            definitions.entry(sym).or_insert(rhs);
        }
        Ok(Some(Self { definitions, assigned }))
    }

    pub(crate) fn bind(&mut self, sym: Sym, value: Value) -> bool {
        match self.assigned.get(&sym) {
            Some(&prev) => prev == value,
            None => {
                self.assigned.insert(sym, value);
                true
            }
        }
    }

    pub(crate) fn bind_constant_exp(&mut self, sym: Sym, exp: &Exp<Sym>) -> bool {
        let Some(Term::Constant(value)) = exp_term(exp, |_| (), |_| None) else {
            return false;
        };
        self.bind(sym, value)
    }

    pub(crate) fn bind_u64(&mut self, sym: Sym, bits: u64, width: u32) -> bool {
        (1..=64).contains(&width) && self.bind(sym, Value::Bits(B129::new(bits, width)))
    }

    pub(crate) fn bind_le_bytes(&mut self, sym: Sym, bytes: &[u8]) -> bool {
        if !(1..=16).contains(&bytes.len()) {
            return false;
        }
        let word = bytes.iter().enumerate().fold(0u128, |acc, (i, &b)| acc | (u128::from(b) << (8 * i)));
        self.bind(sym, Value::Bits(B129::from_u128(word, (8 * bytes.len()) as u32)))
    }

    pub(crate) fn eval(&mut self, root: &Exp<Sym>) -> Result<Option<Value>, SmtError> {
        use CandidateNode::{Expression, Symbol};
        let mut memo = ahash::AHashMap::new();
        let key = |node| match node {
            Expression(exp) => (exp as *const Exp<Sym>, None),
            Symbol(sym) => (std::ptr::null(), Some(sym)),
        };
        let mut visited = Vec::new();
        let value = evaluate::<true, _, _>(
            Expression(root),
            key,
            |node| match node {
                Expression(exp) => exp_term(exp, Expression, |sym| Some(Symbol(sym))),
                Symbol(sym) => {
                    if let Some(&val) = self.assigned.get(&sym) {
                        return Some(Term::Constant(val));
                    }
                    let exp = self.definitions.get(&sym).copied()?;
                    visited.push(sym);
                    Some(Term::Alias(Expression(exp)))
                }
            },
            |_| (),
            &mut memo,
        )?;
        if !program_control::stopping() && !bool_expired() {
            for sym in visited {
                if let Some(Some(Some(concrete))) = memo.get(&key(Symbol(sym))).copied() {
                    self.assigned.insert(sym, concrete);
                }
            }
        }
        Ok(value)
    }
}

fn exp_term<'a, K>(
    exp: &'a Exp<Sym>,
    node: impl Fn(&'a Exp<Sym>) -> K,
    variable: impl Fn(Sym) -> Option<K>,
) -> Option<Term<K>> {
    use Exp::*;
    let unary = |op, a| Some(Term::Unary(op, node(a)));
    let binary = |op, a, b| Some(Term::Binary(op, node(a), node(b)));
    match exp {
        Var(sym) => variable(*sym).map(Term::Alias),
        Bool(b) => Some(Term::Constant(Value::Bool(*b))),
        Enum(member) => Some(Term::Constant(Value::Enum(*member))),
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
        Ite(a, b, c) => Some(Term::Ite(node(a), node(b), node(c))),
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
        Bvudiv(a, b) => binary(Op::Bvudiv, a, b),
        Bvsdiv(a, b) => binary(Op::Bvsdiv, a, b),
        Bvurem(a, b) => binary(Op::Bvurem, a, b),
        Bvsrem(a, b) => binary(Op::Bvsrem, a, b),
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
}

// 读绑定时，其直接操作数已经翻译。只读取已存在的常量，不遍历长定义 DAG。
pub(in crate::smt) fn fold_shallow<'ctx>(input: &Ast<'ctx>) -> Option<Ast<'ctx>> {
    let z3 = input.ctx.z3_ctx;
    let value = unsafe {
        let (app, kind) = rewrite::application(z3, input.z3_ast)?;
        match kind {
            decl_kind::TRUE | decl_kind::FALSE => return Some(input.clone()),
            decl_kind::BNUM => {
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
        if kind == decl_kind::EQ && arg(0) == arg(1) {
            return Some(Ast::mk_bool(input.ctx, true));
        }
        if kind == decl_kind::ITE {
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
        Value::Enum(_) => None,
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
        let truth = evaluate::<false, _, _>(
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
            &mut ahash::AHashMap::new(),
        )
        .ok()??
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
                        // 量词体内的绑定变量会移位，无法仅凭顶层 AST 指针判断命中，安全退出快速路径。
                        return None;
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
            decl_kind::TRUE => Some(Value::Bool(true)),
            decl_kind::FALSE => Some(Value::Bool(false)),
            decl_kind::BNUM => {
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
        if kind == decl_kind::BNUM || kind == decl_kind::TRUE || kind == decl_kind::FALSE {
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

    pub(super) fn has_witness(&self, root: Z3_ast, desired: bool) -> bool {
        [false, true]
            .into_iter()
            .any(|fill| self.project_value(root, Some(fill), &mut 64).and_then(Value::boolean) == Some(desired))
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
                let app = super::projection::ast_as_app_unchecked(z3, root);
                if Z3_get_app_num_args(z3, app) != 0
                    || rewrite::decl_kind_raw(z3, Z3_get_app_decl(z3, app)) != decl_kind::UNINTERPRETED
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

#[test]
fn z3_decl_kind_ground_div_rem() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
    let x = solver.translate_exp(&Exp::Var(symbol));
    let terms = division_tests::simplified_div_rem(&x, &x);
    let evaluator = AstEvaluator::new(&ctx);
    // 8 位补码中 -10 / 3 = -3，-10 % 3 = -1。
    for (original, (input, expected)) in terms.into_iter().zip([(10, 3), (0xf6, 0xfd), (0xf6, 0xff), (10, 1)]) {
        let term = original.substitute(&x, &Ast::mk_bv_u64(&ctx, 8, input)).unwrap();
        assert_eq!(term.rewrite_decl_kind(), original.rewrite_decl_kind());
        let folded = fold_shallow(&term).map(|value| value.get_numeral_u64().unwrap());
        let projected = evaluator.project_value(term.z3_ast, None, &mut 64);
        assert_eq!(folded, Some(expected));
        assert_eq!(projected, Some(Value::Bits(B129::new(expected, 8))));
    }
}
