//! 对原始定义建立共享表达式图。沿一组输入赋值遍历，只展开当前 ITE 值臂。
use super::*;
use std::borrow::Cow;
use std::rc::Rc;

type Formula = Exp<Sym>;

// 限制可选的上界证明及新增位运算子图的组合数。
const SCALAR_PROOF_BUDGET: usize = 512;
const SCALAR_PROOF_DEPTH: usize = 128;

#[cfg(test)]
thread_local! {
    pub(super) static JOINT_RESIDUALS: RefCell<Option<Vec<String>>> = const { RefCell::new(None) };
    pub(super) static JOINT_SOURCE_REBUILDS: Cell<usize> = const { Cell::new(0) };
    pub(super) static JOINT_ORDINARY_VISITS: Cell<usize> = const { Cell::new(0) };
    pub(super) static JOINT_SOURCE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static COMBINED_VALUES_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
#[cfg(test)]
fn record_joint_residual(residual: &Ast<'_>) {
    JOINT_RESIDUALS.with_borrow_mut(|rows| {
        if let Some(rows) = rows {
            rows.push(unsafe {
                CStr::from_ptr(Z3_ast_to_string(residual.ctx.z3_ctx, residual.z3_ast)).to_string_lossy().into_owned()
            });
        }
    });
}

#[derive(Default)]
struct Evaluated<'ctx> {
    values: HashMap<*const Expression, Ast<'ctx>>,
    fixed: Vec<Rc<FixedChoice>>,
}
type Node = Rc<Expression>;

enum Expression {
    Constant(ChoiceAst),
    Input(usize),
    Select(Node, Node, Node),
    FixedSelect(Rc<FixedChoice>, Node),
    Unary(Unary, Node),
    Binary(Binary, Node, Node),
}

enum Unary {
    ZeroExtend(u32),
    SignExtend(u32),
    Extract(u32, u32),
    Not,
    Bvneg,
}

enum Binary {
    Bvadd,
    Bvsub,
    Bvmul,
    Bvsdiv,
    Bvshl,
    Bvand,
    Bvor,
    Bvlshr,
    Eq,
    Neq,
    Bvult,
    Bvule,
    Bvugt,
    Bvuge,
    Bvslt,
    Bvsle,
    Bvsgt,
    Bvsge,
    And,
    Or,
}

struct FixedChoice {
    sym: Sym,
    truth: bool,
    anchor: ChoiceAst,
}

struct Input {
    symbol: Option<Sym>,
    guard_symbol: Option<Sym>,
    anchor: ChoiceAst,
    choices: Vec<Formula>,
    free: bool,
}

#[derive(Default)]
struct ChoiceGraph {
    // 原构图可能缓存失败；补入窄字段之后的节点也不能用于精确枚举。
    symbols: [HashMap<Sym, Option<Node>>; 2],
    guards: HashMap<Z3_ast, usize>,
    narrow_inputs: HashMap<Z3_ast, usize>,
    bounds: HashMap<Sym, Bound>,
    inputs: Vec<Input>,
    // 每个节点的去重结果只在完整遍历后发布。中途停止则保留可复用的图。
    outputs: Vec<(Formula, bool, Vec<(ChoiceAst, bool)>)>,
}

// 选择图只在当前 Solver 内共享。原生引用由节点持有，借用时验证所属 Context。
struct ChoiceAst {
    context: Z3_context,
    z3_ast: Z3_ast,
}

impl ChoiceAst {
    fn keep(ast: Ast<'_>) -> Self {
        let value = Self { context: ast.ctx.z3_ctx, z3_ast: ast.z3_ast };
        std::mem::forget(ast);
        value
    }

    fn get<'ctx>(&self, ctx: &'ctx Context) -> Ast<'ctx> {
        assert_eq!(self.context, ctx.z3_ctx);
        unsafe { Z3_inc_ref(self.context, self.z3_ast) };
        Ast { ctx, z3_ast: self.z3_ast }
    }
}

impl Drop for ChoiceAst {
    fn drop(&mut self) {
        unsafe { Z3_dec_ref(self.context, self.z3_ast) };
    }
}

/// 到达时的保守候选上界，以当前臂和全部祖先条件为生效前提。
#[derive(Clone)]
pub(crate) struct ArrivalFactSummary {
    guards: Vec<Formula>,
    slots: HashMap<Sym, Vec<Formula>>,
}

impl ArrivalFactSummary {
    pub(crate) fn remap_symbols(&mut self, remap: &SymRemap) {
        self.guards = self.guards.iter().map(|guard| remap.exp(guard)).collect();
        self.slots = self.slots.drain().map(|(sym, values)| (remap.get(sym), values)).collect();
    }
}

#[derive(Clone)]
pub(super) struct JoinedChoices {
    pub(super) ancestors: Vec<Formula>,
    pub(super) operands: [Option<Arc<Vec<Formula>>>; 2],
}

type ChoiceRevision = (u64, u64);

pub(in crate::smt) struct IncrementalChoiceDag<'ctx> {
    context: &'ctx Context,
    scopes: RefCell<Vec<(u64, Option<ChoiceRevision>, ChoiceGraph)>>,
}

impl<'ctx> IncrementalChoiceDag<'ctx> {
    pub(in crate::smt) fn new(context: &'ctx Context) -> Self {
        Self { context, scopes: RefCell::default() }
    }

    pub(super) fn clear(&mut self) {
        self.scopes.get_mut().clear();
    }

    fn current<'a>(
        scopes: &'a mut Vec<(u64, Option<ChoiceRevision>, ChoiceGraph)>,
        guards: &[u64],
        revision: ChoiceRevision,
    ) -> &'a mut ChoiceGraph {
        let ids = std::iter::once(0).chain(guards.iter().copied());
        let shared = ids.clone().zip(scopes.iter()).take_while(|(id, scope)| *id == scope.0).count();
        scopes.truncate(shared);
        scopes.extend(ids.skip(shared).map(|id| (id, None, ChoiceGraph::default())));
        let (_, cached, graph) = scopes.last_mut().unwrap();
        if *cached != Some(revision) {
            *graph = ChoiceGraph::default();
            *cached = Some(revision);
        }
        graph
    }
}

struct Graph<'a, 'prefix, 'ctx, B> {
    solver: &'a Solver<'ctx, B>,
    prefix: &'a PathConditions<'prefix, B>,
    state: &'a mut ChoiceGraph,
    incremental: bool,
    width_bounds: bool,
    // 上界证明只读取定义前的普通断言，不借用活动臂事实。
    scalar_proof_assertions: Option<usize>,
}

impl<'a, 'ctx, B: BV> Graph<'a, '_, 'ctx, B> {
    fn build_join_arm(&mut self, output: Option<Sym>, exp: &Formula, side: usize) -> Option<Node> {
        if let (None, Some(output), Exp::Var(symbol)) = (self.scalar_proof_assertions, output, exp) {
            if let Some(joined) = self.prefix.index.joined_choices.get(&output) {
                if let Some(values) = &joined.operands[side] {
                    if joined.ancestors.iter().all(|guard| self.prefix.known_choice(self.solver, guard) == Some(true)) {
                        let index = self.state.inputs.len();
                        self.state.inputs.push(Input {
                            // 这是对该次 ITE 值臂的限制，不能无条件改写其它使用点。
                            symbol: Some(*symbol),
                            guard_symbol: None,
                            anchor: ChoiceAst::keep(self.solver.translate_exp(exp)),
                            choices: values.as_ref().clone(),
                            free: false,
                        });
                        return Some(Rc::new(Expression::Input(index)));
                    }
                }
            }
        }
        self.build(exp)
    }

    fn build(&mut self, exp: &Formula) -> Option<Node> {
        self.build_definition(exp, None)
    }

    fn build_for_projection(&mut self, exp: &Formula, refute: bool) -> Option<Node> {
        let root = self.build(exp);
        if root.is_none() && refute {
            self.width_bounds = true;
            return self.build(exp);
        }
        root
    }

    fn narrow_input(&mut self, exp: &Formula, symbol: Option<Sym>, width: u32) -> Option<Node> {
        let choices = narrow_width_bound(width)?;
        let anchor = self.solver.translate_exp(exp);
        // 同一原生字段可能以匿名切片或不同的 DefineConst 符号出现。
        let index = *self.state.narrow_inputs.entry(anchor.z3_ast).or_insert_with(|| {
            let index = self.state.inputs.len();
            self.state.inputs.push(Input {
                symbol,
                guard_symbol: None,
                anchor: ChoiceAst::keep(anchor),
                choices,
                free: matches!(resolve(exp, self.prefix), Exp::Var(_)),
            });
            index
        });
        Some(Rc::new(Expression::Input(index)))
    }

    fn build_small_bitwise(&mut self, op: Binary, lhs: &Formula, rhs: &Formula) -> Option<Node> {
        let node = Expression::Binary(op, self.build(lhs)?, self.build(rhs)?);
        let (inputs, _) = node.reachable_inputs();
        // 公用输入只枚举一次。普通位运算仍使用宽度匹配的原生语义。
        inputs.into_iter().try_fold(1usize, |combinations, input| {
            let combinations = combinations.checked_mul(self.state.inputs[input].choices.len())?;
            (combinations <= SCALAR_PROOF_BUDGET).then_some(combinations)
        })?;
        Some(Rc::new(node))
    }

    fn build_definition(&mut self, exp: &Formula, output: Option<Sym>) -> Option<Node> {
        use Exp::*;
        if let Var(sym) = exp {
            let mode = usize::from(self.width_bounds);
            if let Some(cached) = self.state.symbols[mode].get(sym) {
                return cached.clone();
            }
            let definition = self.prefix.definition(*sym);
            let node = definition.and_then(|exp| self.build_definition(exp, Some(*sym))).or_else(|| {
                let choices = if let Some(count) = self.scalar_proof_assertions {
                    let subject = resolve(exp, self.prefix);
                    let mut memo = HashMap::new();
                    self.prefix.ordinary_suffix(0).take(count).fold(
                        value_bound(subject, self.prefix),
                        |previous, assertion| {
                            intersect(previous, bound(assertion, subject, self.prefix, false, &mut memo))
                        },
                    )
                } else if self.incremental {
                    self.state.bounds.entry(*sym).or_insert_with(|| self.prefix.bounds(exp)).clone()
                } else {
                    self.prefix.bounds(exp)
                };
                let Some(choices) = choices else {
                    if !self.width_bounds {
                        return None;
                    }
                    return self.narrow_input(exp, Some(*sym), self.solver.length(*sym)?);
                };
                let index = self.state.inputs.len();
                self.state.inputs.push(Input {
                    symbol: Some(*sym),
                    guard_symbol: None,
                    anchor: ChoiceAst::keep(self.solver.translate_exp(exp)),
                    choices,
                    free: matches!(resolve(exp, self.prefix), Var(_)),
                });
                Some(Rc::new(Expression::Input(index)))
            });
            self.state.symbols[mode].insert(*sym, node.clone());
            return node;
        }
        let node = match exp {
            Bits(_) | Bits64(_) | Bool(_) | Enum(_) => {
                Expression::Constant(ChoiceAst::keep(self.solver.translate_exp(exp)))
            }
            Ite(guard, yes, no) => {
                if let Var(sym) = **guard {
                    // 自由布尔选择已有当前臂事实时，保留认证所需字面量，不再枚举守卫。
                    if self.incremental && self.prefix.definition(sym).is_none() {
                        if let Some(truth) = self.prefix.known_choice(self.solver, guard) {
                            let selected =
                                self.build_join_arm(output, if truth { yes } else { no }, usize::from(!truth))?;
                            let anchor = ChoiceAst::keep(self.solver.translate_exp(guard));
                            let fixed = Rc::new(FixedChoice { sym, truth, anchor });
                            return Some(Rc::new(Expression::FixedSelect(fixed, selected)));
                        }
                    }
                }
                let yes = self.build_join_arm(output, yes, 0)?;
                let no = self.build_join_arm(output, no, 1)?;
                let guard = self.build(guard).unwrap_or_else(|| {
                    let mut anchor = self.solver.translate_exp(guard);
                    if let Some(value) = anchor.structural_bool() {
                        return Rc::new(Expression::Constant(ChoiceAst::keep(Ast::mk_bool(self.solver.ctx, value))));
                    }
                    let index = *self.state.guards.entry(anchor.z3_ast).or_insert_with(|| {
                        let free =
                            self.prefix.bool_symbols().any(|sym| self.solver.decls[&sym].ast().z3_ast == anchor.z3_ast);
                        let index = self.state.inputs.len();
                        let guard_symbol = if let Var(sym) = guard.as_ref() { Some(*sym) } else { None };
                        self.state.inputs.push(Input {
                            symbol: None,
                            guard_symbol,
                            anchor: ChoiceAst::keep(anchor),
                            choices: vec![Bool(true), Bool(false)],
                            free,
                        });
                        index
                    });
                    Rc::new(Expression::Input(index))
                });
                Expression::Select(guard, yes, no)
            }
            Bvadd(lhs, rhs) => Expression::Binary(Binary::Bvadd, self.build(lhs)?, self.build(rhs)?),
            Bvsub(lhs, rhs) => Expression::Binary(Binary::Bvsub, self.build(lhs)?, self.build(rhs)?),
            Bvmul(lhs, rhs) => Expression::Binary(Binary::Bvmul, self.build(lhs)?, self.build(rhs)?),
            Bvsdiv(lhs, rhs) => Expression::Binary(Binary::Bvsdiv, self.build(lhs)?, self.build(rhs)?),
            Bvshl(lhs, rhs) => Expression::Binary(Binary::Bvshl, self.build(lhs)?, self.build(rhs)?),
            Bvand(lhs, rhs) => return self.build_small_bitwise(Binary::Bvand, lhs, rhs),
            Bvor(lhs, rhs) => return self.build_small_bitwise(Binary::Bvor, lhs, rhs),
            Bvlshr(lhs, rhs) => return self.build_small_bitwise(Binary::Bvlshr, lhs, rhs),
            Eq(lhs, rhs) => Expression::Binary(Binary::Eq, self.build(lhs)?, self.build(rhs)?),
            Neq(lhs, rhs) => Expression::Binary(Binary::Neq, self.build(lhs)?, self.build(rhs)?),
            Bvult(lhs, rhs) => Expression::Binary(Binary::Bvult, self.build(lhs)?, self.build(rhs)?),
            Bvule(lhs, rhs) => Expression::Binary(Binary::Bvule, self.build(lhs)?, self.build(rhs)?),
            Bvugt(lhs, rhs) => Expression::Binary(Binary::Bvugt, self.build(lhs)?, self.build(rhs)?),
            Bvuge(lhs, rhs) => Expression::Binary(Binary::Bvuge, self.build(lhs)?, self.build(rhs)?),
            Bvslt(lhs, rhs) => Expression::Binary(Binary::Bvslt, self.build(lhs)?, self.build(rhs)?),
            Bvsle(lhs, rhs) => Expression::Binary(Binary::Bvsle, self.build(lhs)?, self.build(rhs)?),
            Bvsgt(lhs, rhs) => Expression::Binary(Binary::Bvsgt, self.build(lhs)?, self.build(rhs)?),
            Bvsge(lhs, rhs) => Expression::Binary(Binary::Bvsge, self.build(lhs)?, self.build(rhs)?),
            And(lhs, rhs) => Expression::Binary(Binary::And, self.build(lhs)?, self.build(rhs)?),
            Or(lhs, rhs) => Expression::Binary(Binary::Or, self.build(lhs)?, self.build(rhs)?),
            ZeroExtend(width, value) => Expression::Unary(Unary::ZeroExtend(*width), self.build(value)?),
            SignExtend(width, value) => Expression::Unary(Unary::SignExtend(*width), self.build(value)?),
            Extract(hi, lo, value) => match self.build(value) {
                Some(value) => Expression::Unary(Unary::Extract(*hi, *lo), value),
                None if self.width_bounds && output.is_none() => return self.narrow_input(exp, None, hi - lo + 1),
                None => return None,
            },
            Not(value) => Expression::Unary(Unary::Not, self.build(value)?),
            Bvneg(value) => Expression::Unary(Unary::Bvneg, self.build(value)?),
            _ => return None,
        };
        Some(Rc::new(node))
    }

    // 两种投影共用同一棵按需展开的选择树。返回 false 表示调用方已提前结束遍历。
    fn visit(
        &self,
        root: &Expression,
        compared: Option<&Expression>,
        mut accept: impl FnMut(Ast<'ctx>, &[(usize, usize)], &[Option<Ast<'ctx>>], &Evaluated<'ctx>) -> bool,
    ) -> bool {
        let mut assignments = vec![None; self.state.inputs.len()];
        let mut stack: Vec<(usize, usize)> = Vec::new();
        loop {
            if stopping() {
                return false;
            }
            let mut evaluated = Evaluated::default();
            let result = root.evaluate(self.solver.ctx, &assignments, &mut evaluated).and_then(|value| {
                if let Some(compared) = compared {
                    compared.evaluate(self.solver.ctx, &assignments, &mut evaluated)?;
                }
                Ok(value)
            });
            match result {
                Err(EvaluationPending::Input(index)) => stack.push((index, 0)),
                Err(EvaluationPending::Stopped) => return false,
                Ok(value) => {
                    if !accept(value, &stack, &assignments, &evaluated) {
                        return false;
                    }
                }
            }
            while let Some((index, next)) = stack.last_mut() {
                if let Some(choice) = self.state.inputs[*index].choices.get(*next) {
                    assignments[*index] = Some(self.solver.translate_exp(choice));
                    *next += 1;
                    break;
                }
                assignments[*index] = None;
                stack.pop();
            }
            if stack.is_empty() {
                return true;
            }
        }
    }

    fn retain_guarded(
        &self,
        target: Sym,
        root: &Expression,
        compared: Option<(Sym, &Expression)>,
        values: &mut Vec<Formula>,
    ) {
        let mut possible = vec![false; values.len()];
        // 守卫和目标可以共享中间定义。例如段数和宽度分别转换位宽前共用同一个移位结果。
        // 将本组合已求出的值一起代回守卫，无需为同一定义另建一组枚举。
        let (predicates, scalars): (Vec<_>, Vec<_>) = self.state.symbols[usize::from(self.width_bounds)]
            .iter()
            .filter_map(|(&sym, node)| {
                let node = node.as_ref()?;
                Some((sym, Rc::as_ptr(node)))
            })
            .partition(|(sym, _)| self.solver.is_bool(*sym));
        self.visit(root, compared.map(|(_, expr)| expr), |mut ast, stack, _, evaluated| {
            let Some(value) = required_constant(ast.finite_bits(), "长度候选必须为位向量常量") else {
                return false;
            };
            let Some(index) = values.iter().position(|v| v == &value) else {
                return true;
            };
            if possible[index] {
                return true;
            }
            let mut projected = HashMap::from([(target, Some(value))]);
            if let Some((sym, expr)) = compared {
                let mut ast = evaluated.values[&std::ptr::from_ref(expr)].clone();
                let Some(constant) = required_constant(ast.finite_bits(), "比较操作数必须为位向量常量")
                else {
                    return false;
                };
                projected.insert(sym, Some(constant));
            }
            for &(input, next) in stack {
                let input = &self.state.inputs[input];
                if let Some(sym) = input.symbol.or(input.guard_symbol) {
                    projected.insert(sym, Some(input.choices[next - 1].clone()));
                }
            }
            for fixed in &evaluated.fixed {
                projected.insert(fixed.sym, Some(Exp::Bool(fixed.truth)));
            }
            let (symbols, roots): (Vec<_>, Vec<_>) = predicates
                .iter()
                .filter_map(|(sym, node)| evaluated.values.get(node).map(|value| (*sym, value)))
                .unzip();
            let Some(truths) = batch::assigned_bools(&roots) else {
                return false;
            };
            for (sym, truth) in symbols.into_iter().zip(truths) {
                projected.insert(sym, Some(Exp::Bool(truth)));
            }
            for (sym, node) in &scalars {
                if let std::collections::hash_map::Entry::Vacant(entry) = projected.entry(*sym) {
                    let literal = evaluated
                        .values
                        .get(node)
                        .filter(|value| value.bv_width().is_some())
                        .and_then(|value| value.clone().finite_bits());
                    if let Some(literal) = literal {
                        entry.insert(Some(literal));
                    }
                }
            }
            let contradicted = self.solver.transaction_conditions.iter().rev().any(|guard| {
                if stopping() {
                    return true;
                }
                // 只在候选投影中读取缩写的来源，原生翻译仍使用独立常量。
                let guard = match guard {
                    Exp::Var(sym) => self.prefix.guard_abbreviation(*sym).unwrap_or(guard),
                    _ => guard,
                };
                let reduced = guard
                    .map_var(&mut |sym| {
                        Ok::<_, std::convert::Infallible>(
                            self.solver
                                .project_finite_definition(*sym, self.prefix, &mut projected)
                                .unwrap_or(Exp::Var(*sym)),
                        )
                    })
                    .unwrap();
                self.solver.translate_exp(&reduced).structural_bool() == Some(false)
            });
            if stopping() {
                return false;
            }
            possible[index] = !contradicted;
            !possible.iter().all(|&v| v)
        });
        if stopping() {
            return;
        }
        let mut possible = possible.into_iter();
        values.retain(|_| possible.next().unwrap());
    }
}

enum EvaluationPending {
    Input(usize),
    Stopped,
}

impl Expression {
    fn reachable_inputs(&self) -> (HashSet<usize>, Vec<Z3_ast>) {
        let mut inputs = HashSet::new();
        let mut fixed = Vec::new();
        let mut seen = HashSet::new();
        let mut pending = vec![self];
        while let Some(node) = pending.pop() {
            if !seen.insert(std::ptr::from_ref(node)) {
                continue;
            }
            match node {
                Self::Input(index) => {
                    inputs.insert(*index);
                }
                Self::Constant(_) => (),
                Self::Unary(_, value) => pending.push(value),
                Self::FixedSelect(fact, value) => {
                    fixed.push(fact.anchor.z3_ast);
                    pending.push(value);
                }
                Self::Binary(_, left, right) => pending.extend([left.as_ref(), right]),
                Self::Select(guard, yes, no) => pending.extend([guard.as_ref(), yes, no]),
            }
        }
        (inputs, fixed)
    }

    // 返回本次求值所需的下一个输入。多个操作数引用同一输入时复用其赋值。
    fn evaluate<'ctx>(
        &self,
        ctx: &'ctx Context,
        assignments: &[Option<Ast<'ctx>>],
        cache: &mut Evaluated<'ctx>,
    ) -> Result<Ast<'ctx>, EvaluationPending> {
        if let Some(value) = cache.values.get(&(self as *const Self)) {
            return Ok(value.clone());
        }
        let value = match self {
            Self::Constant(value) => value.get(ctx),
            Self::Input(index) => assignments[*index].clone().ok_or(EvaluationPending::Input(*index))?,
            Self::Select(guard, yes, no) => {
                let guard = required_constant(
                    guard.evaluate(ctx, assignments, cache)?.structural_bool(),
                    "有限域守卫必须为常量",
                )
                .ok_or(EvaluationPending::Stopped)?;
                (if guard { yes } else { no }).evaluate(ctx, assignments, cache)?
            }
            Self::FixedSelect(fixed, selected) => {
                cache.fixed.push(Rc::clone(fixed));
                selected.evaluate(ctx, assignments, cache)?
            }
            Self::Unary(op, value) => {
                let value = value.evaluate(ctx, assignments, cache)?;
                match op {
                    Unary::ZeroExtend(width) => value.zero_extend(*width),
                    Unary::SignExtend(width) => value.sign_extend(*width),
                    Unary::Extract(hi, lo) => value.extract(*hi, *lo),
                    Unary::Not => value.mk_not(),
                    Unary::Bvneg => value.mk_bvneg(),
                }
            }
            Self::Binary(op, lhs, rhs) => {
                let lhs = lhs.evaluate(ctx, assignments, cache)?;
                let rhs = rhs.evaluate(ctx, assignments, cache)?;
                match op {
                    Binary::Bvadd => lhs.mk_bvadd(&rhs),
                    Binary::Bvsub => lhs.mk_bvsub(&rhs),
                    Binary::Bvmul => lhs.mk_bvmul(&rhs),
                    Binary::Bvsdiv => lhs.mk_bvsdiv(&rhs),
                    Binary::Bvshl => lhs.mk_bvshl(&rhs),
                    Binary::Bvand => lhs.mk_bvand(&rhs),
                    Binary::Bvor => lhs.mk_bvor(&rhs),
                    Binary::Bvlshr => lhs.mk_bvlshr(&rhs),
                    Binary::Eq => lhs.mk_eq(&rhs),
                    Binary::Neq => lhs.mk_eq(&rhs).mk_not(),
                    Binary::Bvult => lhs.mk_bvult(&rhs),
                    Binary::Bvule => lhs.mk_bvule(&rhs),
                    Binary::Bvugt => lhs.mk_bvugt(&rhs),
                    Binary::Bvuge => lhs.mk_bvuge(&rhs),
                    Binary::Bvslt => lhs.mk_bvslt(&rhs),
                    Binary::Bvsle => lhs.mk_bvsle(&rhs),
                    Binary::Bvsgt => lhs.mk_bvsgt(&rhs),
                    Binary::Bvsge => lhs.mk_bvsge(&rhs),
                    Binary::And => lhs.mk_and(&rhs),
                    Binary::Or => lhs.mk_or(&rhs),
                }
            }
        };
        cache.values.insert(self, value.clone());
        Ok(value)
    }
}

// 每位代表一类输入。超过 128 个输入时碰撞只会多保留代入项。
pub(super) fn input_bit(index: usize) -> u128 {
    1 << (index % u128::BITS as usize)
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(crate) fn arrival_fact_summary(
        &self,
        symbols: impl IntoIterator<Item = Sym>,
    ) -> Option<Arc<ArrivalFactSummary>> {
        self.choice_dag.as_ref()?;
        self.transaction_conditions.last()?;
        let prefix = PathConditions::new(self)?;
        let domains = prefix.index.domains.borrow();
        let model = self.has_stashed_model();
        let deferred = self.region_queries_deferred();
        let slots: HashMap<_, _> = symbols
            .into_iter()
            .filter_map(|sym| {
                let (FiniteDomain::Known(values) | FiniteDomain::Bounded(values)) =
                    domains.get(&(sym, model, deferred))?
                else {
                    return None;
                };
                Some((sym, values.clone()))
            })
            .collect();
        (!slots.is_empty()).then(|| Arc::new(ArrivalFactSummary { guards: self.transaction_conditions.clone(), slots }))
    }

    /// 只在实际发布的 ITE 上接续到达事实。复杂分组中无法确认的选择关系继续按定义推导。
    pub(crate) fn install_arrival_choices(
        &mut self,
        start: u32,
        left: Option<&ArrivalFactSummary>,
        right: Option<&ArrivalFactSummary>,
    ) {
        if left.is_none() && right.is_none() {
            return;
        }
        let Some(prefix) = PathConditions::new(self) else { return };
        let mut updates = Vec::new();
        for raw in start..self.next_join_symbol() {
            let output = Sym::from_u32(raw);
            let Some(Exp::Ite(selector, first, second)) = prefix.definition(output) else {
                continue;
            };
            for (side, (summary, operand)) in [(left, first), (right, second)].into_iter().enumerate() {
                let (Some(summary), Exp::Var(symbol)) = (summary, operand.as_ref()) else {
                    continue;
                };
                let Some(values) = summary.slots.get(symbol) else { continue };
                let (arrival, ancestors) = summary.guards.split_last().unwrap();
                let selected =
                    if side == 0 { self.translate_exp(selector) } else { self.translate_exp(selector).mk_not() };
                if self.translate_exp(arrival).z3_ast == selected.z3_ast {
                    updates.push((output, side, ancestors.to_vec(), Arc::new(values.clone())));
                }
            }
        }
        let index = self.finite_prefix.as_mut().unwrap();
        for (output, side, ancestors, values) in updates {
            let choice = index
                .joined_choices
                .entry(output)
                .or_insert_with(|| JoinedChoices { ancestors: ancestors.clone(), operands: [None, None] });
            if choice.ancestors == ancestors {
                choice.operands[side] = Some(values);
            }
        }
    }

    fn with_choice_graph<T>(
        &self,
        prefix: &PathConditions<'_, B>,
        f: impl FnOnce(&mut Graph<'_, '_, 'ctx, B>) -> T,
    ) -> T {
        if let Some(dag) = &self.choice_dag {
            assert!(std::ptr::eq(dag.context, self.ctx));
            let mut scopes = dag.scopes.borrow_mut();
            let (guards, revision) = prefix.index.choice_revision();
            let state = IncrementalChoiceDag::current(&mut scopes, guards, revision);
            f(&mut Graph {
                solver: self,
                prefix,
                state,
                incremental: true,
                width_bounds: false,
                scalar_proof_assertions: None,
            })
        } else {
            let mut state = ChoiceGraph::default();
            f(&mut Graph {
                solver: self,
                prefix,
                state: &mut state,
                incremental: false,
                width_bounds: false,
                scalar_proof_assertions: None,
            })
        }
    }

    /// 若连忽略断言相关性所得的上界都满足消费者，便无需逐组证明可达性。
    pub(super) fn choice_values_within(
        &self,
        prefix: &PathConditions<'_, B>,
        sym: Sym,
        fits: impl Fn(&Formula) -> bool,
    ) -> bool {
        // 在递归构图之前，用定义内的节点数保守估计每条引用链所需的栈深。
        // 只有做过更深的检查，才可以跳过同一符号的共享子图。
        use crate::executor::stats::memory_stats::exp_stats;
        let mut checked = HashMap::new();
        let mut pending = vec![(sym, SCALAR_PROOF_DEPTH)];
        while let Some((symbol, remaining)) = pending.pop() {
            if stopping() {
                return false;
            }
            let Some(definition) = prefix.definition(symbol) else { continue };
            let previous = checked.entry(symbol).or_insert(usize::MAX);
            if *previous <= remaining {
                continue;
            }
            *previous = remaining;
            let Some(remaining) = remaining.checked_sub(exp_stats(definition).0) else { return false };
            pending.extend(definition.variables().into_iter().map(|input| (input, remaining)));
        }

        self.with_choice_graph(prefix, |graph| {
            let Some(root) = graph.build(&Exp::Var(sym)) else { return false };
            let mut remaining = SCALAR_PROOF_BUDGET;
            graph.visit(&root, None, |mut value, _, _, _| {
                if remaining == 0 {
                    return false;
                }
                remaining -= 1;
                value.finite_bits().as_ref().is_some_and(&fits)
            })
        })
    }

    pub(super) fn scalar_definition_upper(&self, prefix: &PathConditions<'_, B>, sym: Sym, count: usize) -> Bound {
        let mut state = ChoiceGraph::default();
        let mut graph = Graph {
            solver: self,
            prefix,
            state: &mut state,
            incremental: false,
            width_bounds: false,
            scalar_proof_assertions: Some(count),
        };
        let root = graph.build(&Exp::Var(sym))?;
        let mut seen = HashMap::new();
        let mut output = Vec::new();
        // 上界缓存只做有限的预计算。达到缓存预算时，继续用原入口完整推导。
        let mut remaining = SCALAR_PROOF_BUDGET;
        let complete = graph.visit(&root, None, |mut value, _, _, _| {
            let Some(constant) = required_constant(value.finite_bits(), "标量上界必须为位向量常量") else {
                return false;
            };
            if seen.insert(value.z3_ast, value).is_none() {
                output.push(constant);
            }
            remaining -= 1;
            remaining > 0
        });
        complete.then_some(output)
    }

    pub(super) fn choice_bounds(&self, prefix: &PathConditions<'_, B>, subject: &Formula) -> Bound {
        let (Some(dag), Exp::Var(sym)) = (&self.choice_dag, subject) else {
            return prefix.bounds(subject);
        };
        let mut scopes = dag.scopes.borrow_mut();
        let (guards, revision) = prefix.index.choice_revision();
        let state = IncrementalChoiceDag::current(&mut scopes, guards, revision);
        state.bounds.entry(*sym).or_insert_with(|| prefix.bounds(subject)).clone()
    }

    /// 按产生目标值的输入重算活动守卫。只要一组赋值尚未被排除，就保留该值。
    pub(crate) fn refine_guarded_values(
        &self,
        target: Sym,
        values: &mut Vec<Formula>,
        in_bounds: impl Fn(&Formula) -> bool,
        expand_outer_operands: bool,
    ) {
        let Some(last_guard) = self.transaction_conditions.last() else { return };
        let Some(prefix) = PathConditions::new(self) else {
            return;
        };
        self.with_choice_graph(&prefix, |graph| {
            let exp = Exp::Var(target);
            let Some(root) = graph.build(&exp) else {
                return;
            };
            graph.retain_guarded(target, &root, None, values);
            if values.iter().all(&in_bounds) {
                return;
            }
            // 最近的选择守卫可能比较另一个有限操作数。两者共用输入赋值，
            // 逐个补算比较操作数，避免把多个独立守卫展开为笛卡尔积。
            let mut subjects = Vec::new();
            // retain_guarded 已检查全部活动守卫。若剩余越界值可交给出口证明，
            // 保留原重试臂的比较剪枝，避免为外层其它操作数展开第二组联合枚举。
            if expand_outer_operands && super::scalar::enabled() {
                for guard in self.transaction_conditions.iter().rev() {
                    prefix.comparison_subjects(guard, &mut subjects);
                }
            } else {
                prefix.comparison_subjects(last_guard, &mut subjects);
            }
            let mut visited = HashSet::new();
            for subject in subjects {
                let Exp::Var(sym) = subject else { continue };
                if *sym == target || !visited.insert(*sym) {
                    continue;
                }
                let Some(node) = graph.build(subject) else { continue };
                graph.retain_guarded(target, &root, Some((*sym, &node)), values);
                if values.iter().all(&in_bounds) {
                    break;
                }
            }
        });
    }

    pub(super) fn combined_values(
        &self,
        prefix: &PathConditions<'_, B>,
        exp: &Formula,
        accept: impl FnMut(Ast<'ctx>, bool) -> bool,
    ) -> Option<()> {
        self.visit_combined_values(prefix, exp, false, accept).map(|_| ())
    }

    pub(in crate::smt) fn finite_domain_predicate_impossible(&self, exp: &Formula) -> bool {
        let Some(prefix) = PathConditions::new(self) else { return false };
        self.visit_combined_values(&prefix, exp, true, |_, _| false) == Some(true)
    }

    fn visit_combined_values(
        &self,
        prefix: &PathConditions<'_, B>,
        exp: &Formula,
        skip_false: bool,
        mut accept: impl FnMut(Ast<'ctx>, bool) -> bool,
    ) -> Option<bool> {
        #[cfg(test)]
        COMBINED_VALUES_CALLS.set(COMBINED_VALUES_CALLS.get() + 1);
        self.with_choice_graph(prefix, |graph| {
            let witness = self.has_stashed_model();
            if graph.incremental {
                if let Some((_, _, values)) =
                    graph.state.outputs.iter().find(|(key, certified, _)| key == exp && *certified == witness)
                {
                    let completed = values.iter().all(|(value, exact)| {
                        let value = value.get(self.ctx);
                        (skip_false && value.clone().structural_bool() == Some(false)) || accept(value, *exact)
                    });
                    return (!stopping()).then_some(completed);
                }
            }
            let root = graph.build_for_projection(exp, skip_false)?;
            if graph.width_bounds {
                // 位宽补出的上界允许直接排除恒假的目标。只要还有候选，
                // 就保持原反证入口的未证成结果，避免为新候选回读整段历史。
                let excluded = graph.visit(&root, None, |mut value, _, _, _| value.structural_bool() == Some(false));
                return (!stopping()).then_some(excluded);
            }
            let (reachable, fixed) = root.reachable_inputs();
            if reachable.is_empty() && fixed.is_empty() && (graph.incremental || graph.state.inputs.is_empty()) {
                return None;
            }
            let collect_outputs = graph.incremental && !skip_false;
            let batch_refutation = skip_false && self.ctx.has_unbounded_rewriting();
            let mut outputs = Vec::new();
            let stage1 = super::scalar::enabled() || graph.incremental;
            // 先化简前件，互斥臂留下的整条断言无需翻译。兼容其它投影入口的原式缓存。
            let ordinary = prefix.ordinary_assertion_count();
            let mut cache = stage1.then(|| prefix.index.projection.borrow_mut());
            if let Some(cache) = &mut cache {
                prefix.translate_projection_guards(self, cache);
            }
            let mut active = (self.region_queries_deferred() && !self.transaction_conditions.is_empty())
                .then(|| prefix.index.arm_facts.borrow_mut());
            if let Some(active) = &mut active {
                active.update_guards(self, prefix);
            }
            // 此入口仅以 Unsat 排除候选，局部前提仍有解时返回未证成。
            // 精确枚举继续使用完整前缀。保留原下标以复用同一断言的翻译缓存。
            let start = if skip_false {
                self.savepoints.iter().rev().find_map(|point| point.refutation_start).unwrap_or(0)
            } else {
                0
            };
            if skip_false && start > 0 && crate::executor::stats::loop_observations::enabled() {
                eprintln!(
                    "{}",
                    serde_json::json!({"kind":"loop_refutation_roots", "window":start, "count":ordinary - start})
                );
            }
            let facts: Vec<_> = (0..ordinary - start)
                .map(|index| (index, prefix.ordinary_assertion(ordinary - 1 - index)))
                .chain(self.transaction_conditions.iter().enumerate().map(|(i, guard)| (ordinary + i, guard)))
                .filter_map(|(index, exp)| {
                    let is_guard = index >= ordinary;
                    let reduced = match active.as_mut().filter(|_| !is_guard) {
                        Some(active) => active.guarded_assertion(exp, prefix),
                        None => Cow::Borrowed(exp),
                    };
                    if matches!(reduced.as_ref(), Exp::Bool(true)) {
                        return None;
                    }
                    let ast = match (&mut cache, &reduced) {
                        (Some(cache), Cow::Borrowed(_)) if is_guard => {
                            prefix.index.asts.get(cache.guards[index - ordinary])
                        }
                        (Some(cache), Cow::Borrowed(_)) => prefix.projection_assertion(self, cache, index, exp),
                        _ => self.translate_exp(reduced.as_ref()),
                    };
                    Some((reduced, ast, is_guard))
                })
                .collect();
            drop(active);
            drop(cache);
            // 固定守卫同样要进入断言的依赖掩码，但在枚举栈中没有候选位置。
            let fixed_base = graph.state.inputs.len();
            let fixed_indices: HashMap<_, _> =
                fixed.into_iter().enumerate().map(|(i, a)| (a, fixed_base + i)).collect();
            let mut dependencies = rewrites::InputDependencies::new(
                reachable
                    .iter()
                    .map(|&i| (i, graph.state.inputs[i].anchor.z3_ast))
                    .chain(fixed_indices.iter().map(|(&anchor, &i)| (i, anchor))),
            );
            // 原始定义也可能含有被 Z3 化简消去的锚点，须同时检查两个表达式图。
            let mut source_dependencies = None;
            let mut relevant_facts = Vec::new();
            for (exp, ast, is_guard) in &facts {
                let exp = exp.as_ref();
                let is_guard = *is_guard;
                let mask = dependencies.mask(ast.z3_ast, ast.ctx.z3_ctx)?;
                let inputs = direct_inputs(exp);
                let depends = !stage1
                    || mask != 0
                    || inputs.iter().any(|sym| {
                        source_dependencies
                            .get_or_insert_with(|| {
                                prefix.affected_definitions(
                                    reachable.iter().filter_map(|&i| graph.state.inputs[i].symbol),
                                )
                            })
                            .contains(sym)
                    });
                if !depends && !batch_refutation {
                    match prefix.index.rewrites.for_assertion(is_guard).simplified(ast.clone()).0 {
                        Some(true) => continue,
                        Some(false) => return Some(true),
                        None => (),
                    }
                }
                relevant_facts.push((exp, inputs, ast, mask, depends, is_guard));
            }
            // 普通断言原本按从新到旧排列。只在批量布尔反证中提前访问活动守卫。
            let guard_start = if batch_refutation {
                relevant_facts.partition_point(|(_, _, _, _, _, is_guard)| !is_guard)
            } else {
                relevant_facts.len()
            };
            let (ordinary_facts, active_guards) = relevant_facts.split_at(guard_start);
            let mut negative_atoms = Vec::new();
            let mut literals = HashMap::new();
            for sym in prefix.bool_symbols().filter(|_| !batch_refutation) {
                let atom = self.decls[&sym].ast();
                let negative = atom.mk_not();
                literals.insert(atom.z3_ast, (sym, true));
                literals.insert(negative.z3_ast, (sym, false));
                negative_atoms.push(negative);
            }
            // 同一组已赋值符号的依赖只取决于原定义，与具体值无关。只在当前证明内
            // 复用最近一组符号的判定，定义版本或活动前缀变化后会重新初始化。
            let mut last_inputs = Vec::new();
            let mut candidate_dependencies = None;
            let mut subgraphs = rewrites::SubgraphRewrites::new(self.ctx);
            let completed = graph.visit(&root, None, |value, stack, assignments, evaluated| {
                // 此组合已无法满足目标，路径约束只会继续缩小可行域。
                if skip_false && value.clone().structural_bool() == Some(false) {
                    return true;
                }
                let mut projected = HashMap::new();
                let mut anchors = Vec::new();
                let mut values = Vec::new();
                let mut free_replacements = Vec::new();
                let mut bindings = Vec::new();
                for &(index, next) in stack {
                    let input = &graph.state.inputs[index];
                    let assigned = assignments[index].as_ref().expect("活跃的有限域分支必须已有赋值");
                    if let Some(sym) = input.symbol {
                        projected.insert(sym, Some(input.choices[next - 1].clone()));
                    }
                    if let Some(previous) = anchors.iter().position(|&a| a == input.anchor.z3_ast) {
                        if graph.incremental && values[previous] != assigned.z3_ast {
                            return true;
                        }
                    }
                    anchors.push(input.anchor.z3_ast);
                    values.push(assigned.z3_ast);
                    if input.free {
                        free_replacements.push((input.anchor.z3_ast, assigned.z3_ast));
                    } else {
                        bindings.push(input.anchor.get(self.ctx).mk_eq(assigned));
                    }
                }
                let mut indices: Vec<_> = stack.iter().map(|&(index, _)| index).collect();
                let mut fixed_values = Vec::new();
                for fixed in &evaluated.fixed {
                    let anchor = fixed.anchor.z3_ast;
                    let assigned = Ast::mk_bool(self.ctx, fixed.truth);
                    if let Some(index) = anchors.iter().position(|&a| a == anchor) {
                        if values[index] != assigned.z3_ast {
                            return true;
                        }
                        continue;
                    }
                    indices.push(fixed_indices[&anchor]);
                    anchors.push(anchor);
                    values.push(assigned.z3_ast);
                    free_replacements.push((anchor, assigned.z3_ast));
                    projected.insert(fixed.sym, Some(Exp::Bool(fixed.truth)));
                    fixed_values.push(assigned);
                }
                let replacements: Vec<_> = anchors.iter().copied().zip(values.iter().copied()).collect();
                let mut local_replacements = HashMap::new();
                let rewrites = prefix.index.rewrites.for_assertion(true);
                let mut binding_dependencies =
                    rewrites::InputDependencies::new(free_replacements.iter().map(|&(from, _)| from).enumerate());
                // 派生输入必须满足其定义。先用同组自由输入检查绑定，矛盾组无需访问路径断言。
                // 幸存组仍按原顺序合取残余，绑定的化简结果已在重写表内。
                if !free_replacements.is_empty()
                    && bindings.iter().any(|binding| {
                        let Some((_, truth, fact)) =
                            rewrites.narrow(&free_replacements, binding, &mut binding_dependencies, &mut subgraphs)
                        else {
                            return false;
                        };
                        rewrites.after_narrow(truth, fact).0 == Some(false)
                    })
                {
                    return true;
                }
                let mut assigned_inputs: Vec<_> = projected.keys().copied().collect();
                assigned_inputs.sort_unstable_by_key(|sym| sym.as_u32());
                if assigned_inputs != last_inputs {
                    candidate_dependencies = None;
                    last_inputs = assigned_inputs;
                }
                let mut residual = Ast::mk_bool(self.ctx, true);
                let mut assignments_by_literal = HashMap::new();
                let mut exact = true;
                let mut reuse_witness = self.has_stashed_model() && bindings.is_empty();
                let mut possible = true;
                let mut guard_and_binding_residuals = Vec::new();
                let assertions =
                    active_guards.iter().chain(ordinary_facts).map(|(exp, inputs, ast, mask, depends, is_guard)| {
                        (Some((*exp, inputs.as_ref(), *mask, *depends)), *ast, *is_guard)
                    });
                for (source, original, is_guard) in assertions.chain(bindings.iter().map(|ast| (None, ast, true))) {
                    #[cfg(test)]
                    JOINT_ORDINARY_VISITS.set(JOINT_ORDINARY_VISITS.get() + usize::from(!is_guard));
                    let early_guard = batch_refutation && is_guard && source.is_some();
                    let mut add_residual = |fact| {
                        if early_guard {
                            let mut guard = Ast::clone(&fact);
                            // 单项区间判定也可能返回假，但原合取不逐项使用区间判定。
                            if guard.structural_bool() == Some(false) && guard.get_bool_value() == Some(false) {
                                return false;
                            }
                        }
                        if batch_refutation && is_guard {
                            guard_and_binding_residuals.push(fact);
                        } else {
                            residual = residual.mk_and(&fact);
                        }
                        true
                    };
                    let rewrites = prefix.index.rewrites.for_assertion(is_guard);
                    let relevant = if let Some((_, _, mask, _)) = source {
                        local_replacements
                            .entry(mask)
                            .or_insert_with(|| {
                                indices
                                    .iter()
                                    .zip(&replacements)
                                    .filter(|(index, _)| mask & input_bit(**index) != 0)
                                    .map(|(_, pair)| *pair)
                                    .collect::<Vec<_>>()
                            })
                            .as_slice()
                    } else {
                        &free_replacements
                    };
                    let inputs = if source.is_some() { &mut dependencies } else { &mut binding_dependencies };
                    let narrowed = if batch_refutation {
                        let substituted = if relevant.is_empty() {
                            Some((original.clone(), None))
                        } else {
                            subgraphs.substitute(original, relevant, inputs, true)
                        };
                        substituted.map(|(fact, folded)| {
                            (fact.z3_ast == original.z3_ast, folded.or_else(|| fact.get_bool_value()), fact)
                        })
                    } else {
                        rewrites.narrow(relevant, original, inputs, &mut subgraphs)
                    };
                    let Some((unchanged, mut truth, mut fact)) = narrowed else { return false };
                    reuse_witness &= unchanged;
                    if truth.is_none() {
                        if let Some((source, inputs, _, _)) = source.filter(|(_, inputs, _, depends)| {
                            *depends
                                && !last_inputs.is_empty()
                                && (is_guard
                                    || inputs.iter().any(|&sym| {
                                        candidate_dependencies
                                            .get_or_insert_with(|| {
                                                prefix.affected_definitions(last_inputs.iter().copied())
                                            })
                                            .contains(&sym)
                                    }))
                        }) {
                            #[cfg(test)]
                            JOINT_SOURCE_VISITS.set(JOINT_SOURCE_VISITS.get() + usize::from(!is_guard));
                            let mut changed = false;
                            // 按原式顺序求值。前一条断言已算出的定义直接从本组取。
                            for &sym in inputs {
                                changed |= match projected.get(&sym) {
                                    Some(value) => value.is_some(),
                                    None => self
                                        .project_finite_definition_with_dependencies(
                                            sym,
                                            prefix,
                                            &mut projected,
                                            Some(candidate_dependencies.get_or_insert_with(|| {
                                                prefix.affected_definitions(last_inputs.iter().copied())
                                            })),
                                        )
                                        .is_some(),
                                };
                            }
                            if changed {
                                #[cfg(test)]
                                JOINT_SOURCE_REBUILDS.set(JOINT_SOURCE_REBUILDS.get() + 1);
                                let substituted = source
                                    .map_var(&mut |sym| {
                                        Ok::<_, std::convert::Infallible>(
                                            projected[sym].clone().unwrap_or(Exp::Var(*sym)),
                                        )
                                    })
                                    .unwrap();
                                let Some(mut other) =
                                    self.translate_exp(&substituted).substitute_many(&anchors, &values)
                                else {
                                    return false;
                                };
                                if batch_refutation {
                                    // 原始定义上的代入与原生 AST 上的代入都是当前候选的前提。
                                    if !add_residual(other) {
                                        return true;
                                    }
                                } else if let Some(current) = other.structural_bool() {
                                    truth = Some(current);
                                    fact = other;
                                    reuse_witness = false;
                                }
                            }
                        }
                    }
                    let (truth, fact) =
                        if batch_refutation { (truth, fact) } else { rewrites.after_narrow(truth, fact) };
                    match truth {
                        Some(true) => (),
                        Some(false) => {
                            possible = false;
                            break;
                        }
                        None => {
                            if let Some(&(sym, positive)) = literals.get(&fact.z3_ast) {
                                if assignments_by_literal.insert(sym, positive).is_some_and(|prev| prev != positive) {
                                    possible = false;
                                    break;
                                }
                            } else {
                                exact = false;
                            }
                            if !add_residual(fact) {
                                return true;
                            }
                        }
                    }
                }
                if possible {
                    // 幸存候选仍按普通断言、活动守卫、绑定的原顺序合取原始投影项。
                    for fact in guard_and_binding_residuals {
                        residual = residual.mk_and(&fact);
                    }
                }
                #[cfg(test)]
                record_joint_residual(&residual);
                // 反证只需判断整体能否为假。合取共享守卫后再化简，每个共享子图只处理一次。
                if possible && residual.structural_bool() != Some(false) {
                    let exact = exact || reuse_witness;
                    if collect_outputs
                        && !outputs
                            .iter()
                            .any(|(ast, cached): &(ChoiceAst, bool)| ast.z3_ast == value.z3_ast && *cached == exact)
                    {
                        outputs.push((ChoiceAst::keep(value.clone()), exact));
                    }
                    return accept(value, exact);
                }
                true
            });
            if stopping() {
                return None;
            }
            if collect_outputs && completed {
                // 缓存容量只影响复用；全部可行候选仍交给调用方。
                if graph.state.outputs.len() == 64 {
                    graph.state.outputs.remove(0);
                }
                graph.state.outputs.push((exp.clone(), witness, outputs));
            }
            Some(completed)
        })
    }
}

#[cfg(test)]
#[path = "arithmetic_reference.rs"]
mod reference;
