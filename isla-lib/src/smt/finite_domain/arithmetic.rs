//! 对原始定义建立共享表达式图。沿一组输入赋值遍历，只展开当前 ITE 值臂。
use super::*;
use std::borrow::Cow;
use std::rc::Rc;

type Formula = Exp<Sym>;

// 限制可选的上界证明及新增位运算子图的组合数。
const SCALAR_PROOF_BUDGET: usize = 512;
// 八个宽度与 64 位输入的 65 个尾零数可在同一个循环入口相遇。
const LOOP_PROOF_BUDGET: usize = 2 * SCALAR_PROOF_BUDGET;
const SCALAR_PROOF_DEPTH: usize = 128;

#[cfg(test)]
thread_local! {
    pub(super) static JOINT_RESIDUALS: RefCell<Option<Vec<String>>> = const { RefCell::new(None) };
    pub(super) static JOINT_SOURCE_REBUILDS: Cell<usize> = const { Cell::new(0) };
    pub(super) static JOINT_ORDINARY_VISITS: Cell<usize> = const { Cell::new(0) };
    pub(super) static JOINT_ORDINARY_PREPARATIONS: Cell<usize> = const { Cell::new(0) };
    pub(super) static JOINT_CANDIDATE_VISITS: Cell<usize> = const { Cell::new(0) };
    pub(super) static JOINT_SOURCE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static COMBINED_VALUES_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static GUARD_DECLARATION_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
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
}
type Node = Rc<Expression>;

struct Expression(Kind);

impl Drop for Expression {
    fn drop(&mut self) {
        if matches!(self.0, Kind::Input(_) | Kind::Constant(_)) {
            return;
        }
        let mut pending = Vec::new();
        let mut kind = std::mem::replace(&mut self.0, Kind::Input(0));
        loop {
            match kind {
                Kind::Input(_) | Kind::Constant(_) => (),
                Kind::Unary(_, value) => pending.push(value),
                Kind::Binary(_, left, right) => pending.extend([left, right]),
                Kind::Select(guard, yes, no) => pending.extend([guard, yes, no]),
            }
            let Some(mut owned) = std::iter::from_fn(|| pending.pop()).find_map(Rc::into_inner) else { break };
            kind = std::mem::replace(&mut owned.0, Kind::Input(0));
        }
    }
}

enum Kind {
    Constant(ChoiceAst),
    Input(usize),
    Select(Node, Node, Node),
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
    Bvsrem,
    Bvashr,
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
    inputs: Vec<Input>,
}

// 当前证明的节点持有原生引用，借用时验证所属 Context。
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

struct Graph<'a, 'prefix, 'ctx, B> {
    solver: &'a Solver<'ctx, B>,
    prefix: &'a PathConditions<'prefix, B>,
    state: &'a mut ChoiceGraph,
    width_bounds: bool,
    loop_inputs: bool,
    opaque_guards: bool,
    // 上界证明只读取定义前的普通断言，不借用活动臂事实。
    scalar_proof_assertions: Option<usize>,
}

struct ScalarCombination {
    stack: Vec<(usize, usize)>,
    output: usize,
}

enum Projection<'a> {
    Values,
    Predicate,
    Scalar { combinations: &'a [ScalarCombination], selected: usize },
}

impl<'a, 'ctx, B: BV> Graph<'a, '_, 'ctx, B> {
    fn build(&mut self, exp: &Formula) -> Option<Node> {
        self.build_definition(exp, false)
    }

    fn build_for_projection(&mut self, exp: &Formula, refute: bool) -> Option<Node> {
        let root = self.build(exp);
        if root.is_none() && refute {
            self.width_bounds = true;
            return self.build_definition(exp, true);
        }
        root
    }

    fn narrow_input(&mut self, exp: &Formula, symbol: Option<Sym>, width: u32) -> Option<Node> {
        let choices = if self.scalar_proof_assertions.is_some() && self.width_bounds {
            // 只在构造位向量的容量证明中枚举整个小字段。沿用标量证明预算；
            // 超出预算的图不产生上界，不限制实际输入。
            let count = 1usize.checked_shl(width)?;
            if count > SCALAR_PROOF_BUDGET {
                return None;
            }
            (0..count).map(|i| bits64(i as u64, width)).collect()
        } else if self.loop_inputs && width == 3 {
            (0..8).map(|value| bits64(value, width)).collect()
        } else {
            narrow_width_bound(width)?
        };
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
        Some(Rc::new(Expression(Kind::Input(index))))
    }

    fn symbol_input(&mut self, exp: &Formula, sym: Sym, defined: bool) -> Option<Node> {
        use Exp::*;
        let choices = if let Some(count) = self.scalar_proof_assertions {
            let subject = resolve(exp, self.prefix);
            let mut memo = HashMap::new();
            self.prefix.ordinary_suffix(0).take(count).fold(value_bound(subject, self.prefix), |previous, assertion| {
                intersect(previous, bound(assertion, subject, self.prefix, false, &mut memo))
            })
        } else {
            self.prefix.bounds(exp)
        };
        let choices = choices.or_else(|| {
            if self.loop_inputs && !defined {
                self.solver.loop_input_bound(self.prefix, sym)
            } else {
                None
            }
        });
        let Some(choices) = choices else {
            if !self.width_bounds {
                return None;
            }
            return self.narrow_input(exp, Some(sym), self.solver.length(sym)?);
        };
        let index = self.state.inputs.len();
        self.state.inputs.push(Input {
            symbol: Some(sym),
            guard_symbol: None,
            anchor: ChoiceAst::keep(self.solver.translate_exp(exp)),
            choices,
            free: matches!(resolve(exp, self.prefix), Var(_)),
        });
        Some(Rc::new(Expression(Kind::Input(index))))
    }

    fn guard_input(&mut self, guard: &Formula) -> Node {
        use Exp::*;
        let mut anchor = self.solver.translate_exp(guard);
        if let Some(value) = anchor.structural_bool() {
            return Rc::new(Expression(Kind::Constant(ChoiceAst::keep(Ast::mk_bool(self.solver.ctx, value)))));
        }
        let index = *self.state.guards.entry(anchor.z3_ast).or_insert_with(|| {
            // 守卫已化简，别名可指向更早的声明。用同一原生节点核对声明身份。
            let z3 = anchor.ctx.z3_ctx;
            let name = unsafe {
                rewrite::application(z3, anchor.z3_ast).and_then(|(app, _)| {
                    (Z3_get_app_num_args(z3, app) == 0).then(|| Z3_get_decl_name(z3, Z3_get_app_decl(z3, app)))
                })
            };
            let free =
                name.and_then(|name| self.solver.symbol_namer.decode_symbol(anchor.ctx, name)).is_some_and(|sym| {
                    #[cfg(test)]
                    GUARD_DECLARATION_VISITS.set(GUARD_DECLARATION_VISITS.get() + 1);
                    self.prefix.declares_bool(sym)
                        && self.solver.constant_binding(sym).unwrap().current_ast().z3_ast == anchor.z3_ast
                });
            let index = self.state.inputs.len();
            let guard_symbol = if let Var(sym) = guard { Some(*sym) } else { None };
            self.state.inputs.push(Input {
                symbol: None,
                guard_symbol,
                anchor: ChoiceAst::keep(anchor),
                choices: vec![Bool(true), Bool(false)],
                free,
            });
            index
        });
        Rc::new(Expression(Kind::Input(index)))
    }

    fn build_definition(&mut self, exp: &Formula, width_refutation: bool) -> Option<Node> {
        use Exp::*;
        enum Step<'a> {
            Visit(&'a Formula, Option<Sym>),
            Symbol(&'a Formula, Sym, bool),
            Unary(Unary),
            Extract(&'a Formula, u32, u32, bool),
            Right(Binary, &'a Formula),
            Binary(Binary, Node),
            No(&'a Formula, &'a Formula),
            Guard(&'a Formula, Node),
            Select(&'a Formula, Node, Node),
        }
        let mode = usize::from(self.width_bounds);
        let mut pending = vec![Step::Visit(exp, None)];
        let mut result: Option<Node> = None;
        while let Some(step) = pending.pop() {
            if stopping() {
                return None;
            }
            result = match step {
                Step::Visit(exp, output) => match exp {
                    Var(sym) => {
                        if let Some(cached) = self.state.symbols[mode].get(sym) {
                            cached.clone()
                        } else {
                            let def = self.prefix.definition(*sym);
                            pending.push(Step::Symbol(exp, *sym, def.is_some()));
                            if let Some(def) = def {
                                pending.push(Step::Visit(def, Some(*sym)));
                            }
                            None
                        }
                    }
                    Bool(_) | Bits(_) | Bits64(_) | Enum(_) => {
                        Some(Rc::new(Expression(Kind::Constant(ChoiceAst::keep(self.solver.translate_exp(exp))))))
                    }
                    Ite(g, yes, no) => {
                        pending.extend([Step::No(g, no), Step::Visit(yes, None)]);
                        continue;
                    }
                    Extract(hi, lo, value) => {
                        pending.extend([Step::Extract(exp, *hi, *lo, output.is_none()), Step::Visit(value, None)]);
                        continue;
                    }
                    ZeroExtend(_, value) | SignExtend(_, value) | Not(value) | Bvneg(value) => {
                        let op = match exp {
                            ZeroExtend(w, _) => Unary::ZeroExtend(*w),
                            SignExtend(w, _) => Unary::SignExtend(*w),
                            Not(_) => Unary::Not,
                            Bvneg(_) => Unary::Bvneg,
                            _ => unreachable!(),
                        };
                        pending.extend([Step::Unary(op), Step::Visit(value, None)]);
                        continue;
                    }
                    _ => {
                        let (op, left, right) = match exp {
                            Bvadd(a, b) => (Binary::Bvadd, a, b),
                            Bvsub(a, b) => (Binary::Bvsub, a, b),
                            Bvmul(a, b) => (Binary::Bvmul, a, b),
                            Bvsdiv(a, b) => (Binary::Bvsdiv, a, b),
                            Bvsrem(a, b) => (Binary::Bvsrem, a, b),
                            // 算术右移可枚举已有的有限候选。位宽补全反证沿用原构图范围，
                            // 避免仅凭窄字段的位宽展开地址定义，提前消去待认证的分支。
                            Bvashr(a, b) if !width_refutation => (Binary::Bvashr, a, b),
                            Bvshl(a, b) => (Binary::Bvshl, a, b),
                            Bvand(a, b) => (Binary::Bvand, a, b),
                            Bvor(a, b) => (Binary::Bvor, a, b),
                            Bvlshr(a, b) => (Binary::Bvlshr, a, b),
                            Eq(a, b) => (Binary::Eq, a, b),
                            Neq(a, b) => (Binary::Neq, a, b),
                            Bvult(a, b) => (Binary::Bvult, a, b),
                            Bvule(a, b) => (Binary::Bvule, a, b),
                            Bvugt(a, b) => (Binary::Bvugt, a, b),
                            Bvuge(a, b) => (Binary::Bvuge, a, b),
                            Bvslt(a, b) => (Binary::Bvslt, a, b),
                            Bvsle(a, b) => (Binary::Bvsle, a, b),
                            Bvsgt(a, b) => (Binary::Bvsgt, a, b),
                            Bvsge(a, b) => (Binary::Bvsge, a, b),
                            And(a, b) => (Binary::And, a, b),
                            Or(a, b) => (Binary::Or, a, b),
                            _ => {
                                result = None;
                                continue;
                            }
                        };
                        pending.extend([Step::Right(op, right), Step::Visit(left, None)]);
                        continue;
                    }
                },
                Step::Symbol(exp, sym, defined) => {
                    let node = result.or_else(|| self.symbol_input(exp, sym, defined));
                    self.state.symbols[mode].insert(sym, node.clone());
                    node
                }
                Step::Unary(op) => result.map(|v| Rc::new(Expression(Kind::Unary(op, v)))),
                Step::Extract(exp, hi, lo, anonymous) => match result {
                    Some(v) => Some(Rc::new(Expression(Kind::Unary(Unary::Extract(hi, lo), v)))),
                    None if self.width_bounds && anonymous => self.narrow_input(exp, None, hi - lo + 1),
                    None => None,
                },
                Step::Right(op, right) => {
                    if let Some(left) = result.take() {
                        pending.extend([Step::Binary(op, left), Step::Visit(right, None)]);
                    }
                    continue;
                }
                Step::Binary(op, left) => result.and_then(|right| {
                    let small = matches!(op, Binary::Bvand | Binary::Bvor | Binary::Bvlshr);
                    let node = Expression(Kind::Binary(op, left, right));
                    if small {
                        node.reachable_inputs().into_iter().try_fold(1usize, |count, i| {
                            let count = count.checked_mul(self.state.inputs[i].choices.len())?;
                            (count <= SCALAR_PROOF_BUDGET).then_some(count)
                        })?;
                    }
                    Some(Rc::new(node))
                }),
                Step::No(g, no) => {
                    if let Some(yes) = result.take() {
                        pending.extend([Step::Guard(g, yes), Step::Visit(no, None)]);
                    }
                    continue;
                }
                Step::Guard(g, yes) => {
                    if let Some(no) = result.take() {
                        pending.push(Step::Select(g, yes, no));
                        if !self.opaque_guards {
                            pending.push(Step::Visit(g, None));
                        }
                    }
                    continue;
                }
                Step::Select(g, yes, no) => {
                    let guard = result.unwrap_or_else(|| self.guard_input(g));
                    Some(Rc::new(Expression(Kind::Select(guard, yes, no))))
                }
            };
        }
        result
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

    fn visit_upper(
        &self,
        root: &Expression,
        mut record: impl FnMut(Ast<'ctx>, Formula, &[(usize, usize)]),
    ) -> Option<()> {
        // 完整遍历才可使用上界。尝试访问预算之外的组合时才停止。
        let mut remaining = if self.loop_inputs { LOOP_PROOF_BUDGET } else { SCALAR_PROOF_BUDGET };
        let complete = self.visit(root, None, |mut value, stack, _, _| {
            if remaining == 0 {
                return false;
            }
            let Some(constant) = required_constant(value.finite_bits(), "标量上界必须为位向量常量") else {
                return false;
            };
            record(value, constant, stack);
            remaining -= 1;
            true
        });
        complete.then_some(())
    }

    fn enumerate_upper(&mut self, sym: Sym) -> Bound {
        let root = self.build(&Exp::Var(sym))?;
        let mut seen = HashMap::new();
        let mut output = Vec::new();
        self.visit_upper(&root, |ast, constant, _| {
            if seen.insert(ast.z3_ast, ast).is_none() {
                output.push(constant);
            }
        })?;
        Some(output)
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
    fn reachable_inputs(&self) -> HashSet<usize> {
        self.input_sets(false).0
    }

    fn input_sets(&self, collect_required: bool) -> (HashSet<usize>, HashSet<usize>) {
        let mut inputs = HashSet::new();
        let mut required_inputs = HashSet::new();
        let mut seen = HashSet::new();
        let mut pending = vec![(self, collect_required)];
        while let Some((node, required)) = pending.pop() {
            if !seen.insert((std::ptr::from_ref(node), required)) {
                continue;
            }
            match &node.0 {
                Kind::Input(index) => {
                    inputs.insert(*index);
                    if required {
                        required_inputs.insert(*index);
                    }
                }
                Kind::Constant(_) => (),
                Kind::Unary(_, value) => pending.push((value, required)),
                Kind::Binary(_, left, right) => pending.extend([(left.as_ref(), required), (right, required)]),
                // 两个值臂各按需访问。只有守卫能由这个节点保证求值。
                Kind::Select(guard, yes, no) => pending.extend([(guard.as_ref(), required), (yes, false), (no, false)]),
            }
        }
        (inputs, required_inputs)
    }

    // 返回本次求值所需的下一个输入。多个操作数引用同一输入时复用其赋值。
    fn evaluate<'ctx>(
        &self,
        ctx: &'ctx Context,
        assignments: &[Option<Ast<'ctx>>],
        cache: &mut Evaluated<'ctx>,
    ) -> Result<Ast<'ctx>, EvaluationPending> {
        enum Step<'a> {
            Visit(&'a Expression),
            Select(&'a Expression, &'a Expression, &'a Expression, &'a Expression),
            Selected(&'a Expression, &'a Expression),
            Apply(&'a Expression),
        }
        let mut pending = vec![Step::Visit(self)];
        while let Some(step) = pending.pop() {
            let (node, value) = match step {
                Step::Visit(node) => {
                    if cache.values.contains_key(&std::ptr::from_ref(node)) {
                        continue;
                    }
                    match &node.0 {
                        Kind::Constant(v) => (node, v.get(ctx)),
                        Kind::Input(i) => (node, assignments[*i].clone().ok_or(EvaluationPending::Input(*i))?),
                        Kind::Select(g, yes, no) => {
                            pending.extend([Step::Select(node, g, yes, no), Step::Visit(g)]);
                            continue;
                        }
                        Kind::Unary(_, v) => {
                            pending.extend([Step::Apply(node), Step::Visit(v)]);
                            continue;
                        }
                        Kind::Binary(_, a, b) => {
                            pending.extend([Step::Apply(node), Step::Visit(b), Step::Visit(a)]);
                            continue;
                        }
                    }
                }
                Step::Select(node, g, yes, no) => {
                    let mut guard = cache.values[&std::ptr::from_ref(g)].clone();
                    let chosen = if required_constant(guard.structural_bool(), "有限域守卫必须为常量")
                        .ok_or(EvaluationPending::Stopped)?
                    {
                        yes
                    } else {
                        no
                    };
                    pending.extend([Step::Selected(node, chosen), Step::Visit(chosen)]);
                    continue;
                }
                Step::Selected(node, chosen) => (node, cache.values[&std::ptr::from_ref(chosen)].clone()),
                Step::Apply(node) => (
                    node,
                    match &node.0 {
                        Kind::Unary(op, v) => {
                            let value = &cache.values[&Rc::as_ptr(v)];
                            match op {
                                Unary::ZeroExtend(width) => value.zero_extend(*width),
                                Unary::SignExtend(width) => value.sign_extend(*width),
                                Unary::Extract(hi, lo) => value.extract(*hi, *lo),
                                Unary::Not => value.mk_not(),
                                Unary::Bvneg => value.mk_bvneg(),
                            }
                        }
                        Kind::Binary(op, a, b) => {
                            let lhs = &cache.values[&Rc::as_ptr(a)];
                            let rhs = &cache.values[&Rc::as_ptr(b)];
                            match op {
                                Binary::Bvadd => lhs.mk_bvadd(rhs),
                                Binary::Bvsub => lhs.mk_bvsub(rhs),
                                Binary::Bvmul => lhs.mk_bvmul(rhs),
                                Binary::Bvsdiv => lhs.mk_bvsdiv(rhs),
                                Binary::Bvsrem => lhs.mk_bvsrem(rhs),
                                Binary::Bvashr => lhs.mk_bvashr(rhs),
                                Binary::Bvshl => lhs.mk_bvshl(rhs),
                                Binary::Bvand => lhs.mk_bvand(rhs),
                                Binary::Bvor => lhs.mk_bvor(rhs),
                                Binary::Bvlshr => lhs.mk_bvlshr(rhs),
                                Binary::Eq => lhs.mk_eq(rhs),
                                Binary::Neq => lhs.mk_eq(rhs).mk_not(),
                                Binary::Bvult => lhs.mk_bvult(rhs),
                                Binary::Bvule => lhs.mk_bvule(rhs),
                                Binary::Bvugt => lhs.mk_bvugt(rhs),
                                Binary::Bvuge => lhs.mk_bvuge(rhs),
                                Binary::Bvslt => lhs.mk_bvslt(rhs),
                                Binary::Bvsle => lhs.mk_bvsle(rhs),
                                Binary::Bvsgt => lhs.mk_bvsgt(rhs),
                                Binary::Bvsge => lhs.mk_bvsge(rhs),
                                Binary::And => lhs.mk_and(rhs),
                                Binary::Or => lhs.mk_or(rhs),
                            }
                        }
                        _ => unreachable!(),
                    },
                ),
            };
            cache.values.insert(node, value);
        }
        Ok(cache.values[&std::ptr::from_ref(self)].clone())
    }
}

// 每位代表一类输入。超过 128 个输入时碰撞只会多保留代入项。
pub(super) fn input_bit(index: usize) -> u128 {
    1 << (index % u128::BITS as usize)
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    fn with_choice_graph<T>(
        &self,
        prefix: &PathConditions<'_, B>,
        f: impl FnOnce(&mut Graph<'_, '_, 'ctx, B>) -> T,
    ) -> T {
        let mut state = ChoiceGraph::default();
        f(&mut Graph {
            solver: self,
            prefix,
            state: &mut state,
            width_bounds: false,
            loop_inputs: false,
            opaque_guards: false,
            scalar_proof_assertions: None,
        })
    }

    fn choice_depth_ok(prefix: &PathConditions<'_, B>, sym: Sym, opaque_guards: bool) -> bool {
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
            if let (true, Exp::Ite(_, yes, no)) = (opaque_guards, definition) {
                let Some(remaining) = remaining.checked_sub(1 + exp_stats(yes).0 + exp_stats(no).0) else {
                    return false;
                };
                pending.extend(yes.variables().into_iter().chain(no.variables()).map(|input| (input, remaining)));
                continue;
            }
            let Some(remaining) = remaining.checked_sub(exp_stats(definition).0) else { return false };
            pending.extend(definition.variables().into_iter().map(|input| (input, remaining)));
        }
        true
    }

    /// 只枚举有限控制量，联合输入之间未证明的相关性留给各片的守卫验证。
    pub(super) fn loop_choice_upper(&self, prefix: &PathConditions<'_, B>, sym: Sym) -> Bound {
        // 深守卫也可以只作布尔选择，两个值臂都必须覆盖。候选的原始等式守卫照常认证。
        let opaque_guards = !Self::choice_depth_ok(prefix, sym, false);
        if opaque_guards && !Self::choice_depth_ok(prefix, sym, true) {
            return None;
        }
        let mut state = ChoiceGraph::default();
        let mut graph = Graph {
            solver: self,
            prefix,
            state: &mut state,
            width_bounds: true,
            loop_inputs: true,
            opaque_guards,
            scalar_proof_assertions: None,
        };
        graph.enumerate_upper(sym)
    }

    /// 若连忽略断言相关性所得的上界都满足消费者，便无需逐组证明可达性。
    pub(super) fn choice_values_within(
        &self,
        prefix: &PathConditions<'_, B>,
        sym: Sym,
        fits: impl Fn(&Formula) -> bool,
    ) -> bool {
        if !Self::choice_depth_ok(prefix, sym, false) {
            return false;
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
        self.definition_upper(prefix, sym, count, false)
    }

    /// 只反证不同于首选值的组合。单值上界的可行性仍由消费方认证。
    pub(super) fn combined_unique_scalar(
        &self,
        prefix: &PathConditions<'_, B>,
        sym: Sym,
        in_range: impl Fn(&Formula) -> bool,
    ) -> Option<FiniteDomain> {
        // 反证异值只证明取值。普通路径检查前缀可行性，延迟区域在出口剪除空域。
        // 关闭 SMT 时无法认证空域，缺少可行性证明仍沿用原值域判定。
        if !self.validates_candidates() && !self.knowledge.sat {
            return None;
        }
        self.with_choice_graph(prefix, |graph| {
            let root = graph.build(&Exp::Var(sym))?;
            let mut seen = HashMap::<_, (_, usize)>::new();
            let mut outputs: Vec<(_, usize)> = Vec::new();
            let mut combinations = Vec::new();
            graph.visit_upper(&root, |ast, value, stack| {
                let (_, output) = seen.entry(ast.z3_ast).or_insert_with(|| {
                    let output = outputs.len();
                    outputs.push((value, 0));
                    (ast, output)
                });
                outputs[*output].1 += 1;
                combinations.push(ScalarCombination { stack: stack.to_vec(), output: *output });
            })?;
            if stopping() {
                return None;
            }
            let mut candidates = outputs.into_iter().enumerate().filter(|(_, (value, _))| in_range(value)).peekable();
            let Some(first) = candidates.next() else { return Some(FiniteDomain::Known(Vec::new())) };
            let unique_upper = candidates.peek().is_none();
            let (selected, (value, _)) = std::iter::once(first)
                .chain(candidates)
                .max_by_key(|(index, (_, count))| (*count, std::cmp::Reverse(*index)))
                .unwrap();
            if !unique_upper {
                let projection = Projection::Scalar { combinations: &combinations, selected };
                if self.project_combinations(graph, &root, projection, |_, _| false) != Some(true) {
                    return None;
                }
            }
            (!stopping()).then_some(FiniteDomain::Bounded(vec![value]))
        })
    }

    /// 只依赖完整字段取值的容量证明；停止、中途求值失败和未遍历的组合均无结果。
    pub(crate) fn bit_length_candidates(&self, sym: Sym) -> Bound {
        let prefix = PathConditions::new(self)?;
        self.definition_upper(&prefix, sym, 0, true)
    }

    fn definition_upper(&self, prefix: &PathConditions<'_, B>, sym: Sym, count: usize, width_bounds: bool) -> Bound {
        let mut state = ChoiceGraph::default();
        let mut graph = Graph {
            solver: self,
            prefix,
            state: &mut state,
            width_bounds,
            loop_inputs: false,
            opaque_guards: false,
            scalar_proof_assertions: Some(count),
        };
        graph.enumerate_upper(sym)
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
            if expand_outer_operands {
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
        accept: impl FnMut(Ast<'ctx>, bool) -> bool,
    ) -> Option<bool> {
        #[cfg(test)]
        COMBINED_VALUES_CALLS.set(COMBINED_VALUES_CALLS.get() + 1);
        self.with_choice_graph(prefix, |graph| {
            let root = graph.build_for_projection(exp, skip_false)?;
            if graph.width_bounds {
                // 位宽补出的上界允许直接排除恒假的目标。只要还有候选，
                // 就保持原反证入口的未证成结果，避免为新候选回读整段历史。
                let excluded = graph.visit(&root, None, |mut value, _, _, _| value.structural_bool() == Some(false));
                return (!stopping()).then_some(excluded);
            }
            let projection = if skip_false { Projection::Predicate } else { Projection::Values };
            self.project_combinations(graph, &root, projection, accept)
        })
    }

    fn project_combinations(
        &self,
        graph: &Graph<'_, '_, 'ctx, B>,
        root: &Expression,
        projection: Projection<'_>,
        mut accept: impl FnMut(Ast<'ctx>, bool) -> bool,
    ) -> Option<bool> {
        let prefix = graph.prefix;
        let skip_false = !matches!(projection, Projection::Values);
        if stopping() || graph.state.inputs.is_empty() {
            return None;
        }
        let batch_refutation = skip_false && self.ctx.has_unbounded_rewriting();
        let batch_values = !skip_false && self.ctx.has_unbounded_rewriting();
        let ordinary = prefix.ordinary_assertion_count();
        let has_arm_guards = self.region_queries_deferred() && !self.transaction_conditions.is_empty();
        // 此入口仅以 Unsat 排除候选，局部前提仍有解时返回未证成。
        // 精确枚举继续使用完整前缀。保留原下标以复用同一断言的翻译缓存。
        let window = skip_false
            .then(|| {
                self.savepoints
                    .iter()
                    .rev()
                    .find_map(|point| point.refutation_start.map(|start| (point.token.id, start)))
            })
            .flatten();
        let (window, start) = window.unwrap_or_default();
        if skip_false && start > 0 && crate::executor::stats::loop_observations::enabled() {
            eprintln!(
                "{}",
                serde_json::json!({"kind":"loop_refutation_roots", "window":window, "start":start, "count":ordinary - start})
            );
        }
        // 准备被取消或跳过断言时，依赖索引可能已记录子项。
        // 断言根与守卫根须活过依赖索引及下方的 subgraphs，供二者借用原始节点。
        let mut assertion_roots = Vec::new();
        let mut facts = None;
        let mut dependencies: Option<(HashSet<usize>, rewrites::InputDependencies)> = None;
        let guard_projection = std::cell::OnceCell::new();
        let mut source_dependencies = None;
        let mut prepare = |index: usize, dependencies: &mut Option<_>, assertion_roots: &mut Vec<_>| {
            let guards = guard_projection.get_or_init(|| {
                prefix.translate_projection_guards(self, &mut prefix.index.projection.borrow_mut())?;
                // 化简普通断言的前件，整条消去时无需翻译断言本身。
                if has_arm_guards {
                    prefix.index.arm_facts.borrow_mut().update_guards(self, prefix);
                }
                Some(())
            });
            if guards.is_none() {
                return Ok(None);
            }
            let is_guard = index >= ordinary;
            #[cfg(test)]
            JOINT_ORDINARY_PREPARATIONS.set(JOINT_ORDINARY_PREPARATIONS.get() + usize::from(!is_guard));
            let exp = if is_guard {
                &self.transaction_conditions[index - ordinary]
            } else {
                prefix.ordinary_assertion(ordinary - 1 - index)
            };
            let reduced = if !is_guard && has_arm_guards {
                prefix.index.arm_facts.borrow_mut().guarded_assertion(exp, prefix)
            } else {
                Cow::Borrowed(exp)
            };
            if matches!(reduced.as_ref(), Exp::Bool(true)) {
                return Ok(None);
            }
            let ast = if matches!(reduced, Cow::Borrowed(_)) {
                let mut cache = prefix.index.projection.borrow_mut();
                if is_guard {
                    prefix.index.asts.get(cache.guards[index - ordinary].expect("联合投影必须已翻译全部守卫"))
                } else {
                    prefix.projection_assertion(self, &mut cache, index, exp)
                }
            } else {
                self.translate_exp(reduced.as_ref())
            };
            let ast_index = assertion_roots.len();
            assertion_roots.push(ast);
            let ast = &assertion_roots[ast_index];
            let (reachable, dependencies) = dependencies.get_or_insert_with(|| {
                let (reachable, required) = root.input_sets(batch_refutation);
                let dependencies = rewrites::InputDependencies::with_required(
                    reachable.iter().map(|&i| (i, graph.state.inputs[i].anchor.z3_ast, required.contains(&i))),
                    rewrites::RootLifetime::OutlivesCache,
                );
                (reachable, dependencies)
            });
            let Some(mask) = dependencies.mask(ast.z3_ast, ast.ctx.z3_ctx) else { return Ok(None) };
            let mut inputs = Vec::new();
            append_direct_inputs(reduced.as_ref(), &mut inputs);
            // 原生化简可能消去了输入，原始定义的依赖也参与判定。
            let mut depends = mask != 0;
            if !depends && !inputs.is_empty() {
                let Some(affected) = source_dependencies.get_or_insert_with(|| {
                    prefix.affected_definitions(reachable.iter().filter_map(|&i| graph.state.inputs[i].symbol))
                }) else {
                    return Ok(None);
                };
                depends = inputs.iter().any(|sym| affected.contains(sym));
            }
            if !batch_refutation && !depends {
                match prefix.index.rewrites.for_assertion(is_guard).simplified(ast.clone()).0 {
                    Some(true) => return Ok(None),
                    Some(false) => return Err(()),
                    None => (),
                }
            }
            Ok(Some((reduced, inputs, ast_index, mask, depends)))
        };
        let guard_count = self.transaction_conditions.len();
        let prioritize_guards = guard_count != 0 && self.ctx.has_unbounded_rewriting();
        let mut negative_atoms = Vec::new();
        let mut literals = HashMap::new();
        if !batch_refutation {
            let prepared = facts.insert(Vec::new());
            let ordinary_indices = 0..ordinary - start;
            let guard_indices = ordinary..ordinary + guard_count;
            // 普通断言只有在不需要先检查活动守卫时才可提前准备。
            let defer_ordinary = batch_values && prioritize_guards;
            let upfront_ordinary = if defer_ordinary { 0..0 } else { ordinary_indices.clone() };
            for index in upfront_ordinary.chain(guard_indices) {
                let entry = prepare(index, &mut dependencies, &mut assertion_roots);
                if stopping() {
                    return None;
                }
                match entry {
                    Ok(Some(_)) => prepared.push((index, std::cell::OnceCell::from(entry))),
                    Ok(None) => (),
                    Err(()) => return Some(true),
                }
            }
            if defer_ordinary {
                prepared.extend(ordinary_indices.map(|index| (index, std::cell::OnceCell::new())));
            }
        }
        if !batch_refutation {
            for sym in prefix.bool_symbols() {
                let atom = self.constant_binding(sym).unwrap().ast();
                let negative = atom.mk_not();
                literals.insert(atom.z3_ast, (sym, true));
                literals.insert(negative.z3_ast, (sym, false));
                negative_atoms.push(negative);
            }
        }
        // 同一组已赋值符号的依赖只取决于原定义，与具体值无关。只在当前证明内
        // 复用最近一组符号的判定，定义版本或活动前缀变化后会重新初始化。
        let mut last_inputs = Vec::new();
        let mut candidate_dependencies = None;
        let mut subgraphs = rewrites::SubgraphRewrites::new(self.ctx);
        let mut globally_excluded = false;
        let mut check = |value, stack: &[(usize, usize)], assignments: &[Option<Ast<'ctx>>]| {
            #[cfg(test)]
            JOINT_CANDIDATE_VISITS.set(JOINT_CANDIDATE_VISITS.get() + 1);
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
                anchors.push(input.anchor.z3_ast);
                values.push(assigned.z3_ast);
                if input.free {
                    free_replacements.push((input.anchor.z3_ast, assigned.z3_ast));
                } else {
                    bindings.push(input.anchor.get(self.ctx).mk_eq(assigned));
                }
            }
            let indices: Vec<_> = stack.iter().map(|&(index, _)| index).collect();
            let replacements: Vec<_> = anchors.iter().copied().zip(values.iter().copied()).collect();
            let mut local_replacements = HashMap::new();
            let rewrites = prefix.index.rewrites.for_assertion(true);
            // 绑定根每轮释放，共享改写表须持有入表的原始节点。
            let mut binding_dependencies =
                rewrites::InputDependencies::new(free_replacements.iter().map(|&(from, _)| from).enumerate());
            // 派生输入必须满足其定义。先用同组自由输入检查绑定，矛盾组无需访问路径断言。
            // 幸存组仍按原顺序合取残余，绑定的化简结果已在重写表内。
            if !free_replacements.is_empty() && !bindings.is_empty() {
                let rejected = if batch_values {
                    let originals: Vec<_> = bindings.iter().collect();
                    let Some(narrowed) = rewrites.narrow_batch(
                        &free_replacements,
                        &originals,
                        &mut binding_dependencies,
                        &mut subgraphs,
                    ) else {
                        return false;
                    };
                    let mut facts: Vec<_> = narrowed.into_iter().map(|(_, truth, fact)| (truth, fact)).collect();
                    if facts.iter().any(|(truth, _)| *truth == Some(false)) {
                        return true;
                    }
                    if rewrites.after_narrow_batch(&mut facts).is_none() {
                        return false;
                    }
                    facts.iter().any(|(truth, _)| *truth == Some(false))
                } else {
                    bindings.iter().any(|binding| {
                        let Some((_, truth, fact)) =
                            rewrites.narrow(&free_replacements, binding, &mut binding_dependencies, &mut subgraphs)
                        else {
                            return false;
                        };
                        rewrites.after_narrow(truth, fact).0 == Some(false)
                    })
                };
                if rejected {
                    return true;
                }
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
            // 有候选需要反证时才准备断言槽，先访问活动守卫。
            let facts = facts.get_or_insert_with(|| {
                (ordinary..ordinary + guard_count)
                    .chain(0..ordinary - start)
                    .map(|index| (index, std::cell::OnceCell::new()))
                    .collect()
            });
            let replacement_pairs = |mask| {
                indices
                    .iter()
                    .zip(&replacements)
                    .filter(|(index, _)| mask & input_bit(**index) != 0)
                    .map(|(_, pair)| *pair)
                    .collect::<Vec<_>>()
            };
            let mut add_residual = |fact, is_guard, early_guard| {
                if early_guard {
                    let mut guard = Ast::clone(&fact);
                    // 单项区间判定也可能返回假，但原合取不逐项使用区间判定。
                    if guard.structural_bool() == Some(false) && guard.get_bool_value() == Some(false) {
                        return false;
                    }
                }
                if is_guard && (batch_refutation || prioritize_guards) {
                    guard_and_binding_residuals.push(fact);
                } else {
                    residual = residual.mk_and(&fact);
                }
                true
            };
            let guard_end = if batch_values { facts.partition_point(|(index, _)| *index >= ordinary) } else { 0 };
            let mut start = 0;
            let mut staged = Vec::new();
            'stages: while possible && start < facts.len() + bindings.len() {
                // 整个守卫阶段通过后，才准备普通断言。保持同一阶段内原有的断言顺序，
                // 仅将实际代入项相同的根交给同一个收窄调用。
                let batched = batch_values && start < facts.len();
                let end = if !batched {
                    start + 1
                } else if start < guard_end {
                    guard_end
                } else {
                    facts.len()
                };
                let is_guard = facts.get(start).is_none_or(|(index, _)| *index >= ordinary);
                let early_guard = batch_refutation && is_guard && start < facts.len();
                let rewrites = prefix.index.rewrites.for_assertion(is_guard);
                let mut slots = Vec::new();
                if batched {
                    slots.resize_with(end - start, || None);
                    let mut group_by_mask = HashMap::new();
                    let mut groups = Vec::new();
                    for (offset, (index, entry)) in facts[start..end].iter().enumerate() {
                        match entry.get_or_init(|| prepare(*index, &mut dependencies, &mut assertion_roots)) {
                            Ok(Some((_, _, ast_index, mask, _))) => {
                                let group = *group_by_mask.entry(*mask).or_insert_with(|| {
                                    groups.push((*mask, Vec::new()));
                                    groups.len() - 1
                                });
                                groups[group].1.push((offset, *ast_index));
                            }
                            Ok(None) if stopping() => return false,
                            Ok(None) => (),
                            Err(()) => {
                                // 守卫通过后才检查普通断言。独立矛盾一旦发现即可终止整次遍历。
                                globally_excluded = true;
                                return false;
                            }
                        }
                    }
                    for (mask, group) in groups {
                        let relevant = local_replacements.entry(mask).or_insert_with(|| replacement_pairs(mask));
                        let originals: Vec<_> =
                            group.iter().map(|(_, ast_index)| &assertion_roots[*ast_index]).collect();
                        let inputs = &mut dependencies.as_mut().expect("已准备的断言必须已有依赖掩码").1;
                        let Some(narrowed) = rewrites.narrow_batch(relevant, &originals, inputs, &mut subgraphs) else {
                            return false;
                        };
                        for ((offset, _), fact) in group.into_iter().zip(narrowed) {
                            slots[offset] = Some(fact);
                        }
                    }
                    // 按断言顺序检查首次收窄的确定结果，再代入源表达式。
                    let mut phase_literals = HashMap::new();
                    for (_, truth, fact) in slots.iter().flatten() {
                        let rejected = match truth {
                            Some(value) => !value,
                            None => literals.get(&fact.z3_ast).is_some_and(|&(sym, positive)| {
                                assignments_by_literal.get(&sym).is_some_and(|&prev| prev != positive)
                                    || phase_literals.insert(sym, positive).is_some_and(|prev| prev != positive)
                            }),
                        };
                        if rejected {
                            possible = false;
                            break 'stages;
                        }
                    }
                }
                for pos in start..end {
                    let (source, original) = if let Some((index, entry)) = facts.get(pos) {
                        let Some((exp, inputs, ast_index, mask, depends)) = entry
                            .get_or_init(|| prepare(*index, &mut dependencies, &mut assertion_roots))
                            .as_ref()
                            .expect("已检查的阶段不能包含独立矛盾")
                        else {
                            if stopping() {
                                return false;
                            }
                            continue;
                        };
                        (Some((exp.as_ref(), inputs.as_slice(), *mask, *depends)), &assertion_roots[*ast_index])
                    } else {
                        (None, &bindings[pos - facts.len()])
                    };
                    #[cfg(test)]
                    JOINT_ORDINARY_VISITS.set(JOINT_ORDINARY_VISITS.get() + usize::from(!is_guard));
                    let narrowed = if batched {
                        slots[pos - start].take()
                    } else {
                        let relevant = if let Some((_, _, mask, _)) = source {
                            local_replacements.entry(mask).or_insert_with(|| replacement_pairs(mask)).as_slice()
                        } else {
                            &free_replacements
                        };
                        let inputs = if source.is_some() {
                            &mut dependencies.as_mut().expect("已准备的断言必须已有依赖掩码").1
                        } else {
                            &mut binding_dependencies
                        };
                        if batch_refutation {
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
                        }
                    };
                    let Some((unchanged, mut truth, mut fact)) = narrowed else { return false };
                    reuse_witness &= unchanged;
                    if let Some((source, inputs, _, true)) = source
                        .filter(|(_, inputs, _, _)| truth.is_none() && !last_inputs.is_empty() && !inputs.is_empty())
                    {
                        let Some(affected) = candidate_dependencies
                            .get_or_insert_with(|| prefix.affected_definitions(last_inputs.iter().copied()))
                        else {
                            return false;
                        };
                        if is_guard || inputs.iter().any(|sym| affected.contains(sym)) {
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
                                            Some(affected),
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
                                let shared_deps = &dependencies.as_ref().expect("已准备的断言必须已有依赖索引").1;
                                let Some(mut other) = self.translate_exp(&substituted).substitute_many_with_shared(
                                    &anchors,
                                    &values,
                                    &replacements,
                                    shared_deps,
                                    &subgraphs,
                                ) else {
                                    return false;
                                };
                                if batch_refutation {
                                    // 原始定义上的代入与原生 AST 上的代入都是当前候选的前提。
                                    if !add_residual(other, is_guard, early_guard) {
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
                        if batched || batch_refutation { (truth, fact) } else { rewrites.after_narrow(truth, fact) };
                    if truth == Some(false) {
                        possible = false;
                        break 'stages;
                    }
                    staged.push((truth, fact));
                }
                if batched && rewrites.after_narrow_batch(&mut staged).is_none() {
                    return false;
                }
                for (truth, fact) in staged.drain(..) {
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
                            if !add_residual(fact, is_guard, early_guard) {
                                return true;
                            }
                        }
                    }
                }
                start = end;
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
                return accept(value, exact);
            }
            true
        };
        let completed = match projection {
            Projection::Values => {
                graph.visit(root, None, |value, stack, assignments, _| check(value, stack, assignments))
            }
            Projection::Predicate => graph.visit(root, None, |value, stack, assignments, _| {
                // 此组合已无法满足目标，路径约束只会继续缩小可行域。
                value.get_bool_value().or_else(|| value.clone().structural_bool()) == Some(false)
                    || check(value, stack, assignments)
            }),
            Projection::Scalar { combinations, selected } => {
                let mut assignments = vec![None; graph.state.inputs.len()];
                let satisfied = Ast::mk_bool(self.ctx, true);
                combinations.iter().all(|combination| {
                    if stopping() {
                        return false;
                    }
                    // 输出编号对应第一遍求出的常量。同值组合无需再求值或投影断言。
                    if combination.output == selected {
                        return true;
                    }
                    for &(input, next) in &combination.stack {
                        assignments[input] = Some(self.translate_exp(&graph.state.inputs[input].choices[next - 1]));
                    }
                    check(satisfied.clone(), &combination.stack, &assignments)
                })
            }
        };
        if stopping() {
            return None;
        }
        Some(completed || globally_excluded)
    }
}

#[cfg(test)]
#[path = "arithmetic_reference.rs"]
mod reference;

#[cfg(test)]
#[test]
fn deep_choice_graph_preserves_operators_and_selected_arms() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let solver = Solver::<crate::bitvector::b64::B64>::new(&ctx);
    let prefix = PathConditions::new(&solver).unwrap();
    for ite in [false, true] {
        let mut exp = Exp::Bool(true);
        for _ in 0..10_001 {
            exp = if ite {
                Exp::Ite(Box::new(Exp::Bool(false)), Box::new(Exp::Bool(false)), Box::new(exp))
            } else {
                Exp::Or(Box::new(exp), Box::new(Exp::Bool(false)))
            };
        }
        solver.with_choice_graph(&prefix, |graph| {
            let root = graph.build(&exp).unwrap();
            let mut visited = 0;
            assert!(graph.visit(&root, None, |mut value, _, _, _| {
                assert_eq!(value.structural_bool(), Some(true));
                visited += 1;
                true
            }));
            assert_eq!(visited, 1);
        });
    }
}
