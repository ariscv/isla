//! 对原始定义建立共享表达式图。沿一组输入赋值遍历，只展开当前 ITE 值臂。
use super::*;
use std::borrow::Cow;
use std::num::NonZeroUsize;
use std::rc::Rc;

type Formula = Exp<Sym>;

// 限制可选的上界证明及新增位运算子图的组合数。
const SCALAR_PROOF_BUDGET: usize = 512;
// 八个宽度与 64 位输入的 65 个尾零数可在同一个循环入口相遇。
const LOOP_PROOF_BUDGET: usize = 2 * SCALAR_PROOF_BUDGET;
const SCALAR_PROOF_DEPTH: usize = 128;

#[cfg(test)]
thread_local! {
    pub(super) static JOINT_INITIAL_BUDGET: Cell<Option<usize>> = const { Cell::new(None) };
    pub(super) static JOINT_RESIDUALS: RefCell<Option<Vec<String>>> = const { RefCell::new(None) };
    pub(super) static JOINT_SOURCE_REBUILDS: Cell<usize> = const { Cell::new(0) };
    pub(super) static JOINT_ORDINARY_VISITS: Cell<usize> = const { Cell::new(0) };
    pub(super) static JOINT_ORDINARY_PREPARATIONS: Cell<usize> = const { Cell::new(0) };
    pub(super) static JOINT_CANDIDATE_VISITS: Cell<usize> = const { Cell::new(0) };
    pub(super) static JOINT_SOURCE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static COMBINED_VALUES_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static GUARD_DECLARATION_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static EVALUATION_COUNTS: RefCell<Option<Vec<usize>>> = const { RefCell::new(None) };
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

type Node = Rc<Expression>;

struct Expression {
    index: usize,
    kind: Kind,
}

impl Drop for Expression {
    fn drop(&mut self) {
        if matches!(self.kind, Kind::Input(_) | Kind::Constant(_)) {
            return;
        }
        let mut pending = Vec::new();
        let mut kind = std::mem::replace(&mut self.kind, Kind::Input(0));
        loop {
            match kind {
                Kind::Input(_) | Kind::Constant(_) => (),
                Kind::Unary(_, value) => pending.push(value),
                Kind::Binary(_, left, right) => pending.extend([left, right]),
                Kind::Select(guard, yes, no) => pending.extend([guard, yes, no]),
            }
            let Some(mut owned) = std::iter::from_fn(|| pending.pop()).find_map(Rc::into_inner) else { break };
            kind = std::mem::replace(&mut owned.kind, Kind::Input(0));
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
    node_count: usize,
}

impl ChoiceGraph {
    fn node(&mut self, kind: Kind) -> Node {
        let index = self.node_count;
        self.node_count += 1;
        Rc::new(Expression { index, kind })
    }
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

type Excluded = HashSet<Vec<(usize, usize)>>;

enum Projection<'a, 'ctx> {
    Values(&'a mut dyn FnMut(Ast<'ctx>, bool) -> bool, &'a Excluded),
    Predicate,
    Scalar { combinations: &'a [ScalarCombination], selected: &'a mut usize, excluded: &'a mut Excluded },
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
        Some(self.state.node(Kind::Input(index)))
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
        Some(self.state.node(Kind::Input(index)))
    }

    fn guard_input(&mut self, guard: &Formula) -> Node {
        use Exp::*;
        let mut anchor = self.solver.translate_exp(guard);
        if let Some(value) = anchor.structural_bool() {
            return self.state.node(Kind::Constant(ChoiceAst::keep(Ast::mk_bool(self.solver.ctx, value))));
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
        self.state.node(Kind::Input(index))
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
                        Some(self.state.node(Kind::Constant(ChoiceAst::keep(self.solver.translate_exp(exp)))))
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
                Step::Unary(op) => result.map(|v| self.state.node(Kind::Unary(op, v))),
                Step::Extract(exp, hi, lo, anonymous) => match result {
                    Some(v) => Some(self.state.node(Kind::Unary(Unary::Extract(hi, lo), v))),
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
                    let node = self.state.node(Kind::Binary(op, left, right));
                    if small {
                        node.reachable_inputs().into_iter().try_fold(1usize, |count, i| {
                            let count = count.checked_mul(self.state.inputs[i].choices.len())?;
                            (count <= SCALAR_PROOF_BUDGET).then_some(count)
                        })?;
                    }
                    Some(node)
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
                    Some(self.state.node(Kind::Select(guard, yes, no)))
                }
            };
        }
        result
    }
    // 两种投影共用同一棵按需展开的选择树。返回 false 表示调用方已提前结束遍历。
    fn visit<'node>(
        &self,
        root: &'node Expression,
        compared: Option<&'node Expression>,
        mut accept: impl FnMut(Ast<'ctx>, &[(usize, usize)], &[Option<Ast<'ctx>>], &Evaluation<'node, 'ctx>) -> bool,
    ) -> bool {
        let mut assignments = vec![None; self.state.inputs.len()];
        let mut stack: Vec<(usize, usize)> = Vec::new();
        let mut checkpoints: Vec<EvaluationCheckpoint> = Vec::new();
        let mut evaluated = Evaluation::new(self.state.node_count, root, compared);
        loop {
            if stopping() {
                return false;
            }
            let frozen = checkpoints.last().map_or(0, |point| point.pending_len);
            match evaluated.resume(self.solver.ctx, &assignments, frozen) {
                Err(EvaluationPending::Input(index)) => {
                    stack.push((index, 0));
                    checkpoints.push(evaluated.checkpoint());
                }
                Err(EvaluationPending::Stopped) => return false,
                Ok(()) => {
                    let value = evaluated.get(root).unwrap().clone();
                    if !accept(value, &stack, &assignments, &evaluated) {
                        return false;
                    }
                }
            }
            while let Some((index, next)) = stack.last_mut() {
                if let Some(choice) = self.state.inputs[*index].choices.get(*next) {
                    evaluated.restore(checkpoints.last().unwrap());
                    assignments[*index] = Some(self.solver.translate_exp(choice));
                    *next += 1;
                    break;
                }
                assignments[*index] = None;
                stack.pop();
                checkpoints.pop().unwrap();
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
            .filter_map(|(&sym, node)| Some((sym, node.as_deref()?)))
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
                let mut ast = evaluated.get(expr).unwrap().clone();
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
            let (symbols, roots): (Vec<_>, Vec<_>) =
                predicates.iter().filter_map(|(sym, node)| evaluated.get(node).map(|value| (*sym, value))).unzip();
            let Some(truths) = batch::assigned_bools(&roots) else {
                return false;
            };
            for (sym, truth) in symbols.into_iter().zip(truths) {
                projected.insert(sym, Some(Exp::Bool(truth)));
            }
            for (sym, node) in &scalars {
                if let std::collections::hash_map::Entry::Vacant(entry) = projected.entry(*sym) {
                    let literal = evaluated
                        .get(node)
                        .filter(|value| value.bv_width().is_some())
                        .and_then(|value| value.clone().finite_bits());
                    if let Some(literal) = literal {
                        entry.insert(Some(literal));
                    }
                }
            }
            let contradicted = self.solver.projected_guards_exclude(self.prefix, &mut projected, None);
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
            match &node.kind {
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
}

#[derive(Clone, Copy)]
enum EvaluationStep<'node> {
    Visit(&'node Expression),
    Select(&'node Expression),
    Selected(&'node Expression, &'node Expression),
    Apply(&'node Expression),
}

struct EvaluationCheckpoint {
    pending_len: usize,
    head: Option<NonZeroUsize>,
    trail_len: usize,
}

struct Evaluation<'node, 'ctx> {
    values: Vec<Option<Ast<'ctx>>>,
    trail: Vec<usize>,
    pending: Vec<(EvaluationStep<'node>, Option<NonZeroUsize>)>,
    head: Option<NonZeroUsize>,
}

impl<'node, 'ctx> Evaluation<'node, 'ctx> {
    fn new(node_count: usize, root: &'node Expression, compared: Option<&'node Expression>) -> Self {
        let mut evaluated = Self { values: vec![None; node_count], trail: Vec::new(), pending: Vec::new(), head: None };
        if let Some(compared) = compared {
            evaluated.push(EvaluationStep::Visit(compared));
        }
        evaluated.push(EvaluationStep::Visit(root));
        evaluated
    }

    fn get(&self, node: &Expression) -> Option<&Ast<'ctx>> {
        self.values[node.index].as_ref()
    }

    fn push(&mut self, step: EvaluationStep<'node>) {
        self.pending.push((step, self.head));
        self.head = Some(NonZeroUsize::new(self.pending.len()).unwrap());
    }

    fn checkpoint(&self) -> EvaluationCheckpoint {
        EvaluationCheckpoint { pending_len: self.pending.len(), head: self.head, trail_len: self.trail.len() }
    }

    fn restore(&mut self, point: &EvaluationCheckpoint) {
        self.pending.truncate(point.pending_len);
        self.head = point.head;
        for index in self.trail.drain(point.trail_len..).rev() {
            self.values[index] = None;
        }
    }

    // 续行栈借助下标共享栈尾。输入帧保存的前缀只读，其后的栈项可立即弹出并复用。
    fn resume(
        &mut self,
        ctx: &'ctx Context,
        assignments: &[Option<Ast<'ctx>>],
        frozen_steps: usize,
    ) -> Result<(), EvaluationPending> {
        use EvaluationStep::*;
        while let Some(head) = self.head {
            let index = head.get() - 1;
            let (step, tail) = self.pending[index];
            self.head = tail;
            if index >= frozen_steps {
                debug_assert_eq!(self.pending.len(), head.get());
                self.pending.pop();
            }
            let (node, value) = match step {
                Visit(node) => {
                    if self.get(node).is_some() {
                        continue;
                    }
                    match &node.kind {
                        Kind::Constant(v) => (node, v.get(ctx)),
                        Kind::Input(i) => {
                            let Some(value) = assignments[*i].clone() else {
                                self.push(step);
                                return Err(EvaluationPending::Input(*i));
                            };
                            (node, value)
                        }
                        Kind::Select(guard, _, _) => {
                            self.push(Select(node));
                            self.push(Visit(guard));
                            continue;
                        }
                        Kind::Unary(_, v) => {
                            self.push(Apply(node));
                            self.push(Visit(v));
                            continue;
                        }
                        Kind::Binary(_, a, b) => {
                            self.push(Apply(node));
                            self.push(Visit(b));
                            self.push(Visit(a));
                            continue;
                        }
                    }
                }
                Select(node) => {
                    let Kind::Select(guard, yes, no) = &node.kind else { unreachable!() };
                    let mut guard = self.get(guard).unwrap().clone();
                    let chosen = if required_constant(guard.structural_bool(), "有限域守卫必须为常量")
                        .ok_or(EvaluationPending::Stopped)?
                    {
                        yes
                    } else {
                        no
                    };
                    self.push(Selected(node, chosen));
                    self.push(Visit(chosen));
                    continue;
                }
                Selected(node, chosen) => (node, self.get(chosen).unwrap().clone()),
                Apply(node) => (
                    node,
                    match &node.kind {
                        Kind::Unary(op, v) => {
                            let value = self.get(v).unwrap();
                            match op {
                                Unary::ZeroExtend(width) => value.zero_extend(*width),
                                Unary::SignExtend(width) => value.sign_extend(*width),
                                Unary::Extract(hi, lo) => value.extract(*hi, *lo),
                                Unary::Not => value.mk_not(),
                                Unary::Bvneg => value.mk_bvneg(),
                            }
                        }
                        Kind::Binary(op, a, b) => {
                            let lhs = self.get(a).unwrap();
                            let rhs = self.get(b).unwrap();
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
            #[cfg(test)]
            EVALUATION_COUNTS.with_borrow_mut(|counts| {
                if let Some(counts) = counts {
                    counts[node.index] += 1;
                }
            });
            debug_assert!(self.values[node.index].is_none());
            self.values[node.index] = Some(value);
            self.trail.push(node.index);
        }
        Ok(())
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

    /// 反证与随后的完整枚举使用同一张选择图。同一组输入若已与局部前提矛盾，
    /// 加上其余前提也无解。未被排除的组合仍须按原顺序完整验证。
    pub(super) fn combined_finite_domain(
        &self,
        prefix: &PathConditions<'_, B>,
        sym: Sym,
        unique_range: Option<&RangeInclusive<i128>>,
    ) -> (FiniteDomain, bool) {
        self.with_choice_graph(prefix, |graph| {
            let Some(root) = graph.build(&Exp::Var(sym)) else { return (FiniteDomain::Unknown, false) };
            let mut excluded = Excluded::new();
            if let Some(range) = unique_range {
                if let Some(domain) = self.refute_scalar_alternatives(graph, &root, &mut excluded, |v| {
                    scalar::signed(v).is_none_or(|v| range.contains(&v))
                }) {
                    return (domain, true);
                }
            }
            #[cfg(test)]
            COMBINED_VALUES_CALLS.set(COMBINED_VALUES_CALLS.get() + 1);
            let mut exact = true;
            let mut values = Vec::new();
            let mut seen = HashMap::new();
            let mut accept = |mut value: Ast<'ctx>, certified| {
                exact &= certified;
                let Some(constant) = required_constant(value.finite_bits(), "有限域表达式必须为位向量常量")
                else {
                    return false;
                };
                if seen.insert(value.z3_ast, value).is_none() {
                    values.push(constant);
                }
                true
            };
            let projection = Projection::Values(&mut accept, &excluded);
            let domain = if self.project_combinations(graph, &root, projection) != Some(true) {
                FiniteDomain::Unknown
            } else if exact {
                FiniteDomain::Known(values)
            } else {
                FiniteDomain::Bounded(values)
            };
            (domain, false)
        })
    }

    #[cfg(test)]
    pub(super) fn combined_unique_scalar(
        &self,
        prefix: &PathConditions<'_, B>,
        sym: Sym,
        in_range: impl Fn(&Formula) -> bool,
    ) -> Option<FiniteDomain> {
        self.with_choice_graph(prefix, |graph| {
            let root = graph.build(&Exp::Var(sym))?;
            self.refute_scalar_alternatives(graph, &root, &mut Excluded::new(), in_range)
        })
    }

    /// 优先反证不同于首选值的组合。单值上界的可行性仍由消费方认证。
    fn refute_scalar_alternatives(
        &self,
        graph: &Graph<'_, '_, 'ctx, B>,
        root: &Expression,
        excluded: &mut Excluded,
        in_range: impl Fn(&Formula) -> bool,
    ) -> Option<FiniteDomain> {
        // 关闭 SMT 时无法认证空域，缺少可行性证明仍沿用原值域判定。
        if !self.validates_candidates() && !self.knowledge.sat {
            return None;
        }
        let mut seen = HashMap::<_, (_, usize)>::new();
        let mut outputs: Vec<(_, usize)> = Vec::new();
        let mut combinations = Vec::new();
        graph.visit_upper(root, |ast, value, stack| {
            if !in_range(&value) {
                return;
            }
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
        let Some((mut selected, _)) =
            outputs.iter().enumerate().max_by_key(|(index, (_, count))| (*count, std::cmp::Reverse(*index)))
        else {
            return Some(FiniteDomain::Known(Vec::new()));
        };
        if outputs.len() > 1 {
            let projection = Projection::Scalar { combinations: &combinations, selected: &mut selected, excluded };
            if self.project_combinations(graph, root, projection) != Some(true) {
                return None;
            }
        }
        (!stopping()).then(|| FiniteDomain::Bounded(vec![outputs.swap_remove(selected).0]))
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
        mut accept: impl FnMut(Ast<'ctx>, bool) -> bool,
    ) -> Option<()> {
        self.visit_combined_values(prefix, exp, Projection::Values(&mut accept, &Excluded::new())).map(|_| ())
    }

    pub(in crate::smt) fn finite_domain_predicate_impossible(&self, exp: &Formula) -> bool {
        let _reset = super::BoolDeadlineGuard::enter();
        if super::stopping() {
            return false;
        }
        let Some(prefix) = PathConditions::new(self) else { return false };
        self.visit_combined_values(&prefix, exp, Projection::Predicate) == Some(true)
    }

    fn visit_combined_values(
        &self,
        prefix: &PathConditions<'_, B>,
        exp: &Formula,
        projection: Projection<'_, 'ctx>,
    ) -> Option<bool> {
        #[cfg(test)]
        COMBINED_VALUES_CALLS.set(COMBINED_VALUES_CALLS.get() + 1);
        self.with_choice_graph(prefix, |graph| {
            let root = graph.build_for_projection(exp, matches!(projection, Projection::Predicate))?;
            if graph.width_bounds {
                // 位宽补出的上界允许直接排除恒假的目标。只要还有候选，
                // 就保持原反证入口的未证成结果，避免为新候选回读整段历史。
                let excluded = graph.visit(&root, None, |mut value, _, _, _| value.structural_bool() == Some(false));
                return (!stopping()).then_some(excluded);
            }
            self.project_combinations(graph, &root, projection)
        })
    }

    fn project_combinations(
        &self,
        graph: &Graph<'_, '_, 'ctx, B>,
        root: &Expression,
        projection: Projection<'_, 'ctx>,
    ) -> Option<bool> {
        let prefix = graph.prefix;
        let skip_false = !matches!(projection, Projection::Values(..));
        if stopping() || graph.state.inputs.is_empty() {
            return None;
        }
        let batch_refutation = skip_false && self.ctx.has_unbounded_rewriting();
        let predicate_refutation = batch_refutation && matches!(projection, Projection::Predicate);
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
        #[cfg(test)]
        if let Some(budget) = JOINT_INITIAL_BUDGET.take() {
            subgraphs.set_remaining_budget(budget);
        }
        let mut globally_excluded = false;
        let mut saved_assignment = false;
        let mut check = |stack: &[(usize, usize)], assignments: &[Option<Ast<'ctx>>], survivor: &mut Option<bool>| {
            #[cfg(test)]
            JOINT_CANDIDATE_VISITS.set(JOINT_CANDIDATE_VISITS.get() + 1);
            // 三种投影都在候选内共享重建结果。上一组已填满时，在新绑定建立前释放旧表。
            subgraphs.begin_candidate(stack.len());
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
                                    // 谓词反证已保留原生代入式，源定义只补充本组赋值能直接求出的常量。
                                    // 在同一候选内共享未知残余，避免逐层翻译并反复化简整棵符号子图。
                                    // 残余不能排除候选时仍交由出口认证。精确枚举保留逐层投影。
                                    None if predicate_refutation => {
                                        let (value, definitions) = ground::eval_candidate(
                                            ground::CandidateNode::Symbol(sym),
                                            |input| projected.get(&input),
                                            |input| {
                                                let definition = prefix.definition(input)?;
                                                (affected.contains(&input)
                                                    || matches!(
                                                        definition,
                                                        Exp::Bool(_) | Exp::Bits(_) | Exp::Bits64(_)
                                                    ))
                                                .then_some(definition)
                                            },
                                        );
                                        projected.extend(definitions);
                                        value.is_some()
                                    }
                                    None => self
                                        .project_finite_definition_with_dependencies(
                                            sym,
                                            prefix,
                                            &mut projected,
                                            Some(affected),
                                        )
                                        .is_some(),
                                };
                                if stopping() {
                                    return false;
                                }
                            }
                            if changed {
                                #[cfg(test)]
                                JOINT_SOURCE_REBUILDS.set(JOINT_SOURCE_REBUILDS.get() + 1);
                                let substituted = source
                                    .map_var(&mut |sym| {
                                        Ok::<_, std::convert::Infallible>(
                                            projected
                                                .get(sym)
                                                .and_then(Option::as_ref)
                                                .cloned()
                                                .unwrap_or(Exp::Var(*sym)),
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
            if !possible {
                return true;
            }
            // 反证只消费本组的真值。把整份临时合取写进上下文会同时保活所有代入项和化简结果。
            // 单条守卫仍复用原有缓存，完整枚举保持原有的残余检查。
            let truth = if batch_refutation {
                let Some(truth) = residual.structural_bool_uncached() else { return false };
                truth
            } else {
                residual.structural_bool()
            };
            if truth != Some(false) {
                *survivor = Some(exact || reuse_witness);
                // 只记本轮第一个未排除组合的输入常量，不缓存其可行性或原生节点。
                if !saved_assignment && !stopping() {
                    let mut previous = prefix.index.last_assignment.borrow_mut();
                    previous.clear();
                    for &(index, next) in stack {
                        let input = &graph.state.inputs[index];
                        if let Some(sym) = input.symbol.or(input.guard_symbol) {
                            previous.insert(sym, input.choices[next - 1].clone());
                        }
                    }
                    saved_assignment = true;
                }
            }
            true
        };
        let completed = match projection {
            Projection::Values(accept, excluded) => graph.visit(root, None, |value, stack, assignments, _| {
                if excluded.contains(stack) {
                    return true;
                }
                let mut survivor = None;
                check(stack, assignments, &mut survivor) && survivor.is_none_or(|exact| accept(value, exact))
            }),
            Projection::Predicate => {
                let mut refute = |mut value: Ast<'ctx>, stack: &[(usize, usize)], assignments: &[Option<Ast<'ctx>>]| {
                    // 此组合已无法满足目标，路径约束只会继续缩小可行域。
                    let mut survivor = None;
                    value.get_bool_value().or_else(|| value.structural_bool()) == Some(false)
                        || (check(stack, assignments, &mut survivor) && survivor.is_none())
                };
                // 只先试上次赋值能完整确定的一条路径。缺少活动输入时保持原序，
                // 避免将一整个未知子树排到其它选择之前。未访问的值臂无需提供输入。
                let mut tried = Vec::new();
                if !prefix.index.last_assignment.borrow().is_empty() {
                    let mut assignments = vec![None; graph.state.inputs.len()];
                    let mut evaluated = Evaluation::new(graph.state.node_count, root, None);
                    loop {
                        if stopping() {
                            return None;
                        }
                        match evaluated.resume(self.ctx, &assignments, 0) {
                            Err(EvaluationPending::Stopped) => return None,
                            Err(EvaluationPending::Input(index)) => {
                                let input = &graph.state.inputs[index];
                                let previous = prefix.index.last_assignment.borrow();
                                let choice =
                                    input.symbol.or(input.guard_symbol).and_then(|sym| previous.get(&sym)).and_then(
                                        |value| input.choices.iter().position(|candidate| candidate == value),
                                    );
                                let Some(choice) = choice else {
                                    tried.clear();
                                    break;
                                };
                                assignments[index] = Some(self.translate_exp(&input.choices[choice]));
                                tried.push((index, choice + 1));
                            }
                            Ok(()) => {
                                if !refute(evaluated.get(root).unwrap().clone(), &tried, &assignments) {
                                    return (!stopping()).then_some(false);
                                }
                                break;
                            }
                        }
                    }
                }
                graph.visit(root, None, |value, stack, assignments, _| {
                    (!tried.is_empty() && stack == tried) || refute(value, stack, assignments)
                })
            }
            Projection::Scalar { combinations, selected, excluded } => {
                let mut assignments = vec![None; graph.state.inputs.len()];
                // 先检查异值。若有一个异值未能排除，再回查首选值的全部组合。
                // 只有一个输出幸存时，才能省去该输出其余组合的验证。
                let preferred = *selected;
                let others = combinations.iter().filter(|c| c.output != preferred);
                let original = combinations.iter().filter(|c| c.output == preferred);
                others.chain(original).all(|combination| {
                    if stopping() {
                        return false;
                    }
                    // 输出编号对应第一遍求出的常量。同值组合无需再求值或投影断言。
                    if combination.output == *selected {
                        return true;
                    }
                    for &(input, next) in &combination.stack {
                        assignments[input] = Some(self.translate_exp(&graph.state.inputs[input].choices[next - 1]));
                    }
                    let mut survivor = None;
                    if !check(&combination.stack, &assignments, &mut survivor) {
                        return false;
                    }
                    if survivor.is_some() {
                        if *selected != preferred {
                            return false;
                        }
                        *selected = combination.output;
                    } else {
                        excluded.insert(combination.stack.clone());
                    }
                    true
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
fn visit_test_input(solver: &mut Solver<'_, crate::bitvector::b64::B64>, choices: &[u64]) -> Sym {
    let input = solver.declare_bitvector(8, SourceLoc::unknown());
    solver.assert(
        choices
            .iter()
            .map(|&value| Exp::Eq(Box::new(Exp::Var(input)), Box::new(bits64(value, 8))))
            .reduce(|left, right| Exp::Or(Box::new(left), Box::new(right)))
            .unwrap(),
    );
    input
}

#[cfg(test)]
#[test]
fn scalar_refutation_compares_projected_input_with_choice_arms() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let input = visit_test_input(&mut solver, &[1, 2]);
    let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let other = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let choose = |g, yes, no| Ite(Box::new(Var(g)), Box::new(yes), Box::new(no));
    solver.with_deferred_region_queries(|s| {
        for (last, expected) in [(4, Some(FiniteDomain::Bounded(vec![bits64(1, 8)]))), (2, None)] {
            let choice = choose(guard, bits64(1, 8), choose(other, bits64(3, 8), bits64(last, 8)));
            let arm = s.start_transaction_with_guard(Some(Eq(Box::new(choice), Box::new(Var(input)))));
            let prefix = PathConditions::new(s).unwrap();
            assert_eq!(s.combined_unique_scalar(&prefix, input, |_| true), expected);
            s.rollback_transaction(arm);
        }
    });
}

#[cfg(test)]
#[test]
fn choice_visit_reuses_shared_outer_values() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let x = visit_test_input(&mut solver, &[1, 2]);
    let y = visit_test_input(&mut solver, &[3, 4]);
    let shared =
        solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(x)), Box::new(bits64(1, 8))), SourceLoc::unknown());
    let prefix = PathConditions::new(&solver).unwrap();
    solver.with_choice_graph(&prefix, |graph| {
        let root = graph.build(&Exp::Bvadd(Box::new(Exp::Var(shared)), Box::new(Exp::Var(y)))).unwrap();
        let compared = graph.build(&Exp::Bvsub(Box::new(Exp::Var(shared)), Box::new(Exp::Var(y)))).unwrap();
        let shared = graph.build(&Exp::Var(shared)).unwrap();
        let mut values = Vec::new();
        EVALUATION_COUNTS.set(Some(vec![0; graph.state.node_count]));
        let complete = graph.visit(&root, Some(&compared), |mut value, _, _, evaluated| {
            let mut other = evaluated.get(&compared).unwrap().clone();
            values.push((value.finite_bits().unwrap(), other.finite_bits().unwrap()));
            true
        });
        let counts = EVALUATION_COUNTS.take().unwrap();
        assert!(complete);
        assert_eq!(values, [(5, 255), (6, 254), (6, 0), (7, 255)].map(|(a, b)| (bits64(a, 8), bits64(b, 8))));
        assert_eq!(counts[shared.index], 2, "共享节点求值次数");
        assert_eq!(counts[root.index], 4, "主根求值次数");
        assert_eq!(counts[compared.index], 4, "比较根求值次数");
    });
}

#[cfg(test)]
#[test]
fn choice_visit_clears_unselected_arms() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let x_input = visit_test_input(&mut solver, &[0, 1]);
    let y_input = visit_test_input(&mut solver, &[2, 3]);
    let mut arm = |input| {
        solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(input)), Box::new(bits64(1, 8))), SourceLoc::unknown())
    };
    let x = arm(x_input);
    let y = arm(y_input);
    let prefix = PathConditions::new(&solver).unwrap();
    solver.with_choice_graph(&prefix, |graph| {
        let root =
            graph.build(&Exp::Ite(Box::new(Exp::Var(flag)), Box::new(Exp::Var(x)), Box::new(Exp::Var(y)))).unwrap();
        let [x_input, x, y_input, y] = [x_input, x, y_input, y].map(|sym| graph.build(&Exp::Var(sym)).unwrap());
        let indices = [&x_input, &y_input].map(|input| {
            let Kind::Input(index) = input.kind else { panic!("值臂必须引用有限域输入") };
            index
        });
        let mut values = Vec::new();
        let mut assigned = Vec::new();
        let mut arms = Vec::new();
        assert!(graph.visit(&root, None, |mut value, _, assignments, evaluated| {
            values.push(value.finite_bits().unwrap());
            assigned.push(indices.map(|index| assignments[index].is_some()));
            arms.push([&x_input, &x, &y_input, &y].map(|node| evaluated.get(node).is_some()));
            true
        }));
        assert_eq!(values, [1, 2, 3, 4].map(|value| bits64(value, 8)));
        assert_eq!(assigned, [[true, false], [true, false], [false, true], [false, true]]);
        assert_eq!(
            arms,
            [
                [true, true, false, false],
                [true, true, false, false],
                [false, false, true, true],
                [false, false, true, true]
            ]
        );
    });
}

#[cfg(test)]
#[test]
fn choice_visit_stops_at_second_candidate() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let input = visit_test_input(&mut solver, &[1, 2, 3]);
    let prefix = PathConditions::new(&solver).unwrap();
    solver.with_choice_graph(&prefix, |graph| {
        let root = graph.build(&Exp::Var(input)).unwrap();
        let mut values = Vec::new();
        let mut visits = 0;
        assert!(!graph.visit(&root, None, |mut value, _, _, _| {
            visits += 1;
            values.push(value.finite_bits().unwrap());
            visits != 2
        }));
        assert_eq!(visits, 2);
        assert_eq!(values, [1, 2].map(|value| bits64(value, 8)));
    });
}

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
