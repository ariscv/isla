//! 失败叶的局部反证。只按目标中的 ITE 选择来源，并用该快照的断言传播事实。
use super::*;
use crate::executor::program_control::stopping;
use ahash::{AHashMap, AHashSet};

type Literal = i32;

const TRUE: Literal = 1;
const FALSE: Literal = -TRUE;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Bool(Z3_ast),
    Equal(Z3_ast, Z3_ast),
    Bit(Z3_ast, u32),
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn budget_review_stops_while_building_wide_conjunction() {
        use crate::executor::program_control::{interrupted, stop_after_checks};

        let ctx = Context::new(Config::new());
        let mut proof = Proof::new(&ctx);
        let terms: Vec<_> = (0..4096).map(|_| proof.fresh(Inputs::Atom)).collect();
        stop_after_checks(64, || {
            proof.clause(&terms);
            assert!(interrupted());
            assert!(proof.clauses.is_empty());
        });
        stop_after_checks(64, || {
            assert!(proof.all(terms).is_none());
            assert!(interrupted());
            assert!(proof.clauses.len() < 4096);
        });
    }

    #[test]
    fn budget_review_refutes_equal_bits_in_complement_alias_cycle() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_bitvector(16, info);
        let y = solver.declare_bitvector(16, info);
        let x = solver.translate_exp(&Exp::Var(x));
        let y = solver.translate_exp(&Exp::Var(y));
        let assertions = [x.mk_eq(&y.mk_bvnot()), y.mk_eq(&x.mk_bvnot())];
        let equal = x.extract(15, 15).mk_eq(&y.extract(15, 15));
        let before = test_query_count();
        assert!(proves_dead(&equal, &assertions));
        assert!(!proves_dead(&equal.mk_not(), &assertions));
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn projects_the_last_of_32769_requested_bits() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let left = solver.declare_bitvector(32_769, info);
        let right = solver.declare_bitvector(32_769, info);
        let left = solver.translate_exp(&Exp::Var(left));
        let right = solver.translate_exp(&Exp::Var(right));
        let before = test_query_count();
        let mut proof = Proof::new(&ctx);
        let equal = proof.encode(Key::equal(left.z3_ast, right.z3_ast)).unwrap();
        for bit in 0..32_769 {
            proof.encode(Key::Bit(left.z3_ast, bit)).unwrap();
        }
        proof.project_equalities();
        let first = proof.bits[&(left.z3_ast, 32_768)];
        let second = proof.bits[&(right.z3_ast, 32_768)];
        assert!(proof.propagate(vec![TRUE, equal, first, -second]));
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn explores_600_distinct_source_guards_and_restores_assignments() {
        let ctx = Context::new(Config::new());
        let mut proof = Proof::new(&ctx);
        let mut goal = TRUE;
        for index in 0..600 {
            let guard = proof.fresh(Inputs::Atom);
            let witness = proof.fresh(Inputs::Atom);
            proof.clause(&[-guard, witness]);
            proof.clause(&[-guard, -witness]);
            if index == 0 {
                proof.clause(&[guard, witness]);
                proof.clause(&[guard, -witness]);
            }
            goal = proof.fresh(Inputs::Choose { guard, yes: goal, no: goal, split: true });
        }
        assert!(proof.all_sources_conflict(goal));
        assert!(proof.trail.is_empty());
        assert!(proof.values.iter().all(Option::is_none));
    }
}

impl Key {
    fn equal(a: Z3_ast, b: Z3_ast) -> Self {
        if a < b {
            Self::Equal(a, b)
        } else {
            Self::Equal(b, a)
        }
    }
}

enum Rule {
    Atom,
    Constant(Literal),
    Input(Key, bool),
    All(Vec<(Key, bool)>, bool),
    Choose { guard: Key, yes: Key, no: Key, split: bool },
    Equal(Key, Key),
    BitwiseEqual(Z3_ast, Z3_ast, u32),
    Xor(Vec<Key>),
}

#[derive(Clone)]
enum Inputs {
    Atom,
    All(Box<[Literal]>),
    Choose { guard: Literal, yes: Literal, no: Literal, split: bool },
}

struct Proof<'ctx> {
    ctx: &'ctx Context,
    terms: HashMap<Z3_ast, Literal>,
    bits: HashMap<(Z3_ast, u32), Literal>,
    equalities: HashMap<(Z3_ast, Z3_ast), Literal>,
    aliases: HashMap<Z3_ast, Z3_ast>,
    wide_equalities: HashMap<Z3_ast, Vec<(Z3_ast, Literal)>>,
    bit_requests: Vec<(Z3_ast, u32)>,
    bit_links: HashMap<usize, Vec<(Literal, Literal)>>,
    literal_tests: HashMap<Z3_ast, Vec<(Z3_ast, Literal)>>,
    inputs: Vec<Inputs>,
    clauses: Vec<Box<[Literal]>>,
    occurrences: Vec<Vec<usize>>,
    values: Vec<Option<bool>>,
    trail: Vec<Literal>,
}

/// 等式左侧的自由常量可以沿右侧追溯输入；其它约束按共享输入相连。
/// 保留的每一项都是失败点的原始断言。这个较弱公式只有不可满足时才能证明原叶不可达。
pub(super) fn relevant_assertions(goal: &Ast, assertions: &[Ast]) -> Option<Vec<Z3_ast>> {
    let z3 = goal.ctx.z3_ctx;
    let free_kind = goal.ctx.small_simplifications.borrow_mut().uninterpreted_kind(z3);
    let free = |node| unsafe {
        rewrite::application(z3, node).is_some_and(|(app, kind)| kind == free_kind && Z3_get_app_num_args(z3, app) == 0)
    };
    let inputs = |root| {
        let mut seen = ahash::AHashSet::new();
        let mut pending = vec![root];
        let mut symbols = Vec::new();
        while let Some(node) = pending.pop() {
            if !seen.insert(node) {
                continue;
            }
            if stopping() {
                return None;
            }
            unsafe {
                let Some((app, kind)) = rewrite::application(z3, node) else {
                    continue;
                };
                let n = Z3_get_app_num_args(z3, app);
                if n == 0 && kind == free_kind {
                    symbols.push(node);
                } else {
                    pending.extend((0..n).map(|i| Z3_get_app_arg(z3, app, i)));
                }
            }
        }
        Some(symbols)
    };
    let roots: HashSet<_> = inputs(goal.z3_ast)?.into_iter().collect();
    let mut definitions = HashMap::<_, Vec<_>>::new();
    let mut supports = Vec::with_capacity(assertions.len());
    for term in assertions {
        let variables = inputs(term.z3_ast)?;
        let binding = unsafe {
            rewrite::application(z3, term.z3_ast).filter(|(_, kind)| *kind == DeclKind::EQ as u32).and_then(
                |(app, _)| {
                    [Z3_get_app_arg(z3, app, 0), Z3_get_app_arg(z3, app, 1)].into_iter().find(|node| free(*node))
                },
            )
        };
        if let Some(binding) = binding {
            definitions.entry(binding).or_default().extend(variables);
            supports.push(vec![binding]);
        } else {
            supports.push(variables);
        }
    }
    let keep = dependencies::connected_partition(&supports, roots, |sym, reached| {
        if let Some(inputs) = definitions.remove(&sym) {
            reached.extend(inputs);
        }
    });
    if keep.iter().all(|keep| *keep) {
        return None;
    }
    Some(assertions.iter().zip(keep).filter_map(|(term, keep)| keep.then_some(term.z3_ast)).collect())
}

pub(super) fn proves_dead(target: &Ast<'_>, assertions: &[Ast<'_>]) -> bool {
    let mut proof = Proof::new(target.ctx);
    proof.collect_aliases(assertions);
    let Some(goal) = proof.encode(Key::Bool(target.z3_ast)) else { return false };
    if goal == FALSE {
        return true;
    }
    // 冻结断言可能提供带守卫的全宽等式。先连接已引用的位，再追溯来源。
    let mut facts = vec![TRUE, goal];
    for assertion in assertions {
        if stopping() {
            return false;
        }
        if let Some(fact) = proof.encode(Key::Bool(assertion.z3_ast)) {
            facts.push(fact);
        }
    }
    proof.project_equalities();
    proof.refutes(goal, facts, true)
}

/// 每个目标只含到达守卫和违例。所有组共用编码，传播赋值只在本次反证内有效。
pub(super) fn retain_reachable<'ctx>(
    ctx: &'ctx Context,
    reach_terms: &[Option<Ast<'ctx>>],
    groups: &mut [(Option<Ast<'ctx>>, Vec<usize>)],
) {
    let mut proof = Proof::new(ctx);
    let goals: Vec<_> = reach_terms
        .iter()
        .map(|reach| reach.as_ref().and_then(|reach| proof.encode(Key::Bool(reach.z3_ast))))
        .collect();
    let common: Vec<_> = groups
        .iter()
        .map(|(factor, _)| match factor {
            Some(term) => proof.encode(Key::Bool(term.z3_ast)),
            None => Some(TRUE),
        })
        .collect();
    proof.project_equalities();
    let mut refuted = vec![false; goals.len()];
    for ((_, group), shared) in groups.iter_mut().zip(common) {
        let encoded: Vec<_> = group.iter().filter_map(|&index| Some((index, goals[index]?))).collect();
        if let Some(shared) = shared.filter(|_| !encoded.is_empty()) {
            // 允许大组分摊一次布尔求解的构表成本。二分只用共享的传播及来源选择，
            // 避免窄组或混合组反复将整个检查点编码交给布尔求解器。
            proof.refute_group(shared, &encoded, &mut refuted, goals.len() <= 8 || encoded.len() >= 4);
        }
        group.retain(|&index| !refuted[index]);
    }
}

fn slot(literal: Literal) -> usize {
    literal.unsigned_abs() as usize - 1
}

impl<'ctx> Proof<'ctx> {
    fn new(ctx: &'ctx Context) -> Self {
        Self {
            ctx,
            terms: HashMap::new(),
            bits: HashMap::new(),
            equalities: HashMap::new(),
            aliases: HashMap::new(),
            wide_equalities: HashMap::new(),
            bit_requests: Vec::new(),
            bit_links: HashMap::new(),
            literal_tests: HashMap::new(),
            inputs: vec![Inputs::Atom],
            clauses: Vec::new(),
            occurrences: vec![Vec::new()],
            values: vec![None],
            trail: Vec::new(),
        }
    }

    fn refutes(&mut self, goal: Literal, facts: Vec<Literal>, solve: bool) -> bool {
        let traced = self.next_choice(goal).is_some();
        self.propagate(facts.clone())
            || ((traced || self.next_choice(goal).is_some())
                && (self.all_sources_conflict(goal) || (solve && self.boolean_source_conflict(&facts))))
    }

    fn refute_group(&mut self, shared: Literal, group: &[(usize, Literal)], refuted: &mut [bool], solve: bool) {
        if stopping() {
            return;
        }
        #[cfg(test)]
        super::deferred_assertions::count_test_obligation_proof();
        let Some(alternatives) = self.all(group.iter().map(|&(_, goal)| -goal)) else { return };
        let Some(goal) = self.all([shared, -alternatives]) else { return };
        let conflict = self.refutes(goal, vec![TRUE, goal], solve);
        for literal in self.trail.drain(..) {
            self.values[slot(literal)] = None;
        }
        if conflict {
            for &(index, _) in group {
                refuted[index] = true;
            }
        } else if group.len() > 1 {
            let (left, right) = group.split_at(group.len() / 2);
            self.refute_group(shared, left, refuted, false);
            self.refute_group(shared, right, refuted, false);
        }
    }

    fn fresh(&mut self, inputs: Inputs) -> Literal {
        self.inputs.push(inputs);
        self.values.push(None);
        self.occurrences.push(Vec::new());
        self.values.len().try_into().expect("布尔证明节点超出编号范围")
    }

    fn clause(&mut self, literals: &[Literal]) {
        let index = self.clauses.len();
        let mut clause = Vec::new();
        let mut seen = (literals.len() > 4).then(AHashSet::new);
        for &literal in literals {
            if stopping() || literal == TRUE {
                return;
            }
            if literal == FALSE {
                continue;
            }
            let opposite = -literal;
            if seen.as_ref().map_or_else(|| clause.contains(&opposite), |seen| seen.contains(&opposite)) {
                return;
            }
            if seen.as_mut().map_or_else(|| !clause.contains(&literal), |seen| seen.insert(literal)) {
                clause.push(literal);
            }
        }
        for literal in &clause {
            self.occurrences[slot(*literal)].push(index);
        }
        self.clauses.push(clause.into_boxed_slice());
    }

    fn all(&mut self, literals: impl IntoIterator<Item = Literal>) -> Option<Literal> {
        let mut terms = Vec::new();
        for term in literals {
            if stopping() {
                return None;
            }
            if term == FALSE {
                return Some(FALSE);
            }
            if term != TRUE {
                terms.push(term);
            }
        }
        match terms.as_slice() {
            [] => return Some(TRUE),
            [only] => return Some(*only),
            _ => {}
        }
        let out = self.fresh(Inputs::All(terms.clone().into_boxed_slice()));
        for term in &mut terms {
            if stopping() {
                return None;
            }
            self.clause(&[-out, *term]);
            *term = -*term;
        }
        terms.push(out);
        self.clause(&terms);
        (!stopping()).then_some(out)
    }

    fn choose(&mut self, guard: Literal, yes: Literal, no: Literal, split: bool) -> Literal {
        match (guard, yes, no) {
            (TRUE, _, _) => return yes,
            (FALSE, _, _) => return no,
            (_, TRUE, FALSE) => return guard,
            (_, FALSE, TRUE) => return -guard,
            _ if yes == no => return yes,
            _ => {}
        }
        let out = self.fresh(Inputs::Choose { guard, yes, no, split });
        self.clause(&[-guard, -out, yes]);
        self.clause(&[-guard, out, -yes]);
        self.clause(&[guard, -out, no]);
        self.clause(&[guard, out, -no]);
        out
    }

    fn equal(&mut self, a: Literal, b: Literal) -> Literal {
        if a == b {
            TRUE
        } else if a == -b {
            FALSE
        } else {
            self.choose(a, b, -b, false)
        }
    }

    // 事务提交可能以完整位宽的等式缩写合并值。这里只读取无条件断言的
    // 合取项，按该快照的原生符号身份追溯，保留等式原有的作用域。
    fn collect_aliases(&mut self, assertions: &[Ast<'_>]) {
        let ctx = self.ctx.z3_ctx;
        let uninterpreted = self.ctx.small_simplifications.borrow_mut().uninterpreted_kind(ctx);
        let mut pending: Vec<_> = assertions.iter().rev().map(|term| term.z3_ast).collect();
        let mut seen = HashSet::new();
        while let Some(node) = pending.pop() {
            if !seen.insert(node) {
                continue;
            }
            if stopping() {
                break;
            }
            unsafe {
                let Some((app, kind)) = rewrite::application(ctx, node) else { continue };
                if kind == DeclKind::AND as u32 {
                    for index in (0..Z3_get_app_num_args(ctx, app)).rev() {
                        if stopping() {
                            return;
                        }
                        pending.push(Z3_get_app_arg(ctx, app, index));
                    }
                } else if kind == DeclKind::EQ as u32 {
                    let lhs = Z3_get_app_arg(ctx, app, 0);
                    let rhs = Z3_get_app_arg(ctx, app, 1);
                    if lhs == rhs || self.bv_width(lhs).is_none() {
                        continue;
                    }
                    let free = |term| {
                        rewrite::application(ctx, term)
                            .is_some_and(|(app, kind)| kind == uninterpreted && Z3_get_app_num_args(ctx, app) == 0)
                    };
                    if free(lhs) {
                        self.aliases.entry(lhs).or_insert(rhs);
                    } else if free(rhs) {
                        self.aliases.entry(rhs).or_insert(lhs);
                    }
                }
            }
        }
    }

    fn bv_width(&self, node: Z3_ast) -> Option<u32> {
        unsafe {
            let sort = Z3_get_sort(self.ctx.z3_ctx, node);
            (Z3_get_sort_kind(self.ctx.z3_ctx, sort) == SortKind::BV)
                .then(|| Z3_get_bv_sort_size(self.ctx.z3_ctx, sort))
        }
    }

    fn cached(&self, key: Key) -> Option<Literal> {
        match key {
            Key::Bool(node) => self.terms.get(&node).copied(),
            Key::Equal(a, b) if a == b => Some(TRUE),
            Key::Equal(a, b) => self.equalities.get(&(a, b)).copied(),
            Key::Bit(node, bit) => self.bits.get(&(node, bit)).copied(),
        }
    }

    fn encode(&mut self, root: Key) -> Option<Literal> {
        if stopping() {
            return None;
        }
        if let Some(known) = self.cached(root) {
            return Some(known);
        }
        enum Step {
            Visit(Key),
            Finish(Key, Rule),
        }
        use Step::*;
        let mut pending = vec![Visit(root)];
        let mut active = AHashSet::new();
        let mut cycles = AHashMap::new();
        while let Some(step) = pending.pop() {
            if stopping() {
                return None;
            }
            match step {
                Visit(key) => {
                    if self.cached(key).is_some() {
                        continue;
                    }
                    if !active.insert(key) {
                        // 等式中的别名定义可能成环。回边以自由布尔量表示，只放宽反证公式。
                        cycles.entry(key).or_insert_with(|| self.fresh(Inputs::Atom));
                        continue;
                    }
                    let rule = match key {
                        Key::Bool(node) => self.boolean_rule(node),
                        Key::Equal(a, b) => self.equality_rule(a, b),
                        Key::Bit(node, bit) => self.bit_rule(node, bit),
                    };
                    let mut inputs = Vec::new();
                    match &rule {
                        Rule::Atom | Rule::Constant(_) => (),
                        Rule::Input(key, _) => inputs.push(*key),
                        Rule::All(terms, _) => inputs.extend(terms.iter().map(|&(key, _)| key)),
                        Rule::Choose { guard, yes, no, .. } => inputs.extend([*guard, *yes, *no]),
                        Rule::Equal(a, b) => inputs.extend([*a, *b]),
                        Rule::BitwiseEqual(a, b, width) => {
                            for bit in 0..*width {
                                inputs.extend([Key::Bit(*a, bit), Key::Bit(*b, bit)]);
                            }
                        }
                        Rule::Xor(terms) => inputs.extend(terms.iter().copied()),
                    }
                    pending.push(Finish(key, rule));
                    pending.extend(inputs.into_iter().rev().map(Visit));
                }
                Finish(key, rule) => {
                    let input = |proof: &Self, key: Key| proof.cached(key).unwrap_or_else(|| cycles[&key]);
                    let signed = |literal: Literal, positive| if positive { literal } else { -literal };
                    let value = match rule {
                        Rule::Atom => self.fresh(Inputs::Atom),
                        Rule::Constant(value) => value,
                        Rule::Input(key, positive) => signed(input(self, key), positive),
                        Rule::All(terms, positive) => {
                            let mut literals = Vec::with_capacity(terms.len());
                            for (key, side) in terms {
                                if stopping() {
                                    return None;
                                }
                                literals.push(signed(input(self, key), side));
                            }
                            signed(self.all(literals)?, positive)
                        }
                        Rule::Choose { guard, yes, no, split } => {
                            self.choose(input(self, guard), input(self, yes), input(self, no), split)
                        }
                        Rule::Equal(a, b) => self.equal(input(self, a), input(self, b)),
                        Rule::BitwiseEqual(a, b, width) => {
                            let bits: Vec<_> = (0..width)
                                .map(|bit| self.equal(input(self, Key::Bit(a, bit)), input(self, Key::Bit(b, bit))))
                                .collect();
                            self.all(bits)?
                        }
                        Rule::Xor(terms) => {
                            terms.into_iter().fold(FALSE, |value, key| -self.equal(value, input(self, key)))
                        }
                    };
                    assert!(active.remove(&key));
                    match key {
                        Key::Bool(node) => {
                            self.terms.insert(node, value);
                        }
                        Key::Equal(a, b) => self.record_equality(a, b, value),
                        Key::Bit(node, bit) => {
                            self.bits.insert((node, bit), value);
                            self.bit_requests.push((node, bit));
                        }
                    }
                }
            }
        }
        self.cached(root)
    }

    fn boolean_rule(&self, node: Z3_ast) -> Rule {
        let ctx = self.ctx.z3_ctx;
        unsafe {
            let Some((app, kind)) = rewrite::application(ctx, node) else { return Rule::Atom };
            let arg = |i| Z3_get_app_arg(ctx, app, i);
            let boolean = |index| Key::Bool(arg(index));
            let arity = Z3_get_app_num_args(ctx, app);
            match kind {
                k if k == DeclKind::TRUE as u32 => Rule::Constant(TRUE),
                k if k == DeclKind::FALSE as u32 => Rule::Constant(FALSE),
                k if k == DeclKind::NOT as u32 => Rule::Input(boolean(0), false),
                k if k == DeclKind::AND as u32 || k == DeclKind::OR as u32 || k == DeclKind::IMPLIES as u32 => {
                    let and = k == DeclKind::AND as u32;
                    let implies = k == DeclKind::IMPLIES as u32;
                    Rule::All((0..arity).map(|i| (boolean(i), and || (implies && i == 0))).collect(), and)
                }
                k if k == DeclKind::ITE as u32 => {
                    Rule::Choose { guard: boolean(0), yes: boolean(1), no: boolean(2), split: false }
                }
                k if arity == 2
                    && [DeclKind::EQ, DeclKind::IFF, DeclKind::DISTINCT].map(|op| op as u32).contains(&k) =>
                {
                    Rule::Input(Key::equal(arg(0), arg(1)), k != DeclKind::DISTINCT as u32)
                }
                _ => Rule::Atom,
            }
        }
    }

    fn comparison_literal(ctx: Z3_context, node: Z3_ast) -> bool {
        unsafe {
            Z3_is_numeral_ast(ctx, node)
                || rewrite::application(ctx, node).is_some_and(|(app, kind)| {
                    kind == DeclKind::DT_CONSTRUCTOR as u32 && Z3_get_app_num_args(ctx, app) == 0
                })
        }
    }

    fn equality_rule(&self, a: Z3_ast, b: Z3_ast) -> Rule {
        if let Some(&source) = self.aliases.get(&a) {
            return Rule::Input(Key::equal(source, b), true);
        }
        if let Some(&source) = self.aliases.get(&b) {
            return Rule::Input(Key::equal(a, source), true);
        }
        let ctx = self.ctx.z3_ctx;
        unsafe {
            let sort = Z3_get_sort_kind(ctx, Z3_get_sort(ctx, a));
            if sort == SortKind::Bool {
                Rule::Equal(Key::Bool(a), Key::Bool(b))
            } else if sort == SortKind::BV && Z3_is_numeral_ast(ctx, a) && Z3_is_numeral_ast(ctx, b) {
                // 同位宽的数值以其 Z3 AST 标识归一化。相同 AST 已在缓存入口返回。
                Rule::Constant(FALSE)
            } else if let Some(width) = self.bv_width(a).filter(|&width| width <= 8) {
                Rule::BitwiseEqual(a, b, width)
            } else {
                let literal = |node| Self::comparison_literal(ctx, node);
                let (value, constant) = if literal(b) { (a, b) } else { (b, a) };
                match rewrite::application(ctx, value) {
                    Some((app, kind)) if kind == DeclKind::ITE as u32 && literal(constant) => {
                        let arg = |i| Z3_get_app_arg(ctx, app, i);
                        Rule::Choose {
                            guard: Key::Bool(arg(0)),
                            yes: Key::equal(arg(1), constant),
                            no: Key::equal(arg(2), constant),
                            split: false,
                        }
                    }
                    _ if sort == SortKind::Datatype && literal(a) && literal(b) => Rule::Constant(FALSE),
                    _ => Rule::Atom,
                }
            }
        }
    }

    fn record_equality(&mut self, a: Z3_ast, b: Z3_ast, value: Literal) {
        self.equalities.insert((a, b), value);
        if value.unsigned_abs() == 1 {
            return;
        }
        if self.bv_width(a).is_some_and(|width| width > 8) {
            self.wide_equalities.entry(a).or_default().push((b, value));
            self.wide_equalities.entry(b).or_default().push((a, value));
        }
        let ctx = self.ctx.z3_ctx;
        let literal = |node| Self::comparison_literal(ctx, node);
        let (term, constant) = match (literal(a), literal(b)) {
            (false, true) => (a, b),
            (true, false) => (b, a),
            _ => return,
        };
        if let Some(previous) = self.literal_tests.remove(&term) {
            for &(other, test) in &previous {
                if stopping() {
                    break;
                }
                if other != constant && matches!(self.equality_rule(constant, other), Rule::Constant(FALSE)) {
                    self.clause(&[-value, -test]);
                }
            }
            self.literal_tests.insert(term, previous);
        }
        self.literal_tests.entry(term).or_default().push((constant, value));
    }

    fn bit_rule(&self, node: Z3_ast, bit: u32) -> Rule {
        if let Some(&value) = self.aliases.get(&node) {
            return Rule::Input(Key::Bit(value, bit), true);
        }
        let ctx = self.ctx.z3_ctx;
        unsafe {
            if Z3_is_numeral_ast(ctx, node) {
                let mut value = 0;
                if Z3_get_numeral_uint64(ctx, node, &mut value) {
                    return Rule::Constant(if value.checked_shr(bit).unwrap_or(0) & 1 == 0 { FALSE } else { TRUE });
                }
            }
            let Some((app, kind)) = rewrite::application(ctx, node) else { return Rule::Atom };
            let arg = |i| Z3_get_app_arg(ctx, app, i);
            match kind {
                k if k == DeclKind::ITE as u32 => Rule::Choose {
                    guard: Key::Bool(arg(0)),
                    yes: Key::Bit(arg(1), bit),
                    no: Key::Bit(arg(2), bit),
                    split: true,
                },
                k if k == DeclKind::EXTRACT as u32 => {
                    let decl = Z3_get_app_decl(ctx, app);
                    let lo = u32::try_from(Z3_get_decl_int_parameter(ctx, decl, 1)).unwrap();
                    Rule::Input(Key::Bit(arg(0), lo + bit), true)
                }
                k if k == DeclKind::CONCAT as u32 => {
                    let mut offset = bit;
                    for i in (0..Z3_get_app_num_args(ctx, app)).rev() {
                        let width = self.bv_width(arg(i)).unwrap();
                        if offset < width {
                            return Rule::Input(Key::Bit(arg(i), offset), true);
                        }
                        offset -= width;
                    }
                    panic!("拼接的位投影超出位宽")
                }
                k if k == DeclKind::ZERO_EXT as u32 || k == DeclKind::SIGN_EXT as u32 => {
                    let width = self.bv_width(arg(0)).unwrap();
                    if k == DeclKind::ZERO_EXT as u32 && bit >= width {
                        Rule::Constant(FALSE)
                    } else {
                        Rule::Input(Key::Bit(arg(0), bit.min(width - 1)), true)
                    }
                }
                k if k == DeclKind::BLSHR as u32 || k == DeclKind::BSHL as u32 => {
                    let Some(amount) = finite_domain::ground::ground_shift_amount(self.ctx, arg(1)) else {
                        return Rule::Atom;
                    };
                    let width = self.bv_width(node).unwrap();
                    let source = if k == DeclKind::BLSHR as u32 {
                        bit.checked_add(amount).filter(|&source| source < width)
                    } else {
                        bit.checked_sub(amount)
                    };
                    match source {
                        Some(source) => Rule::Input(Key::Bit(arg(0), source), true),
                        None => Rule::Constant(FALSE),
                    }
                }
                k if k == DeclKind::BNOT as u32 => Rule::Input(Key::Bit(arg(0), bit), false),
                k if k == DeclKind::BXOR as u32 => {
                    Rule::Xor((0..Z3_get_app_num_args(ctx, app)).map(|i| Key::Bit(arg(i), bit)).collect())
                }
                k if k == DeclKind::BAND as u32 || k == DeclKind::BOR as u32 => {
                    let and = k == DeclKind::BAND as u32;
                    Rule::All((0..Z3_get_app_num_args(ctx, app)).map(|i| (Key::Bit(arg(i), bit), and)).collect(), and)
                }
                _ => Rule::Atom,
            }
        }
    }

    // 已断言的全宽等式也可能位于守卫下。只连接失败位或事实已经
    // 引用的切片，等式为真时才把两侧的位联系起来。
    fn project_equalities(&mut self) {
        let mut projected = AHashSet::new();
        let mut index = 0;
        while let Some(&(node, bit)) = self.bit_requests.get(index) {
            index += 1;
            if stopping() {
                break;
            }
            let edge_count = self.wide_equalities.get(&node).map_or(0, Vec::len);
            for edge in 0..edge_count {
                if stopping() {
                    return;
                }
                let (other, equal) = self.wide_equalities[&node][edge];
                if !projected.insert((Key::equal(node, other), bit)) {
                    continue;
                }
                let source = self.bits[&(node, bit)];
                let Some(target) = self.encode(Key::Bit(other, bit)) else { return };
                self.clause(&[-equal, -source, target]);
                self.clause(&[-equal, source, -target]);
                self.bit_links.entry(slot(source)).or_default().push((equal, target));
                self.bit_links.entry(slot(target)).or_default().push((equal, source));
            }
        }
    }

    fn value(&self, literal: Literal) -> Option<bool> {
        self.values[slot(literal)].map(|value| value == (literal > 0))
    }

    fn propagate(&mut self, mut pending: Vec<Literal>) -> bool {
        while let Some(literal) = pending.pop() {
            if stopping() {
                return false;
            }
            if let Some(previous) = self.value(literal) {
                if !previous {
                    return true;
                }
                continue;
            }
            self.values[slot(literal)] = Some(literal > 0);
            self.trail.push(literal);
            for &index in &self.occurrences[slot(literal)] {
                let mut unset = None;
                let mut determined = true;
                for &item in self.clauses[index].iter() {
                    match self.value(item) {
                        Some(false) => {}
                        None if unset.is_none() => unset = Some(item),
                        _ => {
                            determined = false;
                            break;
                        }
                    }
                }
                if determined {
                    let Some(unit) = unset else { return true };
                    pending.push(unit);
                }
            }
        }
        false
    }

    fn next_choice(&self, goal: Literal) -> Option<Literal> {
        let mut pending = vec![goal];
        let mut seen = AHashSet::new();
        while let Some(value) = pending.pop() {
            if stopping() {
                return None;
            }
            if !seen.insert(slot(value)) {
                continue;
            }
            match &self.inputs[slot(value)] {
                Inputs::Atom => {
                    if let Some(edges) = self.bit_links.get(&slot(value)) {
                        pending.extend(
                            edges
                                .iter()
                                .filter_map(|&(equal, adjacent)| (self.value(equal) == Some(true)).then_some(adjacent)),
                        );
                    }
                }
                Inputs::All(terms) => pending.extend(terms.iter().copied()),
                Inputs::Choose { guard, yes, no, split } => {
                    if !split {
                        pending.push(*guard);
                    }
                    match self.value(*guard) {
                        Some(true) => pending.push(*yes),
                        Some(false) => pending.push(*no),
                        None if *split => return Some(*guard),
                        None => pending.extend([*yes, *no]),
                    }
                }
            }
        }
        None
    }

    // 每个布尔赋值都可能代表多个原生模型。只有这个放宽后的公式
    // 仍然冲突，才能确定所有来源都不可达。
    fn boolean_source_conflict(&self, facts: &[Literal]) -> bool {
        use splr::{Certificate::UNSAT, SolveIF, SolverError::EmptyClause};
        if stopping() {
            return false;
        }
        let clauses: Vec<&[Literal]> =
            self.clauses.iter().map(Box::as_ref).chain(facts.iter().map(std::slice::from_ref)).collect();
        let config = splr::Config { c_timeout: 0.0, quiet_mode: true, ..splr::Config::default() };
        let result = match splr::Solver::try_from((config, clauses.as_slice())) {
            Ok(mut solver) => solver.solve(),
            Err(construction) => construction,
        };
        !stopping() && matches!(result, Ok(UNSAT) | Err(EmptyClause))
    }

    fn all_sources_conflict(&mut self, goal: Literal) -> bool {
        let start = self.trail.len();
        let mut pending = Vec::new();
        let mut visited = AHashSet::new();
        let conflict = 'search: loop {
            if stopping() {
                break false;
            }
            // 同一来源在一次反证中只展开一次。共享选择的组合交给布尔求解器。
            let Some(guard) = self.next_choice(goal).filter(|guard| visited.insert(slot(*guard))) else {
                break false;
            };
            let prefix = self.trail.len();
            pending.push((prefix, Some(-guard)));
            if !self.propagate(vec![guard]) {
                continue;
            }
            loop {
                let Some((prefix, other)) = pending.pop() else { break 'search true };
                for literal in self.trail.drain(prefix..) {
                    self.values[slot(literal)] = None;
                }
                if let Some(choice) = other {
                    pending.push((prefix, None));
                    if !self.propagate(vec![choice]) {
                        break;
                    }
                }
            }
        };
        for literal in self.trail.drain(start..) {
            self.values[slot(literal)] = None;
        }
        conflict && !stopping()
    }
}
