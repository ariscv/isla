//! 失败叶的局部反证。只按目标中的 ITE 选择来源，并用该快照的断言传播事实。
use super::*;

type Literal = i32;

const TRUE: Literal = 1;
const FALSE: Literal = -TRUE;
const MAX_DEPTH: usize = 256;
const MAX_CHOICES: usize = 512;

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
    choices_left: usize,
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
            if crate::executor::program_control::stopping() {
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
    let Some(goal) = proof.boolean(target.z3_ast, MAX_DEPTH) else { return false };
    if goal == FALSE {
        return true;
    }
    // 冻结断言可能提供带守卫的全宽等式。先连接已引用的位，再追溯来源。
    let mut facts = vec![TRUE, goal];
    for assertion in assertions {
        if crate::executor::program_control::stopping() {
            return false;
        }
        if let Some(fact) = proof.boolean(assertion.z3_ast, MAX_DEPTH) {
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
        .map(|reach| reach.as_ref().and_then(|reach| proof.boolean(reach.z3_ast, MAX_DEPTH)))
        .collect();
    let common: Vec<_> = groups
        .iter()
        .map(|(factor, _)| match factor {
            Some(term) => proof.boolean(term.z3_ast, MAX_DEPTH),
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
            choices_left: MAX_CHOICES,
        }
    }

    fn refutes(&mut self, goal: Literal, facts: Vec<Literal>, solve: bool) -> bool {
        let traced = self.next_choice(goal).is_some();
        self.propagate(facts.clone())
            || ((traced || self.next_choice(goal).is_some())
                && (self.all_sources_conflict(goal, MAX_DEPTH) || (solve && self.boolean_source_conflict(&facts))))
    }

    fn refute_group(&mut self, shared: Literal, group: &[(usize, Literal)], refuted: &mut [bool], solve: bool) {
        if crate::executor::program_control::stopping() {
            return;
        }
        #[cfg(test)]
        super::deferred_assertions::count_test_obligation_proof();
        let alternatives = -self.all(group.iter().map(|&(_, goal)| -goal).collect());
        let goal = self.all(vec![shared, alternatives]);
        self.choices_left = MAX_CHOICES;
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
        if literals.contains(&TRUE) {
            return;
        }
        let index = self.clauses.len();
        let mut clause = Vec::new();
        for literal in literals.iter().copied().filter(|&literal| literal != FALSE) {
            if clause.contains(&-literal) {
                return;
            }
            if !clause.contains(&literal) {
                clause.push(literal);
            }
        }
        for literal in &clause {
            self.occurrences[slot(*literal)].push(index);
        }
        self.clauses.push(clause.into_boxed_slice());
    }

    fn all(&mut self, mut terms: Vec<Literal>) -> Literal {
        if terms.contains(&FALSE) {
            return FALSE;
        }
        terms.retain(|&term| term != TRUE);
        match terms.as_slice() {
            [] => return TRUE,
            [only] => return *only,
            _ => {}
        }
        let out = self.fresh(Inputs::All(terms.clone().into_boxed_slice()));
        for &term in &terms {
            self.clause(&[-out, term]);
        }
        terms.iter_mut().for_each(|term| *term = -*term);
        terms.push(out);
        self.clause(&terms);
        out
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
            if crate::executor::program_control::stopping() {
                break;
            }
            unsafe {
                let Some((app, kind)) = rewrite::application(ctx, node) else { continue };
                if kind == DeclKind::AND as u32 {
                    pending
                        .extend((0..Z3_get_app_num_args(ctx, app)).rev().map(|index| Z3_get_app_arg(ctx, app, index)));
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

    fn boolean(&mut self, node: Z3_ast, depth: usize) -> Option<Literal> {
        if let Some(&known) = self.terms.get(&node) {
            return Some(known);
        }
        let Some(child) = depth.checked_sub(1) else { return Some(self.fresh(Inputs::Atom)) };
        let ctx = self.ctx.z3_ctx;
        let result = unsafe {
            let Some((app, kind)) = rewrite::application(ctx, node) else {
                return Some(self.fresh(Inputs::Atom));
            };
            let arg = |i| Z3_get_app_arg(ctx, app, i);
            let arity = Z3_get_app_num_args(ctx, app);
            match kind {
                k if k == DeclKind::TRUE as u32 => TRUE,
                k if k == DeclKind::FALSE as u32 => FALSE,
                k if k == DeclKind::NOT as u32 => -self.boolean(arg(0), child)?,
                k if k == DeclKind::AND as u32 || k == DeclKind::OR as u32 || k == DeclKind::IMPLIES as u32 => {
                    let and = k == DeclKind::AND as u32;
                    let implies = k == DeclKind::IMPLIES as u32;
                    let terms = (0..arity)
                        .map(|i| {
                            let value = self.boolean(arg(i), child)?;
                            Some(if and || (implies && i == 0) { value } else { -value })
                        })
                        .collect::<Option<Vec<_>>>()?;
                    let combined = self.all(terms);
                    if and {
                        combined
                    } else {
                        -combined
                    }
                }
                k if k == DeclKind::ITE as u32 => {
                    let guard = self.boolean(arg(0), child)?;
                    let yes = self.boolean(arg(1), child)?;
                    let no = self.boolean(arg(2), child)?;
                    self.choose(guard, yes, no, false)
                }
                k if [DeclKind::EQ, DeclKind::IFF, DeclKind::DISTINCT].iter().any(|kind| k == *kind as u32)
                    && arity == 2 =>
                {
                    let equal = self.compare_terms(arg(0), arg(1), child)?;
                    if k == DeclKind::DISTINCT as u32 {
                        -equal
                    } else {
                        equal
                    }
                }
                _ => self.fresh(Inputs::Atom),
            }
        };
        self.terms.insert(node, result);
        Some(result)
    }

    fn comparison_literal(ctx: Z3_context, node: Z3_ast) -> bool {
        unsafe {
            Z3_is_numeral_ast(ctx, node)
                || rewrite::application(ctx, node).is_some_and(|(app, kind)| {
                    kind == DeclKind::DT_CONSTRUCTOR as u32 && Z3_get_app_num_args(ctx, app) == 0
                })
        }
    }

    fn compare_terms(&mut self, a: Z3_ast, b: Z3_ast, depth: usize) -> Option<Literal> {
        if a == b {
            return Some(TRUE);
        }
        let key = if a < b { (a, b) } else { (b, a) };
        if let Some(&known) = self.equalities.get(&key) {
            return Some(known);
        }
        let Some(child) = depth.checked_sub(1) else { return Some(self.fresh(Inputs::Atom)) };
        let ctx = self.ctx.z3_ctx;
        let result = unsafe {
            let sort = Z3_get_sort_kind(ctx, Z3_get_sort(ctx, a));
            if let Some(&source) = self.aliases.get(&a) {
                self.compare_terms(source, b, child)?
            } else if let Some(&source) = self.aliases.get(&b) {
                self.compare_terms(a, source, child)?
            } else if sort == SortKind::Bool {
                let lhs = self.boolean(a, child)?;
                let rhs = self.boolean(b, child)?;
                self.equal(lhs, rhs)
            } else if sort == SortKind::BV && Z3_is_numeral_ast(ctx, a) && Z3_is_numeral_ast(ctx, b) {
                let left = CStr::from_ptr(Z3_get_numeral_string(ctx, a)).to_bytes().to_vec();
                let right = CStr::from_ptr(Z3_get_numeral_string(ctx, b)).to_bytes();
                if left == right {
                    TRUE
                } else {
                    FALSE
                }
            } else if let Some(width) = self.bv_width(a).filter(|&width| width <= 8) {
                let mut bits = Vec::new();
                for bit in 0..width {
                    let lhs = self.bit(a, bit, child)?;
                    let rhs = self.bit(b, bit, child)?;
                    bits.push(self.equal(lhs, rhs));
                }
                self.all(bits)
            } else {
                let literal = |node| Self::comparison_literal(ctx, node);
                let (value, constant) = if literal(b) { (a, b) } else { (b, a) };
                match rewrite::application(ctx, value) {
                    Some((app, kind)) if kind == DeclKind::ITE as u32 && literal(constant) => {
                        // 标记、下标等取值也可经 ITE 汇合。把相等条件推入各来源。
                        let guard = self.boolean(Z3_get_app_arg(ctx, app, 0), child)?;
                        let yes = self.compare_terms(Z3_get_app_arg(ctx, app, 1), constant, child)?;
                        let no = self.compare_terms(Z3_get_app_arg(ctx, app, 2), constant, child)?;
                        self.choose(guard, yes, no, false)
                    }
                    _ if sort == SortKind::Datatype && literal(a) && literal(b) => FALSE,
                    _ => self.fresh(Inputs::Atom),
                }
            }
        };
        if result.unsigned_abs() != 1 && self.bv_width(a).is_some_and(|width| width > 8) {
            self.wide_equalities.entry(a).or_default().push((b, result));
            self.wide_equalities.entry(b).or_default().push((a, result));
        }
        self.equalities.insert(key, result);
        if result.unsigned_abs() != 1 {
            let literal = |node| Self::comparison_literal(ctx, node);
            let comparison = match (literal(a), literal(b)) {
                (false, true) => Some((a, b)),
                (true, false) => Some((b, a)),
                _ => None,
            };
            if let Some((value, constant)) = comparison {
                let previous = self.literal_tests.get(&value).cloned().unwrap_or_default();
                for (other, test) in previous {
                    if self.compare_terms(constant, other, child) == Some(FALSE) {
                        self.clause(&[-result, -test]);
                    }
                }
                self.literal_tests.entry(value).or_default().push((constant, result));
            }
        }
        Some(result)
    }

    fn bit(&mut self, node: Z3_ast, bit: u32, depth: usize) -> Option<Literal> {
        if let Some(&known) = self.bits.get(&(node, bit)) {
            return Some(known);
        }
        let Some(child) = depth.checked_sub(1) else { return Some(self.fresh(Inputs::Atom)) };
        let result = if let Some(&value) = self.aliases.get(&node) {
            self.bit(value, bit, child)?
        } else {
            self.bit_expression(node, bit, child)?
        };
        self.bits.insert((node, bit), result);
        self.bit_requests.push((node, bit));
        Some(result)
    }

    fn bit_expression(&mut self, node: Z3_ast, bit: u32, child: usize) -> Option<Literal> {
        let ctx = self.ctx.z3_ctx;
        Some(unsafe {
            if Z3_is_numeral_ast(ctx, node) {
                let mut value = 0;
                if Z3_get_numeral_uint64(ctx, node, &mut value) {
                    if value.checked_shr(bit).unwrap_or(0) & 1 == 0 {
                        FALSE
                    } else {
                        TRUE
                    }
                } else {
                    self.fresh(Inputs::Atom)
                }
            } else if let Some((app, kind)) = rewrite::application(ctx, node) {
                let arg = |i| Z3_get_app_arg(ctx, app, i);
                match kind {
                    k if k == DeclKind::ITE as u32 => {
                        let guard = self.boolean(arg(0), child)?;
                        let yes = self.bit(arg(1), bit, child)?;
                        let no = self.bit(arg(2), bit, child)?;
                        self.choose(guard, yes, no, true)
                    }
                    k if k == DeclKind::EXTRACT as u32 => {
                        let decl = Z3_get_app_decl(ctx, app);
                        let lo = u32::try_from(Z3_get_decl_int_parameter(ctx, decl, 1)).unwrap();
                        self.bit(arg(0), lo + bit, child)?
                    }
                    k if k == DeclKind::CONCAT as u32 => {
                        let mut offset = bit;
                        let mut result = None;
                        for i in (0..Z3_get_app_num_args(ctx, app)).rev() {
                            let width = self.bv_width(arg(i)).unwrap();
                            if offset < width {
                                result = self.bit(arg(i), offset, child);
                                break;
                            }
                            offset -= width;
                        }
                        result?
                    }
                    k if k == DeclKind::ZERO_EXT as u32 || k == DeclKind::SIGN_EXT as u32 => {
                        let width = self.bv_width(arg(0)).unwrap();
                        if k == DeclKind::ZERO_EXT as u32 && bit >= width {
                            FALSE
                        } else {
                            self.bit(arg(0), bit.min(width - 1), child)?
                        }
                    }
                    k if k == DeclKind::BLSHR as u32 || k == DeclKind::BSHL as u32 => {
                        if let Some(amount) = finite_domain::ground::ground_shift_amount(self.ctx, arg(1)) {
                            let width = self.bv_width(node).unwrap();
                            let source = if k == DeclKind::BLSHR as u32 {
                                bit.checked_add(amount).filter(|&source| source < width)
                            } else {
                                bit.checked_sub(amount)
                            };
                            match source {
                                Some(source) => self.bit(arg(0), source, child)?,
                                None => FALSE,
                            }
                        } else {
                            self.fresh(Inputs::Atom)
                        }
                    }
                    k if k == DeclKind::BNOT as u32 => -self.bit(arg(0), bit, child)?,
                    k if k == DeclKind::BXOR as u32 => {
                        let mut value = FALSE;
                        for i in 0..Z3_get_app_num_args(ctx, app) {
                            let next = self.bit(arg(i), bit, child)?;
                            value = -self.equal(value, next);
                        }
                        value
                    }
                    k if k == DeclKind::BAND as u32 || k == DeclKind::BOR as u32 => {
                        let and = k == DeclKind::BAND as u32;
                        let bits = (0..Z3_get_app_num_args(ctx, app))
                            .map(|i| self.bit(arg(i), bit, child).map(|value| if and { value } else { -value }))
                            .collect::<Option<Vec<_>>>()?;
                        let combined = self.all(bits);
                        if and {
                            combined
                        } else {
                            -combined
                        }
                    }
                    _ => self.fresh(Inputs::Atom),
                }
            } else {
                self.fresh(Inputs::Atom)
            }
        })
    }

    // 已断言的全宽等式也可能位于守卫下。只连接失败位或事实已经
    // 引用的切片，等式为真时才把两侧的位联系起来。
    fn project_equalities(&mut self) {
        const MAX_PROJECTIONS: usize = 32_768;
        let mut projected = HashSet::new();
        let mut index = 0;
        while let Some(&(node, bit)) = self.bit_requests.get(index) {
            index += 1;
            if crate::executor::program_control::stopping() || projected.len() >= MAX_PROJECTIONS {
                break;
            }
            let Some(edges) = self.wide_equalities.get(&node).cloned() else { continue };
            for (other, equal) in edges {
                if !projected.insert((equal, bit)) {
                    continue;
                }
                let source = self.bits[&(node, bit)];
                let Some(target) = self.bit(other, bit, MAX_DEPTH) else { continue };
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
        let mut seen = HashSet::new();
        while let Some(value) = pending.pop() {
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
        if crate::executor::program_control::stopping() {
            return false;
        }
        let clauses: Vec<&[Literal]> =
            self.clauses.iter().map(Box::as_ref).chain(facts.iter().map(std::slice::from_ref)).collect();
        let config = splr::Config { c_timeout: 0.0, quiet_mode: true, ..splr::Config::default() };
        let result = match splr::Solver::try_from((config, clauses.as_slice())) {
            Ok(mut solver) => solver.solve(),
            Err(construction) => construction,
        };
        !crate::executor::program_control::stopping() && matches!(result, Ok(UNSAT) | Err(EmptyClause))
    }

    fn all_sources_conflict(&mut self, goal: Literal, depth: usize) -> bool {
        if depth == 0 || self.choices_left == 0 || crate::executor::program_control::stopping() {
            return false;
        }
        let Some(guard) = self.next_choice(goal) else { return false };
        self.choices_left -= 1;
        let prefix = self.trail.len();
        for choice in [guard, -guard] {
            let conflict = self.propagate(vec![choice]) || self.all_sources_conflict(goal, depth - 1);
            for literal in self.trail.drain(prefix..) {
                self.values[slot(literal)] = None;
            }
            if !conflict {
                return false;
            }
        }
        true
    }
}
