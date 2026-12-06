//! 从定义时的守卫和标签关系推导汇合方向，无需原生查询。
use super::*;
use std::rc::Rc;

pub(super) struct JoinSelector<'ctx> {
    keys: [(Ast<'ctx>, bool); 2],
}

impl<'ctx> JoinSelector<'ctx> {
    fn new(native: Ast<'ctx>, relation: Ast<'ctx>) -> Self {
        let keys = [without_not(native, true), without_not(relation, true)];
        for (key, _) in &keys {
            *key.ctx.join_selectors.borrow_mut().entry(key.z3_ast).or_default() += 1;
        }
        Self { keys }
    }

    fn direction(&self, selection: &BranchSelection<'ctx>) -> Option<bool> {
        self.keys
            .iter()
            .find_map(|(ast, positive)| selection.known.get(&ast.z3_ast).map(|(_, truth)| truth == positive))
    }
}

impl Drop for JoinSelector<'_> {
    fn drop(&mut self) {
        for (key, _) in &self.keys {
            let mut selectors = key.ctx.join_selectors.borrow_mut();
            let count = selectors.get_mut(&key.z3_ast).unwrap();
            *count -= 1;
            if *count == 0 {
                selectors.remove(&key.z3_ast);
            }
        }
    }
}

type Operands = Vec<(Sym, Rc<()>)>;

pub(super) struct JoinChoice<'ctx> {
    selector: JoinSelector<'ctx>,
    guard: Option<(Sym, Rc<()>)>,
    arms: [(Exp<Sym>, Operands); 2],
}

impl<'ctx> JoinChoice<'ctx> {
    pub(super) fn new<B: BV>(solver: &Solver<'ctx, B>, exp: &Exp<Sym>, ast: &Ast<'ctx>) -> Self {
        let Exp::Ite(condition, left, right) = exp else { panic!("汇合选择属性必须附在 ITE 定义上") };
        assert!(ast.rewrite_kind(DeclKind::ITE));
        let [native, _, _] = ast.rewrite_args().try_into().ok().unwrap();
        let relation = solver.choice_guard(condition).unwrap_or_else(|| native.clone());
        let arms = [left, right].map(|arm| {
            let bindings = match arm.as_ref() {
                Exp::Var(symbol) => vec![(*symbol, solver.decls[symbol].identity())],
                term => term.variables().into_iter().map(|sym| (sym, solver.decls[&sym].identity())).collect(),
            };
            (arm.as_ref().clone(), bindings)
        });
        let guard = match condition.as_ref() {
            Exp::Var(symbol) => Some((*symbol, solver.decls[symbol].identity())),
            _ => None,
        };
        Self { selector: JoinSelector::new(native, relation), guard, arms }
    }
}

#[derive(Default)]
pub(crate) struct BranchSelection<'ctx> {
    known: HashMap<Z3_ast, (Ast<'ctx>, bool)>,
    symbols: HashMap<Sym, Sym>,
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    /// 保存定义时的局部关系。其它运算保持为不透明的原生操作数。
    pub(super) fn choice_relation(&self, exp: &Exp<Sym>, join: bool) -> Option<Ast<'ctx>> {
        use Exp::*;
        let term = |exp: &Exp<Sym>| match exp {
            Var(sym) => {
                let binding = &self.decls[sym];
                binding.choice_relation.clone().or_else(|| Some(self.constant_binding(*sym).unwrap().current_ast()))
            }
            Bits64(bits) => Some(Ast::mk_bv_u64(self.ctx, bits.len(), bits.lower_u64())),
            Bits(bits) => Some(Ast::mk_bv(self.ctx, bits.len().try_into().unwrap(), bits)),
            Bool(truth) => Some(Ast::mk_bool(self.ctx, *truth)),
            _ => self.choice_relation(exp, false),
        };
        let label = |exp: &Exp<Sym>| match exp {
            Bits64(_) | Bits(_) => term(exp),
            Var(sym) => self.decls[sym].choice_relation.clone().filter(|ast| ast.bv_width().is_some()),
            _ => None,
        };
        match exp {
            Var(sym) => self.decls[sym].choice_relation.clone(),
            Not(operand) => Some(term(operand)?.mk_not()),
            And(..) | Or(..) => {
                let mut root = exp;
                let mut spine = Vec::new();
                while let And(left, right) | Or(left, right) = root {
                    spine.push((matches!(root, And(..)), right));
                    root = left;
                }
                let mut ast = term(root)?;
                for (and, right) in spine.into_iter().rev() {
                    let right = term(right)?;
                    ast = if and { ast.mk_and(&right) } else { ast.mk_or(&right) };
                }
                Some(ast)
            }
            Eq(left, right) | Neq(left, right) => {
                let constant = |exp: &Exp<Sym>| matches!(exp, Bits64(_) | Bits(_));
                let (choice, tag) = if constant(right) {
                    (label(left)?, term(right)?)
                } else if constant(left) {
                    (label(right)?, term(left)?)
                } else {
                    return None;
                };
                if choice.bv_width()? != tag.bv_width()? {
                    return None;
                }
                let equal = choice.mk_eq(&tag);
                Some(if matches!(exp, Eq(..)) { equal } else { equal.mk_not() })
            }
            Ite(condition, left, right) if join => Some(term(condition)?.ite(&label(left)?, &label(right)?)),
            _ => None,
        }
    }

    pub(super) fn choice_guard(&self, exp: &Exp<Sym>) -> Option<Ast<'ctx>> {
        match exp {
            Exp::Var(sym) => {
                let binding = &self.decls[sym];
                Some(
                    binding
                        .choice_relation
                        .clone()
                        .unwrap_or_else(|| self.constant_binding(*sym).unwrap().current_ast()),
                )
            }
            _ => self.choice_relation(exp, false),
        }
    }

    pub(super) fn register_join_guard(&self, exp: &Exp<Sym>, ast: &Ast<'ctx>) -> JoinSelector<'ctx> {
        JoinSelector::new(ast.clone(), self.choice_guard(exp).unwrap_or_else(|| ast.clone()))
    }

    pub(crate) fn define_ctor_mismatch(&mut self, tag: Sym, constructor: Name, info: SourceLoc) -> Sym {
        let predicate = Exp::Neq(Box::new(Exp::Var(tag)), Box::new(constructor.to_smt()));
        let result = self.define_const(predicate, info);
        let binding = &self.decls[&tag];
        if self.transaction_depth() == 0 && binding.join_choice.is_some() {
            let origin = (tag, constructor, binding.identity());
            self.decls.get_mut(&result).unwrap().ctor_test = Some(Box::new(origin));
        }
        result
    }

    /// 仅改写查询输入。执行迹保留标签比较，供解包检查复用路径守卫。
    pub(super) fn project_ctor_branch(&mut self, exp: &Exp<Sym>, info: SourceLoc) -> Option<Exp<Sym>> {
        let (guard, mismatch) = dedup::literal(exp)?;
        let (tag, constructor) = self.joined_ctor_test(guard)?;
        let matches = self.project_ctor_match(tag, constructor, info)?;
        Some(if mismatch { Exp::Not(Box::new(matches)) } else { matches })
    }

    pub(crate) fn joined_ctor_test(&self, guard: Sym) -> Option<(Sym, Name)> {
        let (tag, constructor, identity) = self.decls[&guard].ctor_test.as_deref()?;
        self.decls.get(tag).filter(|binding| binding.has_identity(identity)).map(|_| (*tag, *constructor))
    }

    fn project_ctor_match(&mut self, tag: Sym, constructor: Name, info: SourceLoc) -> Option<Exp<Sym>> {
        fn project<B: BV>(
            solver: &mut Solver<B>,
            tag: Sym,
            constructor: Name,
            info: SourceLoc,
            memo: &mut HashMap<Sym, Exp<Sym>>,
            root: bool,
        ) -> Option<Exp<Sym>> {
            use Exp::*;
            if let Some(value) = memo.get(&tag) {
                return Some(value.clone());
            }
            let choice = solver.decls[&tag].join_choice.as_ref()?;
            let (guard, identity) = choice.guard.as_ref()?;
            if !solver.decls.get(guard).is_some_and(|binding| binding.has_identity(identity))
                || choice.arms.iter().any(|(_, bindings)| {
                    bindings
                        .iter()
                        .any(|(sym, id)| !solver.decls.get(sym).is_some_and(|binding| binding.has_identity(id)))
                })
            {
                return None;
            }
            let guard = Var(*guard);
            let arms = choice.arms.each_ref().map(|(value, _)| value.clone());
            let [left, right] = arms.map(|value| match value {
                Bits64(bits) => Bool(Bits64(bits) == constructor.to_smt::<Sym>()),
                Var(child) => project(solver, child, constructor, info, memo, false)
                    .unwrap_or_else(|| Eq(Box::new(Var(child)), Box::new(constructor.to_smt()))),
                other => Eq(Box::new(other), Box::new(constructor.to_smt())),
            });
            // 只在两个标签集合都非空时保留两条带守卫的项。
            let not_guard = || Box::new(Not(Box::new(guard.clone())));
            let value = match (left, right) {
                (left, right) if left == right => left,
                (Bool(true), Bool(false)) => guard,
                (Bool(false), Bool(true)) => *not_guard(),
                (Bool(true), right) => Or(Box::new(guard), Box::new(right)),
                (left, Bool(true)) => Or(not_guard(), Box::new(left)),
                (Bool(false), right) => And(not_guard(), Box::new(right)),
                (left, Bool(false)) => And(Box::new(guard), Box::new(left)),
                (left, right) => {
                    let inactive = And(not_guard(), Box::new(right));
                    Or(Box::new(And(Box::new(guard), Box::new(left))), Box::new(inactive))
                }
            };
            if root {
                return Some(value);
            }
            // 子标签可能被多个合并节点引用，保留共享布尔定义。
            let value = match value {
                Bool(_) | Var(_) | Not(_) => value,
                value => Var(solver.define_const(value, info)),
            };
            memo.insert(tag, value.clone());
            Some(value)
        }

        project(self, tag, constructor, info, &mut HashMap::new(), true)
    }

    pub(crate) fn join_branch_selection(&self, guard: &Exp<Sym>, truth: bool) -> Option<BranchSelection<'ctx>> {
        let selectors = self.ctx.join_selectors.borrow();
        if selectors.is_empty() {
            return None;
        }
        let (root, native_truth) = match dedup::literal(guard) {
            Some((symbol, positive)) => (self.constant_binding(symbol).unwrap().current_ast(), truth == positive),
            None => (self.translate_exp(guard), truth),
        };
        let mut selection = BranchSelection::default();
        selection.infer(&selectors, root.clone(), native_truth);
        if let Some(frozen) = self.choice_guard(guard) {
            if frozen.z3_ast != root.z3_ast || truth != native_truth {
                selection.infer(&selectors, frozen, truth);
            }
        }
        (!selection.known.is_empty()).then_some(selection)
    }

    pub(crate) fn selected_join_guard(&self, symbol: Sym, selection: &BranchSelection<'ctx>) -> Option<bool> {
        self.decls.get(&symbol)?.join_guard.as_ref()?.direction(selection)
    }

    /// 沿分支目标的布尔及标签结构查找已登记的汇合控制守卫。
    pub(super) fn entry_join_guard(&self, target: &Ast<'ctx>) -> Option<Ast<'ctx>> {
        let selectors = self.ctx.join_selectors.borrow();
        if selectors.is_empty() {
            return None;
        }
        let mut pending = vec![target.clone()];
        let mut seen = HashSet::new();
        let mut first = None;
        while let Some(term) = pending.pop() {
            if !seen.insert(term.z3_ast) {
                continue;
            }
            if selectors.contains_key(&term.z3_ast) {
                first.get_or_insert_with(|| term.clone());
            }
            if term.rewrite_kind(DeclKind::ITE) {
                let [guard, yes, no] = term.rewrite_args().try_into().ok().unwrap();
                let (key, _) = without_not(guard.clone(), true);
                if selectors.contains_key(&key.z3_ast) {
                    return Some(guard);
                }
                pending.extend([no, yes]);
                continue;
            }
            if [DeclKind::NOT, DeclKind::AND, DeclKind::OR, DeclKind::EQ]
                .into_iter()
                .any(|kind| term.rewrite_kind(kind))
            {
                pending.extend(term.rewrite_args().into_iter().rev());
            }
        }
        first
    }

    /// 读等式只引用本次可证明的当前数组。历史等式继续引用当时的版本。
    pub(crate) fn select_ram_for_read(&mut self, version: Sym) -> Sym {
        if !self.decls.get(&version).is_some_and(|binding| binding.join_choice.is_some()) {
            return version;
        }
        let mut selection = BranchSelection::default();
        {
            let selectors = self.ctx.join_selectors.borrow();
            for guard in self.transaction_choice_guards.iter().rev().flatten() {
                selection.infer(&selectors, guard.clone(), true);
            }
        }
        self.select_join_symbol(version, &mut selection)
    }

    /// 已选定的数组中，按指定字节序读取能从确定地址的 Store 链直接证明的字节。
    pub(crate) fn concrete_ram_read(
        &mut self,
        version: Sym,
        address: &Exp<Sym>,
        width: u32,
        bytes: u32,
        byte_order: crate::memory::MemoryByteOrder,
    ) -> Option<B> {
        use super::finite_domain::ground::fold_shallow;

        if bytes == 0 || bytes > B::MAX_WIDTH / 8 {
            return None;
        }
        let array = self.constant_binding(version).unwrap().current_ast();
        if !array.rewrite_kind(DeclKind::STORE) {
            return None;
        }
        let address = fold_shallow(&self.translate_exp(address))?;
        let mut value = B::zeros(8 * bytes);
        for offset in 0..bytes {
            let index = if offset == 0 {
                address.clone()
            } else {
                fold_shallow(&address.mk_bvadd(&Ast::mk_bv_u64(self.ctx, width, u64::from(offset))))?
            };
            let mut array = array.clone();
            loop {
                if !array.rewrite_kind(DeclKind::STORE) {
                    return None;
                }
                let [previous, written_index, data] = array.rewrite_args().try_into().ok().unwrap();
                // 地址未定时可能覆盖本次读取，不可越过该写入。
                let written_index = fold_shallow(&written_index)?;
                if index.z3_ast == written_index.z3_ast {
                    let byte = fold_shallow(&data)?.get_numeral_u64().ok()?;
                    value = value.set_slice(
                        8 * byte_order.value_byte_index(offset, bytes),
                        B::from_u8(u8::try_from(byte).unwrap()),
                    );
                    break;
                }
                array = previous;
            }
        }
        Some(value)
    }

    /// 只特化继续帧内的引用。绑定首次化简后仍代表同一个值。
    pub(crate) fn select_join_symbol(&mut self, original: Sym, selection: &mut BranchSelection<'ctx>) -> Sym {
        let mut symbol = original;
        while let Some(choice) = self.decls.get(&symbol).and_then(|binding| binding.join_choice.as_ref()) {
            if let Some(&selected) = selection.symbols.get(&symbol) {
                symbol = selected;
                break;
            }
            let Some(truth) = choice.selector.direction(selection) else { break };
            let (term, frozen) = &choice.arms[usize::from(!truth)];
            if !frozen.iter().all(|(sym, id)| self.decls.get(sym).is_some_and(|binding| binding.has_identity(id))) {
                break;
            }
            if let Exp::Var(selected) = term {
                assert!(selected.as_u32() < symbol.as_u32(), "汇合臂必须先于汇合定义");
                if self.is_sail_bitvector(symbol) && !self.is_sail_bitvector(*selected) {
                    let source = *selected;
                    let selected = self.select_join_symbol(source, selection);
                    symbol = self.define_bitvector(Exp::Var(selected), SourceLoc::unknown());
                    break;
                }
                symbol = *selected;
            } else {
                let term = term.clone();
                let info = SourceLoc::unknown();
                symbol = if self.is_sail_bitvector(symbol) {
                    self.define_bitvector(term, info)
                } else {
                    self.define_const(term, info)
                };
                break;
            }
        }
        selection.symbols.insert(original, symbol);
        symbol
    }
}

impl<'ctx> BranchSelection<'ctx> {
    fn infer(&mut self, selectors: &HashMap<Z3_ast, usize>, root: Ast<'ctx>, truth: bool) {
        let mut seen = HashSet::new();
        let mut comparisons = HashMap::new();
        let mut pending = vec![(root.clone(), truth)];
        while let Some((test, truth)) = pending.pop() {
            let (test, truth) = without_not(test, truth);
            if !seen.insert((test.z3_ast, truth)) {
                continue;
            }
            if selectors.contains_key(&test.z3_ast) {
                self.known.insert(test.z3_ast, (test.clone(), truth));
            }
            match test.rewrite_decl_kind() {
                Some(kind) if (truth && kind == DeclKind::AND as u32) || (!truth && kind == DeclKind::OR as u32) => {
                    pending.extend(test.rewrite_args().into_iter().map(|operand| (operand, truth)));
                }
                Some(kind) if kind == DeclKind::EQ as u32 => {
                    let [left, right] = test.rewrite_args().try_into().ok().unwrap();
                    if right.rewrite_kind(DeclKind::BNUM) && left.bv_width() == right.bv_width() {
                        compare_choice(left, &right, truth, &mut pending, &mut comparisons);
                    } else if left.rewrite_kind(DeclKind::BNUM) && right.bv_width() == left.bv_width() {
                        compare_choice(right, &left, truth, &mut pending, &mut comparisons);
                    }
                }
                _ => {}
            }
        }
    }
}

fn without_not(mut ast: Ast<'_>, mut truth: bool) -> (Ast<'_>, bool) {
    while ast.rewrite_kind(DeclKind::NOT) {
        ast = ast.rewrite_args().pop().unwrap();
        truth = !truth;
    }
    (ast, truth)
}

type Comparisons = HashMap<(Z3_ast, Z3_ast, bool), bool>;

/// 只有所有叶子都排除本次标签比较时，才能排除该子项。不穿过其它数据运算。
fn rejects(node: &Ast<'_>, tag: &Ast<'_>, equal: bool, memo: &mut Comparisons) -> bool {
    let key = (node.z3_ast, tag.z3_ast, equal);
    if let Some(&rejects) = memo.get(&key) {
        return rejects;
    }
    let result = if node.rewrite_kind(DeclKind::BNUM) {
        (node.z3_ast == tag.z3_ast) != equal
    } else if node.rewrite_kind(DeclKind::ITE) {
        let [_, left, right] = node.rewrite_args().try_into().ok().unwrap();
        rejects(&left, tag, equal, memo) && rejects(&right, tag, equal, memo)
    } else {
        false
    };
    memo.insert(key, result);
    result
}

fn compare_choice<'ctx>(
    mut choice: Ast<'ctx>,
    tag: &Ast<'ctx>,
    equal: bool,
    pending: &mut Vec<(Ast<'ctx>, bool)>,
    memo: &mut Comparisons,
) {
    while choice.rewrite_kind(DeclKind::ITE) {
        let [selector, left, right] = choice.rewrite_args().try_into().ok().unwrap();
        match (rejects(&left, tag, equal, memo), rejects(&right, tag, equal, memo)) {
            (false, true) => {
                pending.push((selector, true));
                choice = left;
            }
            (true, false) => {
                pending.push((selector, false));
                choice = right;
            }
            _ => break,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn nested_union_tag_inequality_selects_two_ram_versions_on_success() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let outer = solver.declare_const(Ty::Bool, loc);
        let inner = solver.declare_const(Ty::Bool, loc);
        let enclosing = solver.declare_const(Ty::Bool, loc);
        let a = solver.declare_const(Ty::BitVec(8), loc);
        let b = solver.declare_const(Ty::BitVec(8), loc);
        let ite = |condition, a, b| Exp::Ite(Box::new(Exp::Var(condition)), Box::new(a), Box::new(b));
        let inner_ram = solver.fresh();
        solver.add_join_definition(Def::DefineConst(inner_ram, ite(inner, Exp::Var(a), Exp::Var(b))), false, loc);
        let outer_ram = solver.fresh();
        solver.add_join_definition(
            Def::DefineConst(outer_ram, ite(outer, Exp::Var(inner_ram), Exp::Var(a))),
            false,
            loc,
        );
        let tag = |tag| smtlib::bits64(tag, 32);
        let inner_tags = solver.define_const(ite(inner, tag(2288), tag(2289)), loc);
        let not_outer = solver.define_const(Exp::Not(Box::new(Exp::Var(outer))), loc);
        let tags = solver.define_const(ite(not_outer, tag(2288), Exp::Var(inner_tags)), loc);
        let success = solver.define_const(Exp::Neq(Box::new(Exp::Var(tags)), Box::new(tag(2288))), loc);

        assert_eq!(solver.structural_bool(&Exp::Var(success)), None);
        let guard = Exp::And(Box::new(Exp::Var(enclosing)), Box::new(Exp::Var(success)));
        let mut selection = solver.join_branch_selection(&guard, true).expect("成功方向确定了两层选择器");
        assert_eq!(solver.select_join_symbol(outer_ram, &mut selection), b);
        assert!(solver.join_branch_selection(&Exp::Var(success), false).is_none());
    }

    #[test]
    fn merge_cond_specialize_tag_relation_survives_first_read_and_checkpoint() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let replay_ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let a = solver.declare_const(Ty::Bool, loc);
        let b = solver.declare_const(Ty::Bool, loc);
        let old = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8))), loc);
        let payload = solver.declare_bitvector(8, loc);
        let address = smtlib::bits64(0x1000, 64);
        let write = solver.define_const(
            Exp::Store(Box::new(Exp::Var(old)), Box::new(address.clone()), Box::new(Exp::Var(payload))),
            loc,
        );
        let ite = |guard, yes, no| Exp::Ite(Box::new(guard), Box::new(yes), Box::new(no));
        let merge = |solver: &mut Solver<B64>, guard, yes, no| {
            let result = solver.fresh();
            solver.add_join_definition(Def::DefineConst(result, ite(Exp::Var(guard), yes, no)), false, loc);
            result
        };
        let inner_ram = merge(&mut solver, b, Exp::Var(old), Exp::Var(write));
        let ram = merge(&mut solver, a, Exp::Var(inner_ram), Exp::Var(old));
        let tag = |id| smtlib::bits64(id, 32);
        let inner_tag = merge(&mut solver, b, tag(2288), tag(2289));
        let outer_tag = merge(&mut solver, a, Exp::Var(inner_tag), tag(2288));
        let tag_copy = solver.define_const(Exp::Var(outer_tag), loc);
        let success = solver.define_const(Exp::Neq(Box::new(Exp::Var(tag_copy)), Box::new(tag(2288))), loc);
        let point = checkpoint(&mut solver);
        let mut replay = Solver::<B64>::from_checkpoint(&replay_ctx, point);
        for solver in [&mut solver, &mut replay] {
            let guard = Exp::Var(success);
            let transaction = solver.start_transaction_with_guard(Some(guard.clone()));
            let before = path_smt_stats().solver_checks;
            let mut selected = solver.join_branch_selection(&guard, true).expect("成功标签决定两个方向");
            assert_eq!(solver.select_join_symbol(ram, &mut selected), write);
            assert_eq!(solver.select_ram_for_read(ram), write);
            assert_eq!(path_smt_stats().solver_checks - before, 0);
            let mut memory = crate::memory::Memory::<B64>::new();
            crate::memory::install_seq_memory(&mut memory, 64, solver, false);
            memory.set_ram_version(ram);
            let updated = memory
                .read(Val::Unit, Val::Bits(B64::new(0x1000, 64)), Val::I128(1), solver, false, ReadOpts::default())
                .unwrap();
            let Val::Symbolic(read) = updated else { panic!("顺序 RAM 返回符号字节") };
            let addr = Exp::Bvadd(Box::new(address.clone()), Box::new(Exp::ZeroExtend(56, Box::new(Exp::Var(read)))));
            assert!(solver.transaction_events.iter().any(|event| matches!(event.as_ref(),
                Event::Smt(Def::Assert(Exp::Eq(left, right)), ..) if left.as_ref() == &Exp::Var(read)
                    && matches!(right.as_ref(), Exp::Select(base, _) if base.as_ref() == &Exp::Var(write))
            )));
            let read = Exp::Var(read);
            assert!(solver
                .check_sat_with(&Exp::Neq(Box::new(read), Box::new(Exp::Var(payload))), loc)
                .is_unsat()
                .unwrap());
            assert!(solver
                .check_sat_with(&Exp::Eq(Box::new(Exp::Var(payload)), Box::new(smtlib::bits64(7, 8))), loc)
                .is_sat()
                .unwrap());
            let input = Exp::Eq(Box::new(Exp::Var(payload)), Box::new(smtlib::bits64(7, 8)));
            let wrong_address = Exp::Neq(Box::new(addr), Box::new(smtlib::bits64(0x1007, 64)));
            assert!(solver
                .check_sat_with(&Exp::And(Box::new(input), Box::new(wrong_address)), loc)
                .is_unsat()
                .unwrap());
            // 事务安装条件后重绑守卫，不改变已经进入的作用域。
            solver.add(Def::DefineConst(success, Exp::Bool(false)));
            assert_eq!(solver.select_ram_for_read(ram), write);
            solver.rollback_transaction(transaction);
            assert_eq!(solver.select_ram_for_read(ram), ram);
            assert!(solver.join_branch_selection(&guard, false).is_none());
        }
    }

    #[test]
    fn merge_cond_specialize_ignores_rebound_join_arms() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let guard = solver.declare_const(Ty::Bool, loc);
        let original = solver.declare_const(Ty::BitVec(8), loc);
        let output = solver.fresh();
        solver.add_join_definition(
            Def::DefineConst(
                output,
                Exp::Ite(Box::new(Exp::Var(guard)), Box::new(Exp::Var(original)), Box::new(smtlib::bits64(91, 8))),
            ),
            false,
            loc,
        );
        let tx = solver.start_transaction();
        solver.add(Def::DefineConst(original, smtlib::bits64(27, 8)));
        let mut selected = solver.join_branch_selection(&Exp::Var(guard), true).unwrap();
        assert_eq!(solver.select_join_symbol(output, &mut selected), output);
        solver.rollback_transaction(tx);
        let mut selected = solver.join_branch_selection(&Exp::Var(guard), true).unwrap();
        assert_eq!(solver.select_join_symbol(output, &mut selected), original);
    }
}
