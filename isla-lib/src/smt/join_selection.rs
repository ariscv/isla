//! 沿已选分支的原生布尔结构推导汇合选择，不进行可满足性查询。
use super::*;

pub(super) struct JoinChoice<'ctx> {
    selector: Ast<'ctx>,
    arms: [(Exp<Sym>, Ast<'ctx>); 2],
}

impl<'ctx> JoinChoice<'ctx> {
    pub(super) fn new(exp: &Exp<Sym>, ast: &Ast<'ctx>) -> Self {
        let Exp::Ite(_, left, right) = exp else { panic!("汇合选择属性必须附在 ITE 定义上") };
        assert!(ast.rewrite_kind(DeclKind::ITE));
        let [selector, a, b] = ast.rewrite_args().try_into().ok().unwrap();
        *ast.ctx.join_selectors.borrow_mut().entry(selector.z3_ast).or_default() += 1;
        Self { selector, arms: [(left.as_ref().clone(), a), (right.as_ref().clone(), b)] }
    }
}

impl Drop for JoinChoice<'_> {
    fn drop(&mut self) {
        let mut selectors = self.selector.ctx.join_selectors.borrow_mut();
        let count = selectors.get_mut(&self.selector.z3_ast).unwrap();
        *count -= 1;
        if *count == 0 {
            selectors.remove(&self.selector.z3_ast);
        }
    }
}

pub(crate) struct BranchSelection<'ctx> {
    known: HashMap<Z3_ast, (Ast<'ctx>, bool)>,
    symbols: HashMap<Sym, Sym>,
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(crate) fn join_branch_selection(&self, guard: &Exp<Sym>, truth: bool) -> Option<BranchSelection<'ctx>> {
        if self.ctx.join_selectors.borrow().is_empty() {
            return None;
        }
        let mut known = HashMap::new();
        let mut seen = HashSet::new();
        let (root, truth) = match dedup::literal(guard) {
            Some((symbol, positive)) => (self.decls[&symbol].current_ast(), truth == positive),
            None => (self.translate_exp(guard), truth),
        };
        let mut pending = vec![(root.clone(), truth)];
        let selectors = self.ctx.join_selectors.borrow();
        while let Some((test, truth)) = pending.pop() {
            if !seen.insert((test.z3_ast, truth)) {
                continue;
            }
            if selectors.contains_key(&test.z3_ast) {
                known.insert(test.z3_ast, (test.clone(), truth));
            }
            match test.rewrite_decl_kind() {
                Some(kind) if kind == DeclKind::NOT as u32 => {
                    let [operand] = test.rewrite_args().try_into().ok().unwrap();
                    pending.push((operand, !truth));
                }
                Some(kind) if (truth && kind == DeclKind::AND as u32) || (!truth && kind == DeclKind::OR as u32) => {
                    pending.extend(test.rewrite_args().into_iter().map(|operand| (operand, truth)));
                }
                Some(kind) if kind == DeclKind::EQ as u32 => {
                    let [left, right] = test.rewrite_args().try_into().ok().unwrap();
                    if right.rewrite_kind(DeclKind::BNUM) {
                        compare_choice(left, &right, truth, &mut pending);
                    } else if left.rewrite_kind(DeclKind::BNUM) {
                        compare_choice(right, &left, truth, &mut pending);
                    }
                }
                _ => {}
            }
        }
        (!known.is_empty()).then(|| BranchSelection { known, symbols: HashMap::new() })
    }

    /// 保持已发布定义和断言。只把执行状态里的引用换成原臂的现用符号，
    /// 或为选中的常量／表达式新建定义。
    pub(crate) fn select_join_symbol(&mut self, original: Sym, selection: &mut BranchSelection<'ctx>) -> Sym {
        let mut symbol = original;
        while let Some(choice) = self.decls.get(&symbol).and_then(|binding| binding.join_choice.as_ref()) {
            if let Some(&selected) = selection.symbols.get(&symbol) {
                symbol = selected;
                break;
            }
            let Some((_, truth)) = selection.known.get(&choice.selector.z3_ast) else { break };
            let (term, frozen) = &choice.arms[usize::from(!truth)];
            // 重绑定可改变符号编号的含义，却不会改变旧 ITE 捕获的表达式。
            // 只有当前操作数仍代表定义时捕获的值，才能改变状态引用。
            if let Exp::Var(selected) = term {
                let binding = &self.decls[selected];
                if binding.raw_ast().z3_ast != frozen.z3_ast && binding.current_ast().z3_ast != frozen.z3_ast {
                    break;
                }
                assert!(selected.as_u32() < symbol.as_u32(), "汇合臂必须先于汇合定义");
                if self.is_sail_bitvector(symbol) && !self.is_sail_bitvector(*selected) {
                    let selected = *selected;
                    symbol = self.define_bitvector(Exp::Var(selected), SourceLoc::unknown());
                    break;
                }
                symbol = *selected;
            } else {
                if self.translate_exp(term).z3_ast != frozen.z3_ast {
                    break;
                }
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

/// 常量标签比较只有一个 ITE 臂可能满足所取方向时，才推出选择器。
fn compare_choice<'ctx>(mut choice: Ast<'ctx>, tag: &Ast<'ctx>, equal: bool, pending: &mut Vec<(Ast<'ctx>, bool)>) {
    while choice.rewrite_kind(DeclKind::ITE) {
        let [selector, left, right] = choice.rewrite_args().try_into().ok().unwrap();
        let rejects = |node: &Ast<'ctx>| node.rewrite_kind(DeclKind::BNUM) && (node.z3_ast == tag.z3_ast) != equal;
        match (rejects(&left), rejects(&right)) {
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
}
