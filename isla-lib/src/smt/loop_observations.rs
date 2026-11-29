//! 只读度量当前执行点的选择与活动前提。观测不向求解器加入断言。
use super::*;
use crate::executor::stats::loop_observations::ReadChoices;
use std::collections::BTreeMap;

impl<B: BV> Solver<'_, B> {
    /// 仅读取已有绑定，避免普通表达式翻译触发首次化简或修改求解器的查询状态。
    fn observation_term(&self, exp: &Exp<Sym>, depth: u8) -> Option<Ast<'_>> {
        let depth = depth.checked_sub(1)?;
        Some(match exp {
            Exp::Var(sym) => self.decls.get(sym)?.current_ast(),
            Exp::Bits(bits) => Ast::mk_bv(self.ctx, bits.len().try_into().unwrap(), bits),
            Exp::Bits64(bits) => Ast::mk_bv_u64(self.ctx, bits.len(), bits.lower_u64()),
            Exp::Bool(value) => Ast::mk_bool(self.ctx, *value),
            Exp::Not(value) => self.observation_term(value, depth)?.mk_not(),
            Exp::And(left, right) => self.observation_term(left, depth)?.mk_and(&self.observation_term(right, depth)?),
            Exp::Or(left, right) => self.observation_term(left, depth)?.mk_or(&self.observation_term(right, depth)?),
            Exp::Eq(left, right) => self.observation_term(left, depth)?.mk_eq(&self.observation_term(right, depth)?),
            Exp::Neq(left, right) => {
                self.observation_term(left, depth)?.mk_eq(&self.observation_term(right, depth)?).mk_not()
            }
            Exp::Select(left, right) => {
                self.observation_term(left, depth)?.mk_select(&self.observation_term(right, depth)?)
            }
            Exp::Concat(left, right) => {
                self.observation_term(left, depth)?.mk_concat(&self.observation_term(right, depth)?)
            }
            Exp::Bvadd(left, right) => {
                self.observation_term(left, depth)?.mk_bvadd(&self.observation_term(right, depth)?)
            }
            _ => return None,
        })
    }

    fn observation_assertions(&self) -> (Vec<Ast<'_>>, bool) {
        let ctx = self.ctx.z3_ctx;
        let mut roots = unsafe {
            let assertions = Z3_solver_get_assertions(ctx, self.z3_solver);
            Z3_ast_vector_inc_ref(ctx, assertions);
            let roots = (0..Z3_ast_vector_size(ctx, assertions))
                .map(|i| {
                    let z3_ast = Z3_ast_vector_get(ctx, assertions, i);
                    Z3_inc_ref(ctx, z3_ast);
                    Ast { ctx: self.ctx, z3_ast }
                })
                .collect::<Vec<_>>();
            Z3_ast_vector_dec_ref(ctx, assertions);
            roots
        };
        roots.extend(self.arm_entry_assumptions.iter().cloned());
        roots.extend(self.transaction_condition_scopes.iter().flatten().cloned());
        let mut complete = true;
        for event in self.transaction_events.iter().map(Arc::as_ref) {
            if let Event::Smt(Def::Assert(exp), ..) = event {
                match self.observation_term(exp, 64) {
                    Some(ast) => roots.push(ast),
                    None => complete = false,
                }
            }
        }
        (roots, complete)
    }

    pub(crate) fn observe_path_assertions(
        &self,
        registers: impl Iterator<Item = (String, Sym)>,
    ) -> Option<serde_json::Value> {
        let (roots, complete) = self.observation_assertions();
        if !complete {
            return None;
        }
        let mut pending: Vec<_> =
            roots.iter().filter(|ast| ast.get_bool_value() != Some(true)).map(|ast| ast.z3_ast).collect();
        let (nodes, truncated) = unsafe { self.profile_ast_nodes(pending.iter().copied().collect()) };
        if truncated {
            return None;
        }
        let ctx = self.ctx.z3_ctx;
        let mut atoms = Vec::new();
        pending.reverse();
        while let Some(node) = pending.pop() {
            unsafe {
                if Z3_get_bool_value(ctx, node) == Z3_L_TRUE {
                    continue;
                }
                if let Some((app, kind)) = application(ctx, node) {
                    if kind == DeclKind::AND as u32 {
                        pending.extend((0..Z3_get_app_num_args(ctx, app)).rev().map(|i| Z3_get_app_arg(ctx, app, i)));
                        continue;
                    }
                }
                atoms.push(CStr::from_ptr(Z3_ast_to_string(ctx, node)).to_string_lossy().into_owned());
            }
        }
        let inputs: BTreeMap<_, _> = registers
            .filter_map(|(name, sym)| {
                let ast = self.decls.get(&sym)?.current_ast();
                let width = ast.bv_width()?;
                // 输入须是自由位向量。不能把读值、常量或计算式当作预期守卫的输入。
                unsafe {
                    let (app, _) = application(ctx, ast.z3_ast)?;
                    let decl = Z3_get_app_decl(ctx, app);
                    let symbol = Z3_get_decl_name(ctx, decl);
                    if Z3_get_app_num_args(ctx, app) != 0 || Z3_get_symbol_kind(ctx, symbol) != SymbolKind::Int {
                        return None;
                    }
                    let term = CStr::from_ptr(Z3_ast_to_string(ctx, ast.z3_ast)).to_string_lossy().into_owned();
                    Some((name, serde_json::json!({"term":term,"width":width})))
                }
            })
            .collect();
        let roots: Vec<_> = roots.iter().map(|ast| ast.z3_ast).collect();
        let query = self.query_from_assertions(&roots);
        let text = unsafe { CStr::from_ptr(Z3_solver_to_string(ctx, query.z3_solver)).to_string_lossy() };
        let declarations = text.split_once("(assert ").map_or(text.as_ref(), |(decls, _)| decls);
        Some(serde_json::json!({"atoms":atoms,"declarations":declarations,"inputs":inputs,"dag_nodes":nodes.max(1)}))
    }

    /// 只统计真实的访存执行，回放、事务导入和事件重排仍走通用事件入口。
    pub(crate) fn add_memory_read_event(&mut self, event: Event<B>) {
        if crate::executor::stats::loop_observations::enabled() {
            let Event::ReadMem { address, value, .. } = &event else { unreachable!() };
            crate::executor::stats::loop_observations::record_read(self.observe_read_choices(address, value));
        }
        self.add_event(event);
    }

    pub(super) fn observe_read_choices(&self, address: &Val<B>, value: &Val<B>) -> ReadChoices {
        let mut symbols = address.symbolic_variables();
        value.collect_symbolic_variables(&mut symbols);
        if symbols.is_empty() {
            return ReadChoices::default();
        }

        let (roots, mut complete) = self.observation_assertions();
        let ctx = self.ctx.z3_ctx;
        let mut pending: Vec<_> = roots.iter().map(|ast| ast.z3_ast).collect();
        let mut facts = HashSet::new();
        let mut equations = Vec::new();
        let mut visited = HashSet::new();
        while let Some(node) = pending.pop() {
            if !visited.insert(node) {
                continue;
            }
            if visited.len() > 100_000 {
                complete = false;
                break;
            }
            unsafe {
                if Z3_get_bool_value(ctx, node) != Z3_L_UNDEF {
                    continue;
                }
                facts.insert(unsigned_condition(ctx, node));
                if let Some((app, kind)) = application(ctx, node) {
                    if kind == DeclKind::AND as u32 {
                        push_children(ctx, app, &mut pending);
                        continue;
                    }
                    if kind == DeclKind::EQ as u32 {
                        equations.push((Z3_get_app_arg(ctx, app, 0), Z3_get_app_arg(ctx, app, 1)));
                    }
                }
            }
        }

        let values: Vec<_> =
            symbols.iter().filter_map(|sym| self.decls.get(sym).map(|binding| binding.current_ast())).collect();
        complete &= values.len() == symbols.len();
        let roots_set: HashSet<_> = values.iter().map(|ast| ast.z3_ast).collect();
        let mut pending: Vec<_> = roots_set.iter().copied().collect();

        // 顺序 RAM 的 ReadMem 返回新符号；读值在同一执行点由等式绑定到数组 Select。
        // 只展开直接关联此读地址或数据的等式，排除其他读写和路径约束中的选择。
        for (left, right) in equations {
            if roots_set.contains(&left) {
                pending.push(right);
            }
            if roots_set.contains(&right) {
                pending.push(left);
            }
        }
        let mut seen = HashSet::new();
        let mut counts = ReadChoices {
            symbolic: true,
            explicit_conditions: !facts.is_empty(),
            incomplete: !complete,
            ..Default::default()
        };
        let detail = crate::executor::stats::merge_diagnostics::detail_enabled();
        while let Some(node) = pending.pop() {
            if !seen.insert(node) {
                continue;
            }
            if seen.len() > 100_000 {
                counts.incomplete = true;
                break;
            }
            unsafe {
                if let Some((app, kind)) = application(ctx, node) {
                    if kind == DeclKind::ITE as u32 {
                        let selector = Z3_get_app_arg(ctx, app, 0);
                        counts.ites += 1;
                        if detail {
                            crate::log::json_detail("", || {
                                let text = |arg| {
                                    CStr::from_ptr(Z3_ast_to_string(ctx, Z3_get_app_arg(ctx, app, arg)))
                                        .to_string_lossy()
                                        .into_owned()
                                };
                                serde_json::json!({"kind":"read_ite", "condition":text(0), "then":text(1), "else":text(2)})
                            });
                        }
                        if Z3_get_bool_value(ctx, selector) != Z3_L_UNDEF
                            || facts.contains(&unsigned_condition(ctx, selector))
                        {
                            counts.decided += 1;
                        }
                    }
                    push_children(ctx, app, &mut pending);
                }
            }
        }
        counts
    }
}

unsafe fn application(ctx: Z3_context, node: Z3_ast) -> Option<(Z3_app, u32)> {
    (Z3_get_ast_kind(ctx, node) == AstKind::App).then(|| {
        let app = Z3_to_app(ctx, node);
        (app, rewrite::decl_kind_raw(ctx, Z3_get_app_decl(ctx, app)))
    })
}

unsafe fn unsigned_condition(ctx: Z3_context, mut node: Z3_ast) -> Z3_ast {
    while let Some((app, kind)) = application(ctx, node) {
        if kind != DeclKind::NOT as u32 {
            break;
        }
        node = Z3_get_app_arg(ctx, app, 0);
    }
    node
}

unsafe fn push_children(ctx: Z3_context, app: Z3_app, pending: &mut Vec<Z3_ast>) {
    pending.extend((0..Z3_get_app_num_args(ctx, app)).map(|i| Z3_get_app_arg(ctx, app, i)));
}

#[cfg(test)]
#[path = "loop_observations_tests.rs"]
mod tests;
