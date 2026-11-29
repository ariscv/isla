//! 常量绑定保存定义时的表达式，首次取值时化简并保留结果。
use super::{finite_domain::ground, Ast, Context, Name, Sym, Z3_ast, Z3_dec_ref, Z3_get_sort, Z3_inc_ref, Z3_sort};
use crate::executor::program_control::stopping;
use std::cell::{Cell, OnceCell};
use std::rc::Rc;

pub(super) struct ConstBinding<'ctx> {
    ctx: &'ctx Context,
    value: Cell<Z3_ast>,
    pending: Cell<bool>,
    replay_ast: Option<Ast<'ctx>>,
    identity: OnceCell<Rc<()>>,
    pub(super) choice_relation: Option<Ast<'ctx>>,
    pub(super) join_guard: Option<Rc<super::join_selection::JoinSelector<'ctx>>>,
    pub(super) join_choice: Option<Rc<super::join_selection::JoinChoice<'ctx>>>,
    pub(super) ctor_test: Option<Box<(Sym, Name, Rc<()>)>>,
}

impl<'ctx> ConstBinding<'ctx> {
    pub(super) fn new(value: Ast<'ctx>, pending: bool, keep_replay: bool) -> Self {
        let replay_ast = keep_replay.then(|| value.clone());
        // 定义时仅折叠已可确定的浅层值。复杂表达式仍在首次消费时化简。
        let folded = (pending && value.ctx.has_unbounded_rewriting()).then(|| ground::fold_shallow(&value)).flatten();
        let pending = pending && folded.is_none();
        let value = folded.unwrap_or(value);
        let binding = Self {
            ctx: value.ctx,
            value: Cell::new(value.z3_ast),
            pending: Cell::new(pending),
            replay_ast,
            identity: OnceCell::new(),
            choice_relation: None,
            join_guard: None,
            join_choice: None,
            ctor_test: None,
        };
        // 将 AST 引用移交给绑定，保存点移动绑定时也一并移交。
        std::mem::forget(value);
        binding
    }

    pub(super) fn identity(&self) -> Rc<()> {
        Rc::clone(self.identity.get_or_init(|| Rc::new(())))
    }

    pub(super) fn has_identity(&self, identity: &Rc<()>) -> bool {
        self.identity.get().is_some_and(|current| Rc::ptr_eq(current, identity))
    }

    pub(super) fn raw_ast(&self) -> Ast<'ctx> {
        self.replay_ast.clone().unwrap_or_else(|| self.current_ast())
    }

    pub(super) fn current_ast(&self) -> Ast<'ctx> {
        let z3_ast = self.value.get();
        // 绑定与调用方各自持有一个引用，化简可以独立替换任一引用。
        unsafe { Z3_inc_ref(self.ctx.z3_ctx, z3_ast) };
        Ast { ctx: self.ctx, z3_ast }
    }

    // 只写回已证明与原生首次化简同形的布尔字面量。取反属于调用者，
    // 原始重放表达式和已消费过的复杂残余各自保留原来的结构。
    pub(super) fn known_boolean(&self, current: &Ast<'ctx>) -> Option<bool> {
        if let Some(value) = current.get_bool_value() {
            return Some(value);
        }
        if !self.pending.get() {
            return None;
        }
        let truth = current.boolean_constant_rewrite()?;
        if stopping() {
            return None;
        }
        self.store_first_read(&Ast::mk_bool(self.ctx, truth));
        Some(truth)
    }

    fn store_first_read(&self, ast: &Ast<'ctx>) {
        unsafe {
            Z3_inc_ref(self.ctx.z3_ctx, ast.z3_ast);
            Z3_dec_ref(self.ctx.z3_ctx, self.value.replace(ast.z3_ast));
        }
        self.pending.set(false);
    }

    pub(super) fn ast(&self) -> Ast<'ctx> {
        let mut ast = self.current_ast();
        if !self.pending.get() || stopping() {
            return ast;
        }
        let choice = ast.simplify_terminal_choice();
        if choice.is_none() && (stopping() || !ast.simplify_small()) {
            return ast;
        }
        if stopping() {
            return self.current_ast();
        }
        let ast = choice.unwrap_or(ast);
        self.store_first_read(&ast);
        ast
    }

    pub(super) fn sort(&self) -> Z3_sort {
        // Z3 sort 由绑定持有的 AST 保活，化简不会改变 sort。
        unsafe { Z3_get_sort(self.ctx.z3_ctx, self.value.get()) }
    }
}

impl Drop for ConstBinding<'_> {
    fn drop(&mut self) {
        unsafe { Z3_dec_ref(self.ctx.z3_ctx, self.value.get()) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::executor::program_control::{CheckScope, ProgramControl};
    use crate::smt::{configure_tastic, Config, Tactic};
    use std::time::{Duration, Instant};

    #[test]
    fn branch_read_writes_proven_literal_but_keeps_the_replay_expression() {
        use crate::bitvector::b64::B64;
        use crate::smt::{Exp, Solver, SourceLoc, Ty, AST_SIMPLIFY_CALLS};
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let open = solver.translate_exp(&Exp::Var(sym));
        let raw = open.mk_or(&Ast::mk_bool(&ctx, true));
        let assigned = solver.fresh();
        solver.bind_constant(assigned, ConstBinding::new(raw.clone(), true, true));
        let before = AST_SIMPLIFY_CALLS.get();
        assert_eq!(solver.branch_structural_bool(&Exp::Not(Box::new(Exp::Var(assigned)))), Some(false));
        let binding = &solver.decls[&assigned];
        assert_eq!(binding.raw_ast().z3_ast, raw.z3_ast);
        assert_eq!(binding.current_ast().get_bool_value(), Some(true));
        assert_eq!(binding.ast().get_bool_value(), Some(true));
        assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0);
    }

    #[test]
    fn literal_binding_is_ready_at_definition_time() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let value = Ast::mk_bv_u64(&ctx, 8, 10);
        let raw = value.mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 0));
        let binding = ConstBinding::new(raw.clone(), true, true);
        assert!(!binding.pending.get());
        assert_eq!(binding.raw_ast().z3_ast, raw.z3_ast);
        assert_eq!(binding.ast().z3_ast, value.z3_ast);
    }
    #[test]
    fn stopped_first_read_keeps_original_binding_pending() {
        const NAME: &str = "smt::const_binding::tests::stopped_first_read_keeps_original_binding_pending";
        const CHILD: &str = "ISLA_TEST_STOPPED_FIRST_READ_CHILD";
        if std::env::var_os(CHILD).is_none() {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", NAME, "--nocapture"])
                .env(CHILD, "1")
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            return;
        }

        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let guard = Ast::mk_bool(&ctx, true).mk_not();
        let one = Ast::mk_bv_u64(&ctx, 8, 1);
        let zero = Ast::mk_bv_u64(&ctx, 8, 0);
        let choice = guard.ite(&one, &zero);
        let sum = one.mk_bvadd(&one).mk_bvadd(&zero);
        let [terminal, native] = [&choice, &sum].map(|ast| ConstBinding::new(ast.clone(), true, true));

        {
            let mut control = ProgramControl::install();
            control.set_timeout(Instant::now() - Duration::from_secs(1), Duration::from_millis(1));
            let _scope = CheckScope::enter(true);
            for (binding, raw) in [(&terminal, &choice), (&native, &sum)] {
                assert!(binding.pending.get());
                assert_eq!(binding.ast().z3_ast, raw.z3_ast);
                assert_eq!(binding.value.get(), raw.z3_ast);
                assert!(binding.pending.get());
            }
        }

        assert_eq!(terminal.ast().z3_ast, zero.z3_ast);
        assert_eq!(native.ast().get_numeral_u64().unwrap(), 2);
        assert!(!terminal.pending.get() && !native.pending.get());
    }
}
