//! 常量绑定保存定义时的表达式，首次取值时化简并保留结果。
use super::{
    arm_replay::{EntryExp, EntryRebinding},
    join_selection::JoinMetadata,
};
use super::{
    finite_domain::ground, Ast, Context, Exp, Name, Solver, Sym, Z3_ast, Z3_dec_ref, Z3_get_sort, Z3_inc_ref, Z3_sort,
};
use crate::bitvector::BV;
use crate::executor::program_control::stopping;
use std::cell::{Cell, OnceCell, Ref, RefCell};
use std::rc::Rc;

pub(super) struct ConstBinding<'ctx> {
    ctx: &'ctx Context,
    // 绑定对 value 和 replay_ast 中的每个互异非空指针持有一份 Z3 引用。同址时共享这份引用。
    value: Cell<Z3_ast>,
    pending: Cell<bool>,
    replay_ast: Cell<Z3_ast>,
    first_read_generation: Cell<usize>,
    deferred_exp: RefCell<Option<EntryExp>>,
    replay_rebinding: Option<Box<EntryRebinding<'ctx>>>,
    identity: OnceCell<Rc<()>>,
    pub(super) join: JoinMetadata<'ctx>,
    pub(super) ctor_test: Option<Box<(Sym, Name, Rc<()>)>>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<ConstBinding<'_>>() == 128);

impl<'ctx> ConstBinding<'ctx> {
    fn empty(ctx: &'ctx Context) -> Self {
        Self {
            ctx,
            value: Cell::new(std::ptr::null_mut()),
            pending: Cell::new(false),
            replay_ast: Cell::new(std::ptr::null_mut()),
            first_read_generation: Cell::new(0),
            deferred_exp: RefCell::new(None),
            replay_rebinding: None,
            identity: OnceCell::new(),
            join: JoinMetadata::default(),
            ctor_test: None,
        }
    }

    pub(super) fn new(value: Ast<'ctx>, pending: bool, keep_replay: bool) -> Self {
        let binding = Self::empty(value.ctx);
        binding.initialize(value, pending, keep_replay);
        binding
    }

    pub(super) fn deferred(ctx: &'ctx Context, exp: EntryExp, rebinding: Option<EntryRebinding<'ctx>>) -> Self {
        let mut binding = Self::empty(ctx);
        *binding.deferred_exp.get_mut() = Some(exp);
        binding.replay_rebinding = rebinding.map(Box::new);
        binding
    }

    pub(super) fn is_deferred(&self) -> bool {
        self.value.get().is_null()
    }

    pub(super) fn deferred_exp(&self) -> Ref<'_, Exp<Sym>> {
        Ref::map(self.deferred_exp.borrow(), |exp| exp.as_deref().expect("待翻译绑定必须保存定义表达式"))
    }

    pub(super) fn initialize(&self, value: Ast<'ctx>, pending: bool, keep_replay: bool) {
        assert!(self.is_deferred(), "绑定只能初始化一次");
        self.deferred_exp.borrow_mut().take();
        // 定义时仅折叠已可确定的浅层值。复杂表达式仍在首次消费时化简。
        let folded = (pending && value.ctx.has_unbounded_rewriting()).then(|| ground::fold_shallow(&value)).flatten();
        self.pending.set(pending && folded.is_none());
        if keep_replay {
            self.replay_ast.set(value.z3_ast);
        }
        // 将 AST 引用移交给绑定，保存点移动绑定时也一并移交。
        if let Some(folded_ast) = folded {
            self.value.set(folded_ast.z3_ast);
            if keep_replay && folded_ast.z3_ast != value.z3_ast {
                std::mem::forget(value);
            }
            std::mem::forget(folded_ast);
        } else {
            self.value.set(value.z3_ast);
            std::mem::forget(value);
        }
    }

    pub(super) fn identity(&self) -> Rc<()> {
        Rc::clone(self.identity.get_or_init(|| Rc::new(())))
    }

    pub(super) fn has_identity(&self, identity: &Rc<()>) -> bool {
        self.identity.get().is_some_and(|current| Rc::ptr_eq(current, identity))
    }

    pub(super) fn raw_ast(&self) -> Ast<'ctx> {
        let z3_ast = self.replay_ast.get();
        if z3_ast.is_null() {
            return self.current_ast();
        }
        unsafe { Z3_inc_ref(self.ctx.z3_ctx, z3_ast) };
        Ast { ctx: self.ctx, z3_ast }
    }

    pub(super) fn current_ast(&self) -> Ast<'ctx> {
        let z3_ast = self.value.get();
        assert!(!z3_ast.is_null(), "读取当前 AST 前必须翻译定义");
        // 绑定与调用方各自持有一个引用，化简可以独立替换任一引用。
        unsafe { Z3_inc_ref(self.ctx.z3_ctx, z3_ast) };
        Ast { ctx: self.ctx, z3_ast }
    }

    pub(super) fn entry_choice_ast(&self, generation: usize) -> Ast<'ctx> {
        // 同一入口恢复期间原生定义只读原始 AST，首次化简发生在随后的臂正文。
        // 共用前缀已在更早的臂中化简时，后续入口按当时的当前 AST 构造选择关系。
        if self.first_read_generation.get() >= generation {
            return self.raw_ast();
        }
        self.current_ast()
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
        let previous = self.value.get();
        let replay = self.replay_ast.get();
        if !replay.is_null() {
            debug_assert_eq!(previous, replay);
            self.first_read_generation.set(self.ctx.arm_entry_generation.get());
        }
        if ast.z3_ast != previous {
            unsafe { Z3_inc_ref(self.ctx.z3_ctx, ast.z3_ast) };
            self.value.set(ast.z3_ast);
            if previous != replay {
                unsafe { Z3_dec_ref(self.ctx.z3_ctx, previous) };
            }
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
        let z3_ast = self.value.get();
        assert!(!z3_ast.is_null(), "读取 sort 前必须翻译定义");
        unsafe { Z3_get_sort(self.ctx.z3_ctx, z3_ast) }
    }
}

impl Drop for ConstBinding<'_> {
    fn drop(&mut self) {
        #[cfg(test)]
        if self.deferred_exp.get_mut().is_some() {
            super::ARM_ENTRY_UNTRANSLATED_DROPS.set(super::ARM_ENTRY_UNTRANSLATED_DROPS.get() + 1);
        }
        let value = self.value.get();
        let replay = self.replay_ast.get();
        if !value.is_null() {
            unsafe { Z3_dec_ref(self.ctx.z3_ctx, value) };
        }
        if !replay.is_null() && replay != value {
            unsafe { Z3_dec_ref(self.ctx.z3_ctx, replay) };
        }
    }
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    /// AST 消费者通过这里取得绑定。只读取身份或选择关系时可直接访问符号表。
    pub(super) fn constant_binding(&self, sym: Sym) -> Option<&ConstBinding<'ctx>> {
        let binding = self.decls.get(&sym)?;
        if binding.is_deferred() {
            self.translate_deferred_bindings(sym);
        }
        Some(binding)
    }

    pub(super) fn translate_deferred_bindings(&self, sym: Sym) {
        // 定义只引用此前出现的符号。父定义翻译时，操作数已经由此栈翻译完毕。
        let mut pending = vec![(sym, false)];
        while let Some((sym, ready)) = pending.pop() {
            let binding = &self.decls[&sym];
            if !binding.is_deferred() {
                continue;
            }
            if ready {
                let rebindings = binding.replay_rebinding.as_deref().map_or(&[][..], std::slice::from_ref);
                let ast = self.translate_exp_with_rebindings(&binding.deferred_exp(), true, rebindings);
                binding.initialize(ast, true, true);
                #[cfg(test)]
                super::ARM_ENTRY_CONST_TRANSLATIONS.set(super::ARM_ENTRY_CONST_TRANSLATIONS.get() + 1);
            } else {
                pending.push((sym, true));
                pending.extend(binding.deferred_exp().subexpressions().filter_map(|exp| match exp {
                    Exp::Var(dep) if *dep != sym && self.decls[dep].is_deferred() => Some((*dep, false)),
                    _ => None,
                }));
            }
        }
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
    fn shared_value_and_replay_ast_lifecycle() {
        use crate::bitvector::b64::B64;

        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);

        let literal = ConstBinding::new(bv(7), true, true);
        assert!(!literal.pending.get());
        assert_eq!(literal.raw_ast().z3_ast, bv(7).z3_ast);
        assert_eq!(literal.current_ast().z3_ast, literal.raw_ast().z3_ast);
        drop(literal);

        let folded = ConstBinding::new(bv(4).mk_bvadd(&bv(5)), true, true);
        assert!(!folded.pending.get());
        assert_eq!(folded.raw_ast().z3_ast, bv(4).mk_bvadd(&bv(5)).z3_ast);
        assert_eq!(folded.current_ast().z3_ast, bv(9).z3_ast);
        assert_ne!(folded.current_ast().z3_ast, folded.raw_ast().z3_ast);
        let folded_raw = folded.raw_ast();
        let folded_value = folded.current_ast();
        drop(folded);
        assert_eq!(folded_raw.z3_ast, bv(4).mk_bvadd(&bv(5)).z3_ast);
        assert_eq!(folded_value.get_numeral_u64().unwrap(), 9);

        let same_sum = || bv(10).mk_bvadd(&bv(11)).mk_bvadd(&bv(12));
        let same = ConstBinding::new(same_sum(), true, true);
        assert!(same.pending.get());
        let same_value = same.current_ast();
        ctx.arm_entry_generation.set(1);
        same.store_first_read(&same_value);
        assert!(!same.pending.get());
        assert_eq!(same.first_read_generation.get(), 1);
        assert_eq!(same.raw_ast().z3_ast, same_sum().z3_ast);
        assert_eq!(same.current_ast().z3_ast, same_value.z3_ast);
        drop(same_value);
        drop(same);

        let raw_sum = || bv(1).mk_bvadd(&bv(1)).mk_bvadd(&bv(1));
        let binding = ConstBinding::new(raw_sum(), true, true);
        assert!(binding.pending.get());
        assert_eq!(binding.raw_ast().z3_ast, raw_sum().z3_ast);
        assert_eq!(binding.current_ast().z3_ast, binding.raw_ast().z3_ast);
        assert_eq!(binding.ast().get_numeral_u64().unwrap(), 3);
        assert!(!binding.pending.get());
        assert_eq!(binding.first_read_generation.get(), 1);
        assert_eq!(binding.entry_choice_ast(1).z3_ast, raw_sum().z3_ast);
        assert_eq!(binding.entry_choice_ast(2).z3_ast, bv(3).z3_ast);

        let mut solver = Solver::<B64>::new(&ctx);
        let sym = solver.fresh();
        solver.bind_constant(sym, binding);
        let tx = solver.start_transaction();
        solver.bind_constant(sym, ConstBinding::new(bv(13).mk_bvadd(&bv(4)), true, false));
        let rebound = &solver.decls[&sym];
        assert_eq!(rebound.raw_ast().z3_ast, bv(17).z3_ast);
        assert_eq!(rebound.current_ast().z3_ast, rebound.raw_ast().z3_ast);
        let rebound_raw = rebound.raw_ast();
        let rebound_value = rebound.current_ast();
        solver.rollback_transaction(tx);
        assert_eq!(rebound_raw.get_numeral_u64().unwrap(), 17);
        assert_eq!(rebound_value.get_numeral_u64().unwrap(), 17);
        let restored = &solver.decls[&sym];
        assert_eq!(restored.raw_ast().z3_ast, raw_sum().z3_ast);
        assert_eq!(restored.current_ast().z3_ast, bv(3).z3_ast);
        let restored_raw = restored.raw_ast();
        let restored_value = restored.current_ast();
        drop(solver);
        assert_eq!(restored_raw.z3_ast, raw_sum().z3_ast);
        assert_eq!(restored_value.get_numeral_u64().unwrap(), 3);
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
