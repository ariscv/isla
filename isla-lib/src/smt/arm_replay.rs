//! B 臂的私有求解器复用不可变入口，正文仍由既有事务处理。
use super::*;

const ASSERTIONS_PER_SCOPE: usize = 128;
// 迟滞保留 16–32 条查询假设，避免每次追加或回滚一条断言就修改原生作用域。
const RETAINED_ASSUMPTIONS: usize = 16;

#[derive(Clone, Copy, Default)]
struct Mark {
    declarations: usize,
    assertions: usize,
    join_selectors: usize,
    enum_next: u32,
    floating_point: bool,
}

pub(crate) struct ArmReplay<'ctx, B> {
    solver: Solver<'ctx, B>,
    marks: Vec<Mark>,
    undo: Vec<DeclarationUndo<'ctx>>,
}

#[derive(Default)]
pub(super) struct ArmEntryZ3Sync<'ctx> {
    desired: Vec<EntryAssertion<'ctx>>,
    pub(super) join_selectors: join_selection::EntrySelectorGuards<'ctx>,
    pub(super) replaying: bool,
    /// 每个原生作用域的起始断言偏移。回滚最多重装一个保留片段的 AST。
    scopes: RefCell<Vec<usize>>,
    installed: Cell<usize>,
    /// 自上次同步以来，各次重放仍共同保留的断言数。
    common_prefix: Cell<usize>,
    pub(super) dirty: Cell<bool>,
}

struct EntryAssertion<'ctx> {
    ctx: &'ctx Context,
    exp: Exp<Sym>,
    ast: Cell<Z3_ast>,
    rebindings: Vec<EntryRebinding<'ctx>>,
}

#[derive(Clone)]
pub(super) enum EntryRebinding<'ctx> {
    Constant(Sym, Ast<'ctx>),
    Function(Sym, FuncDecl<'ctx>),
}

impl<'ctx> EntryAssertion<'ctx> {
    fn cached_ast(&self) -> Ast<'ctx> {
        let z3_ast = self.ast.get();
        assert!(!z3_ast.is_null(), "必须先翻译入口断言");
        unsafe { Z3_inc_ref(self.ctx.z3_ctx, z3_ast) };
        Ast { ctx: self.ctx, z3_ast }
    }
}

impl Drop for EntryAssertion<'_> {
    fn drop(&mut self) {
        let z3_ast = self.ast.get();
        if !z3_ast.is_null() {
            unsafe { Z3_dec_ref(self.ctx.z3_ctx, z3_ast) };
        }
    }
}

impl<'ctx> ArmEntryZ3Sync<'ctx> {
    pub(super) fn installed_assertions(&self) -> impl Iterator<Item = Z3_ast> + '_ {
        assert!(!self.dirty.get(), "必须同步入口断言后再读取已安装断言");
        self.desired[..self.installed.get()].iter().map(|entry| entry.ast.get())
    }

    /// 入口假设直接借用当前快照的后缀，重放后必须重新同步才能读取。
    pub(super) fn assumptions(&self) -> impl ExactSizeIterator<Item = Ast<'ctx>> + '_ {
        assert!(!self.dirty.get(), "必须同步入口断言后再收集查询假设");
        self.desired[self.installed.get()..].iter().map(EntryAssertion::cached_ast)
    }
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(super) fn defer_arm_entry_assertion(&mut self, exp: &Exp<Sym>) {
        self.note_arm_entry_expression(exp);
        self.arm_entry_z3.desired.push(EntryAssertion {
            ctx: self.ctx,
            exp: exp.clone(),
            ast: Cell::new(std::ptr::null_mut()),
            rebindings: Vec::new(),
        });
    }

    fn translate_entry_assertion(&self, entry: &EntryAssertion<'ctx>) -> Z3_ast {
        if entry.ast.get().is_null() {
            #[cfg(test)]
            ARM_ENTRY_ASSERT_TRANSLATIONS.set(ARM_ENTRY_ASSERT_TRANSLATIONS.get() + 1);
            let ast = self.translate_exp_with_rebindings(&entry.exp, true, &entry.rebindings);
            entry.ast.set(ast.z3_ast);
            std::mem::forget(ast);
        }
        entry.ast.get()
    }

    pub(super) fn observe_arm_entry_assertions(&self) -> Vec<Ast<'ctx>> {
        self.arm_entry_z3
            .desired
            .iter()
            .map(|entry| {
                self.translate_entry_assertion(entry);
                entry.cached_ast()
            })
            .collect()
    }

    /// 改绑前冻结直接依赖旧声明的定义。入口断言只保留被覆盖的操作数。
    pub(super) fn freeze_arm_entry_binding(&mut self, symbol: Sym, function: bool) {
        if !self.arm_entry_z3.replaying && self.arm_body_enums.is_none() {
            return;
        }
        let references = |exp: &Exp<Sym>| match exp {
            Exp::Var(sym) => !function && *sym == symbol,
            Exp::App(sym, ..) => function && *sym == symbol,
            _ => false,
        };
        for (&sym, binding) in &self.decls {
            if binding.is_deferred() && binding.deferred_exp().subexpressions().any(references) {
                self.translate_deferred_bindings(sym);
            }
        }
        self.freeze_join_metadata(symbol, references, !function);
        let needs_binding = |entry: &EntryAssertion<'ctx>| {
            entry.ast.get().is_null()
                && !entry.rebindings.iter().any(|binding| match binding {
                    EntryRebinding::Constant(sym, _) => !function && *sym == symbol,
                    EntryRebinding::Function(sym, _) => function && *sym == symbol,
                })
                && entry.exp.subexpressions().any(references)
        };
        let Some(first) = self.arm_entry_z3.desired.iter().position(needs_binding) else { return };
        let binding = if function {
            EntryRebinding::Function(symbol, self.func_decls[&symbol].clone())
        } else {
            EntryRebinding::Constant(symbol, self.constant_binding(symbol).unwrap().raw_ast())
        };
        for entry in self.arm_entry_z3.desired[first..].iter_mut().filter(|entry| needs_binding(entry)) {
            entry.rebindings.push(binding.clone());
        }
    }

    pub(super) fn sync_arm_entry_z3(&self) {
        let entry = &self.arm_entry_z3;
        if !entry.dirty.get() {
            return;
        }
        assert!(self.transaction_condition_scopes.iter().all(Option::is_some), "同步入口断言前不能叠加原生事务作用域");

        let ctx = self.ctx.z3_ctx;
        let native = self.z3_solver;
        let mut installed = entry.installed.get();
        let common_prefix = entry.common_prefix.get();
        let mut scopes = entry.scopes.borrow_mut();
        let total = entry.desired.len();
        unsafe {
            let old_scopes = scopes.len();
            assert_eq!(Z3_solver_get_num_scopes(ctx, native) as usize, old_scopes);
            if SMT_CONFIG.get().unwrap().tactic == Tactic::Default {
                // 入口是整个臂共用的路径前提。放在基础层，使增量核心在进入
                // 正文作用域前就能预处理它。回退已安装断言时由 restore 换掉求解器。
                assert!(installed <= common_prefix, "回退默认求解器的入口前提后必须更换求解器");
                for assertion in &entry.desired[installed..] {
                    Z3_solver_assert(ctx, native, self.translate_entry_assertion(assertion));
                }
                installed = total;
            } else {
                while installed > common_prefix {
                    installed = scopes.pop().expect("回滚入口断言必须有原生作用域");
                }
                let pop = old_scopes - scopes.len();
                if pop > 0 {
                    Z3_solver_pop(ctx, native, pop.try_into().unwrap());
                }
            }
            if total - installed > 2 * RETAINED_ASSUMPTIONS {
                let stable_end = total - RETAINED_ASSUMPTIONS;
                while installed < stable_end {
                    if scopes.last().is_none_or(|start| installed - start == ASSERTIONS_PER_SCOPE) {
                        scopes.push(installed);
                        Z3_solver_push(ctx, native);
                    }
                    let end = (scopes.last().unwrap() + ASSERTIONS_PER_SCOPE).min(stable_end);
                    for assertion in &entry.desired[installed..end] {
                        let ast = self.translate_entry_assertion(assertion);
                        Z3_solver_assert(ctx, native, ast);
                    }
                    installed = end;
                }
            }
        }
        for assertion in &entry.desired[installed..] {
            self.translate_entry_assertion(assertion);
        }
        entry.installed.set(installed);
        entry.common_prefix.set(installed);
        entry.dirty.set(false);
    }
}

impl<B> Trace<B> {
    fn arm_event_count(&self) -> usize {
        self.head_prefix.as_ref().map_or(0, |prefix| prefix.events.len()) + self.local_len()
    }

    fn common_arm_events(&self, other: &Self) -> usize {
        if std::ptr::eq(self, other) {
            return self.arm_event_count();
        }
        let shared_head = match (&self.head_prefix, &other.head_prefix) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            (None, None) => true,
            _ => false,
        };
        if !shared_head {
            return self.head_events().zip(other.head_events()).take_while(|(a, b)| std::ptr::eq(*a, *b)).count();
        }
        let prefix = self.head_prefix.as_ref().map_or(0, |prefix| prefix.events.len());
        let shared_projection = match (&self.projected, &other.projected) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            (None, None) => true,
            _ => false,
        };
        if shared_projection {
            // 封存后重接的段仍可按事件身份重用回放前缀。
            let (left, right) = (self.head_slice(), other.head_slice());
            let shared = if std::ptr::eq(left, right) {
                left.len()
            } else {
                left.iter().zip(right).take_while(|(a, b)| std::ptr::eq(*a, *b)).count()
            };
            return prefix + self.projected.as_ref().map_or(0, |s| s.len) + shared;
        }
        prefix + self.local_events().zip(other.local_events()).take_while(|(a, b)| std::ptr::eq(*a, *b)).count()
    }
}

impl<B> Checkpoint<B> {
    /// 调度时只看共享的已冻结迹链。实际恢复还会比较最后一段的事件身份。
    pub(crate) fn shared_arm_depth(&self, other: &Self) -> usize {
        let (mut a, mut b) = (&self.trace, &other.trace);
        let (mut an, mut bn) = (self.num, other.num);
        while an > bn {
            a = &a.as_ref().as_ref().unwrap().tail;
            an -= 1;
        }
        while bn > an {
            b = &b.as_ref().as_ref().unwrap().tail;
            bn -= 1;
        }
        while an > 0 && !Arc::ptr_eq(a, b) {
            a = &a.as_ref().as_ref().unwrap().tail;
            b = &b.as_ref().as_ref().unwrap().tail;
            an -= 1;
        }
        an
    }
}

impl<'ctx, B: BV> ArmReplay<'ctx, B> {
    pub(crate) fn new(ctx: &'ctx Context) -> Self {
        Self { solver: Solver::new(ctx), marks: Vec::new(), undo: Vec::new() }
    }

    pub(crate) fn options(&self) -> (SolverOptions, bool) {
        self.solver.arm_context_options()
    }

    pub(crate) fn restore(&mut self, point: Checkpoint<B>) -> (&mut Solver<'ctx, B>, usize) {
        // SMT 性能图带跨事件边。保留该编译选项的完整图和原计数行为。
        if cfg!(feature = "smtperf") {
            let events = std::iter::successors(point.trace.as_ref().as_ref(), |t| t.tail.as_ref().as_ref())
                .map(Trace::arm_event_count)
                .sum();
            self.solver = Solver::from_arm_checkpoint(self.solver.ctx, point);
            self.solver.arm_body_enums = Some(Vec::new());
            return (&mut self.solver, events);
        }

        let old_tail = Arc::clone(&self.solver.trace.tail);
        let mut old: Vec<_> = std::iter::successors(old_tail.as_ref().as_ref(), |t| t.tail.as_ref().as_ref()).collect();
        let mut new: Vec<_> =
            std::iter::successors(point.trace.as_ref().as_ref(), |t| t.tail.as_ref().as_ref()).collect();
        old.reverse();
        new.reverse();
        assert_eq!(old.len(), self.solver.trace.checkpoints);
        assert_eq!(new.len(), point.num);
        let (mut segment, mut offset, mut common) = (0, 0, 0);
        for (a, b) in old.iter().zip(&new) {
            offset = a.common_arm_events(b);
            common += offset;
            if offset != a.arm_event_count() || offset != b.arm_event_count() {
                break;
            }
            segment += 1;
            offset = 0;
        }
        let mark = common.checked_sub(1).map_or_else(Mark::default, |index| self.marks[index]);
        let solver = &mut self.solver;
        assert!(solver.trace.head.is_empty());
        assert!(solver.declaration_undo.is_empty() && solver.savepoints.is_empty());
        solver.declaration_undo = std::mem::take(&mut self.undo);
        solver.rewind_declarations(mark.declarations);
        if common < self.marks.len() {
            if let Some(prefix) = &mut solver.finite_prefix {
                prefix.rewind(
                    segment,
                    offset,
                    old.iter().enumerate().skip(segment).rev().flat_map(|(index, trace)| {
                        let start = if segment == index { offset } else { 0 };
                        let end = trace.arm_event_count();
                        trace
                            .head_events()
                            .rev()
                            .take(end - start)
                            .enumerate()
                            .map(move |(i, e)| (index, end - 1 - i, e))
                    }),
                );
            }
        }
        self.marks.truncate(common);
        solver.arm_entry_z3.desired.truncate(mark.assertions);
        solver.arm_entry_z3.join_selectors.truncate(mark.join_selectors);
        solver.asserts_since_check = mark.assertions;
        solver.floating_point_seen.set(mark.floating_point);
        solver.next_var = mark.enum_next;
        solver.knowledge = dedup::Knowledge::default();
        let generation = &solver.ctx.arm_entry_generation;
        generation.set(generation.get().checked_add(1).expect("臂入口重放代次溢出"));
        solver.replay_mode = ReplayMode::ArmEntry;
        solver.arm_entry_z3.replaying = true;
        let trace_events = new.last().copied().map(finite_domain::TraceEvents::new);
        for (index, trace) in new.iter().enumerate().skip(segment) {
            let start = if index == segment { offset } else { 0 };
            for (i, event) in trace.head_events().enumerate().skip(start) {
                solver.add_event_internal(event);
                if let Some(prefix) = &mut solver.finite_prefix {
                    prefix.push(index, i, event, trace_events.as_ref().unwrap(), &[]);
                }
                self.marks.push(Mark {
                    declarations: solver.declaration_undo.len(),
                    assertions: solver.arm_entry_z3.desired.len(),
                    join_selectors: solver.arm_entry_z3.join_selectors.len(),
                    enum_next: solver.next_var,
                    floating_point: solver.floating_point_seen.get(),
                });
            }
        }
        drop(trace_events);
        solver.replay_mode = ReplayMode::None;
        self.undo = std::mem::take(&mut solver.declaration_undo);
        let entry = &mut solver.arm_entry_z3;
        entry.replaying = false;
        entry.common_prefix.set(entry.common_prefix.get().min(mark.assertions));
        let config = SMT_CONFIG.get().unwrap();
        if config.tactic == Tactic::Default && entry.installed.get() > entry.common_prefix.get() {
            assert!(entry.scopes.borrow().is_empty() && solver.native_assertions.is_empty());
            let ctx = solver.ctx.z3_ctx;
            // Z3_solver_reset 会无锁改写进程级配置。换掉求解器，仍在首次同步时安装入口 AST。
            unsafe {
                Z3_solver_dec_ref(ctx, solver.z3_solver);
                solver.z3_solver = new_z3_solver(
                    ctx,
                    config.tactic.as_c_str(),
                    solver.seed.value().map(|seed| (config.seed_param, seed)),
                );
            }
            entry.installed.set(0);
            entry.common_prefix.set(0);
        }
        entry.dirty.set(true);

        solver.trace.checkpoints = point.num;
        solver.trace.tail = point.trace;
        solver.next_var = point.next_var;
        solver.arm_entry_end = point.next_var;
        solver.cycles = point.cycles;
        solver.arm_body_enums = Some(Vec::new());
        (solver, self.marks.len() - common)
    }

    pub(crate) fn finish(&mut self) {
        let solver = &mut self.solver;
        assert!(solver.savepoints.is_empty() && solver.declaration_undo.is_empty());
        solver.arm_entry_end = 0;
        for name in solver.arm_body_enums.take().expect("必须先恢复入口") {
            solver.enums.enums.remove(&name).unwrap().dec_refs(solver.ctx.z3_ctx);
        }
        // 正文创建的枚举可在事务内共享，退出 B 后只保留入口可见的枚举。
        solver.detach_committed_events();
        solver.trace.head.clear();
        solver.trace.event_guards.clear();
        solver.clear_stashed_model();
        solver.last_check_sat = false;
        solver.shadow_witnesses = witness_shadow::Bank::new(solver.ctx);
        solver.loop_exit_witness = None;
        if let Some(prefix) = &mut solver.finite_prefix {
            prefix.invalidate_candidates();
        }
    }
}
