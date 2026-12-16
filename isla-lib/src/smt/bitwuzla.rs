//! 在共享 DAG 上直译。直译和模型恢复只在持有 Z3 上下文的线程执行。
mod aligned;
pub(super) use aligned::alignment;
mod ffi;
use self::ffi::*;
use super::{decl_kind, rewrite, sat, witness_shadow, z3_timeout, Ast, Context, SmtError};
use crate::source_loc::SourceLoc;
use crate::timeout::SmtOperation;
use ahash::AHashMap;
use std::ffi::CStr;
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Instant;
use z3_sys::*;

#[cfg(test)]
thread_local! {
    pub(super) static TEST_SESSIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TEST_MODEL_RELEASES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static TEST_START_SEARCH: std::cell::Cell<Option<std::sync::mpsc::Receiver<()>>> = const { std::cell::Cell::new(None) };
    pub(super) static TEST_AFTER_PROBE: std::cell::Cell<Option<std::sync::mpsc::Sender<()>>> = const { std::cell::Cell::new(None) };
}

struct Session {
    tm: *mut Manager,
    options: *mut Options,
    solver: *mut ffi::Solver,
    interrupt: Arc<Interrupt>,
    translated: Translation,
}

#[derive(Clone, Default)]
struct Translation {
    sorts: AHashMap<Z3_sort, Sort>,
    functions: AHashMap<Z3_func_decl, Term>,
    terms: AHashMap<Z3_ast, Term>,
    applications: Vec<Z3_ast>,
    bounds: Vec<Z3_ast>,
}

impl Drop for Session {
    fn drop(&mut self) {
        unsafe {
            bitwuzla_delete(self.solver);
            bitwuzla_options_delete(self.options);
            // 删除管理器会一并释放所有导出的项和排序。
            bitwuzla_term_manager_delete(self.tm);
        }
    }
}

// 原式求解完成只撤销本次试探，不触发程序停止，也不改变逻辑查询的截止时间。
thread_local! {
    static EXACT_DONE: std::cell::RefCell<Option<Arc<AtomicBool>>> = const { std::cell::RefCell::new(None) };
}

pub(super) fn exact_done() -> bool {
    EXACT_DONE.with_borrow(|state| state.as_ref().is_some_and(|flag| flag.load(Ordering::Acquire)))
}

// 永久层只保留当前求解器中确实出现的公共断言，持有根节点以固定整张 DAG 的指针身份。
pub(super) struct Prefix<'ctx> {
    session: Session,
    roots: Vec<Ast<'ctx>>,
    seed: Option<u32>,
    retired: usize,
}

// 等值试片与整式各自保留一份会话，禁止将试取的相等关系带到整式或守卫证明。
pub(super) struct Trial<'ctx> {
    pub stable: Vec<Ast<'ctx>>,
    pub cache: std::cell::Cell<Option<Prefix<'ctx>>>,
}

struct Interrupt {
    until: Option<Instant>,
    cancel: Option<Arc<AtomicBool>>,
}

impl Interrupt {
    unsafe fn register(self, solver: *mut ffi::Solver) -> Arc<Self> {
        let state = Arc::new(self);
        bitwuzla_set_termination_callback(solver, Self::terminate, Arc::as_ptr(&state).cast_mut().cast());
        state
    }

    fn stopped(&self) -> bool {
        sat::interrupted(self.until) || self.cancel.as_ref().is_some_and(|flag| flag.load(Ordering::Relaxed))
    }

    unsafe extern "C" fn terminate(state: *mut std::ffi::c_void) -> i32 {
        let interrupt = &*state.cast::<Self>();
        let until = ptr::from_ref(&interrupt.until).cast_mut().cast();
        (sat::terminate(until) != 0 || interrupt.cancel.as_ref().is_some_and(|flag| flag.load(Ordering::Relaxed)))
            .into()
    }
}

// 作用域线程仅独占调用一次 check_sat，不操作 Z3 对象，也不释放原生会话。
struct Search<'a>(&'a mut *mut ffi::Solver);
unsafe impl Send for Search<'_> {}

impl Search<'_> {
    unsafe fn solve(self) -> u32 {
        bitwuzla_check_sat(*self.0)
    }
}

pub(super) unsafe fn check(
    query: &sat::Lowering<'_>,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    until: Option<Instant>,
    seed: Option<u32>,
) -> Z3_lbool {
    let interrupt = Interrupt { until, cancel: EXACT_DONE.with_borrow(Clone::clone) };
    let z3 = query.ctx.z3_ctx;
    let assertions = sat::AstVector::retain(z3, Z3_solver_get_assertions(z3, solver));
    let roots = (0..Z3_ast_vector_size(z3, assertions.1))
        .map(|i| Z3_ast_vector_get(z3, assertions.1, i))
        .chain(assumptions.iter().copied());
    if let Some(trial) = &query.trial {
        let stable = trial.stable.iter().map(|term| term.z3_ast);
        let Some((prefix, permanent)) = Prefix::prepare(query, trial.cache.take(), stable, roots.collect(), interrupt)
        else {
            return Z3_L_UNDEF;
        };
        let result = bitwuzla_check_sat(prefix.session.solver);
        let answer = finish(query, &prefix.session, result, &prefix.session.interrupt);
        if answer != Z3_L_UNDEF {
            trial.cache.set(prefix.retract(permanent));
        }
        return answer;
    }
    let mut session = Session::new(seed, interrupt);
    if !session.assert_roots(z3, roots.clone()) {
        return Z3_L_UNDEF;
    }
    if session.interrupt.cancel.is_none()
        && query.timeout.get().is_none()
        && session.translated.bounds.len() >= super::query::MIN_DAG_NODES
    {
        if let Some(permit) = super::query::HEAVY_QUERIES.try_acquire() {
            let result = aligned::compete(query, &mut session, &roots.collect::<Vec<_>>());
            drop(permit);
            return result;
        }
    }
    let result = bitwuzla_check_sat(session.solver);
    finish(query, &session, result, &session.interrupt)
}

pub(super) enum Outcome<T> {
    Probe(T),
    Exact(Z3_lbool),
}

/// 整式与试探使用相互独立的求解器。试探无结论时等待已经在运行的整式，不重新启动。
pub(super) unsafe fn compete<'ctx, T>(
    query: &sat::Lowering<'ctx>,
    cache: &mut Option<Prefix<'ctx>>,
    stable: &[Z3_ast],
    solver: Z3_solver,
    until: Instant,
    info: SourceLoc,
    run: impl FnOnce() -> Result<Option<T>, SmtError>,
) -> Result<Outcome<T>, SmtError> {
    use crate::executor::program_control;
    let start = Instant::now();
    let cancel = Arc::new(AtomicBool::new(false));
    let interrupt = Interrupt { until: Some(until), cancel: Some(cancel.clone()) };
    let z3 = query.ctx.z3_ctx;
    let assertions = sat::AstVector::retain(z3, Z3_solver_get_assertions(z3, solver));
    let roots: Vec<_> =
        (0..Z3_ast_vector_size(z3, assertions.1)).map(|i| Z3_ast_vector_get(z3, assertions.1, i)).collect();
    let Some((mut prefix, permanent)) =
        Prefix::prepare(query, cache.take(), stable.iter().copied(), roots.clone(), interrupt)
    else {
        return Ok(Outcome::Exact(Z3_L_UNDEF));
    };
    // 增量作用域会把公共断言和目标分开预处理。大查询借用空闲额度，另用独立会话
    // 一次断言原式的完整合取。两者使用相同的截止时间，均不得加入试片等式。
    // 只有作用域两侧都贡献了子图时，整式预处理才有机会利用额外的跨层关系。
    let nodes = prefix.session.translated.terms.len();
    let permit = (nodes >= super::query::MIN_DAG_NODES && (1..nodes).contains(&permanent.terms.len()))
        .then(|| super::query::HEAVY_QUERIES.try_acquire())
        .flatten();
    let mut whole = None;
    if permit.is_some() {
        let conjunction =
            witness_shadow::owned_ast(query.ctx, Z3_mk_and(z3, roots.len().try_into().unwrap(), roots.as_ptr()));
        let mut session = Session::new(query.seed, Interrupt { until: Some(until), cancel: Some(cancel.clone()) });
        if !session.assert_roots(z3, std::iter::once(conjunction.z3_ast)) {
            return Ok(Outcome::Exact(Z3_L_UNDEF));
        }
        whole = Some((session, conjunction));
    }
    let checks = program_control::checks_enabled();
    let searches = std::iter::once(Search(&mut prefix.session.solver))
        .chain(whole.as_mut().map(|(session, _)| Search(&mut session.solver)));
    #[cfg(test)]
    let mut start_search = TEST_START_SEARCH.take();
    let (probe, (winner, result, finished)) = std::thread::scope(|scope| {
        let done = Arc::new(AtomicBool::new(false));
        let mut workers = Vec::new();
        for (index, search) in searches.enumerate() {
            let signal = done.clone();
            let stop_peer = cancel.clone();
            let interrupt_probe = z3_timeout::probe_interrupt();
            #[cfg(test)]
            let start_search = start_search.take();
            workers.push(scope.spawn(move || {
                let _checks = program_control::CheckScope::enter(checks);
                #[cfg(test)]
                if let Some(start_search) = start_search {
                    start_search.recv_timeout(std::time::Duration::from_secs(5)).unwrap();
                }
                z3_timeout::count_native_check();
                let result = search.solve();
                let finished = Instant::now();
                if matches!(result, BITWUZLA_SAT | BITWUZLA_UNSAT)
                    && finished < until
                    && !signal.swap(true, Ordering::AcqRel)
                {
                    stop_peer.store(true, Ordering::Release);
                    interrupt_probe();
                }
                (index, result, finished)
            }));
        }
        // 提前返回、异常展开和正常完成都必须在离开作用域之前撤销另一侧。
        struct Reset(Arc<AtomicBool>);
        impl Drop for Reset {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Relaxed);
                EXACT_DONE.take();
            }
        }
        let reset = Reset(cancel);
        assert!(EXACT_DONE.replace(Some(done)).is_none());
        let probe = run();
        #[cfg(test)]
        if let Some(release) = TEST_AFTER_PROBE.take() {
            release.send(()).unwrap();
        }
        if !matches!(probe, Ok(None)) {
            reset.0.store(true, Ordering::Relaxed);
        }
        // 取消的会话可能先返回 UNKNOWN。只从实际得到结论的会话恢复模型。
        let winner = workers
            .into_iter()
            .map(|worker| {
                let answer @ (_, _, finished) = worker.join().expect("Bitwuzla 整式查询线程异常退出");
                z3_timeout::record_path_smt_call(SmtOperation::CheckSat, info, finished - start, finished >= until);
                answer
            })
            .min_by_key(|&(_, result, finished)| (result == BITWUZLA_UNKNOWN, finished))
            .unwrap();
        (probe, winner)
    });
    if program_control::stopping() {
        return Err(SmtError::ProgramStopped);
    }
    match probe {
        Ok(Some(answer)) => return Ok(Outcome::Probe(answer)),
        Ok(None) => (),
        Err(SmtError::Z3Timeout(_)) if finished < until && matches!(result, BITWUZLA_SAT | BITWUZLA_UNSAT) => (),
        Err(error) => return Err(error),
    }
    // 已经 join，撤销标记只用于中止未完成的搜索。
    let session = if winner == 0 { &prefix.session } else { &whole.as_ref().unwrap().0 };
    let answer = finish(query, session, result, &Interrupt { until: Some(until), cancel: None });
    if winner == 0 && answer != Z3_L_UNDEF {
        *cache = prefix.retract(permanent);
    }
    Ok(Outcome::Exact(answer))
}

impl<'ctx> Prefix<'ctx> {
    unsafe fn prepare(
        query: &sat::Lowering<'ctx>,
        cache: Option<Self>,
        stable: impl Iterator<Item = Z3_ast>,
        roots: Vec<Z3_ast>,
        interrupt: Interrupt,
    ) -> Option<(Self, Translation)> {
        let z3 = query.ctx.z3_ctx;
        // 只以实际入求解器的断言为准。被收窄或重新编码的项即使来源相同也不跨次复用。
        let mut base: ahash::AHashSet<_> = stable.collect();
        let current: ahash::AHashSet<_> = roots.iter().copied().collect();
        base.retain(|term| current.contains(term));
        let mut prefix = match cache
            .filter(|old| old.seed == query.seed && old.roots.iter().all(|term| base.contains(&term.z3_ast)))
        {
            Some(mut old) => {
                old.session.interrupt = interrupt.register(old.session.solver);
                old
            }
            None => {
                Prefix { session: Session::new(query.seed, interrupt), roots: Vec::new(), seed: query.seed, retired: 0 }
            }
        };
        let session = &mut prefix.session;
        let known: ahash::AHashSet<_> = prefix.roots.iter().map(|term| term.z3_ast).collect();
        let added = roots.iter().copied().filter(|term| base.contains(term) && !known.contains(term));
        if !session.assert_roots(z3, added.clone()) {
            return None;
        }
        prefix.roots.extend(added.map(|term| witness_shadow::owned_ast(query.ctx, term)));
        let permanent = session.translated.clone();
        bitwuzla_push(session.solver, 1);
        if !session.assert_roots(z3, roots.into_iter().filter(|term| !base.contains(term))) {
            return None;
        }
        Some((prefix, permanent))
    }

    unsafe fn retract(mut self, permanent: Translation) -> Option<Self> {
        // 先提取模型再撤销目标。原生管理器保留导出项，累积的临时 DAG 超过活跃 DAG 时释放整个会话。
        let session = &mut self.session;
        self.retired += session.translated.terms.len() - permanent.terms.len();
        if self.roots.is_empty() || self.retired > session.translated.terms.len() {
            return None;
        }
        bitwuzla_pop(session.solver, 1);
        session.translated = permanent;
        Some(self)
    }
}

impl Session {
    unsafe fn new(seed: Option<u32>, interrupt: Interrupt) -> Self {
        #[cfg(test)]
        TEST_SESSIONS.set(TEST_SESSIONS.get() + 1);
        let tm = bitwuzla_term_manager_new();
        let options = bitwuzla_options_new();
        bitwuzla_set_option(options, BITWUZLA_OPT_PRODUCE_MODELS, 1);
        if let Some(seed) = seed {
            bitwuzla_set_option(options, BITWUZLA_OPT_SEED, u64::from(seed));
        }
        let solver = bitwuzla_new(tm, options);
        Session { tm, options, solver, interrupt: interrupt.register(solver), translated: Translation::default() }
    }

    unsafe fn assert_roots(&mut self, z3: Z3_context, roots: impl Iterator<Item = Z3_ast>) -> bool {
        let mut pending = Vec::new();
        let mut args = Vec::new();
        for root in roots {
            pending.push((root, false));
            while let Some((node, ready)) = pending.pop() {
                if self.interrupt.stopped() {
                    return false;
                }
                if self.translated.terms.contains_key(&node) {
                    continue;
                }
                let (app, kind) = rewrite::application(z3, node).expect("Bitwuzla 只接受无量词的应用项");
                let arity = Z3_get_app_num_args(z3, app);
                if !ready && arity > 0 {
                    pending.push((node, true));
                    for i in (0..arity).rev() {
                        pending.push((Z3_get_app_arg(z3, app, i), false));
                    }
                    continue;
                }
                args.clear();
                for i in 0..arity {
                    args.push(self.translated.terms[&Z3_get_app_arg(z3, app, i)]);
                }
                let term = self.translate(z3, node, Z3_get_app_decl(z3, app), kind, &mut args);
                if kind == decl_kind::ULEQ {
                    self.translated.bounds.push(node);
                }
                self.translated.terms.insert(node, term);
            }
            bitwuzla_assert(self.solver, self.translated.terms[&root]);
        }
        true
    }
}

unsafe fn finish(query: &sat::Lowering<'_>, session: &Session, result: u32, interrupt: &Interrupt) -> Z3_lbool {
    if interrupt.stopped() {
        return Z3_L_UNDEF;
    }
    let z3 = query.ctx.z3_ctx;
    match result {
        BITWUZLA_UNSAT => Z3_L_FALSE,
        BITWUZLA_SAT => {
            let model = Z3_mk_model(z3);
            Z3_model_inc_ref(z3, model);
            let owned = witness_shadow::ModelCopy { ctx: query.ctx, model };
            for &node in &session.translated.applications {
                if interrupt.stopped() {
                    return Z3_L_UNDEF;
                }
                let app = rewrite::ast_as_app_unchecked(z3, node);
                let decl = Z3_get_app_decl(z3, app);
                let value = session.value(query.ctx, node);
                let arity = Z3_get_app_num_args(z3, app);
                if arity == 0 {
                    Z3_add_const_interp(z3, model, decl, value.z3_ast);
                } else {
                    let inputs: Vec<_> =
                        (0..arity).map(|i| session.value(query.ctx, Z3_get_app_arg(z3, app, i))).collect();
                    sat::add_entry(z3, model, decl, &inputs, &value);
                }
            }
            query.model.replace(Some(owned));
            Z3_L_TRUE
        }
        BITWUZLA_UNKNOWN => panic!("Bitwuzla 在没有停止信号或超时的情况下返回 UNKNOWN"),
        other => panic!("Bitwuzla 返回非法状态 {other}"),
    }
}

struct ModelTerm(Term);

impl Drop for ModelTerm {
    fn drop(&mut self) {
        unsafe { bitwuzla_term_release(self.0) };
        #[cfg(test)]
        TEST_MODEL_RELEASES.set(TEST_MODEL_RELEASES.get() + 1);
    }
}

impl Session {
    unsafe fn sort(&mut self, z3: Z3_context, sort: Z3_sort) -> Sort {
        if let Some(&value) = self.translated.sorts.get(&sort) {
            return value;
        }
        let value = match Z3_get_sort_kind(z3, sort) {
            SortKind::Bool => bitwuzla_mk_bool_sort(self.tm),
            SortKind::BV => bitwuzla_mk_bv_sort(self.tm, Z3_get_bv_sort_size(z3, sort).into()),
            SortKind::Array => {
                assert_eq!(rewrite::Z3_get_array_arity(z3, sort), 1, "Bitwuzla 仅支持一维数组");
                bitwuzla_mk_array_sort(
                    self.tm,
                    self.sort(z3, Z3_get_array_sort_domain(z3, sort)),
                    self.sort(z3, Z3_get_array_sort_range(z3, sort)),
                )
            }
            other => panic!("Bitwuzla 收到未降低的排序 {other:?}"),
        };
        self.translated.sorts.insert(sort, value);
        value
    }

    unsafe fn value<'ctx>(&self, ctx: &'ctx Context, node: Z3_ast) -> Ast<'ctx> {
        let z3 = ctx.z3_ctx;
        let sort = Z3_get_sort(z3, node);
        let mut term = ModelTerm(bitwuzla_get_value(self.solver, self.translated.terms[&node]));
        let scalar = |sort, term: ModelTerm| match Z3_get_sort_kind(z3, sort) {
            SortKind::Bool => Ast::mk_bool(ctx, bitwuzla_term_value_get_bool(term.0)),
            SortKind::BV => {
                witness_shadow::owned_ast(ctx, Z3_mk_numeral(z3, bitwuzla_term_value_get_str_fmt(term.0, 10), sort))
            }
            other => panic!("Bitwuzla 模型中意外的标量排序 {other:?}"),
        };
        if Z3_get_sort_kind(z3, sort) != SortKind::Array {
            return scalar(sort, term);
        }
        // 读取完整的常量数组及写链，保留数组等式和未显式读取位置的默认值。
        let domain = Z3_get_array_sort_domain(z3, sort);
        let range = Z3_get_array_sort_range(z3, sort);
        let mut stores = Vec::new();
        let mut value = loop {
            let mut count = 0;
            let children = bitwuzla_term_get_children(term.0, &mut count);
            match bitwuzla_term_get_kind(term.0) {
                BITWUZLA_KIND_CONST_ARRAY => {
                    assert_eq!(count, 1);
                    let default = scalar(range, ModelTerm(*children));
                    break witness_shadow::owned_ast(ctx, Z3_mk_const_array(z3, domain, default.z3_ast));
                }
                BITWUZLA_KIND_ARRAY_STORE => {
                    assert_eq!(count, 3);
                    stores.push((ModelTerm(*children.add(1)), ModelTerm(*children.add(2))));
                    term = ModelTerm(*children);
                }
                other => panic!("Bitwuzla 数组解释中意外的算子 {other}"),
            }
        };
        for (index, element) in stores.into_iter().rev() {
            value = value.mk_store(&scalar(domain, index), &scalar(range, element));
        }
        value
    }

    unsafe fn translate(
        &mut self,
        z3: Z3_context,
        node: Z3_ast,
        decl: Z3_func_decl,
        kind: u32,
        args: &mut Vec<Term>,
    ) -> Term {
        let tm = self.tm;
        let op = |kind, args: &[Term], indices: &[u64]| {
            bitwuzla_mk_term_indexed(
                tm,
                kind,
                args.len().try_into().unwrap(),
                args.as_ptr(),
                indices.len().try_into().unwrap(),
                indices.as_ptr(),
            )
        };
        let index = |i| u64::try_from(Z3_get_decl_int_parameter(z3, decl, i)).unwrap();
        let bit = |value| bitwuzla_mk_bv_value_uint64(tm, bitwuzla_mk_bv_sort(tm, 1), value);
        let target = match kind {
            decl_kind::TRUE => return bitwuzla_mk_true(tm),
            decl_kind::FALSE => return bitwuzla_mk_false(tm),
            decl_kind::BIT0 => return bit(0),
            decl_kind::BIT1 => return bit(1),
            decl_kind::BNUM => {
                let source = Z3_get_sort(z3, node);
                let sort = self.sort(z3, source);
                if Z3_get_bv_sort_size(z3, source) <= 64 {
                    let mut value = 0;
                    assert!(Z3_get_numeral_uint64(z3, node, &mut value), "至多 64 位的位向量字面量必须能转换为 u64");
                    return bitwuzla_mk_bv_value_uint64(tm, sort, value);
                }
                return bitwuzla_mk_bv_value(tm, sort, Z3_get_numeral_string(z3, node), 10);
            }
            decl_kind::CONST_ARRAY => {
                return bitwuzla_mk_const_array(tm, self.sort(z3, Z3_get_sort(z3, node)), args[0])
            }
            decl_kind::UNINTERPRETED => {
                self.translated.applications.push(node);
                let symbol = if let Some(&term) = self.translated.functions.get(&decl) {
                    term
                } else {
                    let mut sort = self.sort(z3, Z3_get_sort(z3, node));
                    if !args.is_empty() {
                        let domain: Vec<_> = (0..Z3_get_domain_size(z3, decl))
                            .map(|i| self.sort(z3, Z3_get_domain(z3, decl, i)))
                            .collect();
                        sort = bitwuzla_mk_fun_sort(tm, domain.len() as u64, domain.as_ptr(), sort);
                    }
                    // 声明身份由指针区分，整数符号、同名重载和新鲜常量均不依赖打印名。
                    let term = bitwuzla_mk_const(tm, sort, ptr::null());
                    self.translated.functions.insert(decl, term);
                    term
                };
                if args.is_empty() {
                    return symbol;
                }
                args.insert(0, symbol);
                BITWUZLA_KIND_APPLY
            }
            decl_kind::AND => BITWUZLA_KIND_AND,
            decl_kind::OR => BITWUZLA_KIND_OR,
            decl_kind::XOR | decl_kind::XOR3 => BITWUZLA_KIND_XOR,
            decl_kind::NOT => BITWUZLA_KIND_NOT,
            decl_kind::IMPLIES => BITWUZLA_KIND_IMPLIES,
            decl_kind::IFF => BITWUZLA_KIND_IFF,
            decl_kind::EQ => BITWUZLA_KIND_EQUAL,
            decl_kind::DISTINCT if args.len() <= 1 => return bitwuzla_mk_true(tm),
            decl_kind::DISTINCT => BITWUZLA_KIND_DISTINCT,
            decl_kind::ITE => BITWUZLA_KIND_ITE,
            decl_kind::SELECT => BITWUZLA_KIND_ARRAY_SELECT,
            decl_kind::STORE => BITWUZLA_KIND_ARRAY_STORE,
            decl_kind::BNEG => BITWUZLA_KIND_BV_NEG,
            decl_kind::BADD => BITWUZLA_KIND_BV_ADD,
            decl_kind::BSUB => BITWUZLA_KIND_BV_SUB,
            decl_kind::BMUL => BITWUZLA_KIND_BV_MUL,
            decl_kind::BSDIV | decl_kind::BSDIV_I => BITWUZLA_KIND_BV_SDIV,
            decl_kind::BUDIV | decl_kind::BUDIV_I => BITWUZLA_KIND_BV_UDIV,
            decl_kind::BSREM | decl_kind::BSREM_I => BITWUZLA_KIND_BV_SREM,
            decl_kind::BUREM | decl_kind::BUREM_I => BITWUZLA_KIND_BV_UREM,
            decl_kind::BSMOD | decl_kind::BSMOD_I => BITWUZLA_KIND_BV_SMOD,
            decl_kind::ULEQ => BITWUZLA_KIND_BV_ULE,
            decl_kind::SLEQ => BITWUZLA_KIND_BV_SLE,
            decl_kind::UGEQ => BITWUZLA_KIND_BV_UGE,
            decl_kind::SGEQ => BITWUZLA_KIND_BV_SGE,
            decl_kind::ULT => BITWUZLA_KIND_BV_ULT,
            decl_kind::SLT => BITWUZLA_KIND_BV_SLT,
            decl_kind::UGT => BITWUZLA_KIND_BV_UGT,
            decl_kind::SGT => BITWUZLA_KIND_BV_SGT,
            decl_kind::BAND => BITWUZLA_KIND_BV_AND,
            decl_kind::BOR => BITWUZLA_KIND_BV_OR,
            decl_kind::BNOT => BITWUZLA_KIND_BV_NOT,
            decl_kind::BXOR => BITWUZLA_KIND_BV_XOR,
            decl_kind::BNAND => BITWUZLA_KIND_BV_NAND,
            decl_kind::BNOR => BITWUZLA_KIND_BV_NOR,
            decl_kind::BXNOR => BITWUZLA_KIND_BV_XNOR,
            decl_kind::CONCAT => BITWUZLA_KIND_BV_CONCAT,
            decl_kind::BREDOR => BITWUZLA_KIND_BV_REDOR,
            decl_kind::BREDAND => BITWUZLA_KIND_BV_REDAND,
            decl_kind::BCOMP => BITWUZLA_KIND_BV_COMP,
            decl_kind::BSHL => BITWUZLA_KIND_BV_SHL,
            decl_kind::BLSHR => BITWUZLA_KIND_BV_SHR,
            decl_kind::BASHR => BITWUZLA_KIND_BV_ASHR,
            decl_kind::EXT_ROTATE_LEFT => BITWUZLA_KIND_BV_ROL,
            decl_kind::EXT_ROTATE_RIGHT => BITWUZLA_KIND_BV_ROR,
            decl_kind::EXTRACT => return op(BITWUZLA_KIND_BV_EXTRACT, args, &[index(0), index(1)]),
            decl_kind::SIGN_EXT => return op(BITWUZLA_KIND_BV_SIGN_EXTEND, args, &[index(0)]),
            decl_kind::ZERO_EXT => return op(BITWUZLA_KIND_BV_ZERO_EXTEND, args, &[index(0)]),
            decl_kind::REPEAT => return op(BITWUZLA_KIND_BV_REPEAT, args, &[index(0)]),
            decl_kind::ROTATE_LEFT => return op(BITWUZLA_KIND_BV_ROLI, args, &[index(0)]),
            decl_kind::ROTATE_RIGHT => return op(BITWUZLA_KIND_BV_RORI, args, &[index(0)]),
            decl_kind::BIT2BOOL => {
                let extracted = op(BITWUZLA_KIND_BV_EXTRACT, args, &[index(0), index(0)]);
                return op(BITWUZLA_KIND_EQUAL, &[extracted, bit(1)], &[]);
            }
            decl_kind::MKBV => {
                let bits: Vec<_> =
                    args.iter().rev().map(|&b| op(BITWUZLA_KIND_ITE, &[b, bit(1), bit(0)], &[])).collect();
                return if bits.len() == 1 { bits[0] } else { op(BITWUZLA_KIND_BV_CONCAT, &bits, &[]) };
            }
            decl_kind::CARRY => {
                let pairs = [(0, 1), (0, 2), (1, 2)].map(|(i, j)| op(BITWUZLA_KIND_AND, &[args[i], args[j]], &[]));
                return op(BITWUZLA_KIND_OR, &pairs, &[]);
            }
            decl_kind::BUMUL_NO_OVFL => {
                return op(BITWUZLA_KIND_NOT, &[op(BITWUZLA_KIND_BV_UMUL_OVERFLOW, args, &[])], &[])
            }
            decl_kind::BSMUL_NO_OVFL | decl_kind::BSMUL_NO_UDFL => {
                // 有符号上溢和下溢是两个独立谓词。在双倍位宽下分别与上下界比较。
                let width = u64::from(Z3_get_bv_sort_size(z3, Z3_get_domain(z3, decl, 0)));
                let extend = |arg| op(BITWUZLA_KIND_BV_SIGN_EXTEND, &[arg], &[width]);
                let product = op(BITWUZLA_KIND_BV_MUL, &[extend(args[0]), extend(args[1])], &[]);
                let min = bitwuzla_mk_bv_min_signed(tm, bitwuzla_mk_bv_sort(tm, width));
                return if kind == decl_kind::BSMUL_NO_OVFL {
                    op(BITWUZLA_KIND_BV_SLE, &[product, extend(op(BITWUZLA_KIND_BV_NOT, &[min], &[]))], &[])
                } else {
                    op(BITWUZLA_KIND_BV_SGE, &[product, extend(min)], &[])
                };
            }
            _ => panic!("Bitwuzla 不支持 Z3 算子 {kind}，声明 {:?}", CStr::from_ptr(Z3_func_decl_to_string(z3, decl))),
        };
        if args.len() <= 1 && matches!(kind, decl_kind::AND | decl_kind::OR | decl_kind::XOR) {
            return args.first().copied().unwrap_or_else(|| {
                if kind == decl_kind::AND {
                    bitwuzla_mk_true(tm)
                } else {
                    bitwuzla_mk_false(tm)
                }
            });
        }
        op(target, args, &[])
    }
}

#[test]
fn bitwuzla_prefix_isolates_callback_deadlines_and_cancellation() {
    use super::{Config, Z3Backend};
    use std::time::Duration;
    let ctx = Context::new(Config::new());
    let before = TEST_SESSIONS.get();
    unsafe {
        let root = super::query::tests::parse_assertion(
            &ctx,
            c"(declare-const memory (Array (_ BitVec 8) (_ BitVec 8)))
            (declare-const x (_ BitVec 8))
            (assert (and (= x #x12) (= memory (store ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x00) #x03 x))))",
        );
        let query = sat::Lowering::new(&ctx, None, Z3Backend::Bitwuzla, None);
        let mut cache = None;
        let mut previous = ptr::null_mut();
        for seconds in [60, 30, 60, 30, 60, 30] {
            let flag = Arc::new(AtomicBool::new(false));
            let until = Some(Instant::now() + Duration::from_secs(seconds));
            let interrupt = Interrupt { until, cancel: Some(flag.clone()) };
            let (prefix, permanent) =
                Prefix::prepare(&query, cache.take(), [root.z3_ast].into_iter(), vec![root.z3_ast], interrupt).unwrap();
            let state = bitwuzla_get_termination_callback_state(prefix.session.solver);
            assert_ne!(previous, state);
            assert_eq!((*state.cast::<Interrupt>()).until, until);
            assert_eq!(Interrupt::terminate(state), 0);
            let result = bitwuzla_check_sat(prefix.session.solver);
            let released = TEST_MODEL_RELEASES.get();
            assert_eq!(finish(&query, &prefix.session, result, &prefix.session.interrupt), Z3_L_TRUE);
            assert_eq!(TEST_MODEL_RELEASES.get() - released, 6, "标量、数组、写入的三个子项和默认值均须释放");
            let model = query.model.take().unwrap();
            assert!(witness_shadow::verify_complete_query(&ctx, model.model, &[root.z3_ast], None));
            flag.store(true, Ordering::Relaxed);
            assert_eq!(Interrupt::terminate(state), 1);
            previous = state;
            cache = prefix.retract(permanent);
        }
    }
    assert_eq!(TEST_SESSIONS.get() - before, 1);
}

#[test]
fn bitwuzla_probe_ignores_shadow_headers() {
    use std::{fs, path::Path, process::Command};
    let out = Path::new(env!("OUT_DIR"));
    let shadow = std::env::temp_dir().join(format!("isla-shadow-{}", std::process::id()));
    fs::create_dir_all(shadow.join("bitwuzla/c")).unwrap();
    for header in ["c/bitwuzla.h", "enums.h", "option.h", "result.h"] {
        fs::write(shadow.join("bitwuzla").join(header), "#error wrong_header\n").unwrap();
    }
    let status = Command::new(option_env!("CC").unwrap_or("cc"))
        .arg("-fsyntax-only")
        .arg("-I")
        .arg(out.join("bitwuzla-include"))
        .arg("-I")
        .arg(&shadow)
        .arg(out.join("bitwuzla_constants.c"))
        .status()
        .unwrap();
    fs::remove_dir_all(shadow).unwrap();
    assert_eq!(status.code(), Some(0));
}
