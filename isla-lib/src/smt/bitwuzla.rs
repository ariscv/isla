//! 在共享 DAG 上直译。直译和模型恢复只在持有 Z3 上下文的线程执行。
mod aligned;
mod grid;
pub(super) use aligned::alignment;
pub(super) use grid::refute_grid;
#[cfg(test)]
pub(super) use grid::TEST_GRID_START;
mod ffi;
mod optional;
mod qfabv;
pub(super) const DELAY: std::time::Duration = qfabv::DELAY;
mod replay;
use self::ffi::*;
use super::{decl_kind, memory_reclaim, rewrite, sat, witness_shadow, z3_timeout, Ast, Context, SmtError};
use crate::log;
use crate::source_loc::SourceLoc;
use crate::timeout::SmtOperation;
use ahash::AHashMap;
use replay::Op;
use std::ffi::CStr;
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Instant;
use z3_sys::*;

#[cfg(test)]
thread_local! {
    pub(super) static TEST_RACE_STARTED: std::cell::RefCell<Option<std::sync::mpsc::Sender<()>>> = const { std::cell::RefCell::new(None) };
    pub(super) static TEST_AFTER_EXPORT: std::cell::Cell<Option<Box<dyn FnOnce()>>> = const { std::cell::Cell::new(None) };
    static TEST_WAIT_FOR_Z3: std::cell::Cell<Option<std::sync::mpsc::Receiver<()>>> = const { std::cell::Cell::new(None) };
    pub(super) static TEST_RACE_NOW: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(super) static TEST_Z3_RESULTS: std::cell::Cell<Vec<(Z3_lbool, bool)>> = const { std::cell::Cell::new(Vec::new()) };
    pub(super) static TEST_SESSIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TEST_ASSERTIONS: std::cell::Cell<(Z3_ast, usize)> = const { std::cell::Cell::new((ptr::null_mut(), 0)) };
    static TEST_AFTER_TRANSLATE: std::cell::Cell<Option<Box<dyn FnOnce()>>> = const { std::cell::Cell::new(None) };
    static TEST_AFTER_ASSUMING_SAT: std::cell::Cell<Option<Box<dyn FnOnce()>>> = const { std::cell::Cell::new(None) };
    static TEST_MODEL_RELEASES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static TEST_RACE: std::cell::Cell<Option<(usize, std::sync::mpsc::Sender<()>, std::sync::mpsc::Receiver<()>)>> = const { std::cell::Cell::new(None) };
    pub(super) static TEST_START_SEARCH: std::cell::Cell<Option<std::sync::mpsc::Receiver<()>>> = const { std::cell::Cell::new(None) };
    pub(super) static TEST_AFTER_PROBE: std::cell::Cell<Option<std::sync::mpsc::Sender<()>>> = const { std::cell::Cell::new(None) };
}

struct Session {
    tm: *mut Manager,
    options: *mut Options,
    solver: *mut ffi::Solver,
    interrupt: Arc<Interrupt>,
    translated: Translation,
    replay: Option<Box<replay::Dag>>,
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
        #[cfg(test)]
        memory_reclaim::record_reclaim_event("session");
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
    // 臂层保留进入时的根数量和翻译表。撤销时二者必须同步恢复。
    arm: Option<(usize, Translation)>,
}

// 布尔整式和等值试片各自保留会话，试取的相等关系不能带入整式。
pub(super) struct Incremental<'ctx> {
    pub stable: Vec<Ast<'ctx>>,
    pub guards: Vec<Ast<'ctx>>,
    pub cache: std::cell::Cell<Option<Prefix<'ctx>>>,
}

// 在查询会话之前声明，保证提前返回时也先汇合线程并释放未缓存的会话，再收缩宿主堆。
struct TrimAfterSessions(crate::config::PathMergeMemoryConfig, &'static str);

impl Drop for TrimAfterSessions {
    fn drop(&mut self) {
        memory_reclaim::trim_process_heap(self.0, memory_reclaim::estimated_bytes(), self.1);
    }
}

struct CancelOnDrop<'a>(&'a AtomicBool);
impl Drop for CancelOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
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
        #[cfg(test)]
        if let Some(gate) = TEST_WAIT_FOR_Z3.take() {
            if let Some(started) = TEST_RACE_STARTED.take() {
                let _ = started.send(());
            } else {
                let _ = gate.recv_timeout(std::time::Duration::from_secs(10));
            }
        }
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
    complete: bool,
) -> Z3_lbool {
    let interrupt = Interrupt { until, cancel: EXACT_DONE.with_borrow(Clone::clone) };
    // 外层整式仍在搜索时，当前线程上的检查均属于试探，不能反过来取消整式。
    let complete = complete && interrupt.cancel.is_none();
    let z3 = query.ctx.z3_ctx;
    let assertions = sat::AstVector::retain(z3, Z3_solver_get_assertions(z3, solver));
    let roots = (0..Z3_ast_vector_size(z3, assertions.1))
        .map(|i| Z3_ast_vector_get(z3, assertions.1, i))
        .chain(assumptions.iter().copied());
    if let Some(incremental) = &query.incremental {
        let optional = z3_timeout::optional_bool_deadline().is_some();
        #[cfg(test)]
        let optional = optional && !TEST_RACE_NOW.get();
        let admission = if optional {
            let until = until.expect("可选布尔证明必须有截止时间");
            let permit = match optional::SEARCHES.acquire_until(Some(until)) {
                Ok(Some(permit)) => permit,
                Ok(None) | Err(SmtError::ProgramStopped) => return Z3_L_UNDEF,
                Err(error) => panic!("可选搜索准入异常：{error:?}"),
            };
            Some((until, permit))
        } else {
            None
        };
        let stable = incremental.stable.iter().map(|term| term.z3_ast);
        let roots = roots.collect::<Vec<_>>();
        let Some((mut prefix, permanent)) = Prefix::prepare(query, incremental.cache.take(), stable, &roots, interrupt)
        else {
            return Z3_L_UNDEF;
        };
        let (answer, reusable) = if let Some((until, permit)) = admission {
            let Some((session, result)) = optional::solve(prefix.session, until, permit) else {
                return Z3_L_UNDEF;
            };
            prefix.session = session;
            (finish(query, &prefix.session, result, &prefix.session.interrupt), true)
        } else {
            qfabv::search(query, &mut prefix.session, complete, roots.into_iter())
        };
        if reusable && answer != Z3_L_UNDEF {
            incremental.cache.set(prefix.retract(permanent));
        }
        return answer;
    }
    let mut session = Session::with_abstraction(query.seed, interrupt, query.bitwuzla_abstraction);
    if !session.assert_roots(z3, roots.clone()) {
        return Z3_L_UNDEF;
    }
    if !query.bitwuzla_abstraction {
        // 局部证书和网格使用同一配置，不在证书内部发起其它竞速。
        let answer = bitwuzla_check_sat(session.solver);
        if answer == BITWUZLA_UNKNOWN {
            return Z3_L_UNDEF;
        }
        return finish(query, &session, answer, &session.interrupt);
    }
    if session.interrupt.cancel.is_none()
        && query.timeout.get().is_none()
        && session.translated.bounds.len() >= super::query::MIN_DAG_NODES
    {
        if let Some(permit) = super::query::HEAVY_QUERIES.try_acquire() {
            let result = aligned::compete(query, &mut session, &roots.collect::<Vec<_>>(), complete);
            drop(permit);
            return result;
        }
    }
    qfabv::search(query, &mut session, complete, roots).0
}

pub(super) enum Outcome<T> {
    Probe(T),
    Exact(Z3_lbool),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CoreOutcome {
    Sat,
    BaseUnsat,
    Inconclusive,
}

/// 在单个温会话上利用 `bitwuzla_check_sat_assuming` 与 `bitwuzla_get_unsat_assumptions`
/// 逐轮剥离冲突软假设；空核证明基础公式本身不可满足，次级偏好冲突时优先让位于主偏好。
pub(super) unsafe fn check_assuming_relaxing_core(
    query: &sat::Lowering<'_>,
    solver: Z3_solver,
    preferences: &[Z3_ast],
    secondary: Option<Z3_ast>,
    until: Option<Instant>,
    max_rounds: usize,
) -> CoreOutcome {
    if preferences.is_empty() || max_rounds == 0 {
        return CoreOutcome::Inconclusive;
    }
    let interrupt = Interrupt { until, cancel: EXACT_DONE.with_borrow(Clone::clone) };
    let z3 = query.ctx.z3_ctx;
    let assertions = sat::AstVector::retain(z3, Z3_solver_get_assertions(z3, solver));
    let roots = (0..Z3_ast_vector_size(z3, assertions.1)).map(|i| Z3_ast_vector_get(z3, assertions.1, i));
    let mut session = Session::with_options(query.seed, interrupt, query.bitwuzla_abstraction, true);
    if !session.assert_roots(z3, roots) {
        return CoreOutcome::Inconclusive;
    }
    let true_term = bitwuzla_mk_true(session.tm);
    let false_term = bitwuzla_mk_false(session.tm);
    let mut pending = Vec::new();
    let mut args = Vec::new();
    let mut active = Vec::with_capacity(preferences.len());
    let mut seen = ahash::AHashSet::with_capacity(preferences.len());
    for &pref in preferences {
        let Some(term) = session.translate_node(z3, pref, &mut pending, &mut args) else {
            return CoreOutcome::Inconclusive;
        };
        if term != true_term && term != false_term && seen.insert(term) {
            active.push(term);
        }
    }
    if active.is_empty() {
        return CoreOutcome::Inconclusive;
    }
    let mut secondary_term = None;
    if let Some(sec_ast) = secondary {
        let Some(term) = session.translate_node(z3, sec_ast, &mut pending, &mut args) else {
            return CoreOutcome::Inconclusive;
        };
        if term != true_term && term != false_term && !seen.contains(&term) {
            secondary_term = Some(term);
        }
    }
    let mut assumptions = Vec::with_capacity(active.len() + 1);
    let mut round = 0usize;
    while round < max_rounds {
        round += 1;
        if active.is_empty() || session.interrupt.stopped() || exact_done() {
            return CoreOutcome::Inconclusive;
        }
        assumptions.clear();
        assumptions.extend_from_slice(&active);
        if let Some(sec) = secondary_term {
            assumptions.push(sec);
        }
        z3_timeout::count_native_check();
        let answer = bitwuzla_check_sat_assuming(
            session.solver,
            assumptions.len().try_into().expect("Bitwuzla 假设数量超出上限"),
            assumptions.as_ptr(),
        );
        match answer {
            BITWUZLA_SAT => {
                #[cfg(test)]
                if let Some(run) = TEST_AFTER_ASSUMING_SAT.take() {
                    run();
                }
                // 已取得 SAT 解后不再受探针子时限约束，仅响应外层竞速取消与整场停止。
                let extract_interrupt = Interrupt { until: None, cancel: session.interrupt.cancel.clone() };
                return if finish(query, &session, BITWUZLA_SAT, &extract_interrupt) == Z3_L_TRUE {
                    CoreOutcome::Sat
                } else {
                    CoreOutcome::Inconclusive
                };
            }
            BITWUZLA_UNSAT => {
                let mut core_size = 0usize;
                let core_ptr = bitwuzla_get_unsat_assumptions(session.solver, &mut core_size);
                if core_size == 0 {
                    return CoreOutcome::BaseUnsat;
                }
                let mut core: ahash::AHashSet<Term> =
                    std::slice::from_raw_parts(core_ptr, core_size).iter().copied().collect();
                if secondary_term.is_some_and(|sec| core.contains(&sec)) {
                    secondary_term = None;
                    continue;
                }
                if core.len() > 1 && !session.interrupt.stopped() && !exact_done() {
                    assumptions.clear();
                    assumptions.extend(active.iter().rev().copied().filter(|term| core.contains(term)));
                    if assumptions.len() > 1 {
                        z3_timeout::count_native_check();
                        let shrink_answer = bitwuzla_check_sat_assuming(
                            session.solver,
                            assumptions.len().try_into().expect("Bitwuzla 假设数量超出上限"),
                            assumptions.as_ptr(),
                        );
                        match shrink_answer {
                            BITWUZLA_UNSAT => {
                                let mut shrunk_size = 0usize;
                                let shrunk_ptr = bitwuzla_get_unsat_assumptions(session.solver, &mut shrunk_size);
                                if shrunk_size == 0 {
                                    return CoreOutcome::BaseUnsat;
                                }
                                let shrunk: ahash::AHashSet<Term> =
                                    std::slice::from_raw_parts(shrunk_ptr, shrunk_size).iter().copied().collect();
                                if shrunk.is_empty() {
                                    return CoreOutcome::BaseUnsat;
                                }
                                if shrunk.len() < core.len() {
                                    core = shrunk;
                                }
                            }
                            BITWUZLA_SAT | BITWUZLA_UNKNOWN => (),
                            other => panic!("Bitwuzla 返回非法状态 {other}"),
                        }
                    }
                }
                let before = active.len();
                active.retain(|term| !core.contains(term));
                if active.len() == before {
                    return CoreOutcome::Inconclusive;
                }
            }
            BITWUZLA_UNKNOWN => return CoreOutcome::Inconclusive,
            other => panic!("Bitwuzla 返回非法状态 {other}"),
        }
    }
    CoreOutcome::Inconclusive
}

/// 整式与试探使用相互独立的求解器。试探无结论时等待已经在运行的整式，不重新启动。
pub(super) unsafe fn compete<'ctx, T>(
    query: &sat::Lowering<'ctx>,
    cache: &mut Option<Prefix<'ctx>>,
    stable: &[Z3_ast],
    solver: Z3_solver,
    until: Instant,
    info: SourceLoc,
    run: impl FnOnce(&[Z3_ast], &std::sync::mpsc::Receiver<()>) -> Result<Option<T>, SmtError>,
) -> Result<Outcome<T>, SmtError> {
    use crate::executor::program_control;
    let start = Instant::now();
    let memory = query.ctx.config.solver_options.memory;
    let _trim = TrimAfterSessions(memory, "bitwuzla::compete");
    let cancel = Arc::new(AtomicBool::new(false));
    let interrupt = Interrupt { until: Some(until), cancel: Some(cancel.clone()) };
    let z3 = query.ctx.z3_ctx;
    let assertions = sat::AstVector::retain(z3, Z3_solver_get_assertions(z3, solver));
    let roots: Vec<_> =
        (0..Z3_ast_vector_size(z3, assertions.1)).map(|i| Z3_ast_vector_get(z3, assertions.1, i)).collect();
    let Some((mut prefix, permanent)) = Prefix::prepare(query, cache.take(), stable.iter().copied(), &roots, interrupt)
    else {
        return Ok(Outcome::Exact(Z3_L_UNDEF));
    };
    // 增量作用域会把公共断言和目标分开预处理。大查询借用空闲额度，另用独立会话
    // 一次断言原式的完整合取。两者使用相同的截止时间，均不得加入试片等式。
    // 只有作用域两侧都贡献了子图时，整式预处理才有机会利用额外的跨层关系。
    let nodes = prefix.session.translated.terms.len();
    let permanent_nodes = permanent.terms.len();
    let permit = (nodes >= super::query::MIN_DAG_NODES
        && (1..nodes).contains(&permanent_nodes)
        && (memory.budget_mb == 0 || {
            let sample = memory_reclaim::MemorySample::current();
            let pressure = memory.under_pressure(sample.estimated_bytes());
            if pressure {
                crate::log!(
                    log::MEMORY,
                    format_args!(
                        "跳过整式重放 source=bitwuzla::compete reason=under_pressure dag_nodes={nodes} \
                         permanent_nodes={permanent_nodes} rss_bytes={} z3_bytes={} budget_mib={}",
                        sample.rss_bytes, sample.z3_bytes, memory.budget_mb,
                    )
                );
            }
            !pressure
        }))
    .then(|| super::query::HEAVY_QUERIES.try_acquire())
    .flatten();
    enum Job<'a> {
        Incremental(Search<'a>),
        Whole(replay::Whole<'a>),
    }
    let checks = program_control::checks_enabled();
    let searches =
        std::iter::once(Job::Incremental(Search(&mut prefix.session.solver))).chain(permit.as_ref().map(|_| {
            Job::Whole(replay::Whole {
                dag: prefix.session.replay.as_deref().unwrap(),
                roots: &roots,
                seed: query.seed,
                interrupt: Interrupt { until: Some(until), cancel: Some(cancel.clone()) },
            })
        }));
    #[cfg(test)]
    let mut start_search = TEST_START_SEARCH.take();
    #[cfg(test)]
    let replay_sessions = &std::sync::atomic::AtomicUsize::new(0);
    let (probe, (whole, result, finished), refuted) = std::thread::scope(|scope| {
        let (finished, wait) = std::sync::mpsc::channel();
        let started = Instant::now();
        let done = Arc::new(AtomicBool::new(false));
        let mut workers = Vec::new();
        #[cfg(test)]
        let mut gates = [None, None];
        #[cfg(test)]
        let mut signals = [None, None];
        #[cfg(test)]
        if let Some((blocked, notify, gate)) = TEST_RACE.take() {
            assert!(permit.is_some());
            gates[blocked] = Some(gate);
            signals[1 - blocked] = Some(notify);
        }
        for search in searches {
            let notify_parent = finished.clone();
            let signal = done.clone();
            let stop_peer = cancel.clone();
            let interrupt_probe = z3_timeout::probe_interrupt();
            #[cfg(test)]
            let start_search = start_search.take();
            #[cfg(test)]
            let (gate, notify) = (gates[workers.len()].take(), signals[workers.len()].take());
            workers.push(scope.spawn(move || {
                let _checks = program_control::CheckScope::enter(checks);
                #[cfg(test)]
                if let Some(start_search) = start_search {
                    start_search.recv_timeout(std::time::Duration::from_secs(5)).unwrap();
                }
                #[cfg(test)]
                if let Some(gate) = gate {
                    gate.recv().unwrap();
                }
                let (result, whole) = match search {
                    Job::Incremental(search) => {
                        z3_timeout::count_native_check();
                        (search.solve(), None)
                    }
                    Job::Whole(input) => {
                        let session = input.prepare();
                        #[cfg(test)]
                        replay_sessions.store(TEST_SESSIONS.get(), Ordering::Relaxed);
                        let Some(session) = session else {
                            return (None, BITWUZLA_UNKNOWN, Instant::now());
                        };
                        z3_timeout::count_native_check();
                        (bitwuzla_check_sat(session.0.solver), Some(session))
                    }
                };
                let finished = Instant::now();
                if matches!(result, BITWUZLA_SAT | BITWUZLA_UNSAT)
                    && finished < until
                    && !signal.swap(true, Ordering::AcqRel)
                {
                    stop_peer.store(true, Ordering::Release);
                    let _ = notify_parent.send(());
                    interrupt_probe();
                    #[cfg(test)]
                    if let Some(notify) = notify {
                        notify.send(()).unwrap();
                    }
                }
                (whole, result, finished)
            }));
        }
        drop(finished);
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
        let probe = run(&roots, &wait);
        #[cfg(test)]
        if let Some(release) = TEST_AFTER_PROBE.take() {
            release.send(()).unwrap();
        }
        // 试探退出后才可复用原上下文。只导出进入竞速前保留的整式，绝不加入试片。
        let refuted = if matches!(probe, Ok(None)) {
            let remaining = qfabv::DELAY.saturating_sub(started.elapsed());
            qfabv::refute(query.ctx, roots.iter().copied(), Some(until), &reset.0, wait, remaining) == Some(Z3_L_FALSE)
        } else {
            reset.0.store(true, Ordering::Relaxed);
            false
        };
        // 取消的会话可能先返回 UNKNOWN。只从实际得到结论的会话恢复模型。
        let winner = workers
            .into_iter()
            .enumerate()
            .map(|(index, worker)| {
                let answer = worker.join().expect("Bitwuzla 整式查询线程异常退出");
                if index == 0 || answer.0.is_some() {
                    let finished = answer.2;
                    z3_timeout::record_path_smt_call(SmtOperation::CheckSat, info, finished - start, finished >= until);
                }
                answer
            })
            .min_by_key(|(_, result, finished)| (*result == BITWUZLA_UNKNOWN, *finished))
            .unwrap();
        (probe, winner, refuted)
    });
    // 整式会话在独立线程创建，汇合后将该线程的计数并入调用方。
    #[cfg(test)]
    TEST_SESSIONS.set(TEST_SESSIONS.get() + replay_sessions.load(Ordering::Relaxed));
    if program_control::stopping() {
        return Err(SmtError::ProgramStopped);
    }
    match probe {
        Ok(Some(answer)) => return Ok(Outcome::Probe(answer)),
        Ok(None) => (),
        Err(SmtError::Z3Timeout(_)) if finished < until && matches!(result, BITWUZLA_SAT | BITWUZLA_UNSAT) => (),
        Err(error) => return Err(error),
    }
    if refuted {
        assert_ne!(result, BITWUZLA_SAT, "Bitwuzla 见证与 Z3 反证冲突");
        return Ok(Outcome::Exact(if Instant::now() < until { Z3_L_FALSE } else { Z3_L_UNDEF }));
    }
    // 已经 join，撤销标记只用于中止未完成的搜索。
    let session = whole.as_ref().map_or(&prefix.session, |completed| &completed.0);
    let answer = finish(query, session, result, &Interrupt { until: Some(until), cancel: None });
    if whole.is_none() && answer != Z3_L_UNDEF {
        *cache = prefix.retract(permanent);
    }
    Ok(Outcome::Exact(answer))
}

impl<'ctx> Prefix<'ctx> {
    unsafe fn prepare(
        query: &sat::Lowering<'ctx>,
        cache: Option<Self>,
        stable: impl Iterator<Item = Z3_ast>,
        roots: &[Z3_ast],
        interrupt: Interrupt,
    ) -> Option<(Self, Translation)> {
        if interrupt.stopped() {
            return None;
        }
        let z3 = query.ctx.z3_ctx;
        // 逻辑前缀保留原比较。只查已有的无前提改写，且必须与实际提交的断言完全相同。
        let mut base: ahash::AHashSet<_> = {
            let lowered = query.ctx.lowered_terms.borrow();
            stable.map(|term| (!interrupt.stopped()).then(|| lowered.submitted(term))).collect::<Option<_>>()?
        };
        let current: ahash::AHashSet<_> = roots.iter().copied().collect();
        base.retain(|term| current.contains(term));
        let mut guards = ahash::AHashSet::new();
        if let Some(incremental) = &query.incremental {
            let lowered = query.ctx.lowered_terms.borrow();
            for guard in &incremental.guards {
                if interrupt.stopped() {
                    return None;
                }
                let term = lowered.submitted(guard.z3_ast);
                if current.contains(&term) && !base.contains(&term) {
                    guards.insert(term);
                }
            }
        }
        if interrupt.stopped() {
            return None;
        }
        let mut prefix = match cache.filter(|old| {
            let inherited = old.arm.as_ref().map_or(old.roots.len(), |(len, _)| *len);
            old.seed == query.seed && old.roots[..inherited].iter().all(|term| base.contains(&term.z3_ast))
        }) {
            Some(mut old) => {
                old.session.interrupt = interrupt.register(old.session.solver);
                old
            }
            None => {
                let mut session = Session::new(query.seed, interrupt);
                // 只有永久层非空才可能并行重放整式。
                if query.incremental.is_none() && !base.is_empty() {
                    session.replay = Some(Box::default());
                }
                Prefix { session, roots: Vec::new(), seed: query.seed, retired: 0, arm: None }
            }
        };
        let session = &mut prefix.session;
        // 旧基础层已核实为 base 的子集。新增稳定断言（包括提升为稳定断言的守卫）
        // 必须在臂层之外提交，切换臂时才能保留。
        let inherited = prefix.arm.as_ref().map_or(prefix.roots.len(), |(len, _)| *len);
        let mut known: ahash::AHashSet<_> = prefix.roots[..inherited].iter().map(|term| term.z3_ast).collect();
        let arm = &prefix.roots[inherited..];
        if prefix.arm.is_some() && (base.len() != known.len() || arm.iter().any(|term| !guards.contains(&term.z3_ast)))
        {
            let (len, parent) = prefix.arm.take().unwrap();
            bitwuzla_pop(session.solver, 1);
            prefix.retired += session.translated.terms.len() - parent.terms.len();
            session.translated = parent;
            prefix.roots.truncate(len);
        } else {
            known.extend(arm.iter().map(|term| term.z3_ast));
        }
        let added = roots.iter().copied().filter(|term| base.contains(term) && !known.contains(term));
        if !session.assert_roots(z3, added.clone()) {
            return None;
        }
        prefix.roots.extend(added.map(|term| witness_shadow::owned_ast(query.ctx, term)));
        if !guards.is_empty() {
            if prefix.arm.is_none() {
                prefix.arm = Some((prefix.roots.len(), session.translated.clone()));
                bitwuzla_push(session.solver, 1);
            }
            let added = roots.iter().copied().filter(|term| guards.contains(term) && !known.contains(term));
            if !session.assert_roots(z3, added.clone()) {
                return None;
            }
            prefix.roots.extend(added.map(|term| witness_shadow::owned_ast(query.ctx, term)));
            base.extend(guards);
        }
        let permanent = session.translated.clone();
        // 没有可复用的断言时，retract 会直接释放会话。空作用域会阻碍整式预处理。
        if !prefix.roots.is_empty() {
            bitwuzla_push(session.solver, 1);
        }
        if !session.assert_roots(z3, roots.iter().copied().filter(|term| !base.contains(term))) {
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
        if let Some(dag) = &mut session.replay {
            dag.retract(&permanent);
        }
        session.translated = permanent;
        Some(self)
    }
}

impl Session {
    unsafe fn new(seed: Option<u32>, interrupt: Interrupt) -> Self {
        Self::with_abstraction(seed, interrupt, true)
    }

    unsafe fn with_abstraction(seed: Option<u32>, interrupt: Interrupt, abstraction: bool) -> Self {
        Self::with_options(seed, interrupt, abstraction, false)
    }

    unsafe fn with_options(
        seed: Option<u32>,
        interrupt: Interrupt,
        abstraction: bool,
        unsat_assumptions: bool,
    ) -> Self {
        #[cfg(test)]
        TEST_SESSIONS.set(TEST_SESSIONS.get() + 1);
        let tm = bitwuzla_term_manager_new();
        let options = bitwuzla_options_new();
        bitwuzla_set_option(options, BITWUZLA_OPT_PRODUCE_MODELS, 1);
        if unsat_assumptions {
            bitwuzla_set_option(options, BITWUZLA_OPT_PRODUCE_UNSAT_ASSUMPTIONS, 1);
        }
        if !abstraction {
            bitwuzla_set_option(options, BITWUZLA_OPT_ABSTRACTION, 0);
        }
        if let Some(seed) = seed {
            bitwuzla_set_option(options, BITWUZLA_OPT_SEED, u64::from(seed));
        }
        let solver = bitwuzla_new(tm, options);
        Session {
            tm,
            options,
            solver,
            interrupt: interrupt.register(solver),
            translated: Translation::default(),
            replay: None,
        }
    }

    unsafe fn translate_node(
        &mut self,
        z3: Z3_context,
        root: Z3_ast,
        pending: &mut Vec<(Z3_ast, bool)>,
        args: &mut Vec<Term>,
    ) -> Option<Term> {
        pending.push((root, false));
        while let Some((node, ready)) = pending.pop() {
            if exact_done() || self.interrupt.stopped() {
                return None;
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
                let arg = Z3_get_app_arg(z3, app, i);
                args.push(self.translated.terms[&arg]);
                if let Some(dag) = &mut self.replay {
                    dag.args.push(arg);
                }
            }
            let op = self.read_op(z3, node, Z3_get_app_decl(z3, app), kind);
            let term = self.translate(node, &op, args);
            if let Some(dag) = &mut self.replay {
                dag.steps.push((node, op, dag.args.len()));
            }
            if matches!(kind, decl_kind::ULEQ | decl_kind::ULT) {
                self.translated.bounds.push(node);
            }
            self.translated.terms.insert(node, term);
            #[cfg(test)]
            if let Some(run) = TEST_AFTER_TRANSLATE.take() {
                run();
            }
        }
        (!self.interrupt.stopped() && !exact_done()).then(|| self.translated.terms[&root])
    }

    unsafe fn assert_roots(&mut self, z3: Z3_context, roots: impl Iterator<Item = Z3_ast>) -> bool {
        let mut pending = Vec::new();
        let mut args = Vec::new();
        for root in roots {
            let Some(term) = self.translate_node(z3, root, &mut pending, &mut args) else {
                return false;
            };
            bitwuzla_assert(self.solver, term);
            #[cfg(test)]
            {
                let (tracked, count) = TEST_ASSERTIONS.get();
                if tracked == root {
                    TEST_ASSERTIONS.set((tracked, count + 1));
                }
            }
        }
        !self.interrupt.stopped() && !exact_done()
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
                let app = rewrite::ast_as_app_unchecked(z3, node);
                let decl = Z3_get_app_decl(z3, app);
                let Some(value) = session.value(query.ctx, node, interrupt) else { return Z3_L_UNDEF };
                let arity = Z3_get_app_num_args(z3, app);
                if arity == 0 {
                    Z3_add_const_interp(z3, model, decl, value.z3_ast);
                } else {
                    let mut inputs = Vec::with_capacity(arity as usize);
                    for i in 0..arity {
                        let Some(input) = session.value(query.ctx, Z3_get_app_arg(z3, app, i), interrupt) else {
                            return Z3_L_UNDEF;
                        };
                        inputs.push(input);
                    }
                    sat::add_entry(z3, model, decl, &inputs, &value);
                }
            }
            if interrupt.stopped() {
                return Z3_L_UNDEF;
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
    unsafe fn value<'ctx>(&self, ctx: &'ctx Context, node: Z3_ast, interrupt: &Interrupt) -> Option<Ast<'ctx>> {
        if interrupt.stopped() {
            return None;
        }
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
            return Some(scalar(sort, term));
        }
        // 读取完整的常量数组及写链，保留数组等式和未显式读取位置的默认值。
        let domain = Z3_get_array_sort_domain(z3, sort);
        let range = Z3_get_array_sort_range(z3, sort);
        let mut stores = Vec::new();
        let mut value = loop {
            if interrupt.stopped() {
                return None;
            }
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
            if interrupt.stopped() {
                return None;
            }
            value = value.mk_store(&scalar(domain, index), &scalar(range, element));
        }
        Some(value)
    }

    unsafe fn translate(&mut self, node: Z3_ast, op: &Op, args: &mut Vec<Term>) -> Term {
        let tm = self.tm;
        match *op {
            Op::Small(sort, value) => bitwuzla_mk_bv_value_uint64(tm, self.translated.sorts[&sort], value),
            Op::Wide(sort, ref digits) => bitwuzla_mk_bv_value(tm, self.translated.sorts[&sort], digits.as_ptr(), 10),
            Op::ConstArray(sort) => bitwuzla_mk_const_array(tm, self.translated.sorts[&sort], args[0]),
            Op::Symbol(decl, range, ref domain) => {
                self.translated.applications.push(node);
                let symbol = *self.translated.functions.entry(decl).or_insert_with(|| {
                    let mut sort = self.translated.sorts[&range];
                    if !domain.is_empty() {
                        let inputs: Vec<_> = domain.iter().map(|ty| self.translated.sorts[ty]).collect();
                        sort = bitwuzla_mk_fun_sort(tm, inputs.len() as u64, inputs.as_ptr(), sort);
                    }
                    // 声明身份由指针区分，整数符号、同名重载和新鲜常量均不依赖打印名。
                    bitwuzla_mk_const(tm, sort, ptr::null())
                });
                if args.is_empty() {
                    return symbol;
                }
                args.insert(0, symbol);
                self.builtin(decl_kind::UNINTERPRETED, [0, 0], args)
            }
            Op::Builtin(kind, indices) => self.builtin(kind, indices, args),
        }
    }

    unsafe fn builtin(&self, kind: u32, indices: [u32; 2], args: &[Term]) -> Term {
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
        let index = |i: usize| u64::from(indices[i]);
        let bit = |value| bitwuzla_mk_bv_value_uint64(tm, bitwuzla_mk_bv_sort(tm, 1), value);
        let target = match kind {
            decl_kind::TRUE => return bitwuzla_mk_true(tm),
            decl_kind::FALSE => return bitwuzla_mk_false(tm),
            decl_kind::BIT0 => return bit(0),
            decl_kind::BIT1 => return bit(1),
            decl_kind::UNINTERPRETED => BITWUZLA_KIND_APPLY,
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
                let width = index(0);
                let extend = |arg| op(BITWUZLA_KIND_BV_SIGN_EXTEND, &[arg], &[width]);
                let product = op(BITWUZLA_KIND_BV_MUL, &[extend(args[0]), extend(args[1])], &[]);
                let min = bitwuzla_mk_bv_min_signed(tm, bitwuzla_mk_bv_sort(tm, width));
                return if kind == decl_kind::BSMUL_NO_OVFL {
                    op(BITWUZLA_KIND_BV_SLE, &[product, extend(op(BITWUZLA_KIND_BV_NOT, &[min], &[]))], &[])
                } else {
                    op(BITWUZLA_KIND_BV_SGE, &[product, extend(min)], &[])
                };
            }
            _ => panic!("Bitwuzla 不支持 Z3 算子 {kind}"),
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
fn optional_bool_proof_stops_before_asserting_translated_root() {
    use super::{query::tests::parse_assertion, Config, Z3Backend};
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::optional_bool_proof_stops_before_asserting_translated_root"
    )) {
        return;
    }
    let ctx = Context::new(Config::new());
    unsafe {
        let ast = parse_assertion(&ctx, c"(declare-const a Bool) (assert a)");
        let root = ast.z3_ast;
        let query = sat::Lowering::new(&ctx, None, Z3Backend::Bitwuzla, None);
        let until = Instant::now() + std::time::Duration::from_secs(60);
        let interrupt = Interrupt { until: Some(until), cancel: None };
        TEST_ASSERTIONS.set((root, 0));
        TEST_AFTER_TRANSLATE.set(Some(Box::new(move || sat::TEST_EXPIRED.set(until).unwrap())));
        assert!(Prefix::prepare(&query, None, [root].into_iter(), &[root], interrupt).is_none());
        assert_eq!(TEST_ASSERTIONS.get().1, 0);
    }
}

#[test]
fn bitwuzla_empty_prefix_needs_no_replay_or_retraction() {
    use super::{query::tests::parse_assertion, Config, Z3Backend};
    let ctx = Context::new(Config::new());
    unsafe {
        let base = parse_assertion(&ctx, c"(declare-const a Bool) (assert a)");
        let goal = parse_assertion(&ctx, c"(declare-const b Bool) (assert b)");
        let query = sat::Lowering::new(&ctx, None, Z3Backend::Bitwuzla, None);
        // 稳定断言未进入本次整式时，交集仍为空。相反目标不得继承上一轮的约束。
        let mut cache = None;
        for target in [goal.clone(), goal.mk_not()] {
            let interrupt = Interrupt { until: None, cancel: None };
            let (prefix, permanent) =
                Prefix::prepare(&query, cache, [base.z3_ast].into_iter(), &[target.z3_ast], interrupt).unwrap();
            assert!(prefix.session.replay.is_none());
            assert_eq!(bitwuzla_check_sat(prefix.session.solver), BITWUZLA_SAT);
            cache = prefix.retract(permanent);
            assert!(cache.is_none());
        }
    }
}

#[test]
fn bitwuzla_prefix_submits_new_stable_assertion_once_across_arms() {
    use super::{query::tests::parse_assertion, Config, Z3Backend};
    let ctx = Context::new(Config::new());
    unsafe {
        let base = parse_assertion(&ctx, c"(declare-const a Bool) (assert a)");
        let added = parse_assertion(&ctx, c"(declare-const b Bool) (assert b)");
        let arm = parse_assertion(&ctx, c"(declare-const g Bool) (assert g)");
        let mut query = sat::Lowering::new(&ctx, None, Z3Backend::Bitwuzla, None);
        let mut cache = None;
        TEST_ASSERTIONS.set((added.z3_ast, 0));
        for (len, guard) in [(1, arm.clone()), (2, arm.clone()), (2, arm.mk_not())] {
            let stable = [base.z3_ast, added.z3_ast];
            let mut roots = stable[..len].to_vec();
            roots.push(guard.z3_ast);
            query.incremental = Some(Incremental { stable: vec![], guards: vec![guard], cache: Default::default() });
            let interrupt = Interrupt { until: None, cancel: None };
            let (prefix, permanent) =
                Prefix::prepare(&query, cache, stable[..len].iter().copied(), &roots, interrupt).unwrap();
            assert_eq!(bitwuzla_check_sat(prefix.session.solver), BITWUZLA_SAT);
            cache = prefix.retract(permanent);
        }
        assert_eq!(TEST_ASSERTIONS.get().1, 1);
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
                Prefix::prepare(&query, cache.take(), [root.z3_ast].into_iter(), &[root.z3_ast], interrupt).unwrap();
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

#[test]
fn bitwuzla_unsat_assumptions_strip_mandatory_and_prioritize_primary_over_secondary() {
    use super::{query::tests::parse_assertion, Config, Z3Backend};
    let ctx = Context::new(Config::new());
    unsafe {
        let z3 = ctx.z3_ctx;
        // 基础公式要求 req1=true 且 req2=true，同时禁止 (not opt) 与 sec 同时成立。
        let formula = parse_assertion(
            &ctx,
            c"(declare-const req1 Bool)
            (declare-const req2 Bool)
            (declare-const opt Bool)
            (declare-const sec Bool)
            (assert (and req1 req2 (or opt (not sec))))",
        );
        let req1 = parse_assertion(&ctx, c"(declare-const req1 Bool) (assert (not req1))");
        let req2 = parse_assertion(&ctx, c"(declare-const req2 Bool) (assert (not req2))");
        let not_opt = parse_assertion(&ctx, c"(declare-const opt Bool) (assert (not opt))");
        let sec = parse_assertion(&ctx, c"(declare-const sec Bool) (assert sec)");

        let solver = super::new_z3_solver(z3, c"skip", None);
        Z3_solver_assert(z3, solver, formula.z3_ast);
        let query = sat::Lowering::new(&ctx, None, Z3Backend::Bitwuzla, Some(7));
        let outcome = check_assuming_relaxing_core(
            &query,
            solver,
            &[req1.z3_ast, req2.z3_ast, not_opt.z3_ast],
            Some(sec.z3_ast),
            None,
            8,
        );
        assert_eq!(outcome, CoreOutcome::Sat);
        let model = query.model.take().unwrap();
        let not_sec = sec.mk_not();
        assert!(witness_shadow::verify_complete_query(
            &ctx,
            model.model,
            &[formula.z3_ast, not_opt.z3_ast, not_sec.z3_ast],
            None,
        ));

        // 基础公式自身矛盾时，空 unsat_assumptions 立即返回 BaseUnsat。
        let contradictory = parse_assertion(&ctx, c"(declare-const req1 Bool) (assert (and req1 (not req1)))");
        Z3_solver_assert(z3, solver, contradictory.z3_ast);
        let unsat_outcome = check_assuming_relaxing_core(&query, solver, &[not_opt.z3_ast], None, None, 4);
        assert_eq!(unsat_outcome, CoreOutcome::BaseUnsat);
        Z3_solver_dec_ref(z3, solver);
    }
}

#[test]
fn bitwuzla_assuming_core_extracts_model_after_subdeadline_expiry_and_honors_cancel() {
    use super::{query::tests::parse_assertion, Config, Z3Backend};
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::bitwuzla_assuming_core_extracts_model_after_subdeadline_expiry_and_honors_cancel"
    )) {
        return;
    }
    let ctx = Context::new(Config::new());
    unsafe {
        let z3 = ctx.z3_ctx;
        let formula = parse_assertion(
            &ctx,
            c"(declare-const x (_ BitVec 8))
            (declare-const opt Bool)
            (assert (= x #x2a))",
        );
        let not_opt = parse_assertion(&ctx, c"(declare-const opt Bool) (assert (not opt))");
        let solver = super::new_z3_solver(z3, c"skip", None);
        Z3_solver_assert(z3, solver, formula.z3_ast);
        let query = sat::Lowering::new(&ctx, None, Z3Backend::Bitwuzla, Some(11));

        // 1. bitwuzla_check_sat_assuming 已返回 BITWUZLA_SAT 后探针子时限才刚到期：必须完整提取并交付 SAT 模型。
        let until = Instant::now() + std::time::Duration::from_secs(60);
        TEST_AFTER_ASSUMING_SAT.set(Some(Box::new(move || sat::TEST_EXPIRED.set(until).unwrap())));
        let outcome = check_assuming_relaxing_core(&query, solver, &[not_opt.z3_ast], None, Some(until), 4);
        assert_eq!(outcome, CoreOutcome::Sat);
        let model = query.model.take().unwrap();
        assert!(witness_shadow::verify_complete_query(&ctx, model.model, &[formula.z3_ast, not_opt.z3_ast], None,));

        // 2. 外层竞速取消信号 (EXACT_DONE) 已置位时，仍必须严格放弃提取并返回 Inconclusive。
        let cancel = Arc::new(AtomicBool::new(false));
        EXACT_DONE.set(Some(cancel.clone()));
        let cancel_on_sat = cancel.clone();
        TEST_AFTER_ASSUMING_SAT.set(Some(Box::new(move || cancel_on_sat.store(true, Ordering::Relaxed))));
        let canceled_outcome = check_assuming_relaxing_core(&query, solver, &[not_opt.z3_ast], None, None, 4);
        EXACT_DONE.set(None);
        assert_eq!(canceled_outcome, CoreOutcome::Inconclusive);
        assert!(query.model.take().is_none());

        Z3_solver_dec_ref(z3, solver);
    }
}

#[test]
fn bitwuzla_warm_session_shrinks_non_minimal_unsat_core_to_preserve_sparse_preference() {
    use super::{query::tests::parse_assertion, Config, Z3Backend};
    let ctx = Context::new(Config::new());
    unsafe {
        let z3 = ctx.z3_ctx;
        // 多元素冲突核 {!req1, !req2} (core.len() == 2 > 1) 与无关稀疏偏好 !opt 并存：
        // 触发同一温会话上的 core 复查分支，验证切片拷贝与二次 bitwuzla_get_unsat_assumptions 生命周期安全，
        // 剥离多元素冲突核后保留 !opt（剪除 64 位素数分解重约束）并在下一轮取得完整验证的 SAT 模型。
        let formula = parse_assertion(
            &ctx,
            c"(declare-const opt Bool)
            (declare-const req1 Bool)
            (declare-const req2 Bool)
            (declare-const x (_ BitVec 8))
            (declare-const a (_ BitVec 64))
            (declare-const b (_ BitVec 64))
            (assert (and
                (= x #x2a)
                (or req1 req2)
                (or (not opt)
                    (and (bvugt a #x0000000000000001)
                         (bvugt b #x0000000000000001)
                         (= (bvmul a b) #xffffffffffffffc5)))))",
        );
        let not_opt = parse_assertion(&ctx, c"(declare-const opt Bool) (assert (not opt))");
        let not_req1 = parse_assertion(&ctx, c"(declare-const req1 Bool) (assert (not req1))");
        let not_req2 = parse_assertion(&ctx, c"(declare-const req2 Bool) (assert (not req2))");

        let solver = super::new_z3_solver(z3, c"skip", None);
        Z3_solver_assert(z3, solver, formula.z3_ast);
        let query = sat::Lowering::new(&ctx, None, Z3Backend::Bitwuzla, Some(7));
        let outcome = check_assuming_relaxing_core(
            &query,
            solver,
            &[not_opt.z3_ast, not_req1.z3_ast, not_req2.z3_ast],
            None,
            None,
            4,
        );
        assert_eq!(outcome, CoreOutcome::Sat);
        let model = query.model.take().unwrap();
        assert!(witness_shadow::verify_complete_query(&ctx, model.model, &[formula.z3_ast, not_opt.z3_ast], None));
        Z3_solver_dec_ref(z3, solver);
    }
}
