//! Z3 timeout 调用边界。
//!
//! 前半部分封装 thread-interrupt 状态与 watchdog；后半部分集中封装所有受保护的
//! `Z3_*` 调用。local/thread-interrupt 的执行差异只在这些 wrapper 内选择。

use std::cell::{Cell, RefCell};
use std::convert::TryInto;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::sync::OnceLock;
use std::time::Duration;
use std::time::Instant;

use z3_sys::{
    Z3_ast, Z3_context, Z3_lbool, Z3_model, Z3_model_eval, Z3_solver, Z3_solver_check, Z3_solver_check_assumptions,
};

use crate::error::SmtError;
#[cfg(feature = "smt-thread-interrupt")]
use crate::error::Z3Timeout;
use crate::executor::stats::path_account;
use crate::log;
use crate::source_loc::SourceLoc;
#[cfg(feature = "smt-thread-interrupt")]
use crate::timeout::SmtTimeout;
use crate::timeout::{SmtCallStats, SmtOperation, TimeoutSmtDump};
use z3_sys::Z3_interrupt;

#[cfg(test)]
thread_local! {
    static TEST_QUERY_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static LAST_SOLVER_QUERY: std::cell::Cell<Option<(usize, usize)>> = const { std::cell::Cell::new(None) };
    pub(super) static TEST_BEFORE_ASSUMPTION_CHECK: Cell<Option<Box<dyn FnOnce(Z3_context, Z3_solver)>>> =
        const { Cell::new(None) };
}

#[cfg(all(test, feature = "smt-thread-interrupt"))]
thread_local! {
    pub(super) static TEST_WAIT_FOR_WATCHDOG: Cell<bool> = const { Cell::new(false) };
}

#[cfg(test)]
pub(super) fn test_query_count() -> usize {
    TEST_QUERY_COUNT.with(std::cell::Cell::get)
}

#[cfg(test)]
pub(super) fn last_solver_query() -> (usize, usize) {
    LAST_SOLVER_QUERY.with(|last| last.get().expect("尚未执行求解查询"))
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(super) enum Z3TimeoutError {
    #[cfg_attr(not(feature = "smt-thread-interrupt"), allow(dead_code))]
    Interrupted(Duration),
}

struct Z3InterruptHandle {
    context: Z3_context,
    interrupted: bool,
}

unsafe impl Send for Z3InterruptHandle {}
unsafe impl Sync for Z3InterruptHandle {}

impl Z3InterruptHandle {
    fn from_context(context: Z3_context) -> Self {
        Z3InterruptHandle { context, interrupted: false }
    }

    fn interrupt(&self) {
        unsafe { Z3_interrupt(self.context) }
    }
}

// 每个调用线程只登记一个槽。不同 worker 在热路径上不竞争同一把锁。
// 槽锁覆盖中断本身，确保返回调用方时不存在仍在使用旧 Context 的中断线程。
type CallSlot = std::sync::Mutex<Option<Z3InterruptHandle>>;
static PROGRAM_CHECKS: std::sync::Mutex<Vec<Arc<CallSlot>>> = std::sync::Mutex::new(Vec::new());

struct ThreadSlot(Arc<CallSlot>);

impl ThreadSlot {
    fn new() -> Self {
        let slot = Arc::new(CallSlot::default());
        PROGRAM_CHECKS.lock().unwrap().push(slot.clone());
        Self(slot)
    }
}

impl Drop for ThreadSlot {
    fn drop(&mut self) {
        PROGRAM_CHECKS.lock().unwrap().retain(|slot| !Arc::ptr_eq(slot, &self.0));
    }
}

thread_local! {
    static SLOT: ThreadSlot = ThreadSlot::new();
}

pub(crate) fn interrupt_program_checks() {
    for slot in PROGRAM_CHECKS.lock().unwrap().iter() {
        if let Some(handle) = slot.lock().unwrap().as_mut() {
            handle.interrupted = true;
            handle.interrupt();
        }
    }
}

struct ActiveCall<'a>(&'a CallSlot, &'a Cell<bool>);
impl Drop for ActiveCall<'_> {
    fn drop(&mut self) {
        self.1.set(self.0.lock().unwrap().take().unwrap().interrupted);
    }
}

fn clear_context_cancellation(context: Z3_context) {
    unsafe {
        // Z3_interrupt 直接设置 Context 的资源取消状态，即使目标调用已经退出。
        // 空求解器的原生 check 进入并退出 scoped_rlimit，清除取消状态，保留原求解器的栈。
        let empty = z3_sys::Z3_mk_solver(context);
        z3_sys::Z3_solver_inc_ref(context, empty);
        assert_eq!(Z3_solver_check(context, empty), z3_sys::Z3_L_TRUE, "清除 Z3 Context 的取消状态失败");
        z3_sys::Z3_solver_dec_ref(context, empty);
    }
}

pub(super) fn program_call<T>(context: Z3_context, call: impl FnOnce() -> T) -> Option<T> {
    use crate::executor::program_control;
    if !program_control::checks_enabled() {
        return Some(call());
    }
    SLOT.with(|slot| {
        {
            let mut active = slot.0.lock().unwrap();
            if program_control::stopping() {
                return None;
            }
            *active = Some(Z3InterruptHandle::from_context(context));
        }
        let interrupted = Cell::new(false);
        let guard = ActiveCall(&slot.0, &interrupted);
        let value = call();
        drop(guard);
        if interrupted.get() {
            clear_context_cancellation(context);
        }
        let stopped = program_control::stopping();
        (!stopped && !interrupted.get()).then_some(value)
    })
}

fn solver_check(context: Z3_context, solver: Z3_solver, assumptions: &[Z3_ast], count: u32) -> Z3_lbool {
    program_call(context, || unsafe {
        if let Some(counter) = NATIVE_CHECK_COUNT.get() {
            counter.fetch_add(1, Ordering::Relaxed);
        }
        if assumptions.is_empty() {
            Z3_solver_check(context, solver)
        } else {
            Z3_solver_check_assumptions(context, solver, count, assumptions.as_ptr())
        }
    })
    .unwrap_or(z3_sys::Z3_L_UNDEF)
}

static NATIVE_CHECK_COUNT: OnceLock<AtomicU64> = OnceLock::new();

/// 为一次独立执行启用原生 Z3 检查计数，覆盖所有工作线程。
pub fn enable_native_check_count() {
    assert!(NATIVE_CHECK_COUNT.set(AtomicU64::new(0)).is_ok(), "原生检查计数只能启用一次");
}

/// 读取被测执行的原生检查次数，计算点在 FFI 调用前。
pub fn native_check_count() -> u64 {
    NATIVE_CHECK_COUNT.get().expect("须先启用原生检查计数").load(Ordering::Relaxed)
}

static OPERATION_TIMEOUT: OnceLock<Option<Duration>> = OnceLock::new();

/// 单次 SMT 调用的实际限时。启用线程中断且显式配置正值时才有限时。
pub fn configured_operation_timeout() -> Option<Duration> {
    #[cfg(feature = "smt-thread-interrupt")]
    {
        OPERATION_TIMEOUT.get().copied().flatten()
    }
    #[cfg(not(feature = "smt-thread-interrupt"))]
    {
        None
    }
}

// 每条路径的 SMT 调用统计。一个 worker 线程同一时刻只推进一条路径；调度器在 fork 时
// 将其冻结到 Frame，并在任务恢复时写回这个线程局部变量。统计本身只有几个标量，始终开启。
thread_local! {
    static PATH_SMT_STATS: RefCell<SmtCallStats> = const { RefCell::new(SmtCallStats::empty()) };
    // 实际完成的查询属于当前线程，路径恢复和事务回滚不能抹去这部分工作。
    static THREAD_SMT_CHECKS: Cell<u64> = const { Cell::new(0) };
}

/// 有界短探针逐查询记录；开关关闭时不计算事件、时钟或快照。
pub(crate) fn probe_query_timings_enabled() -> bool {
    crate::config::RegionOptions::current().probe_query_timings
}
pub(super) fn probe_query_active() -> bool {
    probe_query_timings_enabled() && crate::executor::program_control::reason().is_none()
}
pub(crate) fn probe_query_event(event: impl FnOnce() -> serde_json::Value) {
    if !probe_query_active() {
        return;
    }
    let _scope = path_account::Scope::enter(path_account::Category::Log);
    static START: OnceLock<Instant> = OnceLock::new();
    static EMITTED: [std::sync::atomic::AtomicUsize; 3] = [const { std::sync::atomic::AtomicUsize::new(0) }; 3];
    let clock = START.get_or_init(Instant::now);
    let event = event();
    let (bucket, limit) = match event["type"].as_str() {
        Some("check") => (0, 200_000),
        Some("round") => (1, 8192),
        _ => (2, 250_000),
    };
    let ordinal = EMITTED[bucket].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    if ordinal <= limit {
        let event = if ordinal == limit {
            serde_json::json!({"type":"truncated", "bucket":bucket,"limit":limit})
        } else {
            event
        };
        crate::log::json_detail("", || {
            serde_json::json!({"kind":"probe_query_event",
            "wall_seconds":clock.elapsed().as_secs_f64(),
            "thread":format!("{:?}",std::thread::current().id()), "event":event})
        });
    }
}

/// 并行错误叶先带回调用记录，由发布者按叶顺序计数和输出。
#[derive(Clone, Copy)]
pub(crate) struct ArmErrorSmtCall {
    operation: SmtOperation,
    source: SourceLoc,
    wall: Duration,
    timed_out: bool,
}

thread_local! {
    static ARM_ERROR_CALL: Cell<Option<Option<ArmErrorSmtCall>>> = const { Cell::new(None) };
}

impl ArmErrorSmtCall {
    pub(crate) fn capture<T>(check: impl FnOnce() -> T) -> (T, Option<Self>) {
        assert!(ARM_ERROR_CALL.replace(Some(None)).is_none(), "错误叶只可登记一次调用");
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                ARM_ERROR_CALL.set(None);
            }
        }
        let _reset = Reset;
        let result = check();
        (result, ARM_ERROR_CALL.take().unwrap())
    }

    pub(crate) fn publish(self) {
        record_path_smt_call(self.operation, self.source, self.wall, self.timed_out);
    }
}

fn record_path_smt_call(operation: SmtOperation, source_loc: SourceLoc, wall: Duration, timed_out: bool) {
    if let Some(previous) = ARM_ERROR_CALL.get() {
        assert!(previous.is_none(), "单个错误叶只能触发一次增量 SMT 查询");
        ARM_ERROR_CALL.set(Some(Some(ArmErrorSmtCall { operation, source: source_loc, wall, timed_out })));
        return;
    }
    if matches!(operation, SmtOperation::CheckSat | SmtOperation::CheckSatAssuming) {
        THREAD_SMT_CHECKS.with(|checks| checks.set(checks.get() + 1));
        probe_query_event(|| {
            serde_json::json!({"type":"check", "operation":format!("{operation:?}"), "seconds":wall.as_secs_f64(), "source":source_loc, "timed_out":timed_out,
            "purpose":crate::executor::stats::region_progress::query_label()})
        });
    }
    PATH_SMT_STATS.with(|stats| stats.borrow_mut().record(operation, source_loc, wall, timed_out));
    crate::executor::stats::merge_timing::record_smt_call(operation, wall);
    // 只持久记录慢查询，避免全量SMT样本随长任务占用额外内存。
    if wall >= Duration::from_secs(1) && crate::executor::program_control::reason().is_none() {
        crate::log!(
            log::VERBOSE,
            format!(
                "SLOW_SMT {}",
                serde_json::json!({
                    "operation": format!("{:?}", operation), "source_loc": source_loc,
                    "wall_seconds": wall.as_secs_f64(), "timed_out": timed_out
                })
            )
        );
    }
}

/// 清空当前线程的路径级 SMT 统计。
pub fn reset_path_smt_stats() {
    PATH_SMT_STATS.with(|stats| *stats.borrow_mut() = SmtCallStats::empty())
}

/// 读取当前线程的路径级 SMT 统计。
pub fn path_smt_stats() -> SmtCallStats {
    PATH_SMT_STATS.with(|stats| stats.borrow().clone())
}

pub(crate) fn thread_smt_check_count() -> u64 {
    THREAD_SMT_CHECKS.with(Cell::get)
}

/// 用调度快照恢复当前线程正在推进的路径级 SMT 统计。
pub fn restore_path_smt_stats(stats: SmtCallStats) {
    probe_query_event(|| serde_json::json!({"type":"task_restore"}));
    PATH_SMT_STATS.with(|current| *current.borrow_mut() = stats)
}

// 修改这个值即可同时调整最慢和最快求解耗时的输出条数。
#[cfg(feature = "smtperf")]
const SMTPERF_EXTREME_COUNT: usize = 3;

#[cfg(feature = "smtperf")]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct SmtSolveTiming {
    operation: SmtOperation,
    duration: Duration,
}

#[cfg(feature = "smtperf")]
thread_local! {
    static SMT_SOLVE_TIMINGS: RefCell<Vec<SmtSolveTiming>> = RefCell::new(Vec::new());
}

#[cfg(feature = "smtperf")]
fn record_solve_result<T>(operation: SmtOperation, duration: Duration, result: &Result<T, Z3TimeoutError>) {
    if result.is_ok() {
        SMT_SOLVE_TIMINGS.with(|timings| timings.borrow_mut().push(SmtSolveTiming { operation, duration }));
    }
}

#[cfg(feature = "smtperf")]
fn solve_timing_extremes(timings: &[SmtSolveTiming], count: usize) -> (Vec<&SmtSolveTiming>, Vec<&SmtSolveTiming>) {
    let mut sorted: Vec<_> = timings.iter().collect();
    sorted.sort_by_key(|timing| timing.duration);

    let fastest = sorted.iter().take(count).copied().collect();
    let slowest = sorted.iter().rev().take(count).copied().collect();
    (slowest, fastest)
}

#[cfg(feature = "smtperf")]
fn solve_timing_report(timings: &[SmtSolveTiming]) -> String {
    let (slowest, fastest) = solve_timing_extremes(timings, SMTPERF_EXTREME_COUNT);
    let mut msg = format!("SMT 未超时求解耗时样本总数: {}\n", timings.len());

    for (index, timing) in slowest.iter().enumerate() {
        msg += &format!(
            "SMT 最慢 #{}: {}us, operation: {:?}\n",
            index + 1,
            timing.duration.as_micros(),
            timing.operation,
        );
    }
    for (index, timing) in fastest.iter().enumerate() {
        msg += &format!(
            "SMT 最快 #{}: {}us, operation: {:?}\n",
            index + 1,
            timing.duration.as_micros(),
            timing.operation,
        );
    }

    msg
}

#[cfg(feature = "smtperf")]
pub(super) fn take_smtperf_report() -> String {
    let timings = SMT_SOLVE_TIMINGS.with(|timings| std::mem::take(&mut *timings.borrow_mut()));
    solve_timing_report(&timings)
}

pub fn configure_z3_timeout(timeout: Option<Duration>) {
    if let Some(timeout) = timeout {
        assert!(timeout.as_millis() > 0, "Z3 timeout must be at least one millisecond");
    }
    let configured = OPERATION_TIMEOUT.get_or_init(|| timeout);
    assert_eq!(*configured, timeout, "Z3 timeout was configured more than once with different values");
}

pub(super) fn timeout_error(
    operation: SmtOperation,
    source_loc: SourceLoc,
    operation_wall: Duration,
    limit: Duration,
    dump: Arc<TimeoutSmtDump>,
) -> SmtError {
    #[cfg(feature = "smt-thread-interrupt")]
    {
        SmtError::Z3Timeout(Z3Timeout::Interrupted(Arc::new(SmtTimeout {
            source_loc,
            operation,
            query_purpose: crate::executor::stats::region_progress::query_label(),
            limit,
            operation_wall,
            dump,
        })))
    }
    #[cfg(not(feature = "smt-thread-interrupt"))]
    {
        drop((operation, source_loc, operation_wall, limit, dump));
        panic!("local Z3 wrapper reported an interrupt")
    }
}

#[cfg(feature = "smt-thread-interrupt")]
fn thread_interrupt_call<T>(context: Z3_context, call: impl FnOnce() -> T) -> Result<T, Z3TimeoutError> {
    match configured_operation_timeout() {
        Some(timeout) => thread_interrupt_call_with_timeout(context, timeout, call),
        None => Ok(call()),
    }
}

#[cfg(feature = "smt-thread-interrupt")]
fn thread_interrupt_call_with_timeout<T>(
    context: Z3_context,
    duration: Duration,
    call: impl FnOnce() -> T,
) -> Result<T, Z3TimeoutError> {
    assert!(!duration.is_zero(), "thread-interrupt timeout must be non-zero");
    let interrupt = Z3InterruptHandle::from_context(context);
    const ACTIVE: u8 = 0;
    const COMPLETED: u8 = 1;
    const INTERRUPTING: u8 = 2;
    let call_state = Arc::new(std::sync::atomic::AtomicU8::new(ACTIVE));
    let result = std::thread::scope(|scope| {
        let (armed_tx, armed_rx) = std::sync::mpsc::sync_channel::<()>(0);
        let (completed_tx, completed_rx) = std::sync::mpsc::channel::<()>();
        let watchdog_state = Arc::clone(&call_state);
        let watchdog = scope.spawn(move || {
            let deadline = Instant::now().checked_add(duration).expect("thread-interrupt deadline overflow");
            armed_tx.send(()).expect("thread-interrupt caller disappeared before watchdog was armed");
            match completed_rx.recv_timeout(deadline.saturating_duration_since(Instant::now())) {
                Ok(()) => (),
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                    if watchdog_state
                        .compare_exchange(
                            ACTIVE,
                            INTERRUPTING,
                            std::sync::atomic::Ordering::AcqRel,
                            std::sync::atomic::Ordering::Acquire,
                        )
                        .is_ok()
                    {
                        interrupt.interrupt();
                    }
                }
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => (),
            }
        });
        #[cfg(test)]
        if TEST_WAIT_FOR_WATCHDOG.replace(false) {
            // 先完成原生调用，再让看门线程到限，固定完成状态与超时状态的先后顺序。
            let result = call();
            armed_rx.recv().expect("thread-interrupt watchdog exited before it was armed");
            watchdog.join().expect("thread-interrupt watchdog panicked");
            return result;
        }
        armed_rx.recv().expect("thread-interrupt watchdog exited before it was armed");
        let result = call();
        match call_state.compare_exchange(
            ACTIVE,
            COMPLETED,
            std::sync::atomic::Ordering::AcqRel,
            std::sync::atomic::Ordering::Acquire,
        ) {
            Ok(_) | Err(INTERRUPTING) => (),
            Err(COMPLETED) => panic!("thread-interrupt Z3 FFI completion was recorded twice"),
            Err(state) => panic!("thread-interrupt Z3 FFI entered an invalid state {}", state),
        }
        let _ = completed_tx.send(());
        watchdog.join().expect("thread-interrupt watchdog panicked");
        result
    });
    if call_state.load(std::sync::atomic::Ordering::Acquire) == INTERRUPTING {
        Err(Z3TimeoutError::Interrupted(duration))
    } else {
        Ok(result)
    }
}

macro_rules! interruptible_z3_call {
    ($operation:expr, $source_loc:expr, $context:expr, $formula_size:expr, $call:expr) => {{
        let started = Instant::now();
        let account = path_account::Scope::smt(started);
        let result = interruptible_z3_call!($context, {
            let timer = crate::executor::stats::region_progress::WorkTimer::start(
                if matches!($operation, SmtOperation::ModelEval) {
                    crate::executor::stats::region_progress::WorkKind::ModelEval
                } else {
                    crate::executor::stats::region_progress::WorkKind::Z3Check
                },
            );
            let value = $call;
            drop(timer);
            value
        });
        let elapsed = started.elapsed();
        account.finish_query(started, elapsed, $operation, $source_loc, $formula_size);
        record_path_smt_call($operation, $source_loc, elapsed, result.is_err());
        #[cfg(feature = "smtperf")]
        record_solve_result($operation, elapsed, &result);
        result
    }};
    ($context:expr, $call:expr) => {{
        #[cfg(feature = "smt-thread-interrupt")]
        {
            thread_interrupt_call($context, || $call)
        }
        #[cfg(not(feature = "smt-thread-interrupt"))]
        {
            Ok($call)
        }
    }};
}

fn formula_size(context: Z3_context, solver: Z3_solver, assumptions: usize) -> (u32, usize) {
    unsafe {
        let vector = z3_sys::Z3_solver_get_assertions(context, solver);
        z3_sys::Z3_ast_vector_inc_ref(context, vector);
        let assertions = z3_sys::Z3_ast_vector_size(context, vector);
        z3_sys::Z3_ast_vector_dec_ref(context, vector);
        (assertions, assumptions)
    }
}

fn checked_solver_call(
    operation: SmtOperation,
    source: SourceLoc,
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
) -> Result<Z3_lbool, Z3TimeoutError> {
    let count = assumptions.len().try_into().expect("Z3 查询假设数量超出上限");
    #[cfg(feature = "smt-thread-interrupt")]
    let started = Instant::now();
    let result = interruptible_z3_call!(
        operation,
        source,
        context,
        || { Some(formula_size(context, solver, assumptions.len())) },
        solver_check(context, solver, assumptions, count)
    );
    #[cfg(feature = "smt-thread-interrupt")]
    if let Err(Z3TimeoutError::Interrupted(limit)) = result {
        report_check_timeout(operation, source, context, solver, assumptions, limit, started.elapsed());
    }
    result
}

#[cfg(feature = "smt-thread-interrupt")]
fn report_check_timeout(
    operation: SmtOperation,
    source: SourceLoc,
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    limit: Duration,
    elapsed: Duration,
) {
    super::timeout_report::report_timeout(operation, source, limit, elapsed, || unsafe {
        let text = super::dump::native_solver_smt2(context, solver, assumptions);
        let mut stats = super::dump::native_solver_stats(context, solver);
        stats["assumptions"] = serde_json::json!(assumptions.len());
        (text, stats)
    });
}

#[allow(non_snake_case)]
pub(super) fn timeout_Z3_solver_check(
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    source_loc: SourceLoc,
) -> Result<Z3_lbool, Z3TimeoutError> {
    #[cfg(test)]
    LAST_SOLVER_QUERY.with(|last| {
        TEST_QUERY_COUNT.with(|count| count.set(count.get() + 1));
        last.set(Some((solver as usize, assumptions.len())));
    });
    #[cfg(test)]
    if let Some(result) = super::test_queries::next() {
        return Ok(result);
    }
    checked_solver_call(SmtOperation::CheckSat, source_loc, context, solver, assumptions)
}

/// 使用调用方给出的时限，例如终态重解的预算。
#[allow(non_snake_case)]
pub(super) fn timeout_Z3_solver_check_deadline(
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    source_loc: SourceLoc,
    deadline: Duration,
) -> Result<Z3_lbool, Z3TimeoutError> {
    #[cfg(test)]
    LAST_SOLVER_QUERY.with(|last| {
        TEST_QUERY_COUNT.with(|count| count.set(count.get() + 1));
        last.set(Some((solver as usize, assumptions.len())));
    });
    let started = Instant::now();
    #[cfg(test)]
    if let Some(result) = super::test_queries::next() {
        return Ok(result);
    }
    let count = assumptions.len().try_into().expect("Z3 查询假设数量超出上限");
    let account = path_account::Scope::smt(started);
    let check = || {
        let timer = crate::executor::stats::region_progress::WorkTimer::start(
            crate::executor::stats::region_progress::WorkKind::Z3Check,
        );
        let result = solver_check(context, solver, assumptions, count);
        drop(timer);
        result
    };
    let result = {
        #[cfg(feature = "smt-thread-interrupt")]
        {
            thread_interrupt_call_with_timeout(context, deadline, check)
        }
        #[cfg(not(feature = "smt-thread-interrupt"))]
        {
            let _ = deadline;
            Ok(check())
        }
    };
    let elapsed = started.elapsed();
    account.finish_query(started, elapsed, SmtOperation::CheckSat, source_loc, || {
        Some(formula_size(context, solver, assumptions.len()))
    });
    record_path_smt_call(SmtOperation::CheckSat, source_loc, elapsed, result.is_err());
    #[cfg(feature = "smtperf")]
    record_solve_result(SmtOperation::CheckSat, started.elapsed(), &result);
    #[cfg(feature = "smt-thread-interrupt")]
    if let Err(Z3TimeoutError::Interrupted(limit)) = result {
        report_check_timeout(SmtOperation::CheckSat, source_loc, context, solver, assumptions, limit, elapsed);
    }
    result
}

#[allow(non_snake_case)]
pub(super) fn timeout_Z3_solver_check_assumptions(
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    source_loc: SourceLoc,
) -> Result<Z3_lbool, Z3TimeoutError> {
    #[cfg(test)]
    LAST_SOLVER_QUERY.with(|last| {
        TEST_QUERY_COUNT.with(|count| count.set(count.get() + 1));
        last.set(Some((solver as usize, assumptions.len())));
    });
    #[cfg(test)]
    if let Some(before_check) = TEST_BEFORE_ASSUMPTION_CHECK.take() {
        before_check(context, solver);
    }
    #[cfg(test)]
    if let Some(result) = super::test_queries::next() {
        return Ok(result);
    }
    checked_solver_call(SmtOperation::CheckSatAssuming, source_loc, context, solver, assumptions)
}

#[allow(non_snake_case)]
pub(super) fn timeout_Z3_model_eval(
    context: Z3_context,
    model: Z3_model,
    ast: Z3_ast,
    model_completion: bool,
    result: &mut Z3_ast,
    source_loc: SourceLoc,
) -> Result<bool, Z3TimeoutError> {
    interruptible_z3_call!(SmtOperation::ModelEval, source_loc, context, || None, unsafe {
        Z3_model_eval(context, model, ast, model_completion, result)
    })
}

#[cfg(all(test, not(feature = "smt-thread-interrupt")))]
mod direct_tests {
    use super::*;
    use crate::timeout::SmtDumpSource;

    struct TestDump;

    #[test]
    fn program_interrupt_leaves_native_solver_scopes_usable() {
        use crate::executor::program_control::CheckScope;
        use crate::smt::{Config, Context};

        let context = Context::new(Config::new());
        let z3 = context.z3_ctx;
        let _checks = CheckScope::enter(true);
        unsafe {
            // 保留真实 Z3 错误供断言检查，避免默认处理器终止测试进程。
            z3_sys::Z3_set_error_handler(z3, None);
            let solver = z3_sys::Z3_mk_solver(z3);
            z3_sys::Z3_solver_inc_ref(z3, solver);
            z3_sys::Z3_solver_push(z3, solver);
            // watchdog 可能在原生调用已返回、Rust 尚未注销槽时中断。
            program_call(z3, interrupt_program_checks);
            z3_sys::Z3_solver_push(z3, solver);
            let error = z3_sys::Z3_get_error_code(z3);
            let scopes = z3_sys::Z3_solver_get_num_scopes(z3, solver);
            z3_sys::Z3_solver_pop(z3, solver, scopes);
            z3_sys::Z3_solver_dec_ref(z3, solver);

            assert_eq!(error, z3_sys::ErrorCode::OK);
            assert_eq!(scopes, 2);
        }
    }

    impl SmtDumpSource for TestDump {
        fn materialize(&self) -> Result<String, String> {
            Ok("(check-sat)\n".to_string())
        }
    }

    #[test]
    #[should_panic(expected = "local Z3 wrapper reported an interrupt")]
    fn direct_timeout_error_panics() {
        assert_eq!(configured_operation_timeout(), None);
        timeout_error(
            SmtOperation::CheckSat,
            SourceLoc::unknown(),
            Duration::from_secs(1),
            Duration::from_millis(100),
            Arc::new(TimeoutSmtDump::new(Arc::new(TestDump))),
        );
    }
}

#[cfg(all(test, feature = "smt-thread-interrupt"))]
mod tests {
    use super::*;
    use crate::smt::{Config, Context};

    #[test]
    fn thread_timeout_waits_for_the_wrapped_call_to_return() {
        let context = Context::new(Config::new());
        let started = Instant::now();
        let result = thread_interrupt_call_with_timeout(context.z3_ctx, Duration::from_millis(10), || {
            std::thread::sleep(Duration::from_millis(40));
            7
        });
        assert_eq!(result, Err(Z3TimeoutError::Interrupted(Duration::from_millis(10))));
        assert!(started.elapsed() >= Duration::from_millis(40));
    }
}

#[cfg(all(test, feature = "smtperf"))]
mod smtperf_tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::smt::smtlib::{Exp, Ty};
    use crate::smt::{Config, Context, SmtResult, Solver};
    use z3_sys::Z3_L_TRUE;

    #[test]
    fn smtperf_wrapper_only_records_completed_solve_times() {
        let completed = Ok(Z3_L_TRUE);
        let timed_out: Result<Z3_lbool, Z3TimeoutError> = Err(Z3TimeoutError::Interrupted(Duration::from_millis(10)));

        record_solve_result(SmtOperation::CheckSat, Duration::from_millis(7), &completed);
        record_solve_result(SmtOperation::CheckSatAssuming, Duration::from_secs(10), &timed_out);

        let report = take_smtperf_report();
        assert!(report.contains("SMT 未超时求解耗时样本总数: 1"));
        assert!(report.contains("7000us"));
        assert!(!report.contains("10000000us"));
    }

    #[test]
    fn smtperf_wrapper_selects_requested_slowest_and_fastest_solve_times() {
        let timings: Vec<_> = [9, 1, 7, 3, 5, 2, 8]
            .into_iter()
            .map(|millis| SmtSolveTiming { operation: SmtOperation::CheckSat, duration: Duration::from_millis(millis) })
            .collect();

        let (slowest, fastest) = solve_timing_extremes(&timings, 3);
        let slowest: Vec<_> = slowest.iter().map(|timing| timing.duration.as_millis()).collect();
        let fastest: Vec<_> = fastest.iter().map(|timing| timing.duration.as_millis()).collect();

        assert_eq!(slowest, vec![9, 8, 7]);
        assert_eq!(fastest, vec![1, 2, 3]);
    }

    #[test]
    fn smtperf_generic_wrapper_records_operation() {
        let context = Context::new(Config::new());
        assert!(!context.z3_ctx.is_null());
        let result =
            interruptible_z3_call!(SmtOperation::ModelEval, SourceLoc::unknown(), context.z3_ctx, || None, true);

        assert_eq!(result, Ok(true));
        let report = take_smtperf_report();
        assert!(report.contains("SMT 未超时求解耗时样本总数: 1"));
        assert!(report.contains("operation: ModelEval"));
    }

    #[test]
    fn smtperf_solver_wrapper_collects_check_sat() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        let mut assumed = Solver::<B64>::new(&context);
        let condition = assumed.declare_const(Ty::Bool, info);
        assert_eq!(assumed.check_sat_with(&Exp::Var(condition), info), SmtResult::Sat);

        let operations = SMT_SOLVE_TIMINGS
            .with(|timings| timings.borrow().iter().map(|timing| timing.operation).collect::<Vec<_>>());
        assert_eq!(operations, [SmtOperation::CheckSat, SmtOperation::CheckSatAssuming]);
    }
}
