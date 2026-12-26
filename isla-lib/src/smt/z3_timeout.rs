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
    pub(super) static TEST_ON_SUBSTITUTION: Cell<Option<Box<dyn FnOnce()>>> = const { Cell::new(None) };
}

#[cfg(test)]
thread_local! {
    pub(super) static TEST_OPTIONAL_BOOL_PROOF_BUDGET: Cell<Duration> = const { Cell::new(OPTIONAL_BOOL_PROOF_BUDGET) };
    pub(super) static TEST_WAIT_FOR_WATCHDOG: Cell<bool> = const { Cell::new(false) };
    pub(super) static TEST_ON_ARM: Cell<Option<std::sync::mpsc::Sender<()>>> = const { Cell::new(None) };
    pub(super) static TEST_AFTER_WATCHDOG: Cell<Option<Box<dyn FnOnce()>>> = const { Cell::new(None) };
    pub(super) static TEST_INTERRUPT_NEXT_MODEL_EVAL: Cell<bool> = const { Cell::new(false) };
    pub(super) static TEST_AFTER_MODEL_EVAL: Cell<Option<Box<dyn FnOnce(bool)>>> = const { Cell::new(None) };
    pub(super) static TEST_EXPECT_MODEL_CANCELED: Cell<bool> = const { Cell::new(false) };
    pub(super) static TEST_EXPECT_CHECK_CANCELED: Cell<bool> = const { Cell::new(false) };
    static TEST_WATCHDOG_STARTS: Cell<usize> = const { Cell::new(0) };
}

#[cfg(test)]
pub(super) fn test_query_count() -> usize {
    TEST_QUERY_COUNT.with(std::cell::Cell::get)
}

#[cfg(test)]
pub(super) fn last_solver_query() -> (usize, usize) {
    LAST_SOLVER_QUERY.with(|last| last.get().expect("尚未执行求解查询"))
}

#[cfg(test)]
pub(super) fn model_eval_test_hook_armed() -> bool {
    TEST_INTERRUPT_NEXT_MODEL_EVAL.get() || {
        let callback = TEST_AFTER_MODEL_EVAL.take();
        let armed = callback.is_some();
        TEST_AFTER_MODEL_EVAL.set(callback);
        armed
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(super) enum Z3TimeoutError {
    ProgramStopped,
    #[cfg_attr(not(feature = "smt-thread-interrupt"), allow(dead_code))]
    Interrupted(Duration),
}

pub(super) struct Z3InterruptHandle {
    context: Z3_context,
    interrupted: bool,
}

unsafe impl Send for Z3InterruptHandle {}
unsafe impl Sync for Z3InterruptHandle {}

impl Z3InterruptHandle {
    pub(super) fn from_context(context: Z3_context) -> Self {
        Z3InterruptHandle { context, interrupted: false }
    }

    pub(super) fn interrupt(&self) {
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

struct ClearCancellation {
    context: Z3_context,
    program: Cell<bool>,
    query: Cell<bool>,
}

impl ClearCancellation {
    fn new(context: Z3_context) -> Self {
        Self { context, program: Cell::new(false), query: Cell::new(false) }
    }
}

impl Drop for ClearCancellation {
    fn drop(&mut self) {
        if self.program.get() || self.query.get() {
            clear_context_cancellation(self.context);
        }
    }
}

fn registered_program_call<T>(context: Z3_context, interrupted: &Cell<bool>, call: impl FnOnce() -> T) -> Option<T> {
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
            assert!(active.replace(Z3InterruptHandle::from_context(context)).is_none(), "整场中断槽已有调用");
        }
        let guard = ActiveCall(&slot.0, interrupted);
        let value = call();
        drop(guard);
        let stopped = program_control::stopping();
        (!stopped && !interrupted.get()).then_some(value)
    })
}

pub(super) fn program_call<T>(context: Z3_context, call: impl FnOnce() -> T) -> Option<T> {
    let clear = ClearCancellation::new(context);
    // 化简与代入只登记一次中断，局部试探、软超时和可选证明取较早的截止时间。
    let proof = optional_bool_deadline();
    if let Some(local) = effective_local_deadline().into_iter().chain(proof).min_by_key(|d| d.until) {
        return registered_program_call(context, &clear.program, || {
            match watchdog::call_until(context, local.until, local.limit, &clear.query, SmtOperation::CheckSat, call) {
                Ok(value) => value,
                Err(Z3TimeoutError::Interrupted(_)) => None,
                Err(Z3TimeoutError::ProgramStopped) => unreachable!(),
            }
        })?;
    }
    registered_program_call(context, &clear.program, call)
}

fn solver_check(context: Z3_context, solver: Z3_solver, assumptions: &[Z3_ast], count: u32) -> Z3_lbool {
    unsafe {
        let result = if assumptions.is_empty() {
            Z3_solver_check(context, solver)
        } else {
            Z3_solver_check_assumptions(context, solver, count, assumptions.as_ptr())
        };
        #[cfg(all(test, feature = "smt-thread-interrupt"))]
        if TEST_EXPECT_CHECK_CANCELED.replace(false) {
            assert_eq!(result, z3_sys::Z3_L_UNDEF, "看门线程必须在原生检查开始后再次发出取消");
            let reason = std::ffi::CStr::from_ptr(z3_sys::Z3_solver_get_reason_unknown(context, solver));
            assert!(matches!(reason.to_bytes(), b"canceled" | b"sat.canceled" | b"interrupted"), "{reason:?}");
        }
        result
    }
}

static NATIVE_CHECK_COUNT: OnceLock<AtomicU64> = OnceLock::new();

pub(super) fn count_native_check() {
    if let Some(counter) = NATIVE_CHECK_COUNT.get() {
        counter.fetch_add(1, Ordering::Relaxed);
    }
}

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

pub(super) fn record_path_smt_call(operation: SmtOperation, source_loc: SourceLoc, wall: Duration, timed_out: bool) {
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

/// 准备或收尾时到期，原生调用次数与耗时仍只由 timed_call 记录。
pub(super) fn record_logical_timeout(wall: Duration) {
    PATH_SMT_STATS.with_borrow_mut(|stats| stats.record_timeout(wall));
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

// 仅限制可选布尔反证。到期后保留符号值，强制查询仍使用原有时限。
const OPTIONAL_BOOL_PROOF_BUDGET: Duration = Duration::from_millis(250);

#[derive(Clone, Copy)]
pub(super) struct QueryDeadline {
    pub(super) started: Instant,
    pub(super) until: Instant,
    pub(super) limit: Duration,
    source: SourceLoc,
    optional_bool: bool,
}

impl QueryDeadline {
    pub(super) fn new(started: Instant, limit: Duration, source: SourceLoc) -> Self {
        let until = started.checked_add(limit).expect("SMT 查询截止时间溢出");
        Self { started, until, limit, source, optional_bool: false }
    }

    pub(super) fn deferred(self) -> Option<SmtError> {
        self.optional_bool.then(|| SmtError::DeferredQuery {
            source_loc: self.source,
            purpose: super::query::QueryPurpose::BooleanProof.label(),
        })
    }
}

thread_local! {
    static PROBE_DEADLINE: Cell<Option<QueryDeadline>> = const { Cell::new(None) };
    static SOFT_QUERY_DEADLINE: Cell<Option<QueryDeadline>> = const { Cell::new(None) };
    static QUERY_DEADLINE: Cell<Option<QueryDeadline>> = const { Cell::new(None) };
    static VERIFICATION_ERROR: RefCell<Option<SmtError>> = const { RefCell::new(None) };
}

/// Run `f` under a thread-local interruptible Z3 deadline (`Z3_interrupt` watchdog)
/// without modifying Z3 global/config `timeout` parameters (preserving `has_unbounded_rewriting()`)
/// and without setting `PROBE_DEADLINE` (so `partition_active()` stays untouched).
/// When the deadline expires, active solver checks return `Z3_L_UNDEF` (`SmtResult::Unproven`)
/// and context cancellation is cleared automatically.
pub fn with_interruptible_timeout<T>(limit: Duration, f: impl FnOnce() -> T) -> T {
    with_soft_deadline(QueryDeadline::new(Instant::now(), limit, SourceLoc::unknown()), f)
}

fn with_soft_deadline<T>(deadline: QueryDeadline, f: impl FnOnce() -> T) -> T {
    let prev = SOFT_QUERY_DEADLINE.get();
    SOFT_QUERY_DEADLINE.set(Some(prev.filter(|outer| outer.until <= deadline.until).unwrap_or(deadline)));
    struct Reset(Option<QueryDeadline>);
    impl Drop for Reset {
        fn drop(&mut self) {
            SOFT_QUERY_DEADLINE.set(self.0);
        }
    }
    let _reset = Reset(prev);
    f()
}

/// 外层软时限到期才把未决或求解失败转成空结果。预算内的错误保留原始原因，
/// 包括见证偏好事务回滚后返回的未决。内部 program_call 的局部停止仍按软中断处理。
pub fn with_interruptible_query<T>(
    limit: Duration,
    f: impl FnOnce() -> Result<Option<T>, crate::error::ExecError>,
) -> Result<Option<T>, crate::error::ExecError> {
    let deadline = QueryDeadline::new(Instant::now(), limit, SourceLoc::unknown());
    interruptible_query(deadline, f)
}

/// 保留调用方给出的绝对截止时间，调度延迟也计入同一预算。
pub fn with_interruptible_query_until<T>(
    until: Instant,
    f: impl FnOnce() -> Result<Option<T>, crate::error::ExecError>,
) -> Result<Option<T>, crate::error::ExecError> {
    let started = Instant::now();
    let deadline = QueryDeadline {
        started,
        until,
        limit: until.saturating_duration_since(started),
        source: SourceLoc::unknown(),
        optional_bool: false,
    };
    interruptible_query(deadline, f)
}

fn interruptible_query<T>(
    deadline: QueryDeadline,
    f: impl FnOnce() -> Result<Option<T>, crate::error::ExecError>,
) -> Result<Option<T>, crate::error::ExecError> {
    use crate::error::{ExecError, Z3Timeout};
    use crate::executor::program_control;
    with_soft_deadline(deadline, || match f() {
        Ok(_) if program_control::stopping() => Err(ExecError::ProgramStopped),
        Ok(v) => Ok(v),
        Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => {
            if program_control::stopping() {
                Err(ExecError::ProgramStopped)
            } else {
                Ok(None)
            }
        }
        Err(
            ExecError::Unproven(_)
            | ExecError::Smt(
                SmtError::Z3Timeout(_)
                | SmtError::DeferredQuery { .. }
                | SmtError::Z3ResourceExhausted(_)
                | SmtError::Z3Unknown(_),
            ),
        ) if program_control::stopping() => Err(ExecError::ProgramStopped),
        // 外层中断可令原生求解返回 UNDEF。独立的未决原因不能仅因返回时已到期就被覆盖。
        Err(
            ExecError::Unproven(SmtError::DeferredQuery { purpose: "interruptible_timeout", .. })
            | ExecError::Smt(
                SmtError::DeferredQuery { purpose: "interruptible_timeout", .. }
                | SmtError::Z3Timeout(Z3Timeout::Native(_))
                | SmtError::Z3Unknown(_),
            ),
        ) if soft_deadline_expired() => Ok(None),
        Err(e) => Err(e),
    })
}

/// 构建阶段和原生查询共享外层软时限，整场停止优先于本次未决。
pub(super) fn check_build_budget() -> Result<(), SmtError> {
    if crate::executor::program_control::stopping() {
        return Err(SmtError::ProgramStopped);
    }
    if soft_deadline_expired() {
        return Err(SmtError::DeferredQuery { source_loc: SourceLoc::unknown(), purpose: "interruptible_timeout" });
    }
    Ok(())
}

pub fn check_interruptible_query() -> Result<(), crate::error::ExecError> {
    check_build_budget().map_err(|error| match error {
        SmtError::ProgramStopped => crate::error::ExecError::ProgramStopped,
        error => crate::error::ExecError::Smt(error),
    })
}

pub(super) fn soft_deadline_expired() -> bool {
    SOFT_QUERY_DEADLINE.get().is_some_and(|d| Instant::now() >= d.until)
}

#[cfg(test)]
pub(super) fn expire_soft_deadline_for_test() {
    let mut deadline = SOFT_QUERY_DEADLINE.get().unwrap();
    deadline.until = deadline.started;
    SOFT_QUERY_DEADLINE.set(Some(deadline));
}

/// 返回当前线程生效的软/探针求解截止时间（若处于 `with_interruptible_timeout` /
/// `with_interruptible_query*` 作用域内）。
pub fn current_interruptible_deadline() -> Option<Instant> {
    effective_local_deadline().map(|deadline| deadline.until)
}

pub(super) fn effective_local_deadline() -> Option<QueryDeadline> {
    match (PROBE_DEADLINE.get(), SOFT_QUERY_DEADLINE.get()) {
        (Some(a), Some(b)) => Some(if a.until <= b.until { a } else { b }),
        (a, b) => a.or(b),
    }
}

pub(super) fn query_deadline() -> Option<QueryDeadline> {
    QUERY_DEADLINE.get()
}

pub(super) fn optional_bool_deadline() -> Option<QueryDeadline> {
    query_deadline().filter(|d| d.optional_bool)
}

pub(super) fn expired_bool_proof() -> Option<SmtError> {
    optional_bool_deadline().filter(|d| Instant::now() >= d.until).and_then(QueryDeadline::deferred)
}

pub(super) fn check_query() -> Result<(), SmtError> {
    if crate::executor::program_control::stopping() {
        return Err(SmtError::ProgramStopped);
    }
    if let Some(error) = expired_bool_proof() {
        return Err(error);
    }
    Ok(())
}

// 只在当前线程的分区试探内生效。整式仍使用原截止时间。
#[cfg(has_bitwuzla)]
pub(super) struct ProbeBudget(Option<QueryDeadline>);

#[cfg(has_bitwuzla)]
impl ProbeBudget {
    fn deadline(&self, now: Instant) -> Option<QueryDeadline> {
        let half = query_deadline()
            .map(|outer| QueryDeadline::new(now, outer.until.saturating_duration_since(now) / 2, outer.source));
        // 枚举下一组可以重算剩余时间，但不能越过包围整个试探的切换窗口。
        self.0.filter(|limit| half.is_none_or(|b| limit.until < b.until)).or(half)
    }

    pub(super) fn half_remaining() -> Self {
        let budget = Self(PROBE_DEADLINE.get());
        PROBE_DEADLINE.set(budget.deadline(Instant::now()));
        budget
    }

    pub(super) fn until(deadline: QueryDeadline) -> Self {
        Self(PROBE_DEADLINE.replace(Some(deadline)))
    }

    #[cfg(test)]
    pub(super) fn expire_for_test() {
        let mut deadline = PROBE_DEADLINE.get().unwrap();
        deadline.until = deadline.started;
        PROBE_DEADLINE.set(Some(deadline));
    }

    // 仅在上一组已完整反证、且局部求解器给出另一组取值时调用。
    // 当前组到期或整式先完成后，不得重新开启试探。
    pub(super) fn next_group(&self, now: Instant) -> Result<bool, SmtError> {
        if !continue_probe_at(|| now)? {
            return Ok(false);
        }
        if partition_active() {
            PROBE_DEADLINE.set(self.deadline(now));
        }
        Ok(true)
    }
}

#[cfg(has_bitwuzla)]
impl Drop for ProbeBudget {
    fn drop(&mut self) {
        PROBE_DEADLINE.set(self.0);
    }
}

pub(super) fn continue_probe() -> Result<bool, SmtError> {
    continue_probe_at(Instant::now)
}

fn continue_probe_at(now: impl FnOnce() -> Instant) -> Result<bool, SmtError> {
    check_query()?;
    Ok(!probe_canceled() && effective_local_deadline().is_none_or(|limit| now() < limit.until))
}

// 逐节点改写与读取结果的试探共用截止时间，任一软时限到期都不能再消费改写结果。
pub(super) fn rewrite_stopped() -> bool {
    !matches!(continue_probe(), Ok(true))
}

/// 完整查询不参与试探竞速，断言安装中断时必须有可交付的停止原因。
pub(super) fn interrupted_build_error() -> SmtError {
    check_query().and_then(|()| check_build_budget()).expect_err("完整查询不能被局部试探取消")
}

pub(super) fn partition_active() -> bool {
    PROBE_DEADLINE.get().is_some()
}

// 普通代入不受试探取消影响，仍需遵守软时限和可选证明的子时限。
pub(super) fn substitution_stopped() -> bool {
    #[cfg(test)]
    if let Some(run) = TEST_ON_SUBSTITUTION.take() {
        run();
    }
    if partition_active() {
        rewrite_stopped()
    } else {
        check_query().is_err() || soft_deadline_expired()
    }
}

pub(super) fn verification_error() -> Option<SmtError> {
    VERIFICATION_ERROR.with_borrow(Clone::clone)
}

// 仅在准备执行可选反证时压入子时限。已有见证的快速求值仍沿用外层配置。
pub(super) struct OptionalBoolProof {
    outer: Option<QueryDeadline>,
    verification: Option<SmtError>,
}

impl OptionalBoolProof {
    pub(super) fn start(source: SourceLoc) -> Option<Self> {
        #[cfg(test)]
        let budget = TEST_OPTIONAL_BOOL_PROOF_BUDGET.get();
        #[cfg(not(test))]
        let budget = OPTIONAL_BOOL_PROOF_BUDGET;
        let mut deadline = QueryDeadline::new(Instant::now(), budget, source);
        let outer = query_deadline();
        if outer.is_some_and(|outer| outer.until <= deadline.until) {
            return None;
        }
        deadline.optional_bool = true;
        QUERY_DEADLINE.set(Some(deadline));
        Some(Self { outer, verification: VERIFICATION_ERROR.take() })
    }
}

impl Drop for OptionalBoolProof {
    fn drop(&mut self) {
        QUERY_DEADLINE.set(self.outer);
        VERIFICATION_ERROR.set(self.verification.take());
    }
}

pub(super) fn with_query_deadline<T>(deadline: QueryDeadline, query: impl FnOnce() -> T) -> T {
    if query_deadline().is_some() {
        return query();
    }
    QUERY_DEADLINE.set(Some(deadline));
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            QUERY_DEADLINE.set(None);
            VERIFICATION_ERROR.set(None);
        }
    }
    let _reset = Reset;
    query()
}

// 关闭全局 SMT 限时时，析取试片仍有局部预算。
mod watchdog;

#[cfg(has_bitwuzla)]
pub(super) use super::bitwuzla::exact_done as probe_canceled;
#[cfg(has_bitwuzla)]
pub(super) use watchdog::probe_interrupt;

#[cfg(not(has_bitwuzla))]
pub(super) fn probe_canceled() -> bool {
    false
}

pub(super) fn watchdog_canceled(context: Z3_context) -> bool {
    watchdog::canceled(context)
}

fn timed_call<T>(
    context: Z3_context,
    operation: SmtOperation,
    source: SourceLoc,
    deadline: Option<QueryDeadline>,
    local: Option<(QueryDeadline, T)>,
    formula_size: impl FnOnce() -> Option<(u32, usize)>,
    call: impl FnOnce() -> T,
) -> (Result<Option<T>, Z3TimeoutError>, Duration) {
    let started = Instant::now();
    let account = path_account::Scope::smt(started);
    let clear = ClearCancellation::new(context);
    let result = registered_program_call(context, &clear.program, || {
        let run = || {
            let timer =
                crate::executor::stats::region_progress::WorkTimer::start(if operation == SmtOperation::ModelEval {
                    crate::executor::stats::region_progress::WorkKind::ModelEval
                } else {
                    crate::executor::stats::region_progress::WorkKind::Z3Check
                });
            let value = call();
            drop(timer);
            value
        };
        if let Some(deadline) = local
            .as_ref()
            .map(|(local, _)| *local)
            .or(deadline)
            .or_else(|| configured_operation_timeout().map(|limit| QueryDeadline::new(started, limit, source)))
        {
            return watchdog::call_until(context, deadline.until, deadline.limit, &clear.query, operation, run);
        }
        Ok(Some(run()))
    });
    drop(clear);
    let result = match result {
        None => Err(Z3TimeoutError::ProgramStopped),
        Some(Err(_) | Ok(None)) if crate::executor::program_control::stopping() => Err(Z3TimeoutError::ProgramStopped),
        // 局部限额只结束试探。注销期间若整次查询也到期，以整次查询的限时为准。
        Some(Err(Z3TimeoutError::Interrupted(_))) if local.is_some() => match deadline {
            Some(outer) if Instant::now() >= outer.until => Err(Z3TimeoutError::Interrupted(outer.limit)),
            _ => Ok(Some(local.unwrap().1)),
        },
        Some(result) => result,
    };
    let elapsed = started.elapsed();
    account.finish_query(started, elapsed, operation, source, formula_size);
    let timed_out = matches!(result, Err(Z3TimeoutError::Interrupted(_))) && !deadline.is_some_and(|d| d.optional_bool);
    record_path_smt_call(operation, source, elapsed, timed_out);
    #[cfg(feature = "smtperf")]
    record_solve_result(operation, elapsed, &result);
    (result, elapsed)
}

fn formula_size(context: Z3_context, solver: Z3_solver, assumptions: usize) -> (u32, usize) {
    unsafe {
        let vector = super::sat::AstVector::retain(context, z3_sys::Z3_solver_get_assertions(context, solver));
        let assertions = z3_sys::Z3_ast_vector_size(context, vector.1);
        (assertions, assumptions)
    }
}

fn checked_solver_call(
    operation: SmtOperation,
    source: SourceLoc,
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    deadline: Option<QueryDeadline>,
    lowering: Option<&super::sat::Lowering>,
    complete: bool,
) -> (Result<Z3_lbool, Z3TimeoutError>, Duration) {
    let count = assumptions.len().try_into().expect("Z3 查询假设数量超出上限");
    if crate::executor::program_control::stopping() {
        return (Err(Z3TimeoutError::ProgramStopped), Duration::ZERO);
    }
    if soft_deadline_expired() {
        return (Ok(z3_sys::Z3_L_UNDEF), Duration::ZERO);
    }
    let started = Instant::now();
    let deadline =
        deadline.or_else(|| configured_operation_timeout().map(|limit| QueryDeadline::new(started, limit, source)));
    let probe = effective_local_deadline();
    let local = if let Some(query) = lowering {
        let global = super::z3_global_timeout_ms();
        let global = (global != u32::MAX).then(|| Duration::from_millis(global.into()));
        let remaining = probe.map(|local| local.until.saturating_duration_since(started));
        let limit =
            [global, query.ctx.config.native_timeout, query.probe_timeout.get(), remaining].into_iter().flatten().min();
        query.timeout.set(limit);
        limit.map(|limit| QueryDeadline::new(started, limit, source))
    } else {
        probe
    };
    let local = local.filter(|local| deadline.is_none_or(|outer| local.until < outer.until));
    let effective = local.or(deadline);
    let (result, elapsed) = timed_call(
        context,
        operation,
        source,
        deadline,
        local.map(|limit| (limit, z3_sys::Z3_L_UNDEF)),
        || Some(formula_size(context, solver, assumptions.len())),
        || {
            count_native_check();
            match lowering {
                Some(query) => unsafe { query.check(solver, assumptions, effective.map(|d| d.until), complete) },
                None => solver_check(context, solver, assumptions, count),
            }
        },
    );
    if let Some(query) = lowering {
        if local.is_some() && result == Ok(Some(z3_sys::Z3_L_UNDEF)) && query.reason.get() == "unknown" {
            query.reason.set("timeout");
        }
    }
    if crate::executor::program_control::stopping() {
        return (Err(Z3TimeoutError::ProgramStopped), elapsed);
    }
    (result.map(|answer| answer.unwrap_or(z3_sys::Z3_L_UNDEF)), elapsed)
}

#[cfg(feature = "smt-thread-interrupt")]
fn check_stats(context: Z3_context, solver: Z3_solver, assumptions: usize) -> serde_json::Value {
    let mut stats = unsafe { super::dump::native_solver_stats(context, solver) };
    stats["assumptions"] = serde_json::json!(assumptions);
    stats
}

#[cfg(test)]
fn test_solver_result(
    operation: SmtOperation,
    context: Z3_context,
    solver: Z3_solver,
    assumptions: usize,
) -> Option<Z3_lbool> {
    TEST_QUERY_COUNT.with(|count| count.set(count.get() + 1));
    LAST_SOLVER_QUERY.set(Some((solver as usize, assumptions)));
    if operation == SmtOperation::CheckSatAssuming {
        if let Some(before_check) = TEST_BEFORE_ASSUMPTION_CHECK.take() {
            before_check(context, solver);
        }
    }
    super::test_queries::next()
}

pub(super) fn check_and_report(
    operation: SmtOperation,
    source: SourceLoc,
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    lowering: Option<&super::sat::Lowering>,
) -> Result<Z3_lbool, Z3TimeoutError> {
    let deadline = query_deadline();
    #[cfg(test)]
    if let Some(result) = test_solver_result(operation, context, solver, assumptions.len()) {
        return Ok(result);
    }
    let (result, elapsed) =
        checked_solver_call(operation, source, context, solver, assumptions, deadline, lowering, true);
    #[cfg(feature = "smt-thread-interrupt")]
    if let Err(Z3TimeoutError::Interrupted(limit)) = result {
        if !deadline.is_some_and(|d| d.optional_bool) && verification_error().is_none() {
            let wall = deadline.map_or(elapsed, |deadline| deadline.started.elapsed());
            super::timeout_report::report_timeout(operation, source, limit, wall, || {
                let text = unsafe { super::dump::native_solver_smt2(context, solver, assumptions) };
                (text, check_stats(context, solver, assumptions.len()))
            });
        }
    }
    #[cfg(not(feature = "smt-thread-interrupt"))]
    let _ = elapsed;
    result
}

#[cfg(feature = "smt-thread-interrupt")]
fn probe_timeout(
    operation: SmtOperation,
    source: SourceLoc,
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    wall: Duration,
    limit: Duration,
) -> SmtError {
    let mut printed = None;
    super::timeout_report::report_timeout(operation, source, limit, wall, || {
        let text = unsafe { super::dump::native_solver_smt2(context, solver, assumptions) };
        printed = Some(text.clone());
        (text, check_stats(context, solver, assumptions.len()))
    });
    let snapshot = match printed {
        Some(text) => super::dump::NativeProbeDump::from_text(text),
        None => unsafe { super::dump::NativeProbeDump::from_solver(context, solver, assumptions) },
    };
    let dump = Arc::new(TimeoutSmtDump::new(Arc::new(snapshot)));
    timeout_error(operation, source, wall, limit, dump)
}

/// 守卫预处理与后续探针共用逻辑查询的截止时间。只在中断时装配导出用的断言。
pub(super) fn preprocess<T>(
    ctx: &super::Context,
    terms: &[Z3_ast],
    apply: impl FnOnce() -> T,
) -> Result<Option<T>, SmtError> {
    let context = ctx.z3_ctx;
    let Some(deadline) = query_deadline() else {
        return match program_call(context, apply) {
            Some(value) => Ok(Some(value)),
            None if !crate::executor::program_control::stopping() && effective_local_deadline().is_some() => Ok(None),
            None => Err(SmtError::ProgramStopped),
        };
    };
    let operation = SmtOperation::CheckSat;
    let source = deadline.source;
    match timed_call(
        context,
        operation,
        source,
        Some(deadline),
        effective_local_deadline().filter(|local| local.until < deadline.until).map(|local| (local, None)),
        || Some((terms.len().try_into().unwrap(), 0)),
        || Some(apply()),
    )
    .0
    {
        Ok(result) => Ok(result.flatten()),
        Err(Z3TimeoutError::ProgramStopped) => Err(SmtError::ProgramStopped),
        Err(Z3TimeoutError::Interrupted(limit)) => {
            if let Some(error) = deadline.deferred() {
                return Err(error);
            }
            #[cfg(feature = "smt-thread-interrupt")]
            unsafe {
                let wall = deadline.started.elapsed();
                let solver =
                    super::witness_shadow::LocalSolver { ctx, solver: super::new_z3_solver(context, c"skip", None) };
                for &term in terms {
                    z3_sys::Z3_solver_assert(context, solver.solver, term);
                }
                Err(probe_timeout(operation, source, context, solver.solver, &[], wall, limit))
            }
            #[cfg(not(feature = "smt-thread-interrupt"))]
            panic!("直接调用的守卫预处理返回了线程中断，限时 {limit:?}")
        }
    }
}

pub(super) fn check_probe(
    operation: SmtOperation,
    source: SourceLoc,
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    lowering: Option<&super::sat::Lowering>,
) -> Result<Z3_lbool, SmtError> {
    assert!(matches!(operation, SmtOperation::CheckSat | SmtOperation::CheckSatAssuming));
    if let Some(error) = verification_error() {
        return Err(error);
    }
    #[cfg(test)]
    if let Some(result) = test_solver_result(operation, context, solver, assumptions.len()) {
        return Ok(result);
    }
    let deadline = query_deadline();
    let (result, elapsed) =
        checked_solver_call(operation, source, context, solver, assumptions, deadline, lowering, false);
    result.map_err(|error| probe_error(operation, source, context, solver, assumptions, elapsed, error))
}

pub(super) fn probe_error(
    operation: SmtOperation,
    source: SourceLoc,
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    elapsed: Duration,
    error: Z3TimeoutError,
) -> SmtError {
    match error {
        Z3TimeoutError::ProgramStopped => SmtError::ProgramStopped,
        Z3TimeoutError::Interrupted(limit) => {
            if let Some(error) = query_deadline().and_then(QueryDeadline::deferred) {
                return error;
            }
            #[cfg(feature = "smt-thread-interrupt")]
            {
                let wall = query_deadline().map_or(elapsed, |deadline| deadline.started.elapsed());
                probe_timeout(operation, source, context, solver, assumptions, wall, limit)
            }
            #[cfg(not(feature = "smt-thread-interrupt"))]
            {
                let _ = (operation, source, context, solver, assumptions, elapsed, limit);
                panic!("直接调用的独立求解探针返回了线程中断");
            }
        }
    }
}

/// 假设由调用方保活。看门线程覆盖取核和整个遍历，取消时丢弃已读的元素。
pub(super) fn assumption_core(
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    source: SourceLoc,
) -> Result<Option<ahash::AHashSet<Z3_ast>>, Z3TimeoutError> {
    use crate::executor::program_control::stopping;
    use z3_sys::*;
    struct Core(Z3_context, Z3_ast_vector);
    impl Drop for Core {
        fn drop(&mut self) {
            unsafe { Z3_ast_vector_dec_ref(self.0, self.1) };
        }
    }
    let deadline = query_deadline()
        .or_else(|| configured_operation_timeout().map(|limit| QueryDeadline::new(Instant::now(), limit, source)));
    let local = effective_local_deadline().filter(|local| deadline.is_none_or(|outer| local.until < outer.until));
    timed_call(
        context,
        SmtOperation::CheckSatAssuming,
        source,
        deadline,
        local.map(|limit| (limit, Ok(None))),
        || Some(formula_size(context, solver, assumptions.len())),
        || unsafe {
            let vector = Z3_solver_get_unsat_core(context, solver);
            if vector.is_null() {
                assert!(stopping() || watchdog_canceled(context), "不可满足的假设检查必须提供核");
                return Err(Z3TimeoutError::ProgramStopped);
            }
            Z3_ast_vector_inc_ref(context, vector);
            let core = Core(context, vector);
            let mut set = ahash::AHashSet::new();
            for i in 0..Z3_ast_vector_size(context, core.1) {
                if stopping() {
                    return Err(Z3TimeoutError::ProgramStopped);
                }
                if probe_canceled() || local.is_some_and(|limit| Instant::now() >= limit.until) {
                    return Ok(None);
                }
                if let Some(deadline) = deadline {
                    if Instant::now() >= deadline.until {
                        return Err(Z3TimeoutError::Interrupted(deadline.limit));
                    }
                }
                set.insert(Z3_ast_vector_get(context, core.1, i));
            }
            Ok(Some(set))
        },
    )
    .0?
    .unwrap_or(Ok(None))
}

#[allow(non_snake_case)]
pub(super) fn timeout_Z3_solver_check(
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    source: SourceLoc,
) -> Result<Z3_lbool, Z3TimeoutError> {
    check_and_report(SmtOperation::CheckSat, source, context, solver, assumptions, None)
}

#[allow(non_snake_case)]
pub(super) fn timeout_Z3_solver_check_assumptions(
    context: Z3_context,
    solver: Z3_solver,
    assumptions: &[Z3_ast],
    source: SourceLoc,
) -> Result<Z3_lbool, Z3TimeoutError> {
    check_and_report(SmtOperation::CheckSatAssuming, source, context, solver, assumptions, None)
}

unsafe fn model_eval(context: Z3_context, model: Z3_model, ast: Z3_ast, completion: bool, result: &mut Z3_ast) -> bool {
    let evaluated = Z3_model_eval(context, model, ast, completion, result);
    #[cfg(test)]
    if let Some(after_eval) = TEST_AFTER_MODEL_EVAL.take() {
        after_eval(evaluated);
    }
    #[cfg(all(test, feature = "smt-thread-interrupt"))]
    if TEST_EXPECT_MODEL_CANCELED.replace(false) {
        assert!(!evaluated, "Z3 模型求值必须实际收到原生取消");
        assert_eq!(z3_sys::Z3_get_error_code(context), z3_sys::ErrorCode::Exception);
        assert_eq!(
            std::ffi::CStr::from_ptr(z3_sys::Z3_get_error_msg(context, z3_sys::ErrorCode::Exception)).to_bytes(),
            b"canceled"
        );
    }
    evaluated
}

#[allow(non_snake_case)]
pub(super) fn timeout_Z3_model_eval(
    context: Z3_context,
    model: Z3_model,
    ast: Z3_ast,
    completion: bool,
    result: &mut Z3_ast,
    source: SourceLoc,
) -> Result<Option<bool>, Z3TimeoutError> {
    let deadline = query_deadline()
        .or_else(|| configured_operation_timeout().map(|limit| QueryDeadline::new(Instant::now(), limit, source)));
    let local = effective_local_deadline().filter(|local| deadline.is_none_or(|outer| local.until < outer.until));
    let evaluated = timed_call(
        context,
        SmtOperation::ModelEval,
        source,
        deadline,
        local.map(|limit| (limit, None)),
        || None,
        || Some(unsafe { model_eval(context, model, ast, completion, result) }),
    )
    .0;
    if matches!(evaluated, Ok(Some(None))) && crate::executor::program_control::stopping() {
        return Err(Z3TimeoutError::ProgramStopped);
    }
    evaluated.map(Option::flatten)
}

pub(super) enum ModelEvalMode {
    Verify { completion: bool },
    RequireValue,
}

pub(super) unsafe fn verify_model_eval(
    context: Z3_context,
    model: Z3_model,
    ast: Z3_ast,
    mode: ModelEvalMode,
) -> Result<Option<Z3_ast>, SmtError> {
    let completion = match mode {
        ModelEvalMode::Verify { completion } => completion,
        ModelEvalMode::RequireValue => true,
    };
    let evaluate = || {
        let mut result = std::ptr::null_mut();
        if !model_eval(context, model, ast, completion, &mut result) {
            // 注销时整式可能已完成，且清理中断会重置 Z3 错误。必须在调用槽内检查本次失败。
            if matches!(mode, ModelEvalMode::RequireValue) {
                assert!(
                    super::z3_call_canceled(context, z3_sys::Z3_get_error_code(context)),
                    "补全求解模型必须得到具体值"
                );
            }
            return None;
        }
        assert!(!result.is_null(), "模型求值成功必须给出AST");
        Some(result)
    };
    let Some(deadline) = query_deadline() else {
        return match program_call(context, evaluate) {
            Some(value) => Ok(value),
            None if !crate::executor::program_control::stopping() && effective_local_deadline().is_some() => Ok(None),
            None => Err(SmtError::ProgramStopped),
        };
    };
    if let Some(error) = verification_error() {
        return Err(error);
    }
    let operation = SmtOperation::ModelEval;
    let source = deadline.source;
    // 分区候选的求解模型补全和验真也属于局部试探。到期只放弃候选。
    let local = effective_local_deadline().filter(|local| local.until < deadline.until).map(|limit| (limit, None));
    match timed_call(context, operation, source, Some(deadline), local, || None, evaluate).0 {
        Ok(evaluated) => Ok(evaluated.flatten()),
        Err(Z3TimeoutError::ProgramStopped) => Err(SmtError::ProgramStopped),
        Err(Z3TimeoutError::Interrupted(limit)) => {
            if let Some(error) = deadline.deferred() {
                VERIFICATION_ERROR.set(Some(error.clone()));
                return Err(error);
            }
            #[cfg(feature = "smt-thread-interrupt")]
            {
                let wall = deadline.started.elapsed();
                let snapshot = super::dump::NativeProbeDump::from_model_eval(context, ast);
                super::timeout_report::report_timeout(operation, source, limit, wall, || {
                    use std::fmt::Write as _;
                    let mut text = format!("; model_completion={completion}\n; model_eval_ast:\n");
                    for line in
                        std::ffi::CStr::from_ptr(z3_sys::Z3_ast_to_string(context, ast)).to_string_lossy().lines()
                    {
                        writeln!(text, "; {line}").unwrap();
                    }
                    text.push_str("; model:\n");
                    for line in
                        std::ffi::CStr::from_ptr(z3_sys::Z3_model_to_string(context, model)).to_string_lossy().lines()
                    {
                        writeln!(text, "; {line}").unwrap();
                    }
                    text.push_str(snapshot.text());
                    (text, serde_json::json!({}))
                });
                let dump = Arc::new(TimeoutSmtDump::new(Arc::new(snapshot)));
                let error = timeout_error(operation, source, wall, limit, dump);
                VERIFICATION_ERROR.set(Some(error.clone()));
                Err(error)
            }
            #[cfg(not(feature = "smt-thread-interrupt"))]
            panic!("直接调用的模型核验返回了线程中断，限时 {limit:?}");
        }
    }
}

#[test]
fn optional_bool_proof_has_250ms_budget() {
    let proof = OptionalBoolProof::start(SourceLoc::unknown()).unwrap();
    let deadline = query_deadline().unwrap();
    assert_eq!(deadline.limit, Duration::from_millis(250));
    assert_eq!(deadline.until, deadline.started + Duration::from_millis(250));
    drop(proof);
    assert!(query_deadline().is_none());
}

#[test]
fn timeout_model_eval_returns_none_on_expired_soft_deadline_and_keeps_model_usable() {
    use crate::bitvector::b64::B64;
    use crate::smt::{configure_tastic, Config, Context, Def, Exp, Solver, Tactic, Ty};

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_const(Ty::Bool, info);
    solver.add(Def::Assert(Exp::Var(x)));
    assert!(solver.check_sat(info).is_sat().unwrap());
    let x_ast = solver.translate_exp(&Exp::Var(x));
    let model = solver.stashed_model.expect("Sat 查询后应缓存模型");
    let mut out = std::ptr::null_mut();

    let expired = with_interruptible_timeout(Duration::ZERO, || {
        timeout_Z3_model_eval(ctx.z3_ctx, model, x_ast.z3_ast, true, &mut out, info)
    });
    assert_eq!(expired, Ok(None));

    let recovered = timeout_Z3_model_eval(ctx.z3_ctx, model, x_ast.z3_ast, true, &mut out, info);
    assert_eq!(recovered, Ok(Some(true)));
    assert_eq!(unsafe { z3_sys::Z3_get_bool_value(ctx.z3_ctx, out) }, z3_sys::Z3_L_TRUE);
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

    fn thread_interrupt_call_with_timeout<T>(
        context: Z3_context,
        duration: Duration,
        call: impl FnOnce() -> T,
    ) -> Result<T, Z3TimeoutError> {
        let source = SourceLoc::unknown();
        let deadline = QueryDeadline::new(Instant::now(), duration, source);
        timed_call(context, SmtOperation::CheckSat, source, Some(deadline), None, || None, call).0.map(Option::unwrap)
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn partition_next_group_keeps_early_deadline() {
        let start = Instant::now();
        let info = SourceLoc::unknown();
        let early = QueryDeadline::new(start, Duration::from_secs(5), info);
        with_query_deadline(QueryDeadline::new(start, Duration::from_secs(600), info), || {
            let window = ProbeBudget::until(early);
            let group = ProbeBudget::half_remaining();
            assert_eq!(group.next_group(start + Duration::from_secs(1)), Ok(true));
            assert_eq!(PROBE_DEADLINE.get().unwrap().until, early.until);
            assert_eq!(group.next_group(early.until), Ok(false));
            drop(group);
            assert_eq!(PROBE_DEADLINE.get().unwrap().until, early.until);
            drop(window);
            assert!(PROBE_DEADLINE.get().is_none());
        });
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn partition_next_group_shares_remaining_time_without_reviving_expired_work() {
        let start = Instant::now();
        let outer = QueryDeadline::new(start, Duration::from_secs(60), SourceLoc::unknown());
        with_query_deadline(outer, || {
            let budget = ProbeBudget::half_remaining();
            let next = start + Duration::from_secs(20);
            assert_eq!(budget.next_group(next), Ok(true));
            let local = PROBE_DEADLINE.get().unwrap();
            assert_eq!(local.started, next);
            assert_eq!(local.limit, Duration::from_secs(20));
            assert_eq!(local.until, start + Duration::from_secs(40));
            assert_eq!(budget.next_group(local.until), Ok(false));
            assert_eq!(PROBE_DEADLINE.get().unwrap().until, local.until);
            assert_eq!(query_deadline().unwrap().until, outer.until);
        });
        assert!(PROBE_DEADLINE.get().is_none());
    }

    #[test]
    fn watchdog_reuses_one_thread_across_contexts_and_clears_late_interrupts() {
        let slow = Context::new(Config::new());
        let fast = Context::new(Config::new());
        let limit = Duration::from_millis(50);
        let before = TEST_WATCHDOG_STARTS.get();
        let long = Duration::from_secs(60);

        assert_eq!(thread_interrupt_call_with_timeout(fast.z3_ctx, long, || 4), Ok(4));
        TEST_WAIT_FOR_WATCHDOG.set(true);
        assert_eq!(
            thread_interrupt_call_with_timeout(slow.z3_ctx, limit, || 7),
            Err(Z3TimeoutError::Interrupted(limit))
        );
        for ctx in [&slow, &fast] {
            unsafe {
                z3_sys::Z3_set_error_handler(ctx.z3_ctx, None);
                let solver = z3_sys::Z3_mk_solver(ctx.z3_ctx);
                z3_sys::Z3_solver_inc_ref(ctx.z3_ctx, solver);
                z3_sys::Z3_solver_push(ctx.z3_ctx, solver);
                assert_eq!(z3_sys::Z3_solver_get_num_scopes(ctx.z3_ctx, solver), 1);
                assert_eq!(
                    thread_interrupt_call_with_timeout(ctx.z3_ctx, long, || { Z3_solver_check(ctx.z3_ctx, solver) }),
                    Ok(z3_sys::Z3_L_TRUE)
                );
                z3_sys::Z3_solver_dec_ref(ctx.z3_ctx, solver);
            }
        }
        assert_eq!(TEST_WATCHDOG_STARTS.get() - before, 1);
    }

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
        let (result, _) =
            timed_call(context.z3_ctx, SmtOperation::ModelEval, SourceLoc::unknown(), None, None, || None, || true);

        assert_eq!(result, Ok(Some(true)));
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
