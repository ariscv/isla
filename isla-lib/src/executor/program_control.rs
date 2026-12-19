//! solve-state 的整场墙钟与进程信号。
use std::collections::BTreeMap;
use std::io::{ErrorKind, Read};
use std::os::{fd::AsRawFd, unix::net::UnixStream};
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicUsize, Ordering};
use std::sync::{mpsc, Mutex, OnceLock};
use std::time::{Duration, Instant};

const CLOSING: i32 = -3;
const INACTIVE: i32 = -2;
const TIMEOUT: i32 = -1;
const INTERNAL_ERROR: i32 = -4;
const RUNNING: i32 = 0;
static STATE: AtomicI32 = AtomicI32::new(INACTIVE);
static SOFT_STOP: AtomicBool = AtomicBool::new(false);
static NOTIFICATION: OnceLock<(UnixStream, UnixStream)> = OnceLock::new();
static NOTIFY_FD: AtomicI32 = AtomicI32::new(-1);
type StopCallback = Box<dyn FnOnce() + Send>;
static STOP_CALLBACKS: Mutex<BTreeMap<usize, StopCallback>> = Mutex::new(BTreeMap::new());
static NEXT_LISTENER: AtomicUsize = AtomicUsize::new(0);

// 两端在进程期内保持打开，信号处理器只用非阻塞 write 唤醒读端。
// 写满意味着已有通知。监听线程以 STATE 为准，忽略先前留下的字节。
fn notify_stop_listener() {
    let fd = NOTIFY_FD.load(Ordering::SeqCst);
    if fd >= 0 {
        unsafe {
            #[cfg(target_os = "linux")]
            let errno = libc::__errno_location();
            #[cfg(target_os = "linux")]
            let saved_errno = *errno;
            let byte = 0u8;
            while libc::write(fd, (&byte as *const u8).cast(), 1) == -1 {
                #[cfg(target_os = "linux")]
                let interrupted = *errno == libc::EINTR;
                #[cfg(not(target_os = "linux"))]
                let interrupted = std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR);
                if !interrupted {
                    break;
                }
            }
            #[cfg(target_os = "linux")]
            {
                *errno = saved_errno;
            }
        }
    }
}

extern "C" fn request(reason: i32) {
    if STATE.compare_exchange(RUNNING, reason, Ordering::SeqCst, Ordering::SeqCst).is_ok() {
        notify_stop_listener();
    }
}

pub fn active() -> bool {
    !matches!(STATE.load(Ordering::Relaxed), INACTIVE | CLOSING)
}

pub fn cancel_internal() {
    request(INTERNAL_ERROR);
}

/// 进程内可复位的软停止标志（用于 campaign 正常时间预算截止）：
/// 中断在途求解与 `stopping()` 检查，但不污染全局进程停止原因或退出码。
pub fn soft_stop_active() -> bool {
    SOFT_STOP.load(Ordering::Acquire)
}

pub fn request_soft_stop() {
    SOFT_STOP.store(true, Ordering::Release);
    interrupt_solves();
}

pub fn clear_soft_stop() {
    SOFT_STOP.store(false, Ordering::Release);
}

pub fn interrupt_solves() {
    crate::smt::interrupt_program_checks();
}

pub struct SoftStopGuard;

impl SoftStopGuard {
    pub fn new() -> Self {
        clear_soft_stop();
        Self
    }
}

impl Default for SoftStopGuard {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for SoftStopGuard {
    fn drop(&mut self) {
        clear_soft_stop();
    }
}

pub fn reason() -> Option<&'static str> {
    match STATE.load(Ordering::SeqCst) {
        TIMEOUT => Some("program-timeout"),
        INTERNAL_ERROR => Some("internal-error"),
        libc::SIGINT => Some("SIGINT"),
        libc::SIGTERM => Some("SIGTERM"),
        _ => None,
    }
}

pub struct StopListener {
    id: usize,
}

impl StopListener {
    pub fn new(on_stop: impl FnOnce() + Send + 'static) -> Self {
        Self::if_active(on_stop).expect("进程停止监听需要已安装的程序控制器")
    }

    pub(crate) fn if_active(on_stop: impl FnOnce() + Send + 'static) -> Option<Self> {
        let mut callbacks = STOP_CALLBACKS.lock().unwrap();
        let state = STATE.load(Ordering::SeqCst);
        if matches!(state, INACTIVE | CLOSING) {
            return None;
        }
        let id = NEXT_LISTENER
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| next.checked_add(1))
            .expect("进程停止监听编号溢出");
        if state == RUNNING {
            assert!(callbacks.insert(id, Box::new(on_stop)).is_none());
        } else {
            drop(callbacks);
            on_stop();
        }
        Some(Self { id })
    }
}

impl Drop for StopListener {
    fn drop(&mut self) {
        // 回调被领取后由分发线程负责。撤销时也先解锁，再析构回调捕获的值。
        let callback = STOP_CALLBACKS.lock().unwrap().remove(&self.id);
        drop(callback);
    }
}

struct StopDispatcher {
    thread: std::thread::JoinHandle<()>,
}

impl StopDispatcher {
    fn new() -> Self {
        let (reader, writer) = NOTIFICATION.get_or_init(|| {
            let (reader, writer) = UnixStream::pair().expect("创建进程停止通知套接字失败");
            writer.set_nonblocking(true).expect("设置进程停止通知为非阻塞失败");
            (reader, writer)
        });
        NOTIFY_FD.store(writer.as_raw_fd(), Ordering::SeqCst);
        let thread = std::thread::spawn(move || {
            let mut reader = reader;
            let mut bytes = [0; 64];
            loop {
                match STATE.load(Ordering::SeqCst) {
                    CLOSING => return,
                    RUNNING => (),
                    TIMEOUT | INTERNAL_ERROR | libc::SIGINT | libc::SIGTERM => {
                        let callbacks = std::mem::take(&mut *STOP_CALLBACKS.lock().unwrap());
                        let mut first_panic = None;
                        for on_stop in callbacks.into_values() {
                            let Err(panic) = catch_unwind(AssertUnwindSafe(on_stop)) else {
                                continue;
                            };
                            if first_panic.is_none() {
                                first_panic = Some(panic);
                            } else if let Err(payload) = catch_unwind(AssertUnwindSafe(|| drop(panic))) {
                                // 后续异常的载荷也可能在析构时抛出异常。保留第一个异常，避免递归析构。
                                std::mem::forget(payload);
                            }
                        }
                        if let Some(panic) = first_panic {
                            resume_unwind(panic);
                        }
                        return;
                    }
                    state => panic!("进程停止分发线程收到无效状态：{state}"),
                }
                match reader.read(&mut bytes) {
                    Ok(0) => panic!("进程停止通知套接字意外关闭"),
                    Ok(_) => (),
                    Err(error) if error.kind() == ErrorKind::Interrupted => (),
                    Err(error) => panic!("读取进程停止通知失败：{error}"),
                }
            }
        });
        Self { thread }
    }

    fn close(self) -> std::thread::Result<()> {
        notify_stop_listener();
        self.thread.join()
    }
}

thread_local! {
    static INTERRUPTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static CHECKS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// 探索和终态收集可中断。已交付的执行错误叶及缓存读回可独立保留完整结果。
pub struct CheckScope {
    checks: bool,
    interrupted: bool,
}
impl CheckScope {
    pub fn enter(enabled: bool) -> Self {
        let previous = CHECKS.get();
        CHECKS.set(previous || enabled);
        Self { checks: previous, interrupted: INTERRUPTED.replace(false) }
    }
}
impl Drop for CheckScope {
    fn drop(&mut self) {
        CHECKS.set(self.checks);
        INTERRUPTED.set(self.interrupted);
    }
}
pub(crate) fn checks_enabled() -> bool {
    CHECKS.get()
}

pub fn stopping() -> bool {
    let stop = checks_enabled() && (reason().is_some() || soft_stop_active());
    #[cfg(test)]
    let stop = stop
        || TEST_STOP_AFTER.with(|remaining| match remaining.get() {
            Some(0) => true,
            Some(left) => {
                remaining.set(Some(left - 1));
                false
            }
            None => false,
        });
    if stop {
        INTERRUPTED.set(true);
    }
    stop
}

#[cfg(test)]
thread_local! {
    static TEST_STOP_AFTER: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
pub(crate) fn stop_after_checks<T>(checks: usize, run: impl FnOnce() -> T) -> T {
    let _scope = CheckScope::enter(true);
    assert_eq!(TEST_STOP_AFTER.replace(Some(checks)), None);
    let result = run();
    TEST_STOP_AFTER.set(None);
    result
}

// 信号可能恰好在调用完成后送达。只将实际放弃过计算的任务改为 ProgramStopped。
pub(crate) fn interrupted() -> bool {
    INTERRUPTED.get()
}

pub struct ProgramControl {
    previous: Vec<(i32, libc::sigaction)>,
    timer: Option<(mpsc::Sender<()>, std::thread::JoinHandle<()>)>,
    dispatcher: Option<StopDispatcher>,
}

impl ProgramControl {
    pub fn install() -> Self {
        STATE.compare_exchange(INACTIVE, RUNNING, Ordering::SeqCst, Ordering::SeqCst).expect("进程控制器已安装");
        let mut previous = Vec::new();
        for signal in [libc::SIGINT, libc::SIGTERM] {
            unsafe {
                let mut action: libc::sigaction = std::mem::zeroed();
                let mut old = std::mem::zeroed();
                action.sa_sigaction = request as *const () as usize;
                action.sa_flags = libc::SA_RESTART;
                libc::sigemptyset(&mut action.sa_mask);
                assert_eq!(libc::sigaction(signal, &action, &mut old), 0);
                previous.push((signal, old));
            }
        }
        Self { previous, timer: None, dispatcher: Some(StopDispatcher::new()) }
    }

    pub fn set_timeout(&mut self, start: Instant, limit: Duration) {
        self.set_timeouts(start, limit, None);
    }

    /// 按进程累计 CPU 时间片（`CLOCK_PROCESS_CPUTIME_ID`，按并发线程数折算预算）触发程序超时，
    /// 保留信号中断能力；与墙钟预算可独立并存。
    pub fn set_cpu_timeout(&mut self, start: Instant, limit: Duration, threads: usize) {
        self.set_timeouts(start, Duration::ZERO, Some((limit, threads)));
    }

    /// 同时独立管理墙钟超时、可选 CPU 时间片超时以及信号触发的在途 Z3 中断。
    /// 即使两种预算均为 0，仍保留轮询线程以确保 SIGINT/SIGTERM 可及时打断在途 Z3 求解。
    pub fn set_timeouts(&mut self, start: Instant, wall_limit: Duration, cpu_limit: Option<(Duration, usize)>) {
        if let Some((stop, thread)) = self.timer.take() {
            drop(stop);
            thread.join().unwrap();
        }
        let wall_deadline = (!wall_limit.is_zero()).then(|| start + wall_limit);
        let cpu_cfg = cpu_limit.filter(|(limit, _)| !limit.is_zero()).map(|(limit, threads)| {
            let cpu_start = process_cpu_time();
            let cpu_budget = limit.saturating_mul(u32::try_from(threads.max(1)).unwrap_or(u32::MAX));
            let wall_ceiling = start + limit.saturating_mul(6);
            (cpu_start, cpu_budget, wall_ceiling)
        });
        let now = Instant::now();
        if wall_deadline.is_some_and(|at| at <= now) || cpu_cfg.is_some_and(|(_, _, ceiling)| ceiling <= now) {
            request(TIMEOUT);
        }
        let (stop, receiver) = mpsc::channel();
        self.timer = Some((
            stop,
            std::thread::spawn(move || {
                // 信号处理器不能调用 Z3。重复通知覆盖登记 Context 到进入 FFI 的短窗口。
                loop {
                    let now = Instant::now();
                    let wall_exceeded = wall_deadline.is_some_and(|at| at <= now);
                    let cpu_exceeded = cpu_cfg.is_some_and(|(cpu_start, cpu_budget, wall_ceiling)| {
                        let cpu_over = match (cpu_start, process_cpu_time()) {
                            (Some(t0), Some(t1)) => t1.saturating_sub(t0) >= cpu_budget,
                            _ => false,
                        };
                        cpu_over || wall_ceiling <= now
                    });
                    if wall_exceeded || cpu_exceeded {
                        request(TIMEOUT);
                    }
                    if reason().is_some() {
                        crate::smt::interrupt_program_checks();
                    }
                    let tick = Duration::from_millis(20);
                    let next_deadline = match (wall_deadline, cpu_cfg.map(|(_, _, ceiling)| ceiling)) {
                        (Some(a), Some(b)) => Some(a.min(b)),
                        (Some(a), None) => Some(a),
                        (None, Some(b)) => Some(b),
                        (None, None) => None,
                    };
                    let wait = next_deadline.filter(|at| *at > now).map_or(tick, |at| (at - now).min(tick));
                    if receiver.recv_timeout(wait) != Err(mpsc::RecvTimeoutError::Timeout) {
                        return;
                    }
                }
            }),
        ));
    }
}

fn process_cpu_time() -> Option<Duration> {
    let mut ts = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    let rc = unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut ts) };
    if rc != 0 || ts.tv_sec < 0 || ts.tv_nsec < 0 {
        return None;
    }
    Some(Duration::new(ts.tv_sec as u64, ts.tv_nsec as u32))
}

impl Drop for ProgramControl {
    fn drop(&mut self) {
        // 关闭和停止只能有一方取得 RUNNING。停止获胜时，原因保留到分发结束。
        let _ = STATE.compare_exchange(RUNNING, CLOSING, Ordering::SeqCst, Ordering::SeqCst);
        if let Some((stop, thread)) = self.timer.take() {
            drop(stop);
            thread.join().unwrap();
        }
        let dispatched = self.dispatcher.take().unwrap().close();
        for (signal, previous) in &self.previous {
            unsafe { assert_eq!(libc::sigaction(*signal, previous, std::ptr::null_mut()), 0) };
        }
        let callbacks = std::mem::take(&mut *STOP_CALLBACKS.lock().unwrap());
        drop(callbacks);
        STATE.store(INACTIVE, Ordering::SeqCst);
        if let Err(panic) = dispatched {
            resume_unwind(panic);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    const LIMIT: Duration = Duration::from_secs(3);

    #[test]
    fn stop_callback_can_drop_its_listener() {
        if !crate::run_in_test_process(concat!(module_path!(), "::stop_callback_can_drop_its_listener")) {
            return;
        }
        let control = ProgramControl::install();
        let handle = Arc::new(Mutex::new(None::<StopListener>));
        let callback_handle = Arc::clone(&handle);
        let (finished, completion) = mpsc::channel();
        let listener = StopListener::new(move || {
            drop(callback_handle.lock().unwrap().take().unwrap());
            finished.send(reason()).unwrap();
        });
        *handle.lock().unwrap() = Some(listener);

        request(libc::SIGTERM);
        let closing = std::thread::spawn(move || drop(control));
        assert_eq!(completion.recv_timeout(LIMIT).unwrap(), Some("SIGTERM"));
        closing.join().unwrap();
        assert!(handle.lock().unwrap().is_none());
    }

    #[test]
    fn stop_dispatches_remaining_callbacks_and_restores_control_after_panic() {
        if !crate::run_in_test_process(concat!(
            module_path!(),
            "::stop_dispatches_remaining_callbacks_and_restores_control_after_panic"
        )) {
            return;
        }
        struct PanicOnDrop;
        impl Drop for PanicOnDrop {
            fn drop(&mut self) {
                panic!("后续异常载荷的析构失败");
            }
        }

        let control = ProgramControl::install();
        let _first = StopListener::new(|| std::panic::panic_any(17_u32));
        let (notified, notification) = mpsc::channel();
        let notified_second = notified.clone();
        let _second = StopListener::new(move || notified_second.send((2, reason())).unwrap());
        let _third = StopListener::new(|| std::panic::panic_any(PanicOnDrop));
        let _fourth = StopListener::new(move || notified.send((4, reason())).unwrap());

        request(TIMEOUT);
        request(libc::SIGINT);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(control)));
        for listener in [2, 4] {
            assert_eq!(notification.recv_timeout(LIMIT).unwrap(), (listener, Some("program-timeout")));
        }
        assert_eq!(*result.unwrap_err().downcast::<u32>().unwrap(), 17);
        assert!(!active());
        drop(ProgramControl::install());
    }

    #[test]
    fn internal_error_dispatches_stop_callbacks() {
        if !crate::run_in_test_process(concat!(module_path!(), "::internal_error_dispatches_stop_callbacks")) {
            return;
        }
        let control = ProgramControl::install();
        let (finished, completion) = mpsc::channel();
        let listener = StopListener::new(move || finished.send(reason()).unwrap());
        cancel_internal();
        drop(control);
        assert_eq!(completion.try_recv().unwrap(), Some("internal-error"));
        drop(listener);
    }

    #[test]
    fn close_rejects_requests_and_registrations_during_cleanup() {
        if !crate::run_in_test_process(concat!(
            module_path!(),
            "::close_rejects_requests_and_registrations_during_cleanup"
        )) {
            return;
        }

        struct Probe(mpsc::Sender<(Option<&'static str>, bool)>);
        impl Drop for Probe {
            fn drop(&mut self) {
                request(libc::SIGTERM);
                let accepted = StopListener::if_active(|| panic!("关闭后不得调用新监听者")).is_some();
                self.0.send((reason(), accepted)).unwrap();
            }
        }

        let control = ProgramControl::install();
        let (observed, observation) = mpsc::channel();
        let probe = Probe(observed);
        let _listener = StopListener::new(move || {
            drop(probe);
            panic!("关闭先成功时不得执行回调");
        });
        let closing = std::thread::spawn(move || drop(control));
        assert_eq!(observation.recv_timeout(LIMIT).unwrap(), (None, false));
        closing.join().unwrap();
        assert!(!active());
    }
}
