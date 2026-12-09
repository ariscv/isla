//! solve-state 的整场墙钟与进程信号。
use std::collections::BTreeMap;
use std::io::{ErrorKind, Read};
use std::os::{fd::AsRawFd, unix::net::UnixStream};
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};

const INACTIVE: i32 = -2;
const TIMEOUT: i32 = -1;
const RUNNING: i32 = 0;
static STATE: AtomicI32 = AtomicI32::new(INACTIVE);
static NOTIFICATION: OnceLock<(UnixStream, UnixStream)> = OnceLock::new();
static NOTIFY_FD: AtomicI32 = AtomicI32::new(-1);
type StopCallback = Arc<Mutex<Option<Box<dyn FnOnce() + Send>>>>;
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
    STATE.load(Ordering::Relaxed) != INACTIVE
}

pub fn reason() -> Option<&'static str> {
    match STATE.load(Ordering::SeqCst) {
        TIMEOUT => Some("program-timeout"),
        libc::SIGINT => Some("SIGINT"),
        libc::SIGTERM => Some("SIGTERM"),
        _ => None,
    }
}

pub struct StopListener {
    id: usize,
    callback: StopCallback,
}

impl StopListener {
    pub fn new(on_stop: impl FnOnce() + Send + 'static) -> Self {
        Self::if_active(on_stop).expect("进程停止监听需要已安装的程序控制器")
    }

    pub(crate) fn if_active(on_stop: impl FnOnce() + Send + 'static) -> Option<Self> {
        let mut callbacks = STOP_CALLBACKS.lock().unwrap();
        if !active() {
            return None;
        }
        let id = NEXT_LISTENER
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| next.checked_add(1))
            .expect("进程停止监听编号溢出");
        let callback: StopCallback = Arc::new(Mutex::new(Some(Box::new(on_stop))));
        if reason().is_some() {
            drop(callbacks);
            callback.lock().unwrap().take().unwrap()();
        } else {
            assert!(callbacks.insert(id, Arc::clone(&callback)).is_none());
        }
        Some(Self { id, callback })
    }
}

impl Drop for StopListener {
    fn drop(&mut self) {
        STOP_CALLBACKS.lock().unwrap().remove(&self.id);
        // 分发线程可能已取走登记项。清除尚未执行的回调，或等待已经开始的回调结束。
        self.callback.lock().unwrap().take();
    }
}

struct StopDispatcher {
    done: Arc<AtomicBool>,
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
        let done = Arc::new(AtomicBool::new(false));
        let listening_done = done.clone();
        let thread = std::thread::spawn(move || {
            let mut reader = reader;
            let mut bytes = [0; 64];
            loop {
                if reason().is_some() {
                    let callbacks = std::mem::take(&mut *STOP_CALLBACKS.lock().unwrap());
                    for callback in callbacks.into_values() {
                        if let Some(on_stop) = callback.lock().unwrap().take() {
                            on_stop();
                        }
                    }
                    break;
                }
                if listening_done.load(Ordering::SeqCst) {
                    break;
                }
                match reader.read(&mut bytes) {
                    Ok(0) => panic!("进程停止通知套接字意外关闭"),
                    Ok(_) => (),
                    Err(error) if error.kind() == ErrorKind::Interrupted => (),
                    Err(error) => panic!("读取进程停止通知失败：{error}"),
                }
            }
        });
        Self { done, thread }
    }

    fn close(self) {
        self.done.store(true, Ordering::SeqCst);
        notify_stop_listener();
        self.thread.join().expect("进程停止监听线程异常退出");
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
    let stop = checks_enabled() && reason().is_some();
    if stop {
        INTERRUPTED.set(true);
    }
    stop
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
        assert_eq!(STATE.swap(RUNNING, Ordering::Relaxed), INACTIVE);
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
        let deadline = (!limit.is_zero()).then(|| start + limit);
        if deadline.is_some_and(|at| at <= Instant::now()) {
            request(TIMEOUT);
        }
        let (stop, receiver) = mpsc::channel();
        self.timer = Some((
            stop,
            std::thread::spawn(move || {
                // 信号处理器不能调用 Z3。重复通知覆盖登记 Context 到进入 FFI 的短窗口。
                loop {
                    let now = Instant::now();
                    if deadline.is_some_and(|at| at <= now) {
                        request(TIMEOUT);
                    }
                    if reason().is_some() {
                        crate::smt::interrupt_program_checks();
                    }
                    let tick = Duration::from_millis(20);
                    let wait = deadline.filter(|at| *at > now).map_or(tick, |at| (at - now).min(tick));
                    if receiver.recv_timeout(wait) != Err(mpsc::RecvTimeoutError::Timeout) {
                        return;
                    }
                }
            }),
        ));
    }
}

impl Drop for ProgramControl {
    fn drop(&mut self) {
        if let Some((stop, thread)) = self.timer.take() {
            drop(stop);
            thread.join().unwrap();
        }
        self.dispatcher.take().unwrap().close();
        for (signal, previous) in &self.previous {
            unsafe { assert_eq!(libc::sigaction(*signal, previous, std::ptr::null_mut()), 0) };
        }
        let mut callbacks = STOP_CALLBACKS.lock().unwrap();
        STATE.store(INACTIVE, Ordering::Relaxed);
        callbacks.clear();
    }
}
