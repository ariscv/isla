//! 为同一调用线程复用看门线程。槽锁串行化调用注销和 Z3 中断。

use super::{clear_context_cancellation, Z3InterruptHandle, Z3TimeoutError};
use std::cell::Cell;
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};
use z3_sys::Z3_context;

enum Call {
    Idle,
    Armed { deadline: Instant, interrupt: Z3InterruptHandle },
    Interrupted,
    Shutdown,
}

struct State {
    call: Call,
    wake_at: Option<Instant>,
}

struct Slot {
    state: Mutex<State>,
    changed: Condvar,
}

struct Watchdog {
    slot: Arc<Slot>,
    thread: Option<JoinHandle<()>>,
}

thread_local! {
    static WATCHDOG: Watchdog = Watchdog::new();
}

impl Watchdog {
    fn new() -> Self {
        let slot =
            Arc::new(Slot { state: Mutex::new(State { call: Call::Idle, wake_at: None }), changed: Condvar::new() });
        let shared = slot.clone();
        #[cfg(test)]
        super::TEST_WATCHDOG_STARTS.set(super::TEST_WATCHDOG_STARTS.get() + 1);
        let thread = thread::Builder::new()
            .name("isla-smt-watchdog".to_owned())
            .spawn(move || {
                let mut state = shared.state.lock().unwrap();
                loop {
                    match &state.call {
                        Call::Shutdown => break,
                        Call::Armed { deadline, interrupt } => {
                            let now = Instant::now();
                            if now >= *deadline {
                                interrupt.interrupt();
                                state.call = Call::Interrupted;
                                #[cfg(test)]
                                shared.changed.notify_all();
                            } else {
                                let delay = *deadline - now;
                                state.wake_at = Some(*deadline);
                                (state, _) = shared.changed.wait_timeout(state, delay).unwrap();
                            }
                        }
                        Call::Idle | Call::Interrupted => {
                            state.wake_at = None;
                            state = shared.changed.wait(state).unwrap();
                        }
                    }
                }
            })
            .expect("无法启动 SMT 看门线程");
        Self { slot, thread: Some(thread) }
    }
}

impl Drop for Watchdog {
    fn drop(&mut self) {
        {
            let mut state = self.slot.state.lock().unwrap();
            assert!(matches!(state.call, Call::Idle), "SMT 调用退出前不能关闭看门线程");
            state.call = Call::Shutdown;
            self.slot.changed.notify_one();
        }
        self.thread.take().unwrap().join().expect("SMT 看门线程异常退出");
    }
}

struct ActiveCall<'a> {
    slot: &'a Slot,
    context: Z3_context,
    interrupted: &'a Cell<bool>,
}

impl Drop for ActiveCall<'_> {
    fn drop(&mut self) {
        let call = std::mem::replace(&mut self.slot.state.lock().unwrap().call, Call::Idle);
        match call {
            Call::Interrupted => {
                self.interrupted.set(true);
                clear_context_cancellation(self.context);
            }
            Call::Armed { .. } => (),
            Call::Idle | Call::Shutdown => panic!("注销没有登记的 SMT 调用"),
        }
    }
}

pub(super) fn thread_interrupt_call_with_timeout<T>(
    context: Z3_context,
    duration: Duration,
    call: impl FnOnce() -> T,
) -> Result<T, Z3TimeoutError> {
    assert!(!duration.is_zero(), "SMT 单次限时必须大于零");
    WATCHDOG.with(|watchdog| {
        let slot = &watchdog.slot;
        {
            let mut state = slot.state.lock().unwrap();
            assert!(matches!(state.call, Call::Idle), "同一线程只能登记一个 SMT 调用");
            let deadline = Instant::now().checked_add(duration).expect("SMT 单次限时溢出");
            state.call = Call::Armed { deadline, interrupt: Z3InterruptHandle::from_context(context) };
            // 已计划更早唤醒时，由看门线程醒来后重新读取当前调用。
            if state.wake_at.is_none_or(|wake_at| deadline < wake_at) {
                slot.changed.notify_one();
            }
        }
        let interrupted = Cell::new(false);
        let guard = ActiveCall { slot, context, interrupted: &interrupted };
        let result = call();
        #[cfg(test)]
        if super::TEST_WAIT_FOR_WATCHDOG.replace(false) {
            let state = slot.state.lock().unwrap();
            drop(slot.changed.wait_while(state, |state| matches!(state.call, Call::Armed { .. })).unwrap());
        }
        drop(guard);
        if interrupted.get() {
            Err(Z3TimeoutError::Interrupted(duration))
        } else {
            Ok(result)
        }
    })
}
