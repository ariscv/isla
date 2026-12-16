//! 为同一调用线程复用看门线程。槽锁串行化调用注销和 Z3 中断。

use super::{Z3InterruptHandle, Z3TimeoutError};
use std::cell::Cell;
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};
use z3_sys::Z3_context;

enum Call {
    Idle,
    Armed { deadline: Instant, interrupt: Z3InterruptHandle },
    Interrupted(Z3InterruptHandle),
    Shutdown,
}

struct State {
    call: Call,
    wake_at: Option<Instant>,
}

impl State {
    fn interrupt(&mut self) {
        let Call::Armed { interrupt, .. } = std::mem::replace(&mut self.call, Call::Idle) else { unreachable!() };
        interrupt.interrupt();
        self.call = Call::Interrupted(interrupt);
    }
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

#[cfg(has_bitwuzla)]
pub(in crate::smt) fn probe_interrupt() -> impl FnOnce() + Send {
    let slot = WATCHDOG.with(|watchdog| watchdog.slot.clone());
    move || {
        let mut state = slot.state.lock().unwrap();
        if matches!(state.call, Call::Armed { .. }) {
            state.interrupt();
            slot.changed.notify_all();
        }
    }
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
                        Call::Armed { deadline, .. } => {
                            let now = Instant::now();
                            if now >= *deadline {
                                state.interrupt();
                                #[cfg(test)]
                                shared.changed.notify_all();
                            } else {
                                let delay = *deadline - now;
                                state.wake_at = Some(*deadline);
                                (state, _) = shared.changed.wait_timeout(state, delay).unwrap();
                            }
                        }
                        Call::Interrupted(_) => {
                            // 原生检查进入资源作用域时会清除先到的取消标记。
                            state.wake_at = None;
                            (state, _) = shared.changed.wait_timeout(state, Duration::from_millis(1)).unwrap();
                            if let Call::Interrupted(interrupt) = &state.call {
                                interrupt.interrupt();
                                #[cfg(test)]
                                shared.changed.notify_all();
                            }
                        }
                        Call::Idle => {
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
            state.call = Call::Shutdown;
            self.slot.changed.notify_one();
        }
        self.thread.take().unwrap().join().expect("SMT 看门线程异常退出");
    }
}

struct ActiveCall<'a> {
    slot: &'a Slot,
    canceled: &'a Cell<bool>,
    expired: &'a Cell<bool>,
}

impl Drop for ActiveCall<'_> {
    fn drop(&mut self) {
        CALL_ARMED.set(false);
        let mut state = self.slot.state.lock().unwrap();
        match std::mem::replace(&mut state.call, Call::Idle) {
            Call::Interrupted(_) => {
                self.canceled.set(true);
                self.expired.set(true);
            }
            Call::Armed { deadline, .. } => self.expired.set(Instant::now() >= deadline),
            Call::Idle | Call::Shutdown => panic!("注销没有登记的 SMT 调用"),
        }
    }
}

thread_local! {
    static CALL_ARMED: Cell<bool> = const { Cell::new(false) };
}

pub(super) fn canceled(context: Z3_context) -> bool {
    CALL_ARMED.try_with(Cell::get).unwrap_or(false)
        && WATCHDOG
            .try_with(|watchdog| {
                matches!(&watchdog.slot.state.lock().unwrap().call,
                Call::Interrupted(interrupt) if interrupt.context == context)
            })
            .unwrap_or(false)
}

pub(super) fn call_until<T>(
    context: Z3_context,
    deadline: Instant,
    limit: Duration,
    canceled: &Cell<bool>,
    operation: super::SmtOperation,
    call: impl FnOnce() -> T,
) -> Result<Option<T>, Z3TimeoutError> {
    WATCHDOG.with(|watchdog| {
        let slot = &watchdog.slot;
        {
            let mut state = slot.state.lock().unwrap();
            assert!(matches!(state.call, Call::Idle), "同一线程只能登记一个 SMT 调用");
            if super::probe_canceled() {
                return Ok(None);
            }
            if Instant::now() >= deadline {
                return Err(Z3TimeoutError::Interrupted(limit));
            }
            state.call = Call::Armed { deadline, interrupt: Z3InterruptHandle::from_context(context) };
            // 已计划更早唤醒时，由看门线程醒来后重新读取当前调用。
            if state.wake_at.is_none_or(|wake_at| deadline < wake_at) {
                slot.changed.notify_one();
            }
        }
        let expired = Cell::new(false);
        assert!(!CALL_ARMED.replace(true));
        let guard = ActiveCall { slot, canceled, expired: &expired };
        #[cfg(test)]
        if let Some(armed) = super::TEST_ON_ARM.take() {
            armed.send(()).unwrap();
        }
        #[cfg(test)]
        if super::TEST_WAIT_FOR_WATCHDOG.replace(false)
            || (operation == super::SmtOperation::ModelEval && super::TEST_INTERRUPT_NEXT_MODEL_EVAL.replace(false))
        {
            let state = slot.state.lock().unwrap();
            let (state, _) = slot
                .changed
                .wait_timeout_while(state, Duration::from_secs(5), |state| matches!(state.call, Call::Armed { .. }))
                .unwrap();
            assert!(matches!(state.call, Call::Interrupted(_)));
            drop(state);
            if let Some(after_interrupt) = super::TEST_AFTER_WATCHDOG.take() {
                after_interrupt();
            }
        }
        #[cfg(not(test))]
        let _ = operation;
        let result = call();
        drop(guard);
        if super::probe_canceled() {
            Ok(None)
        } else if expired.get() {
            Err(Z3TimeoutError::Interrupted(limit))
        } else {
            Ok(Some(result))
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::smt::{Config, Context};

    #[test]
    fn disarm_detects_deadline_with_no_watchdog_interrupt() {
        let slot = Slot {
            state: Mutex::new(State {
                call: Call::Armed {
                    deadline: Instant::now(),
                    interrupt: Z3InterruptHandle::from_context(std::ptr::null_mut()),
                },
                wake_at: None,
            }),
            changed: Condvar::new(),
        };
        let canceled = Cell::new(false);
        let expired = Cell::new(false);
        drop(ActiveCall { slot: &slot, canceled: &canceled, expired: &expired });
        assert!(expired.get());
        assert!(!canceled.get());
        assert!(matches!(slot.state.lock().unwrap().call, Call::Idle));
    }

    #[test]
    fn worker_exit_joins_watchdog_and_releases_slot() {
        let slot = thread::spawn(|| {
            let context = Context::new(Config::new());
            let limit = Duration::from_secs(60);
            let canceled = Cell::new(false);
            assert_eq!(
                call_until(
                    context.z3_ctx,
                    Instant::now() + limit,
                    limit,
                    &canceled,
                    super::super::SmtOperation::CheckSat,
                    || 11
                ),
                Ok(Some(11))
            );
            WATCHDOG.with(|watchdog| {
                assert!(matches!(watchdog.slot.state.lock().unwrap().call, Call::Idle));
                assert!(!watchdog.thread.as_ref().unwrap().is_finished());
                Arc::downgrade(&watchdog.slot)
            })
        })
        .join()
        .unwrap();
        assert!(slot.upgrade().is_none(), "工作线程退出后必须已回收看门线程及其登记槽");
    }

    #[test]
    fn shutdown_joins_even_with_an_armed_slot() {
        let context = Context::new(Config::new());
        let watchdog = Watchdog::new();
        let slot = Arc::downgrade(&watchdog.slot);
        watchdog.slot.state.lock().unwrap().call = Call::Armed {
            deadline: Instant::now() + Duration::from_secs(60),
            interrupt: Z3InterruptHandle::from_context(context.z3_ctx),
        };
        drop(watchdog);
        assert!(slot.upgrade().is_none());
    }
}
