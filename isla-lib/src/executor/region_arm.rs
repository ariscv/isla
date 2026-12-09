//! 区域臂跨 Context 移交的纯数据标识。
//!
//! 跨线程交付使用稳定的区域和逻辑臂次序，不能以
//! worker、到达时间或全局计数决定符号编号。
use super::{Fraction, Frame, PathTimeout, SourceLoc, TaskId, TaskState};
use crate::bitvector::BV;
use crate::error::ExecError;
use crate::executor::frame::LocalFrame;
use crate::ir::Name;
use crate::smt::smtlib::Exp;
use crate::smt::{ArmEntry, Checkpoint, DeferredArmAssertions, Event, SliceSuffix, Solver, Sym, SymRemap};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};

pub(super) struct ThreadSlot<'a> {
    pub(super) tid: usize,
    pub(super) release: Option<Box<dyn FnOnce() + Send + 'a>>,
}

impl Drop for ThreadSlot<'_> {
    fn drop(&mut self) {
        if let Some(release) = self.release.take() {
            release();
        }
    }
}

pub(super) struct Cancellation {
    flag: Arc<AtomicBool>,
    parent: Option<Arc<Self>>,
}

impl Cancellation {
    pub(super) fn new(flag: Arc<AtomicBool>, parent: Option<Arc<Self>>) -> Arc<Self> {
        Arc::new(Self { flag, parent })
    }

    pub(super) fn is_cancelled(&self) -> bool {
        std::iter::successors(Some(self), |node| node.parent.as_deref()).any(|node| node.flag.load(Ordering::Acquire))
    }
}

pub(super) trait ArmThreads<'ir, B: BV>: Sync {
    fn reserve(&self) -> Option<ThreadSlot<'_>>;

    fn suspend(&self) -> Option<Box<dyn FnOnce() + '_>> {
        None
    }

    fn resume_requests(&self) -> Option<Arc<AtomicUsize>> {
        None
    }

    fn resume(&self) {}

    fn helper_capacity(&self) -> usize {
        usize::MAX
    }

    fn wake_idle_caches(&self) {}

    fn enqueue_reserved(&self, work: QueuedArm<'ir, B>, _slot: &mut ThreadSlot<'_>) -> Option<QueuedArm<'ir, B>> {
        Some(work)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Scheduler<'a, 'ir, B: BV> {
    pub threads: &'a dyn ArmThreads<'ir, B>,
    pub queue: &'a ArmQueue<'ir, B>,
}

pub(super) struct ArmJob<'ir, B: BV> {
    /// 已选定的循环片使用预先分支的帧和实际消费者查询模式。
    pub slice: Option<(usize, bool)>,
    pub entry: ArmEntry<B>,
    pub options: (crate::smt::SolverOptions, bool),
    pub base: LocalFrame<'ir, B>,
    pub pc: usize,
    pub guard: Exp<Sym>,
    pub task: TaskId,
    pub fraction: Fraction,
    pub timeout: PathTimeout,
    pub info: SourceLoc,
}

pub(super) type Delivery<'ir, B> = Option<RemoteArrival<'ir, B>>;
pub(super) type ArmCell<'ir, B> = JoinCell<Delivery<'ir, B>>;

thread_local! {
    static REGISTER_INITIALS: RefCell<Option<Arc<Mutex<HashSet<Name>>>>> = const { RefCell::new(None) };
}

pub(crate) fn record_register_initial(name: Name) {
    REGISTER_INITIALS.with_borrow(|inputs| {
        if let Some(inputs) = inputs {
            inputs.lock().unwrap().insert(name);
        }
    });
}

pub(super) fn capture_register_initials<T>(initials: Arc<Mutex<HashSet<Name>>>, run: impl FnOnce() -> T) -> T {
    struct Restore(Option<Arc<Mutex<HashSet<Name>>>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            REGISTER_INITIALS.replace(self.0.take());
        }
    }
    let _restore = Restore(REGISTER_INITIALS.replace(Some(initials)));
    run()
}

pub(super) fn include_register_initials(inputs: HashSet<Name>) {
    REGISTER_INITIALS.with_borrow(|parent| {
        if let Some(parent) = parent {
            parent.lock().unwrap().extend(inputs);
        }
    });
}

pub(super) struct QueuedArm<'ir, B: BV> {
    pub job: ArmJob<'ir, B>,
    pub cell: Arc<ArmCell<'ir, B>>,
    pub failure: ExecError,
    pub parent_attempt: Option<usize>,
}

/// 普通任务独占队列。只有等候子臂的线程才借出自己的执行名额。
pub(super) struct ArmQueue<'ir, B: BV> {
    inner: Mutex<(usize, std::collections::VecDeque<QueuedArm<'ir, B>>)>,
    changed: Condvar,
}

impl<'ir, B: BV> ArmQueue<'ir, B> {
    pub(super) fn new() -> Self {
        Self { inner: Mutex::new((0, Default::default())), changed: Condvar::new() }
    }

    pub(super) fn helper_capacity(&self, threads: &dyn ArmThreads<'ir, B>) -> usize {
        let queue = self.inner.lock().unwrap();
        if queue.0 > queue.1.len() {
            threads.helper_capacity()
        } else {
            0
        }
    }

    pub(super) fn enqueue(&self, work: QueuedArm<'ir, B>) {
        self.inner.lock().unwrap().1.push_back(work);
        self.changed.notify_one();
    }

    pub(super) fn retire(&self, cell: &ArmCell<'ir, B>) {
        self.inner.lock().unwrap().1.retain(|work| !std::ptr::eq(work.cell.as_ref(), cell));
        self.changed.notify_all();
    }

    pub(super) fn wake(&self) {
        let _lock = self.inner.lock().unwrap();
        self.changed.notify_all();
    }

    #[cfg(test)]
    pub(super) fn help_until(
        &self,
        cell: &ArmCell<'ir, B>,
        execute: impl FnMut(QueuedArm<'ir, B>),
        state: &TaskState<B>,
    ) {
        self.help_until_with(cell, execute, || {}, None, state);
    }

    pub(super) fn help_until_with(
        &self,
        cell: &ArmCell<'ir, B>,
        mut execute: impl FnMut(QueuedArm<'ir, B>),
        mut before_wait: impl FnMut(),
        threads: Option<&dyn ArmThreads<'ir, B>>,
        state: &TaskState<B>,
    ) {
        let mut queue = self.inner.lock().unwrap();
        loop {
            let mut target = cell.inner.lock().unwrap();
            if target.state != ArmJobState::Claimed {
                break;
            }
            // 优先协助最新入队的子臂，让等待它的上层臂尽早恢复。
            if let Some(work) = queue.1.pop_back() {
                drop(target);
                drop(queue);
                execute(work);
                queue = self.inner.lock().unwrap();
            } else {
                before_wait();
                target.register_waiter(WaitFor::Delivery, threads.and_then(ArmThreads::resume_requests));
                let failed = threads.and_then(ArmThreads::suspend);
                drop(target);
                queue.0 += 1;
                #[cfg(test)]
                observe(state, "idle_helper").expect("等待名额观察点不可失败");
                let _ = state;
                if let Some(cleanup) = failed {
                    drop(queue);
                    cleanup();
                    queue = self.inner.lock().unwrap();
                }
                queue = self
                    .changed
                    .wait_while(queue, |queue| queue.1.is_empty() && cell.state() == ArmJobState::Claimed)
                    .unwrap();
                // 入队的新臂也能唤醒帮助者，此时交付单元仍可能等待结果。
                cell.inner.lock().unwrap().request_resume(WaitFor::Delivery);
                queue.0 -= 1;
                drop(queue);
                #[cfg(test)]
                observe(state, "before_resume").expect("恢复名额观察点不可失败");
                if let Some(threads) = threads {
                    threads.resume();
                }
                queue = self.inner.lock().unwrap();
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArmJobState {
    Queued,
    Reclaimed,
    Claimed,
    Arrived,
    Cancelled,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WaitFor {
    Delivery,
    Worker,
}

struct JoinState<T> {
    state: ArmJobState,
    result: Option<Result<T, ExecError>>,
    worker_running: bool,
    waiter: Option<(WaitFor, Arc<AtomicUsize>)>,
}

impl<T> JoinState<T> {
    fn register_waiter(&mut self, wait_for: WaitFor, requests: Option<Arc<AtomicUsize>>) {
        assert!(self.waiter.is_none(), "远端臂只能由一个父线程等待");
        self.waiter = requests.map(|requests| (wait_for, requests));
    }

    fn request_resume(&mut self, wait_for: WaitFor) {
        if self.waiter.as_ref().is_some_and(|(event, _)| *event == wait_for) {
            let (_, requests) = self.waiter.take().unwrap();
            // 在发布唤醒之前登记，交付线程归还名额时即可看到请求。
            requests.fetch_add(1, Ordering::AcqRel);
        }
    }
}

/// 状态与返回值共用锁，唤醒前先发布结果，等待者始终在锁内检查谓词。
pub(crate) struct JoinCell<T> {
    inner: Mutex<JoinState<T>>,
    changed: Condvar,
    pub(super) cancelled: Arc<AtomicBool>,
    // 在交付前公开已经生成的初值，接收方可立即取消冲突臂。
    pub(super) register_initials: Arc<Mutex<HashSet<Name>>>,
}

impl<T> JoinCell<T> {
    pub(crate) fn new() -> Self {
        Self {
            inner: Mutex::new(JoinState {
                state: ArmJobState::Queued,
                result: None,
                worker_running: false,
                waiter: None,
            }),
            changed: Condvar::new(),
            cancelled: Arc::new(AtomicBool::new(false)),
            register_initials: Arc::new(Mutex::new(HashSet::new())),
        }
    }

    #[cfg(test)]
    pub(super) fn observe_id<B>(&self, state: &TaskState<B>, point: &str) -> Result<(), ExecError> {
        if let Some(hook) = &state.arm_test_hook {
            hook(&format!("{point}/{self:p}"))?;
        }
        Ok(())
    }

    pub(super) fn worker_enqueued(&self) {
        let mut slot = self.inner.lock().unwrap();
        assert!(!slot.worker_running);
        slot.worker_running = true;
    }

    pub(super) fn worker_finished(&self) {
        let mut slot = self.inner.lock().unwrap();
        assert!(slot.worker_running);
        slot.worker_running = false;
        slot.request_resume(WaitFor::Worker);
        self.changed.notify_all();
    }

    pub(super) fn wait_for_worker<'ir, B: BV>(&self, threads: &dyn ArmThreads<'ir, B>) {
        let mut slot = self.inner.lock().unwrap();
        if slot.worker_running {
            slot.register_waiter(WaitFor::Worker, threads.resume_requests());
            if let Some(cleanup) = threads.suspend() {
                drop(slot);
                cleanup();
                slot = self.inner.lock().unwrap();
            }
            drop(self.changed.wait_while(slot, |slot| slot.worker_running).unwrap());
            threads.resume();
        }
    }

    pub(crate) fn try_claim(&self) -> bool {
        self.claim_as(ArmJobState::Claimed)
    }

    pub(super) fn try_reclaim(&self) -> bool {
        self.claim_as(ArmJobState::Reclaimed)
    }

    fn claim_as(&self, state: ArmJobState) -> bool {
        let mut slot = self.inner.lock().unwrap();
        if slot.state != ArmJobState::Queued {
            return false;
        }
        slot.state = state;
        true
    }

    pub(crate) fn deliver(&self, result: Result<T, ExecError>) {
        let mut slot = self.inner.lock().unwrap();
        if self.cancelled.load(Ordering::Acquire) {
            return;
        }
        assert_eq!(slot.state, ArmJobState::Claimed);
        slot.state = if result.is_ok() { ArmJobState::Arrived } else { ArmJobState::Cancelled };
        slot.result = Some(result);
        slot.request_resume(WaitFor::Delivery);
        self.changed.notify_all();
    }

    pub(super) fn cancel(&self, error: ExecError) {
        let mut slot = self.inner.lock().unwrap();
        if matches!(slot.state, ArmJobState::Queued | ArmJobState::Claimed) {
            self.cancelled.store(true, Ordering::Release);
            slot.state = ArmJobState::Cancelled;
            slot.result = Some(Err(error));
            slot.request_resume(WaitFor::Delivery);
            self.changed.notify_all();
        }
    }

    pub(crate) fn state(&self) -> ArmJobState {
        self.inner.lock().unwrap().state
    }

    pub(super) fn take(&self) -> Result<T, ExecError> {
        let slot = self.inner.lock().unwrap();
        self.changed
            .wait_while(slot, |slot| slot.state == ArmJobState::Claimed)
            .unwrap()
            .result
            .take()
            .expect("远端臂只能交付一次")
    }
}

pub(super) fn transferable_entry<B>(frame: &LocalFrame<B>) -> bool {
    frame.region_arrivals.is_empty()
        && frame.arm_error.is_none()
        && frame.pending_retry_operand.is_none()
        && frame.local_state.expression_retry_operands.is_none()
}

/// 仅用于测试确定认领和到达次序；生产诊断记录实际的领取、取回及导入。
#[inline]
pub(super) fn observe<B>(state: &TaskState<B>, point: &'static str) -> Result<(), ExecError> {
    #[cfg(test)]
    if let Some(hook) = &state.arm_test_hook {
        hook(point)?;
    }
    let _ = state;
    if matches!(point, "worker_claimed" | "reclaimed" | "imported" | "failed" | "serial_retry" | "no_slot")
        && crate::config::RegionOptions::current().progress
    {
        eprintln!("[REGION_ARM] {point}");
    }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct RegionId(Vec<usize>);

impl RegionId {
    pub(crate) fn new(path: Vec<usize>) -> Self {
        Self(path)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct ArmPath(Vec<usize>);

impl ArmPath {
    pub(crate) fn new(path: Vec<usize>) -> Self {
        Self(path)
    }
}

/// 在 A 已占用的编号之后，为远端臂的新符号分配稳定的连续范围。
///
/// 入口前缀符号不在输入列表中；它们必须保持原编号。每个逻辑臂内的符号按其
/// 本地创建次序排序，臂之间按 `(RegionId, ArmPath)` 排序。
pub(crate) fn reserve_arm_symbols<B: BV>(
    solver: &mut Solver<B>,
    region: RegionId,
    arm: ArmPath,
    symbols: std::ops::Range<u32>,
) -> Option<SymRemap> {
    let start = solver.next_join_symbol();
    let count = symbols.end.checked_sub(symbols.start).expect("远端臂符号范围无效");
    solver.reserve_join_symbols(start, start.checked_add(count).expect("区域臂编号溢出"));
    (count != 0 && start != symbols.start).then(|| {
        SymRemap::for_region_arms(Sym::from_u32(start), vec![(region, arm, symbols.map(Sym::from_u32).collect())])
    })
}

/// B worker 交付给固定 A 汇合者的纯 Rust 数据。它不携带 Z3 AST、Solver 或 Context。
pub(super) struct ErrorLeaf<'ir, B> {
    pub task: TaskId,
    pub fraction: Fraction,
    pub frame: Frame<'ir, B>,
    pub checkpoint: Checkpoint<B>,
    pub fork: (crate::smt::smtlib::Def, Event<B>),
}

pub(crate) struct RemoteArrival<'ir, B> {
    pub(super) errors: Vec<ErrorLeaf<'ir, B>>,
    pub(super) dead: bool,
    pub(crate) region: RegionId,
    pub(crate) arm: ArmPath,
    pub(crate) symbols: std::ops::Range<u32>,
    pub(crate) suffix: SliceSuffix<B>,
    /// 派发时的片入口条件。只引用公共入口符号，接收端用它投影义务前缀。
    pub(super) slice_guard: Option<Exp<Sym>>,
    pub(crate) scalar_layouts: Vec<(Sym, crate::smt::ScalarLayout)>,
    pub(crate) witnesses: crate::smt::WitnessPool,
    pub(crate) deferred: Option<DeferredArmAssertions>,
    pub(crate) frames: Vec<LocalFrame<'ir, B>>,
    pub(super) timing: crate::timeout::PathTimeSnapshot,
    pub(super) calls: Option<super::stats::loop_observations::Calls>,
    pub(super) control_entry: Option<super::control_observation::ControlObservation>,
}

impl<'ir, B: BV> RemoteArrival<'ir, B> {
    pub(crate) fn remap_symbols(
        &mut self,
        remap: Option<&SymRemap>,
        history_prefix: usize,
        error_events: &HashMap<*const Event<B>, Arc<Event<B>>>,
        mapped_guards: &mut HashMap<*const crate::smt::EventGuard, Arc<crate::smt::EventGuard>>,
    ) {
        self.suffix.remap_symbols(remap, error_events, mapped_guards);
        let Some(remap) = remap else { return };
        for (sym, _) in &mut self.scalar_layouts {
            *sym = remap.get(*sym);
        }
        self.witnesses.remap(remap);
        if let Some(deferred) = &mut self.deferred {
            deferred.remap_symbols(remap);
        }
        for frame in &mut self.frames {
            frame.remap_symbols(remap, history_prefix);
        }
    }
}
