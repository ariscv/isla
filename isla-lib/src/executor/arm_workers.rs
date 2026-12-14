//! 普通任务与远端臂共用全局名额，常驻线程按需由短命线程补位。
use super::*;
use crate::config::PathMergeMemoryConfig;
use crate::smt::{memory_reclaim, ArmReplay};
use region_merge::parallel_arms::{arm_context, execute_job};
use std::panic::{catch_unwind, AssertUnwindSafe};

pub(super) struct WorkerArm<'ir, 'task, B: BV> {
    pub work: region_arm::QueuedArm<'ir, B>,
    pub state: &'task TaskState<B>,
    pub stop: Option<&'task StopConditions>,
    pub queue: Arc<region_arm::ArmQueue<'ir, B>>,
}

struct FinishGuard<'ir, B: BV> {
    cell: Arc<region_arm::ArmCell<'ir, B>>,
}

impl<B: BV> Drop for FinishGuard<'_, B> {
    fn drop(&mut self) {
        self.cell.worker_finished();
    }
}

pub(super) enum WorkerJob<'ir, 'task, B: BV> {
    Task(Task<'ir, 'task, B>),
    Arm(WorkerArm<'ir, 'task, B>),
}

struct WorkerPlace<'ir, 'task, B: BV> {
    idle: bool,
    affinity: Option<(TaskId, Checkpoint<B>)>,
    assigned: Option<WorkerJob<'ir, 'task, B>>,
}

struct WorkerSlots<'ir, 'task, B: BV> {
    closed: bool,
    pending_arms: VecDeque<WorkerJob<'ir, 'task, B>>,
    pending_tasks: VecDeque<WorkerJob<'ir, 'task, B>>,
    places: Vec<WorkerPlace<'ir, 'task, B>>,
}

pub(super) struct WorkerQueue<'ir, 'task, B: BV> {
    inner: Mutex<WorkerSlots<'ir, 'task, B>>,
    ready: Vec<Condvar>,
    pub panic: Mutex<Option<Box<dyn std::any::Any + Send>>>,
}

impl<'ir, 'task, B: BV> WorkerQueue<'ir, 'task, B> {
    pub(super) fn new(count: usize) -> Self {
        Self {
            inner: Mutex::new(WorkerSlots {
                closed: false,
                pending_arms: VecDeque::new(),
                pending_tasks: VecDeque::new(),
                places: (0..count).map(|_| WorkerPlace { idle: true, affinity: None, assigned: None }).collect(),
            }),
            ready: (0..count).map(|_| Condvar::new()).collect(),
            panic: Mutex::new(None),
        }
    }

    pub(super) fn push(&self, job: WorkerJob<'ir, 'task, B>) {
        let mut state = self.inner.lock().unwrap();
        assert!(!state.closed, "执行线程池关闭后不得派发任务");
        if matches!(job, WorkerJob::Task(_)) && !state.pending_arms.is_empty() {
            state.pending_tasks.push_back(job);
            return;
        }
        let chosen = state
            .places
            .iter()
            .enumerate()
            .filter(|(_, worker)| worker.idle)
            .max_by_key(|(index, worker)| {
                let score = match (&job, &worker.affinity) {
                    (WorkerJob::Arm(arm), Some((task, checkpoint))) if *task == arm.work.job.task => {
                        (2, checkpoint.shared_arm_depth(arm.work.job.entry.checkpoint()))
                    }
                    // 普通任务和无公共前缀的臂优先使用尚未缓存入口的线程。
                    _ => (usize::from(worker.affinity.is_none()), 0),
                };
                (score, std::cmp::Reverse(*index))
            })
            .map(|(index, _)| index);
        if let Some(index) = chosen {
            let worker = &mut state.places[index];
            assert!(worker.assigned.is_none());
            worker.assigned = Some(job);
            worker.idle = false;
            self.ready[index].notify_one();
        } else {
            match job {
                WorkerJob::Arm(_) => state.pending_arms.push_back(job),
                WorkerJob::Task(_) => state.pending_tasks.push_back(job),
            }
        }
    }

    pub(super) fn take_pending_for_spare(&self) -> Option<WorkerJob<'ir, 'task, B>> {
        let mut state = self.inner.lock().unwrap();
        assert!(!state.closed, "执行线程池关闭后不得派发替补线程");
        if state.places.iter().any(|place| place.idle) {
            return None;
        }
        state.pending_arms.pop_front().or_else(|| state.pending_tasks.pop_front())
    }

    pub(super) fn cancel_failed_starts(failed: Vec<WorkerArm<'ir, 'task, B>>) {
        for arm in failed {
            let finish = FinishGuard { cell: arm.work.cell };
            finish.cell.cancel(arm.work.failure);
            arm.queue.wake();
        }
    }

    pub(super) fn advertise(&self, tid: usize, affinity: Option<(TaskId, Checkpoint<B>)>) {
        let mut state = self.inner.lock().unwrap();
        let worker = &mut state.places[tid];
        assert!(!worker.idle && worker.assigned.is_none());
        worker.affinity = affinity;
        worker.idle = true;
    }

    pub(super) fn wake_idle_caches(&self) {
        let state = self.inner.lock().unwrap();
        for (index, worker) in state.places.iter().enumerate() {
            if worker.idle && worker.affinity.is_some() {
                self.ready[index].notify_one();
            }
        }
    }

    #[cfg(test)]
    pub(super) fn take(&self, tid: usize, cached: bool) -> Option<WorkerJob<'ir, 'task, B>> {
        self.take_with_cache(tid, cached.then(PathMergeMemoryConfig::default))
    }

    pub(super) fn take_with_cache(
        &self,
        tid: usize,
        cache: Option<PathMergeMemoryConfig>,
    ) -> Option<WorkerJob<'ir, 'task, B>> {
        let ready = &self.ready[tid];
        let no_work = |state: &mut WorkerSlots<'ir, 'task, B>| {
            !state.closed
                && state.pending_arms.is_empty()
                && state.pending_tasks.is_empty()
                && state.places[tid].assigned.is_none()
        };
        let mut state = self.inner.lock().unwrap();
        if let Some(cache) = cache.filter(|_| no_work(&mut state)) {
            if let Some(timeout) = cache.idle_cache_timeout(memory_reclaim::estimated_bytes()) {
                let wait;
                (state, wait) = ready.wait_timeout_while(state, timeout, no_work).unwrap();
                if wait.timed_out()
                    && no_work(&mut state)
                    && (cache.budget_mb == 0 || cache.under_pressure(memory_reclaim::estimated_bytes()))
                {
                    state.places[tid].affinity = None;
                    return None;
                }
            }
            if no_work(&mut state) {
                state = ready
                    .wait_while(state, |state| {
                        no_work(state) && !cache.under_pressure(memory_reclaim::estimated_bytes())
                    })
                    .unwrap();
                if !state.closed && (no_work(&mut state) || cache.under_pressure(memory_reclaim::estimated_bytes())) {
                    state.places[tid].affinity = None;
                    return None;
                }
            }
        } else if cache.is_none() {
            state = ready.wait_while(state, no_work).unwrap();
        }
        let worker = &mut state.places[tid];
        let affinity = worker.affinity.take();
        let assigned = worker.assigned.take();
        worker.idle = false;
        if let Some(job) = assigned {
            return Some(job);
        }
        if let Some((task, checkpoint)) = affinity {
            let best = state
                .pending_arms
                .iter()
                .enumerate()
                .filter_map(|(index, job)| {
                    let WorkerJob::Arm(arm) = job else { return None };
                    (arm.work.job.task == task).then(|| {
                        (checkpoint.shared_arm_depth(arm.work.job.entry.checkpoint()), std::cmp::Reverse(index))
                    })
                })
                .max();
            if let Some((_, std::cmp::Reverse(index))) = best {
                return state.pending_arms.remove(index);
            }
        }
        // 先推进可能阻塞区域汇合的臂。
        state.pending_arms.pop_front().or_else(|| state.pending_tasks.pop_front())
    }

    pub(super) fn close(&self) {
        let mut state = self.inner.lock().unwrap();
        assert!(
            state.pending_arms.is_empty()
                && state.pending_tasks.is_empty()
                && state.places.iter().all(|worker| worker.assigned.is_none())
        );
        state.closed = true;
        for ready in &self.ready {
            ready.notify_all();
        }
    }

    fn record_panic(&self, result: std::thread::Result<()>) -> bool {
        if let Err(payload) = result {
            self.panic.lock().unwrap().get_or_insert(payload);
            true
        } else {
            false
        }
    }
}

impl<'ir, 'task, 'collector, B: BV, R: Send + Sync> MultiRuntime<'ir, 'task, 'collector, B, R> {
    pub(super) fn spawn_spare<'scope, 'env>(
        self: &Arc<Self>,
        scope: &'scope thread::Scope<'scope, 'env>,
        job: WorkerJob<'ir, 'task, B>,
    ) -> Result<(), WorkerJob<'ir, 'task, B>>
    where
        'ir: 'scope,
        'task: 'scope,
        'collector: 'scope,
    {
        let handoff = Arc::new(Mutex::new(Some(job)));
        let initial = Arc::clone(&handoff);
        let runtime = Arc::clone(self);
        let tid = self.next_tid.fetch_add(1, Ordering::Relaxed);
        match thread::Builder::new().spawn_scoped(scope, move || {
            let job = initial.lock().unwrap().take().expect("替补线程必须取得已经预留名额的工作");
            runtime.run_jobs(scope, tid, false, Some(job));
        }) {
            Ok(_) => Ok(()),
            Err(error) => {
                self.workers.as_ref().unwrap().record_panic(Err(Box::new(format!("无法启动替补执行线程：{error}"))));
                Err(handoff.lock().unwrap().take().unwrap())
            }
        }
    }

    pub(super) fn worker_loop<'scope, 'env>(self: &Arc<Self>, scope: &'scope thread::Scope<'scope, 'env>, tid: usize)
    where
        'ir: 'scope,
        'task: 'scope,
        'collector: 'scope,
    {
        let first = self.workers.as_ref().unwrap().take_with_cache(tid, None);
        self.run_jobs(scope, tid, true, first);
    }

    fn run_jobs<'scope, 'env>(
        self: &Arc<Self>,
        scope: &'scope thread::Scope<'scope, 'env>,
        tid: usize,
        resident: bool,
        mut next: Option<WorkerJob<'ir, 'task, B>>,
    ) where
        'ir: 'scope,
        'task: 'scope,
        'collector: 'scope,
    {
        let queue = self.workers.as_ref().unwrap();
        while let Some(job) = next.take() {
            match job {
                WorkerJob::Task(task) => {
                    let result = catch_unwind(AssertUnwindSafe(|| Arc::clone(self).execute_task(scope, tid, task)));
                    let failed = queue.record_panic(result);
                    if resident {
                        queue.advertise(tid, None);
                    }
                    let memory = crate::smt::SolverOptions::current().memory;
                    let pressure = memory.budget_mb != 0 && memory.under_pressure(memory_reclaim::estimated_bytes());
                    if pressure {
                        queue.wake_idle_caches();
                    }
                    let reuse = !resident && !failed && !pressure;
                    next = self.finish_job(scope, true, reuse);
                }
                WorkerJob::Arm(arm) => {
                    let options = arm.work.job.options;
                    let memory = options.0.memory;
                    // 保留未开工的工作，原生上下文创建失败时也能撤销登记。
                    next = Some(WorkerJob::Arm(arm));
                    let result = catch_unwind(AssertUnwindSafe(|| {
                        let ctx = arm_context(options);
                        let mut replay = ArmReplay::new(&ctx);
                        let mut leased_jobs = 0;
                        loop {
                            let Some(WorkerJob::Arm(arm)) = next.take() else { unreachable!() };
                            let finish = FinishGuard { cell: Arc::clone(&arm.work.cell) };
                            let failure = arm.work.failure.clone();
                            let task = arm.work.job.task;
                            let checkpoint = arm.work.job.entry.checkpoint().clone();
                            let sink = MultiForkSink {
                                runtime: Arc::clone(self),
                                arms: Some(arm.queue),
                                state: arm.state,
                                stop: arm.stop,
                                scope,
                            };
                            let result = catch_unwind(AssertUnwindSafe(|| {
                                execute_job(
                                    arm.work,
                                    &mut replay,
                                    tid,
                                    sink.arm_scheduler(),
                                    arm.state,
                                    arm.stop,
                                    self.shared_state,
                                );
                            }));
                            let failed = queue.record_panic(result);
                            if failed {
                                finish.cell.cancel(failure);
                                sink.arms.as_ref().unwrap().wake();
                            }
                            #[cfg(test)]
                            let failed = queue.record_panic(catch_unwind(AssertUnwindSafe(|| {
                                region_arm::observe(arm.state, "before_worker_finished").expect("收尾观察点不可失败");
                            }))) || failed;
                            leased_jobs += 1;
                            let bytes = memory_reclaim::estimated_bytes();
                            let pressure = memory.under_pressure(bytes);
                            let recycle = memory.recycle_worker(bytes, leased_jobs);
                            if pressure {
                                queue.wake_idle_caches();
                            }
                            if resident {
                                queue.advertise(tid, (!failed && !recycle).then_some((task, checkpoint)));
                            }
                            let reuse = !resident && !failed && !pressure && !recycle;
                            // 先发布父线程的恢复请求，归还名额时才能优先唤醒它。
                            drop(finish);
                            next = self.finish_job(scope, false, reuse);
                            #[cfg(test)]
                            region_arm::observe(arm.state, "worker_slot_released").expect("名额归还观察点不可失败");
                            if resident && !failed && !recycle {
                                next = queue.take_with_cache(tid, Some(memory));
                            }
                            if !matches!(&next, Some(WorkerJob::Arm(arm)) if arm.work.job.options == options) {
                                break;
                            }
                        }
                    }));
                    if queue.record_panic(result) {
                        match next.take() {
                            Some(WorkerJob::Arm(arm)) => {
                                WorkerQueue::cancel_failed_starts(vec![arm]);
                                if resident {
                                    queue.advertise(tid, None);
                                }
                                self.release_thread(scope);
                            }
                            Some(WorkerJob::Task(_)) => {
                                if resident {
                                    queue.advertise(tid, None);
                                }
                                self.finish_job(scope, true, false);
                            }
                            None => (),
                        }
                    }
                }
            }
            if resident && next.is_none() {
                next = queue.take_with_cache(tid, None);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn region_arm_worker_queue_prefers_the_longest_cached_prefix() {
        let queue = WorkerQueue::new(1);
        let state = TaskState::new();
        let arms = Arc::new(region_arm::ArmQueue::new());
        let frame = LocalFrame::<B64>::new(Name::from_u32(25), &[], &Ty::Unit, None, &[Instr::End]);
        let task = TaskId::fresh();
        let info = SourceLoc::unknown();
        let mut trace = Trace::new();
        let shallow = trace.checkpoint(0);
        let deep = trace.checkpoint(0);

        for (pc, checkpoint) in [(0, deep.clone()), (1, shallow), (2, deep.clone())] {
            queue.push(WorkerJob::Arm(WorkerArm {
                work: region_arm::QueuedArm {
                    job: region_arm::ArmJob {
                        slice: None,
                        entry: checkpoint.into(),
                        options: (Default::default(), false),
                        base: frame.clone(),
                        pc,
                        guard: smtlib::Exp::Bool(true),
                        task,
                        fraction: Fraction::one(),
                        timeout: PathTimeout::unlimited(),
                        info,
                    },
                    cell: Arc::new(region_arm::ArmCell::new()),
                    failure: ExecError::Type("测试区域臂".into(), info),
                    parent_attempt: None,
                },
                state: &state,
                stop: None,
                queue: Arc::clone(&arms),
            }));
        }
        let take_pc = |cached| match queue.take(0, cached).unwrap() {
            WorkerJob::Arm(arm) => arm.work.job.pc,
            WorkerJob::Task(_) => unreachable!(),
        };
        assert_eq!(take_pc(false), 0);
        queue.advertise(0, Some((task, deep)));
        assert_eq!([take_pc(true), take_pc(false)], [2, 1]);
        queue.close();
    }
}
