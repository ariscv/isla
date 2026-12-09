//! 各根任务独立收集结果，并在覆盖全部分叉时发布衍生任务。
use super::*;
use crossbeam::deque::{Injector, Steal, Stealer};
use std::sync::mpsc::{self, Sender};

#[cfg(test)]
thread_local! {
    pub(super) static TEST_WORKER_EVENTS: std::cell::Cell<Option<Sender<TestWorkerEvent>>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
#[derive(Debug, PartialEq, Eq)]
pub(super) enum TestWorkerEvent {
    Idle(usize),
    Woken(usize),
}

enum Progress {
    Finished { task_id: TaskId, frac: Fraction, controlled: bool },
    Idle { tid: usize },
    WorkAvailable,
    Stopped,
    Failed(Box<dyn std::any::Any + Send>),
}

struct PerTaskForkSink<'a, 'ir, 'task, B: BV> {
    queue: &'a Worker<Task<'ir, 'task, B>>,
    progress: &'a Sender<Progress>,
}

impl<'ir, 'task, B: BV> ForkSink<'ir, 'task, B> for PerTaskForkSink<'_, 'ir, 'task, B> {
    fn submit(&self, task: Task<'ir, 'task, B>) {
        self.queue.push(task);
        // 管理端收尾时可能已经关闭进度通道。
        let _ = self.progress.send(Progress::WorkAvailable);
    }
}

pub(super) fn find_task<T>(local: &Worker<T>, global: &Injector<T>, stealers: &RwLock<Vec<Stealer<T>>>) -> Option<T> {
    let stealers = stealers.read().unwrap();
    local.pop().or_else(|| {
        std::iter::repeat_with(|| {
            let stolen: Steal<T> = stealers.iter().map(|s| s.steal()).collect();
            // 全局任务留在原队列，避免批量转移时空闲线程同时看到两个空队列。
            stolen.or_else(|| global.steal())
        })
        .find(|s| !s.is_retry())
        .and_then(|s| s.success())
    })
}

pub(super) fn do_work<'ir, 'task, B: BV, R>(
    tid: usize,
    timeout: PathTimeout,
    fork_sink: &impl ForkSink<'ir, 'task, B>,
    mut task: Task<'ir, 'task, B>,
    shared_state: &SharedState<'ir, B>,
    collected: &R,
    collector: &Collector<'ir, B, R>,
) -> Fraction {
    if task.discard_on_stop() {
        return task.fraction;
    }
    let memory_task = stats::memory_stats::enabled().then(|| stats::memory_stats::begin_task(task.id.as_usize()));
    let mut cfg = Config::new();
    cfg.validation = task.state.validation;
    let ctx = Context::new(cfg);
    let checks =
        program_control::CheckScope::enter(task.state.stopped_paths.is_some() && task.frame.arm_error.is_none());
    let mut solver = restore_task_solver(&ctx, task.checkpoint, task.fork_cond, task.witness);
    let result = run(
        tid,
        task.id,
        &mut task.fraction,
        timeout,
        task.stop_conditions,
        fork_sink,
        &task.frame,
        task.state,
        shared_state,
        &mut solver,
    );
    collector(tid, task.id, result, shared_state, solver, collected);
    drop(checks);
    drop(memory_task);
    task.fraction
}

type Spawner<'ir, 'task, B, R> = dyn Fn(&R) -> Vec<Task<'ir, 'task, B>>;

pub trait Collection: Default {
    fn link_child(&self, task_id: TaskId);
    fn link_parent(&self, task_id: TaskId);
}

/// 跨线程符号执行，为每个根任务分别收集结果。
///
/// 初始任务和 `spawner` 返回的任务都必须借用调用方持有的 `TaskState`，
/// 且该状态的生命周期必须覆盖本函数的完整执行过程。
pub fn start_multi_per_task<'ir, 'task, B: BV, R>(
    num_threads: usize,
    timeout: Option<u64>,
    tasks: Vec<Task<'ir, 'task, B>>,
    shared_state: &SharedState<'ir, B>,
    collector: &Collector<'ir, B, R>,
    spawner: &Spawner<'ir, 'task, B, R>,
) -> HashMap<TaskId, R, ahash::RandomState>
where
    R: Send + Sync + Collection,
{
    if num_threads == 0 {
        return tasks.into_iter().map(|task| (task.id, R::default())).collect();
    }

    let timeout = PathTimeout::from_seconds(timeout);
    let global = Injector::new();
    let stealers = RwLock::new(Vec::new());
    let mut collected_lock = RwLock::new(HashMap::<_, _, ahash::RandomState>::default());
    for task in tasks {
        collected_lock.get_mut().unwrap().entry(task.id).or_insert_with(|| Arc::new(R::default()));
        global.push(task);
    }
    let mut pending = collected_lock.get_mut().unwrap().len();

    thread::scope(|scope| {
        let (tx, rx) = mpsc::channel();
        let _stop_listener = program_control::StopListener::if_active({
            let tx = tx.clone();
            move || {
                let _ = tx.send(Progress::Stopped);
            }
        });
        let mut poke_txs = Vec::new();

        for tid in 0..num_threads {
            let (poke_tx, poke_rx) = mpsc::channel();
            poke_txs.push(poke_tx);
            let tx = tx.clone();
            let collected_lock = &collected_lock;
            let global = &global;
            let stealers = &stealers;

            scope.spawn(move || {
                let work = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let queue = Worker::new_lifo();
                    stealers.write().unwrap().push(queue.stealer());
                    let fork_sink = PerTaskForkSink { queue: &queue, progress: &tx };
                    loop {
                        while let Some(task) = find_task(&queue, global, stealers) {
                            let task_id = task.id;
                            let controlled = task.state.stopped_paths.is_some();
                            let results = Arc::clone(collected_lock.read().unwrap().get(&task_id).unwrap());
                            let frac =
                                do_work(tid, timeout, &fork_sink, task, shared_state, results.as_ref(), collector);
                            if tx.send(Progress::Finished { task_id, frac, controlled }).is_err() {
                                return;
                            }
                        }
                        if tx.send(Progress::Idle { tid }).is_err() || poke_rx.recv().is_err() {
                            return;
                        }
                    }
                }));
                if let Err(panic) = work {
                    let _ = tx.send(Progress::Failed(panic));
                }
            });
        }

        let mut progress: HashMap<TaskId, Fraction, ahash::RandomState> = HashMap::default();
        let mut is_idle = vec![false; num_threads];
        #[cfg(test)]
        let worker_events = TEST_WORKER_EVENTS.take();
        let wake_idle = |is_idle: &mut [bool]| {
            for (tid, idle) in is_idle.iter_mut().enumerate() {
                if std::mem::take(idle) {
                    // 退出的线程通过独立事件报告异常。
                    let _ = poke_txs[tid].send(());
                    #[cfg(test)]
                    if let Some(events) = &worker_events {
                        events.send(TestWorkerEvent::Woken(tid)).unwrap();
                    }
                }
            }
        };
        while pending != 0 {
            match rx.recv().unwrap() {
                Progress::Finished { task_id, frac, controlled } => {
                    let current = progress.entry(task_id).or_insert(Fraction::zero());
                    *current += frac;
                    if !current.is_one() {
                        continue;
                    }
                    progress.remove(&task_id);
                    pending -= 1;
                    if controlled && program_control::reason().is_some() {
                        continue;
                    }
                    let result = Arc::clone(collected_lock.read().unwrap().get(&task_id).unwrap());
                    let new_tasks = spawner(result.as_ref());
                    if !new_tasks.is_empty() {
                        let mut collected = collected_lock.write().unwrap();
                        for task in new_tasks {
                            result.link_child(task.id);
                            let child_result = R::default();
                            child_result.link_parent(task_id);
                            assert!(collected.insert(task.id, Arc::new(child_result)).is_none());
                            global.push(task);
                            pending += 1;
                        }
                        drop(collected);
                        wake_idle(&mut is_idle);
                    }
                }
                Progress::Idle { tid } => {
                    is_idle[tid] = true;
                    // 入队事件可能先于空闲事件到达。登记空闲后再次查看这些队列。
                    if !global.is_empty() || stealers.read().unwrap().iter().any(|stealer| !stealer.is_empty()) {
                        wake_idle(&mut is_idle);
                    }
                    #[cfg(test)]
                    if let Some(events) = worker_events.as_ref().filter(|_| is_idle[tid]) {
                        events.send(TestWorkerEvent::Idle(tid)).unwrap();
                    }
                }
                Progress::WorkAvailable | Progress::Stopped => wake_idle(&mut is_idle),
                Progress::Failed(panic) => std::panic::resume_unwind(panic),
            }
        }
    });
    collected_lock
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|(id, result)| (id, Arc::into_inner(result).expect("工作线程仍持有收集结果")))
        .collect()
}
