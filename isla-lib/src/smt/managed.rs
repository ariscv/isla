//! 线程内按任务轮换上下文。回调只能带出与本次求解生命周期无关的结果。
use super::{memory_reclaim, Checkpoint, Config, Context, Solver};
use crate::bitvector::BV;
use crate::executor::program_control;
use std::cell::Cell;
use std::rc::Rc;

/// 回调结束时，所有借用本轮上下文的对象均已释放。
pub enum ScopeAction<R> {
    Done(R),
    Recycle,
}

pub struct ScopeBudget<'ctx> {
    context: &'ctx Context,
    jobs: &'ctx mut usize,
}

impl ScopeBudget<'_> {
    /// 在热求解器仍存活时记入一项任务。返回真时应结束本轮并请求轮换。
    #[must_use]
    pub fn record_job(&mut self) -> bool {
        *self.jobs += 1;
        self.should_recycle()
    }

    /// 仅采样，不消耗任务配额。本轮峰值不会因释放部分求解器而下降。
    #[must_use]
    pub fn should_recycle(&mut self) -> bool {
        let sample = memory_reclaim::MemorySample::current();
        let peak = self.context.peak_bytes.as_ref().unwrap();
        peak.set(peak.get().max(sample.estimated_bytes()));
        let memory = self.context.config.solver_options.memory;
        memory.under_pressure(peak.get())
            || memory.under_pressure_sample(&sample)
            || *self.jobs >= memory.cache_jobs.max(1)
    }
}

pub struct ManagedContext {
    config: Rc<Config>,
    context: Option<Context>,
    jobs: usize,
}

impl ManagedContext {
    pub fn new(config: Config) -> Self {
        Self { config: Rc::new(config), context: None, jobs: 0 }
    }

    fn fresh(config: &Rc<Config>) -> Context {
        let mut context = Context::from_config(Rc::clone(config));
        context.peak_bytes = Some(Cell::new(0));
        context
    }

    /// 每轮在独立的词法作用域内复用求解器。轮换、正常返回或异常展开时均释放上下文。
    /// 若开始或轮换前已收到停止请求，直接返回 None，不再进入回调。
    pub fn run_scopes<R>(
        &mut self,
        mut run: impl for<'ctx> FnMut(&'ctx Context, &mut ScopeBudget<'_>) -> ScopeAction<R>,
    ) -> Option<R> {
        // 接管单次任务留下的上下文和已用配额，异常展开时也不会留在管理器中。
        let mut cached = self.context.take();
        let mut jobs = std::mem::take(&mut self.jobs);
        while program_control::reason().is_none() && !program_control::stopping() {
            let context = cached.take().unwrap_or_else(|| Self::fresh(&self.config));
            let mut budget = ScopeBudget { context: &context, jobs: &mut jobs };
            match run(&context, &mut budget) {
                ScopeAction::Done(result) => return Some(result),
                ScopeAction::Recycle => jobs = 0,
            }
        }
        None
    }

    pub fn with_context<R>(&mut self, run: impl for<'ctx> FnOnce(&'ctx Context) -> R) -> R {
        // 先建立任务守卫，回调的求解器和模型均先于守卫析构。
        struct Job<'a>(&'a mut ManagedContext);
        impl Drop for Job<'_> {
            fn drop(&mut self) {
                let managed = &mut self.0;
                let context = managed.context.as_ref().unwrap();
                let mut budget = ScopeBudget { context, jobs: &mut managed.jobs };
                if budget.record_job()
                    || std::thread::panicking()
                    || program_control::reason().is_some()
                    || program_control::stopping()
                {
                    managed.context = None;
                    managed.jobs = 0;
                }
            }
        }
        self.context.get_or_insert_with(|| Self::fresh(&self.config));
        let job = Job(self);
        run(job.0.context.as_ref().unwrap())
    }

    pub fn with_solver<B: BV, R>(
        &mut self,
        point: &Checkpoint<B>,
        run: impl for<'ctx> FnOnce(&mut Solver<'ctx, B>) -> R,
    ) -> R {
        self.with_context(|context| run(&mut Solver::from_checkpoint(context, point.clone())))
    }

    /// 单次冷路径任务独占上下文。回调可以自行从检查点构造持有求解器的变异器。
    pub fn with_ephemeral_context<R>(&self, run: impl for<'ctx> FnOnce(&'ctx Context) -> R) -> R {
        run(&Self::fresh(&self.config))
    }

    pub fn with_isolated_solver<B: BV, R>(
        &self,
        point: &Checkpoint<B>,
        run: impl for<'ctx> FnOnce(&mut Solver<'ctx, B>) -> R,
    ) -> R {
        self.with_ephemeral_context(|context| run(&mut Solver::from_checkpoint(context, point.clone())))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::smt::{configure_tastic, memory_reclaim::TEST_ESTIMATED_BYTES, Tactic, TEST_CONTEXT_LIFETIMES};

    fn session(jobs: usize) -> ManagedContext {
        configure_tastic(Tactic::Qfaufbv);
        TEST_CONTEXT_LIFETIMES.set((0, 0));
        TEST_ESTIMATED_BYTES.set(Some(0));
        let mut config = Config::new();
        config.solver_options.memory.budget_mb = 256;
        config.solver_options.memory.cache_jobs = jobs;
        ManagedContext::new(config)
    }

    #[test]
    fn 托管软超时只跳过本次查询且可轮换继续求解() {
        use crate::error::SmtError;
        use crate::smt::{with_interruptible_query, z3_timeout};
        use crate::source_loc::SourceLoc;
        let mut managed = session(1);
        let mut rounds = 0;
        let result = managed.run_scopes(|ctx, budget| {
            rounds += 1;
            if rounds == 1 {
                let skipped = with_interruptible_query(std::time::Duration::ZERO, || {
                    assert!(!z3_timeout::partition_active());
                    let value = z3_timeout::program_call(ctx.z3_ctx, || 7)
                        .ok_or(crate::error::ExecError::Smt(SmtError::ProgramStopped))?;
                    Ok(Some(value))
                })
                .unwrap();
                assert_eq!(skipped, None);
                assert!(!program_control::stopping());
                assert_eq!(program_control::reason(), None);
                assert!(budget.record_job());
                return ScopeAction::Recycle;
            }
            assert!(!z3_timeout::soft_deadline_expired());
            let mut solver = Solver::<B64>::new(ctx);
            ScopeAction::Done(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap())
        });
        assert_eq!(result, Some(true));
        assert_eq!(rounds, 2);
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (2, 2));
    }

    #[test]
    fn run_scopes_每轮独立计数且零上限每次轮换() {
        for (limit, expected) in [(2, vec![2, 2, 1]), (0, vec![1, 1, 1, 1, 1])] {
            let mut managed = session(limit);
            let mut batches = Vec::new();
            let mut jobs = 0;
            let result = managed.run_scopes(|ctx, budget| {
                assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (batches.len() + 1, batches.len()));
                let solver = Solver::<B64>::new(ctx);
                let start = jobs;
                loop {
                    assert!(!budget.should_recycle());
                    jobs += 1;
                    let rotate = budget.record_job();
                    if rotate || jobs == 5 {
                        batches.push(jobs - start);
                        drop(solver);
                        return if jobs == 5 { ScopeAction::Done(jobs) } else { ScopeAction::Recycle };
                    }
                }
            });
            assert_eq!(result, Some(5));
            assert_eq!(batches, expected);
            assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (expected.len(), expected.len()));
        }
    }

    #[test]
    fn run_scopes_热求解器水位达到预算后保留峰值() {
        let mut managed = session(10);
        let limit = 256 * 1024 * 1024;
        let mut round = 0;
        let result = managed.run_scopes(|ctx, budget| {
            round += 1;
            assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (round, round - 1));
            assert!(!budget.should_recycle());
            if round == 3 {
                return ScopeAction::Done(17);
            }
            let solver = Solver::<B64>::new(ctx);
            TEST_ESTIMATED_BYTES.set(Some(limit - 1));
            assert!(!budget.record_job());
            TEST_ESTIMATED_BYTES.set(Some(limit));
            assert!(if round == 1 { budget.record_job() } else { budget.should_recycle() });
            TEST_ESTIMATED_BYTES.set(Some(0));
            assert!(budget.should_recycle());
            drop(solver);
            ScopeAction::Recycle
        });
        assert_eq!(result, Some(17));
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (3, 3));
    }

    #[test]
    fn run_scopes_异常展开后可再次使用() {
        let mut managed = session(10);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            managed.run_scopes::<()>(|ctx, budget| {
                let solver = Solver::<B64>::new(ctx);
                assert!(!budget.record_job());
                assert!(std::ptr::eq(ctx, solver.context()));
                panic!("批处理异常");
            })
        }));
        assert!(result.is_err());
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (1, 1));
        assert_eq!(managed.run_scopes(|_, _| ScopeAction::Done(23)), Some(23));
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (2, 2));
    }

    #[test]
    fn 按任务数轮换() {
        for (limit, count, before, after) in [(2, 5, (3, 2), (3, 3)), (0, 3, (3, 3), (3, 3))] {
            let mut managed = session(limit);
            assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (0, 0));
            for i in 0..count {
                assert_eq!(managed.with_solver(&Checkpoint::<B64>::new(), |_| i), i);
            }
            assert_eq!(TEST_CONTEXT_LIFETIMES.get(), before);
            drop(managed);
            assert_eq!(TEST_CONTEXT_LIFETIMES.get(), after);
        }
    }

    #[test]
    fn with_context_软停止后立即释放缓存的上下文() {
        if !crate::run_in_test_process(concat!(module_path!(), "::with_context_软停止后立即释放缓存的上下文"))
        {
            return;
        }
        let mut managed = session(10);
        managed.with_context(|_| ());
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (1, 0));
        let checks = program_control::CheckScope::enter(true);
        let stop = program_control::SoftStopGuard::new();
        managed.with_context(|_| {
            program_control::request_soft_stop();
            assert_eq!(program_control::reason(), None);
            assert!(program_control::soft_stop_active());
        });
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (1, 1));
        assert_eq!(managed.jobs, 0);
        drop(stop);
        drop(checks);
        managed.with_context(|_| ());
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (2, 1));
        drop(managed);
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (2, 2));
    }

    #[test]
    fn 求解器释放前采样并按预算轮换() {
        let mut managed = session(10);
        let point = Checkpoint::<B64>::new();
        let limit = 256 * 1024 * 1024;
        managed.with_solver(&point, |_| TEST_ESTIMATED_BYTES.set(Some(limit - 1)));
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (1, 0));
        managed.with_context(|context| {
            let solver = Solver::from_checkpoint(context, point.clone());
            TEST_ESTIMATED_BYTES.set(Some(limit));
            drop(solver);
            TEST_ESTIMATED_BYTES.set(Some(0));
        });
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (1, 1));
        managed.with_solver(&point, |_| TEST_ESTIMATED_BYTES.set(Some(limit)));
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (2, 2));
    }

    #[test]
    fn 隔离提前返回及异常展开均释放() {
        let mut managed = session(2);
        let point = Checkpoint::<B64>::new();
        managed.with_context(|_| ());
        assert_eq!(managed.with_isolated_solver(&point, |_| Err::<(), _>(17)), Err(17));
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (2, 1));
        assert_eq!(managed.with_solver(&point, |_| Err::<(), _>(23)), Err(23));
        assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (2, 2));
        for isolated in [false, true] {
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                if isolated {
                    managed.with_isolated_solver(&point, |_| panic!("隔离任务异常"));
                } else {
                    managed.with_solver(&point, |_| panic!("复用任务异常"));
                }
            }));
            assert!(result.is_err());
            let expected = if isolated { 4 } else { 3 };
            assert_eq!(TEST_CONTEXT_LIFETIMES.get(), (expected, expected));
        }
    }

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn 默认堆归还阈值与间隔() {
        use std::time::{Duration, Instant};
        let last = std::sync::Mutex::new(None);
        let now = Instant::now();
        let trim = |mb: u64, seconds| {
            memory_reclaim::trim_if_due(
                &last,
                now + Duration::from_secs(seconds),
                mb * 1024u64 * 1024,
                Default::default(),
                "managed::默认堆归还阈值与间隔",
            )
        };
        assert!(!trim(8191, 0));
        assert!(trim(8192, 0));
        assert!(!trim(8192, 59));
        assert!(trim(8192, 60));
    }

    #[test]
    fn 各求解入口继承内存预算() {
        configure_tastic(Tactic::Qfaufbv);
        let mut options = crate::smt::SolverOptions::default();
        options.memory.budget_mb = 256;
        options.no_smt = true;
        crate::smt::test_queries::with_solver_options(options, || {
            assert_eq!(Config::new().solver_options.memory.budget_mb, 256);
            let witness = Config::for_sample(true);
            assert_eq!(witness.solver_options.memory.budget_mb, 256);
            assert!(!witness.solver_options.no_smt);
            for randomized in [false, true] {
                let representative = Config::for_sample(randomized);
                assert_eq!(representative.solver_options.memory.budget_mb, 256);
                assert_eq!(representative.solver_options.no_smt, !randomized);
            }
            let mut managed = ManagedContext::new(Config::for_model());
            managed.with_context(|ctx| assert_eq!(ctx.config.solver_options.memory.budget_mb, 256));
            managed.with_isolated_solver(&Checkpoint::<B64>::new(), |solver| {
                assert_eq!(solver.context().config.solver_options.memory.budget_mb, 256);
            });
        });
    }
}
