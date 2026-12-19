//! 线程内按任务轮换上下文。回调只能带出与本次求解生命周期无关的结果。
use super::{memory_reclaim, Checkpoint, Config, Context, Solver};
use crate::bitvector::BV;
use std::cell::Cell;
use std::rc::Rc;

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

    pub fn with_context<R>(&mut self, run: impl for<'ctx> FnOnce(&'ctx Context) -> R) -> R {
        // 先建立任务守卫，回调的求解器和模型均先于守卫析构。
        struct Job<'a>(&'a mut ManagedContext);
        impl Drop for Job<'_> {
            fn drop(&mut self) {
                let managed = &mut self.0;
                let context = managed.context.as_ref().unwrap();
                let peak = context.peak_bytes.as_ref().unwrap();
                peak.set(peak.get().max(memory_reclaim::estimated_bytes()));
                managed.jobs += 1;
                let memory = managed.config.solver_options.memory;
                if memory.under_pressure(peak.get())
                    || managed.jobs >= memory.cache_jobs.max(1)
                    || std::thread::panicking()
                    || crate::executor::program_control::reason().is_some()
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

    pub fn with_isolated_solver<B: BV, R>(
        &self,
        point: &Checkpoint<B>,
        run: impl for<'ctx> FnOnce(&mut Solver<'ctx, B>) -> R,
    ) -> R {
        let context = Self::fresh(&self.config);
        let mut solver = Solver::from_checkpoint(&context, point.clone());
        run(&mut solver)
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
