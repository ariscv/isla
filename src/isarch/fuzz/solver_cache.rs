//! 每个生产者在一个托管上下文内独占这些槽。不同用途的基础断言不能混用。
use super::mutator::PathKey;
use isla_lib::error::ExecError;
use std::time::{Duration, Instant};

struct Entry<T> {
    key: (String, u64),
    restore_time: Duration,
    value: T,
}

pub(super) struct SolverCache<T> {
    entries: Vec<Entry<T>>,
    capacity: usize,
    scan: bool,
}

impl<T> SolverCache<T> {
    pub(super) fn new(capacity: usize) -> Self {
        assert!(capacity > 0);
        Self { entries: Vec::with_capacity(capacity), capacity, scan: false }
    }

    /// 竞争认证按固定顺序扫描，普通 LRU 在路径数大于容量时每轮都会全部失效。
    /// 保留恢复耗时最长的路径，计时不含查询，避免把单次求解慢误当作重建慢。
    pub(super) fn for_scan() -> Self {
        Self { scan: true, ..Self::new(8) }
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(super) fn with<R>(
        &mut self,
        key: PathKey<'_>,
        build: impl FnOnce() -> Result<T, ExecError>,
        visit: impl FnOnce(&mut T) -> Result<R, ExecError>,
        can_reuse: impl FnOnce(&R) -> bool,
    ) -> Result<R, ExecError> {
        // 先取出，只有正常完成才放回。构造失败、中断、未决和异常展开都不会留下半成品。
        let mut entry = if let Some(i) = self.entries.iter().position(|e| (e.key.0.as_str(), e.key.1) == key) {
            self.entries.remove(i)
        } else {
            let start = self.scan.then(Instant::now);
            let value = build()?;
            let restore_time = start.map_or(Duration::ZERO, |start| start.elapsed());
            Entry { key: (key.0.to_owned(), key.1), restore_time, value }
        };
        let result = visit(&mut entry.value)?;
        if can_reuse(&result) {
            self.insert(entry);
        }
        Ok(result)
    }

    fn insert(&mut self, entry: Entry<T>) {
        if self.entries.len() == self.capacity {
            if self.scan {
                let (index, shortest) = self.entries.iter().enumerate().min_by_key(|(_, e)| e.restore_time).unwrap();
                if entry.restore_time <= shortest.restore_time {
                    return;
                }
                self.entries.swap_remove(index);
            } else {
                self.entries.remove(0);
            }
        }
        self.entries.push(entry);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::{
        bitvector::b64::B64,
        error::SmtError,
        smt::{
            checkpoint,
            smtlib::{Exp, Ty},
            Config, Context, Model, SmtResult, Solver,
        },
        source_loc::SourceLoc,
    };

    #[test]
    fn 同路径交替约束与冷查询一致且错误后重建() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::for_model());
        let loc = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_const(Ty::Bool, loc);
        let hard = solver.declare_const(Ty::Bool, loc);
        solver.assert(Exp::Var(hard));
        let point = checkpoint(&mut solver);
        let opens = std::cell::Cell::new(0);
        let build = || {
            opens.set(opens.get() + 1);
            Ok(Solver::from_checkpoint(&ctx, point.clone()))
        };
        let mut cache = SolverCache::new(2);
        let key = ("A", 7);
        for bit in [true, false, true] {
            let visit = |s: &mut Solver<B64>| {
                assert_eq!(s.transaction_depth(), 0);
                let tx = s.start_transaction();
                s.assert_eq(Exp::Var(x), Exp::Bool(bit));
                assert_eq!(s.check_sat(loc), SmtResult::Sat);
                let value = Model::new(s).get_var(x)?.unwrap_exp();
                s.rollback_transaction(tx);
                assert_eq!(s.transaction_depth(), 0);
                assert_eq!(s.check_sat_with(&Exp::Not(Box::new(Exp::Var(hard))), loc), SmtResult::Unsat);
                Ok(value)
            };
            let actual = cache.with(key, build, visit, |_| true).unwrap();
            assert_eq!(actual, Exp::Bool(bit));
            assert_eq!(actual, visit(&mut Solver::from_checkpoint(&ctx, point.clone())).unwrap());
        }
        assert_eq!(opens.get(), 1);
        assert_eq!(cache.entries[0].restore_time, Duration::ZERO, "懒生成缓存不计恢复耗时");
        cache.with(("B", 7), build, |_| Ok(()), |_| true).unwrap();
        assert_eq!(opens.get(), 2);
        for (i, error) in [
            ExecError::ProgramStopped,
            ExecError::Unproven(SmtError::DeferredQuery { source_loc: loc, purpose: "interruptible_timeout" }),
            ExecError::Type("测试错误".into(), loc),
        ]
        .into_iter()
        .enumerate()
        {
            let result: Result<(), _> = cache.with(
                key,
                build,
                |s| {
                    s.assert(Exp::Bool(false));
                    Err(error.clone())
                },
                |_| true,
            );
            assert_eq!(result.unwrap_err().to_string(), error.to_string());
            cache
                .with(
                    key,
                    build,
                    |s| {
                        assert_eq!(s.check_sat(loc), SmtResult::Sat);
                        Ok(())
                    },
                    |_| true,
                )
                .unwrap();
            assert_eq!(opens.get(), 3 + i);
        }
        cache.with(("C", 7), build, |_| Ok(()), |_| true).unwrap();
        assert_eq!(cache.entries.len(), 2);
    }

    #[test]
    fn 全池扫描保留恢复最慢的八条路径() {
        let mut cache = SolverCache::for_scan();
        assert_eq!(cache.capacity, 8);
        let entry = |signature, cost| Entry {
            key: ("类".into(), signature),
            restore_time: Duration::from_millis(cost),
            value: (),
        };
        let keys = |cache: &SolverCache<()>| {
            let mut keys = cache.entries.iter().map(|e| e.key.1).collect::<Vec<_>>();
            keys.sort_unstable();
            keys
        };
        for (signature, cost) in [(1, 80), (2, 60), (3, 10), (4, 40), (5, 20), (6, 70), (7, 30), (8, 50)] {
            cache.insert(entry(signature, cost));
        }
        cache.insert(entry(9, 5));
        assert_eq!(keys(&cache), [1, 2, 3, 4, 5, 6, 7, 8]);
        cache.insert(entry(10, 15));
        assert_eq!(keys(&cache), [1, 2, 4, 5, 6, 7, 8, 10]);
    }

    #[test]
    fn 全池扫描异常展开后重建() {
        let mut cache = SolverCache::for_scan();
        let key = ("类", 0);
        cache.with(key, || Ok(0), |_| Ok(()), |_| true).unwrap();
        let unwind = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _: Result<(), _> = cache.with(key, || unreachable!(), |_| panic!("中断查询"), |_| true);
        }));
        assert!(unwind.is_err());
        assert_eq!(cache.with(key, || Ok(42), |v| Ok(*v), |_| true).unwrap(), 42);
    }
}
