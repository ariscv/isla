//! 每个生产者在一个托管上下文内独占这些槽。不同用途的基础断言不能混用。
use super::{mutator::PathKey, thread_cpu_time};
use isla_lib::error::ExecError;
use std::time::{Duration, Instant};

struct Entry<T> {
    key: (String, u64),
    restore_time: Duration,
    hits: u32,
    value: T,
}

impl<T> Entry<T> {
    fn retention_score(&self) -> u128 {
        self.restore_time.as_nanos().saturating_mul(u128::from(self.hits) + 1)
    }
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
    /// 保留综合权重 `restore_time * (1 + hits)` 最高的 8 条路径（恢复耗时按线程 CPU 时间计量，
    /// 满槽未命中插入前全表 `hits >>= 1` 老化），避免慢路径永久钉死缓存饿死高频前向候选。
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
            let mut entry = self.entries.remove(i);
            entry.hits = entry.hits.saturating_add(1);
            entry
        } else {
            let start_cpu = self.scan.then(thread_cpu_time).flatten();
            let start_wall = (self.scan && start_cpu.is_none()).then(Instant::now);
            let value = build()?;
            let restore_time = match (start_cpu, start_wall) {
                (Some(start), _) => thread_cpu_time().map_or(Duration::ZERO, |end| end.saturating_sub(start)),
                (None, Some(start)) => start.elapsed(),
                (None, None) => Duration::ZERO,
            };
            Entry { key: (key.0.to_owned(), key.1), restore_time, hits: 0, value }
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
                for existing in &mut self.entries {
                    existing.hits >>= 1;
                }
                let (index, lowest) = self.entries.iter().enumerate().min_by_key(|(_, e)| e.retention_score()).unwrap();
                if entry.retention_score() <= lowest.retention_score() {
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
    fn 全池扫描八槽容量与频次老化淘汰顺序精确验证() {
        let mut cache = SolverCache::for_scan();
        assert_eq!(cache.capacity, 8);
        let entry = |signature, cost| Entry {
            key: ("类".into(), signature),
            restore_time: Duration::from_millis(cost),
            hits: 0,
            value: (),
        };
        let keys = |cache: &SolverCache<()>| {
            let mut keys = cache.entries.iter().map(|e| e.key.1).collect::<Vec<_>>();
            keys.sort_unstable();
            keys
        };
        // 填满 8 槽：签名 1..=8 耗时分别为 80, 70, 60, 50, 40, 30, 20, 10 ms。
        for (signature, cost) in [(1, 80), (2, 70), (3, 60), (4, 50), (5, 40), (6, 30), (7, 20), (8, 10)] {
            cache.insert(entry(signature, cost));
        }
        assert_eq!(keys(&cache), [1, 2, 3, 4, 5, 6, 7, 8]);

        // 低于最低权重（10ms）的新项被拒收；高于 10ms 的 15ms 新项淘汰签名 8。
        cache.insert(entry(9, 5));
        assert_eq!(keys(&cache), [1, 2, 3, 4, 5, 6, 7, 8]);
        cache.insert(entry(10, 15));
        assert_eq!(keys(&cache), [1, 2, 3, 4, 5, 6, 7, 10]);

        // 签名 7（20ms）高频命中 4 次（hits=4）。
        for _ in 0..4 {
            cache.with(("类", 7), || unreachable!("已驻留不应重建"), |_| Ok(()), |_| true).unwrap();
        }
        assert_eq!(cache.entries.iter().find(|e| e.key.1 == 7).unwrap().hits, 4);

        // 满槽插入 25ms 新项 11：全表 hits >>= 1 后签名 7 变为 hits=2（权重 20*3=60ms），
        // 最低项为签名 10（15*1=15ms），故淘汰 10、保留高频 7。
        cache.insert(entry(11, 25));
        assert_eq!(keys(&cache), [1, 2, 3, 4, 5, 6, 7, 11]);
        assert_eq!(cache.entries.iter().find(|e| e.key.1 == 7).unwrap().hits, 2);

        // 继续插入 35ms 新项 12：hits >>= 1 后签名 7 变为 hits=1（权重 20*2=40ms），
        // 最低项为签名 11（25ms），淘汰 11、保留 7。
        cache.insert(entry(12, 35));
        assert_eq!(keys(&cache), [1, 2, 3, 4, 5, 6, 7, 12]);
        assert_eq!(cache.entries.iter().find(|e| e.key.1 == 7).unwrap().hits, 1);

        // 再插入 45ms 新项 13：hits >>= 1 后签名 7 老化至 hits=0（权重 20*1=20ms），
        // 成为全场最低项而被精确淘汰。
        cache.insert(entry(13, 45));
        assert_eq!(keys(&cache), [1, 2, 3, 4, 5, 6, 12, 13]);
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
