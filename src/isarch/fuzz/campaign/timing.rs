//! 热路径只累加线程本地时长和次数。所有线程退出后再计算均值、生成 JSON。
use serde_json::{json, Value};
use std::time::Duration;

#[derive(Clone, Copy, Default)]
pub(super) struct Stage {
    pub(super) count: usize,
    pub(super) total: Duration,
}

impl Stage {
    pub(super) fn record(&mut self, elapsed: Duration) {
        self.count += 1;
        self.total += elapsed;
    }
    pub(super) fn merge(&mut self, other: Self) {
        self.count += other.count;
        self.total += other.total;
    }
    pub(super) fn snapshot(&self) -> Value {
        let total_ns = self.total.as_nanos();
        let mean_ns = if self.count == 0 { 0.0 } else { total_ns as f64 / self.count as f64 };
        json!({"count":self.count,"total_ns":total_ns,"mean_ns":mean_ns})
    }
}

#[derive(Default)]
pub(super) struct Stages {
    pub(super) initial_corpus_solve: Stage,
    pub(super) mutate: Stage,
    pub(super) certify: Stage,
    pub(super) execute_test: Stage,
    pub(super) update_corpus: Stage,
}

impl Stages {
    pub(super) fn snapshot(&self) -> Value {
        json!({"initial_corpus_solve":self.initial_corpus_solve.snapshot(),"mutate":self.mutate.snapshot(),
        "certify":self.certify.snapshot(),"execute_test":self.execute_test.snapshot(),"update_corpus":self.update_corpus.snapshot()})
    }
}
