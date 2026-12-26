//! 生产者的变异工作项。
use isla_lib::executor::samples::Sample;
use rand_chacha::ChaCha8Rng;
use serde_json::Value;
use std::sync::Arc;

pub(super) struct Job {
    pub parent: Arc<Sample>,
    pub record: Value,
    pub rng: ChaCha8Rng,
}
