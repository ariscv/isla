//! 生产者的变异工作项。
use isla_lib::executor::samples::Sample;
use rand_chacha::ChaCha8Rng;
use serde_json::Value;

pub(super) struct Job {
    pub parent: Sample,
    pub record: Value,
    pub rng: ChaCha8Rng,
}
