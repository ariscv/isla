//! 闭环接口；候选特征由调用方定义，调度只在整批完成后提交。
use isla_lib::executor::samples::Sample;
use rand_chacha::ChaCha8Rng;
use serde_json::Value;

pub trait Scheduler {
    fn next_batch(&self, limit: usize) -> Vec<usize>;
    fn on_batch_end(&mut self, completed: usize);
}

pub trait Mutator {
    fn mutate(&self, parent: &Sample, record: &Value, rng: &mut ChaCha8Rng) -> Sample;
    fn try_mutate(&self, parent: &Sample, record: &Value, rng: &mut ChaCha8Rng) -> Option<Sample> {
        Some(self.mutate(parent, record, rng))
    }
}

/// submit 接受整批任务，drain 按编号返回全部结果；后续可接异步 worker 队列。
pub trait Executor {
    type Input;
    type Output;
    fn submit(&mut self, batch: Vec<Self::Input>);
    fn drain(&mut self) -> Vec<Self::Output>;
}

pub trait Oracle {
    fn compare(&self, observed: &super::platform::DifftestObservation) -> Option<Value>;
}

pub struct ReplayScheduler {
    position: usize,
    total: usize,
    classes: Option<usize>,
}
impl ReplayScheduler {
    pub fn new(total: usize) -> Self {
        Self { position: 0, total, classes: None }
    }
}
impl ReplayScheduler {
    pub(super) fn round_robin(classes: usize) -> Self {
        Self { position: 0, total: usize::MAX, classes: Some(classes) }
    }

    pub(super) fn advance_round_robin(&mut self, class: usize) {
        let classes = self.classes.expect("需要轮询调度");
        assert!(classes > 0, "轮询调度推进时类数必须大于零");
        self.position = (class + 1) % classes;
    }

    pub(super) fn grow_round_robin(&mut self, total_classes: usize) {
        if let Some(classes) = &mut self.classes {
            assert!(total_classes >= *classes);
            *classes = total_classes;
        }
    }
}

impl Scheduler for ReplayScheduler {
    fn next_batch(&self, limit: usize) -> Vec<usize> {
        assert!(limit > 0, "批量大小必须大于零");
        if let Some(classes) = self.classes {
            if classes == 0 {
                return Vec::new();
            }
            return (0..limit).map(|offset| (self.position + offset) % classes).collect();
        }
        (self.position..self.total.min(self.position.saturating_add(limit))).collect()
    }
    fn on_batch_end(&mut self, completed: usize) {
        if let Some(classes) = self.classes {
            if classes == 0 {
                return;
            }
            self.position = (self.position + completed) % classes;
            return;
        }
        self.position += completed;
        assert!(self.position <= self.total, "调度超出输入范围");
    }
}
