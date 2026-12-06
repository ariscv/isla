//! 区域准入、汇合和组迹发布各扫描点的调用次数、元素数与线程 CPU 耗时。

use crate::timing::{TimeMeasure, Timer};
use serde_json::{json, Value};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

#[derive(Clone, Copy)]
pub(crate) enum Kind {
    WarmCandidateNodes,
    ColdCandidateNodes,
    JoinStateTrials,
    JoinLocalNames,
    GroupTrace,
    GreedyFolds,
    // 已移除的严格模式计数保留为空，供诊断消费者读取。
    PartitionSearch = 7,
    FinalGroups,
}

const NAMES: [&str; 9] = [
    "warm_candidate_nodes",
    "cold_candidate_nodes",
    "join_state_trials",
    "join_local_names",
    "group_trace",
    "greedy_folds",
    "strict_lower_bound",
    "partition_search",
    "final_groups",
];

#[derive(Default)]
struct Scan {
    calls: AtomicU64,
    items: AtomicU64,
    max_items: AtomicU64,
    cpu_ns: AtomicU64,
}

impl Scan {
    fn record(&self, items: usize, cpu_ns: u64) {
        let items = items as u64;
        self.calls.fetch_add(1, Relaxed);
        self.items.fetch_add(items, Relaxed);
        self.max_items.fetch_max(items, Relaxed);
        self.cpu_ns.fetch_add(cpu_ns, Relaxed);
    }
}

#[derive(Default)]
pub(super) struct Scans([Scan; NAMES.len()]);

impl Scans {
    pub(super) fn measure(&self, enabled: bool, kind: Kind) -> Measurement<'_> {
        Measurement {
            active: enabled.then(|| (&self.0[kind as usize], Timer::start(TimeMeasure::ThreadCpuTime))),
            items: 0,
        }
    }

    pub(super) fn record(&self, kind: Kind, items: usize) {
        self.0[kind as usize].record(items, 0);
    }

    pub(super) fn reset(&self) {
        for scan in &self.0 {
            scan.calls.store(0, Relaxed);
            scan.items.store(0, Relaxed);
            scan.max_items.store(0, Relaxed);
            scan.cpu_ns.store(0, Relaxed);
        }
    }

    pub(super) fn json(&self) -> Value {
        NAMES
            .iter()
            .zip(&self.0)
            .map(|(&name, scan)| {
                (
                    name.to_owned(),
                    json!({
                        "calls": scan.calls.load(Relaxed),
                        "items": scan.items.load(Relaxed),
                        "max_items": scan.max_items.load(Relaxed),
                        "cpu_ns": scan.cpu_ns.load(Relaxed),
                    }),
                )
            })
            .collect::<serde_json::Map<_, _>>()
            .into()
    }
}

pub(crate) struct Measurement<'a> {
    active: Option<(&'a Scan, Timer)>,
    pub(crate) items: usize,
}

impl Drop for Measurement<'_> {
    fn drop(&mut self) {
        if let Some((scan, timer)) = self.active {
            scan.record(self.items, timer.elapsed().as_nanos() as u64);
        }
    }
}
