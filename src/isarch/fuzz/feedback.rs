//! 由消费线程统一提交各反馈通道。每个通道单独保存自己的输入与统计。
use super::corpus::ClassIdentity;
use crate::isarch::isa::FeedbackExtractor;
use isla_lib::executor::samples::Sample;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FeedbackSelection {
    #[default]
    All,
    None,
    Only(BTreeSet<String>),
}

const CHANNELS: [&str; 3] = ["model_semantic", "verilator_cov", "dut_native_perf"];

impl FromStr for FeedbackSelection {
    type Err = String;

    fn from_str(selection: &str) -> Result<Self, Self::Err> {
        match selection {
            "all" => Ok(Self::All),
            "none" => Ok(Self::None),
            subset => {
                let mut names = BTreeSet::new();
                for name in subset.split(',').map(str::trim) {
                    if !CHANNELS.contains(&name) || !names.insert(name.to_owned()) {
                        return Err(format!("--fuzz-feedback 包含未知或重复的反馈通道：{name}"));
                    }
                }
                Ok(Self::Only(names))
            }
        }
    }
}

impl FeedbackSelection {
    pub fn enabled(&self, name: &str) -> bool {
        match self {
            Self::All => true,
            Self::None => false,
            Self::Only(names) => names.contains(name),
        }
    }

    pub(super) fn supported(&self, supported: &[&str]) -> Self {
        let names: BTreeSet<_> =
            supported.iter().filter(|name| self.enabled(name)).map(|name| (*name).to_owned()).collect();
        if names.is_empty() {
            Self::None
        } else {
            Self::Only(names)
        }
    }
}

pub trait FeedbackSource {
    type Input;
    fn record(&mut self, input: &Self::Input) -> usize;
    fn snapshot(&self) -> Value;
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Feature {
    pub identity: ClassIdentity,
    pub buckets: BTreeSet<String>,
    pub potential: usize,
}

impl Feature {
    #[cfg(test)]
    pub fn example(guards: &str, bucket: &str) -> Self {
        Self {
            identity: ClassIdentity {
                scenario_config_id: "场景".into(),
                clause_id: String::new(),
                path_signature: 1,
                guard_vector: guards.into(),
            },
            buckets: [bucket.into()].into_iter().filter(|bucket: &String| !bucket.is_empty()).collect(),
            potential: 9,
        }
    }
}

pub fn extract(sample: &Sample, identity: &ClassIdentity, isa: &dyn FeedbackExtractor) -> Feature {
    let coverage = isa.extract_coverage(sample);
    assert!(coverage.potential > 0 && !coverage.buckets.is_empty(), "认证样本缺少语义覆盖域");
    Feature { identity: identity.clone(), buckets: coverage.buckets, potential: coverage.potential }
}

#[derive(Default)]
struct ClassCoverage {
    buckets: BTreeSet<String>,
    potential: usize,
    last_new_round: usize,
}

#[derive(Default)]
pub struct ModelCoverage {
    classes: BTreeMap<ClassIdentity, ClassCoverage>,
    pub(super) round: usize,
}

impl ModelCoverage {
    pub fn is_novel(&self, feature: &Feature) -> bool {
        !feature.buckets.is_empty()
            && self.classes.get(&feature.identity).is_none_or(|state| !feature.buckets.is_subset(&state.buckets))
    }

    pub(super) fn score(&self, identity: &ClassIdentity, known: bool, unknown: bool) -> f64 {
        let Some(state) = self.classes.get(identity) else { return 1.0 };
        assert!(state.potential > 0, "参与调度的守卫类缺少语义覆盖域");
        let remaining = state.potential.saturating_sub(state.buckets.len());
        let coverage = 1.0 + 4.0 * remaining as f64 / state.potential as f64;
        if known && !unknown && self.round >= state.last_new_round + 2 {
            coverage / 8.0
        } else {
            coverage
        }
    }

    pub(super) fn full(&self, classes: &[ClassIdentity]) -> bool {
        classes.iter().all(|identity| {
            self.classes
                .get(identity)
                .is_some_and(|class| class.potential != 0 && class.buckets.len() >= class.potential)
        })
    }
}

impl FeedbackSource for ModelCoverage {
    type Input = Feature;

    fn record(&mut self, feature: &Feature) -> usize {
        let state = self.classes.entry(feature.identity.clone()).or_default();
        let added = feature.buckets.difference(&state.buckets).count();
        if added != 0 {
            state.last_new_round = self.round;
            state.buckets.extend(feature.buckets.iter().cloned());
        }
        state.potential = state.potential.max(feature.potential);
        added
    }

    fn snapshot(&self) -> Value {
        json!({
            "rounds": self.round,
            "class_value_buckets":self.classes.values().map(|state| state.buckets.len()).sum::<usize>(),
            "classes":self.classes.iter().map(|(key,state)|json!({"identity":key,"buckets":state.buckets,
                "potential":state.potential,"last_new_round":state.last_new_round})).collect::<Vec<_>>(),
        })
    }
}

#[derive(Default)]
pub struct PointCoverage {
    pub hits: BTreeMap<String, u64>,
}

impl FeedbackSource for PointCoverage {
    type Input = BTreeMap<String, u64>;

    fn record(&mut self, points: &Self::Input) -> usize {
        let mut added = 0;
        for (point, hits) in points.iter().filter(|(_, hits)| **hits != 0) {
            let total = self.hits.entry(point.clone()).or_default();
            added += usize::from(*total == 0);
            *total = total.saturating_add(*hits);
        }
        added
    }

    fn snapshot(&self) -> Value {
        json!({"hits":self.hits})
    }
}

#[derive(Default)]
pub struct PerfMetrics {
    counters: BTreeMap<String, u64>,
}

impl FeedbackSource for PerfMetrics {
    type Input = BTreeMap<String, u64>;

    fn record(&mut self, counters: &Self::Input) -> usize {
        for (name, value) in counters {
            let total = self.counters.entry(name.clone()).or_default();
            *total = total.saturating_add(*value);
        }
        0
    }

    fn snapshot(&self) -> Value {
        json!({"counters":self.counters})
    }
}

pub struct FeedbackState {
    pub model: Option<ModelCoverage>,
    pub verilator: Option<PointCoverage>,
    pub dut_perf: Option<PerfMetrics>,
}

impl FeedbackState {
    pub fn new(selection: &FeedbackSelection) -> Self {
        Self {
            model: selection.enabled("model_semantic").then(ModelCoverage::default),
            verilator: selection.enabled("verilator_cov").then(PointCoverage::default),
            dut_perf: selection.enabled("dut_native_perf").then(PerfMetrics::default),
        }
    }

    pub fn record(
        &mut self,
        model: Option<&Feature>,
        points: Option<&BTreeMap<String, u64>>,
        perf: Option<&BTreeMap<String, u64>>,
    ) -> usize {
        fn record<F: FeedbackSource>(slot: &mut Option<F>, input: Option<&F::Input>) -> usize {
            slot.as_mut().zip(input).map_or(0, |(source, input)| source.record(input))
        }
        record(&mut self.model, model) + record(&mut self.verilator, points) + record(&mut self.dut_perf, perf)
    }

    pub fn snapshot(&self) -> Value {
        fn snapshot<F: FeedbackSource>(channel: &Option<F>) -> Option<Value> {
            channel.as_ref().map(FeedbackSource::snapshot)
        }
        Value::Object(
            [
                ("model_semantic", snapshot(&self.model)),
                ("verilator_cov", snapshot(&self.verilator)),
                ("dut_native_perf", snapshot(&self.dut_perf)),
            ]
            .into_iter()
            .filter_map(|(name, value)| Some((name.into(), value?)))
            .collect(),
        )
    }
}

#[cfg(test)]
#[path = "feedback/tests.rs"]
pub(super) mod tests;
