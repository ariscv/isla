//! 由消费线程统一提交各反馈通道。每个通道单独保存自己的输入与统计。
use super::{
    corpus::ClassIdentity,
    data_diversity::{DataDiversityTracker, DataObservation},
};
use crate::isarch::isa::{ContextBucketKey, FeedbackExtractor};
use isla_lib::executor::samples::Sample;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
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

const CHANNELS: [&str; 4] = ["model_semantic", "data_diversity", "verilator_cov", "dut_native_perf"];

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

    pub fn explicitly_mentions(&self, name: &str) -> bool {
        matches!(self, Self::Only(names) if names.contains(name))
    }

    pub fn unsupported_explicit(&self, supported: &[&str]) -> Vec<String> {
        match self {
            Self::Only(names) => names.iter().filter(|name| !supported.contains(&name.as_str())).cloned().collect(),
            Self::All | Self::None => Vec::new(),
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

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FeedbackMode {
    Scalar,
    VectorUarch,
    FcovIsa,
    DataDiversity,
    #[default]
    FcovData,
}

impl FeedbackMode {
    pub fn is_vector(self) -> bool {
        matches!(self, Self::VectorUarch | Self::FcovIsa | Self::DataDiversity | Self::FcovData)
    }

    pub fn uses_fcov(self) -> bool {
        matches!(self, Self::FcovIsa | Self::FcovData)
    }

    pub fn uses_data_diversity(self) -> bool {
        matches!(self, Self::DataDiversity | Self::FcovData)
    }

    pub fn uses_dut_native_perf(self) -> bool {
        matches!(self, Self::VectorUarch | Self::FcovIsa | Self::FcovData)
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Scalar => "scalar",
            Self::VectorUarch => "vector_uarch",
            Self::FcovIsa => "fcov_isa",
            Self::DataDiversity => "data_diversity",
            Self::FcovData => "fcov_data",
        }
    }
}

impl FromStr for FeedbackMode {
    type Err = String;

    fn from_str(mode: &str) -> Result<Self, Self::Err> {
        match mode.trim().to_ascii_lowercase().as_str() {
            "scalar" => Ok(Self::Scalar),
            "vector_uarch" => Ok(Self::VectorUarch),
            "fcov_isa" => Ok(Self::FcovIsa),
            "data_diversity" => Ok(Self::DataDiversity),
            "fcov_data" | "fcov_isa+data_diversity" | "full" => Ok(Self::FcovData),
            other => Err(format!(
                "--fuzz-feedback-mode 必须为 scalar、vector_uarch、fcov_isa、data_diversity 或 fcov_data：{other}"
            )),
        }
    }
}

pub const CORE_SUBSPACE_COUNT: usize = 8;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UarchSubspace {
    FrontendBp = 0,
    DecodeCtrlCsr = 1,
    RenameDispatchRob = 2,
    ExuArithFpVec = 3,
    LsuMemQueue = 4,
    MmuPtwPmp = 5,
    CacheMshr = 6,
    CoreOther = 7,
    UncoreIgnored = 8,
}

impl UarchSubspace {
    pub const CORE_NAMES: [&'static str; CORE_SUBSPACE_COUNT] = [
        "frontend_bp",
        "decode_ctrl_csr",
        "rename_dispatch_rob",
        "exu_arith_fp_vec",
        "lsu_mem_queue",
        "mmu_ptw_pmp",
        "cache_mshr",
        "core_other",
    ];

    pub fn core_index(self) -> Option<usize> {
        match self {
            Self::FrontendBp => Some(0),
            Self::DecodeCtrlCsr => Some(1),
            Self::RenameDispatchRob => Some(2),
            Self::ExuArithFpVec => Some(3),
            Self::LsuMemQueue => Some(4),
            Self::MmuPtwPmp => Some(5),
            Self::CacheMshr => Some(6),
            Self::CoreOther => Some(7),
            Self::UncoreIgnored => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self.core_index() {
            Some(idx) => Self::CORE_NAMES[idx],
            None => "uncore_ignored",
        }
    }

    /// Classify any Verilator coverage point string or `[PERF]` counter key into an
    /// architecture-general microarchitectural subspace without per-RTL hardcoding.
    pub fn classify(raw: &str) -> Self {
        const UNCORE_ALWAYS: &[&str] = &[
            "aplic",
            "plic",
            "clint",
            "uart",
            "jtag",
            "dmouter",
            "dminner",
            "axi4",
            "tl2axi",
            "socmisc",
            "simtop.timer",
            "chiptop0.system.bootrom",
            "logendpoint",
            "logperf",
            "l_simmmio",
        ];

        let mut hierarchy = "";
        let mut page_module = "";
        if raw.contains('\x01') {
            for part in raw.split('\x01') {
                if let Some(h) = part.strip_prefix("h\x02") {
                    hierarchy = h;
                } else if let Some(p) = part.strip_prefix("page\x02") {
                    page_module = p.rsplit('/').next().unwrap_or(p);
                }
            }
        } else {
            hierarchy = raw;
        }

        let h_lower = hierarchy.to_ascii_lowercase();
        let page_lower = page_module.to_ascii_lowercase();
        let full_lower = if !h_lower.is_empty() && !page_lower.is_empty() {
            format!("{h_lower}.{page_lower}")
        } else if !h_lower.is_empty() {
            h_lower.clone()
        } else {
            page_lower.clone()
        };

        if UNCORE_ALWAYS.iter().any(|tok| full_lower.contains(tok)) {
            return Self::UncoreIgnored;
        }

        let scope = if let Some(pos) = h_lower.find("core.") {
            let after = &h_lower[pos + 5..];
            if after.contains("debug") || page_lower.contains("debug") {
                return Self::UncoreIgnored;
            }
            after
        } else {
            if full_lower.contains("debug") || full_lower.contains("prci") {
                return Self::UncoreIgnored;
            }
            h_lower.as_str()
        };

        let in_frontend_icache = (scope.contains("frontend") || scope.contains("icache"))
            && !scope.contains("dcache")
            && !scope.contains("l2")
            && !scope.contains("l3");

        let mut segments: Vec<&str> = scope.split('.').filter(|s| !s.is_empty()).collect();
        if !page_lower.is_empty() {
            segments.push(page_lower.as_str());
        }

        for seg in segments.into_iter().rev() {
            if ["mmu", "l2tlb", "dtlb", "itlb", "tlb", "ptw", "pmp", "pma"].iter().any(|kw| seg.contains(kw)) {
                return Self::MmuPtwPmp;
            }
            if in_frontend_icache
                && [
                    "frontend",
                    "ifetch",
                    "icache",
                    "bpu",
                    "btb",
                    "ftq",
                    "tage",
                    "ittage",
                    "ras",
                    "ubtb",
                    "uftb",
                    "fauftb",
                    "mainpipe",
                    "metaarray",
                    "missqueue",
                    "missunit",
                    "refill",
                    "probe",
                    "mshr",
                ]
                .iter()
                .any(|kw| seg.contains(kw))
            {
                return Self::FrontendBp;
            }
            if ["dcache", "l2", "l3", "mshr", "refill", "probe", "missqueue", "mainpipe", "metaarray", "huancun"]
                .iter()
                .any(|kw| seg.contains(kw))
            {
                return Self::CacheMshr;
            }
            if ["frontend", "ifetch", "icache", "bpu", "btb", "ftq", "tage", "ittage", "ras", "ubtb", "uftb", "fauftb"]
                .iter()
                .any(|kw| seg.contains(kw))
            {
                return Self::FrontendBp;
            }
            if [
                "lsu", "lsq", "load", "store", "sbuffer", "stq", "ldq", "rar", "raw", "amo", "atomic", "memvio",
                "replay",
            ]
            .iter()
            .any(|kw| seg.contains(kw))
            {
                return Self::LsuMemQueue;
            }
            if [
                "rename",
                "dispatch",
                "rob",
                "rab",
                "issue",
                "wakeup",
                "scheduler",
                "redirect",
                "flush",
                "rat",
                "freelist",
            ]
            .iter()
            .any(|kw| seg.contains(kw))
            {
                return Self::RenameDispatchRob;
            }
            if seg.contains("tvec") {
                return Self::DecodeCtrlCsr;
            }
            if ["alu", "mul", "div", "fpu", "fmac", "fcvt", "fp", "vpu", "vec", "exu", "jmp"]
                .iter()
                .any(|kw| seg.contains(kw))
            {
                return Self::ExuArithFpVec;
            }
            if ["decode", "ctrl", "csr", "priv", "trap", "except"].iter().any(|kw| seg.contains(kw)) {
                return Self::DecodeCtrlCsr;
            }
        }

        Self::CoreOther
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
    #[serde(default, skip_serializing_if = "ContextBucketKey::is_empty")]
    pub context: ContextBucketKey,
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
            context: ContextBucketKey::default(),
        }
    }
}

pub fn extract(sample: &Sample, identity: &ClassIdentity, isa: &dyn FeedbackExtractor) -> Feature {
    let coverage = isa.extract_coverage(sample);
    assert!(coverage.potential > 0 && !coverage.buckets.is_empty(), "认证样本缺少语义覆盖域");
    Feature {
        identity: identity.clone(),
        buckets: coverage.buckets,
        potential: coverage.potential,
        context: coverage.context,
    }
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
    path_context_counts: BTreeMap<(String, u64, ContextBucketKey), u64>,
    entry_mode_counts: BTreeMap<String, u64>,
    priv_outcome_counts: BTreeMap<(String, String), u64>,
    pub(super) round: usize,
}

impl ModelCoverage {
    pub fn is_novel(&self, feature: &Feature) -> bool {
        let bucket_novel = !feature.buckets.is_empty()
            && self.classes.get(&feature.identity).is_none_or(|state| !feature.buckets.is_subset(&state.buckets));
        let context_novel = !feature.context.is_empty()
            && !self.path_context_counts.contains_key(&(
                feature.identity.clause_id.clone(),
                feature.identity.path_signature,
                feature.context.clone(),
            ));
        bucket_novel || context_novel
    }

    /// 通用低频提权乘子：对 `(clause_id, path_signature, entry_mode, privilege, outcome)`、
    /// `entry_mode` 以及 `(privilege, outcome)` 三个维度按逆平方根频次加权。
    pub(super) fn context_rarity_boost(&self, path_key: (&str, u64), context: &ContextBucketKey) -> f64 {
        if context.is_empty() {
            return 1.0;
        }
        let mut boost = 1.0;
        let key = (path_key.0.to_owned(), path_key.1, context.clone());
        if let Some(&count) = self.path_context_counts.get(&key) {
            boost *= 1.0 + 1.0 / (count as f64).sqrt();
        }
        if let Some(em) = context.entry_mode.as_deref() {
            if let Some(&count) = self.entry_mode_counts.get(em) {
                boost *= 1.0 + 1.0 / (count as f64).sqrt();
            }
        }
        if let Some((p, o)) = context.priv_outcome_key() {
            if let Some(&count) = self.priv_outcome_counts.get(&(p.to_owned(), o.to_owned())) {
                boost *= 1.0 + 1.0 / (count as f64).sqrt();
            }
        }
        boost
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
        let mut added = feature.buckets.difference(&state.buckets).count();
        if added != 0 {
            state.buckets.extend(feature.buckets.iter().cloned());
        }
        state.potential = state.potential.max(feature.potential);
        if !feature.context.is_empty() {
            let ctx_key =
                (feature.identity.clause_id.clone(), feature.identity.path_signature, feature.context.clone());
            let count = self.path_context_counts.entry(ctx_key).or_default();
            *count = count.saturating_add(1);
            if *count == 1 {
                added += 1;
            }
            if let Some(em) = feature.context.entry_mode.as_deref() {
                let c = self.entry_mode_counts.entry(em.to_owned()).or_default();
                *c = c.saturating_add(1);
            }
            if let Some((p, o)) = feature.context.priv_outcome_key() {
                let c = self.priv_outcome_counts.entry((p.to_owned(), o.to_owned())).or_default();
                *c = c.saturating_add(1);
            }
        }
        if added != 0 {
            state.last_new_round = self.round;
        }
        added
    }

    fn snapshot(&self) -> Value {
        let mut obj = json!({
            "rounds": self.round,
            "class_value_buckets": self.classes.values().map(|state| state.buckets.len()).sum::<usize>(),
            "classes": self.classes.iter().map(|(key, state)| json!({
                "identity": key,
                "buckets": state.buckets,
                "potential": state.potential,
                "last_new_round": state.last_new_round
            })).collect::<Vec<_>>(),
        });
        if !self.path_context_counts.is_empty() {
            let entry_mode_counts: serde_json::Map<String, Value> =
                self.entry_mode_counts.iter().map(|(k, v)| (k.clone(), json!(v))).collect();
            let priv_outcome_counts: Vec<Value> = self
                .priv_outcome_counts
                .iter()
                .map(|((p, o), v)| json!({"privilege": p, "outcome": o, "count": v}))
                .collect();
            obj["context_buckets"] = json!(self.path_context_counts.len());
            obj["entry_mode_counts"] = Value::Object(entry_mode_counts);
            obj["priv_outcome_counts"] = Value::Array(priv_outcome_counts);
        }
        obj
    }
}

struct PointMeta {
    doc_freq: u32,
    seen_hit_tiers: u16,
    subspace: UarchSubspace,
}

#[derive(Default)]
pub struct PointCoverage {
    pub hits: BTreeMap<String, u64>,
    meta: BTreeMap<String, PointMeta>,
    pub total_observations: u64,
    pub subspace_points: [u64; CORE_SUBSPACE_COUNT],
    pub uncore_filtered_points: u64,
}

impl PointCoverage {
    pub fn record_vector(
        &mut self,
        points: &BTreeMap<String, u64>,
    ) -> ([usize; CORE_SUBSPACE_COUNT], [f64; CORE_SUBSPACE_COUNT]) {
        let mut strict_novel = [0usize; CORE_SUBSPACE_COUNT];
        let mut gain = [0.0f64; CORE_SUBSPACE_COUNT];
        if !points.values().any(|&h| h != 0) {
            return (strict_novel, gain);
        }
        self.total_observations += 1;
        let obs = self.total_observations;
        for (point, &count) in points.iter().filter(|(_, hits)| **hits != 0) {
            let total = self.hits.entry(point.clone()).or_default();
            let first_time = *total == 0;
            *total = total.saturating_add(count);

            let meta = self.meta.entry(point.clone()).or_insert_with(|| PointMeta {
                doc_freq: 0,
                seen_hit_tiers: 0,
                subspace: UarchSubspace::classify(point),
            });
            let prev_df = meta.doc_freq as u64;
            meta.doc_freq = meta.doc_freq.saturating_add(1);
            let hit_tier = (63 - count.leading_zeros()).min(15) as u8;
            let tier_bit = 1u16 << hit_tier;
            let new_tier = (meta.seen_hit_tiers & tier_bit) == 0;
            meta.seen_hit_tiers |= tier_bit;

            match meta.subspace.core_index() {
                None => {
                    if first_time {
                        self.uncore_filtered_points += 1;
                    }
                }
                Some(d) => {
                    if first_time {
                        self.subspace_points[d] += 1;
                        strict_novel[d] += 1;
                        gain[d] += 1.0;
                    } else if new_tier {
                        let is_backbone = obs >= 20 && prev_df * 4 > obs;
                        let rare_limit = 2.max(obs / 20);
                        if !is_backbone && prev_df <= rare_limit {
                            gain[d] += 0.25 / (1.0 + (prev_df as f64).ln_1p());
                        }
                    }
                }
            }
        }
        (strict_novel, gain)
    }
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

struct PerfCounterMeta {
    doc_freq: u32,
    subspace: UarchSubspace,
    is_noise: bool,
    is_hazard: bool,
    short_tag: String,
}

impl PerfCounterMeta {
    fn from_key(key: &str) -> Self {
        let kl = key.to_ascii_lowercase();
        let leaf = kl.rsplit('.').next().unwrap_or(&kl);
        let is_noise = matches!(
            leaf,
            "cpu_cycle" | "hardware_cycles" | "simulation_cycles" | "instrcnt" | "nostall" | "numstallreasons"
        ) || [
            "_sampled",
            "_mean",
            "_sum",
            "_underflow",
            "_overflow",
            "in_fire_",
            "in_valid_",
            "out_fire_",
            "out_valid_",
        ]
        .iter()
        .any(|pat| kl.contains(pat))
            || ((kl.contains("_hist_") || kl.contains("_range_")) && kl.ends_with("_0_1"));

        let subspace = UarchSubspace::classify(key);
        let is_hazard = !is_noise && subspace != UarchSubspace::UncoreIgnored && {
            let cleaned = kl.replace("ctrlblock", "ctrl").replace("memblock", "mem").replace("exublock", "exu");
            [
                "stall", "flush", "redirect", "replay", "miss", "full", "vio", "conflict", "rollback", "except",
                "trap", "atomic", "div", "ptw", "mshr", "evict", "refill", "nack", "block", "bubble", "penalty",
                "fault", "misalign", "rar", "raw", "probe",
            ]
            .iter()
            .any(|kw| cleaned.contains(kw))
        };

        let mut parts = key.rsplit('.');
        let last = parts.next().unwrap_or(key);
        let short_tag = match parts.next() {
            Some(parent) => format!("{parent}.{last}"),
            None => last.to_owned(),
        };

        Self { doc_freq: 0, subspace, is_noise, is_hazard, short_tag }
    }
}

struct PathCycleState {
    min_cycles: u64,
    seen_stall_tiers: u16,
}

fn extract_execution_cycles(counters: &BTreeMap<String, u64>) -> Option<u64> {
    if let Some(&c) = counters.get("hardware_cycles").filter(|&&c| c > 0) {
        return Some(c);
    }
    if let Some(&c) = counters.get("cpu_cycle").filter(|&&c| c > 0) {
        return Some(c);
    }
    for (k, &v) in counters {
        if v > 0 && k.ends_with(".cpu_cycle") {
            return Some(v);
        }
    }
    counters.get("simulation_cycles").copied().filter(|&c| c > 0)
}

#[derive(Default)]
pub struct PerfMetrics {
    counters: BTreeMap<String, u64>,
    seen_tiers: BTreeMap<String, u16>,
    counter_meta: BTreeMap<String, PerfCounterMeta>,
    seen_hazard_pairs: BTreeSet<(u8, String, u8, String)>,
    path_cycles: BTreeMap<(String, u64), PathCycleState>,
    pub total_observations: u64,
    pub subspace_hazard_tiers: [u64; CORE_SUBSPACE_COUNT],
    pub hazard_tiers_discovered: u64,
    pub concurrent_hazard_pairs: u64,
    pub stall_tiers_discovered: u64,
}

impl PerfMetrics {
    pub fn record_vector(
        &mut self,
        counters: &BTreeMap<String, u64>,
        path_key: Option<(&str, u64)>,
    ) -> ([usize; CORE_SUBSPACE_COUNT], [f64; CORE_SUBSPACE_COUNT]) {
        for (name, value) in counters {
            if *value == 0 {
                continue;
            }
            let total = self.counters.entry(name.clone()).or_default();
            *total = total.saturating_add(*value);
        }
        let mut strict_novel = [0usize; CORE_SUBSPACE_COUNT];
        let mut gain = [0.0f64; CORE_SUBSPACE_COUNT];
        if !counters.values().any(|&v| v != 0) {
            return (strict_novel, gain);
        }
        self.total_observations += 1;
        let obs = self.total_observations;
        let mut rarest_active: [Option<(u64, String)>; CORE_SUBSPACE_COUNT] = Default::default();

        for (name, &value) in counters {
            if value == 0 {
                continue;
            }
            let meta = self.counter_meta.entry(name.clone()).or_insert_with(|| PerfCounterMeta::from_key(name));
            if meta.is_noise || !meta.is_hazard {
                continue;
            }
            let Some(d) = meta.subspace.core_index() else {
                continue;
            };
            let prev_df = meta.doc_freq as u64;
            meta.doc_freq = meta.doc_freq.saturating_add(1);

            let tier = (64 - value.leading_zeros()).min(15) as u8;
            let bit = 1u16 << tier;
            let seen_mask = self.seen_tiers.entry(name.clone()).or_default();
            let prev_mask = *seen_mask;
            let is_backbone = obs >= 20 && prev_df * 4 > obs;

            if (prev_mask & bit) == 0 {
                *seen_mask |= bit;
                if !is_backbone {
                    self.hazard_tiers_discovered += 1;
                    self.subspace_hazard_tiers[d] += 1;
                    strict_novel[d] += 1;
                    let weight = if prev_mask == 0 { 1.0 } else { 0.5 / (1.0 + (prev_df as f64).ln_1p()) };
                    gain[d] += weight;
                } else if bit > prev_mask {
                    self.hazard_tiers_discovered += 1;
                    self.subspace_hazard_tiers[d] += 1;
                    strict_novel[d] += 1;
                    gain[d] += 0.25 / (1.0 + (prev_df as f64).ln_1p());
                }
            }

            if tier >= 2 && !is_backbone {
                let candidate = (prev_df, meta.short_tag.clone());
                if rarest_active[d].as_ref().is_none_or(|best| &candidate < best) {
                    rarest_active[d] = Some(candidate);
                }
            }
        }

        for d1 in 0..CORE_SUBSPACE_COUNT {
            let Some((df1, ref tag1)) = rarest_active[d1] else {
                continue;
            };
            for d2 in (d1 + 1)..CORE_SUBSPACE_COUNT {
                let Some((df2, ref tag2)) = rarest_active[d2] else {
                    continue;
                };
                if self.seen_hazard_pairs.insert((d1 as u8, tag1.clone(), d2 as u8, tag2.clone())) {
                    self.concurrent_hazard_pairs += 1;
                    strict_novel[d1] += 1;
                    strict_novel[d2] += 1;
                    let pair_w = 0.5 / (1.0 + (((df1 + df2) as f64) * 0.5).ln_1p());
                    gain[d1] += pair_w;
                    gain[d2] += pair_w;
                }
            }
        }

        self.record_cycle_delta_inner(counters, path_key, &mut strict_novel, &mut gain);

        (strict_novel, gain)
    }

    /// 零 RTL 插桩被动总周期偏差 `Δcycle` 反馈（仅追踪同路径执行周期跃升档位，不解析白盒 RTL `[PERF]` 计数器）。
    pub fn record_cycle_delta(
        &mut self,
        counters: &BTreeMap<String, u64>,
        path_key: Option<(&str, u64)>,
    ) -> ([usize; CORE_SUBSPACE_COUNT], [f64; CORE_SUBSPACE_COUNT]) {
        for (name, value) in counters {
            if *value == 0 {
                continue;
            }
            let total = self.counters.entry(name.clone()).or_default();
            *total = total.saturating_add(*value);
        }
        let mut strict_novel = [0usize; CORE_SUBSPACE_COUNT];
        let mut gain = [0.0f64; CORE_SUBSPACE_COUNT];
        if !counters.values().any(|&v| v != 0) {
            return (strict_novel, gain);
        }
        self.total_observations += 1;
        self.record_cycle_delta_inner(counters, path_key, &mut strict_novel, &mut gain);
        (strict_novel, gain)
    }

    fn record_cycle_delta_inner(
        &mut self,
        counters: &BTreeMap<String, u64>,
        path_key: Option<(&str, u64)>,
        strict_novel: &mut [usize; CORE_SUBSPACE_COUNT],
        gain: &mut [f64; CORE_SUBSPACE_COUNT],
    ) {
        if let (Some((clause_id, path_sig)), Some(cycles)) = (path_key, extract_execution_cycles(counters)) {
            let key = (clause_id.to_owned(), path_sig);
            match self.path_cycles.get_mut(&key) {
                None => {
                    self.path_cycles.insert(key, PathCycleState { min_cycles: cycles, seen_stall_tiers: 1 << 0 });
                }
                Some(state) => {
                    if cycles < state.min_cycles {
                        state.min_cycles = cycles;
                    } else {
                        let excess = (cycles - state.min_cycles) / 8;
                        let stall_tier = (63 - (1 + excess).leading_zeros()).min(15) as u8;
                        let bit = 1u16 << stall_tier;
                        if stall_tier >= 1 && (state.seen_stall_tiers & bit) == 0 {
                            state.seen_stall_tiers |= bit;
                            self.stall_tiers_discovered += 1;
                            let d = UarchSubspace::RenameDispatchRob as usize;
                            strict_novel[d] += 1;
                            gain[d] += 0.75;
                        }
                    }
                }
            }
        }
    }
}

impl FeedbackSource for PerfMetrics {
    type Input = BTreeMap<String, u64>;

    fn record(&mut self, counters: &Self::Input) -> usize {
        for (name, value) in counters {
            if *value == 0 {
                continue;
            }
            let total = self.counters.entry(name.clone()).or_default();
            *total = total.saturating_add(*value);
        }
        0
    }

    fn snapshot(&self) -> Value {
        json!({"counters":self.counters})
    }
}

#[derive(Default)]
pub struct FcovIsaTracker {
    seen_signatures: BTreeSet<u128>,
    seen_obligations: BTreeSet<u128>,
    pub total_observations: u64,
    pub semantic_subspace_discoveries: [u64; CORE_SUBSPACE_COUNT],
}

impl FcovIsaTracker {
    fn bucket_dim(bucket: &str) -> usize {
        if bucket.starts_with("pc:") {
            UarchSubspace::FrontendBp as usize
        } else if bucket.starts_with("cause:") || bucket.starts_with("csr:") || bucket.starts_with("priv:") {
            UarchSubspace::DecodeCtrlCsr as usize
        } else if bucket.starts_with("pre.") || bucket.starts_with("post.") {
            UarchSubspace::ExuArithFpVec as usize
        } else if bucket.starts_with("access:") || bucket.starts_with("address:") || bucket.starts_with("memory:") {
            UarchSubspace::LsuMemQueue as usize
        } else if bucket.starts_with('[') {
            UarchSubspace::MmuPtwPmp as usize
        } else {
            UarchSubspace::RenameDispatchRob as usize
        }
    }

    fn clause_primary_dim(feature: &Feature) -> usize {
        // 使用架构提取器记录的实际语义事件，顺序执行和静态特权级不代表控制流变化。
        let has = |prefix: &str| feature.buckets.iter().any(|bucket| bucket.starts_with(prefix));
        if has("cause:") || has("csr:") || has("priv:") {
            UarchSubspace::DecodeCtrlCsr as usize
        } else if feature.buckets.iter().any(|b| b.starts_with("pc:") && b != "pc:sequential") {
            UarchSubspace::FrontendBp as usize
        } else if has("[") {
            UarchSubspace::MmuPtwPmp as usize
        } else if has("access:") || has("address:") || has("memory:") {
            UarchSubspace::LsuMemQueue as usize
        } else {
            UarchSubspace::ExuArithFpVec as usize
        }
    }

    fn hash128(parts: &[&[u8]]) -> u128 {
        let mut h = Sha256::new();
        for p in parts {
            h.input((p.len() as u64).to_le_bytes());
            h.input(p);
        }
        let digest = h.result();
        let mut bytes = [0u8; 16];
        bytes.copy_from_slice(&digest[..16]);
        u128::from_le_bytes(bytes)
    }

    fn hash_opt(h: &mut Sha256, opt: Option<&str>) {
        match opt {
            None => h.input([0u8]),
            Some(s) => {
                h.input([1u8]);
                h.input((s.len() as u64).to_le_bytes());
                h.input(s.as_bytes());
            }
        }
    }

    fn extract_signature_and_obligations(feature: &Feature) -> (u128, Vec<(u128, usize)>) {
        let cid = feature.identity.clause_id.as_bytes();
        let sig_bytes = feature.identity.path_signature.to_le_bytes();
        let gv = feature.identity.guard_vector.as_bytes();

        let mut full_h = Sha256::new();
        full_h.input(b"fcov-sig-v1");
        full_h.input((cid.len() as u64).to_le_bytes());
        full_h.input(cid);
        full_h.input(sig_bytes);
        full_h.input((gv.len() as u64).to_le_bytes());
        full_h.input(gv);
        for b in &feature.buckets {
            full_h.input((b.len() as u64).to_le_bytes());
            full_h.input(b.as_bytes());
        }
        if !feature.context.is_empty() {
            Self::hash_opt(&mut full_h, feature.context.entry_mode.as_deref());
            Self::hash_opt(&mut full_h, feature.context.privilege.as_deref());
            Self::hash_opt(&mut full_h, feature.context.outcome.as_deref());
        }
        let digest = full_h.result();
        let mut raw = [0u8; 16];
        raw.copy_from_slice(&digest[..16]);
        let full_sig = u128::from_le_bytes(raw);

        let mut obls = Vec::with_capacity(feature.buckets.len() + 17);
        // Guard-vector obligation on path
        obls.push((Self::hash128(&[b"guard", cid, &sig_bytes, gv]), UarchSubspace::RenameDispatchRob as usize));
        if !feature.context.is_empty() {
            let mut ctx_h = Sha256::new();
            ctx_h.input(b"ctx");
            ctx_h.input((cid.len() as u64).to_le_bytes());
            ctx_h.input(cid);
            ctx_h.input(sig_bytes);
            Self::hash_opt(&mut ctx_h, feature.context.entry_mode.as_deref());
            Self::hash_opt(&mut ctx_h, feature.context.privilege.as_deref());
            Self::hash_opt(&mut ctx_h, feature.context.outcome.as_deref());
            let ctx_digest = ctx_h.result();
            let mut ctx_raw = [0u8; 16];
            ctx_raw.copy_from_slice(&ctx_digest[..16]);
            obls.push((u128::from_le_bytes(ctx_raw), UarchSubspace::DecodeCtrlCsr as usize));
        }

        let mut per_cat: [Vec<&str>; CORE_SUBSPACE_COUNT] = Default::default();
        for b in &feature.buckets {
            let dim = Self::bucket_dim(b);
            obls.push((Self::hash128(&[b"obl1", cid, &sig_bytes, gv, b.as_bytes()]), dim));
            if per_cat[dim].len() < 2 {
                per_cat[dim].push(b.as_str());
            }
        }
        // Cross-category combinatorial obligations (Beak-style multi-dimensional interaction pairs)
        for d1 in 0..CORE_SUBSPACE_COUNT {
            for &b1 in &per_cat[d1] {
                for d2 in (d1 + 1)..CORE_SUBSPACE_COUNT {
                    for &b2 in &per_cat[d2] {
                        obls.push((Self::hash128(&[b"obl2", cid, &sig_bytes, b1.as_bytes(), b2.as_bytes()]), d2));
                    }
                }
            }
        }
        (full_sig, obls)
    }

    pub fn is_novel(&self, feature: &Feature) -> bool {
        if feature.buckets.is_empty() {
            return false;
        }
        let (full_sig, obls) = Self::extract_signature_and_obligations(feature);
        !self.seen_signatures.contains(&full_sig) || obls.iter().any(|(h, _)| !self.seen_obligations.contains(h))
    }

    pub fn record_feature(&mut self, feature: &Feature) -> ([usize; CORE_SUBSPACE_COUNT], [f64; CORE_SUBSPACE_COUNT]) {
        let mut strict_novel = [0usize; CORE_SUBSPACE_COUNT];
        let mut gain = [0.0f64; CORE_SUBSPACE_COUNT];
        if feature.buckets.is_empty() {
            return (strict_novel, gain);
        }
        self.total_observations += 1;
        let (full_sig, obls) = Self::extract_signature_and_obligations(feature);
        if self.seen_signatures.insert(full_sig) {
            let primary = Self::clause_primary_dim(feature);
            strict_novel[primary] += 1;
            self.semantic_subspace_discoveries[primary] += 1;
            gain[primary] += 1.0;
        }
        for (obl_hash, dim) in obls {
            if self.seen_obligations.insert(obl_hash) {
                strict_novel[dim] += 1;
                self.semantic_subspace_discoveries[dim] += 1;
                gain[dim] += 0.25;
            }
        }
        (strict_novel, gain)
    }
}

#[derive(Clone, Debug, Default)]
pub struct FeedbackOutcome {
    pub admission_novelty: usize,
    pub strict_subspace_novelty: [usize; CORE_SUBSPACE_COUNT],
    pub vector_gain: [f64; CORE_SUBSPACE_COUNT],
    pub weighted_energy: f64,
}

pub struct FeedbackState {
    pub mode: FeedbackMode,
    pub model: Option<ModelCoverage>,
    pub verilator: Option<PointCoverage>,
    pub dut_perf: Option<PerfMetrics>,
    pub fcov_isa: Option<FcovIsaTracker>,
    pub data_diversity: Option<DataDiversityTracker>,
    pub global_dim_discoveries: [u64; CORE_SUBSPACE_COUNT],
}

impl FeedbackState {
    pub fn new(selection: &FeedbackSelection) -> Self {
        Self::with_mode(selection, FeedbackMode::Scalar)
    }

    pub fn with_mode(selection: &FeedbackSelection, mode: FeedbackMode) -> Self {
        let data_enabled = (mode.uses_data_diversity() && selection.enabled("data_diversity"))
            || (mode == FeedbackMode::Scalar && selection.explicitly_mentions("data_diversity"));
        Self {
            mode,
            model: selection.enabled("model_semantic").then(ModelCoverage::default),
            verilator: selection.enabled("verilator_cov").then(PointCoverage::default),
            dut_perf: selection.enabled("dut_native_perf").then(PerfMetrics::default),
            fcov_isa: (mode.uses_fcov() && selection.enabled("model_semantic")).then(FcovIsaTracker::default),
            data_diversity: data_enabled.then(DataDiversityTracker::default),
            global_dim_discoveries: [0; CORE_SUBSPACE_COUNT],
        }
    }

    pub fn is_model_novel(&self, feature: &Feature) -> bool {
        if self.mode == FeedbackMode::DataDiversity {
            return false;
        }
        let base_novel = self.model.as_ref().is_some_and(|m| m.is_novel(feature));
        base_novel || self.fcov_isa.as_ref().is_some_and(|fcov| fcov.is_novel(feature))
    }

    pub fn is_data_novel(&self, obs: &DataObservation) -> bool {
        self.data_diversity.as_ref().is_some_and(|dd| dd.is_novel(obs))
    }

    /// HiFuzz-style inverse global dimension saturation weights:
    /// `dim_weight[d] = 1.0 / (1.0 + sqrt(global_dim_discoveries[d]))`.
    pub fn dim_weights(&self) -> [f64; CORE_SUBSPACE_COUNT] {
        let mut weights = [1.0; CORE_SUBSPACE_COUNT];
        for (d, &disc) in self.global_dim_discoveries.iter().enumerate() {
            weights[d] = 1.0 / (1.0 + (disc as f64).sqrt());
        }
        weights
    }

    pub fn record(
        &mut self,
        model: Option<&Feature>,
        points: Option<&BTreeMap<String, u64>>,
        perf: Option<&BTreeMap<String, u64>>,
    ) -> usize {
        let path_key = model.map(|m| m.identity.path_key());
        self.record_observation(model, path_key, points, perf).admission_novelty
    }

    pub fn record_observation(
        &mut self,
        model: Option<&Feature>,
        path_key: Option<(&str, u64)>,
        points: Option<&BTreeMap<String, u64>>,
        perf: Option<&BTreeMap<String, u64>>,
    ) -> FeedbackOutcome {
        self.record_observation_with_data(model, None, path_key, points, perf)
    }

    pub fn record_observation_with_data(
        &mut self,
        model: Option<&Feature>,
        data_obs: Option<&DataObservation>,
        path_key: Option<(&str, u64)>,
        points: Option<&BTreeMap<String, u64>>,
        perf: Option<&BTreeMap<String, u64>>,
    ) -> FeedbackOutcome {
        fn record_scalar<F: FeedbackSource>(slot: &mut Option<F>, input: Option<&F::Input>) -> usize {
            slot.as_mut().zip(input).map_or(0, |(source, input)| source.record(input))
        }

        let model_novelty = record_scalar(&mut self.model, model);
        if self.mode == FeedbackMode::Scalar {
            let verilator_novelty = record_scalar(&mut self.verilator, points);
            let perf_novelty = record_scalar(&mut self.dut_perf, perf);
            let data_novelty = match (self.data_diversity.as_mut(), data_obs) {
                (Some(dd), Some(obs)) => dd.record_observation(obs).0.iter().sum::<usize>(),
                _ => 0,
            };
            return FeedbackOutcome {
                admission_novelty: model_novelty + verilator_novelty + perf_novelty + data_novelty,
                ..FeedbackOutcome::default()
            };
        }

        if self.mode == FeedbackMode::FcovIsa {
            // Keep passive verilator telemetry if enabled; drive admission & energy from
            // HDL-agnostic combinatorial ISA obligations plus optional dut_native_perf (Δcycle / [PERF]).
            let _ = record_scalar(&mut self.verilator, points);
            let pre_weights = self.dim_weights();
            let (mut strict_subspace_novelty, mut vector_gain) = match (self.fcov_isa.as_mut(), model) {
                (Some(fcov), Some(feat)) => fcov.record_feature(feat),
                _ => ([0; CORE_SUBSPACE_COUNT], [0.0; CORE_SUBSPACE_COUNT]),
            };
            let resolved_path_key = path_key.or_else(|| model.map(|m| m.identity.path_key()));
            if let (Some(dut_perf), Some(counters)) = (self.dut_perf.as_mut(), perf) {
                let (strict, gain) = dut_perf.record_vector(counters, resolved_path_key);
                for d in 0..CORE_SUBSPACE_COUNT {
                    strict_subspace_novelty[d] += strict[d];
                    vector_gain[d] += gain[d];
                }
            }
            let weighted_energy: f64 = pre_weights.iter().zip(&vector_gain).map(|(w, g)| w * g).sum();
            for (d, &added) in strict_subspace_novelty.iter().enumerate() {
                self.global_dim_discoveries[d] = self.global_dim_discoveries[d].saturating_add(added as u64);
            }
            let fcov_novelty: usize = strict_subspace_novelty.iter().sum();
            return FeedbackOutcome {
                admission_novelty: model_novelty.max(fcov_novelty),
                strict_subspace_novelty,
                vector_gain,
                weighted_energy,
            };
        }

        if self.mode == FeedbackMode::DataDiversity {
            // Zero-RTL-instrumentation post-execution concrete data & state diversity only.
            let _ = record_scalar(&mut self.verilator, points);
            let _ = record_scalar(&mut self.dut_perf, perf);
            let pre_weights = self.dim_weights();
            let (strict_subspace_novelty, vector_gain) = match (self.data_diversity.as_mut(), data_obs) {
                (Some(dd), Some(obs)) => dd.record_observation(obs),
                _ => ([0; CORE_SUBSPACE_COUNT], [0.0; CORE_SUBSPACE_COUNT]),
            };
            let weighted_energy: f64 = pre_weights.iter().zip(&vector_gain).map(|(w, g)| w * g).sum();
            for (d, &added) in strict_subspace_novelty.iter().enumerate() {
                self.global_dim_discoveries[d] = self.global_dim_discoveries[d].saturating_add(added as u64);
            }
            let data_novelty: usize = strict_subspace_novelty.iter().sum();
            return FeedbackOutcome {
                admission_novelty: data_novelty,
                strict_subspace_novelty,
                vector_gain,
                weighted_energy,
            };
        }

        if self.mode == FeedbackMode::FcovData {
            // Zero-RTL-instrumentation Full default: fcov_isa + concrete data/state diversity + passive Δcycle.
            let _ = record_scalar(&mut self.verilator, points);
            let pre_weights = self.dim_weights();
            let (fcov_strict, fcov_gain) = match (self.fcov_isa.as_mut(), model) {
                (Some(fcov), Some(feat)) => fcov.record_feature(feat),
                _ => ([0; CORE_SUBSPACE_COUNT], [0.0; CORE_SUBSPACE_COUNT]),
            };
            let (data_strict, data_gain) = match (self.data_diversity.as_mut(), data_obs) {
                (Some(dd), Some(obs)) => dd.record_observation(obs),
                _ => ([0; CORE_SUBSPACE_COUNT], [0.0; CORE_SUBSPACE_COUNT]),
            };
            let resolved_path_key = path_key.or_else(|| model.map(|m| m.identity.path_key()));
            let (cycle_strict, cycle_gain) = match (self.dut_perf.as_mut(), perf) {
                (Some(dut_perf), Some(counters)) => dut_perf.record_cycle_delta(counters, resolved_path_key),
                _ => ([0; CORE_SUBSPACE_COUNT], [0.0; CORE_SUBSPACE_COUNT]),
            };
            let mut strict_subspace_novelty = [0usize; CORE_SUBSPACE_COUNT];
            let mut vector_gain = [0.0f64; CORE_SUBSPACE_COUNT];
            for d in 0..CORE_SUBSPACE_COUNT {
                strict_subspace_novelty[d] = fcov_strict[d] + data_strict[d] + cycle_strict[d];
                vector_gain[d] = fcov_gain[d] + data_gain[d] + cycle_gain[d];
                self.global_dim_discoveries[d] =
                    self.global_dim_discoveries[d].saturating_add(strict_subspace_novelty[d] as u64);
            }
            let weighted_energy: f64 = pre_weights.iter().zip(&vector_gain).map(|(w, g)| w * g).sum();
            let fcov_novelty: usize = fcov_strict.iter().sum();
            let data_novelty: usize = data_strict.iter().sum();
            let cycle_novelty: usize = cycle_strict.iter().sum();
            return FeedbackOutcome {
                admission_novelty: model_novelty.max(fcov_novelty) + data_novelty + cycle_novelty,
                strict_subspace_novelty,
                vector_gain,
                weighted_energy,
            };
        }

        let pre_weights = self.dim_weights();
        let mut strict_subspace_novelty = [0usize; CORE_SUBSPACE_COUNT];
        let mut vector_gain = [0.0f64; CORE_SUBSPACE_COUNT];

        if let (Some(verilator), Some(pts)) = (self.verilator.as_mut(), points) {
            let (strict, gain) = verilator.record_vector(pts);
            for d in 0..CORE_SUBSPACE_COUNT {
                strict_subspace_novelty[d] += strict[d];
                vector_gain[d] += gain[d];
            }
        }

        let resolved_path_key = path_key.or_else(|| model.map(|m| m.identity.path_key()));
        if let (Some(dut_perf), Some(counters)) = (self.dut_perf.as_mut(), perf) {
            let (strict, gain) = dut_perf.record_vector(counters, resolved_path_key);
            for d in 0..CORE_SUBSPACE_COUNT {
                strict_subspace_novelty[d] += strict[d];
                vector_gain[d] += gain[d];
            }
        }

        let weighted_energy: f64 = pre_weights.iter().zip(&vector_gain).map(|(w, g)| w * g).sum();
        for (d, &added) in strict_subspace_novelty.iter().enumerate() {
            self.global_dim_discoveries[d] = self.global_dim_discoveries[d].saturating_add(added as u64);
        }

        let core_strict_total: usize = strict_subspace_novelty.iter().sum();
        FeedbackOutcome {
            admission_novelty: model_novelty + core_strict_total,
            strict_subspace_novelty,
            vector_gain,
            weighted_energy,
        }
    }

    fn vector_diagnostics(&self) -> Value {
        let map_u64 = |arr: &[u64; CORE_SUBSPACE_COUNT]| -> Value {
            Value::Object(
                UarchSubspace::CORE_NAMES.iter().zip(arr).map(|(&name, &v)| (name.to_owned(), json!(v))).collect(),
            )
        };
        let weights = self.dim_weights();
        let dim_weights = Value::Object(
            UarchSubspace::CORE_NAMES
                .iter()
                .zip(&weights)
                .map(|(&name, &w)| (name.to_owned(), json!((w * 1_000_000.0).round() / 1_000_000.0)))
                .collect(),
        );
        let verilator_subspace = self.verilator.as_ref().map_or([0; CORE_SUBSPACE_COUNT], |v| v.subspace_points);
        let perf_subspace = self.dut_perf.as_ref().map_or([0; CORE_SUBSPACE_COUNT], |p| p.subspace_hazard_tiers);
        json!({
            "mode": "vector_uarch",
            "subspace_discoveries": map_u64(&self.global_dim_discoveries),
            "verilator_subspace_points": map_u64(&verilator_subspace),
            "perf_subspace_hazard_tiers": map_u64(&perf_subspace),
            "dim_weights": dim_weights,
            "hazard_tiers_discovered": self.dut_perf.as_ref().map_or(0, |p| p.hazard_tiers_discovered),
            "concurrent_hazard_pairs": self.dut_perf.as_ref().map_or(0, |p| p.concurrent_hazard_pairs),
            "stall_tiers_discovered": self.dut_perf.as_ref().map_or(0, |p| p.stall_tiers_discovered),
            "uncore_filtered_points": self.verilator.as_ref().map_or(0, |v| v.uncore_filtered_points),
            "total_point_observations": self.verilator.as_ref().map_or(0, |v| v.total_observations),
            "total_perf_observations": self.dut_perf.as_ref().map_or(0, |p| p.total_observations),
        })
    }

    pub fn snapshot(&self) -> Value {
        fn snapshot<F: FeedbackSource>(channel: &Option<F>) -> Option<Value> {
            channel.as_ref().map(FeedbackSource::snapshot)
        }
        let mut obj: serde_json::Map<String, Value> = [
            ("model_semantic", snapshot(&self.model)),
            ("verilator_cov", snapshot(&self.verilator)),
            ("dut_native_perf", snapshot(&self.dut_perf)),
        ]
        .into_iter()
        .filter_map(|(name, value)| Some((name.into(), value?)))
        .collect();
        if self.mode == FeedbackMode::VectorUarch {
            obj.insert("vector_uarch".into(), self.vector_diagnostics());
        } else if self.mode.uses_fcov() {
            if let Some(fcov) = &self.fcov_isa {
                let semantic_subspaces = Value::Object(
                    UarchSubspace::CORE_NAMES
                        .iter()
                        .zip(&fcov.semantic_subspace_discoveries)
                        .map(|(&name, &v)| (name.to_owned(), json!(v)))
                        .collect(),
                );
                let mut fcov_val = json!({
                    "mode": if self.mode == FeedbackMode::FcovData { "fcov_data" } else { "fcov_isa" },
                    "unique_signatures": fcov.seen_signatures.len(),
                    "unique_obligations": fcov.seen_obligations.len(),
                    "total_observations": fcov.total_observations,
                    "semantic_subspace_discoveries": semantic_subspaces,
                    "stall_tiers_discovered": self.dut_perf.as_ref().map_or(0, |p| p.stall_tiers_discovered),
                });
                if self.mode == FeedbackMode::FcovIsa {
                    fcov_val["hazard_tiers_discovered"] =
                        json!(self.dut_perf.as_ref().map_or(0, |p| p.hazard_tiers_discovered));
                    fcov_val["concurrent_hazard_pairs"] =
                        json!(self.dut_perf.as_ref().map_or(0, |p| p.concurrent_hazard_pairs));
                    fcov_val["total_perf_observations"] =
                        json!(self.dut_perf.as_ref().map_or(0, |p| p.total_observations));
                }
                obj.insert("fcov_isa".into(), fcov_val);
            }
        }
        if let Some(dd) = &self.data_diversity {
            obj.insert("data_diversity".into(), dd.snapshot());
        }
        Value::Object(obj)
    }
}

#[cfg(test)]
#[path = "feedback/tests.rs"]
pub(super) mod tests;
