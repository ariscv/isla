//! 流式发布 campaign 样本、差分证据与可重放的反馈记录。
use super::{corpus, CampaignSchedule, ClassIdentity, CorpusEntry, Directory, Schedule, ShadowSlots, Submission};
use crate::isarch::fuzz::{
    data_diversity::DataObservation,
    feedback::{self, Feature, FeedbackSelection, FeedbackState},
    io::{self, read_lines, write_json, JsonLines},
    platform::{observation::RunStatus, DifftestObservation},
    prior::SemanticPriorClass,
    report::{self, ReportWriter},
    Options, Oracle,
};
use crate::isarch::isa::Isa;
use isla_lib::executor::samples::Sample;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
    fs::File,
    path::Path,
    time::Instant,
};

pub(super) const RETIRE_UNOBSERVED_WARN_THRESHOLD: usize = 16;

#[derive(Default)]
struct OutcomeExecutionBucket {
    can_retire: bool,
    generated: usize,
    hardware_executed: usize,
    unobserved: usize,
    rejection_reasons: BTreeMap<String, usize>,
}

impl OutcomeExecutionBucket {
    fn top_rejection(&self) -> Option<(&str, usize)> {
        // BTreeMap 按原因升序遍历，min_by_key 在计数相同时保留首项。
        self.rejection_reasons
            .iter()
            .min_by_key(|&(_, count)| Reverse(*count))
            .map(|(reason, &count)| (reason.as_str(), count))
    }

    fn summary_json(&self) -> Value {
        let (reason, count) = self.top_rejection().map_or((None, 0), |(reason, count)| (Some(reason), count));
        json!({
            "generated":self.generated,"hardware_executed":self.hardware_executed,"unobserved":self.unobserved,
            "top_rejection_reason":reason,"top_rejection_count":count
        })
    }
}

#[derive(Default)]
pub(super) struct OutcomeExecutionStats {
    by_ctor: BTreeMap<String, OutcomeExecutionBucket>,
    warned_retire_unobserved: bool,
}

impl OutcomeExecutionStats {
    fn retire_totals(&self) -> OutcomeExecutionBucket {
        let mut totals = OutcomeExecutionBucket::default();
        for bucket in self.by_ctor.values().filter(|bucket| bucket.can_retire) {
            totals.generated += bucket.generated;
            totals.hardware_executed += bucket.hardware_executed;
            totals.unobserved += bucket.unobserved;
            for (reason, count) in &bucket.rejection_reasons {
                *totals.rejection_reasons.entry(reason.clone()).or_default() += count;
            }
        }
        totals
    }

    pub(super) fn record(&mut self, ctor: &str, can_retire: bool, status: &RunStatus) -> Option<String> {
        let bucket = self.by_ctor.entry(ctor.to_owned()).or_default();
        bucket.can_retire |= can_retire;
        bucket.generated += 1;
        match status {
            RunStatus::Completed => bucket.hardware_executed += 1,
            RunStatus::Unreplayable(reason) => {
                bucket.unobserved += 1;
                let reason = if reason.is_empty() { "<empty>" } else { reason.as_str() };
                *bucket.rejection_reasons.entry(reason.to_owned()).or_default() += 1;
            }
            RunStatus::Cancelled | RunStatus::InfraError(_) => (),
        }

        // 一旦有可退休结果完成执行，后续只需在停机时合并拦截原因。
        if self.warned_retire_unobserved
            || !bucket.can_retire
            || self.by_ctor.values().any(|bucket| bucket.can_retire && bucket.hardware_executed > 0)
        {
            return None;
        }
        let retire = self.retire_totals();
        if retire.generated < RETIRE_UNOBSERVED_WARN_THRESHOLD || retire.unobserved == 0 {
            return None;
        }
        self.warned_retire_unobserved = true;
        let ctors = self
            .by_ctor
            .iter()
            .filter(|(_, bucket)| bucket.can_retire && bucket.generated > 0)
            .map(|(ctor, _)| ctor.as_str())
            .collect::<Vec<_>>()
            .join("、");
        let (top_reason, top_count) = retire.top_rejection().expect("未观测样本缺少拦截原因");
        Some(format!(
            "[FUZZ_WARNING] 警告：已生成 {} 条可退休结果样本（{ctors}），但实际进入硬件执行为 0 条（{} 条 unobserved/unreplayable）；\
             Top 1 拦截原因：{top_reason}（{top_count} 条）。fuzz 可能未按预期在硬件上执行目标指令。",
            retire.generated, retire.unobserved
        ))
    }

    pub(super) fn summary_json(&self) -> Value {
        let mut by_ctor = serde_json::Map::new();
        for (ctor, bucket) in &self.by_ctor {
            let mut summary = bucket.summary_json();
            summary["can_retire"] = json!(bucket.can_retire);
            by_ctor.insert(ctor.clone(), summary);
        }
        json!({"by_ctor":by_ctor,"retire":self.retire_totals().summary_json()})
    }
}

#[derive(Default)]
pub(super) struct DifftestResults {
    attempts: usize,
    findings: usize,
    groups: BTreeMap<String, Value>,
    root_cause_groups: BTreeMap<String, Value>,
    rewarded: BTreeSet<String>,
    pub(super) rules: BTreeMap<String, usize>,
    agree: usize,
    infrastructure: usize,
    unreplayable: usize,
    cancelled: usize,
    pub(super) filtered: usize,
    duplicate_unknown: usize,
    allowed_mismatches: usize,
    known_bugs: usize,
    new_disagreements: usize,
}

impl DifftestResults {
    pub(super) fn record_finding(&mut self, finding: &Value) {
        self.findings += 1;
        let category = finding["mismatch_category"].as_str().expect("三方判定缺少差分分类");
        match category {
            "allowed_mismatch" => self.allowed_mismatches += 1,
            "known_bug" => self.known_bugs += 1,
            "unknown" => (),
            category => panic!("未知差分分类：{category}"),
        }
        if let Some(rule_id) = finding["rule_id"].as_str() {
            *self.rules.entry(rule_id.into()).or_default() += 1;
        }
        if finding["filtered"] == true {
            self.filtered += 1;
        } else if category == "unknown" && finding["duplicate"] == true {
            self.duplicate_unknown += 1;
        }
        match finding["observation"]["status"]["kind"].as_str().expect("差分观测缺少运行状态") {
            "infra_error" => self.infrastructure += 1,
            "unreplayable" => self.unreplayable += 1,
            "cancelled" => self.cancelled += 1,
            "completed" => (),
            kind => panic!("未知差分运行状态：{kind}"),
        }
    }

    pub(super) fn write_summary(&self, output: &Path) {
        write_json(
            &output.join("findings-summary.json"),
            &json!({"attempts":self.attempts,"executed":self.attempts-self.infrastructure-self.unreplayable-self.cancelled,"agree":self.agree,
                "mismatch":self.findings-self.infrastructure-self.unreplayable-self.cancelled,
                "filtered":self.filtered,"duplicate_unknown":self.duplicate_unknown,
                "allowed_mismatches":self.allowed_mismatches,"known_bugs":self.known_bugs,
                "new_disagreements":self.new_disagreements,
                "infrastructure_failures":self.infrastructure,"unreplayable":self.unreplayable,"cancelled":self.cancelled,
                "rule_counts":self.rules,
                "groups":self.groups.values().collect::<Vec<_>>(),
                "root_cause_groups":self.root_cause_groups.values().collect::<Vec<_>>() }),
        );
    }

    fn classify(
        &mut self,
        observation: &DifftestObservation,
        identity: &Value,
        index: usize,
    ) -> (Value, Option<Value>, bool) {
        let observed = report::difftest_observation(&serde_json::to_value(observation).unwrap());
        let finding = super::super::oracle::ThreeWayOracle.compare(observation);
        self.group(observed, finding, identity, index)
    }

    fn group(
        &mut self,
        mut observed: Value,
        mut finding: Option<Value>,
        identity: &Value,
        index: usize,
    ) -> (Value, Option<Value>, bool) {
        self.attempts += 1;
        let mut new = false;
        if let Some(finding) = &mut finding {
            finding["sample_id"] = json!(index);
            report::group_finding(&mut self.groups, finding, identity, index);
            if observed["status"]["kind"] == "completed" {
                let root = &observed["mismatch"]["group_key"];
                assert!(root.is_object(), "差分分歧必须带根因键");
                let target = json!({"clause_id":identity["clause_id"],"root_cause":root});
                let key = io::canonical_json(&target);
                let group = self.root_cause_groups.entry(key.clone()).or_insert_with(|| {
                    json!({"key":root,"clause_id":identity["clause_id"],"count":0,"filtered_samples":0,"representative":index})
                });
                group["count"] = json!(group["count"].as_u64().unwrap() + 1);
                let filtered = finding["filtered"] == true;
                group["filtered_samples"] = json!(group["filtered_samples"].as_u64().unwrap() + u64::from(filtered));
                new = !filtered && finding["mismatch_category"] == "unknown" && self.rewarded.insert(key);
                self.new_disagreements += usize::from(new);
            }
            observed["classification"] = finding["classification"].clone();
            observed["duplicate_of"] = finding["duplicate_of"].clone();
            self.record_finding(finding);
        } else {
            self.agree += 1;
        }
        (observed, finding, new)
    }
}

mod journal;
pub(in crate::isarch::fuzz) use journal::recover_history;
use journal::{Journal, PointTable, JOURNAL};

#[derive(Default, Deserialize, Serialize)]
struct FeedbackRecord {
    #[serde(skip_serializing_if = "Option::is_none")]
    sample_id: Option<u64>,
    // 已接纳窗口再次执行时的增量，首次接纳的信用随语料接纳记录持久化。
    #[serde(default, skip_serializing_if = "Option::is_none")]
    chain_gain: Option<(u64, usize)>,
    // 仅旧提交保存完整输出行和覆盖点名称。
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    rows: BTreeMap<String, (u64, String)>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    stream_ends: BTreeMap<String, u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    rows_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    point_baseline: Vec<(u32, u64)>,
    // Some([]) 表示确实有覆盖观测且没有新增或变更，None 表示没有观测或本条建立基线。
    #[serde(skip_serializing_if = "Option::is_none")]
    point_set: Option<Vec<(u32, u64)>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    point_drop: Vec<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    model: Option<Feature>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    data_obs: Option<DataObservation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    points: Option<BTreeMap<String, u64>>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    perf: BTreeMap<String, u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    dag_payload_classes: Option<Vec<crate::isarch::fuzz::dag_coverage::DagClassKey>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    difftest: Option<RecordedFinding>,
}

#[derive(Deserialize, Serialize)]
struct RecordedFinding {
    index: usize,
    identity: Value,
    observation: Value,
    finding: Option<Value>,
}

impl RecordedFinding {
    // 阶段一的日志使用差分分桶和基础设施标记，恢复时转换为统一运行状态。
    fn restore(&self) -> (Value, Option<Value>) {
        let mut observation = self.observation.clone();
        let mut finding = self.finding.clone();
        if observation.get("status").is_none() {
            let reason = observation["reason"].as_str().unwrap_or("").to_owned();
            let status = match observation["bucket"].as_str().expect("历史差分缺少分桶") {
                "cancelled" => RunStatus::Cancelled,
                "outside-common-ram" | "unreplayable" => RunStatus::Unreplayable(reason),
                _ if finding.as_ref().is_some_and(|row| row["infrastructure"] == true) => RunStatus::InfraError(reason),
                _ => RunStatus::Completed,
            };
            observation["status"] = serde_json::to_value(status).unwrap();
            if let Some(finding) = &mut finding {
                finding["observation"]["status"] = observation["status"].clone();
            }
            if observation["mismatch"]["root_cause_key"].is_object() {
                observation["mismatch"]["group_key"] = observation["mismatch"]["root_cause_key"].clone();
            }
        }
        (observation, finding)
    }
}

const CORPUS: &str = "corpus.jsonl";
const HW_ONLY_CORPUS: &str = "hardware-only-corpus.jsonl";
const ADMISSIONS: &str = "corpus-added.jsonl";
const STREAMS: &[&str] = &[
    CORPUS,
    HW_ONLY_CORPUS,
    ADMISSIONS,
    "feedback-observations.jsonl",
    "difftest-results.jsonl",
    "findings.jsonl",
    "hardware-timing.jsonl",
    "schedule-scores.jsonl",
];

pub(super) struct CampaignOutput<'a> {
    directory: &'a Directory,
    replay_isa: Option<&'a dyn Isa>,
    selection: FeedbackSelection,
    report: ReportWriter<'a>,
    journal: Journal,
    hardware: DifftestResults,
    outcome_execution: OutcomeExecutionStats,
    pub(super) stages: super::timing::Stages,
    pub(super) campaign_started: Instant,
    pub(super) attempts: usize,
    pub(super) certified: usize,
    last_emitted_scores: Option<Vec<f64>>,
    last_prior_weights: [f64; SemanticPriorClass::COUNT],
    dag_cov_live: Option<std::sync::Arc<std::sync::Mutex<(crate::isarch::fuzz::dag_coverage::DagCoverageReport, u64)>>>,
    feedback_diagnostics: Option<Value>,
}

impl<'a> CampaignOutput<'a> {
    pub(super) fn attach_dag_cov_live(
        &mut self,
        live: std::sync::Arc<std::sync::Mutex<(crate::isarch::fuzz::dag_coverage::DagCoverageReport, u64)>>,
    ) {
        self.dag_cov_live = Some(live);
    }
    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn open(
        options: &'a Options,
        isa: Option<&'a dyn Isa>,
        directory: &'a Directory,
        corpus: &[Sample],
        classes: &[ClassIdentity],
        feedback: FeedbackState,
        selection: &FeedbackSelection,
        history: (Option<&Path>, bool),
        campaign_started: Instant,
        shadow_enabled: bool,
    ) -> (Self, Schedule, Option<u64>) {
        let empty_chains = BTreeMap::new();
        Self::open_with_dag_coverage(
            options,
            isa,
            directory,
            corpus,
            classes,
            feedback,
            selection,
            history,
            campaign_started,
            shadow_enabled,
            crate::isarch::fuzz::dag_coverage::DagCoverageTracker::default(),
            &empty_chains,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn open_with_dag_coverage(
        options: &'a Options,
        isa: Option<&'a dyn Isa>,
        directory: &'a Directory,
        corpus: &[Sample],
        classes: &[ClassIdentity],
        mut feedback: FeedbackState,
        selection: &FeedbackSelection,
        (source_dir, resume): (Option<&Path>, bool),
        campaign_started: Instant,
        shadow_enabled: bool,
        mut dag_coverage: crate::isarch::fuzz::dag_coverage::DagCoverageTracker,
        initial_chain_classes: &BTreeMap<u64, Vec<crate::isarch::fuzz::dag_coverage::DagClassKey>>,
    ) -> (Self, Schedule, Option<u64>) {
        let admissions = source_dir.map(|source| read_lines::<Value>(&source.join(ADMISSIONS)).collect::<Vec<_>>());
        let mut origins = BTreeMap::new();
        if let Some(admissions) = &admissions {
            for row in admissions {
                let id = row["sample_id"].as_u64().expect("语料接纳缺少样本编号");
                let origin = match row["origin"].as_str().unwrap() {
                    "novel" => "novel",
                    "known_bug_seed" => "known_bug_seed",
                    "lazy_seed" => "lazy_seed",
                    value => panic!("未知语料来源：{value}"),
                };
                let input_id = row["input_id"].as_str().expect("语料接纳缺少语料标识");
                assert!(
                    origins
                        .insert(id, (origin, input_id, row["chain_credit"].as_u64().unwrap_or(0) as usize))
                        .is_none(),
                    "语料接纳重复记录样本 {id}"
                );
            }
        }
        let journal_model_ids: BTreeSet<u64> = source_dir
            .map(|source| {
                read_lines::<FeedbackRecord>(&source.join(JOURNAL))
                    .into_iter()
                    .filter_map(|record| record.model.as_ref().and(record.sample_id))
                    .collect()
            })
            .unwrap_or_default();
        let replay_isa = options.difftest.as_ref().map(|selection| selection.platform.isa());
        let mut entries = classes.iter().map(|_| Vec::new()).collect::<Vec<_>>();
        let mut initial_class_priors = vec![SemanticPriorClass::PlainAlu; classes.len()];
        for sample in corpus {
            let identity = directory.entry_identity(sample.sample_id);
            let index = classes.binary_search(identity).unwrap();
            let replayed_model = journal_model_ids.contains(&sample.sample_id);
            let mut extracted_feat = None;
            if feedback.model.is_some() {
                let feat = feedback::extract(sample, identity, isa.expect("模型覆盖需要指令集实现"));
                if !replayed_model {
                    if let Some(model) = feedback.model.as_mut() {
                        use feedback::FeedbackSource;
                        model.record(&feat);
                    }
                    if let Some(fcov) = feedback.fcov_isa.as_mut() {
                        let _ = fcov.record_feature(&feat);
                    }
                }
                extracted_feat = Some(feat);
            }
            if let Some(dd) = feedback.data_diversity.as_mut() {
                let obs = DataObservation::from_sample(sample);
                let _ = dd.record_observation(&obs);
            }
            let sample_prior = SemanticPriorClass::classify_sample(sample, extracted_feat.as_ref(), isa);
            initial_class_priors[index] = initial_class_priors[index].combine(sample_prior);
            let (origin, input_id, credit) = origins.get(&sample.sample_id).map_or_else(
                || ("initial", format!("initial:{}", sample.sample_id), 0),
                |&(origin, input_id, credit)| (origin, input_id.to_owned(), credit),
            );
            let slots =
                if shadow_enabled { ShadowSlots::inspect(sample, replay_isa) } else { ShadowSlots::Unreplayable };
            let smt_parent_eligible = !super::is_hardware_only_sample(sample);
            let mut entry = CorpusEntry::new(sample.clone(), input_id, origin, slots, smt_parent_eligible);
            if let Some(feat) = &extracted_feat {
                entry.context = feat.context.clone();
            }
            if let Some(chain_steps) = initial_chain_classes.get(&sample.sample_id) {
                entry.chain_step_classes = chain_steps.clone();
            }
            let payload_classes = entry.payload_classes(identity);
            dag_coverage.record_testcase(&payload_classes);
            if sample.shadow.as_ref().is_some_and(|spec| spec.chain_is_certified()) {
                entry.chain_credit = credit;
            }
            entries[index].push(entry);
        }
        #[cfg(feature = "fuzz-drvfuzz")]
        let drvfuzz_weighted = options.drvfuzz_mode.is_only();
        #[cfg(not(feature = "fuzz-drvfuzz"))]
        let drvfuzz_weighted = false;
        #[cfg(feature = "fuzz-divefuzz")]
        let divefuzz_weighted = options.divefuzz_mode.is_only();
        #[cfg(not(feature = "fuzz-divefuzz"))]
        let divefuzz_weighted = false;
        #[cfg(feature = "fuzz-simfuzz")]
        let simfuzz_weighted = options.simfuzz_mode.is_only();
        #[cfg(not(feature = "fuzz-simfuzz"))]
        let simfuzz_weighted = false;
        let mut state = Schedule::new(
            entries,
            feedback,
            selection != &FeedbackSelection::None
                || drvfuzz_weighted
                || divefuzz_weighted
                || simfuzz_weighted
                || options.effective_path_jump_mode().is_dag_guided()
                || options.effective_prior_table(),
            Instant::now(),
        );
        state.dag_guided_sched = options.effective_path_jump_mode().is_dag_guided();
        state.class_priors = initial_class_priors;
        state.prior_tracker.set_enabled(options.effective_prior_table());
        state.init_classes(classes, directory);
        state.dag_coverage = dag_coverage;
        #[cfg(feature = "fuzz-drvfuzz")]
        {
            state.drvfuzz_mode = options.drvfuzz_mode;
        }
        #[cfg(feature = "fuzz-divefuzz")]
        {
            state.divefuzz_mode = options.divefuzz_mode;
        }
        #[cfg(feature = "fuzz-mab")]
        {
            state.mab = crate::isarch::fuzz::mab::MabScheduler::new(options.mab_mode, options.random_seed);
        }
        #[cfg(feature = "fuzz-simfuzz")]
        {
            state.simfuzz_mode = options.simfuzz_mode;
        }
        let mut output = Self {
            directory,
            replay_isa,
            selection: selection.clone(),
            report: ReportWriter::new(options, isa, directory, resume),
            journal: Journal::open(&options.output, resume),
            hardware: DifftestResults {
                rules: options
                    .difftest
                    .as_ref()
                    .into_iter()
                    .flat_map(super::Selection::rule_ids)
                    .map(|rule| (rule, 0))
                    .collect(),
                ..DifftestResults::default()
            },
            outcome_execution: Default::default(),
            stages: Default::default(),
            campaign_started,
            attempts: 0,
            certified: 0,
            last_emitted_scores: None,
            last_prior_weights: [0.0; SemanticPriorClass::COUNT],
            dag_cov_live: None,
            feedback_diagnostics: None,
        };

        let mut checkpoint = false;
        let mut journal_max = None;
        let mut history_max = None;
        if let Some(source) = source_dir {
            if !resume {
                let kept_ids: BTreeSet<u64> = corpus.iter().map(|sample| sample.sample_id).collect();
                for row in admissions.as_ref().unwrap() {
                    if row["sample_id"].as_u64().is_some_and(|id| kept_ids.contains(&id)) {
                        output.journal.streams.get_mut(ADMISSIONS).unwrap().record(row);
                    }
                }
                history_max = report::recorded_max_sample_id(source, &source.join("difftest"));
            }
            let mut journal_entries: BTreeMap<_, _> =
                state.entries.iter_mut().flatten().map(|entry| (entry.sample.sample_id, entry)).collect();
            let mut table = PointTable::load(source);
            for mut record in read_lines::<FeedbackRecord>(&source.join(JOURNAL)) {
                if record.is_checkpoint() {
                    checkpoint = true;
                    continue;
                }
                let points = table.decode(&mut record);
                journal_max = journal_max.max(record.sample_id);
                if let Some((id, gain)) = record.chain_gain {
                    if let Some(entry) = journal_entries.get_mut(&id) {
                        if entry.sample.shadow.as_ref().is_some_and(|s| s.chain_is_certified()) {
                            entry.chain_credit = entry.chain_credit.saturating_add(gain);
                        }
                    }
                }
                if let (Some(id), Some(model)) = (record.sample_id, record.model.as_mut()) {
                    if let Some(entry) = journal_entries.get_mut(&id) {
                        if !model.context.is_empty() {
                            entry.context = model.context.clone();
                        } else if !entry.context.is_empty() {
                            model.context = entry.context.clone();
                        }
                    }
                }
                let saved_path = record
                    .difftest
                    .as_ref()
                    .and_then(|saved| serde_json::from_value::<ClassIdentity>(saved.identity.clone()).ok());
                let saved_path_key = saved_path.as_ref().map(ClassIdentity::path_key);
                state.feedback.record_observation_with_data(
                    record.model.as_ref(),
                    record.data_obs.as_ref(),
                    saved_path_key,
                    points.as_ref(),
                    Some(&record.perf),
                );
                let mut restored_difftest_completed = false;
                if let Some(saved) = &record.difftest {
                    journal_max = journal_max.max(Some(saved.index as u64));
                    let (observation, finding) = saved.restore();
                    restored_difftest_completed = observation["status"]["kind"] == "completed";
                    let (_, finding, _) = output.hardware.group(observation, finding, &saved.identity, saved.index);
                    if !saved.identity.is_null() {
                        let identity = serde_json::from_value(saved.identity.clone()).unwrap();
                        if let Ok(index) = classes.binary_search(&identity) {
                            update_class_findings(&mut state.findings[index], finding.as_ref());
                        }
                    }
                }
                if let Some(payload_classes) = &record.dag_payload_classes {
                    // 新版日志显式记录本次有效点亮的 payload 类（未完成执行记录为空列表），原地去重无额外缓存。
                    state.dag_coverage.record_testcase(payload_classes);
                } else if record.difftest.is_some() {
                    // 旧版差分日志：仅对已完成观测恢复主指令类，绝不点亮超时/取消/不可重放条目。
                    if restored_difftest_completed {
                        if let Some(id) = &saved_path {
                            state
                                .dag_coverage
                                .record_class(&crate::isarch::fuzz::dag_coverage::DagClassKey::from_class_identity(id));
                        }
                    }
                } else if let Some(model_feat) = &record.model {
                    // 旧版纯模型日志：复用模型观测中的主指令类身份。
                    state.dag_coverage.record_class(
                        &crate::isarch::fuzz::dag_coverage::DagClassKey::from_class_identity(&model_feat.identity),
                    );
                }
                if !resume {
                    // 新目录导入语料和反馈状态，样本输出位置属于原目录。
                    record.rows.clear();
                    record.stream_ends.clear();
                    record.rows_sha256 = None;
                    record.perf.retain(|_, value| *value != 0);
                    output.journal.import(record, points.as_ref());
                }
            }
            if resume {
                output.journal.table = table;
            }
        }
        if !resume {
            if history_max > journal_max {
                output.journal.import(FeedbackRecord { sample_id: history_max, ..FeedbackRecord::default() }, None);
            }
            output.journal.streams.get_mut(ADMISSIONS).unwrap().sync();
            let path = options.output.join(CORPUS);
            let pending = io::temporary_path(&path);
            io::write_lines(&pending, corpus);
            let file = File::open(&pending).unwrap();
            file.sync_data().unwrap();
            output.journal.checkpoint(&options.output);
            std::fs::rename(pending, &path).expect("发布初始语料失败");
            File::open(&options.output).unwrap().sync_all().unwrap();
            output.journal.streams.insert(CORPUS, JsonLines::open(&path, true));
        } else if !checkpoint {
            // 旧目录升级时也要保护首条新提交之前的语料和未参与过提交的流。
            output.journal.checkpoint(&options.output);
            File::open(&options.output).unwrap().sync_all().unwrap();
        }
        // 历史记录恢复属于启动阶段，停滞计时从恢复完成后开始。
        state.progress.last_progress = Instant::now();
        (output, state, history_max.max(journal_max))
    }

    pub(super) fn reset_campaign_started(&mut self, started: Instant) {
        self.campaign_started = started;
    }

    pub(super) fn record(
        &mut self,
        options: &Options,
        classes: &[ClassIdentity],
        schedule: &CampaignSchedule,
        submission: Submission,
        result: Option<super::ExecutionResult>,
    ) {
        let started = Instant::now();
        let Submission { mut input, cluster_id, reservation } = submission;
        // 纯模型模式按模型试验计数。差分模式只接受取得完整观测的结果。
        let effective = match &result {
            Some(result) => {
                self.stages.execute_test.record(result.execution_time);
                result.observation.status == RunStatus::Completed
            }
            None => options.difftest.is_none(),
        };
        let PreparedFields {
            model,
            points,
            mut perf,
            observed,
            finding,
            new_bug,
            cancelled,
            dut_cpu_secs,
            dut_cpu_percent,
        } = self.feedback_inputs(&input, result);
        let index = input.sample.sample_id as usize;
        let identity = input
            .judged
            .as_ref()
            .filter(|_| !input.hardware_only)
            .map(|row| self.directory.identity(&options.scenario, row));
        let static_actual_class = identity.as_ref().and_then(|class| classes.binary_search(class).ok());
        let regression = finding.as_ref().is_some_and(|finding| {
            finding["mismatch_category"] == "known_bug" && finding["known_bug_policy"] == "seed"
        });
        let known = finding.as_ref().is_some_and(|finding| finding["mismatch_category"] == "known_bug");
        let finding_reward = new_bug && options.feedback != FeedbackSelection::None;
        #[cfg(feature = "fuzz-drvfuzz")]
        let drvfuzz_active = options.drvfuzz_mode.is_enabled();
        #[cfg(not(feature = "fuzz-drvfuzz"))]
        let drvfuzz_active = false;
        #[cfg(feature = "fuzz-divefuzz")]
        let divefuzz_active = options.divefuzz_mode.is_enabled();
        #[cfg(not(feature = "fuzz-divefuzz"))]
        let divefuzz_active = false;
        #[cfg(feature = "fuzz-simfuzz")]
        let simfuzz_active = options.simfuzz_mode.is_enabled();
        #[cfg(not(feature = "fuzz-simfuzz"))]
        let simfuzz_active = false;
        let path_jump_active = options.effective_path_jump_mode().is_enabled();
        let lazy_prestate = schedule.state.lock().unwrap().lazy_prestate;
        let dynamic_classes_enabled = path_jump_active || lazy_prestate;
        let dut_perf_ready = self.selection.enabled("dut_native_perf") && !perf.is_empty();
        let data_div_ready =
            self.selection.enabled("data_diversity") && (input.judged.is_some() || input.hardware_only);
        let can_admit = regression
            || (!known
                && (model.is_some()
                    || data_div_ready
                    || points.is_some()
                    || dut_perf_ready
                    || finding_reward
                    || drvfuzz_active
                    || divefuzz_active
                    || simfuzz_active
                    || dynamic_classes_enabled));
        let mut certified_sample = if input.hardware_only {
            None
        } else {
            input
                .certificate
                .as_ref()
                .filter(|_| (static_actual_class.is_some() || dynamic_classes_enabled) && can_admit && effective)
                .map(|row| {
                    let mut sample = input
                        .judged_sample
                        .clone()
                        .unwrap_or_else(|| serde_json::from_value::<Sample>(row["sample"].clone()).unwrap());
                    if sample.shadow.as_ref().is_some_and(|s| s.is_chained()) {
                        assert!(input.sample.shadow.as_ref().is_some_and(|s| {
                            s.is_chained()
                                && s.main_certified
                                && s.chain_certified
                                && s.actual_certified
                                && (self.replay_isa.is_none() || s.installed)
                        }));
                        sample.shadow.clone_from(&input.sample.shadow);
                    }
                    let key = corpus::input_key(&sample);
                    (sample, key)
                })
        };
        let hw_only_class = input.parent_entry.filter(|_| input.hardware_only).map(|(p, _)| p);
        let hw_only_sample = (hw_only_class.is_some() && can_admit && effective)
            .then(|| (input.sample.clone(), corpus::input_key(&input.sample)));

        let finding_ok =
            finding.as_ref().is_none_or(|finding| finding["filtered"] != true && finding["duplicate"] != true);
        let pre_data_obs = (effective && finding_ok && self.selection.enabled("data_diversity")).then(|| {
            let sample_for_obs = certified_sample.as_ref().map(|(s, _)| s).unwrap_or(&input.sample);
            DataObservation::from_sample(sample_for_obs)
        });

        let mut chain_gain = None;
        let (added, shadow_inspect, new_coverage, mut scores, data_obs, dag_payload_classes) = {
            let mut state = schedule.state.lock().unwrap();
            let mut was_new_dynamic_class = false;
            let actual_class = if dynamic_classes_enabled {
                identity.as_ref().and_then(|id| {
                    if effective && options.target_scope.matches_clause(&id.clause_id) {
                        let (idx, newly_registered) = state.ensure_class(id);
                        was_new_dynamic_class = newly_registered;
                        Some(idx)
                    } else {
                        state.class_index.get(id).copied()
                    }
                })
            } else {
                static_actual_class
            };
            if let Some(class) = actual_class.filter(|_| dynamic_classes_enabled && !input.hardware_only) {
                let id = state.class_ids[class];
                input.sample.class_id = Some(id);
                for row in [&mut input.judged, &mut input.certificate].into_iter().flatten() {
                    row["sample"]["class_id"] = json!(id);
                }
                if let Some((sample, _)) = &mut certified_sample {
                    sample.class_id = Some(id);
                }
            }
            let certified_row = input.judged.as_ref().filter(|_| !input.hardware_only);
            #[cfg(any(feature = "fuzz-divefuzz", feature = "fuzz-simfuzz"))]
            let tracker_class = actual_class.or(hw_only_class);
            let mut dag_payload_classes = Vec::new();
            if effective {
                if let Some(id) = &identity {
                    if let Some(&pidx) = state.path_key_to_idx.get(&(id.clause_id.clone(), id.path_signature)) {
                        state.path_hits[pidx] += 1;
                        if input.record["operator"] != "lazy_prestate" {
                            state.path_mutant_hits[pidx] += 1;
                        }
                    }
                }
                dag_payload_classes = crate::isarch::fuzz::dag_coverage::collect_payload_classes(
                    identity.as_ref(),
                    &input.payload_chain_classes,
                );
                if !dag_payload_classes.is_empty() {
                    state.dag_coverage.record_testcase(&dag_payload_classes);
                }
            }
            let path_key = identity
                .as_ref()
                .map(ClassIdentity::path_key)
                .or_else(|| model.as_ref().map(|m| m.identity.path_key()));
            let sample_for_obs = certified_sample.as_ref().map(|(s, _)| s).unwrap_or(&input.sample);
            let data_obs = pre_data_obs.filter(|_| state.feedback.data_diversity.is_some());
            let outcome = state.feedback.record_observation_with_data(
                model.as_ref(),
                data_obs.as_ref(),
                path_key,
                points.as_ref(),
                Some(&perf),
            );
            #[allow(unused_mut)]
            let mut new_coverage = outcome.admission_novelty;
            #[cfg(feature = "fuzz-drvfuzz")]
            if options.drvfuzz_mode.is_enabled() && effective {
                if let Some(isa) = self.replay_isa {
                    let states = {
                        let parent_sample = input
                            .parent_entry
                            .and_then(|(p, e)| state.entries.get(p).and_then(|v| v.get(e)))
                            .map(|entry| entry.sample.as_ref());
                        crate::isarch::fuzz::drvfuzz::label_sample_sequence(&input.sample, parent_sample, isa)
                    };
                    let drv_novel = state.drvfuzz_transitions.record_states(&states);
                    new_coverage = options.drvfuzz_mode.combine_novelty(new_coverage, drv_novel);
                }
            }
            #[cfg(feature = "fuzz-divefuzz")]
            let divefuzz_novel = if options.divefuzz_mode.is_enabled() && effective {
                let outcome = state.divefuzz_cache.observe(
                    &input.sample,
                    certified_row,
                    observed.as_ref(),
                    tracker_class,
                    input.parent_entry,
                );
                if options.divefuzz_mode.is_only() {
                    new_coverage = outcome.novel_hashes;
                } else {
                    new_coverage += outcome.novel_hashes;
                }
                outcome.novel_hashes
            } else {
                0
            };
            #[cfg(feature = "fuzz-simfuzz")]
            let simfuzz_novel = if options.simfuzz_mode.is_enabled() && effective {
                if let Some(isa) = self.replay_isa {
                    let outcome = state.simfuzz_tracker.observe(&input.sample, tracker_class, isa);
                    new_coverage = options.simfuzz_mode.combine_novelty(new_coverage, outcome.novel);
                    outcome.novel
                } else {
                    0
                }
            } else {
                0
            };
            #[cfg(feature = "fuzz-mab")]
            if options.mab_mode.is_enabled() && effective {
                if let Some(arm) = input.mab_arm {
                    state.mab.update(arm, new_coverage != 0, new_bug);
                }
            }
            if let Some((parent, _)) = input.parent_entry {
                state.record_class_attempt_completed(parent);
            }
            if let Some(class) = actual_class {
                state.hits[class] += usize::from(effective);
                if effective {
                    state.record_class_vector_gain(class, &outcome.vector_gain, new_bug);
                    if state.prior_tracker.is_enabled() {
                        let sample_prior =
                            SemanticPriorClass::classify_sample(sample_for_obs, model.as_ref(), self.replay_isa);
                        if let Some(slot) = state.class_priors.get_mut(class) {
                            *slot = slot.combine(sample_prior);
                        }
                        let marginal_gain = if new_bug { 3.0 } else { 0.0 } + if new_coverage != 0 { 1.0 } else { 0.0 };
                        let cat = state.class_priors.get(class).copied().unwrap_or_default();
                        state.prior_tracker.record(cat, marginal_gain);
                    }
                }
                if effective
                    && state.weighted.is_none()
                    && !classes.is_empty()
                    && options.budget.is_some_and(|budget| state.hits[class] == budget.div_ceil(classes.len()))
                {
                    state.rounds.needs_refresh = true;
                }
                update_class_findings(&mut state.findings[class], finding.as_ref());
            }
            if let Some((parent, entry)) =
                input.parent_entry.filter(|_| (certified_row.is_some() || input.hardware_only) && effective)
            {
                let entry = &mut state.entries[parent][entry];
                entry.children_executed += 1;
                entry.children_novel_buckets += new_coverage;
                for (dst, &gain) in entry.children_vector_gain.iter_mut().zip(&outcome.vector_gain) {
                    *dst += gain;
                }
                entry.children_known_bugs += usize::from(known);
                entry.children_new_disagreements += usize::from(new_bug);
                if new_coverage != 0 || new_bug || was_new_dynamic_class {
                    entry.stale_near_streak = 0;
                } else if input.record["operator"] == "near_jump" {
                    entry.stale_near_streak = entry.stale_near_streak.saturating_add(1);
                }
            }
            if new_coverage != 0 {
                if let (Some(class), Some((sample, key))) = (actual_class, &certified_sample) {
                    if sample.shadow.as_ref().is_some_and(|spec| spec.chain_is_certified()) && state.keys.contains(key)
                    {
                        let (dead, limit, prepend_enabled) =
                            (state.dead_enabled, state.chain_limit, state.prepend_enabled);
                        if let Some(entry) = state.entries[class].iter_mut().find(|e| {
                            corpus::input_key(&e.sample) == *key
                                && e.sample.shadow.as_ref().is_some_and(|spec| spec.chain_is_certified())
                        }) {
                            entry.chain_credit = entry.chain_credit.saturating_add(new_coverage);
                            entry.configure_shadow(dead, limit, self.replay_isa);
                            chain_gain = Some((entry.sample.sample_id, new_coverage));
                            if options.control_percent < 100
                                && (entry.forward_chain_available || (prepend_enabled && entry.chain_available))
                            {
                                state.rounds.active[class] = true;
                            }
                        }
                    }
                }
            }
            let credible = !known && (new_coverage != 0 || finding_reward);
            let mut shadow_inspect = None;
            let added = actual_class
                .or(hw_only_class)
                .filter(|&class| {
                    let dynamic_unseeded = !input.hardware_only
                        && dynamic_classes_enabled
                        && !known
                        && class >= state.initial_classes_len
                        && state.entries[class].is_empty();
                    (regression || credible || dynamic_unseeded)
                        && effective
                        && (certified_sample.is_some() || hw_only_sample.is_some())
                })
                .and_then(|class| {
                    let ((sample, key), is_hw_only) = if input.hardware_only {
                        (hw_only_sample.as_ref().expect("硬件专用样本必须有效"), true)
                    } else {
                        (certified_sample.as_ref().expect("新增正式语料必须先认证"), false)
                    };
                    state.keys.insert(*key).then(|| {
                        let origin = if regression {
                            "known_bug_seed"
                        } else if input.record["operator"] == "lazy_prestate" {
                            "lazy_seed"
                        } else {
                            "novel"
                        };
                        let id = format!("mutant:{index}");
                        let parent_smt_eligible = input
                            .parent_entry
                            .and_then(|(p, e)| state.entries.get(p).and_then(|v| v.get(e)))
                            .is_some_and(|entry| entry.smt_parent_eligible);
                        let smt_parent_eligible = !is_hw_only
                            && (input.record["actual_certified"] == true
                                || (input.record["operator"] == "S" && parent_smt_eligible))
                            && !super::is_hardware_only_sample(sample);
                        let mut new_entry = CorpusEntry::admitted(
                            sample.clone(),
                            id.clone(),
                            origin,
                            smt_parent_eligible,
                            new_coverage,
                            &input.payload_chain_classes,
                        );
                        if let Some(feat) = &model {
                            new_entry.context = feat.context.clone();
                        }
                        new_entry.configure_shadow(state.dead_enabled, state.chain_limit, self.replay_isa);
                        new_entry.born_from_near = input.record["operator"] == "near_jump";
                        let entry_idx = state.entries[class].len();
                        state.entries[class].push(new_entry);
                        if !is_hw_only && state.shadow_enabled {
                            shadow_inspect = Some((class, entry_idx));
                        }
                        if options.control_percent < 100 {
                            state.rounds.active[class] = true;
                        }
                        if !is_hw_only && class >= state.initial_classes_len {
                            state.dynamic_classes_admitted.insert(class);
                        }
                        if is_hw_only {
                            state.hw_only_admitted += 1;
                        } else {
                            state.admitted += 1;
                        }
                        #[cfg(feature = "fuzz-divefuzz")]
                        if divefuzz_novel > 0 {
                            state.divefuzz_cache.record_admitted();
                        }
                        #[cfg(feature = "fuzz-simfuzz")]
                        if simfuzz_novel > 0 {
                            state.simfuzz_tracker.record_admitted();
                        }
                        (sample.clone(), id, origin, is_hw_only)
                    })
                });
            let prev_round = state.rounds.completed;
            if effective {
                if let Some(class) = cluster_id {
                    state.rounds.complete(class);
                }
                state.progress.record(new_coverage != 0, new_bug, Instant::now());
            } else if !cancelled {
                state.progress.invalid_attempt();
            }
            let prior_weights_shifted = effective
                && state.prior_tracker.is_enabled()
                && SemanticPriorClass::ALL.iter().any(|&c| {
                    let curr = state.prior_tracker.weight(c);
                    let prev = self.last_prior_weights[c.index()];
                    prev <= 0.0 || (curr - prev).abs() > prev.abs() * 0.05
                });
            let global_score_changed = state.rounds.completed != prev_round
                || was_new_dynamic_class
                || prior_weights_shifted
                || (new_coverage != 0 && state.feedback.mode.is_vector())
                || (new_coverage != 0 && state.feedback.model.is_some())
                || model.as_ref().is_some_and(|m| !m.context.is_empty());
            if global_score_changed {
                if state.prior_tracker.is_enabled() {
                    for c in SemanticPriorClass::ALL {
                        self.last_prior_weights[c.index()] = state.prior_tracker.weight(c);
                    }
                }
                state.update_scores(classes);
            } else {
                if let Some(class) = actual_class {
                    if state.dag_guided_sched && !state.classes.is_empty() {
                        for sibling in state.targets_for_class(class) {
                            state.update_class_score(sibling, classes);
                        }
                    } else {
                        state.update_class_score(class, classes);
                    }
                }
                if let Some((parent, _)) = input.parent_entry {
                    if Some(parent) != actual_class {
                        state.update_class_score(parent, classes);
                    }
                }
            }
            let emit_scores = added.is_some()
                || new_coverage != 0
                || new_bug
                || was_new_dynamic_class
                || state.rounds.completed != prev_round
                || (self.attempts & 15) == 0;
            let scores = state.weighted.as_ref().filter(|_| emit_scores).and_then(|scheduler| {
                if self.last_emitted_scores.as_ref() != Some(&scheduler.scores) {
                    Some(scheduler.scores.clone())
                } else {
                    None
                }
            });
            if let Some(live) = &self.dag_cov_live {
                *live.lock().unwrap_or_else(|e| e.into_inner()) =
                    (state.dag_coverage.report(), state.progress.completed as u64);
            }
            schedule.stop_if_ready(&state, options, classes);
            (added, shadow_inspect, new_coverage, scores, data_obs, dag_payload_classes)
        };
        if let Some((class, entry_idx)) = shadow_inspect {
            let sample = &added.as_ref().expect("阴影检查仅针对新准入语料").0;
            let slots = ShadowSlots::inspect(sample, self.replay_isa);
            if !matches!(slots, ShadowSlots::Unreplayable) {
                let mut state = schedule.state.lock().unwrap();
                let (dead_enabled, chain_limit) = (state.dead_enabled, state.chain_limit);
                if let Some(entry) = state.entries.get_mut(class).and_then(|v| v.get_mut(entry_idx)) {
                    entry.slots = slots;
                    entry.configure_shadow(dead_enabled, chain_limit, self.replay_isa);
                }
                state.update_class_score(class, classes);
                if let Some(scheduler) = state.weighted.as_ref() {
                    if self.last_emitted_scores.as_ref() != Some(&scheduler.scores) {
                        scores = Some(scheduler.scores.clone());
                    }
                }
            }
        }
        if let Some(ref scores) = scores {
            self.last_emitted_scores = Some(scores.clone());
        }

        let certified_row = input.judged.as_ref().filter(|_| !input.hardware_only);
        let typed_certified = (!input.hardware_only)
            .then(|| certified_sample.as_ref().map(|(s, _)| s).or(input.judged_sample.as_ref()))
            .flatten();
        let mut rows = self.report.rows(&input.sample, &input.record, certified_row, typed_certified);
        if let Some((sample, id, origin, is_hw_only)) = added {
            if is_hw_only {
                // 硬件专用变异样本仅归档写入独立文件，不参与正式 SMT 恢复，严禁污染 corpus.jsonl。
                rows.insert(HW_ONLY_CORPUS, json!(sample));
            } else {
                rows.insert(CORPUS, json!(sample));
                rows.insert(
                    ADMISSIONS,
                    json!({"sample_id":sample.sample_id,"identity":identity,"input_id":id,
                    "origin":origin,"parent":input.record["parent_corpus_entry"],
                    "chain_credit":if sample.shadow.as_ref().is_some_and(|spec|spec.chain_is_certified()){new_coverage}else{0}}),
                );
            }
        }
        if !input.hardware_only {
            if let Some(certificate) = &input.certificate {
                rows.insert("certified.jsonl", certificate.clone());
            }
        }
        let summary = json!({"sample_id":index,"new_coverage":new_coverage,"new_bug":new_bug,
            "novel":new_coverage != 0 || new_bug,"feature":model,"finding":finding,
            "coverage_errors":observed.as_ref().map(|row| &row["coverage_errors"]),
            "evidence":observed.as_ref().map(|row| &row["log"])});
        rows.insert("observations.jsonl", summary.clone());
        rows.insert("feedback-observations.jsonl", summary);
        if let Some(scores) = scores {
            rows.insert("schedule-scores.jsonl", json!({"begin":index,"scores":scores}));
        }
        let campaign_elapsed = (self.campaign_started.elapsed().as_secs_f64() * 1000.0).round() / 1000.0;
        if let Some(observed) = &observed {
            let mut row = observed.clone();
            row["sample"] = certified_row.map(|j| j["sample"].clone()).unwrap_or_else(|| json!(&input.sample));
            row["campaign_elapsed_seconds"] = json!(campaign_elapsed);
            if let Some(cpu_secs) = dut_cpu_secs {
                row["dut_cpu_secs"] = json!((cpu_secs * 1000.0).round() / 1000.0);
            }
            if let Some(cpu_percent) = dut_cpu_percent {
                row["dut_cpu_percent"] = json!((cpu_percent * 10.0).round() / 10.0);
            }
            rows.insert("difftest-results.jsonl", row);
            rows.insert(
                "hardware-timing.jsonl",
                json!({"sample_id":index,"campaign_elapsed_seconds":campaign_elapsed,"wall_seconds":observed["elapsed"],"emu_seconds":observed["elapsed"],
                "simulation_cycles":perf.get("simulation_cycles"),"hardware_cycles":perf.get("hardware_cycles"),
                "known_rule":observed["mismatch"]["known_rule"]}),
            );
        }
        if let Some(finding) = &finding {
            rows.insert("findings.jsonl", finding.clone());
        }
        // 零值性能计数器不携带有效观测信号，落盘前过滤以避免长跑日志膨胀。
        perf.retain(|_, value| *value != 0);
        let record = FeedbackRecord {
            chain_gain,
            sample_id: Some(input.sample.sample_id),
            model,
            data_obs,
            perf,
            dag_payload_classes: Some(dag_payload_classes),
            difftest: observed.map(|observation| RecordedFinding {
                index,
                observation,
                finding,
                identity: input.record["actual_identity"].clone(),
            }),
            ..FeedbackRecord::default()
        };
        self.journal.commit(record, points.as_ref(), &rows);
        self.report.accumulate(&rows["ledger.jsonl"]);
        self.attempts += 1;
        self.certified += usize::from(!input.hardware_only && input.certificate.is_some());
        drop(reservation);
        self.stages.update_corpus.record(input.extraction + started.elapsed());
    }

    fn feedback_inputs(&mut self, input: &super::Prepared, result: Option<super::ExecutionResult>) -> PreparedFields {
        let Some(mut result) = result else {
            return PreparedFields { model: input.feature.clone(), ..PreparedFields::default() };
        };
        if let Some(isa) = self.replay_isa {
            let ctor = input
                .judged
                .as_ref()
                .and_then(|judged| judged["sample"]["result"]["ctor"].as_str())
                .or_else(|| input.sample.result.get("ctor").and_then(Value::as_str))
                .unwrap_or("unknown");
            let can_retire = isa.outcome_ctor_can_retire(ctor);
            if let Some(warning) = self.outcome_execution.record(ctor, can_retire, &result.observation.status) {
                eprintln!("{warning}");
            }
        }
        let points = result.read_coverage();
        let cancelled = result.observation.status == RunStatus::Cancelled;
        let completed = result.observation.status == RunStatus::Completed;
        let dut_cpu_secs = result.dut_cpu_secs;
        let dut_cpu_percent = result.dut_cpu_percent();
        assert!(input.judged.is_some() || input.hardware_only, "非硬件专用差分执行必须有模型认证结果");
        let (observed, finding, new_bug) =
            self.hardware.classify(&result.observation, &input.record["actual_identity"], result.submit_index);
        let mut model = input.feature.clone().filter(|_| {
            completed
                && finding.as_ref().is_none_or(|finding| finding["filtered"] != true && finding["duplicate"] != true)
        });
        if let (Some(feature), Some(entry_mode)) = (model.as_mut(), result.entry_mode) {
            feature.context.entry_mode = Some(entry_mode);
        }
        PreparedFields {
            model,
            points: points.filter(|_| completed),
            perf: if completed { result.perf_counters } else { BTreeMap::new() },
            observed: Some(observed),
            finding,
            new_bug,
            cancelled,
            dut_cpu_secs,
            dut_cpu_percent,
        }
    }

    pub(super) fn flush_streams(&mut self) {
        self.journal.flush_streams();
    }

    pub(super) fn set_feedback_diagnostics(&mut self, diagnostics: Value) {
        self.feedback_diagnostics = Some(diagnostics);
    }

    pub(super) fn outcome_execution_summary(&self) -> Value {
        self.outcome_execution.summary_json()
    }

    pub(super) fn finish(
        &mut self,
        options: &Options,
        selection: &FeedbackSelection,
        initial: &Value,
        state: &Schedule,
    ) -> Value {
        if self.attempts != 0 {
            let started = Instant::now();
            self.journal.sync();
            self.stages.update_corpus.total += started.elapsed();
        }
        let stages = self.stages.snapshot();
        self.report.finish();
        self.hardware.write_summary(&options.output);
        #[allow(unused_mut)]
        let mut feedback_summary = json!({
            "selection":options.feedback,"feedback_mode":options.feedback_mode,"enabled":selection,"initial":initial,"final":state.feedback.snapshot(),
            "dag_coverage":state.dag_coverage.to_json(),
            "corpus_added":state.admitted,"rounds":state.rounds.completed,
            "stages":stages,"attempts":self.attempts,"completed_samples":state.progress.completed,"stalled":state.progress.stalled,
        });
        if let Some(diag) = &self.feedback_diagnostics {
            feedback_summary["feedback_diagnostics"] = diag.clone();
        }
        if state.prior_tracker.is_enabled() {
            feedback_summary["semantic_prior"] = state.prior_tracker.telemetry_json();
        }
        #[cfg(feature = "fuzz-drvfuzz")]
        if options.drvfuzz_mode.is_enabled() {
            feedback_summary["drvfuzz_mode"] = json!(options.drvfuzz_mode);
            feedback_summary["drvfuzz_transitions"] = json!(state.drvfuzz_transitions.unique_transitions());
            feedback_summary["drvfuzz_transitions_observed"] = json!(state.drvfuzz_transitions.total_observed());
        }
        #[cfg(feature = "fuzz-divefuzz")]
        if options.divefuzz_mode.is_enabled() {
            if let Some(obj) = feedback_summary.as_object_mut() {
                if let Value::Object(map) = state.divefuzz_cache.telemetry_json(options.divefuzz_mode) {
                    obj.extend(map);
                }
            }
        }
        #[cfg(feature = "fuzz-mab")]
        if options.mab_mode.is_enabled() {
            if let Some(obj) = feedback_summary.as_object_mut() {
                if let Value::Object(map) = state.mab.telemetry_json() {
                    obj.extend(map);
                }
            }
        }
        #[cfg(feature = "fuzz-simfuzz")]
        if options.simfuzz_mode.is_enabled() {
            if let Some(obj) = feedback_summary.as_object_mut() {
                if let Value::Object(map) = state.simfuzz_tracker.telemetry_json(options.simfuzz_mode) {
                    obj.extend(map);
                }
            }
        }
        if options.effective_path_jump_mode().is_enabled() || state.total_solved_paths > 0 {
            let visited_paths = state.path_hits.iter().filter(|&&h| h > 0).count();
            let mutant_visited_paths = state.path_mutant_hits.iter().filter(|&&h| h > 0).count();
            feedback_summary["path_jump"] = json!({
                "mode": options.effective_path_jump_mode().as_str(),
                "shadow_prob": options.shadow_prob,
                "target_scope": options.target_scope.specs(),
                "scoped_executable_paths": state.executable_paths.len(),
                "total_solved_paths": state.total_solved_paths,
                "initial_seeded_paths": state.seeded_paths_count,
                "visited_paths_total": visited_paths,
                "visited_paths_by_mutants": mutant_visited_paths,
                "newly_discovered_paths": visited_paths.saturating_sub(state.seeded_paths_count),
                "initial_semantic_classes": state.initial_classes_len,
                "total_discovered_semantic_classes": state.classes.len(),
                "dynamically_registered_classes": state.classes.len().saturating_sub(state.initial_classes_len),
                "dynamically_admitted_classes": state.dynamic_classes_admitted.len(),
                "within_class_dispatches": state.within_class_dispatches,
                "near_jump_dispatches": state.near_jump_dispatches,
                "far_jump_dispatches": state.far_jump_dispatches,
                "hscheduler_throttled_pulls": state.hscheduler_throttled_pulls,
                "shadow_inherits": state.shadow_inherits,
            });
        }
        write_json(&options.output.join("feedback-summary.json"), &feedback_summary);
        stages
    }
}

#[derive(Default)]
struct PreparedFields {
    model: Option<Feature>,
    points: Option<BTreeMap<String, u64>>,
    perf: BTreeMap<String, u64>,
    observed: Option<Value>,
    finding: Option<Value>,
    new_bug: bool,
    cancelled: bool,
    dut_cpu_secs: Option<f64>,
    dut_cpu_percent: Option<f64>,
}

fn update_class_findings(state: &mut (bool, bool), finding: Option<&Value>) {
    if let Some(finding) = finding.filter(|finding| finding["observation"]["status"]["kind"] == "completed") {
        state.0 |= finding["filtered"] == true || finding["mismatch_category"] == "known_bug";
        state.1 |= finding["filtered"] != true && finding["mismatch_category"] == "unknown";
    }
}

#[cfg(test)]
#[test]
fn restores_legacy_root_cause_and_run_status() {
    let mut results = DifftestResults::default();
    let identity = json!({"clause_id":"LOAD"});
    for (index, bucket, classification, infrastructure, status) in [
        (1, "dut!=ref", "disagreement", false, "completed"),
        (2, "outside-common-ram", "outside-common-ram", false, "unreplayable"),
        (3, "timeout", "infrastructure", true, "infra_error"),
        (4, "cancelled", "cancelled", true, "cancelled"),
    ] {
        let observation = json!({"bucket":bucket,"reason":bucket,"mismatch":{"root_cause_key":{"cause":5}}});
        let finding = json!({"observation":observation,"mismatch_category":"unknown",
            "classification":classification,"infrastructure":infrastructure});
        let saved = RecordedFinding { index, identity: identity.clone(), observation, finding: Some(finding) };
        let (observation, finding) = saved.restore();
        assert_eq!(observation["status"]["kind"], status);
        let (_, _, new_bug) = results.group(observation, finding, &identity, index);
        assert_eq!(new_bug, index == 1);
    }
    assert_eq!(results.root_cause_groups.len(), 1);
    assert_eq!(results.root_cause_groups.values().next().unwrap()["key"], json!({"cause":5}));
    assert_eq!((results.attempts, results.infrastructure, results.unreplayable, results.cancelled), (4, 1, 1, 1));
}

#[cfg(test)]
#[test]
fn dag_coverage_resume_and_import_never_lights_incomplete_difftest_and_restores_legacy_records() {
    use crate::isarch::fuzz::dag_coverage::{DagClassKey, DagCoverageTracker, DagGuardNode, DagPathSpec};

    let tmp_base = std::env::temp_dir().join(format!(
        "isla-dag-cov-resume-test-{}-{}",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    ));
    let dir_a = tmp_base.join("run_a");
    let dir_b = tmp_base.join("run_b");
    std::fs::create_dir_all(&dir_a).unwrap();
    std::fs::create_dir_all(&dir_b).unwrap();

    let id_seed = ClassIdentity {
        scenario_config_id: "S".into(),
        clause_id: "C0".into(),
        path_signature: 10,
        guard_vector: "0".into(),
    };
    let id_incomplete = ClassIdentity {
        scenario_config_id: "S".into(),
        clause_id: "C0".into(),
        path_signature: 10,
        guard_vector: "1".into(),
    };
    let id_completed = ClassIdentity {
        scenario_config_id: "S".into(),
        clause_id: "C1".into(),
        path_signature: 20,
        guard_vector: "0".into(),
    };
    let id_legacy_model = ClassIdentity {
        scenario_config_id: "S".into(),
        clause_id: "C1".into(),
        path_signature: 20,
        guard_vector: "1".into(),
    };

    let make_tracker = || {
        DagCoverageTracker::new([
            DagPathSpec::new("C0", 10, vec![DagGuardNode::root(0)]),
            DagPathSpec::new("C1", 20, vec![DagGuardNode::root(0)]),
        ])
        .unwrap()
    };

    let mut sample = crate::isarch::fuzz::tests::example_sample();
    sample.sample_id = 1;
    sample.clause_id = "C0".into();
    sample.path_signature = 10;
    let directory = Directory {
        classes: BTreeMap::from([
            (id_seed.clone(), (0, 1)),
            (id_incomplete.clone(), (1, 2)),
            (id_completed.clone(), (2, 3)),
            (id_legacy_model.clone(), (3, 4)),
        ]),
        entries: BTreeMap::from([(1, id_seed.clone())]),
    };
    let classes: Vec<_> = directory.classes.keys().cloned().collect();
    let mut options_a = crate::isarch::fuzz::campaign::tests::test_options(&dir_a);
    options_a.scenario = "S".into();
    let selection = FeedbackSelection::None;

    // 1. 写入新/旧混合日志：
    //    - 初始语料点亮 (C0, 10, "0")；
    //    - 新版未完成差分记录（超时，dag_payload_classes = Some([])，difftest.identity = id_incomplete）绝不可点亮；
    //    - 旧版未完成差分记录（dag_payload_classes = None，status = infra_error，difftest.identity = id_incomplete）绝不可点亮；
    //    - 旧版已完成差分记录（dag_payload_classes = None，status = completed，difftest.identity = id_completed）应点亮；
    //    - 旧版纯模型记录（dag_payload_classes = None，difftest = None，model.identity = id_legacy_model）应点亮。
    {
        let (mut writer, _state, _) = CampaignOutput::open_with_dag_coverage(
            &options_a,
            None,
            &directory,
            std::slice::from_ref(&sample),
            &classes,
            FeedbackState::new(&selection),
            &selection,
            (None, false),
            Instant::now(),
            false,
            make_tracker(),
            &BTreeMap::new(),
        );
        let new_incomplete = FeedbackRecord {
            sample_id: Some(2),
            dag_payload_classes: Some(Vec::new()),
            difftest: Some(RecordedFinding {
                index: 2,
                identity: json!(&id_incomplete),
                observation: json!({"status": {"kind": "infra_error"}, "bucket": "timeout", "reason": "timeout"}),
                finding: None,
            }),
            ..FeedbackRecord::default()
        };
        let legacy_incomplete = FeedbackRecord {
            sample_id: Some(3),
            dag_payload_classes: None,
            difftest: Some(RecordedFinding {
                index: 3,
                identity: json!(&id_incomplete),
                observation: json!({"status": {"kind": "cancelled"}, "bucket": "cancelled", "reason": "cancelled"}),
                finding: None,
            }),
            ..FeedbackRecord::default()
        };
        let legacy_completed = FeedbackRecord {
            sample_id: Some(4),
            dag_payload_classes: None,
            difftest: Some(RecordedFinding {
                index: 4,
                identity: json!(&id_completed),
                observation: json!({"status": {"kind": "completed"}, "bucket": "agree", "reason": "agree"}),
                finding: None,
            }),
            ..FeedbackRecord::default()
        };
        let legacy_model_only = FeedbackRecord {
            sample_id: Some(5),
            dag_payload_classes: None,
            model: Some(Feature {
                identity: id_legacy_model.clone(),
                buckets: BTreeSet::new(),
                potential: 1,
                context: Default::default(),
            }),
            ..FeedbackRecord::default()
        };
        for rec in [new_incomplete, legacy_incomplete, legacy_completed, legacy_model_only] {
            writer.journal.import(rec, None);
        }
        writer.journal.sync();
    }

    // 2. 原地续跑（resume = true）：应精确恢复 3/4（seed + legacy_completed + legacy_model_only），绝不点亮 id_incomplete！
    {
        let (_writer, resumed, _) = CampaignOutput::open_with_dag_coverage(
            &options_a,
            None,
            &directory,
            std::slice::from_ref(&sample),
            &classes,
            FeedbackState::new(&selection),
            &selection,
            (Some(&dir_a), true),
            Instant::now(),
            false,
            make_tracker(),
            &BTreeMap::new(),
        );
        let report = resumed.dag_coverage.report();
        assert_eq!(report.covered_guards(), 3);
        assert_eq!(report.total_guards(), 4);
        assert_eq!(report.fraction(), "3/4");
        assert_eq!(report.percentage(), 75.0);
        // 逐项确认 3 个合法观测均已点亮（返回 Some(0)），且 id_incomplete 未点亮（返回 Some(1)）。
        let mut check = resumed.dag_coverage;
        assert_eq!(check.record_class(&DagClassKey::from_class_identity(&id_seed)), Some(0));
        assert_eq!(check.record_class(&DagClassKey::from_class_identity(&id_completed)), Some(0));
        assert_eq!(check.record_class(&DagClassKey::from_class_identity(&id_legacy_model)), Some(0));
        assert_eq!(check.record_class(&DagClassKey::from_class_identity(&id_incomplete)), Some(1));
    }

    // 3. 跨目录导入（resume = false）：同样精确恢复 3/4！
    {
        let mut options_b = crate::isarch::fuzz::campaign::tests::test_options(&dir_b);
        options_b.scenario = "S".into();
        let (_writer, imported, _) = CampaignOutput::open_with_dag_coverage(
            &options_b,
            None,
            &directory,
            std::slice::from_ref(&sample),
            &classes,
            FeedbackState::new(&selection),
            &selection,
            (Some(&dir_a), false),
            Instant::now(),
            false,
            make_tracker(),
            &BTreeMap::new(),
        );
        let report = imported.dag_coverage.report();
        assert_eq!(report.covered_guards(), 3);
        assert_eq!(report.total_guards(), 4);
        assert_eq!(report.fraction(), "3/4");
        assert_eq!(report.percentage(), 75.0);
        let mut check = imported.dag_coverage;
        assert_eq!(check.record_class(&DagClassKey::from_class_identity(&id_seed)), Some(0));
        assert_eq!(check.record_class(&DagClassKey::from_class_identity(&id_completed)), Some(0));
        assert_eq!(check.record_class(&DagClassKey::from_class_identity(&id_legacy_model)), Some(0));
        assert_eq!(check.record_class(&DagClassKey::from_class_identity(&id_incomplete)), Some(1));
    }

    let _ = std::fs::remove_dir_all(&tmp_base);
}

#[cfg(test)]
#[test]
fn dag_coverage_incremental_chain_preserves_full_payload_classes_in_journal_and_entry() {
    use crate::isarch::fuzz::dag_coverage::{DagClassKey, DagCoverageTracker, DagGuardNode, DagPathSpec};
    use isla_lib::executor::samples::ShadowSpec;

    let tmp_base = std::env::temp_dir().join(format!(
        "isla-dag-cov-chain-test-{}-{}",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    ));
    let dir_a = tmp_base.join("run_a");
    let dir_b = tmp_base.join("run_b");
    std::fs::create_dir_all(&dir_a).unwrap();
    std::fs::create_dir_all(&dir_b).unwrap();

    let id_a = ClassIdentity {
        scenario_config_id: "S".into(),
        clause_id: "C0".into(),
        path_signature: 10,
        guard_vector: "0".into(),
    };
    let key_a = DagClassKey::from_class_identity(&id_a);
    let key_b = DagClassKey::new("C0", 10, "1");
    let key_c = DagClassKey::new("C1", 20, "1");

    let make_tracker = || {
        DagCoverageTracker::new([
            DagPathSpec::new("C0", 10, vec![DagGuardNode::root(0)]),
            DagPathSpec::new("C1", 20, vec![DagGuardNode::root(0)]),
        ])
        .unwrap()
    };

    // 父本为 2 指令链 [A, B]
    let mut parent = crate::isarch::fuzz::tests::example_sample();
    parent.sample_id = 1;
    parent.clause_id = "C0".into();
    parent.path_signature = 10;
    parent.shadow = Some(ShadowSpec {
        topology: "chained_sequence".into(),
        chained_suffix: vec![vec![0x13, 0x00, 0x00, 0x00]],
        main_certified: true,
        chain_certified: true,
        actual_certified: true,
        installed: true,
        ..Default::default()
    });

    let directory =
        Directory { classes: BTreeMap::from([(id_a.clone(), (0, 1))]), entries: BTreeMap::from([(1, id_a.clone())]) };
    let classes: Vec<_> = directory.classes.keys().cloned().collect();
    let mut options_a = crate::isarch::fuzz::campaign::tests::test_options(&dir_a);
    options_a.scenario = "S".into();
    let selection = FeedbackSelection::None;
    let initial_chains = BTreeMap::from([(1u64, vec![key_b.clone()])]);

    let (mut writer, mut state, _) = CampaignOutput::open_with_dag_coverage(
        &options_a,
        None,
        &directory,
        std::slice::from_ref(&parent),
        &classes,
        FeedbackState::new(&selection),
        &selection,
        (None, false),
        Instant::now(),
        false,
        make_tracker(),
        &initial_chains,
    );
    // 初始语料点亮 [A, B] -> 2/4，且父本条目完整保存 chain_step_classes = [B]
    assert_eq!(state.dag_coverage.report().fraction(), "2/4");
    assert_eq!(state.entries[0][0].chain_step_classes, vec![key_b.clone()]);
    state.pending = 1;
    state.rounds.in_flight[0] = 1;

    // 模拟增量增长后的 3 指令链 [A, B, C]，继承父本 [B] 并追加 [C]
    let mut grown = parent.clone();
    grown.sample_id = 2;
    grown.shadow = Some(ShadowSpec {
        topology: "chained_sequence".into(),
        chained_suffix: vec![vec![0x13, 0x00, 0x00, 0x00], vec![0x33, 0x00, 0x00, 0x00]],
        main_certified: true,
        chain_certified: true,
        actual_certified: true,
        installed: true,
        ..Default::default()
    });
    let judged = isla_lib::executor::samples::JudgedSample {
        schema_version: 1,
        sample_id: 2,
        path_signature: 10,
        guard_order: vec![0],
        guard_vector: "0".into(),
        guard_assignment: BTreeMap::from([("0".into(), false)]),
        guard_unique: true,
        post_unique: true,
        sample: grown.clone(),
    };
    let submission =
        super::prepare_chain_submission(&directory, "S", &judged, &[key_b.clone(), key_c.clone()], |_, sig| sig == 10)
            .unwrap();
    let row = submission.certificate;
    let payload_chain_classes = crate::isarch::fuzz::dag_coverage::parse_chain_step_classes(&row);
    assert_eq!(payload_chain_classes, submission.payload_chain_classes);
    assert_eq!(payload_chain_classes, vec![key_b.clone(), key_c.clone()]);
    let schedule = std::sync::Arc::new(CampaignSchedule {
        state: std::sync::Mutex::new(state),
        changed: std::sync::Condvar::new(),
        producer_stop: super::ProducerStop::default(),
        deadline_reached: std::sync::atomic::AtomicBool::new(false),
        campaign_started: Instant::now(),
    });
    let input = super::Prepared {
        judged_sample: Some(grown.clone()),
        sample: grown,
        record: json!({
            "sample_id": 2,
            "operator": "S",
            "actual_certified": true,
            "actual_identity": &id_a,
            "parent_corpus_entry": {"identity": &id_a, "input_id": "initial:1"},
        }),
        judged: Some(row.clone()),
        certificate: Some(row),
        payload_chain_classes,
        hardware_only: false,
        feature: None,
        extraction: std::time::Duration::ZERO,
        parent_entry: Some((0, 0)),
        #[cfg(feature = "fuzz-mab")]
        mab_arm: None,
    };
    writer.record(
        &options_a,
        &classes,
        &schedule,
        Submission {
            input,
            cluster_id: Some(0),
            reservation: super::Reservation {
                schedule: schedule.clone(),
                class: Some(0),
                is_lazy_retry: false,
                mutation: None,
            },
        },
        None,
    );
    writer.journal.sync();

    // 校验内存状态与 journal 持久化记录均包含完整 [A, B, C]
    {
        let state = schedule.state.lock().unwrap();
        assert_eq!(state.dag_coverage.report().fraction(), "3/4");
        assert_eq!(state.dag_coverage.report().percentage(), 75.0);
    }
    let persisted: Vec<FeedbackRecord> = read_lines(&dir_a.join(JOURNAL)).collect();
    let last_payload = persisted
        .iter()
        .rev()
        .find_map(|rec| rec.dag_payload_classes.as_ref())
        .expect("journal 必须持久化增量链的完整 dag_payload_classes");
    assert_eq!(last_payload, &vec![key_a.clone(), key_b.clone(), key_c.clone()]);

    // 跨目录导入（即使不传 initial_chains）也能从 journal 完整恢复 3/4
    let mut options_b = crate::isarch::fuzz::campaign::tests::test_options(&dir_b);
    options_b.scenario = "S".into();
    let (_writer_b, imported, _) = CampaignOutput::open_with_dag_coverage(
        &options_b,
        None,
        &directory,
        std::slice::from_ref(&parent),
        &classes,
        FeedbackState::new(&selection),
        &selection,
        (Some(&dir_a), false),
        Instant::now(),
        false,
        make_tracker(),
        &BTreeMap::new(),
    );
    assert_eq!(imported.dag_coverage.report().fraction(), "3/4");
    assert_eq!(imported.dag_coverage.report().percentage(), 75.0);

    let _ = std::fs::remove_dir_all(&tmp_base);
}

#[cfg(test)]
#[test]
fn 反馈日志过滤零值性能计数器且恢复后状态一致() {
    let root = std::env::temp_dir().join(format!("isla-output-perf-zero-filter-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();

    let id = ClassIdentity {
        scenario_config_id: "S".into(),
        clause_id: "C0".into(),
        path_signature: 10,
        guard_vector: "0".into(),
    };
    let mut parent = crate::isarch::fuzz::tests::example_sample();
    parent.sample_id = 1;
    parent.clause_id = "C0".into();
    parent.path_signature = 10;

    let directory =
        Directory { classes: BTreeMap::from([(id.clone(), (0, 1))]), entries: BTreeMap::from([(1, id.clone())]) };
    let classes: Vec<_> = directory.classes.keys().cloned().collect();
    let mut options = crate::isarch::fuzz::campaign::tests::test_options(&root);
    options.scenario = "S".into();
    let selection: FeedbackSelection = "dut_native_perf".parse().unwrap();

    let (mut writer, mut state, _) = CampaignOutput::open(
        &options,
        None,
        &directory,
        std::slice::from_ref(&parent),
        &classes,
        FeedbackState::with_mode(&selection, feedback::FeedbackMode::VectorUarch),
        &selection,
        (None, false),
        Instant::now(),
        false,
    );
    state.pending = 2;
    state.rounds.in_flight[0] = 2;
    let schedule = std::sync::Arc::new(CampaignSchedule {
        state: std::sync::Mutex::new(state),
        changed: std::sync::Condvar::new(),
        producer_stop: super::ProducerStop::default(),
        deadline_reached: std::sync::atomic::AtomicBool::new(false),
        campaign_started: Instant::now(),
    });

    let make_submission = |sample_id: u64| {
        let mut mutant = parent.clone();
        mutant.sample_id = sample_id;
        let judged_row = json!({
            "sample_id": sample_id,
            "path_signature": 10,
            "guard_vector": "0",
            "sample": &mutant,
        });
        let input = super::Prepared {
            judged_sample: Some(mutant.clone()),
            sample: mutant,
            record: json!({
                "sample_id": sample_id,
                "operator": "M",
                "actual_certified": true,
                "actual_identity": &id,
                "parent_corpus_entry": {"identity": &id, "input_id": "initial:1"},
            }),
            judged: Some(judged_row.clone()),
            certificate: Some(judged_row),
            payload_chain_classes: Vec::new(),
            hardware_only: false,
            feature: None,
            extraction: std::time::Duration::ZERO,
            parent_entry: Some((0, 0)),
            #[cfg(feature = "fuzz-mab")]
            mab_arm: None,
        };
        Submission {
            input,
            cluster_id: Some(0),
            reservation: super::Reservation {
                schedule: schedule.clone(),
                class: Some(0),
                is_lazy_retry: false,
                mutation: None,
            },
        }
    };

    let exec_result_mixed = super::ExecutionResult {
        submit_index: 2,
        observation: crate::isarch::fuzz::difftest::tests::mock_comparison(2, 2, "agree"),
        coverage_file: None,
        parsed_coverage: None,
        execution_time: std::time::Duration::from_millis(5),
        perf_counters: BTreeMap::from([
            ("hardware_cycles".into(), 120),
            ("core.backend.rob_full_stall".into(), 17),
            ("core.frontend.icache_miss".into(), 0),
            ("core.lsu.store_forward_fail".into(), 0),
            ("simulation_cycles".into(), 0),
        ]),
        dut_cpu_secs: None,
        dut_wall_secs: None,
        entry_mode: None,
    };
    writer.record(&options, &classes, &schedule, make_submission(2), Some(exec_result_mixed));

    let exec_result_all_zero = super::ExecutionResult {
        submit_index: 3,
        observation: crate::isarch::fuzz::difftest::tests::mock_comparison(3, 3, "agree"),
        coverage_file: None,
        parsed_coverage: None,
        execution_time: std::time::Duration::from_millis(5),
        perf_counters: BTreeMap::from([("simulation_cycles".into(), 0), ("zero_a".into(), 0)]),
        dut_cpu_secs: None,
        dut_wall_secs: None,
        entry_mode: None,
    };
    writer.record(&options, &classes, &schedule, make_submission(3), Some(exec_result_all_zero));
    writer.journal.sync();
    drop(writer);

    let mut expected_subspace = [0u64; feedback::CORE_SUBSPACE_COUNT];
    expected_subspace[feedback::UarchSubspace::RenameDispatchRob as usize] = 1;

    let live_snapshot = schedule.state.lock().unwrap().feedback.snapshot();
    {
        let guard = schedule.state.lock().unwrap();
        let live_perf = guard.feedback.dut_perf.as_ref().unwrap();
        assert_eq!(live_perf.total_observations, 1);
        assert_eq!(live_perf.hazard_tiers_discovered, 1);
        assert_eq!(live_perf.subspace_hazard_tiers, expected_subspace);
        assert_eq!(live_perf.stall_tiers_discovered, 0);
    }

    // 校验 feedback-state.jsonl 仅落盘非零键，全零样本的 perf 为 {}
    let persisted: Vec<FeedbackRecord> = read_lines(&root.join(JOURNAL)).collect();
    assert_eq!(persisted.len(), 3);
    assert!(persisted[0].is_checkpoint());
    assert_eq!(persisted[1].sample_id, Some(2));
    assert_eq!(
        persisted[1].perf,
        BTreeMap::from([("core.backend.rob_full_stall".into(), 17), ("hardware_cycles".into(), 120)])
    );
    assert_eq!(persisted[2].sample_id, Some(3));
    assert_eq!(persisted[2].perf, BTreeMap::new());

    // 校验 hardware-timing.jsonl 保留全零样本的 simulation_cycles == 0，未被抹成 null
    let timing_rows: Vec<Value> = read_lines(&root.join("hardware-timing.jsonl")).collect();
    assert_eq!(timing_rows.len(), 2);
    assert_eq!(timing_rows[0]["sample_id"], json!(2));
    assert_eq!(timing_rows[0]["simulation_cycles"], json!(0));
    assert_eq!(timing_rows[0]["hardware_cycles"], json!(120));
    assert_eq!(timing_rows[1]["sample_id"], json!(3));
    assert_eq!(timing_rows[1]["simulation_cycles"], json!(0));
    assert_eq!(timing_rows[1]["hardware_cycles"], Value::Null);

    // 校验 resume 恢复后的 FeedbackState 与实时状态 100% 一致
    let (_resumed_writer, resumed_state, last_id) = CampaignOutput::open(
        &options,
        None,
        &directory,
        std::slice::from_ref(&parent),
        &classes,
        FeedbackState::with_mode(&selection, feedback::FeedbackMode::VectorUarch),
        &selection,
        (Some(&root), true),
        Instant::now(),
        false,
    );
    assert_eq!(last_id, Some(3));
    assert_eq!(resumed_state.feedback.snapshot(), live_snapshot);
    let resumed_perf = resumed_state.feedback.dut_perf.as_ref().unwrap();
    assert_eq!(resumed_perf.total_observations, 1);
    assert_eq!(resumed_perf.hazard_tiers_discovered, 1);
    assert_eq!(resumed_perf.subspace_hazard_tiers, expected_subspace);
    assert_eq!(resumed_perf.stall_tiers_discovered, 0);
    assert_eq!(
        resumed_state.feedback.snapshot()["dut_native_perf"]["counters"],
        json!({"core.backend.rob_full_stall": 17, "hardware_cycles": 120})
    );
    assert_eq!(resumed_state.feedback.snapshot()["vector_uarch"]["hazard_tiers_discovered"], json!(1));

    let _ = std::fs::remove_dir_all(&root);
}
