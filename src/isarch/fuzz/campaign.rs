//! 按输入安排变异，硬件结果完成即提交覆盖与评分。
use super::{
    corpus::{ClassIdentity, Directory},
    difftest::{self, DifftestExecutor, Selection},
    feedback::{CoverageFeedback, Feature},
    generation::Job,
    random_stream, Executor, Feedback, Mode, Options, Oracle, Scheduler,
};
use crate::isarch::{resident::ResidentPath, target::Target};
use crossbeam::channel::{Receiver, Select, Sender, TryRecvError};
use isla_lib::{
    bitvector::BV,
    error::{ExecError, SmtError},
    executor::{
        program_control,
        samples::{fast::FastFacts, Sample},
    },
    ir::SharedState,
    smt::{Config, Context, Solver},
};
use rand::RngCore;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

pub struct ClassScheduler {
    counts: Vec<usize>,
    cursor: usize,
    position: usize,
    total: Option<usize>,
}
impl ClassScheduler {
    pub fn new(classes: usize, total: Option<usize>) -> Self {
        assert!(classes > 0);
        Self { counts: vec![0; classes], cursor: 0, position: 0, total }
    }
}
impl Scheduler for ClassScheduler {
    fn next_batch(&self, limit: usize) -> Vec<usize> {
        assert!(limit > 0);
        let mut counts = self.counts.clone();
        let mut cursor = self.cursor;
        (0..self.total.map_or(limit, |total| limit.min(total - self.position)))
            .map(|_| {
                let index = (0..counts.len())
                    .map(|offset| (cursor + offset) % counts.len())
                    .min_by_key(|i| counts[*i])
                    .unwrap();
                counts[index] += 1;
                cursor = (index + 1) % counts.len();
                index
            })
            .collect()
    }
    fn on_batch_end(&mut self, completed: usize) {
        for index in self.next_batch(completed) {
            self.counts[index] += 1;
            self.cursor = (index + 1) % self.counts.len();
        }
        self.position += completed;
        assert!(self.total.is_none_or(|total| self.position <= total));
    }
}

pub struct FeedbackScheduler {
    counts: Vec<usize>,
    scores: Vec<f64>,
    position: usize,
    total: Option<usize>,
}
impl FeedbackScheduler {
    pub fn new(scores: Vec<f64>, total: Option<usize>) -> Self {
        assert!(!scores.is_empty());
        assert!(scores.iter().all(|s| s.is_finite() && *s > 0.0));
        Self { counts: vec![0; scores.len()], scores, position: 0, total }
    }
    pub fn set_scores(&mut self, scores: Vec<f64>) {
        assert_eq!(scores.len(), self.scores.len());
        assert!(scores.iter().all(|s| s.is_finite() && *s > 0.0));
        self.scores = scores;
    }
}
impl Scheduler for FeedbackScheduler {
    fn next_batch(&self, limit: usize) -> Vec<usize> {
        assert!(limit > 0);
        let mut counts = self.counts.clone();
        (0..self.total.map_or(limit, |total| limit.min(total - self.position)))
            .map(|_| {
                let index = (0..counts.len())
                    .min_by(|a, b| {
                        ((counts[*a] + 1) as f64 / self.scores[*a])
                            .total_cmp(&((counts[*b] + 1) as f64 / self.scores[*b]))
                            .then(a.cmp(b))
                    })
                    .unwrap();
                counts[index] += 1;
                index
            })
            .collect()
    }
    fn on_batch_end(&mut self, completed: usize) {
        for index in self.next_batch(completed) {
            self.counts[index] += 1;
        }
        self.position += completed;
        assert!(self.total.is_none_or(|total| self.position <= total));
    }
}

struct CorpusEntry {
    sample: Sample,
    feature: Feature,
    input_id: String,
    origin: &'static str,
    selections: usize,
    children_executed: usize,
    children_novel_buckets: usize,
    children_known_bugs: usize,
    children_new_disagreements: usize,
}

#[derive(Default)]
struct CorpusLineage {
    entries: usize,
    entries_selected: usize,
    total_selections: usize,
    children_executed: usize,
    children_novel_buckets: usize,
    children_known_bugs: usize,
    children_new_disagreements: usize,
}

fn write_corpus_lineage(output: &Path, entries: &[Vec<CorpusEntry>]) {
    let mut origins = BTreeMap::<&str, CorpusLineage>::new();
    for entry in entries.iter().flatten() {
        let lineage = origins.entry(entry.origin).or_default();
        lineage.entries += 1;
        lineage.entries_selected += usize::from(entry.selections > 0);
        lineage.total_selections += entry.selections;
        lineage.children_executed += entry.children_executed;
        lineage.children_novel_buckets += entry.children_novel_buckets;
        lineage.children_known_bugs += entry.children_known_bugs;
        lineage.children_new_disagreements += entry.children_new_disagreements;
    }
    super::io::write_json(
        &output.join("corpus-lineage.json"),
        &json!({"origins":origins.into_iter().map(|(origin, lineage)| json!({
            "origin":origin,
            "entries":lineage.entries,
            "entries_selected":lineage.entries_selected,
            "total_selections":lineage.total_selections,
            "children_executed":lineage.children_executed,
            "children_novel_buckets":lineage.children_novel_buckets,
            "children_known_bugs":lineage.children_known_bugs,
            "children_new_disagreements":lineage.children_new_disagreements,
        })).collect::<Vec<_>>() }),
    );
}

fn record_child_lineage(schedule: &mut Schedule, parent_entry: Option<(usize, usize)>, feature: Option<&Feature>) {
    let Some(feature) = feature else {
        return;
    };
    let Some((parent_index, entry_index)) = parent_entry else {
        return;
    };
    let novel_buckets = schedule.coverage.new_bucket_count(feature);
    let known_bug = feature.mismatch.as_ref().is_some_and(|finding| finding["mismatch_category"] == "known_bug");
    let new_disagreement = feature.mismatch.as_ref().is_some_and(|finding| {
        finding["mismatch_category"] == "unknown" && finding["infrastructure"] != true && finding["duplicate"] != true
    });
    let entry = &mut schedule.entries[parent_index][entry_index];
    entry.children_executed += 1;
    entry.children_novel_buckets += novel_buckets;
    entry.children_known_bugs += usize::from(known_bug);
    entry.children_new_disagreements += usize::from(new_disagreement);
}

fn select_corpus_entry(
    entries: &[CorpusEntry],
    coverage: Option<&CoverageFeedback>,
    available: impl Fn(usize) -> bool,
) -> Option<usize> {
    let indices = (0..entries.len()).filter(|index| available(*index));
    match coverage {
        Some(coverage) => indices.min_by(|a, b| {
            ((entries[*a].selections + 1) as f64 / coverage.score(&entries[*a].feature))
                .total_cmp(&((entries[*b].selections + 1) as f64 / coverage.score(&entries[*b].feature)))
                .then(a.cmp(b))
        }),
        None => indices.min_by_key(|index| entries[*index].selections),
    }
}

pub fn neighbors(parent: &ClassIdentity, classes: &[ClassIdentity], hits: &[usize]) -> Vec<usize> {
    assert_eq!(classes.len(), hits.len());
    let mut candidates = classes
        .iter()
        .enumerate()
        .filter(|(_, key)| key.path_signature == parent.path_signature && *key != parent)
        .map(|(i, key)| {
            assert_eq!(parent.guard_vector.len(), key.guard_vector.len());
            (parent.guard_vector.bytes().zip(key.guard_vector.bytes()).filter(|(a, b)| a != b).count(), hits[i], i)
        })
        .collect::<Vec<_>>();
    candidates.sort();
    candidates.into_iter().map(|(_, _, i)| i).collect()
}

struct Schedule {
    entries: Vec<Vec<CorpusEntry>>,
    coverage: CoverageFeedback,
    hits: Vec<usize>,
    weighted: FeedbackScheduler,
    baseline: ClassScheduler,
    pending: usize,
    idle_producers: Vec<Option<usize>>,
}

impl Schedule {
    fn scheduler(&mut self, feedback: bool) -> (&mut dyn Scheduler, usize) {
        if feedback {
            let position = self.weighted.position;
            (&mut self.weighted, position)
        } else {
            let position = self.baseline.position;
            (&mut self.baseline, position)
        }
    }
}

struct CampaignSchedule {
    state: Mutex<Schedule>,
    changed: Condvar,
    producer_stop: ProducerStop,
}

impl CampaignSchedule {
    fn stop(&self, reason: &'static str) {
        // 即使有生产者持锁时发生 panic，也要通知其余线程退出。
        let state = self.state.lock();
        self.producer_stop.stop(&self.changed, reason);
        drop(state);
    }

    fn complete(&self) {
        let mut state = self.state.lock().unwrap();
        state.pending = state.pending.checked_sub(1).expect("已完成结果必须先经过调度");
        self.changed.notify_all();
    }
}

#[derive(Default)]
struct Preparation {
    attempts: usize,
    exhausted: usize,
    generate_seconds: f64,
    fast_seconds: f64,
    certify_seconds: f64,
    scores: Vec<Value>,
}

struct Prepared {
    sample: Sample,
    record: Value,
    judged: Option<Value>,
    certificate: Option<Value>,
    feature: Option<Feature>,
    parent_entry: Option<(usize, usize)>,
}

enum Scheduled {
    Control(Sample, Value),
    Mutation { job: Job, parent_entry: (usize, usize), target_index: usize },
}

impl Prepared {
    fn assign_sample_id(&mut self, sample_id: u64) {
        self.sample.sample_id = sample_id;
        self.record["sample_id"] = json!(sample_id);
        if let Some(row) = &mut self.judged {
            row["sample_id"] = json!(sample_id);
            row["sample"]["sample_id"] = json!(sample_id);
        }
        if let Some(row) = &mut self.certificate {
            row["sample_id"] = json!(sample_id);
            row["sample"]["sample_id"] = json!(sample_id);
        }
    }
}

struct ProducerStop {
    reason: Mutex<Option<&'static str>>,
    sender: Mutex<Option<Sender<()>>>,
    cancelled: Receiver<()>,
}

impl Default for ProducerStop {
    fn default() -> Self {
        let (sender, cancelled) = crossbeam::channel::bounded(0);
        Self { reason: Mutex::new(None), sender: Mutex::new(Some(sender)), cancelled }
    }
}

impl ProducerStop {
    // 调用方持有调度锁，避免在生产者检查状态后、开始等待前丢失通知。
    fn finish(&self, changed: &Condvar, reason: &'static str) {
        self.reason.lock().unwrap().get_or_insert(reason);
        changed.notify_all();
    }

    fn stop(&self, changed: &Condvar, reason: &'static str) {
        self.finish(changed, reason);
        drop(self.sender.lock().unwrap().take());
    }

    fn requested(&self) -> bool {
        self.cancelled.try_recv() == Err(TryRecvError::Disconnected)
    }

    fn reason(&self) -> Option<&'static str> {
        *self.reason.lock().unwrap()
    }
}

struct CampaignStopGuard<'a> {
    schedule: &'a CampaignSchedule,
    reason: &'static str,
    armed: bool,
}

impl<'a> CampaignStopGuard<'a> {
    fn new(schedule: &'a CampaignSchedule, reason: &'static str) -> Self {
        Self { schedule, reason, armed: true }
    }

    fn disarm(mut self) {
        self.armed = false;
    }
}

impl Drop for CampaignStopGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            self.schedule.stop(self.reason);
        }
    }
}

fn prepared_capacity(workers: usize, producers: usize) -> usize {
    workers.max(producers).max(1)
}

fn until_program_stop<T>(result: Result<T, ExecError>, operation: &str) -> Option<T> {
    match result {
        Ok(value) => Some(value),
        Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => None,
        Err(error) => panic!("{operation}：{error}"),
    }
}

fn send_prepared(prepared_tx: &Sender<Prepared>, prepared: Prepared, schedule: &CampaignSchedule) -> bool {
    if schedule.producer_stop.requested() {
        return false;
    }
    crossbeam::channel::select! {
        recv(schedule.producer_stop.cancelled) -> _ => false,
        send(prepared_tx, prepared) -> result => {
            if result.is_err() {
                schedule.stop("prepared-disconnected");
                false
            } else {
                true
            }
        }
    }
}

#[derive(Default)]
struct DifftestResults {
    timing: Vec<Value>,
    findings: Vec<Value>,
    groups: BTreeMap<String, Value>,
    root_cause_groups: BTreeMap<String, Value>,
    rules: BTreeMap<String, usize>,
    agree: usize,
    infrastructure: usize,
    filtered: usize,
    duplicate_unknown: usize,
    allowed_mismatches: usize,
    known_bugs: usize,
}

impl DifftestResults {
    fn record_finding(&mut self, finding: &Value) {
        match finding["mismatch_category"].as_str().expect("三方判定缺少差分分类") {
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
        } else if finding["mismatch_category"] == "unknown" && finding["duplicate"] == true {
            self.duplicate_unknown += 1;
        }
        if finding["infrastructure"] == true {
            self.infrastructure += 1;
        }
    }

    fn write_summary(&self, output: &Path) {
        let mismatches = self.findings.len() - self.infrastructure;
        super::io::write_json(
            &output.join("findings-summary.json"),
            &json!({"executed":self.timing.len(),"agree":self.agree,"mismatch":mismatches,
                "filtered":self.filtered,"duplicate_unknown":self.duplicate_unknown,
                "allowed_mismatches":self.allowed_mismatches,"known_bugs":self.known_bugs,
                "new_disagreements":mismatches-self.allowed_mismatches-self.known_bugs-self.duplicate_unknown,
                "infrastructure_failures":self.infrastructure,"rule_counts":self.rules,
                "groups":self.groups.values().collect::<Vec<_>>(),
                "root_cause_groups":self.root_cause_groups.values().collect::<Vec<_>>() }),
        );
    }

    fn record_root_cause_group(&mut self, observed: &Value, index: usize, filtered: bool) {
        let key = observed["mismatch"]["root_cause_key"].clone();
        assert!(key.is_object(), "差分分歧必须带有语义根因键");
        let identity = super::io::canonical_json(&key);
        let group = self
            .root_cause_groups
            .entry(identity)
            .or_insert_with(|| json!({"key":key,"count":0,"filtered_samples":0,"representative":index}));
        group["count"] = json!(group["count"].as_u64().unwrap() + 1);
        group["filtered_samples"] = json!(group["filtered_samples"].as_u64().unwrap() + u64::from(filtered));
    }
}

struct Results {
    samples: Vec<Sample>,
    records: Vec<Value>,
    judged: Vec<Option<Value>>,
    certificates: Vec<Value>,
    parent_entries: Vec<Option<(usize, usize)>>,
    mutant_buckets: BTreeSet<(ClassIdentity, String)>,
    observations: Vec<Value>,
    corpus_log: BufWriter<std::fs::File>,
    difftest: DifftestResults,
}

impl Results {
    fn push(&mut self, input: Prepared) -> Option<Feature> {
        assert_eq!(input.sample.sample_id as usize, self.samples.len());
        self.samples.push(input.sample);
        self.records.push(input.record);
        self.judged.push(input.judged);
        self.certificates.extend(input.certificate);
        self.parent_entries.push(input.parent_entry);
        input.feature
    }

    fn observe(
        &mut self,
        options: &Options,
        classes: &[ClassIdentity],
        schedule: &CampaignSchedule,
        index: usize,
        feature: Option<Feature>,
    ) {
        let mut schedule = schedule.state.lock().unwrap();
        record_child_lineage(&mut schedule, self.parent_entries[index], feature.as_ref());
        let added = feature.and_then(|feature| {
            let novel = schedule.coverage.is_novel(&feature);
            self.mutant_buckets.extend(feature.buckets.iter().map(|bucket| (feature.identity.clone(), bucket.clone())));
            self.observations.push(json!({"sample_id":index,"feature":feature,"novel":novel}));
            schedule.coverage.observe(index as u64, &feature);
            let known_bug =
                feature.mismatch.as_ref().is_some_and(|finding| finding["mismatch_category"] == "known_bug");
            let seed =
                known_bug && feature.mismatch.as_ref().is_some_and(|finding| finding["known_bug_policy"] == "seed");
            if !seed && (!options.feedback || !novel || known_bug) {
                return None;
            }
            assert_eq!(self.records[index]["actual_certified"], true, "新增语料必须先认证");
            let sample = &self.judged[index].as_ref().unwrap()["sample"];
            let mut concrete_sample = sample.clone();
            concrete_sample.as_object_mut().unwrap().remove("sample_id");
            if seed
                && schedule.entries.iter().flatten().any(|entry| {
                    let mut existing = serde_json::to_value(&entry.sample).unwrap();
                    existing.as_object_mut().unwrap().remove("sample_id");
                    existing == concrete_sample
                })
            {
                return None;
            }
            let input_id = format!("mutant:{index}");
            let origin = if seed { "known_bug_seed" } else { "novel" };
            let added = json!({"identity":feature.identity,"input_id":input_id,
                "origin":origin,"parent":self.records[index]["parent_corpus_entry"],"sample":sample});
            schedule.coverage.on_corpus_add(index as u64);
            let class_index = classes.iter().position(|key| key == &feature.identity).unwrap();
            let sample = serde_json::from_value(sample.clone()).unwrap();
            schedule.entries[class_index].push(CorpusEntry {
                sample,
                feature,
                input_id,
                origin,
                selections: 0,
                children_executed: 0,
                children_novel_buckets: 0,
                children_known_bugs: 0,
                children_new_disagreements: 0,
            });
            Some(added)
        });
        schedule.coverage.end_batch();
        if options.feedback {
            let scores = schedule.entries.iter().map(|list| schedule.coverage.score(&list[0].feature)).collect();
            schedule.weighted.set_scores(scores);
        }
        drop(schedule);
        if let Some(added) = added {
            serde_json::to_writer(&mut self.corpus_log, &added).unwrap();
            writeln!(self.corpus_log).unwrap();
            self.corpus_log.flush().unwrap();
        }
    }

    fn receive_hardware(
        &mut self,
        options: &Options,
        classes: &[ClassIdentity],
        schedule: &CampaignSchedule,
        hardware: &mut DifftestExecutor,
        isa: &dyn crate::isarch::isa::Isa,
        prepared: Receiver<Prepared>,
        workers: usize,
    ) -> f64 {
        let mut output = BufWriter::new(std::fs::File::create(options.output.join("difftest-results.jsonl")).unwrap());
        let mut prepared = Some(prepared);
        let mut in_flight = BTreeMap::<usize, Feature>::new();
        let mut busy_since: Option<Instant> = None;
        let mut hardware_seconds = 0.0;
        let heartbeat_interval = Duration::from_secs(30);
        let mut heartbeat = Instant::now() + heartbeat_interval;
        loop {
            // 关闭待发队列会唤醒可能阻塞在投递上的生产端。硬件结果通道继续收取。
            if hardware.stop_reason().is_some() || schedule.producer_stop.requested() {
                drop(prepared.take());
            }

            let mut progressed = false;
            if let Some((index, raw)) = hardware.try_recv() {
                if hardware.pending() == 0 {
                    hardware_seconds += busy_since.take().unwrap().elapsed().as_secs_f64();
                }
                let mut feature = in_flight.remove(&index).expect("收到未派发或重复的硬件结果");
                assert_eq!(raw["sample_id"], index);
                let result = &mut self.difftest;
                result.timing.push(json!({"sample_id":index,"emu_seconds":raw["elapsed"],
                    "known_rule":raw["mismatch"]["known_rule"]}));
                let mut observed = super::report::difftest_observation(&raw);
                let sample = &self.judged[index].as_ref().unwrap()["sample"];
                let cause = isa.expected_cause(&sample["result"]);
                if let Some(mut finding) =
                    super::oracle::ThreeWayOracle.compare(&json!({"isla_cause":cause}), &observed)
                {
                    finding["sample_id"] = json!(index);
                    super::report::group_finding(
                        &mut result.groups,
                        &mut finding,
                        &self.records[index]["actual_identity"],
                        index,
                    );
                    if finding["infrastructure"] != true {
                        result.record_root_cause_group(&observed, index, finding["filtered"] == true);
                    }
                    observed["classification"] = finding["classification"].clone();
                    observed["duplicate_of"] = finding["duplicate_of"].clone();
                    result.record_finding(&finding);
                    feature.mismatch = Some(finding.clone());
                    result.findings.push(finding);
                } else {
                    result.agree += 1;
                }
                observed["sample"] = sample.clone();
                serde_json::to_writer(&mut output, &observed).unwrap();
                writeln!(output).unwrap();
                output.flush().unwrap();
                self.observe(options, classes, schedule, index, Some(feature));
                schedule.complete();
                progressed = true;
            }

            if let Some(queue) = prepared.as_ref().filter(|_| hardware.pending() < workers) {
                match queue.try_recv() {
                    Ok(mut input) if hardware.stop_reason().is_none() => {
                        let index = self.samples.len();
                        input.assign_sample_id(index as u64);
                        if let Some(row) = &input.judged {
                            assert!(input.certificate.is_some(), "上硬件前必须认证");
                            let sample = serde_json::from_value(row["sample"].clone()).unwrap();
                            let started = Instant::now();
                            if hardware.submit_one(index, sample) {
                                busy_since.get_or_insert(started);
                                let feature = self.push(input).unwrap();
                                assert!(in_flight.insert(index, feature).is_none());
                            }
                        } else {
                            let feature = self.push(input);
                            assert!(feature.is_none());
                            self.observe(options, classes, schedule, index, None);
                            schedule.complete();
                        }
                        progressed = true;
                    }
                    Ok(_) | Err(TryRecvError::Disconnected) => drop(prepared.take()),
                    Err(TryRecvError::Empty) => (),
                }
            }

            if prepared.is_none() && hardware.pending() == 0 {
                break;
            }
            if progressed {
                heartbeat = Instant::now() + heartbeat_interval;
                continue;
            }
            let mut select = Select::new();
            if hardware.pending() > 0 {
                hardware.register_completion(&mut select);
            }
            if let Some(queue) = prepared.as_ref().filter(|_| hardware.pending() < workers) {
                select.recv(queue);
            }
            if prepared.is_some() {
                select.recv(&schedule.producer_stop.cancelled);
            }
            if hardware.pending() == 0 {
                select.ready();
            } else if select.ready_timeout(heartbeat.saturating_duration_since(Instant::now())).is_err() {
                let completed = self.difftest.timing.len();
                eprintln!(
                    "[FUZZ_CAMPAIGN_HEARTBEAT] {}",
                    json!({"phase":"difftest","completed":completed,"total":completed+hardware.pending()})
                );
                heartbeat = Instant::now() + heartbeat_interval;
            }
        }
        assert!(in_flight.is_empty());
        super::io::write_lines(&options.output.join("hardware-timing.jsonl"), &self.difftest.timing);
        super::io::write_lines(&options.output.join("findings.jsonl"), &self.difftest.findings);
        hardware_seconds
    }
}

pub(super) fn run<B: BV>(
    options: &Options,
    corpus: &[Sample],
    source_corpus: &[Sample],
    directory: &Directory,
    paths: &[ResidentPath<B>],
    facts: &[FastFacts],
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    _executor: &mut (impl Executor<Input = super::classifier::Job, Output = super::classifier::Outcome> + Send),
    threads: usize,
) -> (Vec<Sample>, Vec<Value>, Vec<Option<Value>>, Value) {
    let started = Instant::now();
    let legacy_isa = match options.difftest.as_ref() {
        Some(Selection::Legacy(config)) => Some(super::platform::legacy::feedback_isa(config)),
        _ => None,
    };
    let isa = match options.difftest.as_ref() {
        Some(Selection::Unified { platform, .. }) => Some(platform.isa()),
        Some(Selection::Legacy(_)) => legacy_isa.as_ref().map(|isa| isa as &dyn crate::isarch::isa::Isa),
        None => target.sample_isa(),
    };
    {
        let classes = directory.classes.keys().cloned().collect::<Vec<_>>();
        let mut targets_by_path = BTreeMap::<_, Vec<_>>::new();
        for (index, class) in classes.iter().enumerate() {
            targets_by_path.entry(class.path_signature).or_default().push(index);
        }
        let initial_identities = corpus
            .iter()
            .map(|sample| classes.iter().find(|key| directory.classes[*key].1 == sample.sample_id).unwrap().clone())
            .collect::<Vec<_>>();
        let initial_features: Vec<_> = if options.feedback {
            corpus
                .iter()
                .zip(&initial_identities)
                .map(|(sample, identity)| {
                    super::feedback::extract(sample, identity, isa.expect("覆盖反馈需要指令集实现"))
                })
                .collect()
        } else {
            initial_identities
                .iter()
                .map(|id| super::feedback::Feature {
                    identity: id.clone(),
                    buckets: std::collections::BTreeSet::new(),
                    potential: 0,
                    mismatch: None,
                })
                .collect()
        };
        let mut coverage = CoverageFeedback::default();
        let mut entries = classes.iter().map(|_| Vec::<CorpusEntry>::new()).collect::<Vec<_>>();
        for ((sample, identity), feature) in corpus.iter().zip(&initial_identities).zip(initial_features) {
            coverage.observe(sample.sample_id, &feature);
            let index = classes.iter().position(|key| key == identity).unwrap();
            entries[index].push(CorpusEntry {
                sample: sample.clone(),
                feature,
                input_id: format!("initial:{}", sample.sample_id),
                origin: "initial",
                selections: 0,
                children_executed: 0,
                children_novel_buckets: 0,
                children_known_bugs: 0,
                children_new_disagreements: 0,
            });
        }
        let initial_coverage = coverage.summary();
        let scores = entries.iter().map(|list| coverage.score(&list[0].feature)).collect::<Vec<_>>();
        let (controls, control_records) = if options.control_percent > 0 {
            let mut replay_options = options.clone();
            replay_options.mode = Mode::ReplayLog;
            let (samples, records, audit) = super::replay::prepare(&replay_options, corpus, source_corpus);
            super::io::write_json(&options.output.join("control-input-audit.json"), &audit);
            (samples, records)
        } else {
            (Vec::new(), Vec::new())
        };
        let quota = options.budget.map(|budget| budget.div_ceil(classes.len()));
        // 有限配额把对照放在末尾。不限时按每百个编号安排同一比例的对照。
        let guided_budget =
            options.budget.map(|budget| budget - ((budget as u128 * options.control_percent as u128) / 100) as usize);
        // 命令入口安装整场停止域，每个求解线程自行登记可中断的查询。
        let program_checks = program_control::active();
        let model_cancellation = options.difftest.is_none().then(difftest::CampaignCancellation::new);
        let mut hardware = options.difftest.clone().map(|settings| settings.start(&options.output));
        let producer_threads = options
            .fuzz_producers
            .unwrap_or_else(|| threads.max(1).min(options.budget.unwrap_or(threads.max(1)).max(1)));
        let workers = options.difftest.as_ref().map_or(threads, Selection::workers);
        let prepared_capacity = prepared_capacity(workers, producer_threads);
        let schedule = Arc::new(CampaignSchedule {
            state: Mutex::new(Schedule {
                entries,
                coverage,
                hits: vec![0; classes.len()],
                weighted: FeedbackScheduler::new(scores, options.budget),
                baseline: ClassScheduler::new(classes.len(), options.budget),
                pending: 0,
                idle_producers: vec![None; producer_threads],
            }),
            changed: Condvar::new(),
            producer_stop: ProducerStop::default(),
        });
        let stop_listener = program_control::StopListener::new({
            let schedule = schedule.clone();
            move || schedule.stop("cancelled")
        });

        let mut results = Results {
            samples: Vec::new(),
            records: Vec::new(),
            judged: Vec::new(),
            certificates: Vec::new(),
            parent_entries: Vec::new(),
            mutant_buckets: BTreeSet::new(),
            observations: Vec::new(),
            corpus_log: BufWriter::new(std::fs::File::create(options.output.join("corpus-added.jsonl")).unwrap()),
            difftest: DifftestResults {
                rules: options.difftest.as_ref().into_iter().flat_map(Selection::rule_ids).map(|id| (id, 0)).collect(),
                ..Default::default()
            },
        };
        let (prepared_tx, prepared_rx) = crossbeam::channel::bounded(prepared_capacity);
        #[cfg(test)]
        let test_executor = Mutex::new(_executor);
        let (preparation, hardware_seconds) = std::thread::scope(|scope| {
            let classes = &classes;
            let targets_by_path = &targets_by_path;
            let schedule = schedule.as_ref();
            let controls = &controls;
            let control_records = &control_records;
            let results = &mut results;
            let hardware = &mut hardware;
            #[cfg(test)]
            let test_executor = &test_executor;
            let consumer = scope.spawn(move || {
                let guard = CampaignStopGuard::new(schedule, "consumer-panic");
                let seconds = if let Some(hardware) = hardware {
                    results.receive_hardware(
                        options,
                        classes,
                        schedule,
                        hardware,
                        isa.expect("差分执行需要指令集实现"),
                        prepared_rx,
                        workers,
                    )
                } else {
                    for mut input in prepared_rx {
                        let index = results.samples.len();
                        input.assign_sample_id(index as u64);
                        let feature = results.push(input);
                        results.observe(options, classes, schedule, index, feature);
                        schedule.complete();
                    }
                    0.0
                };
                guard.disarm();
                seconds
            });
            let mut producers = Vec::with_capacity(producer_threads);
            let producer_stop_guard = CampaignStopGuard::new(schedule, "producer-panic");
            for producer_index in 0..producer_threads {
                let prepared_tx = prepared_tx.clone();
                producers.push(scope.spawn(move || {
                    let guard = CampaignStopGuard::new(schedule, "producer-panic");
                    let _checks = program_control::CheckScope::enter(program_checks);
                    let mut preparation = Preparation::default();
                    let mut last_scores = Vec::new();
                    // 每个求解器有独立历史。历史只追加阻断条件，已证实的耗尽持续有效。
                    let mut exhausted = BTreeSet::new();
                    let mut config = Config::new();
                    config.set_param_value("model", "true");
                    let context = Context::new(config);
                    let mut mutators = BTreeMap::new();
                    let mut solvers = paths
                        .iter()
                        .map(|path| Solver::from_checkpoint(&context, path.checkpoint.clone()))
                        .collect::<Vec<_>>();
                    let mut classify = |sample: &Sample, certified| {
                        #[cfg(test)]
                        if paths.is_empty() {
                            return Ok(super::classifier::classify(
                                &mut **test_executor.lock().unwrap(), std::slice::from_ref(sample), certified, 1,
                            ).pop().unwrap());
                        }
                        super::classifier::classify_input(sample, certified, paths, &mut solvers, facts, shared, target)
                    };
                    'produce: loop {
                        let scheduled = {
                            let mut state = schedule.state.lock().unwrap();
                            if schedule.producer_stop.requested() || difftest::cancelled_requested() {
                                break;
                            }
                            let (scheduler, position) = state.scheduler(options.feedback);
                            let Some(parent_index) = scheduler.next_batch(1).pop() else {
                                schedule.producer_stop.finish(&schedule.changed, "budget-exhausted");
                                break;
                            };
                            let id = position as u64;
                            if last_scores != state.weighted.scores {
                                last_scores.clone_from(&state.weighted.scores);
                                preparation.scores.push(json!({"begin":id,"scores":last_scores}));
                            }
                            let mut rng = random_stream(options.random_seed, &options.scenario, id);
                            let is_control = guided_budget.map_or(
                                id % 100 >= (100 - options.control_percent) as u64,
                                |guided| id >= guided as u64,
                            );
                            let scheduled = if is_control {
                                if options.budget.is_none() && options.control_percent == 100 && controls.is_empty() {
                                    schedule.producer_stop.stop(&schedule.changed, "candidates-exhausted");
                                    break;
                                }
                                (!controls.is_empty()).then(|| {
                                    let index = (rng.next_u64() % controls.len() as u64) as usize;
                                    let mut sample = controls[index].clone();
                                    sample.sample_id = id;
                                    let mut record = control_records[index].clone();
                                    record["sample_id"] = json!(id);
                                    record["control_source_sample_id"] = control_records[index]["sample_id"].clone();
                                    record["form"] = json!("recorded_control");
                                    let key = classes
                                        .iter()
                                        .find(|key| {
                                            key.path_signature == record["parent_path_signature"].as_u64().unwrap()
                                                && directory.classes[*key].0 as u64
                                                    == record["parent_class_id"].as_u64().unwrap()
                                        })
                                        .unwrap();
                                    record["parent_corpus_entry"] =
                                        json!({"identity":key,"input_id":format!("initial:{}", directory.classes[key].1)});
                                    Scheduled::Control(sample, record)
                                })
                            } else {
                                let parent_identity = &classes[parent_index];
                                let candidates = neighbors(parent_identity, classes, &state.hits);
                                let use_neighbor = rng.next_u64() & 1 != 0 && !candidates.is_empty();
                                let within_quota = |index: usize| options.feedback || quota.is_none_or(|quota| state.hits[index] < quota);
                                let available = |parent, entry, target| {
                                    !exhausted.contains(&(parent, entry, target))
                                        && (target == parent || within_quota(target))
                                };
                                let select_entry = select_corpus_entry(
                                    &state.entries[parent_index],
                                    options.feedback.then_some(&state.coverage),
                                    |entry| available(parent_index, entry, parent_index)
                                        || candidates.iter().any(|target| available(parent_index, entry, *target)),
                                );
                                let Some(entry_index) = select_entry else {
                                    let has_work = !controls.is_empty()
                                        || state.entries.iter().enumerate().any(|(parent, entries)| {
                                            let targets = &targets_by_path[&classes[parent].path_signature];
                                            (0..entries.len()).any(|entry| {
                                                targets.iter().any(|target| available(parent, entry, *target))
                                            })
                                        });
                                    if has_work {
                                        state.scheduler(options.feedback).0.on_batch_end(1);
                                        preparation.exhausted += 1;
                                    } else {
                                        // 待发、硬件执行和未提交的反馈都可能引入新父本。
                                        let generation = state.coverage.additions.len();
                                        state.idle_producers[producer_index] = Some(generation);
                                        if state.pending == 0 && state.idle_producers.iter().all(|idle| *idle == Some(generation)) {
                                            schedule.producer_stop.stop(&schedule.changed, "candidates-exhausted");
                                            break;
                                        }
                                        drop(schedule.changed.wait(state).unwrap());
                                    }
                                    continue 'produce;
                                };
                                let within = available(parent_index, entry_index, parent_index);
                                let neighbor_quota = candidates.iter().any(|index| within_quota(*index));
                                let mut targets = candidates.into_iter().filter(|target| available(parent_index, entry_index, *target));
                                let target_index = if within && !use_neighbor {
                                    parent_index
                                } else if options.feedback {
                                    let distance = |index: usize| {
                                        parent_identity
                                            .guard_vector
                                            .bytes()
                                            .zip(classes[index].guard_vector.bytes())
                                            .filter(|(a, b)| a != b)
                                            .count()
                                    };
                                    targets
                                        .min_by(|a, b| {
                                            distance(*a)
                                                .cmp(&distance(*b))
                                                .then_with(|| {
                                                    ((state.hits[*a] + 1) as f64 / state.weighted.scores[*a])
                                                        .total_cmp(&((state.hits[*b] + 1) as f64 / state.weighted.scores[*b]))
                                                })
                                                .then(a.cmp(b))
                                        })
                                        .or(within.then_some(parent_index))
                                        .expect("所选父本必须有可调度目标")
                                } else {
                                    targets.next().or(within.then_some(parent_index)).expect("所选父本必须有可调度目标")
                                };
                                let entry = &mut state.entries[parent_index][entry_index];
                                entry.selections += 1;
                                let parent = &entry.sample;
                                let identity = &classes[target_index];
                                let neighbor = target_index != parent_index;
                                let mut record = json!({"sample_id":id,"operator":if neighbor {"B"} else {"A"},"form":if neighbor {"neighbor"} else {"within_class"},"parent_sample_id":parent.sample_id,"parent_path_signature":parent.path_signature,"parent_class_id":parent.class_id,"target_identity":identity});
                                record["parent_corpus_entry"] = json!({"identity":parent_identity,"input_id":entry.input_id});
                                if use_neighbor && !neighbor && !neighbor_quota {
                                    record["schedule_reason"] = json!("邻类额度已用完");
                                }
                                Some(Scheduled::Mutation {
                                    job: Job { parent: parent.clone(), record, rng },
                                    parent_entry: (parent_index, entry_index),
                                    target_index,
                                })
                            };
                            state.scheduler(options.feedback).0.on_batch_end(1);
                            if scheduled.is_some() {
                                state.idle_producers[producer_index] = None;
                                state.pending += 1;
                            }
                            scheduled
                        };
                        let generate_started = Instant::now();
                        let generated = match scheduled {
                            Some(Scheduled::Control(sample, record)) => Some((sample, record, None)),
                            Some(Scheduled::Mutation { mut job, parent_entry, target_index }) => {
                                preparation.attempts += 1;
                                let signature = job.parent.path_signature;
                                let mutator = mutators.entry(signature).or_insert_with(|| {
                                    super::mutator::SolverMutator::new(
                                        paths.iter().find(|path| path.signature == signature).unwrap(),
                                        &context,
                                        shared,
                                        target,
                                    )
                                });
                                let outcome = mutator.generate(&job.parent, &job.record, &mut job.rng);
                                let Some(candidate) = until_program_stop(outcome, "求解器变异失败") else {
                                    break 'produce;
                                };
                                if candidate.is_none() {
                                    assert!(exhausted.insert((parent_entry.0, parent_entry.1, target_index)));
                                    schedule.complete();
                                }
                                candidate.map(|sample| {
                                    job.record["changes"] = json!(*mutator.changes.borrow());
                                    (sample, job.record, Some(parent_entry))
                                })
                            }
                            None => None,
                        };
                        preparation.generate_seconds += generate_started.elapsed().as_secs_f64();
                        if difftest::cancelled_requested() {
                            break;
                        }
                        let Some((sample, mut record, parent_entry)) = generated else {
                            preparation.exhausted += 1;
                            continue;
                        };
                        let direct_certified = options.difftest.is_some() && !options.certify_all;
                        let classification_started = Instant::now();
                        let Some(mut judged) = until_program_stop(classify(&sample, direct_certified), "fuzz 判定失败") else {
                            break 'produce;
                        };
                        if direct_certified {
                            preparation.certify_seconds += classification_started.elapsed().as_secs_f64();
                        } else {
                            preparation.fast_seconds += classification_started.elapsed().as_secs_f64();
                        }
                        if difftest::cancelled_requested() {
                            break;
                        }
                        let actual = judged.as_ref().map(|row| directory.identity(&options.scenario, row));
                        record["actual_identity"] = json!(actual);
                        if !record["target_identity"].is_null() {
                            assert_eq!(record["target_identity"], json!(actual), "求解器 mutant 未命中目标类");
                        }
                        let feature = actual.as_ref().map(|identity| {
                            if options.feedback {
                                let concrete_sample = serde_json::from_value(judged.as_ref().unwrap()["sample"].clone()).unwrap();
                                super::feedback::extract(&concrete_sample, identity, isa.expect("覆盖反馈需要指令集实现"))
                            } else {
                                Feature { identity: identity.clone(), buckets: BTreeSet::new(), potential: 0, mismatch: None }
                            }
                        });
                        let needs_certificate = feature.as_ref().is_some_and(|feature| {
                            options.certify_all
                                || options.difftest.is_some()
                                || (options.feedback && schedule.state.lock().unwrap().coverage.is_novel(feature))
                        });
                        let certificate = if needs_certificate {
                            let certified = if direct_certified {
                                judged.clone()
                            } else {
                                let certified_started = Instant::now();
                                let Some(certified) = until_program_stop(classify(&sample, true), "fuzz 认证判定失败") else {
                                    break 'produce;
                                };
                                preparation.certify_seconds += certified_started.elapsed().as_secs_f64();
                                assert_eq!(judged, certified, "快档与认证档结果不同");
                                certified
                            };
                            record["actual_certified"] = json!(true);
                            Some(certified.unwrap())
                        } else {
                            None
                        };
                        if let Some(identity) = &actual {
                            let class = classes.iter().position(|key| key == identity).expect("完整类目录中缺少实际类");
                            schedule.state.lock().unwrap().hits[class] += 1;
                            judged.as_mut().unwrap()["sample"]["class_id"] = json!(directory.classes[identity].0);
                        }
                        let prepared = Prepared { sample, record, judged, certificate, feature, parent_entry };
                        if !send_prepared(&prepared_tx, prepared, schedule) {
                            break 'produce;
                        }
                    }
                    guard.disarm();
                    preparation
                }));
            }
            producer_stop_guard.disarm();
            drop(prepared_tx);
            let mut preparation = Preparation::default();
            for producer in producers {
                let local = match producer.join() {
                    Ok(local) => local,
                    Err(panic) => std::panic::resume_unwind(panic),
                };
                preparation.attempts += local.attempts;
                preparation.exhausted += local.exhausted;
                preparation.generate_seconds += local.generate_seconds;
                preparation.fast_seconds += local.fast_seconds;
                preparation.certify_seconds += local.certify_seconds;
                preparation.scores.extend(local.scores);
            }
            let hardware_seconds = consumer.join().unwrap();
            (preparation, hardware_seconds)
        });
        drop(stop_listener);
        let production_stop = schedule.producer_stop.reason();
        let cancellation = model_cancellation
            .as_ref()
            .and_then(difftest::CampaignCancellation::reason)
            .or_else(|| hardware.as_ref().and_then(DifftestExecutor::stop_reason));
        drop(hardware);
        let (stop_reason, stop_signal) = match cancellation {
            Some("program-timeout") => ("program-timeout", None),
            Some(signal) => ("signal", Some(signal)),
            None => (production_stop.expect("正常停止必须有明确原因"), None),
        };
        let schedule = Arc::into_inner(schedule).unwrap_or_else(|| panic!("调度状态仍被引用"));
        let schedule = schedule.state.into_inner().unwrap();
        if cancellation.is_none() {
            assert_eq!(schedule.pending, 0, "正常停止时必须处理全部已调度结果");
        }
        write_corpus_lineage(&options.output, &schedule.entries);
        let coverage = schedule.coverage;
        let cancelled = cancellation.is_some();
        eprintln!(
            "[FUZZ_CAMPAIGN_STOP] {}",
            json!({"reason":stop_reason,"signal":stop_signal,"mutants":results.samples.len(),
            "budget":options.budget,"attempts":preparation.attempts,"exhausted":preparation.exhausted,"seconds":started.elapsed().as_secs_f64()})
        );
        results.difftest.write_summary(&options.output);
        super::io::write_json(
            &options.output.join("feedback-summary.json"),
            &json!({"mode":if options.feedback {"coverage"} else {"none"},"initial":initial_coverage,
                "final":coverage.summary(),"mutant_class_value_buckets":results.mutant_buckets.len()}),
        );
        super::io::write_lines(&options.output.join("feedback-observations.jsonl"), &results.observations);
        super::io::write_lines(&options.output.join("schedule-scores.jsonl"), &preparation.scores);
        super::io::write_lines(&options.output.join("certified.jsonl"), &results.certificates);
        (
            results.samples,
            results.records,
            results.judged,
            json!({"campaign_seconds":started.elapsed().as_secs_f64(),"producers":producer_threads,"prepared_capacity":prepared_capacity,"generate_seconds":preparation.generate_seconds,
                "fast_seconds":preparation.fast_seconds,"hardware_seconds":hardware_seconds,
                "certify_seconds":preparation.certify_seconds,"solver_attempts":preparation.attempts,
                "exhausted_requests":preparation.exhausted,"certified":results.certificates.len(),
                "corpus_added":coverage.additions.len(),"cancelled":cancelled,"stop_reason":stop_reason,"stop_signal":stop_signal}),
        )
    }
}

#[cfg(test)]
#[path = "campaign/tests.rs"]
pub(super) mod tests;
