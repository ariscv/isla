//! 按输入安排变异，硬件结果完成即提交覆盖与评分。
use super::{
    corpus::{ClassIdentity, Directory},
    difftest::{self, DifftestExecutor},
    feedback::{CoverageFeedback, Feature},
    generation::{GenerationPool, Job},
    random_stream, Executor, Feedback, LogFeedback, Mode, Options, Oracle, Scheduler,
};
use crate::isarch::{resident::ResidentPath, target::Target};
use crossbeam::channel::{Receiver, Select, TryRecvError};
use isla_lib::{bitvector::BV, executor::samples::Sample, ir::SharedState};
use rand::RngCore;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::sync::Mutex;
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
    selections: usize,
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

struct Results<'a> {
    samples: Vec<Sample>,
    records: Vec<Value>,
    judged: Vec<Option<Value>>,
    certificates: Vec<Value>,
    mutant_buckets: BTreeSet<(ClassIdentity, String)>,
    observations: Vec<Value>,
    corpus_log: BufWriter<std::fs::File>,
    log_feedback: &'a mut LogFeedback,
    difftest: DifftestResults,
}

impl Results<'_> {
    fn push(&mut self, input: Prepared) -> Option<Feature> {
        assert_eq!(input.sample.sample_id as usize, self.samples.len());
        self.samples.push(input.sample);
        self.records.push(input.record);
        self.judged.push(input.judged);
        self.certificates.extend(input.certificate);
        input.feature
    }

    fn observe(
        &mut self,
        options: &Options,
        classes: &[ClassIdentity],
        schedule: &Mutex<Schedule>,
        index: usize,
        feature: Option<Feature>,
    ) {
        let mut schedule = schedule.lock().unwrap();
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
            let added = json!({"identity":feature.identity,"input_id":input_id,
                "parent":self.records[index]["parent_corpus_entry"],"sample":sample});
            schedule.coverage.on_corpus_add(index as u64);
            self.log_feedback.on_corpus_add(index as u64);
            let class_index = classes.iter().position(|key| key == &feature.identity).unwrap();
            let sample = serde_json::from_value(sample.clone()).unwrap();
            schedule.entries[class_index].push(CorpusEntry { sample, feature, input_id, selections: 0 });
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
        schedule: &Mutex<Schedule>,
        hardware: &mut DifftestExecutor,
        prepared: Receiver<Prepared>,
        workers: usize,
    ) -> f64 {
        let mut output = BufWriter::new(std::fs::File::create(options.output.join("difftest-results.jsonl")).unwrap());
        let mut prepared = Some(prepared);
        let mut in_flight = BTreeMap::<usize, Feature>::new();
        let mut busy_since: Option<Instant> = None;
        let mut hardware_seconds = 0.0;
        let mut heartbeat = Instant::now();
        loop {
            // 关闭待发队列会唤醒可能阻塞在投递上的生产端。硬件结果通道继续收取。
            if hardware.stop_reason().is_some() {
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
                let cause = super::testcase::memory_cause(&sample["result"]);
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
                    match finding["mismatch_category"].as_str().expect("三方判定缺少差分分类") {
                        "allowed_mismatch" => result.allowed_mismatches += 1,
                        "known_bug" => result.known_bugs += 1,
                        "unknown" => (),
                        category => panic!("未知差分分类：{category}"),
                    }
                    if finding["filtered"] == true {
                        result.filtered += 1;
                        if let Some(rule_id) = finding["rule_id"].as_str() {
                            *result.rules.entry(rule_id.into()).or_default() += 1;
                        }
                    } else if finding["mismatch_category"] == "unknown" && finding["duplicate"] == true {
                        result.duplicate_unknown += 1;
                    }
                    if finding["infrastructure"] == true {
                        result.infrastructure += 1;
                    }
                    feature.mismatch = Some(finding.clone());
                    self.log_feedback.on_mismatch(index as u64, &finding);
                    result.findings.push(finding);
                } else {
                    result.agree += 1;
                }
                observed["sample"] = sample.clone();
                serde_json::to_writer(&mut output, &observed).unwrap();
                writeln!(output).unwrap();
                output.flush().unwrap();
                self.observe(options, classes, schedule, index, Some(feature));
                progressed = true;
            }

            if let Some(queue) = prepared.as_ref().filter(|_| hardware.pending() < workers) {
                match queue.try_recv() {
                    Ok(input) if hardware.stop_reason().is_none() => {
                        let index = input.sample.sample_id as usize;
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
                heartbeat = Instant::now();
                continue;
            }
            let mut select = Select::new();
            if hardware.pending() > 0 {
                hardware.register_completion(&mut select);
            }
            if let Some(queue) = prepared.as_ref().filter(|_| hardware.pending() < workers) {
                select.recv(queue);
            }
            let _ = select.ready_timeout(Duration::from_millis(50));
            if hardware.pending() > 0 && heartbeat.elapsed() >= Duration::from_secs(30) {
                let completed = self.difftest.timing.len();
                eprintln!(
                    "[FUZZ_CAMPAIGN_HEARTBEAT] {}",
                    json!({"phase":"difftest","completed":completed,"total":completed+hardware.pending()})
                );
                heartbeat = Instant::now();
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
    directory: &Directory,
    paths: &[ResidentPath<B>],
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    executor: &mut impl Executor<Input = super::classifier::Job, Output = super::classifier::Outcome>,
    feedback: &mut LogFeedback,
    threads: usize,
) -> (Vec<Sample>, Vec<Value>, Vec<Option<Value>>, Value) {
    let started = Instant::now();
    GenerationPool::with(paths, shared, target, threads, |generator| {
        let classes = directory.classes.keys().cloned().collect::<Vec<_>>();
        let initial_identities = corpus
            .iter()
            .map(|sample| classes.iter().find(|key| directory.classes[*key].1 == sample.sample_id).unwrap().clone())
            .collect::<Vec<_>>();
        let initial_features: Vec<_> = if options.feedback {
            corpus
                .iter()
                .zip(&initial_identities)
                .map(|(sample, identity)| super::feedback::extract(sample, identity))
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
                selections: 0,
            });
        }
        let initial_coverage = coverage.summary();
        let scores = entries.iter().map(|list| coverage.score(&list[0].feature)).collect::<Vec<_>>();
        let schedule = Mutex::new(Schedule {
            entries,
            coverage,
            hits: vec![0; classes.len()],
            weighted: FeedbackScheduler::new(scores, options.budget),
            baseline: ClassScheduler::new(classes.len(), options.budget),
        });
        let (controls, control_records) = if options.control_percent > 0 {
            let mut replay_options = options.clone();
            replay_options.mode = Mode::ReplayLog;
            let (samples, records, audit) = super::replay::prepare(&replay_options, corpus);
            super::io::write_json(&options.output.join("control-input-audit.json"), &audit);
            (samples, records)
        } else {
            (Vec::new(), Vec::new())
        };
        let quota = options.budget.map(|budget| budget.div_ceil(classes.len()));
        // 有限配额把对照放在末尾。不限时按每百个编号安排同一比例的对照。
        let guided_budget =
            options.budget.map(|budget| budget - ((budget as u128 * options.control_percent as u128) / 100) as usize);
        let model_cancellation = options.difftest.is_none().then(difftest::CampaignCancellation::new);
        let mut hardware = options.difftest.clone().map(DifftestExecutor::new);
        let mut produce = |publish: &mut dyn FnMut(Prepared) -> bool| {
            let mut preparation = Preparation::default();
            let mut last_scores = Vec::new();
            let mut consecutive_exhausted = 0;
            let mut next_id = 0u64;
            let stop = loop {
                if difftest::cancelled_requested() {
                    break "cancelled";
                }
                let mut state = schedule.lock().unwrap();
                let (scheduler, id): (&mut dyn Scheduler, u64) = if options.feedback {
                    let id = state.weighted.position as u64;
                    (&mut state.weighted, id)
                } else {
                    let id = state.baseline.position as u64;
                    (&mut state.baseline, id)
                };
                let Some(parent_index) = scheduler.next_batch(1).pop() else {
                    break if next_id == 0 && preparation.exhausted > 0 {
                        "candidates-exhausted"
                    } else {
                        "budget-exhausted"
                    };
                };
                scheduler.on_batch_end(1);
                if last_scores != state.weighted.scores {
                    last_scores.clone_from(&state.weighted.scores);
                    preparation.scores.push(json!({"begin":next_id,"scores":last_scores}));
                }
                let mut rng = random_stream(options.random_seed, &options.scenario, id);
                let generate_start = Instant::now();
                let is_control = guided_budget
                    .map_or(id % 100 >= (100 - options.control_percent) as u64, |guided| id >= guided as u64);
                let generated = if is_control {
                    drop(state);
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
                                    && directory.classes[*key].0 as u64 == record["parent_class_id"].as_u64().unwrap()
                            })
                            .unwrap();
                        record["parent_corpus_entry"] =
                            json!({"identity":key,"input_id":format!("initial:{}",directory.classes[key].1)});
                        (sample, record)
                    })
                } else {
                    let parent_identity = &classes[parent_index];
                    let Schedule { entries, coverage, hits, weighted, .. } = &mut *state;
                    let entries = &mut entries[parent_index];
                    let entry_index = if options.feedback {
                        (0..entries.len())
                            .min_by(|a, b| {
                                ((entries[*a].selections + 1) as f64 / coverage.score(&entries[*a].feature))
                                    .total_cmp(
                                        &((entries[*b].selections + 1) as f64 / coverage.score(&entries[*b].feature)),
                                    )
                                    .then(a.cmp(b))
                            })
                            .unwrap()
                    } else {
                        0
                    };
                    entries[entry_index].selections += 1;
                    let entry = &entries[entry_index];
                    let parent = &entry.sample;
                    let candidates = neighbors(parent_identity, &classes, hits);
                    let use_neighbor = rng.next_u64() & 1 != 0 && !candidates.is_empty();
                    let targets = if use_neighbor {
                        candidates
                            .into_iter()
                            .filter(|i| options.feedback || quota.is_none_or(|quota| hits[*i] < quota))
                            .collect::<Vec<_>>()
                    } else {
                        vec![parent_index]
                    };
                    let target_index = if options.feedback && !targets.is_empty() {
                        let distance = |index: usize| {
                            parent_identity
                                .guard_vector
                                .bytes()
                                .zip(classes[index].guard_vector.bytes())
                                .filter(|(a, b)| a != b)
                                .count()
                        };
                        *targets
                            .iter()
                            .min_by(|a, b| {
                                distance(**a)
                                    .cmp(&distance(**b))
                                    .then_with(|| {
                                        ((hits[**a] + 1) as f64 / weighted.scores[**a])
                                            .total_cmp(&((hits[**b] + 1) as f64 / weighted.scores[**b]))
                                    })
                                    .then(a.cmp(b))
                            })
                            .unwrap()
                    } else {
                        targets.first().copied().unwrap_or(parent_index)
                    };
                    let identity = &classes[target_index];
                    let neighbor = target_index != parent_index;
                    let mut record = json!({"sample_id":id,"operator":if neighbor {"B"} else {"A"},"form":if neighbor {"neighbor"} else {"within_class"},"parent_sample_id":parent.sample_id,"parent_path_signature":parent.path_signature,"parent_class_id":parent.class_id,"target_identity":identity});
                    record["avoid_known_ppn_overflow"] = json!(options.avoid_known_ppn_overflow);
                    record["parent_corpus_entry"] = json!({"identity":parent_identity,"input_id":entry.input_id});
                    if use_neighbor && !neighbor {
                        record["schedule_reason"] = json!("邻类额度已用完");
                    }
                    let job = Job { target_index, parent: parent.clone(), record, rng };
                    drop(state);
                    preparation.attempts += 1;
                    generator.submit(vec![job]);
                    let (completed_id, result) = generator.drain().pop().unwrap();
                    assert_eq!(completed_id, id);
                    result
                };
                preparation.generate_seconds += generate_start.elapsed().as_secs_f64();
                if difftest::cancelled_requested() {
                    break "cancelled";
                }
                let Some((mut sample, mut record)) = generated else {
                    preparation.exhausted += 1;
                    consecutive_exhausted += 1;
                    // 保留连续尝试的机会，避免单个类无法变异时提前结束整场。
                    if consecutive_exhausted == 256 {
                        break "candidates-exhausted";
                    }
                    continue;
                };
                consecutive_exhausted = 0;
                sample.sample_id = next_id;
                record["sample_id"] = json!(next_id);

                let fast_start = Instant::now();
                let mut judged =
                    super::classifier::classify(executor, std::slice::from_ref(&sample), false, 1).pop().unwrap();
                preparation.fast_seconds += fast_start.elapsed().as_secs_f64();
                if difftest::cancelled_requested() {
                    break "cancelled";
                }
                let actual = judged.as_ref().map(|row| directory.identity(&options.scenario, row));
                record["actual_identity"] = json!(actual);
                if !record["target_identity"].is_null() {
                    assert_eq!(record["target_identity"], json!(actual), "求解器 mutant 未命中目标类");
                }
                let feature = actual.as_ref().map(|identity| {
                    if options.feedback {
                        let concrete_sample =
                            serde_json::from_value(judged.as_ref().unwrap()["sample"].clone()).unwrap();
                        super::feedback::extract(&concrete_sample, identity)
                    } else {
                        Feature { identity: identity.clone(), buckets: BTreeSet::new(), potential: 0, mismatch: None }
                    }
                });
                if difftest::cancelled_requested() {
                    break "cancelled";
                }
                let certificate = feature
                    .as_ref()
                    .filter(|feature| {
                        options.certify_all
                            || options.difftest.is_some()
                            || (options.feedback && schedule.lock().unwrap().coverage.is_novel(feature))
                    })
                    .map(|_| {
                        let cert_start = Instant::now();
                        let certified = super::classifier::classify(executor, std::slice::from_ref(&sample), true, 1)
                            .pop()
                            .unwrap();
                        preparation.certify_seconds += cert_start.elapsed().as_secs_f64();
                        assert_eq!(judged, certified, "快档与认证档结果不同");
                        record["actual_certified"] = json!(true);
                        certified.unwrap()
                    });
                if difftest::cancelled_requested() {
                    break "cancelled";
                }
                if let Some(identity) = &actual {
                    let class = classes.iter().position(|key| key == identity).expect("完整类目录中缺少实际类");
                    schedule.lock().unwrap().hits[class] += 1;
                    judged.as_mut().unwrap()["sample"]["class_id"] = json!(directory.classes[identity].0);
                }
                if !publish(Prepared { sample, record, judged, certificate, feature }) {
                    break "cancelled";
                }
                next_id += 1;
                if next_id.is_multiple_of(256) {
                    eprintln!(
                        "[FUZZ_CAMPAIGN] {}",
                        json!({"mutants":next_id,"budget":options.budget,
                        "attempts":preparation.attempts,"exhausted":preparation.exhausted,"seconds":started.elapsed().as_secs_f64()})
                    );
                }
            };
            (preparation, stop)
        };

        let mut results = Results {
            samples: Vec::new(),
            records: Vec::new(),
            judged: Vec::new(),
            certificates: Vec::new(),
            mutant_buckets: BTreeSet::new(),
            observations: Vec::new(),
            corpus_log: BufWriter::new(std::fs::File::create(options.output.join("corpus-added.jsonl")).unwrap()),
            log_feedback: feedback,
            difftest: DifftestResults { rules: BTreeMap::from([("R-XS-001".into(), 0)]), ..Default::default() },
        };
        let ((preparation, production_stop), hardware_seconds) = if let Some(hardware) = &mut hardware {
            let workers = options.difftest.as_ref().unwrap().workers;
            let (tx, rx) = crossbeam::channel::bounded(workers * 2);
            std::thread::scope(|scope| {
                let consumer =
                    scope.spawn(|| results.receive_hardware(options, &classes, &schedule, hardware, rx, workers));
                let production = produce(&mut |input| tx.send(input).is_ok());
                drop(tx);
                (production, consumer.join().unwrap())
            })
        } else {
            let production = produce(&mut |input| {
                let index = input.sample.sample_id as usize;
                let feature = results.push(input);
                results.observe(options, &classes, &schedule, index, feature);
                true
            });
            (production, 0.0)
        };
        let cancellation = model_cancellation
            .as_ref()
            .and_then(difftest::CampaignCancellation::reason)
            .or_else(|| hardware.as_ref().and_then(DifftestExecutor::stop_reason));
        drop(hardware);
        let (stop_reason, stop_signal) = match cancellation {
            Some("program-timeout") => ("program-timeout", None),
            Some(signal) => ("signal", Some(signal)),
            None => {
                assert_ne!(production_stop, "cancelled", "待发队列在无取消原因时已关闭");
                (production_stop, None)
            }
        };
        let coverage = schedule.into_inner().unwrap().coverage;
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
        super::io::write_json(
            &options.output.join("ppn-preference-summary.json"),
            &json!({"enabled":options.avoid_known_ppn_overflow,"guided_requests":preparation.attempts,
                "retained_for_class":results.records.iter().filter(|r| r["ppn_overflow_retained_for_class"] == true).count()}),
        );
        super::io::write_lines(&options.output.join("certified.jsonl"), &results.certificates);
        (
            results.samples,
            results.records,
            results.judged,
            json!({"campaign_seconds":started.elapsed().as_secs_f64(),"generate_seconds":preparation.generate_seconds,
                "fast_seconds":preparation.fast_seconds,"hardware_seconds":hardware_seconds,
                "certify_seconds":preparation.certify_seconds,"solver_attempts":preparation.attempts,
                "exhausted_requests":preparation.exhausted,"certified":results.certificates.len(),
                "corpus_added":coverage.additions.len(),"cancelled":cancelled,"stop_reason":stop_reason,"stop_signal":stop_signal}),
        )
    })
}

#[cfg(test)]
#[path = "campaign/tests.rs"]
mod tests;
