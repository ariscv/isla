//! 流式发布 campaign 样本、差分证据与可重放的反馈记录。
use super::{corpus, CampaignSchedule, ClassIdentity, CorpusEntry, Directory, Schedule, Submission};
use crate::isarch::fuzz::{
    feedback::{self, Feature, FeedbackSelection, FeedbackState},
    io::{self, read_lines, write_json, JsonLines},
    report::{self, ReportWriter},
    Options, Oracle,
};
use crate::isarch::isa::Isa;
use isla_lib::executor::samples::Sample;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    time::Instant,
};

#[derive(Default)]
pub(super) struct DifftestResults {
    executed: usize,
    findings: usize,
    groups: BTreeMap<String, Value>,
    root_cause_groups: BTreeMap<String, Value>,
    rewarded: BTreeSet<String>,
    pub(super) rules: BTreeMap<String, usize>,
    agree: usize,
    infrastructure: usize,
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
        self.infrastructure += usize::from(finding["infrastructure"] == true);
    }

    pub(super) fn write_summary(&self, output: &Path) {
        write_json(
            &output.join("findings-summary.json"),
            &json!({"executed":self.executed,"agree":self.agree,"mismatch":self.findings-self.infrastructure,
                "filtered":self.filtered,"duplicate_unknown":self.duplicate_unknown,
                "allowed_mismatches":self.allowed_mismatches,"known_bugs":self.known_bugs,
                "new_disagreements":self.new_disagreements,
                "infrastructure_failures":self.infrastructure,"rule_counts":self.rules,
                "groups":self.groups.values().collect::<Vec<_>>(),
                "root_cause_groups":self.root_cause_groups.values().collect::<Vec<_>>() }),
        );
    }

    fn classify(
        &mut self,
        isa: &dyn Isa,
        raw: Value,
        sample: &Value,
        identity: &Value,
        index: usize,
    ) -> (Value, Option<Value>, bool) {
        let observed = report::difftest_observation(&raw);
        let expected = json!({"isla_cause":isa.expected_cause(&sample["result"])});
        let finding = super::super::oracle::ThreeWayOracle.compare(&expected, &observed);
        self.group(observed, finding, identity, index)
    }

    fn group(
        &mut self,
        mut observed: Value,
        mut finding: Option<Value>,
        identity: &Value,
        index: usize,
    ) -> (Value, Option<Value>, bool) {
        self.executed += 1;
        let mut new = false;
        if let Some(finding) = &mut finding {
            finding["sample_id"] = json!(index);
            report::group_finding(&mut self.groups, finding, identity, index);
            if finding["infrastructure"] != true {
                let key = &observed["mismatch"]["root_cause_key"];
                // 部分执行器提供一般失配分组。沿用该判定的字段和两侧结局作为根因依据。
                let root = if key.is_object() { key } else { &observed["mismatch"]["group_key"] };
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

#[derive(Default, Deserialize, Serialize)]
struct FeedbackRecord {
    #[serde(skip_serializing_if = "Option::is_none")]
    model: Option<Feature>,
    #[serde(skip_serializing_if = "Option::is_none")]
    points: Option<BTreeMap<String, u64>>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    perf: BTreeMap<String, u64>,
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

pub(super) struct CampaignOutput<'a> {
    isa: Option<&'a dyn Isa>,
    directory: &'a Directory,
    report: ReportWriter<'a>,
    corpus: JsonLines,
    admissions: JsonLines,
    feedback: JsonLines,
    observations: JsonLines,
    difftest: JsonLines,
    findings: JsonLines,
    hardware_timing: JsonLines,
    scores: JsonLines,
    hardware: DifftestResults,
    pub(super) completed: usize,
    pub(super) certified: usize,
}

impl<'a> CampaignOutput<'a> {
    pub(super) fn open(
        options: &'a Options,
        isa: Option<&'a dyn Isa>,
        directory: &'a Directory,
        corpus: &[Sample],
        classes: &[ClassIdentity],
        mut feedback: FeedbackState,
        selection: &FeedbackSelection,
    ) -> (Self, Schedule) {
        let corpus_file = options.output.join("corpus.jsonl");
        let source = options.corpus.as_ref().filter(|path| path.file_name().is_some_and(|name| name == "corpus.jsonl"));
        let resume = source.is_some_and(|path| {
            std::fs::canonicalize(path).unwrap()
                == std::fs::canonicalize(&corpus_file).unwrap_or_else(|_| corpus_file.clone())
        });
        if resume {
            assert!(corpus_file.is_file());
        }
        let source_dir = source.and_then(|path| path.parent());
        let admissions_file = "corpus-added.jsonl";
        let mut origins = BTreeMap::<u64, &'static str>::new();
        if let Some(source) = source_dir {
            for row in read_lines::<Value>(&source.join(admissions_file)) {
                let id = row["sample_id"].as_u64().expect("语料接纳缺少样本编号");
                let origin = match row["origin"].as_str().unwrap() {
                    "novel" => "novel",
                    "known_bug_seed" => "known_bug_seed",
                    value => panic!("未知语料来源：{value}"),
                };
                origins.insert(id, origin);
            }
        }
        let mut entries = classes.iter().map(|_| Vec::new()).collect::<Vec<_>>();
        for sample in corpus {
            let identity = directory.entry_identity(sample.sample_id);
            let index = classes.binary_search(identity).unwrap();
            if let Some(model) = feedback.model.as_mut() {
                use feedback::FeedbackSource;
                model.record(&feedback::extract(sample, identity, isa.expect("模型覆盖需要指令集实现")));
            }
            let origin = origins.get(&sample.sample_id).copied().unwrap_or("initial");
            let prefix = if origin == "initial" { "initial" } else { "mutant" };
            entries[index].push(CorpusEntry::new(sample.clone(), format!("{prefix}:{}", sample.sample_id), origin));
        }
        let mut state = Schedule::new(entries, feedback, selection != &FeedbackSelection::None, Instant::now());
        let stream = |name| JsonLines::open(&options.output.join(name), resume);
        let journal = "feedback-state.jsonl";
        let mut output = Self {
            isa,
            directory,
            report: ReportWriter::new(options, isa, directory, resume),
            corpus: stream("corpus.jsonl"),
            admissions: stream(admissions_file),
            feedback: stream(journal),
            observations: stream("feedback-observations.jsonl"),
            difftest: stream("difftest-results.jsonl"),
            findings: stream("findings.jsonl"),
            hardware_timing: stream("hardware-timing.jsonl"),
            scores: stream("schedule-scores.jsonl"),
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
            completed: 0,
            certified: 0,
        };

        if !resume {
            for sample in corpus {
                output.corpus.record(sample);
            }
        }
        if let Some(source) = source_dir {
            if !resume {
                for row in read_lines::<Value>(&source.join(admissions_file)) {
                    output.admissions.record(&row);
                }
            }
            for record in read_lines::<FeedbackRecord>(&source.join(journal)) {
                state.feedback.record(record.model.as_ref(), record.points.as_ref(), Some(&record.perf));
                if let Some(saved) = &record.difftest {
                    let (_, finding, _) = output.hardware.group(
                        saved.observation.clone(),
                        saved.finding.clone(),
                        &saved.identity,
                        saved.index,
                    );
                    if !saved.identity.is_null() {
                        let identity = serde_json::from_value(saved.identity.clone()).unwrap();
                        if let Ok(index) = classes.binary_search(&identity) {
                            update_class_findings(&mut state.findings[index], finding.as_ref());
                        }
                    }
                }
                if !resume {
                    output.feedback.record(&record);
                }
            }
        }
        // 历史记录恢复属于启动阶段，停滞计时从恢复完成后开始。
        state.progress.last_progress = Instant::now();
        (output, state)
    }

    pub(super) fn record(
        &mut self,
        options: &Options,
        classes: &[ClassIdentity],
        schedule: &CampaignSchedule,
        submission: Submission,
        result: Option<super::ExecutionResult>,
    ) {
        let Submission { input, cluster_id, reservation } = submission;
        let PreparedFields { model, points, perf, observed, finding, new_bug, cancelled } =
            self.feedback_inputs(&input, result);
        let index = input.sample.sample_id as usize;
        let identity = input.judged.as_ref().map(|row| self.directory.identity(&options.scenario, row));
        let actual_class = identity.as_ref().and_then(|class| classes.binary_search(class).ok());
        let regression = finding.as_ref().is_some_and(|finding| {
            finding["mismatch_category"] == "known_bug" && finding["known_bug_policy"] == "seed"
        });
        let known = finding.as_ref().is_some_and(|finding| finding["mismatch_category"] == "known_bug");
        let finding_reward = new_bug && options.feedback != FeedbackSelection::None;
        let can_admit = regression || (!known && (model.is_some() || points.is_some() || finding_reward));
        let certified_sample =
            input.certificate.as_ref().filter(|_| actual_class.is_some() && can_admit && !cancelled).map(|row| {
                let sample = serde_json::from_value::<Sample>(row["sample"].clone()).unwrap();
                let key = corpus::input_key(&sample);
                (sample, key)
            });

        let (added, new_coverage, scores) = {
            let mut state = schedule.state.lock().unwrap();
            let new_coverage = state.feedback.record(model.as_ref(), points.as_ref(), Some(&perf));
            if let Some(class) = actual_class {
                state.hits[class] += usize::from(!cancelled);
                update_class_findings(&mut state.findings[class], finding.as_ref());
            }
            if let Some((parent, entry)) = input.parent_entry.filter(|_| input.judged.is_some() && !cancelled) {
                let entry = &mut state.entries[parent][entry];
                entry.children_executed += 1;
                entry.children_novel_buckets += new_coverage;
                entry.children_known_bugs += usize::from(known);
                entry.children_new_disagreements += usize::from(new_bug);
            }
            let credible = !known && (new_coverage != 0 || finding_reward);
            let added = actual_class.filter(|_| (regression || credible) && !cancelled).and_then(|class| {
                let (sample, key) = certified_sample.as_ref().expect("新增语料必须先认证");
                state.keys.insert(*key).then(|| {
                    let origin = if regression { "known_bug_seed" } else { "novel" };
                    let id = format!("mutant:{index}");
                    state.entries[class].push(CorpusEntry::new(sample.clone(), id.clone(), origin));
                    state.rounds.active[class] = true;
                    state.admitted += 1;
                    (sample, id, origin)
                })
            });
            if !cancelled {
                state.rounds.complete(cluster_id);
                state.progress.record(new_coverage != 0, new_bug, Instant::now());
            }
            let before = state.weighted.as_ref().map(|scheduler| scheduler.scores.clone());
            state.update_scores(classes);
            let scores = state
                .weighted
                .as_ref()
                .filter(|scheduler| before.as_ref() != Some(&scheduler.scores))
                .map(|scheduler| scheduler.scores.clone());
            schedule.stop_if_ready(&state, options, classes);
            (added, new_coverage, scores)
        };

        if let Some((sample, id, origin)) = added {
            self.corpus.record(sample);
            self.admissions.record(&json!({"sample_id":sample.sample_id,"identity":identity,"input_id":id,
                "origin":origin,"parent":input.record["parent_corpus_entry"]}));
        }
        self.report.record(&input.sample, &input.record, input.judged.as_ref());
        self.completed += 1;
        if let Some(certificate) = &input.certificate {
            self.report.certified.record(certificate);
            self.certified += 1;
        }
        let summary = json!({"sample_id":index,"new_coverage":new_coverage,"new_bug":new_bug,
            "novel":new_coverage != 0 || new_bug,"feature":model,"finding":finding,
            "coverage_errors":observed.as_ref().map(|row| &row["coverage_errors"]),
            "evidence":observed.as_ref().map(|row| &row["log"])});
        self.observations.record(&summary);
        self.report.observations.record(&summary);
        if let Some(scores) = scores {
            self.scores.record(&json!({"begin":index,"scores":scores}));
        }
        if let Some(observed) = &observed {
            let mut row = observed.clone();
            row["sample"] = input.judged.as_ref().unwrap()["sample"].clone();
            self.difftest.record(&row);
            self.hardware_timing.record(
                &json!({"sample_id":index,"wall_seconds":observed["elapsed"],"emu_seconds":observed["elapsed"],
                "simulation_cycles":perf.get("simulation_cycles"),"hardware_cycles":perf.get("hardware_cycles"),
                "known_rule":observed["mismatch"]["known_rule"]}),
            );
        }
        if let Some(finding) = &finding {
            self.findings.record(finding);
        }
        if model.is_some() || points.is_some() || !perf.is_empty() || observed.is_some() {
            self.feedback.record(&FeedbackRecord {
                model,
                points,
                perf,
                difftest: observed.map(|observation| RecordedFinding {
                    index,
                    observation,
                    finding,
                    identity: input.record["actual_identity"].clone(),
                }),
            });
        }
        drop(reservation);
    }

    fn feedback_inputs(&mut self, input: &super::Prepared, result: Option<super::ExecutionResult>) -> PreparedFields {
        let Some(mut result) = result else {
            return PreparedFields { model: input.feature.clone(), ..PreparedFields::default() };
        };
        let points = result.read_coverage();
        let cancelled = result.observation.bucket == "cancelled";
        let raw = serde_json::to_value(result.observation).unwrap();
        let row = input.judged.as_ref().expect("差分执行必须有模型认证结果");
        let (observed, finding, new_bug) = self.hardware.classify(
            self.isa.expect("差分执行需要指令集实现"),
            raw,
            &row["sample"],
            &input.record["actual_identity"],
            result.submit_index,
        );
        let infra = cancelled || finding.as_ref().is_some_and(|finding| finding["infrastructure"] == true);
        let model = input.feature.clone().filter(|_| {
            !infra && finding.as_ref().is_none_or(|finding| finding["filtered"] != true && finding["duplicate"] != true)
        });
        PreparedFields {
            model,
            points: points.filter(|_| !infra),
            perf: if infra { BTreeMap::new() } else { result.perf_counters },
            observed: Some(observed),
            finding,
            new_bug,
            cancelled,
        }
    }

    pub(super) fn finish(&self, options: &Options, selection: &FeedbackSelection, initial: &Value, state: &Schedule) {
        self.report.finish();
        self.hardware.write_summary(&options.output);
        write_json(
            &options.output.join("feedback-summary.json"),
            &json!({
                "selection":options.feedback,"enabled":selection,"initial":initial,"final":state.feedback.snapshot(),
                "corpus_added":state.admitted,"rounds":state.rounds.completed,
            }),
        );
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
}

fn update_class_findings(state: &mut (bool, bool), finding: Option<&Value>) {
    if let Some(finding) = finding.filter(|finding| finding["infrastructure"] != true) {
        state.0 |= finding["filtered"] == true || finding["mismatch_category"] == "known_bug";
        state.1 |= finding["filtered"] != true && finding["mismatch_category"] == "unknown";
    }
}
