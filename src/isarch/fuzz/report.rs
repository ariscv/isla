//! 差分观测、报告和覆盖统计。
use super::corpus::{ClassIdentity, Directory};
use super::io::{publish_array, read_lines, write_json, JsonLines};
use super::Options;
use crate::isarch::isa::Isa;
use isla_lib::executor::samples::Sample;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub(super) fn difftest_observation(raw: &Value) -> Value {
    let mut observed = raw.clone();
    observed["dut_name"] = raw["dut"]["name"].clone();
    observed["ref_name"] = raw["reference"]["name"].clone();
    observed["cancelled"] = json!(raw["cancelled"] == true || raw["bucket"] == "cancelled");
    observed["timed_out"] = json!(raw["timed_out"] == true || raw["bucket"] == "timeout");
    observed["terminated"] =
        json!(raw["terminated"] == true || observed["cancelled"] == true || observed["timed_out"] == true);
    observed["log_complete"] = json!(raw["log_complete"] == true);
    observed
}

pub(super) fn group_finding(groups: &mut BTreeMap<String, Value>, finding: &mut Value, identity: &Value, index: usize) {
    let observed = &finding["observation"];
    let mut key = json!({"target_class":identity,"fields":finding["fields"],"phase":finding["phase"]});
    let comparable = observed["status"]["kind"] == "completed" && observed["elf_sha256"].is_string();
    if comparable {
        key["elf_sha256"] = observed["elf_sha256"].clone();
        key["outcome"] = json!([
            observed["bucket"],
            observed["reason"],
            finding["isla_cause"],
            finding["dut_cause"],
            finding["ref_cause"],
            finding["rule_id"]
        ]);
    }
    let group = groups
        .entry(serde_json::to_string(&key).unwrap())
        .or_insert_with(|| json!({"key":key,"count":0,"representative":index}));
    let count = group["count"].as_u64().unwrap();
    let duplicate = comparable && count > 0;
    finding["group_key"] = key;
    finding["duplicate"] = json!(duplicate);
    if duplicate {
        finding["duplicate_of"] = group["representative"].clone();
        if finding["classification"] == "disagreement" {
            finding["classification"] = json!("duplicate");
        }
    }
    group["count"] = json!(count + 1);
}

#[derive(Default)]
struct Totals {
    total: usize,
    accepted: usize,
    stay: usize,
    jump: usize,
    new: usize,
}

impl Totals {
    fn record(&mut self, status: &str) {
        self.total += 1;
        self.accepted += usize::from(status != "unaccepted");
        self.stay += usize::from(status == "stay");
        self.jump += usize::from(status == "jump");
        self.new += usize::from(status == "new");
    }

    fn snapshot(&self, total_classes: usize, hit_classes: usize) -> Value {
        let ratio = |n| if self.total == 0 { 0.0 } else { n as f64 / self.total as f64 };
        json!({"total":self.total,"accepted":self.accepted,"stay":self.stay,"jump":self.jump,"new":self.new,
            "unaccepted":self.total-self.accepted,"stay_ratio":ratio(self.stay),"jump_ratio":ratio(self.jump),
            "total_classes":total_classes,"hit_classes":hit_classes,"unhit_classes":total_classes-hit_classes,
            "hit_ratio":if total_classes == 0 {0.0} else {hit_classes as f64/total_classes as f64}})
    }
}

pub(super) struct ReportWriter<'a> {
    output: PathBuf,
    scene: &'a str,
    isa: Option<&'a dyn Isa>,
    directory: &'a Directory,
    aliases: BTreeMap<(&'a str, u64), String>,
    totals: Totals,
    operators: BTreeMap<String, Totals>,
    hits: BTreeMap<ClassIdentity, BTreeMap<String, usize>>,
    transitions: BTreeMap<(String, ClassIdentity, ClassIdentity), usize>,
}

pub(super) const STREAMS: &[&str] = &[
    "mutants.jsonl",
    "judged.jsonl",
    "classified.jsonl",
    "mutations.jsonl",
    "ledger.jsonl",
    "observations.jsonl",
    "certified.jsonl",
];

impl<'a> ReportWriter<'a> {
    pub fn new(options: &'a Options, isa: Option<&'a dyn Isa>, directory: &'a Directory, resume: bool) -> Self {
        let output = &options.output;
        let aliases = directory
            .classes
            .keys()
            .map(ClassIdentity::path_key)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .enumerate()
            .map(|(index, path)| (path, format!("P{:02}", index + 1)))
            .collect();
        let mut writer = Self {
            output: output.clone(),
            scene: &options.scenario,
            isa,
            directory,
            aliases,
            totals: Totals::default(),
            operators: BTreeMap::new(),
            hits: BTreeMap::new(),
            transitions: BTreeMap::new(),
        };
        if resume {
            for row in read_lines(&output.join("ledger.jsonl")) {
                writer.accumulate(&row);
            }
        }
        writer
    }

    pub(super) fn accumulate(&mut self, row: &Value) {
        let operator = row["operator"].as_str().unwrap();
        let status = row["status"].as_str().unwrap();
        self.totals.record(status);
        self.operators.entry(operator.into()).or_default().record(status);
        if !row["actual_identity"].is_null() {
            let actual: ClassIdentity = serde_json::from_value(row["actual_identity"].clone()).unwrap();
            *self.hits.entry(actual.clone()).or_default().entry(operator.into()).or_default() += 1;
            if status == "jump" {
                let parent = serde_json::from_value(row["parent_identity"].clone()).unwrap();
                *self.transitions.entry((operator.into(), parent, actual)).or_default() += 1;
            }
        }
    }

    pub(super) fn rows(
        &self,
        sample: &Sample,
        record: &Value,
        row: Option<&Value>,
        certified_sample: Option<&Sample>,
    ) -> BTreeMap<&'static str, Value> {
        let parent = if let Some(identity) = record["parent_corpus_entry"].get("identity") {
            Some(serde_json::from_value::<ClassIdentity>(identity.clone()).unwrap())
        } else if let (Some(path), Some(class_id)) =
            (record["parent_path_signature"].as_u64(), record["parent_class_id"].as_u64())
        {
            let clause = record["parent_clause_id"].as_str().unwrap_or(&sample.clause_id);
            Some(
                self.directory
                    .classes
                    .iter()
                    .find(|(key, (c, _))| key.path_key() == (clause, path) && *c == class_id as usize)
                    .expect("找不到父 corpus entry 类")
                    .0
                    .clone(),
            )
        } else {
            None
        };
        let mut metadata = record.clone();
        metadata.as_object_mut().unwrap().remove("prediction_seconds");
        if metadata["parent_corpus_entry"].is_null() {
            metadata["parent_corpus_entry"] =
                json!(parent.as_ref().map(|key| { json!({"sample_id":self.directory.classes[key].1,"identity":key}) }));
        }
        let actual = row.map(|row| self.directory.identity(self.scene, row));
        let status = match &actual {
            None => "unaccepted",
            Some(key) if !self.directory.classes.contains_key(key) => "new",
            Some(_) if parent.is_none() => "accepted",
            Some(key) if parent.as_ref() == Some(key) => "stay",
            Some(_) => "jump",
        };
        let result = row.map(|row| &row["sample"]["result"]);
        let cause = self.isa.zip(row).and_then(|(isa, row)| {
            if let Some(certified) = certified_sample {
                isa.expected_outcome(certified).ok()?.trap_cause()
            } else {
                let certified = serde_json::from_value(row["sample"].clone()).expect("认证样本 JSON 损坏");
                isa.expected_outcome(&certified).ok()?.trap_cause()
            }
        });
        let ledger = json!({"scene":self.scene,"sample_id":sample.sample_id,
            "mutant":format!("mutant-{:04}",sample.sample_id),"operator":record["operator"],
            "parent_sample_id":record["parent_sample_id"],"parent_path":parent.as_ref().map(|k|k.path_signature),
            "parent_path_alias":parent.as_ref().and_then(|k|self.aliases.get(&k.path_key())),
            "parent_class_id":record["parent_class_id"],
            "actual_path":actual.as_ref().map(|k|k.path_signature),
            "actual_path_alias":actual.as_ref().and_then(|k|self.aliases.get(&k.path_key())),
            "actual_class_id":row.and_then(|r| r["sample"]["class_id"].as_u64()).or_else(||actual.as_ref().and_then(|k|self.directory.classes.get(k).map(|(c,_)|*c as u64))),
            "guard_vector":actual.as_ref().map(|k|&k.guard_vector),"status":status,"result":result,
            "judge_cause":cause,"parent_identity":parent,"actual_identity":actual});

        let mut rows =
            BTreeMap::from([("mutants.jsonl", json!(sample)), ("mutations.jsonl", metadata), ("ledger.jsonl", ledger)]);
        if let Some(row) = row {
            rows.insert("judged.jsonl", row.clone());
            rows.insert("classified.jsonl", row["sample"].clone());
        }
        rows
    }

    pub fn finish(&self) {
        let mut statistics = BTreeMap::new();
        for (operator, totals) in std::iter::once((None, &self.totals))
            .chain(self.operators.iter().map(|(operator, totals)| (Some(operator), totals)))
        {
            let hit_classes = self
                .hits
                .iter()
                .filter(|(key, hits)| {
                    self.directory.classes.contains_key(*key) && operator.is_none_or(|op| hits.contains_key(op))
                })
                .count();
            let name = operator.map_or_else(|| self.scene.to_owned(), |op| format!("{}/{op}", self.scene));
            statistics.insert(name, totals.snapshot(self.directory.classes.len(), hit_classes));
        }
        let transition_rows = self
            .transitions
            .iter()
            .map(|((op, parent, actual), count)| {
                json!({
            "scene":self.scene,"operator":op,"parent_clause_id":parent.clause_id,"parent_path":parent.path_signature,
            "parent_path_alias":self.aliases.get(&parent.path_key()),"parent_class_id":self.directory.classes.get(parent).map(|(c, _)| *c),
            "actual_clause_id":actual.clause_id,"actual_path":actual.path_signature,
            "actual_path_alias":self.aliases.get(&actual.path_key()),"actual_class_id":self.directory.classes.get(actual).map(|(c, _)| *c),
            "count":count})
            })
            .collect::<Vec<_>>();
        let coverage = self
            .directory
            .classes
            .iter()
            .map(|(key, (class_id, _))| {
                json!({
            "scene":self.scene,"identity":key,"path_signature":key.path_signature,"class_id":class_id,
            "operators":self.hits.get(key),"hit":self.hits.contains_key(key)})
            })
            .collect::<Vec<_>>();
        publish_array(&self.output.join("ledger.jsonl"), &self.output.join("ledger.json"));
        write_json(&self.output.join("statistics.json"), &statistics);
        write_json(&self.output.join("transitions.json"), &transition_rows);
        write_json(&self.output.join("coverage.json"), &coverage);
    }
}

pub(super) fn write(
    options: &Options,
    isa: Option<&dyn Isa>,
    directory: &Directory,
    samples: &[Sample],
    records: &[Value],
    judged: &[Option<Value>],
) {
    let mut writer = ReportWriter::new(options, isa, directory, false);
    let mut streams = STREAMS
        .iter()
        .map(|&name| (name, JsonLines::open(&options.output.join(name), false)))
        .collect::<BTreeMap<_, _>>();
    for ((sample, record), row) in samples.iter().zip(records).zip(judged) {
        let rows = writer.rows(sample, record, row.as_ref(), None);
        writer.accumulate(&rows["ledger.jsonl"]);
        for (name, row) in rows {
            streams.get_mut(name).unwrap().record(&row);
        }
    }
    for stream in streams.values_mut() {
        stream.flush();
    }
    writer.finish();
}

pub(super) fn rejected_chained_sequences(output: &Path) -> BTreeMap<u64, Value> {
    let path = output.join("rejected-chained-sequence.json");
    let rows: Vec<Value> = match std::fs::read(&path) {
        Ok(bytes) => serde_json::from_slice(&bytes).expect("链式序列隔离清单损坏"),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return BTreeMap::new(),
        Err(error) => panic!("读取 {} 失败：{error}", path.display()),
    };
    rows.into_iter().map(|row| (row["sample_id"].as_u64().expect("链式序列隔离记录缺少样本编号"), row)).collect()
}

pub(super) fn recorded_max_sample_id(output: &Path, difftest: &Path) -> Option<u64> {
    let ledger = read_lines::<Value>(&output.join("ledger.jsonl")).map(|row| row["sample_id"].as_u64().unwrap());
    let disk_corpus = read_lines::<Value>(&output.join("corpus.jsonl")).map(|row| row["sample_id"].as_u64().unwrap());
    let evidence = match std::fs::read_dir(difftest) {
        Ok(entries) => Some(entries),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => panic!("读取差分证据目录失败：{error}"),
    };
    let evidence = evidence.into_iter().flatten().filter_map(|entry| {
        let name = entry.unwrap().file_name();
        name.to_str()?.strip_prefix("input-")?.parse::<u64>().ok()
    });
    ledger
        .chain(disk_corpus)
        .chain(evidence)
        .chain(rejected_chained_sequences(output).into_keys())
        .max()
}

pub(super) fn next_sample_id(output: &Path, difftest: &Path, corpus: &[Sample], history_max: Option<u64>) -> u64 {
    corpus
        .iter()
        .map(|sample| sample.sample_id)
        .chain(recorded_max_sample_id(output, difftest))
        .chain(history_max)
        .max()
        .map_or(0, |id| id.checked_add(1).expect("样本编号耗尽"))
}
