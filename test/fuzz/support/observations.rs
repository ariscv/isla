//! 从真实 campaign 输出目录读取结构化产物（ledger / mutations / corpus / feedback / findings / schedule-scores）。
//! 必需产物打开失败直接 panic；可选产物严格区分 `NotFound` 与其他 IO 错误，绝不静默吞错。
use isla_lib::executor::samples::Sample;
use serde::de::DeserializeOwned;
use serde_json::Value;
use std::{
    fs::File,
    io::{BufRead, BufReader, ErrorKind},
    path::Path,
};

fn parse_jsonl_reader<T: DeserializeOwned>(file: File, path: &Path) -> Vec<T> {
    BufReader::new(file)
        .lines()
        .map(|line| line.unwrap_or_else(|e| panic!("读取 {} 行失败：{e}", path.display())))
        .filter(|line| !line.trim().is_empty())
        .map(|line| {
            serde_json::from_str(&line)
                .unwrap_or_else(|e| panic!("解析 {} JSONL 失败：{e}\nline={line}", path.display()))
        })
        .collect()
}

pub fn read_required_jsonl<T: DeserializeOwned>(path: &Path) -> Vec<T> {
    let file = File::open(path).unwrap_or_else(|e| panic!("打开必需产物 {} 失败：{e}", path.display()));
    parse_jsonl_reader(file, path)
}

pub fn read_optional_jsonl<T: DeserializeOwned>(path: &Path) -> Vec<T> {
    match File::open(path) {
        Ok(file) => parse_jsonl_reader(file, path),
        Err(e) if e.kind() == ErrorKind::NotFound => Vec::new(),
        Err(e) => panic!("打开可选产物 {} 失败（非 NotFound）：{e}", path.display()),
    }
}

pub fn read_json(path: &Path) -> Value {
    let file = File::open(path).unwrap_or_else(|e| panic!("打开 {} 失败：{e}", path.display()));
    serde_json::from_reader(file).unwrap_or_else(|e| panic!("解析 {} JSON 失败：{e}", path.display()))
}

pub fn read_optional_json(path: &Path) -> Option<Value> {
    match File::open(path) {
        Ok(file) => Some(
            serde_json::from_reader(file)
                .unwrap_or_else(|e| panic!("解析 {} JSON 失败：{e}", path.display())),
        ),
        Err(e) if e.kind() == ErrorKind::NotFound => None,
        Err(e) => panic!("打开可选产物 {} 失败（非 NotFound）：{e}", path.display()),
    }
}

pub fn write_jsonl<T: serde::Serialize>(path: &Path, items: &[T]) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).unwrap();
    }
    let mut buf = String::new();
    for item in items {
        buf.push_str(&serde_json::to_string(item).unwrap());
        buf.push('\n');
    }
    std::fs::write(path, buf).unwrap();
}

pub struct CampaignArtifacts {
    pub corpus: Vec<Sample>,
    pub corpus_added: Vec<Value>,
    pub ledger: Vec<Value>,
    pub mutations: Vec<Value>,
    pub feedback_observations: Vec<Value>,
    pub schedule_scores: Vec<Value>,
    pub feedback_summary: Value,
    pub findings_summary: Option<Value>,
    pub statistics: Value,
}

impl CampaignArtifacts {
    pub fn load(output: &Path) -> Self {
        Self {
            corpus: read_required_jsonl(&output.join("corpus.jsonl")),
            corpus_added: read_optional_jsonl(&output.join("corpus-added.jsonl")),
            ledger: read_required_jsonl(&output.join("ledger.jsonl")),
            mutations: read_required_jsonl(&output.join("mutations.jsonl")),
            feedback_observations: read_optional_jsonl(&output.join("feedback-observations.jsonl")),
            schedule_scores: read_optional_jsonl(&output.join("schedule-scores.jsonl")),
            feedback_summary: read_json(&output.join("feedback-summary.json")),
            findings_summary: read_optional_json(&output.join("findings-summary.json")),
            statistics: read_json(&output.join("statistics.json")),
        }
    }
}
