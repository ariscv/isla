//! 从真实 campaign 输出目录读取结构化产物（ledger / mutations / corpus / feedback / findings）。
use isla_lib::executor::samples::Sample;
use serde::de::DeserializeOwned;
use serde_json::Value;
use std::{
    fs::File,
    io::{BufRead, BufReader},
    path::Path,
};

pub fn read_jsonl<T: DeserializeOwned>(path: &Path) -> Vec<T> {
    let Ok(file) = File::open(path) else {
        return Vec::new();
    };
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

pub fn read_json(path: &Path) -> Value {
    let file = File::open(path).unwrap_or_else(|e| panic!("打开 {} 失败：{e}", path.display()));
    serde_json::from_reader(file).unwrap_or_else(|e| panic!("解析 {} JSON 失败：{e}", path.display()))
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
    #[allow(dead_code)]
    pub difftest_results: Vec<Value>,
    pub feedback_summary: Value,
    pub findings_summary: Option<Value>,
    pub statistics: Value,
}

impl CampaignArtifacts {
    pub fn load(output: &Path) -> Self {
        let findings_path = output.join("findings-summary.json");
        Self {
            corpus: read_jsonl(&output.join("corpus.jsonl")),
            corpus_added: read_jsonl(&output.join("corpus-added.jsonl")),
            ledger: read_jsonl(&output.join("ledger.jsonl")),
            mutations: read_jsonl(&output.join("mutations.jsonl")),
            feedback_observations: read_jsonl(&output.join("feedback-observations.jsonl")),
            difftest_results: read_jsonl(&output.join("difftest-results.jsonl")),
            feedback_summary: read_json(&output.join("feedback-summary.json")),
            findings_summary: findings_path.exists().then(|| read_json(&findings_path)),
            statistics: read_json(&output.join("statistics.json")),
        }
    }
}
