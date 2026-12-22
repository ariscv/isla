//! 由外部清单指定各模型的子句耗时分级。
use serde::{Deserialize, Serialize};
use std::path::Path;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CacheTier {
    Fast,
    Medium,
    Slow,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct TierEntry {
    pub clause: String,
    pub tier: CacheTier,
    pub seconds: Option<f64>,
    pub note: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct TierManifest {
    pub model: String,
    #[serde(deserialize_with = "deserialize_entries")]
    entries: Vec<TierEntry>,
}

fn deserialize_entries<'de, D: serde::Deserializer<'de>>(input: D) -> Result<Vec<TierEntry>, D::Error> {
    let entries = Vec::<TierEntry>::deserialize(input)?;
    let mut seen = std::collections::BTreeSet::new();
    for entry in &entries {
        if !seen.insert(&entry.clause) {
            return Err(serde::de::Error::custom(format!("重复的分级子句：{}", entry.clause)));
        }
    }
    Ok(entries)
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct TierSummary {
    pub fast: Vec<String>,
    pub medium: Vec<String>,
    pub slow: Vec<String>,
    pub unknown: Vec<String>,
}

impl TierManifest {
    pub fn entries(&self) -> &[TierEntry] {
        &self.entries
    }

    pub fn from_toml_str(input: &str) -> Result<Self, String> {
        todo!("解析分级清单并检查重复子句（{} 字节）", input.len())
    }

    pub fn load(path: &Path) -> Result<Self, String> {
        todo!("读取分级清单 {}", path.display())
    }

    pub fn tier_of(&self, clause: &str) -> Option<CacheTier> {
        todo!("查询子句 {clause} 的分级")
    }

    pub fn filter_clauses(&self, clauses: &[String], tier: CacheTier) -> Vec<String> {
        todo!("从 {} 个子句中筛选 {tier:?}", clauses.len())
    }

    pub fn summarize(&self, clauses: &[String]) -> TierSummary {
        todo!("汇总 {} 个子句的分级", clauses.len())
    }
}

impl TierSummary {
    pub fn format_summary(&self) -> String {
        todo!("按固定顺序输出分级摘要")
    }
}
