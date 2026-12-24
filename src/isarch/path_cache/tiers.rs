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
#[serde(try_from = "RawTierManifest")]
pub struct TierManifest {
    pub model: String,
    entries: Vec<TierEntry>,
}

#[derive(Deserialize)]
struct RawTierManifest {
    model: String,
    entries: Vec<TierEntry>,
}

impl TryFrom<RawTierManifest> for TierManifest {
    type Error = String;

    fn try_from(raw: RawTierManifest) -> Result<Self, String> {
        let mut seen = std::collections::BTreeSet::new();
        for entry in &raw.entries {
            if entry.clause.is_empty() || entry.clause.trim() != entry.clause {
                return Err("分级子句名不能为空或含首尾空白".into());
            }
            if let Some(seconds) = entry.seconds {
                if !(seconds.is_finite() && seconds >= 0.0) {
                    return Err(format!("分级子句 {} 的 seconds 必须是有限非负数", entry.clause));
                }
            }
            if !seen.insert(&entry.clause) {
                return Err(format!("重复的分级子句：{}", entry.clause));
            }
        }
        Ok(Self { model: raw.model, entries: raw.entries })
    }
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
        toml::from_str(input).map_err(|error| error.to_string())
    }

    pub fn load(path: &Path) -> Result<Self, String> {
        let input =
            std::fs::read_to_string(path).map_err(|error| format!("读取分级清单 {} 失败：{error}", path.display()))?;
        Self::from_toml_str(&input).map_err(|error| format!("解析分级清单 {} 失败：{error}", path.display()))
    }

    pub fn tier_of(&self, clause: &str) -> Option<CacheTier> {
        self.entries.iter().find(|entry| entry.clause == clause).map(|entry| entry.tier)
    }

    pub fn filter_clauses(&self, clauses: &[String], tier: CacheTier) -> Vec<String> {
        clauses.iter().filter(|clause| self.tier_of(clause) == Some(tier)).cloned().collect()
    }

    pub fn summarize(&self, clauses: &[String]) -> TierSummary {
        let mut summary = TierSummary::default();
        for clause in clauses {
            let group = match self.tier_of(clause) {
                Some(CacheTier::Fast) => &mut summary.fast,
                Some(CacheTier::Medium) => &mut summary.medium,
                Some(CacheTier::Slow) => &mut summary.slow,
                None => &mut summary.unknown,
            };
            group.push(clause.clone());
        }
        summary
    }
}

impl TierSummary {
    pub fn format_summary(&self) -> String {
        format!(
            "fast: {}\nmedium: {}\nslow: {}\nunknown: {}",
            self.fast.join(", "),
            self.medium.join(", "),
            self.slow.join(", "),
            self.unknown.join(", ")
        )
    }
}
