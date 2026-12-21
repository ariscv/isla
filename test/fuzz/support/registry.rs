//! 统一场景发现与结构化检查框架：
//! - 严禁吞掉目录读取/解析错误；
//! - 空场景目录或空检查集合一律判失败；
//! - JSON 夹具严格启用 `#[serde(deny_unknown_fields)]` 与显式枚举。
use serde::de::DeserializeOwned;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckRecord {
    pub id: String,
    pub passed: bool,
    pub expected: String,
    pub actual: String,
}

#[derive(Clone, Debug)]
pub struct ScenarioResult {
    pub name: String,
    pub checks: Vec<CheckRecord>,
}

impl ScenarioResult {
    pub fn new(name: impl Into<String>) -> Self {
        Self { name: name.into(), checks: Vec::new() }
    }

    pub fn record(&mut self, id: impl Into<String>, passed: bool, expected: impl Into<String>, actual: impl Into<String>) {
        self.checks.push(CheckRecord {
            id: id.into(),
            passed,
            expected: expected.into(),
            actual: actual.into(),
        });
    }

    pub fn assert_eq<T: PartialEq + std::fmt::Debug>(&mut self, id: impl Into<String>, actual: &T, expected: &T) {
        let passed = actual == expected;
        self.record(id, passed, format!("{expected:?}"), format!("{actual:?}"));
    }

    /// 空检查集合绝不允许返回通过，防止空测试静默误报绿灯。
    pub fn passed(&self) -> bool {
        !self.checks.is_empty() && self.checks.iter().all(|c| c.passed)
    }

    #[allow(dead_code)]
    pub fn failed_ids(&self) -> Vec<&str> {
        self.checks.iter().filter(|c| !c.passed).map(|c| c.id.as_str()).collect()
    }

    pub fn assert_all_passed(&self) {
        assert!(
            !self.checks.is_empty(),
            "scenario '{}' recorded zero checks (empty check sets are forbidden)",
            self.name
        );
        let failures: Vec<String> = self
            .checks
            .iter()
            .filter(|c| !c.passed)
            .map(|c| format!("  - {}: expected={}, actual={}", c.id, c.expected, c.actual))
            .collect();
        assert!(
            failures.is_empty(),
            "scenario '{}' failed {} / {} checks:\n{}",
            self.name,
            failures.len(),
            self.checks.len(),
            failures.join("\n")
        );
    }
}

pub fn scenarios_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("test/fuzz/scenarios")
}

/// 统一发现指定领域目录下的全部 `.json` 夹具文件；任何 IO 错误或空目录均直接返回 `Err`。
pub fn discover_domain_fixtures(domain: &str) -> Result<Vec<PathBuf>, String> {
    let dir = scenarios_root().join(domain);
    let entries = std::fs::read_dir(&dir)
        .map_err(|e| format!("failed to read scenario directory {}: {e}", dir.display()))?;
    let mut files = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("failed to read entry in {}: {e}", dir.display()))?;
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) == Some("json") {
            files.push(path);
        }
    }
    files.sort();
    if files.is_empty() {
        return Err(format!("scenario directory {} contains no .json fixtures", dir.display()));
    }
    Ok(files)
}

pub fn load_fixture<T: DeserializeOwned>(path: &Path) -> Result<T, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read fixture {}: {e}", path.display()))?;
    serde_json::from_str(&text)
        .map_err(|e| format!("failed to parse fixture {}: {e}", path.display()))
}
