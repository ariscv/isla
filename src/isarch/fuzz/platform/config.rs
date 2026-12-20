//! 从符号执行使用的同一份配置装配平台。
use super::super::options::EmuHost;
use super::super::KnownBugPolicy;
use isla_lib::config::{get_toolchain, read_merged_config, Toolchain};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SideConfig {
    pub name: String,
    pub executable: PathBuf,
    #[serde(default)]
    pub verilator_coverage: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_cpu_percent: Option<f64>,
}

#[derive(Debug, Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct RulePaths {
    allowed_mismatches: Option<PathBuf>,
    known_bugs: Option<PathBuf>,
}

#[derive(Debug, Default, Serialize)]
pub struct RulesConfig {
    pub known_bug_policy: KnownBugPolicy,
    pub allowed_mismatches: Vec<Value>,
    pub known_bugs: Vec<Value>,
    pub allowed_mismatches_path: Option<PathBuf>,
    pub known_bugs_path: Option<PathBuf>,
}

fn read_rules(path: Option<&Path>) -> Result<Vec<Value>, String> {
    path.map(|path| {
        let file = std::fs::File::open(path).map_err(|error| format!("{}：{error}", path.display()))?;
        serde_json::from_reader(file).map_err(|error| format!("{}：{error}", path.display()))
    })
    .transpose()
    .map(Option::unwrap_or_default)
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Section {
    isa: String,
    runner: String,
    dut: SideConfig,
    reference: SideConfig,
    harness: toml::Value,
    #[serde(default)]
    runner_config: toml::value::Table,
    #[serde(default)]
    rules: RulePaths,
}

#[derive(Debug)]
pub struct PlatformConfig {
    pub path: PathBuf,
    pub asset_dir: PathBuf,
    pub isa: String,
    pub runner: String,
    pub dut: SideConfig,
    pub reference: SideConfig,
    pub harness: toml::Value,
    pub runner_config: toml::value::Table,
    pub rules: RulesConfig,
    pub architecture: toml::Value,
}

#[derive(Debug, Default)]
pub struct CliOverrides {
    pub compiler: Option<PathBuf>,
    pub runner_entry_mode: Option<String>,
    pub host: Option<EmuHost>,
    pub toolchain: Option<String>,
    pub runner_observer: Option<PathBuf>,
    pub allowed_mismatches: Option<PathBuf>,
    pub known_bugs: Option<PathBuf>,
    pub known_bug_policy: KnownBugPolicy,
    pub max_cycles: Option<u64>,
    pub timeout: Option<u64>,
}

impl PlatformConfig {
    pub fn load(path: &Path, asset_dir: Option<&Path>) -> Result<Option<Self>, String> {
        let architecture = read_merged_config(path)?;
        let Some(section) = architecture.get("platform") else { return Ok(None) };
        let get_path = |path: &Path| std::path::absolute(path).map_err(|error| format!("{}：{error}", path.display()));
        let path = get_path(path)?;
        let directory = path.parent().expect("TOML 路径必须有父目录");
        let asset_dir = asset_dir.map(get_path).transpose()?.unwrap_or_else(|| directory.to_path_buf());
        let Section { isa, runner, mut dut, mut reference, harness, runner_config, rules } =
            section.clone().try_into().map_err(|error| format!("{} 的 [platform]：{error}", path.display()))?;
        for side in [&mut dut, &mut reference] {
            side.executable = asset_dir.join(&side.executable);
            if let Some(min_cpu_percent) = side.min_cpu_percent {
                if !min_cpu_percent.is_finite() || min_cpu_percent <= 0.0 {
                    return Err(format!(
                        "{} 的 [platform]：min_cpu_percent 必须是大于 0 的有限浮点数，收到 {min_cpu_percent}",
                        path.display()
                    ));
                }
            }
        }
        let allowed_mismatches_path = rules.allowed_mismatches.map(|path| directory.join(path));
        let known_bugs_path = rules.known_bugs.map(|path| directory.join(path));
        let rules = RulesConfig {
            known_bug_policy: KnownBugPolicy::default(),
            allowed_mismatches: read_rules(allowed_mismatches_path.as_deref())?,
            known_bugs: read_rules(known_bugs_path.as_deref())?,
            allowed_mismatches_path,
            known_bugs_path,
        };
        Ok(Some(Self { path, asset_dir, isa, runner, dut, reference, harness, runner_config, rules, architecture }))
    }

    pub(super) fn with_overrides(mut self, overrides: &CliOverrides) -> Result<Self, String> {
        self.rules.known_bug_policy = overrides.known_bug_policy;
        if let Some(path) = &overrides.allowed_mismatches {
            let path = std::path::absolute(path).map_err(|error| error.to_string())?;
            self.rules.allowed_mismatches.extend(read_rules(Some(&path))?);
            self.rules.allowed_mismatches_path = Some(path);
        }
        if let Some(path) = &overrides.known_bugs {
            let path = std::path::absolute(path).map_err(|error| error.to_string())?;
            self.rules.known_bugs.extend(read_rules(Some(&path))?);
            self.rules.known_bugs_path = Some(path);
        }
        Ok(self)
    }

    pub(super) fn toolchain(&self, name: Option<&str>) -> Result<Toolchain, String> {
        get_toolchain(&self.architecture, name)
    }

    pub(super) fn manifest(&self) -> Value {
        json!({
            "schema_version": 1,
            "config_path": self.path,
            "config": self.architecture,
            "platform_dir": self.asset_dir,
            "dut": self.dut,
            "reference": self.reference,
            "rules": self.rules,
        })
    }
}
