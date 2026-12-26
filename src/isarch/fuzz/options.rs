//! 公共命令选项与模式约束。
use super::platform::{CliOverrides, Platform, PlatformConfig};
use super::{
    difftest::Selection,
    feedback::{FeedbackMode, FeedbackSelection},
};
use std::{
    path::{Path, PathBuf},
    sync::Arc,
};

/// 已知硬件缺陷在差分 campaign 中的处置方式。
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub enum KnownBugPolicy {
    Filter,
    Guide,
    Seed,
}

impl Default for KnownBugPolicy {
    fn default() -> Self {
        Self::Filter
    }
}

/// 远端资源、节点连接与产物生命周期统一交给 scheduler。
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
pub enum EmuHost {
    Local,
    Scheduler { entry: PathBuf, config: PathBuf, node: String, bundle: String, cores: usize },
}
impl EmuHost {
    pub(super) fn default_workers(&self) -> usize {
        match self {
            Self::Local => 4,
            Self::Scheduler { .. } => 1,
        }
    }

    pub(super) fn validate_workers(&self, workers: usize) -> Result<(), String> {
        match self {
            Self::Local if workers == 0 => Err("本机差分执行并发数必须大于零".into()),
            // 每个调用拥有一个独立 controller；同一节点只能有一个 owner。
            Self::Scheduler { .. } if workers != 1 => Err("scheduler 差分执行并发数必须为 1".into()),
            _ => Ok(()),
        }
    }

    pub fn validate(&self) -> Result<(), String> {
        if let Self::Scheduler { entry, config, node, bundle, cores } = self {
            if !entry.is_file() || !config.is_file() || node.is_empty() || *cores == 0 {
                return Err("scheduler 入口、节点配置、节点名和核数必须有效".into());
            }
            if !(bundle.starts_with('/') || bundle.starts_with("~/")) {
                return Err("远端运行包必须为绝对路径或 ~/ 路径".into());
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub enum Mode {
    JudgeOnly,
    ReplayLog,
    Campaign,
}
#[cfg(feature = "fuzz-ablation")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShadowMode {
    Native,
    Random,
}

#[cfg(feature = "fuzz-ablation")]
#[derive(Clone, Debug)]
pub struct AblationOptions {
    pub structured_mut: bool,
    pub shadow_enabled: bool,
    pub shadow_mode: ShadowMode,
    pub auto_grow: bool,
    pub prelude_enabled: bool,
    pub generic_mut: bool,
}

#[cfg(feature = "fuzz-ablation")]
impl Default for AblationOptions {
    fn default() -> Self {
        Self {
            structured_mut: true,
            shadow_enabled: true,
            shadow_mode: ShadowMode::Native,
            auto_grow: true,
            prelude_enabled: true,
            generic_mut: false,
        }
    }
}

/// 被测 payload 子句范围（与全量辅助上下文池正交）。
/// 为空时表示不限范围，全部已加载路径均参与被测调度。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TargetScope {
    specs: Vec<String>,
}

impl TargetScope {
    /// 去掉 Sail 指令子句常见的 `z` 前缀以便与用户传入的裸子句名互配（如 `zLOAD` <-> `LOAD`）。
    #[inline]
    pub fn canonical_clause_name(name: &str) -> &str {
        match name.strip_prefix('z') {
            Some(rest) if !rest.is_empty() => rest,
            _ => name,
        }
    }

    /// 精确匹配子句名，自动兼容带或不带 Sail `z` 前缀。
    #[inline]
    pub fn clause_matches_spec(clause_id: &str, spec: &str) -> bool {
        clause_id == spec || Self::canonical_clause_name(clause_id) == Self::canonical_clause_name(spec)
    }

    /// 解析来自 CLI 的零个或多个 `--fuzz-target-scope` 参数（支持逗号分隔与重复传参）。
    pub fn parse_raw(raw_values: &[String]) -> Result<Self, String> {
        let mut specs = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        for raw in raw_values {
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                return Err(
                    "--fuzz-target-scope 不能为空，请指定有效的子句名（例如 LOAD,STORE 或 zLOAD,zSTORE）".into()
                );
            }
            for part in trimmed.split(',') {
                let item = part.trim();
                if item.is_empty() {
                    return Err(format!(
                        "--fuzz-target-scope 包含空的目标项：{raw:?}；请使用逗号分隔的有效子句名（例如 LOAD,STORE）"
                    ));
                }
                let canonical = Self::canonical_clause_name(item).to_owned();
                if seen.insert(canonical) {
                    specs.push(item.to_owned());
                }
            }
        }
        Ok(Self { specs })
    }

    pub fn from_specs<I, S>(specs: I) -> Result<Self, String>
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let raw: Vec<String> = specs.into_iter().map(Into::into).collect();
        Self::parse_raw(&raw)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.specs.is_empty()
    }

    #[inline]
    pub fn specs(&self) -> &[String] {
        &self.specs
    }

    pub fn display_list(&self) -> String {
        self.specs.join(",")
    }

    #[inline]
    pub fn matches_clause(&self, clause_id: &str) -> bool {
        self.specs.is_empty() || self.specs.iter().any(|spec| Self::clause_matches_spec(clause_id, spec))
    }

    /// 启动时 fail-fast 校验：用户指定的每一个目标项都必须至少匹配到一条可执行路径。
    pub fn validate_against_paths<B: isla_lib::bitvector::BV>(
        &self,
        paths: &[crate::isarch::resident::ResidentPath<B>],
    ) -> Result<(), String> {
        if self.specs.is_empty() {
            return Ok(());
        }
        let mut unmatched = Vec::new();
        for spec in &self.specs {
            let has_executable = paths.iter().any(|p| {
                Self::clause_matches_spec(&p.clause_id, spec)
                    && !matches!(p.path.terminal, isla_lib::executor::samples::Terminal::ExecutionError { .. })
            });
            if !has_executable {
                unmatched.push(spec.as_str());
            }
        }
        if !unmatched.is_empty() {
            let mut available: Vec<&str> = paths
                .iter()
                .filter(|p| !matches!(p.path.terminal, isla_lib::executor::samples::Terminal::ExecutionError { .. }))
                .map(|p| p.clause_id.as_str())
                .collect();
            available.sort_unstable();
            available.dedup();
            let preview = if available.len() > 24 {
                format!("{}, ...（共 {} 个子句）", available[..24].join(", "), available.len())
            } else {
                available.join(", ")
            };
            return Err(format!(
                "--fuzz-target-scope 中存在未匹配到任何可执行路径的目标项：{}；当前已加载的可执行子句：[{}]",
                unmatched.join(", "),
                preview
            ));
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct Options {
    pub mode: Mode,
    pub scenario: String,
    pub corpus: Option<PathBuf>,
    pub inputs: Option<PathBuf>,
    pub mutations: Option<PathBuf>,
    pub output: PathBuf,
    pub random_seed: u64,
    pub budget: Option<usize>,
    pub fuzz_producers: Option<usize>,
    pub fuzz_init_workers: Option<usize>,
    pub fuzz_core_budget: Option<usize>,
    pub fuzz_core_budget_disabled: bool,
    pub fuzz_control_file: Option<PathBuf>,
    pub class_limit: Option<usize>,
    pub target_scope: TargetScope,
    pub control_percent: usize,
    pub certify_all: bool,
    #[cfg(feature = "fuzz-ablation")]
    pub ablation: AblationOptions,
    #[cfg(feature = "fuzz-drvfuzz")]
    pub drvfuzz_mode: super::drvfuzz::DrvFuzzMode,
    #[cfg(feature = "fuzz-divefuzz")]
    pub divefuzz_mode: super::divefuzz::DiveFuzzMode,
    #[cfg(feature = "fuzz-mab")]
    pub mab_mode: super::mab::MabMode,
    #[cfg(feature = "fuzz-simfuzz")]
    pub simfuzz_mode: super::simfuzz::SimFuzzMode,
    pub path_jump_mode: super::path_jump::PathJumpMode,
    pub prior_table_mode: super::prior::PriorTableMode,
    pub shadow_prob: Option<u8>,
    pub mut_smt_timeout_secs: Option<u64>,
    pub feedback: FeedbackSelection,
    pub feedback_mode: FeedbackMode,
    pub max_rounds: Option<usize>,
    pub stop_on_bugs: Option<usize>,
    pub stall_samples: Option<usize>,
    pub stall_seconds: Option<usize>,
    pub time_limit_seconds: Option<usize>,
    pub known_bug_policy: KnownBugPolicy,
    pub dag_cov_enabled: bool,
    pub dag_cov_interval_secs: u64,
    pub dag_cov_output: Option<PathBuf>,
    /// 在线 `--fuzz-dag-cov-output` 禁止碰撞的命令行输入文件与缓存目录文件（如 `-A`、`-C`、`--path-cache-read`）。
    pub dag_cov_protected_paths: Vec<PathBuf>,
    pub difftest: Option<Selection>,
}
impl Options {
    pub fn dag_cov_output_path(&self) -> PathBuf {
        self.dag_cov_output.clone().unwrap_or_else(|| self.output.join("dag-coverage-timeseries.jsonl"))
    }
    pub(super) fn effective_path_jump_mode(&self) -> super::path_jump::PathJumpMode {
        use super::path_jump::PathJumpMode;
        if !matches!(self.mode, Mode::Campaign) || self.control_percent == 100 {
            return PathJumpMode::Off;
        }
        #[cfg(feature = "fuzz-ablation")]
        if self.ablation.generic_mut {
            return PathJumpMode::Off;
        }
        #[cfg(feature = "fuzz-drvfuzz")]
        if self.drvfuzz_mode.is_only() {
            return PathJumpMode::Off;
        }
        #[cfg(feature = "fuzz-divefuzz")]
        if self.divefuzz_mode.is_only() {
            return PathJumpMode::Off;
        }
        #[cfg(feature = "fuzz-simfuzz")]
        if self.simfuzz_mode.is_only() {
            return PathJumpMode::Off;
        }
        self.path_jump_mode
    }

    pub fn effective_prior_table(&self) -> bool {
        use super::prior::PriorTableMode;
        match self.prior_table_mode {
            PriorTableMode::On => true,
            PriorTableMode::Off => false,
            PriorTableMode::Auto => {
                self.feedback_mode.uses_data_diversity() || self.effective_path_jump_mode().is_dag_guided()
            }
        }
    }

    pub fn parse(matches: &getopts::Matches) -> Result<Self, String> {
        let mode = match matches.opt_str("fuzz-mode").as_deref() {
            Some("judge-only") => Mode::JudgeOnly,
            Some("replay-log") => Mode::ReplayLog,
            Some("campaign") => Mode::Campaign,
            _ => return Err("--fuzz-mode 必须是 judge-only、replay-log 或 campaign".into()),
        };
        let required = |name: &str| matches.opt_str(name).ok_or_else(|| format!("fuzz 需要 --{name}"));
        let known_bug_policy = match matches.opt_str("fuzz-known-bug-policy").as_deref() {
            None | Some("filter") => KnownBugPolicy::Filter,
            Some("guide") => KnownBugPolicy::Guide,
            Some("seed") => KnownBugPolicy::Seed,
            Some(_) => return Err("--fuzz-known-bug-policy 必须为 filter、guide 或 seed".into()),
        };
        let known_bugs = matches.opt_str("difftest-known-bugs").map(PathBuf::from);
        let option = |name: &str| matches.opt_defined(name).then(|| matches.opt_str(name)).flatten();
        let platform_dir = option("platform-dir").map(PathBuf::from);
        let executor = option("executor");
        let config_path = option("config");
        let unified = if matches!(mode, Mode::Campaign) && executor.as_deref() != Some("model") {
            config_path
                .as_deref()
                .map(|path| PlatformConfig::load(Path::new(path), platform_dir.as_deref()))
                .transpose()?
                .flatten()
        } else {
            None
        };
        if platform_dir.is_some() && unified.is_none() {
            return Err("--platform-dir 需要在 campaign 中使用带 [platform] 的 -C 配置".into());
        }
        let threshold = |name| -> Result<Option<usize>, String> {
            option(name)
                .map(|value| {
                    let count = value.parse().map_err(|_| format!("--{name} 必须是正整数"))?;
                    if count == 0 {
                        return Err(format!("--{name} 必须大于零"));
                    }
                    Ok(count)
                })
                .transpose()
        };
        let fuzz_producers = matches
            .opt_str("fuzz-producers")
            .map(|value| {
                let count = value.parse::<usize>().map_err(|e| format!("--fuzz-producers 无效：{e}"))?;
                if count == 0 {
                    return Err("--fuzz-producers 必须大于零".to_owned());
                }
                Ok(count)
            })
            .transpose()?;
        let (fuzz_core_budget, fuzz_core_budget_disabled) = match option("fuzz-core-budget") {
            None => (None, false),
            Some(value) => {
                let cores = value.parse::<i64>().map_err(|_| {
                    "--fuzz-core-budget 必须是大于等于 2 的整数，或为负数（如 -1）表示关闭自平衡".to_owned()
                })?;
                if cores < 0 {
                    (None, true)
                } else if cores < 2 {
                    return Err("--fuzz-core-budget 必须大于等于 2，或为负数（如 -1）表示关闭自平衡".into());
                } else {
                    (Some(cores as usize), false)
                }
            }
        };
        let fuzz_init_workers = option("difftest-workers")
            .as_deref()
            .map(|value| {
                let count = value.parse::<usize>().map_err(|error| error.to_string())?;
                if count == 0 {
                    return Err("差分执行并发度必须大于零".to_owned());
                }
                Ok(count)
            })
            .transpose()?;
        let fuzz_control_file = option("fuzz-control-file").map(PathBuf::from);
        let has_fuzz_control_file = fuzz_control_file.is_some();
        let explicit_path_jump_mode = option("fuzz-path-jump-mode").map(|mode| mode.parse()).transpose()?;
        let mut options = Self {
            mode,
            scenario: required("fuzz-scenario")?,
            corpus: matches.opt_str("fuzz-corpus").map(Into::into),
            inputs: matches.opt_str("fuzz-inputs").map(Into::into),
            mutations: matches.opt_str("fuzz-mutations").map(Into::into),
            output: required("fuzz-output")?.into(),
            random_seed: matches
                .opt_str("fuzz-seed")
                .unwrap_or_else(|| "0".into())
                .parse()
                .map_err(|e| format!("随机数初值无效：{e}"))?,
            budget: matches
                .opt_str("fuzz-budget")
                .map(|value| value.parse::<usize>())
                .transpose()
                .map_err(|e| format!("预算无效：{e}"))?,
            fuzz_producers,
            fuzz_init_workers,
            fuzz_core_budget,
            fuzz_core_budget_disabled,
            fuzz_control_file,
            class_limit: match matches.opt_str("fuzz-class-limit") {
                None => None,
                Some(value) => {
                    let limit = value.parse::<usize>().map_err(|e| format!("初始 corpus 守卫类上限无效：{e}"))?;
                    if limit == 0 {
                        return Err("--fuzz-class-limit 必须大于零".into());
                    }
                    Some(limit)
                }
            },
            target_scope: if matches.opt_defined("fuzz-target-scope") {
                TargetScope::parse_raw(&matches.opt_strs("fuzz-target-scope"))?
            } else {
                TargetScope::default()
            },
            control_percent: matches
                .opt_str("fuzz-control-percent")
                .unwrap_or_else(|| if matches.opt_present("fuzz-mutations") { "5".into() } else { "0".into() })
                .parse()
                .map_err(|e| format!("对照比例无效：{e}"))?,
            certify_all: matches.opt_present("fuzz-certify-all"),
            #[cfg(feature = "fuzz-ablation")]
            ablation: AblationOptions {
                structured_mut: !(matches.opt_defined("fuzz-no-structured-mut")
                    && matches.opt_present("fuzz-no-structured-mut")),
                shadow_enabled: !(matches.opt_defined("fuzz-no-shadow") && matches.opt_present("fuzz-no-shadow")),
                shadow_mode: match option("fuzz-shadow-mode").as_deref() {
                    None | Some("native") => ShadowMode::Native,
                    Some("random") => ShadowMode::Random,
                    Some(_) => return Err("--fuzz-shadow-mode 必须为 native 或 random".into()),
                },
                auto_grow: !(matches.opt_defined("fuzz-no-auto-grow") && matches.opt_present("fuzz-no-auto-grow")),
                prelude_enabled: !(matches.opt_defined("fuzz-no-prelude") && matches.opt_present("fuzz-no-prelude")),
                generic_mut: matches.opt_defined("fuzz-generic-mut") && matches.opt_present("fuzz-generic-mut"),
            },
            #[cfg(feature = "fuzz-drvfuzz")]
            drvfuzz_mode: match option("fuzz-drvfuzz-mode").as_deref() {
                None => super::drvfuzz::DrvFuzzMode::Off,
                Some(value) => value.parse::<super::drvfuzz::DrvFuzzMode>()?,
            },
            #[cfg(feature = "fuzz-divefuzz")]
            divefuzz_mode: match option("fuzz-divefuzz-mode").as_deref() {
                None => super::divefuzz::DiveFuzzMode::Off,
                Some(value) => value.parse::<super::divefuzz::DiveFuzzMode>()?,
            },
            #[cfg(feature = "fuzz-mab")]
            mab_mode: match option("fuzz-mab-mode").as_deref() {
                None => super::mab::MabMode::Off,
                Some(value) => value.parse::<super::mab::MabMode>()?,
            },
            #[cfg(feature = "fuzz-simfuzz")]
            simfuzz_mode: match option("fuzz-simfuzz-mode").as_deref() {
                None => super::simfuzz::SimFuzzMode::Off,
                Some(value) => value.parse::<super::simfuzz::SimFuzzMode>()?,
            },
            path_jump_mode: explicit_path_jump_mode.unwrap_or_default(),
            prior_table_mode: option("fuzz-prior-table").map(|mode| mode.parse()).transpose()?.unwrap_or_default(),
            shadow_prob: match option("fuzz-shadow-prob") {
                None => None,
                Some(value) => {
                    let pct = value.parse::<u8>().map_err(|_| "--fuzz-shadow-prob 必须在 0 到 100 之间".to_owned())?;
                    if pct > 100 {
                        return Err("--fuzz-shadow-prob 必须在 0 到 100 之间".into());
                    }
                    Some(pct)
                }
            },
            mut_smt_timeout_secs: match option("fuzz-mut-smt-timeout") {
                None => None,
                Some(value) => {
                    let secs = value.parse::<u64>().map_err(|_| "--fuzz-mut-smt-timeout 必须是正整数秒".to_owned())?;
                    if secs == 0 {
                        return Err("--fuzz-mut-smt-timeout 必须大于零".into());
                    }
                    Some(secs)
                }
            },
            feedback: option("fuzz-feedback").map_or(Ok(FeedbackSelection::All), |value| value.parse())?,
            feedback_mode: option("fuzz-feedback-mode").map_or(Ok(FeedbackMode::default()), |value| value.parse())?,
            max_rounds: threshold("fuzz-max-rounds")?,
            stop_on_bugs: threshold("fuzz-stop-on-bugs")?,
            stall_samples: threshold("fuzz-stall-samples")?,
            stall_seconds: threshold("fuzz-stall-seconds")?,
            time_limit_seconds: threshold("fuzz-time-limit")?,
            known_bug_policy,
            dag_cov_enabled: {
                let enabled = matches.opt_defined("fuzz-dag-cov") && matches.opt_present("fuzz-dag-cov");
                if !enabled && (option("fuzz-dag-cov-interval").is_some() || option("fuzz-dag-cov-output").is_some()) {
                    return Err(
                        "指定 --fuzz-dag-cov-interval 或 --fuzz-dag-cov-output 时必须同时开启 --fuzz-dag-cov".into()
                    );
                }
                enabled
            },
            dag_cov_interval_secs: match option("fuzz-dag-cov-interval") {
                None => 120,
                Some(value) => {
                    let secs = value.parse::<u64>().map_err(|_| "--fuzz-dag-cov-interval 必须是正整数秒".to_owned())?;
                    if secs == 0 {
                        return Err("--fuzz-dag-cov-interval 必须大于 0".into());
                    }
                    if std::time::Instant::now().checked_add(std::time::Duration::from_secs(secs)).is_none() {
                        return Err(format!("--fuzz-dag-cov-interval 过大（{secs} 秒），超出系统时钟范围"));
                    }
                    secs
                }
            },
            dag_cov_output: option("fuzz-dag-cov-output").map(PathBuf::from),
            dag_cov_protected_paths: if matches.opt_defined("fuzz-dag-cov") && matches.opt_present("fuzz-dag-cov") {
                fn protect_executable_path(bin_path: &Path, out: &mut Vec<PathBuf>) {
                    out.push(bin_path.to_path_buf());
                    out.extend(super::replay_dag_cov::resolve_all_executables_in_path(bin_path));
                    // 同步保护由 objdump / nm / gcc / cc 推导出的同目录/同前缀 objcopy（对齐 platform/runners/vexriscv.rs:23-33,98-108，保留路径中的空格）。
                    if let Some(file_name) = bin_path.file_name().and_then(|s| s.to_str()) {
                        for suffix in ["objdump", "nm", "gcc", "cc"] {
                            if let Some(prefix) = file_name.strip_suffix(suffix) {
                                let objcopy_name = format!("{prefix}objcopy");
                                let objcopy_path = match bin_path.parent() {
                                    Some(parent) if !parent.as_os_str().is_empty() => parent.join(&objcopy_name),
                                    _ => PathBuf::from(&objcopy_name),
                                };
                                out.push(objcopy_path.clone());
                                out.extend(super::replay_dag_cov::resolve_all_executables_in_path(&objcopy_path));
                            }
                        }
                    }
                }
                fn protect_cmd_token(cmd: &str, out: &mut Vec<PathBuf>) {
                    if let Some(bin) = cmd.split_whitespace().next() {
                        protect_executable_path(Path::new(bin), out);
                    }
                }
                let mut protected = Vec::new();
                for flag in [
                    "A",
                    "S",
                    "difftest-known-bugs",
                    "difftest-allowed-mismatches",
                    "testcase-compiler",
                    "difftest-observer",
                    "difftest-scheduler",
                    "difftest-scheduler-config",
                    "itrace",
                    "ftrace",
                    "btrace",
                    "trace-output",
                ] {
                    if let Some(p) = option(flag) {
                        protected.push(PathBuf::from(p));
                    }
                }
                for flag in ["C", "path-merge-config", "execution-limits-config", "encoding-slices-config"] {
                    if let Some(p) = option(flag) {
                        super::replay_dag_cov::collect_toml_with_includes(Path::new(&p), &mut protected);
                    }
                }
                if let Some(ref cfg) = unified {
                    protected.push(cfg.path.clone());
                    protected.push(cfg.dut.executable.clone());
                    protected.push(cfg.reference.executable.clone());
                    if let Some(p) = &cfg.rules.allowed_mismatches_path {
                        protected.push(p.clone());
                    }
                    if let Some(p) = &cfg.rules.known_bugs_path {
                        protected.push(p.clone());
                    }
                    if let Some(obs) = cfg.runner_config.get("observer").and_then(toml::Value::as_str) {
                        protected.push(cfg.asset_dir.join(obs));
                    }
                    // 同时保护顶层工具链键与 [[toolchain]] 数组键（对齐 isla-lib/src/config.rs:821-828）。
                    for key in ["assembler", "linker", "nm", "objdump", "objcopy", "gcc", "compiler"] {
                        if let Some(cmd) = cfg.architecture.get(key).and_then(toml::Value::as_str) {
                            protect_cmd_token(cmd, &mut protected);
                        }
                    }
                    if let Some(toolchains) = cfg.architecture.get("toolchain").and_then(toml::Value::as_array) {
                        for tc in toolchains {
                            for key in ["assembler", "linker", "nm", "objdump", "objcopy", "gcc", "compiler"] {
                                if let Some(cmd) = tc.get(key).and_then(toml::Value::as_str) {
                                    protect_cmd_token(cmd, &mut protected);
                                }
                            }
                        }
                    }
                }
                if let Some(p) = option("testcase-compiler") {
                    protect_executable_path(Path::new(&p), &mut protected);
                }
                if matches.opt_defined("path-cache-read") {
                    for raw in matches.opt_strs("path-cache-read") {
                        super::replay_dag_cov::collect_cache_protected_paths(Path::new(&raw), &mut protected);
                    }
                }
                if let Some(raw) = option("path-cache-write") {
                    super::replay_dag_cov::collect_cache_protected_paths(Path::new(&raw), &mut protected);
                }
                protected
            } else {
                Vec::new()
            },
            difftest: match (executor.as_deref(), unified) {
                (None | Some("difftest"), Some(config)) => {
                    let host = match option("difftest-host").as_deref() {
                        None | Some("local") => EmuHost::Local,
                        Some("scheduler") => {
                            let required_path = |name| {
                                option(name).map(PathBuf::from).ok_or_else(|| format!("scheduler 需要 --{name}"))
                            };
                            EmuHost::Scheduler {
                                entry: required_path("difftest-scheduler")?,
                                config: required_path("difftest-scheduler-config")?,
                                node: option("difftest-node").ok_or("scheduler 需要 --difftest-node")?,
                                bundle: option("difftest-remote-bundle")
                                    .ok_or("scheduler 需要 --difftest-remote-bundle")?,
                                cores: option("difftest-scheduler-cores")
                                    .map(|v| v.parse::<usize>())
                                    .transpose()
                                    .map_err(|error| error.to_string())?
                                    .unwrap_or(4),
                            }
                        }
                        Some(_) => return Err("--difftest-host 必须为 local 或 scheduler".into()),
                    };
                    host.validate()?;
                    if (fuzz_core_budget.is_some() || has_fuzz_control_file) && !matches!(host, EmuHost::Local) {
                        return Err(
                            "--fuzz-core-budget 与 --fuzz-control-file 仅支持本机差分执行（--difftest-host local），不支持 scheduler"
                                .into(),
                        );
                    }
                    let workers = fuzz_init_workers.unwrap_or_else(|| {
                        fuzz_core_budget.map_or_else(|| host.default_workers(), |budget| budget - budget / 2)
                    });
                    let timeout = option("difftest-timeout")
                        .map(|value| value.parse::<u64>())
                        .transpose()
                        .map_err(|error| error.to_string())?;
                    let max_cycles = option("difftest-max-cycles")
                        .map(|value| value.parse::<u64>())
                        .transpose()
                        .map_err(|error| error.to_string())?;
                    host.validate_workers(workers)?;
                    if timeout == Some(0) {
                        return Err("单例超时必须大于零".into());
                    }
                    if max_cycles == Some(0) {
                        return Err("周期上限必须大于零".into());
                    }
                    let overrides = CliOverrides {
                        compiler: option("testcase-compiler").map(PathBuf::from),
                        runner_entry_mode: option("testcase-entry-mode"),
                        runner_observer: option("difftest-observer").map(PathBuf::from),
                        host: Some(host),
                        toolchain: option("toolchain"),
                        allowed_mismatches: option("difftest-allowed-mismatches").map(PathBuf::from),
                        known_bugs,
                        known_bug_policy,
                        max_cycles,
                        timeout,
                    };
                    let platform = Arc::new(Platform::from_config(config, &overrides)?);
                    Some(Selection { platform, workers })
                }
                (None | Some("model"), None) => None,
                (Some("difftest"), None) => {
                    return Err("--executor difftest 需要 campaign 和带 [platform] 的 -C 配置".into())
                }
                _ => return Err("--executor 必须为 model 或 difftest".into()),
            },
        };
        if explicit_path_jump_mode.is_some() {
            if options.path_jump_mode != options.effective_path_jump_mode() {
                return Err("--fuzz-path-jump-mode 仅用于允许 SMT 变异的 campaign，不能与纯对照、通用具体变异或外部算子 only 模式同时启用".into());
            }
        } else {
            options.path_jump_mode = options.effective_path_jump_mode();
        }
        // 直接求解的 campaign 要等探索结束后才能确定是否需要初始 corpus。
        if !matches!(options.mode, Mode::Campaign)
            && options.corpus.is_none()
            && !matches.opt_present("path-cache-read")
        {
            return Err("没有 --fuzz-corpus 时需要 --path-cache-read 生成初始 corpus".into());
        }
        if options.difftest.is_some() && !matches!(options.mode, Mode::Campaign) {
            return Err("--executor difftest 仅用于 campaign".into());
        }
        if options.dag_cov_enabled && !matches!(options.mode, Mode::Campaign) {
            return Err("--fuzz-dag-cov 仅用于 campaign 模式，不支持 judge-only 或 replay-log".into());
        }
        if options.scenario.is_empty() {
            return Err("场景 id 不得为空".into());
        }
        if options.budget == Some(0) || options.control_percent > 100 {
            return Err("预算必须大于零，对照百分比必须在 0 到 100 之间".into());
        }
        if options.fuzz_producers == Some(0) {
            return Err("--fuzz-producers 必须大于零".into());
        }
        if matches!(options.mode, Mode::Campaign) && options.control_percent > 0 && options.mutations.is_none() {
            return Err("campaign 的对照使用 replay-log 记录池，需要 --fuzz-mutations".into());
        }
        if matches!(options.mode, Mode::JudgeOnly) && options.inputs.is_none() {
            return Err("judge-only 需要 --fuzz-inputs mutants.jsonl".into());
        }
        if matches!(options.mode, Mode::ReplayLog) && options.mutations.is_none() {
            return Err("replay-log 需要 --fuzz-mutations mutations.json".into());
        }
        #[cfg(feature = "fuzz-ablation")]
        if options.ablation.generic_mut && options.difftest.is_none() {
            return Err("--fuzz-generic-mut 为硬件专用差分变异模式，需要 --executor difftest".into());
        }
        #[cfg(feature = "fuzz-drvfuzz")]
        if options.drvfuzz_mode.is_enabled() && options.difftest.is_none() {
            return Err(
                "--fuzz-drvfuzz-mode 需要 --executor difftest（纯模型模式不支持硬件反馈与 SDModel 变异）".into()
            );
        }
        #[cfg(feature = "fuzz-simfuzz")]
        if options.simfuzz_mode.is_enabled() && options.difftest.is_none() {
            return Err("--fuzz-simfuzz-mode 需要 --executor difftest（纯模型模式不支持硬件反馈与块级变异）".into());
        }
        {
            #[allow(unused_mut)]
            let mut exclusive_modes: Vec<&'static str> = Vec::new();
            #[cfg(feature = "fuzz-ablation")]
            if options.ablation.generic_mut {
                exclusive_modes.push("--fuzz-generic-mut");
            }
            #[cfg(feature = "fuzz-drvfuzz")]
            if options.drvfuzz_mode.is_only() {
                exclusive_modes.push("--fuzz-drvfuzz-mode only");
            }
            #[cfg(feature = "fuzz-divefuzz")]
            if options.divefuzz_mode.is_only() {
                exclusive_modes.push("--fuzz-divefuzz-mode only");
            }
            #[cfg(feature = "fuzz-simfuzz")]
            if options.simfuzz_mode.is_only() {
                exclusive_modes.push("--fuzz-simfuzz-mode only");
            }
            if exclusive_modes.len() > 1 {
                return Err(format!("互斥的单一策略模式不得同时启用：{}", exclusive_modes.join(" / ")));
            }
            #[allow(unused_variables)]
            if let Some(&only_mode) = exclusive_modes.first() {
                #[cfg(feature = "fuzz-drvfuzz")]
                if options.drvfuzz_mode.is_hybrid() {
                    return Err(format!("{only_mode} 不得与 --fuzz-drvfuzz-mode hybrid 同时启用"));
                }
                #[cfg(feature = "fuzz-divefuzz")]
                if options.divefuzz_mode.is_hybrid() {
                    return Err(format!("{only_mode} 不得与 --fuzz-divefuzz-mode hybrid 同时启用"));
                }
                #[cfg(feature = "fuzz-simfuzz")]
                if options.simfuzz_mode.is_hybrid() {
                    return Err(format!("{only_mode} 不得与 --fuzz-simfuzz-mode hybrid 同时启用"));
                }
            }
        }
        #[cfg(feature = "fuzz-mab")]
        if options.mab_mode.is_enabled() {
            #[cfg(feature = "fuzz-ablation")]
            if options.ablation.generic_mut {
                return Err("--fuzz-mab 不得与 --fuzz-generic-mut 同时启用".into());
            }
            #[cfg(feature = "fuzz-drvfuzz")]
            if options.drvfuzz_mode.is_only() {
                return Err("--fuzz-mab 不得与 --fuzz-drvfuzz-mode only 同时启用".into());
            }
            #[cfg(feature = "fuzz-divefuzz")]
            if options.divefuzz_mode.is_only() {
                return Err("--fuzz-mab 不得与 --fuzz-divefuzz-mode only 同时启用".into());
            }
            #[cfg(feature = "fuzz-simfuzz")]
            if options.simfuzz_mode.is_only() {
                return Err("--fuzz-mab 不得与 --fuzz-simfuzz-mode only 同时启用".into());
            }
        }
        for flag in [
            "check-samples",
            "check-samples-judge",
            "judge-resident",
            "judge-resident-out",
            "judge-resident-fast",
            "judge-resident-batch-size",
        ] {
            if matches.opt_present(flag) {
                return Err(format!("fuzz 不得与 --{flag} 同时使用"));
            }
        }
        Ok(options)
    }
}
