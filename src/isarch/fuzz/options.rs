//! 公共命令选项与模式约束。
use super::difftest::{Config, Selection};
use super::feedback::FeedbackSelection;
use super::platform::{CliOverrides, Platform, PlatformConfig};
use isla_lib::config::read_merged_config;
use std::{
    path::{Path, PathBuf},
    sync::Arc,
};

pub(super) fn difftest_source_dir(manifest: &Path) -> PathBuf {
    manifest
        .ancestors()
        .map(|root| root.join("difftest-xiangshan"))
        .find(|path| path.is_dir())
        .unwrap_or_else(|| manifest.join("difftest-xiangshan"))
}

/// 为显式启用的 Python 差分后端定位旧分页工具。
pub(super) fn configure_python_paging_tools(command: &mut std::process::Command) {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    for (name, default) in [
        ("DIFFTEST_XIANGSHAN_DIR", difftest_source_dir(manifest)),
        ("PT_DECODE_DIR", manifest.join("agents/path_merge_call_support/pt_decode")),
    ] {
        if std::env::var_os(name).is_none() {
            command.env(name, default);
        }
    }
}

/// 差分执行器构建本机测试程序时使用的选项。
#[derive(Clone, Debug)]
pub struct TestcaseOptions {
    pub compiler: PathBuf,
    pub entry_mode: super::testcase::EntryMode,
}

impl Default for TestcaseOptions {
    fn default() -> Self {
        Self { compiler: "riscv64-unknown-elf-gcc".into(), entry_mode: super::testcase::EntryMode::Mprv }
    }
}

impl TestcaseOptions {
    pub fn parse(matches: &getopts::Matches) -> Result<Self, String> {
        Ok(Self {
            compiler: matches
                .opt_str("testcase-compiler")
                .map(PathBuf::from)
                .unwrap_or_else(|| Self::default().compiler),
            entry_mode: match matches.opt_str("testcase-entry-mode").as_deref() {
                None | Some("mprv") => super::testcase::EntryMode::Mprv,
                Some("s") => super::testcase::EntryMode::S,
                Some(_) => return Err("testcase-entry-mode 必须为 mprv 或 s".into()),
            },
        })
    }
}

/// 原生执行为默认；Python 仅在显式指定时启用，不自动切换。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DifftestBackend {
    Rust,
    Python,
}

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
    pub class_limit: Option<usize>,
    pub control_percent: usize,
    pub certify_all: bool,
    pub feedback: FeedbackSelection,
    pub max_rounds: Option<usize>,
    pub stop_on_bugs: Option<usize>,
    pub stall_samples: Option<usize>,
    pub stall_seconds: Option<usize>,
    pub known_bug_policy: KnownBugPolicy,
    pub difftest: Option<Selection>,
}
impl Options {
    pub fn parse(matches: &getopts::Matches) -> Result<Self, String> {
        let source = std::env::var_os("DIFFTEST_XIANGSHAN_DIR").map(PathBuf::from);
        Self::parse_with_workspace(matches, Path::new(env!("CARGO_MANIFEST_DIR")), source.as_deref())
    }

    fn parse_with_workspace(
        matches: &getopts::Matches,
        manifest: &Path,
        source: Option<&Path>,
    ) -> Result<Self, String> {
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
        let known_mismatches = matches.opt_str("difftest-known-mismatches").map(PathBuf::from);
        if known_bugs.is_some() && known_mismatches.is_some() {
            return Err("--difftest-known-bugs 与 --difftest-known-mismatches 不得同时使用".into());
        }
        let option = |name: &str| matches.opt_defined(name).then(|| matches.opt_str(name)).flatten();
        let platform_dir = option("platform-dir").map(PathBuf::from);
        let executor = option("executor");
        let config_path = option("config");
        let legacy_profile = option("difftest-profile").is_some();
        if let Some(path) = config_path.as_deref().filter(|_| executor.is_none() && legacy_profile) {
            if read_merged_config(Path::new(path))?.get("platform").is_some() {
                return Err(
                    "带 [platform] 的 -C 配置与 --difftest-profile 同用时，必须显式指定 --executor difftest".into()
                );
            }
        }
        let unified = if matches!(mode, Mode::Campaign) && executor.as_deref() != Some("model") && !legacy_profile {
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
        let options = Self {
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
            fuzz_producers: matches
                .opt_str("fuzz-producers")
                .map(|value| value.parse::<usize>())
                .transpose()
                .map_err(|e| format!("--fuzz-producers 无效：{e}"))?,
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
            control_percent: matches
                .opt_str("fuzz-control-percent")
                .unwrap_or_else(|| if matches.opt_present("fuzz-mutations") { "5".into() } else { "0".into() })
                .parse()
                .map_err(|e| format!("对照比例无效：{e}"))?,
            certify_all: matches.opt_present("fuzz-certify-all"),
            feedback: option("fuzz-feedback").map_or(Ok(FeedbackSelection::All), |value| value.parse())?,
            max_rounds: threshold("fuzz-max-rounds")?,
            stop_on_bugs: threshold("fuzz-stop-on-bugs")?,
            stall_samples: threshold("fuzz-stall-samples")?,
            stall_seconds: threshold("fuzz-stall-seconds")?,
            known_bug_policy,
            difftest: match (executor.as_deref(), unified) {
                (None | Some("difftest"), Some(config)) => {
                    if ["difftest-lock", "difftest-files", "difftest-worker"].iter().any(|name| option(name).is_some())
                    {
                        return Err("旧版差分资产参数需要同时指定 --difftest-profile".into());
                    }
                    if option("difftest-backend").is_some_and(|value| value != "rust")
                        || option("difftest-host").is_some_and(|value| value != "local")
                    {
                        return Err("统一平台配置使用本机原生执行器".into());
                    }
                    let host = EmuHost::Local;
                    let workers = option("difftest-workers")
                        .map(|value| value.parse::<usize>())
                        .transpose()
                        .map_err(|error| error.to_string())?
                        .unwrap_or_else(|| host.default_workers());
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
                        entry_mode: option("testcase-entry-mode")
                            .map(|_| TestcaseOptions::parse(matches).map(|options| options.entry_mode))
                            .transpose()?,
                        observer: option("difftest-observer").map(PathBuf::from),
                        toolchain: option("toolchain"),
                        allowed_mismatches: option("difftest-allowed-mismatches").map(PathBuf::from),
                        known_bugs: known_bugs.or(known_mismatches),
                        known_bug_policy,
                        max_cycles,
                        timeout,
                    };
                    let platform = Arc::new(Platform::from_config(config, &overrides)?);
                    Some(Selection::Unified { platform, workers })
                }
                (None | Some("model"), None) => None,
                (Some("difftest"), None) => {
                    let source = source.map_or_else(|| difftest_source_dir(manifest), Path::to_path_buf);
                    let base = source.parent().unwrap_or(&source).join("output/ecfg4b");
                    let path = |name: &str, default: PathBuf| -> Result<PathBuf, String> {
                        let path = matches.opt_str(name).map(PathBuf::from).unwrap_or(default);
                        std::fs::canonicalize(&path).map_err(|error| format!("--{name}: {error}（{}）", path.display()))
                    };
                    let timeout = matches
                        .opt_str("difftest-timeout")
                        .map(|value| value.parse::<u64>())
                        .transpose()
                        .map_err(|e| e.to_string())?;
                    if timeout == Some(0) {
                        return Err("单例超时必须大于零".into());
                    }
                    let backend = match matches.opt_str("difftest-backend").as_deref() {
                        None | Some("rust") => DifftestBackend::Rust,
                        Some("python") => DifftestBackend::Python,
                        Some(_) => return Err("--difftest-backend 必须为 rust 或 python".into()),
                    };
                    if backend == DifftestBackend::Python {
                        if timeout.is_some_and(|timeout| timeout > 600) {
                            return Err("Python 备份后端的 --difftest-timeout 不得超过 600 秒".into());
                        }
                        if matches.opt_present("difftest-allowed-mismatches")
                            || known_bugs.is_some()
                            || known_mismatches.is_some()
                        {
                            return Err("Python 备份后端不支持外部差分表".into());
                        }
                        if known_bug_policy != KnownBugPolicy::Filter {
                            return Err("Python 备份后端只支持 --fuzz-known-bug-policy filter".into());
                        }
                    }
                    let host = match matches.opt_str("difftest-host").as_deref() {
                        None | Some("local") => EmuHost::Local,
                        Some("scheduler") => {
                            let entry = matches
                                .opt_str("difftest-scheduler")
                                .map(PathBuf::from)
                                .or_else(|| {
                                    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                                        .ancestors()
                                        .map(|root| root.join("scheduler/scripts/run_remote.py"))
                                        .find(|path| path.is_file())
                                })
                                .ok_or("需要 --difftest-scheduler 指定已有 scheduler 入口")?;
                            let entry = std::fs::canonicalize(entry).map_err(|e| e.to_string())?;
                            let config = path(
                                "difftest-scheduler-config",
                                entry.parent().unwrap().parent().unwrap().join("nodes.conf"),
                            )?;
                            let cores = matches
                                .opt_str("difftest-scheduler-cores")
                                .unwrap_or_else(|| "4".into())
                                .parse::<usize>()
                                .map_err(|e| e.to_string())?;
                            EmuHost::Scheduler {
                                entry,
                                config,
                                node: matches.opt_str("difftest-node").unwrap_or_else(|| "public-4090server".into()),
                                bundle: matches
                                    .opt_str("difftest-remote-bundle")
                                    .unwrap_or_else(|| "~/isla-runner/emu-bundle-3f20ac89e".into()),
                                cores,
                            }
                        }
                        Some(_) => return Err("--difftest-host 必须为 local 或 scheduler".into()),
                    };
                    host.validate()?;
                    let workers = matches
                        .opt_str("difftest-workers")
                        .map(|value| value.parse::<usize>())
                        .transpose()
                        .map_err(|e| e.to_string())?
                        .unwrap_or_else(|| host.default_workers());
                    host.validate_workers(workers)?;
                    if backend == DifftestBackend::Python && !matches!(host, EmuHost::Local) {
                        return Err("Python 备份后端只支持本机".into());
                    }
                    let max_cycles = matches
                        .opt_str("difftest-max-cycles")
                        .map(|value| value.parse::<u64>())
                        .transpose()
                        .map_err(|e| e.to_string())?;
                    if max_cycles == Some(0) {
                        return Err("emu 周期上限必须大于零".into());
                    }
                    let testcase = TestcaseOptions::parse(matches)?;
                    if backend == DifftestBackend::Python && testcase.entry_mode != super::testcase::EntryMode::Mprv {
                        return Err("Python 备份后端只支持 mprv 入口".into());
                    }
                    let worker_default = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tools/fuzz/paging_worker.py");
                    let worker = if backend == DifftestBackend::Python {
                        path("difftest-worker", worker_default)?
                    } else {
                        worker_default
                    };
                    let files_default = base.join("files.json");
                    let local = matches!(host, EmuHost::Local);
                    let asset = |name: &str, default: PathBuf| {
                        if matches.opt_present(name) {
                            return path(name, default);
                        }
                        std::fs::canonicalize(&default).map_err(|error| {
                            let files = if local { "--difftest-files、" } else { "" };
                            format!("缺少差分执行默认资产，请显式传递 {files}--difftest-profile、--difftest-lock、--difftest-observer（--{name}：{}：{error}）", default.display())
                        })
                    };
                    let files = if local { asset("difftest-files", files_default)? } else { files_default };
                    Some(Selection::Legacy(Config {
                        backend,
                        host,
                        testcase,
                        max_cycles,
                        worker,
                        profile: asset("difftest-profile", base.join("profile.json"))?,
                        lock: asset("difftest-lock", base.join("profile.lock.json"))?,
                        files,
                        observer: asset("difftest-observer", base.join("nemu_native_observer.so"))?,
                        allowed_mismatches: matches.opt_str("difftest-allowed-mismatches").map(PathBuf::from),
                        known_bugs: known_bugs.or(known_mismatches),
                        known_bug_policy,
                        output: PathBuf::from(required("fuzz-output")?).join("difftest"),
                        workers,
                        timeout,
                    }))
                }
                _ => return Err("--executor 必须为 model 或 difftest".into()),
            },
        };
        if options.corpus.is_none() && !matches.opt_present("path-cache-read") {
            return Err("没有 --fuzz-corpus 时需要 --path-cache-read 生成初始 corpus".into());
        }
        if options.difftest.is_some() && !matches!(options.mode, Mode::Campaign) {
            return Err("--executor difftest 仅用于 campaign".into());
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

#[cfg(test)]
mod cache_fuzz_tests {
    use super::*;
    #[test]
    fn removed_fuzz_batch_size_is_rejected() {
        assert_eq!(
            parser().parse(["--fuzz-batch-size", "2"]).unwrap_err(),
            getopts::Fail::UnrecognizedOption("fuzz-batch-size".into())
        );
    }

    #[test]
    fn platform_config_with_legacy_profile_requires_explicit_difftest() {
        let matches = parser()
            .parse([
                "--fuzz-mode",
                "campaign",
                "--fuzz-scenario",
                "example",
                "--fuzz-output",
                "unused",
                "--fuzz-control-percent",
                "0",
                "--path-cache-read",
                "cache",
                "-C",
                concat!(env!("CARGO_MANIFEST_DIR"), "/configs/riscv64_xiangshan.toml"),
                "--difftest-profile",
                "profile.json",
            ])
            .unwrap();
        assert_eq!(
            Options::parse(&matches).unwrap_err(),
            "带 [platform] 的 -C 配置与 --difftest-profile 同用时，必须显式指定 --executor difftest"
        );
    }

    fn parser() -> getopts::Options {
        let mut parser = getopts::Options::new();
        parser.optopt("C", "config", "", "FILE");
        for name in [
            "fuzz-mode",
            "fuzz-scenario",
            "fuzz-corpus",
            "fuzz-output",
            "fuzz-control-percent",
            "path-cache-read",
            "fuzz-inputs",
            "fuzz-mutations",
            "fuzz-seed",
            "fuzz-budget",
            "fuzz-producers",
            "fuzz-class-limit",
            "fuzz-feedback",
            "fuzz-max-rounds",
            "fuzz-stop-on-bugs",
            "fuzz-stall-samples",
            "fuzz-stall-seconds",
            "executor",
            "difftest-timeout",
            "difftest-backend",
            "difftest-host",
            "difftest-workers",
            "difftest-worker",
            "difftest-max-cycles",
            "difftest-files",
            "difftest-profile",
            "difftest-lock",
            "difftest-observer",
            "difftest-known-mismatches",
            "difftest-allowed-mismatches",
            "difftest-known-bugs",
            "fuzz-known-bug-policy",
            "testcase-compiler",
            "testcase-entry-mode",
        ] {
            parser.optopt("", name, "", "VALUE");
        }
        for name in [
            "fuzz-certify-all",
            "check-samples",
            "check-samples-judge",
            "judge-resident",
            "judge-resident-out",
            "judge-resident-fast",
            "judge-resident-batch-size",
        ] {
            parser.optflag("", name, "");
        }
        parser
    }

    fn parse_local_difftest(extra_args: &[&str]) -> Result<Options, String> {
        let existing_file = concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml");
        let mut args = vec![
            "--fuzz-mode",
            "campaign",
            "--fuzz-scenario",
            "example",
            "--fuzz-output",
            "unused",
            "--fuzz-control-percent",
            "0",
            "--path-cache-read",
            "cache",
            "--executor",
            "difftest",
            "--difftest-files",
            existing_file,
            "--difftest-profile",
            existing_file,
            "--difftest-lock",
            existing_file,
            "--difftest-observer",
            existing_file,
        ];
        args.extend_from_slice(extra_args);
        Options::parse(&parser().parse(args).unwrap())
    }

    #[test]
    fn local_difftest_defaults_to_four_workers() {
        let options = parse_local_difftest(&[]).unwrap();
        let config = options.difftest.unwrap().into_legacy();
        assert_eq!(config.workers, 4);
        assert_eq!((config.timeout, config.max_cycles), (None, None));
    }

    #[test]
    fn fuzz_producers_parses_and_rejects_zero() {
        assert_eq!(parse_local_difftest(&[]).unwrap().fuzz_producers, None);
        assert_eq!(parse_local_difftest(&["--fuzz-producers", "64"]).unwrap().fuzz_producers, Some(64));
        let error = parse_local_difftest(&["--fuzz-producers", "0"]).unwrap_err();
        assert!(error.contains("--fuzz-producers 必须大于零"), "{error}");
    }

    #[test]
    fn local_difftest_parses_split_mismatch_tables_and_known_bug_policy() {
        let options = parse_local_difftest(&[]).unwrap();
        assert_eq!(options.known_bug_policy, KnownBugPolicy::Filter);
        assert_eq!(options.difftest.unwrap().into_legacy().known_bugs, None);

        let options = parse_local_difftest(&[
            "--difftest-allowed-mismatches",
            "allowed.json",
            "--difftest-known-bugs",
            "known.json",
            "--fuzz-known-bug-policy",
            "seed",
        ])
        .unwrap();
        assert_eq!(options.known_bug_policy, KnownBugPolicy::Seed);
        let difftest = options.difftest.unwrap().into_legacy();
        assert_eq!(difftest.allowed_mismatches, Some(PathBuf::from("allowed.json")));
        assert_eq!(difftest.known_bugs, Some(PathBuf::from("known.json")));
        assert_eq!(difftest.known_bug_policy, KnownBugPolicy::Seed);

        let options = parse_local_difftest(&["--difftest-known-mismatches", "legacy.json"]).unwrap();
        assert_eq!(options.difftest.unwrap().into_legacy().known_bugs, Some(PathBuf::from("legacy.json")));
    }

    #[test]
    fn local_difftest_rejects_conflicting_known_bug_aliases() {
        let error = parse_local_difftest(&[
            "--difftest-known-bugs",
            "known.json",
            "--difftest-known-mismatches",
            "legacy.json",
        ])
        .unwrap_err();
        assert!(error.contains("不得同时使用"), "{error}");
    }

    #[test]
    fn python_backend_rejects_external_tables_and_nondefault_known_bug_policy() {
        for extra in [
            vec!["--difftest-allowed-mismatches", "allowed.json"],
            vec!["--difftest-known-bugs", "known.json"],
            vec!["--difftest-known-mismatches", "legacy.json"],
            vec!["--fuzz-known-bug-policy", "guide"],
            vec!["--fuzz-known-bug-policy", "seed"],
        ] {
            let mut args = vec!["--difftest-backend", "python"];
            args.extend(extra);
            let error = parse_local_difftest(&args).unwrap_err();
            assert!(error.contains("Python 备份后端"), "{error}");
        }
    }

    #[test]
    fn local_difftest_accepts_large_limits_and_rejects_zero() {
        let options = parse_local_difftest(&[
            "--difftest-backend",
            "rust",
            "--difftest-workers",
            "1024",
            "--difftest-timeout",
            "601",
        ])
        .unwrap();
        let config = options.difftest.unwrap().into_legacy();
        assert_eq!((config.workers, config.timeout), (1024, Some(601)));
        assert_eq!(parse_local_difftest(&["--difftest-workers", "0"]).unwrap_err(), "本机差分执行并发数必须大于零");
        assert_eq!(parse_local_difftest(&["--difftest-timeout", "0"]).unwrap_err(), "单例超时必须大于零");
    }

    #[test]
    fn python_backend_timeout_stops_at_six_hundred_seconds() {
        let options = parse_local_difftest(&["--difftest-backend", "python", "--difftest-timeout", "600"]).unwrap();
        let config = options.difftest.unwrap().into_legacy();
        assert_eq!((config.backend, config.timeout), (DifftestBackend::Python, Some(600)));
        assert_eq!(
            parse_local_difftest(&["--difftest-backend", "python", "--difftest-timeout", "601"]).unwrap_err(),
            "Python 备份后端的 --difftest-timeout 不得超过 600 秒"
        );
    }

    #[test]
    fn scheduler_difftest_requires_one_worker() {
        let host = EmuHost::Scheduler {
            entry: PathBuf::new(),
            config: PathBuf::new(),
            node: "测试节点".into(),
            bundle: "/测试运行包".into(),
            cores: 4,
        };
        assert_eq!(host.validate_workers(1), Ok(()));
        for workers in [0, 2] {
            assert_eq!(host.validate_workers(workers), Err("scheduler 差分执行并发数必须为 1".into()));
        }
    }

    #[test]
    fn campaign_control_defaults_follow_mutation_records() {
        let parser = parser();
        let mut args = vec![
            "--fuzz-mode",
            "campaign",
            "--fuzz-scenario",
            "example",
            "--fuzz-output",
            "unused",
            "--path-cache-read",
            "cache",
        ];
        assert_eq!(Options::parse(&parser.parse(&args).unwrap()).unwrap().control_percent, 0);
        args.extend(["--fuzz-control-percent", "10"]);
        assert_eq!(
            Options::parse(&parser.parse(&args).unwrap()).unwrap_err(),
            "campaign 的对照使用 replay-log 记录池，需要 --fuzz-mutations"
        );
        args.extend(["--fuzz-mutations", "mutations.json"]);
        assert_eq!(Options::parse(&parser.parse(&args).unwrap()).unwrap().control_percent, 10);
        args[9] = "0";
        assert_eq!(Options::parse(&parser.parse(&args).unwrap()).unwrap().control_percent, 0);
        args.drain(8..10);
        assert_eq!(Options::parse(&parser.parse(&args).unwrap()).unwrap().control_percent, 5);
    }

    #[test]
    fn difftest_reports_the_required_options_when_default_assets_are_missing() {
        let matches = parser()
            .parse([
                "--fuzz-mode",
                "campaign",
                "--fuzz-scenario",
                "example",
                "--fuzz-output",
                "unused",
                "--fuzz-corpus",
                "unused.jsonl",
                "--fuzz-control-percent",
                "0",
                "--executor",
                "difftest",
            ])
            .unwrap();
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/missing-assets/isla");
        // 夹具中的仓库根隔离于真实部署目录。仅创建标记，不创建默认资产。
        std::fs::create_dir_all(manifest.parent().unwrap().join("difftest-xiangshan")).unwrap();
        let err = Options::parse_with_workspace(&matches, &manifest, None).unwrap_err();
        assert_eq!(
            err.split_once('（').unwrap().0,
            "缺少差分执行默认资产，请显式传递 --difftest-files、--difftest-profile、--difftest-lock、--difftest-observer"
        );
    }

    #[test]
    fn cache_fuzz_only_cache_can_omit_corpus() {
        let parser = parser();
        let args = [
            "--fuzz-mode",
            "campaign",
            "--fuzz-scenario",
            "example",
            "--fuzz-output",
            "unused",
            "--fuzz-control-percent",
            "0",
        ];
        let without = parser.parse(args).unwrap();
        assert!(Options::parse(&without).is_err());
        let mut args = args.to_vec();
        args.extend(["--path-cache-read", "cache"]);
        let options = Options::parse(&parser.parse(&args).unwrap()).unwrap();
        assert_eq!(options.budget, None);
        let mut finite_args = args;
        finite_args.extend(["--fuzz-budget", "20"]);
        let options = Options::parse(&parser.parse(&finite_args).unwrap()).unwrap();
        assert_eq!(options.budget, Some(20));
        *finite_args.last_mut().unwrap() = "0";
        assert!(Options::parse(&parser.parse(&finite_args).unwrap()).is_err());
    }

    #[test]
    fn fuzz_class_limit_缺省保留全量枚举且零被拒绝() {
        let args = [
            "--fuzz-mode",
            "campaign",
            "--fuzz-scenario",
            "example",
            "--fuzz-output",
            "unused",
            "--fuzz-control-percent",
            "0",
            "--path-cache-read",
            "cache",
        ];
        let parser = parser();
        assert_eq!(Options::parse(&parser.parse(args).unwrap()).unwrap().class_limit, None);
        let mut limited = args.to_vec();
        limited.extend(["--fuzz-class-limit", "3"]);
        assert_eq!(Options::parse(&parser.parse(&limited).unwrap()).unwrap().class_limit, Some(3));
        *limited.last_mut().unwrap() = "0";
        assert_eq!(Options::parse(&parser.parse(&limited).unwrap()).unwrap_err(), "--fuzz-class-limit 必须大于零");
    }
}
