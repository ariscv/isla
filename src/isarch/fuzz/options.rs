//! 公共命令选项与模式约束。
use std::path::PathBuf;

pub fn add_testcase_cli(opts: &mut getopts::Options) {
    opts.optopt("", "fuzz-mode", "fuzz 模式（含 emit-testcase）", "<mode>");
    opts.optopt("", "fuzz-corpus", "corpus JSONL（samples v1）", "<samples.jsonl>");
    opts.optopt("", "fuzz-inputs", "fuzz 输入文件（emit-testcase 使用 runtime JSON）", "<path>");
    opts.optopt("", "fuzz-output", "新建 fuzz 输出目录", "<directory>");
    opts.optopt("", "fuzz-testcase-dir", "run-testcase 读取的测试用例导出目录", "<directory>");
    opts.optflag("", "fuzz-testcase-baseline", "run-testcase 额外使用 runtime 中的 unpatched emu");
}

pub(super) struct TestcaseRunOptions {
    pub cases: PathBuf,
    pub runtime: PathBuf,
    pub output: PathBuf,
    pub baseline: bool,
}

impl TestcaseRunOptions {
    pub fn parse(matches: &getopts::Matches) -> Result<Option<Self>, String> {
        if matches.opt_str("fuzz-mode").as_deref() != Some("run-testcase") {
            if matches.opt_present("fuzz-testcase-dir") || matches.opt_present("fuzz-testcase-baseline") {
                return Err("--fuzz-testcase-dir 和 --fuzz-testcase-baseline 仅用于 run-testcase".into());
            }
            return Ok(None);
        }
        if matches.free != ["fuzz"] || matches.opt_present("fuzz-corpus") {
            return Err("run-testcase 需要 fuzz 子命令，输入来自 --fuzz-testcase-dir".into());
        }
        let required =
            |name| matches.opt_str(name).map(PathBuf::from).ok_or_else(|| format!("run-testcase 需要 --{name}"));
        Ok(Some(Self {
            cases: required("fuzz-testcase-dir")?,
            runtime: required("fuzz-inputs")?,
            output: required("fuzz-output")?,
            baseline: matches.opt_present("fuzz-testcase-baseline"),
        }))
    }
}

pub(super) struct TestcaseExportOptions {
    pub corpus: PathBuf,
    pub runtime: PathBuf,
    pub output: PathBuf,
}

impl TestcaseExportOptions {
    pub fn parse(matches: &getopts::Matches) -> Result<Option<Self>, String> {
        if matches.opt_str("fuzz-mode").as_deref() != Some("emit-testcase") {
            return Ok(None);
        }
        if matches.free != ["fuzz"] {
            return Err("emit-testcase 需要 fuzz 子命令，且不接受位置参数".into());
        }
        let required =
            |name| matches.opt_str(name).map(PathBuf::from).ok_or_else(|| format!("emit-testcase 需要 --{name}"));
        Ok(Some(Self {
            corpus: required("fuzz-corpus")?,
            runtime: required("fuzz-inputs")?,
            output: required("fuzz-output")?,
        }))
    }
}

#[derive(Clone, Debug)]
pub enum Mode {
    JudgeOnly,
    ReplayLog,
    Campaign,
    ExportCorpus,
    Ablation,
    MutationProbe,
    ReproducibilityProbe,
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
    pub mutation_config: super::MutationConfig,
    pub batch_size: usize,
    pub budget: Option<usize>,
    pub control_percent: usize,
    pub certify_all: bool,
    pub avoid_known_ppn_overflow: bool,
    pub feedback: bool,
    pub difftest: Option<super::difftest::Config>,
}
impl Options {
    pub fn parse(matches: &getopts::Matches) -> Result<Self, String> {
        let mode = match matches.opt_str("fuzz-mode").as_deref() {
            Some("judge-only") => Mode::JudgeOnly,
            Some("replay-log") => Mode::ReplayLog,
            Some("campaign") => Mode::Campaign,
            Some("export-corpus") => Mode::ExportCorpus,
            Some("ablation") => Mode::Ablation,
            Some("mutation-probe") => Mode::MutationProbe,
            Some("reproducibility-probe") => Mode::ReproducibilityProbe,
            _ => return Err("--fuzz-mode 必须是 judge-only、replay-log 或 campaign".into()),
        };
        let required = |name: &str| matches.opt_str(name).ok_or_else(|| format!("fuzz 需要 --{name}"));
        let options = Self {
            mode,
            scenario: required("fuzz-scenario")?,
            corpus: matches.opt_str("fuzz-corpus").map(Into::into),
            inputs: matches.opt_str("fuzz-inputs").map(Into::into),
            mutations: matches.opt_str("fuzz-mutations").map(Into::into),
            output: required("fuzz-output")?.into(),
            mutation_config: matches
                .opt_str("fuzz-mutation-config")
                .map(|path| {
                    let text = std::fs::read_to_string(&path).map_err(|e| format!("读取变异配置 {path} 失败：{e}"))?;
                    super::MutationConfig::parse(&text)
                })
                .transpose()?
                .unwrap_or_default(),
            random_seed: matches
                .opt_str("fuzz-seed")
                .unwrap_or_else(|| "0".into())
                .parse()
                .map_err(|e| format!("随机数初值无效：{e}"))?,
            batch_size: matches
                .opt_str("fuzz-batch-size")
                .unwrap_or_else(|| "256".into())
                .parse()
                .map_err(|e| format!("批量大小无效：{e}"))?,
            budget: matches
                .opt_str("fuzz-budget")
                .map(|value| value.parse::<usize>())
                .transpose()
                .map_err(|e| format!("预算无效：{e}"))?,
            control_percent: matches
                .opt_str("fuzz-control-percent")
                .unwrap_or_else(|| "5".into())
                .parse()
                .map_err(|e| format!("对照比例无效：{e}"))?,
            certify_all: matches.opt_present("fuzz-certify-all"),
            avoid_known_ppn_overflow: if matches.opt_present("fuzz-avoid-known-ppn-overflow") {
                return Err("选项 --fuzz-avoid-known-ppn-overflow 已被废弃与严厉禁止：SMT 求解必须保持无偏，不为单个硬件 bug 定制求解偏好".into());
            } else {
                false
            },
            feedback: match matches.opt_str("fuzz-feedback").as_deref() {
                None | Some("coverage") => true,
                Some("none") => false,
                Some(_) => return Err("--fuzz-feedback 必须为 coverage 或 none".into()),
            },
            difftest: match matches.opt_str("executor").as_deref() {
                None | Some("model") => None,
                Some("difftest") => {
                    let base = std::env::var("DIFFTEST_XIANGSHAN_DIR")
                        .map(PathBuf::from)
                        .unwrap_or_else(|_| {
                            PathBuf::from(
                                "/data1/baiyifan/workplace/isla-runner/.worktree/replay-p0/difftest-xiangshan",
                            )
                        })
                        .parent()
                        .unwrap()
                        .join("output/ecfg4b");
                    let path = |name: &str, default: PathBuf| -> Result<PathBuf, String> {
                        let path = matches.opt_str(name).map(PathBuf::from).unwrap_or(default);
                        std::fs::canonicalize(&path).map_err(|error| format!("--{name}: {error}（{}）", path.display()))
                    };
                    let workers = matches
                        .opt_str("difftest-workers")
                        .unwrap_or_else(|| "8".into())
                        .parse::<usize>()
                        .map_err(|e| e.to_string())?;
                    let timeout = matches
                        .opt_str("difftest-timeout")
                        .unwrap_or_else(|| "120".into())
                        .parse::<u64>()
                        .map_err(|e| e.to_string())?;
                    if !(1..=12).contains(&workers) || !(1..=600).contains(&timeout) {
                        return Err("emu 并发数必须为 1..12，单例超时为 1..600 秒".into());
                    }
                    Some(super::difftest::Config {
                        worker: path(
                            "difftest-worker",
                            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tools/fuzz/paging_worker.py"),
                        )?,
                        profile: path("difftest-profile", base.join("profile.json"))?,
                        lock: path("difftest-lock", base.join("profile.lock.json"))?,
                        files: path("difftest-files", base.join("files.json"))?,
                        observer: path("difftest-observer", base.join("nemu_native_observer.so"))?,
                        output: PathBuf::from(required("fuzz-output")?).join("difftest"),
                        workers,
                        timeout,
                    })
                }
                Some(_) => return Err("--executor 必须为 model 或 difftest".into()),
            },
        };
        if options.corpus.is_none() && !matches.opt_present("path-cache-read") {
            return Err("没有 --fuzz-corpus 时需要 --path-cache-read 生成初始 corpus".into());
        }
        if options.difftest.is_some() && !matches!(options.mode, Mode::Campaign) {
            return Err("--executor difftest 仅用于 campaign".into());
        }
        if options.scenario.is_empty() || options.batch_size == 0 {
            return Err("场景 id 不得为空，批量大小必须大于零".into());
        }
        if options.budget == Some(0) || options.control_percent > 100 {
            return Err("预算必须大于零，对照百分比必须在 0 到 100 之间".into());
        }
        if matches!(options.mode, Mode::Campaign) && options.control_percent > 0 && options.mutations.is_none() {
            return Err(
                "campaign 的对照使用 replay-log 记录池，需要 --fuzz-mutations；纯路径引导可设 --fuzz-control-percent 0"
                    .into(),
            );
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
    fn cache_fuzz_only_cache_can_omit_corpus() {
        let mut parser = getopts::Options::new();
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
            "fuzz-batch-size",
            "fuzz-budget",
            "fuzz-feedback",
            "fuzz-mutation-config",
            "executor",
        ] {
            parser.optopt("", name, "", "VALUE");
        }
        for name in [
            "fuzz-certify-all",
            "fuzz-avoid-known-ppn-overflow",
            "check-samples",
            "check-samples-judge",
            "judge-resident",
            "judge-resident-out",
            "judge-resident-fast",
            "judge-resident-batch-size",
        ] {
            parser.optflag("", name, "");
        }
        let args = [
            "--fuzz-mode",
            "campaign",
            "--fuzz-scenario",
            "example",
            "--fuzz-output",
            "/tmp/unused",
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
}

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
