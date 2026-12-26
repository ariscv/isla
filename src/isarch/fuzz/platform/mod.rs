//! 指令集与平台执行器通过统一配置组合。
mod config;
pub mod observation;
mod rules;
pub mod runners;

pub use config::{CliOverrides, PlatformConfig};
pub use observation::{DifftestObservation, MismatchVerdict, SideObservation, SideStatus};
pub use rules::MismatchPredicate;
use rules::MismatchRules;
pub use runners::{PlatformRunner, RegisteredRunner};

use self::runners::{build_elf, BuildTools, BuiltArtifact, ExecutionRequest, ExecutionResult};
use super::{difftest::cancelled_requested, io, testcase::Generated, FeedbackSelection};
use crate::isarch::isa::{
    riscv::{Riscv32Isa, Riscv64Isa},
    CaseGenerationError, Isa,
};
use isla_lib::executor::samples::Sample;
use observation::RunStatus;
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    },
    time::Duration,
};

pub struct BuiltTestcase {
    pub index: usize,
    pub sample: Sample,
    pub generated: Generated,
    pub artifact: BuiltArtifact,
    pub directory: PathBuf,
    pub build_elapsed: Duration,
}

type IsaFactory = fn(&PlatformConfig, &CliOverrides) -> Result<Arc<dyn Isa>, String>;

#[derive(Default)]
pub struct IsaRegistry(BTreeMap<&'static str, IsaFactory>);

impl IsaRegistry {
    pub fn register_fn(&mut self, name: &'static str, build: IsaFactory) {
        assert!(self.0.insert(name, build).is_none(), "ISA 重复注册：{name}");
    }

    fn with_builtins() -> Self {
        let mut registry = Self::default();
        registry.register_fn("riscv32", |config, _| {
            let replay = Riscv32Isa::replay_config(&config.architecture, &config.harness)?;
            Ok(Arc::new(Riscv32Isa::with_replay(replay)))
        });
        registry.register_fn("riscv64", |config, _| {
            let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness)?;
            Ok(Arc::new(Riscv64Isa::with_replay(replay)))
        });
        registry
    }
}

type RunnerFactory = fn(Arc<PlatformConfig>, &CliOverrides) -> Result<Arc<dyn PlatformRunner>, String>;

#[derive(Default)]
pub struct RunnerRegistry(BTreeMap<&'static str, RunnerFactory>);

impl RunnerRegistry {
    pub fn register<T: RegisteredRunner>(&mut self) {
        self.register_fn(T::KEY, |config, overrides| Ok(Arc::new(T::from_config(config, overrides)?)));
    }

    pub fn register_fn(&mut self, name: &'static str, build: RunnerFactory) {
        assert!(self.0.insert(name, build).is_none(), "平台执行器重复注册：{name}");
    }

    fn with_builtins() -> Self {
        let mut registry = Self::default();
        registry.register::<runners::xiangshan::XiangShanRunner>();
        registry.register::<runners::ara::AraRunner>();
        registry.register::<runners::vexiiriscv_testbench_server::VexiiRiscvTestBenchServerRunner>();
        // 兼容历史配置 `runner = "testbench_server"`，复用同一实现且零重复逻辑。
        registry.register_fn(runners::testbench_server::LEGACY_KEY, |config, overrides| {
            Ok(Arc::new(runners::vexiiriscv_testbench_server::VexiiRiscvTestBenchServerRunner::from_config(
                config, overrides,
            )?))
        });
        registry.register::<runners::vexiiriscv::VexiiRiscvRunner>();
        registry.register::<runners::chipyard::ChipyardRunner>();
        registry.register::<runners::cva6::Cva6Runner>();
        registry.register::<runners::ibex::IbexRunner>();
        registry.register::<runners::vexriscv::VexRiscvRunner>();
        registry
    }
}

pub struct Platform {
    config: Arc<PlatformConfig>,
    isa: Arc<dyn Isa>,
    runner: Arc<dyn PlatformRunner>,
    tools: BuildTools,
    dut_name: String,
    ref_name: String,
    rule_ids: Vec<String>,
    rules: MismatchRules,
    manifest: Value,
    is_local_host: bool,
}

impl std::fmt::Debug for Platform {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Platform").field("config", &self.config).finish_non_exhaustive()
    }
}

impl Platform {
    pub fn new(
        config: Arc<PlatformConfig>,
        isa: Arc<dyn Isa>,
        runner: Arc<dyn PlatformRunner>,
    ) -> Result<Self, String> {
        let tools = BuildTools::Separate(config.toolchain(None)?);
        let manifest = config.manifest();
        Ok(Self::configured(config, isa, runner, tools, manifest, true))
    }

    fn configured(
        config: Arc<PlatformConfig>,
        isa: Arc<dyn Isa>,
        runner: Arc<dyn PlatformRunner>,
        tools: BuildTools,
        manifest: Value,
        is_local_host: bool,
    ) -> Self {
        let rules = MismatchRules::new(&config.rules, runner.mismatch_predicates());
        let rule_ids =
            config.rules.known_bugs.iter().filter_map(|rule| rule["rule_id"].as_str().map(str::to_owned)).collect();
        Self {
            isa,
            runner,
            tools,
            rule_ids,
            rules,
            dut_name: config.dut.name.clone(),
            ref_name: config.reference.name.clone(),
            config,
            manifest,
            is_local_host,
        }
    }

    pub fn from_config(config: PlatformConfig, overrides: &CliOverrides) -> Result<Self, String> {
        Self::assemble(config, overrides, &IsaRegistry::with_builtins(), &RunnerRegistry::with_builtins())
    }

    fn assemble(
        config: PlatformConfig,
        overrides: &CliOverrides,
        isas: &IsaRegistry,
        runners: &RunnerRegistry,
    ) -> Result<Self, String> {
        let config = Arc::new(config.with_overrides(overrides)?);
        let isa = isas.0.get(config.isa.as_str()).ok_or_else(|| format!("未注册 ISA：{}", config.isa))?(
            &config, overrides,
        )?;
        let runner =
            runners.0.get(config.runner.as_str()).ok_or_else(|| format!("未注册平台执行器：{}", config.runner))?(
                Arc::clone(&config),
                overrides,
            )?;
        let tools = match &overrides.compiler {
            Some(compiler) => BuildTools::Gcc(compiler.clone()),
            None => BuildTools::Separate(config.toolchain(overrides.toolchain.as_deref())?),
        };
        let mut manifest = config.manifest();
        manifest["overrides"] = json!({
            "compiler": overrides.compiler,
            "toolchain": overrides.toolchain,
            "entry_mode": overrides.runner_entry_mode,
            "observer": overrides.runner_observer,
            "host": overrides.host,
            "max_cycles": overrides.max_cycles,
            "timeout": overrides.timeout,
            "known_bug_policy": overrides.known_bug_policy,
        });
        let is_local_host = matches!(overrides.host, None | Some(super::options::EmuHost::Local));
        Ok(Self::configured(config, isa, runner, tools, manifest, is_local_host))
    }

    pub fn config(&self) -> &PlatformConfig {
        &self.config
    }

    pub fn isa(&self) -> &dyn Isa {
        self.isa.as_ref()
    }

    pub(super) fn rule_ids(&self) -> &[String] {
        &self.rule_ids
    }

    pub(super) fn manifest(&self) -> &Value {
        &self.manifest
    }

    pub(super) fn is_local_host(&self) -> bool {
        self.is_local_host
    }

    pub(super) fn supported_feedback(&self) -> Vec<&'static str> {
        self.runner.supported_feedback()
    }

    fn make_failure(
        &self,
        index: usize,
        sample_id: u64,
        bucket: &str,
        phase: &str,
        reason: String,
        status: RunStatus,
        expected: Option<&crate::isarch::isa::ExpectedOutcome>,
    ) -> ExecutionResult {
        let mut observation = DifftestObservation::from_sides(
            sample_id,
            bucket.into(),
            expected,
            SideObservation::unobserved(&self.dut_name, phase, &reason),
            SideObservation::unobserved(&self.ref_name, phase, &reason),
            status,
        );
        observation.evidence.extend([
            ("phase".into(), json!(phase)),
            ("reason".into(), json!(reason)),
            ("elf_sha256".into(), Value::Null),
        ]);
        ExecutionResult::new(index, observation)
    }

    /// Build 阶段：生成汇编、链接 ELF 并校验；不可回放/取消/构建失败直接早退返回 `Err(ExecutionResult)`，不占 Simulate 槽。
    pub fn build_testcase(
        &self,
        output: &Path,
        index: usize,
        sample: Sample,
        stop: &AtomicBool,
    ) -> Result<BuiltTestcase, ExecutionResult> {
        let started = std::time::Instant::now();
        std::fs::create_dir_all(output).unwrap();
        let directory = output.join(format!("input-{index:06}"));
        std::fs::create_dir(&directory).expect("差分输入目录必须全新，禁止覆盖既有证据");
        let directory = directory.canonicalize().unwrap();
        let cancelled = || stop.load(Ordering::SeqCst) || cancelled_requested();
        let fail = |bucket: &str, phase: &str, reason: String, status, expected| {
            let mut result = self.make_failure(index, sample.sample_id, bucket, phase, reason, status, expected);
            result.execution_time = started.elapsed();
            io::write_json(&directory.join("result.json"), &result.observation);
            Err(result)
        };
        if cancelled() {
            return fail("cancelled", "worker", "批次已取消".into(), RunStatus::Cancelled, None);
        }
        if sample.shadow.as_ref().is_some_and(|s| {
            s.is_chained()
                && (!cfg!(feature = "fuzz-shadow")
                    || !s.chain_is_certified()
                    || !s.prelude.is_empty()
                    || super::campaign::is_hardware_only_sample(&sample))
        }) {
            let reason = "链式序列缺少当前模型认证或有效安装状态".to_owned();
            return fail("unreplayable", "generate", reason.clone(), RunStatus::Unreplayable(reason), None);
        }
        let case = match self.isa.generate_case(&sample) {
            Ok(case) => case,
            Err(error) => {
                let bucket = if matches!(error, CaseGenerationError::OutsideCommonRam(_)) {
                    "outside-common-ram"
                } else {
                    "unreplayable"
                };
                let reason = error.to_string();
                let expected = self.isa.expected_outcome(&sample).ok();
                return fail(bucket, "generate", reason.clone(), RunStatus::Unreplayable(reason), expected.as_ref());
            }
        };
        let prepared = match self.runner.emit_case(&case) {
            Ok(prepared) => prepared,
            Err(error) => {
                let reason = error.to_string();
                return fail(
                    "unreplayable",
                    "emit",
                    reason.clone(),
                    RunStatus::Unreplayable(reason),
                    Some(&case.expected),
                );
            }
        };
        let generated = Generated { case, prepared };
        let artifact = match build_elf(&generated.prepared, &self.tools, &directory, Some(stop)) {
            Ok(artifact) => artifact,
            Err(reason) if cancelled() => {
                return fail(
                    "cancelled",
                    "build",
                    format!("ELF 构建已取消：{reason}"),
                    RunStatus::Cancelled,
                    Some(&generated.expected),
                );
            }
            Err(reason) => {
                return fail(
                    "worker-error",
                    "worker",
                    reason.clone(),
                    RunStatus::InfraError(reason),
                    Some(&generated.expected),
                );
            }
        };
        if cancelled() {
            return fail(
                "cancelled",
                "build",
                "ELF 构建已取消".into(),
                RunStatus::Cancelled,
                Some(&generated.expected),
            );
        }
        if let Err(reason) = self.runner.verify_elf(&artifact, &generated.case) {
            return fail(
                "worker-error",
                "worker",
                reason.clone(),
                RunStatus::InfraError(reason),
                Some(&generated.expected),
            );
        }
        Ok(BuiltTestcase { index, sample, generated, artifact, directory, build_elapsed: started.elapsed() })
    }

    /// Simulate 阶段：在已校验的 `BuiltTestcase` 上运行 DUT + Ref 仿真并预解析覆盖率。
    pub fn simulate_testcase(
        &self,
        built: BuiltTestcase,
        stop: &AtomicBool,
        feedback: &FeedbackSelection,
    ) -> ExecutionResult {
        let started = std::time::Instant::now();
        let cancelled = stop.load(Ordering::SeqCst) || cancelled_requested();
        let mut result = if cancelled {
            self.make_failure(
                built.index,
                built.sample.sample_id,
                "cancelled",
                "worker",
                "批次已取消".into(),
                RunStatus::Cancelled,
                Some(&built.generated.expected),
            )
        } else {
            let mut result = self.runner.execute(
                &built.sample,
                &built.generated.case,
                &built.artifact,
                &built.directory,
                ExecutionRequest { submit_index: built.index, stop, feedback },
            );
            if result.entry_mode.is_none() {
                result.entry_mode = self.runner.entry_mode_label(&built.generated.case).map(str::to_owned);
            }
            self.rules.apply(&built.generated.case, &mut result.observation);
            result
        };
        io::write_json(&built.directory.join("result.json"), &result.observation);
        result.execution_time = built.build_elapsed + started.elapsed();
        result
    }

    pub fn run_case(
        &self,
        output: &Path,
        index: usize,
        sample: &Sample,
        stop: &AtomicBool,
        feedback: &FeedbackSelection,
    ) -> ExecutionResult {
        match self.build_testcase(output, index, sample.clone(), stop) {
            Ok(built) => self.simulate_testcase(built, stop, feedback),
            Err(early) => early,
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod chipyard_tests;
