//! 指令集与平台执行器通过统一配置组合。
mod config;
pub mod observation;
pub mod runners;

pub use config::{CliOverrides, PlatformConfig};
pub use observation::{DifftestObservation, MismatchVerdict, SideObservation, SideStatus};
pub(super) use runners::xiangshan::legacy;
pub use runners::{PlatformRunner, RegisteredRunner};

use self::runners::{build_elf, BuildTools, ExecutionRequest, ExecutionResult};
use super::{difftest::cancelled_requested, io, FeedbackSelection};
use crate::isarch::isa::{riscv::Riscv64Isa, Isa, LowerError};
use isla_lib::executor::samples::Sample;
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    path::Path,
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    },
};

type IsaFactory = fn(&PlatformConfig, &CliOverrides) -> Result<Arc<dyn Isa>, String>;

#[derive(Default)]
pub struct IsaRegistry(BTreeMap<&'static str, IsaFactory>);

impl IsaRegistry {
    pub fn register_fn(&mut self, name: &'static str, build: IsaFactory) {
        assert!(self.0.insert(name, build).is_none(), "ISA 重复注册：{name}");
    }

    fn with_builtins() -> Self {
        let mut registry = Self::default();
        registry.register_fn("riscv64", |config, overrides| {
            let (replay, mode) = Riscv64Isa::replay_config(&config.architecture, &config.harness)?;
            Ok(Arc::new(Riscv64Isa::with_replay(replay, overrides.entry_mode.unwrap_or(mode))))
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
        registry
    }
}

pub struct Platform {
    config: Option<Arc<PlatformConfig>>,
    isa: Arc<dyn Isa>,
    runner: Arc<dyn PlatformRunner>,
    tools: BuildTools,
    dut_name: String,
    ref_name: String,
    rule_ids: Vec<String>,
    manifest: Option<Value>,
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
        Ok(Self::configured(config, isa, runner, tools, manifest))
    }

    fn configured(
        config: Arc<PlatformConfig>,
        isa: Arc<dyn Isa>,
        runner: Arc<dyn PlatformRunner>,
        tools: BuildTools,
        manifest: Value,
    ) -> Self {
        let rule_ids =
            config.rules.known_bugs.iter().filter_map(|rule| rule["rule_id"].as_str().map(str::to_owned)).collect();
        Self {
            isa,
            runner,
            tools,
            rule_ids,
            dut_name: config.dut.name.clone(),
            ref_name: config.reference.name.clone(),
            config: Some(config),
            manifest: Some(manifest),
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
            "entry_mode": overrides.entry_mode,
            "max_cycles": overrides.max_cycles,
            "timeout": overrides.timeout,
            "known_bug_policy": overrides.known_bug_policy,
        });
        Ok(Self::configured(config, isa, runner, tools, manifest))
    }

    pub fn config(&self) -> &PlatformConfig {
        self.config.as_deref().expect("统一平台必须带有 TOML 配置")
    }

    pub fn isa(&self) -> &dyn Isa {
        self.isa.as_ref()
    }

    pub(super) fn rule_ids(&self) -> &[String] {
        &self.rule_ids
    }

    pub(super) fn manifest(&self) -> &Value {
        self.manifest.as_ref().expect("统一平台必须带有运行快照")
    }

    pub(super) fn supported_feedback(&self) -> Vec<&'static str> {
        self.runner.supported_feedback()
    }

    pub fn run_case(
        &self,
        output: &Path,
        index: usize,
        sample: &Sample,
        stop: &AtomicBool,
        feedback: &FeedbackSelection,
    ) -> ExecutionResult {
        std::fs::create_dir_all(output).unwrap();
        let directory = output.join(format!("input-{index:06}"));
        std::fs::create_dir(&directory).expect("差分输入目录必须全新，禁止覆盖既有证据");
        let directory = directory.canonicalize().unwrap();
        let failure = |bucket: &str, reason: String| {
            let mut observation = DifftestObservation::from_sides(
                sample.sample_id,
                bucket.into(),
                None,
                SideObservation { name: self.dut_name.clone(), cause: None },
                SideObservation { name: self.ref_name.clone(), cause: None },
                SideStatus::Unobserved,
                MismatchVerdict::default(),
            );
            observation.evidence.extend([
                ("phase".into(), json!("worker")),
                ("reason".into(), json!(reason)),
                ("elf_sha256".into(), Value::Null),
            ]);
            ExecutionResult::new(index, observation)
        };
        let cancelled = || stop.load(Ordering::SeqCst) || cancelled_requested();
        let result = if cancelled() {
            failure("cancelled", "批次已取消".into())
        } else {
            match self.isa.lower(sample) {
                Err(error @ LowerError::OutsideCommonRam(_)) => failure("outside-common-ram", error.to_string()),
                Err(error) => failure("worker-error", error.to_string()),
                Ok(case) => {
                    let run = || {
                        let prepared = self.runner.emit_case(&case)?;
                        let artifact = build_elf(&prepared, &self.tools, &directory, Some(stop))?;
                        if cancelled() {
                            return Err("cancelled".into());
                        }
                        self.runner.verify_elf(&artifact)?;
                        Ok(self.runner.execute(
                            sample,
                            &case,
                            &artifact,
                            &directory,
                            ExecutionRequest { submit_index: index, stop, feedback },
                        ))
                    };
                    match run() {
                        Ok(result) => result,
                        Err(reason) if reason == "cancelled" => failure("cancelled", "ELF 构建已取消".into()),
                        Err(reason) => failure("worker-error", reason),
                    }
                }
            }
        };
        io::write_json(&directory.join("result.json"), &result.observation);
        result
    }
}

#[cfg(test)]
mod tests;
