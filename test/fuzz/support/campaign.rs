//! 真实生产 campaign 执行夹具：仅通过 `isla::isarch::fuzz` 公共入口驱动，
//! 用纯 Rust 确定性 `MockPlatformRunner` 替换昂贵的外部 Verilator 硬件仿真器。
use isla::isarch::{
    fuzz::{
        self,
        platform::{
            observation::{ObservedSideOutcome, RunStatus},
            runners::{BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase},
            DifftestObservation, Platform, PlatformConfig, SideObservation,
        },
        FeedbackMode, FeedbackSelection, KnownBugPolicy, Mode, Options, PathJumpMode, PriorTableMode, Selection,
        Session, TargetScope,
    },
    isa::{riscv::Riscv64Isa, CaseGenerationError, GeneratedCase},
    path_cache,
    resident::ResidentPath,
    target::RV64,
};
use isla_lib::{
    bitvector::b64::B64,
    executor::{samples::Sample, ExecutionOptions},
    ir::SharedState,
};
use std::{
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc, Mutex,
    },
};

static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(0);
static CAMPAIGN_LOCK: Mutex<()> = Mutex::new(());

/// RAII 临时目录守卫，退出或 panic 时自动清理。
pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(prefix: &str) -> Self {
        let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let path = std::env::temp_dir().join(format!("isla-fuzz-ext-{prefix}-{}-{id}-{nonce}", std::process::id()));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    pub fn child(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

pub type ExecuteFn = Arc<dyn Fn(&Sample, &GeneratedCase, &ExecutionRequest<'_>) -> ExecutionResult + Send + Sync>;

/// 纯 Rust 确定性平台执行器：零外部仿真进程，直接产出可控的 `DifftestObservation` 与覆盖/性能反馈，
/// 仍完整走通 `Platform::run_case` -> `MismatchRules::apply` -> `ThreeWayOracle` -> `CampaignOutput` 生产链路。
pub struct MockPlatformRunner {
    exec: ExecuteFn,
    supported: Vec<&'static str>,
}

impl MockPlatformRunner {
    pub fn new(
        exec: impl Fn(&Sample, &GeneratedCase, &ExecutionRequest<'_>) -> ExecutionResult + Send + Sync + 'static,
    ) -> Self {
        Self { exec: Arc::new(exec), supported: vec!["verilator_cov", "dut_native_perf"] }
    }
}

impl PlatformRunner for MockPlatformRunner {
    fn supported_feedback(&self) -> Vec<&'static str> {
        self.supported.clone()
    }

    fn emit_case(&self, _case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        Ok(PreparedCase {
            assembly: ".text\n.globl _start\n_start: nop\n".into(),
            linker: "ENTRY(_start)\nSECTIONS { .text 0x80000000 : { *(.text) } }\n".into(),
            linker_name: "test.ld",
            gcc_flags: &[],
        })
    }

    fn verify_elf(&self, _artifact: &BuiltArtifact, _case: &GeneratedCase) -> Result<(), String> {
        Ok(())
    }

    fn execute(
        &self,
        sample: &Sample,
        case: &GeneratedCase,
        _artifact: &BuiltArtifact,
        _directory: &Path,
        request: ExecutionRequest<'_>,
    ) -> ExecutionResult {
        (self.exec)(sample, case, &request)
    }
}

pub fn build_mock_platform(configure: impl FnOnce(&mut PlatformConfig), runner: MockPlatformRunner) -> Arc<Platform> {
    let config_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
    let mut config = PlatformConfig::load(&config_path, None).unwrap().unwrap();
    config.rules = Default::default();
    configure(&mut config);
    let config = Arc::new(config);
    let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let isa = Arc::new(Riscv64Isa::with_replay(replay));
    Arc::new(Platform::new(config, isa, Arc::new(runner)).unwrap())
}

/// 构造完全一致的 `Completed` 观测（用于无分歧的正常样本）。
pub fn agreeing_observation(sample: &Sample, case: &GeneratedCase) -> DifftestObservation {
    let side = |name: &str| {
        let outcome = match &case.expected {
            isla::isarch::isa::ExpectedOutcome::Retired { .. } => ObservedSideOutcome::Retired,
            isla::isarch::isa::ExpectedOutcome::SyncTrap { cause, tval, .. } => {
                ObservedSideOutcome::SyncTrap { cause: *cause, tval: *tval, trap_priv: None, source_priv: None }
            }
            _ => ObservedSideOutcome::Retired,
        };
        SideObservation::new(name, outcome)
    };
    DifftestObservation::from_sides(
        sample.sample_id,
        "agree".into(),
        Some(&case.expected),
        side("DUT"),
        side("REF"),
        RunStatus::Completed,
    )
}

/// 构造带完整标准证据字段的分歧观测（仅填充 DUT/REF 原始观测，绝不预设 mismatch.category/filtered/policy）。
pub fn disagreeing_observation(
    sample: &Sample,
    case: &GeneratedCase,
    dut: SideObservation,
    reference: SideObservation,
) -> DifftestObservation {
    let mut obs = DifftestObservation::from_sides(
        sample.sample_id,
        "dut!=ref".into(),
        Some(&case.expected),
        dut,
        reference,
        RunStatus::Completed,
    );
    obs.evidence.extend(
        serde_json::json!({
            "phase": "execute",
            "reason": "cause",
            "log": "",
            "elf_sha256": "mock-elf",
            "log_complete": true
        })
        .as_object()
        .unwrap()
        .clone(),
    );
    obs
}

pub fn default_campaign_options(output: PathBuf, corpus: Option<PathBuf>, difftest: Option<Selection>) -> Options {
    Options {
        mode: Mode::Campaign,
        scenario: "ext-behavioral".into(),
        corpus,
        inputs: None,
        mutations: None,
        output,
        random_seed: 42,
        budget: Some(12),
        fuzz_producers: Some(1),
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: TargetScope::default(),
        control_percent: 0,
        certify_all: false,
        #[cfg(feature = "fuzz-ablation")]
        ablation: Default::default(),
        #[cfg(feature = "fuzz-drvfuzz")]
        drvfuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-divefuzz")]
        divefuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-mab")]
        mab_mode: Default::default(),
        #[cfg(feature = "fuzz-simfuzz")]
        simfuzz_mode: Default::default(),
        path_jump_mode: PathJumpMode::Off,
        prior_table_mode: PriorTableMode::Off,
        shadow_prob: Some(0),
        mut_smt_timeout_secs: Some(5),
        feedback: FeedbackSelection::None,
        feedback_mode: FeedbackMode::Scalar,
        max_rounds: None,
        stop_on_bugs: None,
        stall_samples: None,
        stall_seconds: None,
        time_limit_seconds: None,
        known_bug_policy: KnownBugPolicy::Filter,
        dag_cov_enabled: false,
        dag_cov_interval_secs: 120,
        dag_cov_output: None,
        dag_cov_protected_paths: Vec::new(),
        difftest,
    }
}

pub fn run_real_campaign(
    options: &Options,
    paths: Vec<ResidentPath<B64>>,
    shared: &SharedState<B64>,
    threads: usize,
) -> Result<(), String> {
    let _guard = CAMPAIGN_LOCK.lock().unwrap_or_else(|poison| poison.into_inner());
    let session = Session::new(options)?;
    let cache_opts = path_cache::Options::default();
    let cache = path_cache::Run::new(&cache_opts, "ext-behavioral", &options.output);
    let exec_opts = ExecutionOptions::default();
    let regs = isla_lib::register::RegisterBindings::new();
    let lets = isla_lib::ir::Bindings::default();
    fuzz::run(&session, paths, shared, &regs, &lets, &RV64::default(), threads, 0.0, cache, &exec_opts, None)
}
