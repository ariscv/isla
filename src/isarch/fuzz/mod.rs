//! 常驻 fuzz 骨架：一次探索、corpus 认证、确定性批次与 v1 输出。
pub mod backward;
mod balance;
mod campaign;
mod classifier;
mod corpus;
mod dag;
pub mod dag_coverage;
mod data_diversity;
mod difftest;
#[cfg(feature = "fuzz-divefuzz")]
pub(crate) mod divefuzz;
#[cfg(feature = "fuzz-drvfuzz")]
pub(crate) mod drvfuzz;
mod feedback;
mod generation;
#[cfg(feature = "fuzz-ablation")]
pub mod generic_mut;
mod io;
#[cfg(feature = "fuzz-mab")]
pub(crate) mod mab;
mod mutator;
mod options;
mod oracle;
mod path_jump;
pub mod platform;
#[cfg(feature = "fuzz-prelude")]
pub mod prelude;
mod prior;
mod replay;
pub mod replay_dag_cov;
mod replay_fp_eval;
mod report;
#[cfg(feature = "fuzz-shadow")]
mod shadow;
#[cfg(feature = "fuzz-simfuzz")]
pub(crate) mod simfuzz;
mod solver_cache;

/// 读取当前线程实际消耗的 CPU 时间（`CLOCK_THREAD_CPUTIME_ID`），避免多核争用未被调度时
/// 墙钟时间误触发降级或污染缓存恢复耗时。
pub(in crate::isarch::fuzz) fn thread_cpu_time() -> Option<std::time::Duration> {
    #[cfg(unix)]
    {
        let mut ts = libc::timespec { tv_sec: 0, tv_nsec: 0 };
        // SAFETY: `ts` 为栈上有效可写结构，`CLOCK_THREAD_CPUTIME_ID` 仅读取当前线程 CPU 时钟。
        let rc = unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut ts) };
        if rc == 0 && ts.tv_sec >= 0 && ts.tv_nsec >= 0 {
            return Some(std::time::Duration::new(ts.tv_sec as u64, ts.tv_nsec as u32));
        }
        None
    }
    #[cfg(not(unix))]
    {
        None
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlushSlots {
    pub fallthrough: bool,
    pub untaken_target: bool,
    pub is_sync_trap: bool,
}

#[cfg(not(feature = "fuzz-shadow"))]
mod shadow {
    use crate::isarch::resident::ResidentPath;
    use isla_lib::{
        bitvector::BV,
        executor::samples::{Sample, ShadowSpec},
        ir::SharedState,
        smt::ManagedContext,
    };
    use rand::RngCore;

    use super::FlushSlots;
    #[derive(Clone, Debug, Default, serde::Serialize)]
    pub struct ChainMetrics;
    impl ChainMetrics {
        pub fn merge(&mut self, _other: &Self) {}
    }
    #[derive(Clone, Copy, Debug, Default)]
    pub struct ShadowGrowthConfig;
    impl ShadowGrowthConfig {
        pub fn from_harness(_harness: &toml::Value) -> Self {
            Self
        }
        #[cfg(feature = "fuzz-ablation")]
        pub fn frozen_initial(self) -> Self {
            self
        }
    }
    #[allow(dead_code)]
    pub enum ShadowSynthesizeOutcome {
        Synthesized(Sample, ShadowSpec, bool, serde_json::Value),
        NoCandidate,
        Cancelled,
        Unknown,
        SolverError(String),
    }
    pub struct ShadowCatalog<B: BV>(std::marker::PhantomData<B>);
    impl<B: BV> ShadowCatalog<B> {
        pub fn empty() -> Self {
            Self(std::marker::PhantomData)
        }
        pub fn from_paths(
            _paths: &[ResidentPath<B>],
            _shared: &SharedState<B>,
            _threads: usize,
            _isa: &dyn crate::isarch::isa::Isa,
        ) -> Self {
            Self(std::marker::PhantomData)
        }
        pub fn has_candidates(&self) -> bool {
            false
        }
        #[allow(clippy::too_many_arguments)]
        pub fn synthesize_or_grow(
            &self,
            _: &Sample,
            _: FlushSlots,
            _: usize,
            _: ShadowGrowthConfig,
            _: &dyn crate::isarch::isa::Isa,
            _: &mut impl RngCore,
            _: &[ResidentPath<B>],
            _: &mut ManagedContext,
            _: std::time::Duration,
        ) -> ShadowSynthesizeOutcome {
            ShadowSynthesizeOutcome::NoCandidate
        }
        #[cfg(feature = "fuzz-ablation")]
        #[allow(clippy::too_many_arguments)]
        pub fn synthesize_random(
            &self,
            _: &Sample,
            _: FlushSlots,
            _: usize,
            _: ShadowGrowthConfig,
            _: &dyn crate::isarch::isa::Isa,
            _: &mut impl RngCore,
            _: &[ResidentPath<B>],
            _: &mut ManagedContext,
            _: std::time::Duration,
        ) -> ShadowSynthesizeOutcome {
            ShadowSynthesizeOutcome::NoCandidate
        }
    }
}
pub mod testcase;
mod traits;

#[cfg(feature = "fuzz-shadow")]
pub use campaign::{prepare_chain_submission, ChainSubmission, CorpusEntry};
pub use classifier::{certify_corpus_parallel, Classification};
pub use corpus::{input_key, ClassIdentity, Directory};
pub use dag_coverage::{
    aggregate_replay_timeseries, compute_guard_class_hash, parse_replay_manifest, DagClassKey, DagCovLiveSnapshot,
    DagCovTimeseriesPoint, DagCovTimeseriesSampler, DagCoverageReport, DagCoverageTracker, DagGuardArmKey,
    DagGuardNode, DagPathSpec, GuardArm, OfflineDagCovTagger, OfflineElfTagRecord, ReplayManifestEntry,
    ReplayTimeseriesPoint,
};
pub use difftest::Selection;
#[cfg(feature = "fuzz-divefuzz")]
pub use divefuzz::DiveFuzzMode;
#[cfg(feature = "fuzz-drvfuzz")]
pub use drvfuzz::DrvFuzzMode;
pub use feedback::{FeedbackMode, FeedbackSelection};
use isla_lib::executor::samples::{Sample, SampleChecker};
#[cfg(feature = "fuzz-mab")]
pub use mab::MabMode;
#[cfg(feature = "fuzz-ablation")]
pub use options::{AblationOptions, ShadowMode};
pub use options::{KnownBugPolicy, Mode, Options, TargetScope};
pub use oracle::ThreeWayOracle;
pub use path_jump::PathJumpMode;
pub use prior::PriorTableMode;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use sha2::{Digest, Sha256};
#[cfg(feature = "fuzz-simfuzz")]
pub use simfuzz::SimFuzzMode;
use std::{
    fs::File,
    os::fd::AsRawFd,
    path::{Path, PathBuf},
};
pub use traits::{Executor, Mutator, Oracle, ReplayScheduler, Scheduler};

pub fn random_stream(seed: u64, scenario: &str, sample_id: u64) -> ChaCha8Rng {
    let mut digest = Sha256::new();
    digest.input(b"isarch-fuzz-v1\0");
    digest.input(seed.to_le_bytes());
    digest.input((scenario.len() as u64).to_le_bytes());
    digest.input(scenario.as_bytes());
    digest.input(sample_id.to_le_bytes());
    let key: [u8; 32] = digest.result().into();
    ChaCha8Rng::from_seed(key)
}

pub struct Session {
    options: Options,
    corpus: Vec<Sample>,
    campaign_lock: Option<(File, bool)>,
    campaign_source: Option<(PathBuf, Option<File>)>,
}
impl Session {
    pub fn output(&self) -> &std::path::Path {
        &self.options.output
    }
    pub fn difftest_memory_layout(&self) -> Option<crate::isarch::isa::MemoryLayoutConstraint> {
        self.options.difftest.as_ref().and_then(|d| d.platform.isa().memory_layout_constraint())
    }
    fn campaign_history(&self) -> (Option<&Path>, bool) {
        let (_, resume) = self.campaign_lock.as_ref().expect("campaign 缺少输出目录锁");
        (self.campaign_source.as_ref().map(|(path, _)| path.as_path()), *resume)
    }

    pub fn new(options: &Options) -> Result<Self, String> {
        if !options.output.is_absolute() {
            return Err("--fuzz-output 必须是绝对路径，避免探索阶段改变输出位置".into());
        }
        let mut options = options.clone();
        let campaign = matches!(options.mode, Mode::Campaign);
        if let Some(path) = &mut options.corpus {
            *path =
                path.canonicalize().map_err(|error| corpus::incompatible(format!("{}：{error}", path.display())))?;
        }
        let lock_directory = |path: &Path| -> Result<File, String> {
            let dir = File::open(path).map_err(|error| format!("打开目录 {} 失败：{error}", path.display()))?;
            if unsafe { libc::flock(dir.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } != 0 {
                return Err(format!("无法锁定目录 {}：{}", path.display(), std::io::Error::last_os_error()));
            }
            Ok(dir)
        };
        let output_lock = (campaign && options.corpus.is_some() && options.output.exists())
            .then(|| lock_directory(&options.output))
            .transpose()?;
        let current_corpus = options.output.join("corpus.jsonl");
        let resume = campaign && current_corpus.exists();
        if resume {
            let current = current_corpus.canonicalize().map_err(|error| error.to_string())?;
            if options.corpus.as_ref() != Some(&current) {
                return Err(format!("输出目录已有语料，请使用 --fuzz-corpus {} 续跑", current.display()));
            }
        }
        let campaign_source = if resume {
            Some((options.output.clone(), None))
        } else if let Some(path) = options
            .corpus
            .as_ref()
            .filter(|path| campaign && path.file_name().is_some_and(|name| name == "corpus.jsonl"))
        {
            let source = path.parent().unwrap();
            Some((source.to_owned(), Some(lock_directory(source)?)))
        } else {
            None
        };
        if let Some((source, _)) = &campaign_source {
            campaign::recover_history(source);
        }
        let corpus = options
            .corpus
            .as_ref()
            .map(|path| -> Result<Vec<Sample>, String> {
                let corpus = SampleChecker::load(path, None)
                    .map_err(|error| corpus::incompatible(format!("{}：{error}", path.display())))?
                    .samples;
                if corpus.is_empty() {
                    return Err(corpus::incompatible(format!("{} 没有语料条目", path.display())));
                }
                for sample in &corpus {
                    if sample.pre_memory.iter().chain(&sample.post_memory).any(|cell| cell.bytes != 1) {
                        return Err(corpus::incompatible(format!(
                            "样本 {} 的内存单元必须按字节记录",
                            sample.sample_id
                        )));
                    }
                }
                Ok(corpus)
            })
            .transpose()?
            .unwrap_or_default();
        if output_lock.is_none() {
            std::fs::create_dir_all(options.output.parent().unwrap()).map_err(|e| e.to_string())?;
            std::fs::create_dir(&options.output).map_err(|e| format!("fuzz 输出必须是新目录：{e}"))?;
        }
        let campaign_lock = if campaign {
            Some((
                match output_lock {
                    Some(dir) => dir,
                    None => lock_directory(&options.output)?,
                },
                resume,
            ))
        } else {
            None
        };
        let mut source_records = serde_json::Map::new();
        for name in ["done.json", "samples.manifest.json"] {
            let Some(corpus) = &options.corpus else { continue };
            let path = corpus.parent().unwrap().join(name);
            if path.exists() {
                let value: serde_json::Value =
                    serde_json::from_reader(std::fs::File::open(path).unwrap()).expect("来源记录损坏");
                source_records.insert(name.into(), value);
            }
        }
        io::write_json(
            &options.output.join("provenance.json"),
            &serde_json::json!({
                "source_records":source_records,"current_executable":std::env::current_exe().unwrap(),
                "validity":"当前模型语义重新确认；来源哈希仅记录，不作为门槛"
            }),
        );
        if let Some(selection) = &options.difftest {
            io::write_json(&options.output.join("run-manifest.json"), &selection.manifest());
        }
        Ok(Self { options, corpus, campaign_lock, campaign_source })
    }
}

pub use classifier::run;
#[cfg(test)]
mod golden_regression;
#[cfg(test)]
use io::canonical_coordinates;
#[cfg(test)]
mod tests;
