//! 常驻 fuzz 骨架：一次探索、corpus 认证、确定性批次与 v1 输出。
mod campaign;
mod classifier;
mod corpus;
mod dag;
mod difftest;
mod feedback;
mod generation;
mod io;
mod mutator;
mod options;
mod oracle;
pub mod platform;
mod replay;
mod report;
pub mod testcase;
mod traits;

pub use feedback::FeedbackSelection;
use isla_lib::executor::samples::{Sample, SampleChecker};
pub use options::{KnownBugPolicy, Mode, Options, TestcaseOptions};
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use sha2::{Digest, Sha256};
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
}
impl Session {
    pub fn output(&self) -> &std::path::Path {
        &self.options.output
    }
    pub fn new(options: &Options) -> Result<Self, String> {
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
        if !options.output.is_absolute() {
            return Err("--fuzz-output 必须是绝对路径，避免探索阶段改变输出位置".into());
        }
        std::fs::create_dir_all(options.output.parent().unwrap()).map_err(|e| e.to_string())?;
        if matches!(options.mode, Mode::Campaign) && options.corpus.is_some() {
            std::fs::create_dir_all(&options.output).map_err(|e| e.to_string())?;
        } else {
            std::fs::create_dir(&options.output).map_err(|e| format!("fuzz 输出必须是新目录：{e}"))?;
        }
        let current_corpus = options.output.join("corpus.jsonl");
        if matches!(options.mode, Mode::Campaign) && current_corpus.exists() {
            let current = current_corpus.canonicalize().map_err(|error| error.to_string())?;
            let source = options.corpus.as_ref().and_then(|path| path.canonicalize().ok());
            if source.as_ref() != Some(&current) {
                return Err(format!("输出目录已有语料，请使用 --fuzz-corpus {} 续跑", current.display()));
            }
        }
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
        if let Some(difftest::Selection::Unified { platform, workers }) = &options.difftest {
            let mut manifest = platform.manifest().clone();
            manifest["workers"] = serde_json::json!(workers);
            io::write_json(&options.output.join("run-manifest.json"), &manifest);
        }
        Ok(Self { options: options.clone(), corpus })
    }
}

pub use classifier::run;
#[cfg(test)]
mod golden_regression;
#[cfg(test)]
use io::canonical_coordinates;
#[cfg(test)]
mod tests;
