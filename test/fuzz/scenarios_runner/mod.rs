//! 模块化抽象行为测试场景执行器集合（12 个零业务耦合场景）。

pub mod antistarvation_and_scope;
pub mod dag_jump_and_prior;
pub mod diversity_and_feedback;
pub mod journal_and_corpus;
pub mod oracle_and_lifecycle;
pub mod seed_and_balance;

use isla::isarch::resident::ResidentPath;
use isla_lib::{
    bitvector::b64::B64,
    executor::samples::{Sample, SamplePath, Terminal},
    smt::{checkpoint, Config, Context, Solver},
};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    ops::Deref,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

pub fn bv_json(value: u64, width: usize) -> Value {
    json!({"bits": format!("{value:0width$b}")})
}

pub fn make_abstract_sample(clause: &str, path_sig: u64, sample_id: u64, class_id: Option<usize>) -> Sample {
    Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id,
        mode: "merge".into(),
        path_signature: path_sig,
        clause_id: clause.into(),
        class_id,
        truncated: false,
        pre_registers: BTreeMap::new(),
        post_registers: BTreeMap::new(),
        checks: Default::default(),
        isa_state: BTreeMap::new(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"unit": true}),
        ret_val: String::new(),
        shadow: None,
    }
}

pub struct TempDirGuard(PathBuf);

impl Deref for TempDirGuard {
    type Target = Path;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

pub fn unique_temp_dir(tag: &str) -> TempDirGuard {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("isla-fuzz-beh-{tag}-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("创建临时行为测试目录失败");
    TempDirGuard(dir)
}

pub fn build_resident_paths_simple(specs: &[(String, u64, String)]) -> Vec<ResidentPath<B64>> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::<B64>::new(&ctx);
    let cp = checkpoint(&mut solver);
    specs
        .iter()
        .map(|(clause, sig, term)| {
            let terminal = match term.as_str() {
                "normal" => Terminal::Normal,
                "trap" => Terminal::SailException { throw_location: "virtual_trap".into() },
                other => Terminal::ExecutionError { message: other.into(), location: String::new() },
            };
            ResidentPath {
                coverage: Default::default(),
                clause_id: clause.clone(),
                signature: *sig,
                checkpoint: cp.clone(),
                path: SamplePath {
                    terminal,
                    pre: Default::default(),
                    post: Default::default(),
                    result: isla_lib::ir::Val::Unit,
                    memory: Vec::new(),
                    memory_guards: Default::default(),
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: Vec::new(),
            }
        })
        .collect()
}
