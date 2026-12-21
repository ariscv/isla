//! 第一期具体前态倒接与认证的公共契约。保留原有正向入口。
use super::DagClassKey;
use crate::isarch::{
    isa::Isa,
    path_cache::ManifestMemoryLayout,
    resident::{ClauseCoverage, ResidentPath},
};
use isla_lib::{
    bitvector::BV,
    error::ExecError,
    executor::{
        path_cache::Facts,
        samples::{CertifyFatal, CertifyOutcome, CertifyResult, JudgedSample, Sample, UnknownReason},
    },
    ir::{SharedState, Val},
};
use serde_json::Value;
use std::collections::BTreeMap;

pub struct InstallationLayout {
    pub memory: ManifestMemoryLayout,
    pub reserved: [u64; 2],
    pub install_tags: bool,
    pub observe_tags: bool,
}

#[derive(Clone, Copy)]
pub enum Position {
    Independent,
    Fixed { pc: u64 },
}

pub struct CachedPath<B: BV> {
    pub path: ResidentPath<B>,
    pub position: Position,
    /// 无版本号表示在标签唯一性纳入证明之前生成。
    pub facts: Option<(Option<u32>, Facts)>,
}

/// 即使编码探索没有产生路径，也保留子句的入口和覆盖信息。
pub struct ClauseDag<B: BV> {
    pub clause_id: String,
    pub coverage: ClauseCoverage,
    pub entry: BTreeMap<String, Val<B>>,
    pub position: Position,
    pub paths: Vec<CachedPath<B>>,
}

pub struct ChainQuery<'a, 'ir, B: BV> {
    pub clauses: &'a [ClauseDag<B>],
    pub shared: &'a SharedState<'ir, B>,
    pub isa: &'a dyn Isa,
    pub layout: &'a InstallationLayout,
    pub classes: &'a BTreeMap<DagClassKey, usize>,
}

pub struct ChainProof {
    pub judged: JudgedSample,
    pub steps: Vec<Sample>,
    pub chain_step_classes: Vec<DagClassKey>,
}

pub enum BackwardChainOutcome<T> {
    Sat(T),
    CancelledOrError(CertifyFatal),
    BudgetExhausted { had_unknown: bool },
    Unknown(UnknownReason),
    ProvenUnsat,
}

pub enum SlotOutcome {
    Sat(JudgedSample),
    Unsat,
    Unknown(UnknownReason),
}

#[derive(Clone, Copy)]
pub enum Certification {
    Full,
    Fast,
    ExternalCorpus,
}

#[allow(unused_variables)]
impl<B: BV> ChainQuery<'_, '_, B> {
    /// 预算按静态预筛后实际尝试的候选数计，缺省不限制。
    pub fn prepend(&self, clause: &str, anchor: &Sample, budget: Option<usize>) -> BackwardChainOutcome<ChainProof> {
        todo!("Phase 1 implementation")
    }

    pub fn certify(&self, input: &Sample, mode: Certification) -> CertifyResult<JudgedSample> {
        todo!("Phase 1 implementation")
    }

    /// 在指定槽位绑定入口并检查全部编码相容的竞争路径及子句。
    pub fn bind_slot(&self, input: &Sample, pc: u64) -> Result<SlotOutcome, CertifyFatal> {
        todo!("Phase 1 implementation")
    }
}

/// 外部链条目的并行重验和隔离。回调返回求解器原始错误，收集端负责区分停止和未决。
#[allow(unused_variables)]
pub fn certify_corpus(
    corpus: &mut Vec<Sample>,
    rejected: &mut BTreeMap<u64, Value>,
    workers: usize,
    certify_one: impl Fn(&Sample) -> Result<CertifyOutcome<JudgedSample>, ExecError> + Sync,
) -> BackwardChainOutcome<Vec<JudgedSample>> {
    todo!("Phase 1 implementation")
}
