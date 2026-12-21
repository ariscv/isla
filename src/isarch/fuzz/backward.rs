//! 倒接与语料认证共用的结果。查询仅在真实阴影目录可用时开放。
use super::DagClassKey;
use isla_lib::executor::samples::{CertifyFatal, JudgedSample, Sample, UnknownReason};

#[cfg(feature = "fuzz-shadow")]
pub use super::shadow::ChainQuery;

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
