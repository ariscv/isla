//! 同一场运行的生产者共享已完成的竞争认证。求解器仍由各生产者独占。
use super::super::classifier::{certify_input, classification_row, Classification, ResidentView, Solvers};
use crate::isarch::{isa::Isa, target::Target};
use isla_lib::{
    bitvector::BV,
    error::{ExecError, SmtError},
    executor::samples::{CertifyFatal, CertifyOutcome, JudgedSample, Sample, UnknownReason},
    ir::SharedState,
    smt::{check_interruptible_query, with_interruptible_query},
};
use serde_json::{json, Value};
use std::{
    collections::VecDeque,
    sync::{Arc, Mutex},
    time::Duration,
};

const PROOF_CAPACITY: usize = 256;

/// 路径池、覆盖目录、目标（含入口模式）和回放平台在缓存的整个生命周期内固定。
pub(super) struct CandidateCertifier<'a, 'ir, B: BV> {
    view: ResidentView<'a, B>,
    shared: &'a SharedState<'ir, B>,
    target: &'a dyn Target<B>,
    replay: Option<&'a dyn Isa>,
    proofs: Mutex<VecDeque<(Vec<u8>, Arc<JudgedSample>)>>,
}

impl<'a, 'ir, B: BV> CandidateCertifier<'a, 'ir, B> {
    pub(super) fn new(
        view: ResidentView<'a, B>,
        shared: &'a SharedState<'ir, B>,
        target: &'a dyn Target<B>,
        replay: Option<&'a dyn Isa>,
    ) -> Self {
        Self { view, shared, target, replay, proofs: Mutex::default() }
    }

    /// 单路径见证不能签发证书。只有完整竞争认证成功的入口才可复用。
    pub(super) fn certify_candidate(
        &self,
        sample: &Sample,
        record: &mut Value,
        solvers: Solvers<'_, '_, B>,
        smt_timeout: Duration,
    ) -> Result<CertifyOutcome<(Value, Sample)>, ExecError> {
        record["actual_certified"] = json!(false);
        let mut pending = None;
        let checked = with_interruptible_query(smt_timeout, || {
            check_interruptible_query()?;
            if !sample.shadow.as_ref().is_some_and(|s| s.is_chained()) {
                // 保留原始足迹供回放恢复和纯写重验。空初值的安装字节还依赖后态和写集合。
                // 编码包含在前态寄存器中，终态影响入口位置判定。逐字节比较完整键，不能只比较去重摘要。
                let key = serde_json::to_vec(&(
                    &sample.clause_id,
                    &sample.terminal,
                    &sample.pre_registers,
                    &sample.pre_tags,
                    &sample.pre_memory,
                    &sample.post_memory,
                    &sample.checks.written_memory,
                    sample.shadow.as_ref().map_or(&[][..], |s| s.prelude.as_slice()),
                ))
                .unwrap();
                let cached = {
                    let mut proofs = self.proofs.lock().unwrap();
                    proofs.iter().position(|(k, _)| *k == key).map(|index| {
                        let entry = proofs.remove(index).unwrap();
                        let proof = Arc::clone(&entry.1);
                        proofs.push_front(entry);
                        proof
                    })
                };
                if let Some(proof) = cached {
                    let mut row = (*proof).clone();
                    row.sample_id = sample.sample_id;
                    row.sample.sample_id = sample.sample_id;
                    row.sample.shadow.clone_from(&sample.shadow);
                    let value = classification_row(&row, &row.sample.clause_id, &[]);
                    check_interruptible_query()?;
                    return Ok(Some(CertifyOutcome::Accepted((value, row))));
                }
                pending = Some(key);
            }
            match certify_input(
                sample,
                Classification::Certified,
                self.view,
                solvers,
                self.shared,
                self.target,
                self.replay,
                true,
                None,
                |row, _, value| (value, row),
            ) {
                Ok(outcome) => {
                    check_interruptible_query()?;
                    Ok(Some(outcome))
                }
                Err(CertifyFatal::Stopped) => Err(ExecError::ProgramStopped),
                Err(CertifyFatal::Internal(error)) => Err(error),
                Err(CertifyFatal::InvalidCorpus(_)) => unreachable!("内部候选不导入语料"),
            }
        });
        let checked = match checked {
            Ok(outcome) => outcome,
            Err(
                ExecError::Smt(
                    SmtError::DeferredQuery { purpose: "interruptible_timeout", .. } | SmtError::Z3ResourceExhausted(_),
                )
                | ExecError::Unproven(
                    SmtError::DeferredQuery { purpose: "interruptible_timeout", .. } | SmtError::Z3ResourceExhausted(_),
                ),
            ) => None,
            Err(err) => return Err(err),
        };
        // 中断边界确认成功之后才发布证明。并发未命中可各自求解，锁内不运行求解器。
        Ok(match checked {
            Some(CertifyOutcome::Accepted((value, row))) => {
                if let Some(key) = pending {
                    let proof = Arc::new(row.clone());
                    let mut proofs = self.proofs.lock().unwrap();
                    if !proofs.iter().any(|(k, _)| *k == key) {
                        if proofs.len() == PROOF_CAPACITY {
                            proofs.pop_back();
                        }
                        proofs.push_front((key, proof));
                    }
                }
                record["actual_certified"] = json!(true);
                CertifyOutcome::Accepted((value, row.sample))
            }
            Some(CertifyOutcome::Rejected(reason)) => CertifyOutcome::Rejected(reason),
            Some(CertifyOutcome::Unknown(reason)) => CertifyOutcome::Unknown(reason),
            None => CertifyOutcome::Unknown(UnknownReason::SoftTimeout),
        })
    }
}
