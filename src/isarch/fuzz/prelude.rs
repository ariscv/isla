//! 通用架构透明前导序列化屏障（仅在 `--features fuzz-prelude` 下编译，独立于 `fuzz-shadow`）。
//! 具体架构的合法前导指令候选完全由 `Isa::serialization_prelude_candidates` 提供。

use crate::isarch::isa::Isa;
use isla_lib::executor::samples::{Sample, ShadowSpec};
use rand::RngCore;

pub fn attach_serialization_prelude(sample: &mut Sample, isa: &dyn Isa, rng: &mut impl RngCore) {
    let choices = isa.serialization_prelude_candidates(sample);
    if choices.is_empty() {
        return;
    }
    let chosen = choices[(rng.next_u64() as usize) % choices.len()].clone();
    let sequence = vec![chosen];
    match &mut sample.shadow {
        Some(spec) => {
            if spec.prelude.is_empty() && !spec.is_chained() {
                spec.prelude = sequence;
            }
        }
        None => {
            sample.shadow = Some(ShadowSpec {
                topology: "prelude_barrier".to_owned(),
                prelude: sequence,
                fallthrough: Vec::new(),
                untaken_target: Vec::new(),
                ..Default::default()
            });
        }
    }
}

/// 附着架构透明无副作用前导序列（1–3 条）：既可为单条序列化屏障，也可为不修改 `prestate` 的
/// 纯 `x0` 整数/无标志同类语义结构争用序列（必要时混合屏障），用于给前端与发射队列施加背景压力。
pub fn attach_transparent_prelude(sample: &mut Sample, isa: &dyn Isa, rng: &mut impl RngCore) {
    if sample.shadow.as_ref().is_some_and(|spec| !spec.prelude.is_empty() || spec.is_chained()) {
        return;
    }
    if rng.next_u64() % 2 == 0 {
        attach_serialization_prelude(sample, isa, rng);
        return;
    }
    let choices = isa.transparent_prelude_candidates(sample, 3);
    if choices.is_empty() {
        return;
    }
    let len = 1 + (rng.next_u64() as usize % 3);
    // 优先把靠前的同类语义结构争用候选放入序列，再随机补齐其余背景压力指令。
    let mut sequence = Vec::with_capacity(len);
    for i in 0..len {
        let pick = if i == 0 && choices.len() > 2 {
            // 第一条优先从前部同类语义争用候选中选取
            (rng.next_u64() as usize) % (choices.len().min(4))
        } else {
            (rng.next_u64() as usize) % choices.len()
        };
        sequence.push(choices[pick].clone());
    }
    if isa.validate_prelude(sample, &sequence).is_err() {
        attach_serialization_prelude(sample, isa, rng);
        return;
    }
    match &mut sample.shadow {
        Some(spec) => {
            if spec.prelude.is_empty() && !spec.is_chained() {
                spec.prelude = sequence;
            }
        }
        None => {
            sample.shadow = Some(ShadowSpec {
                topology: "prelude_transparent".to_owned(),
                prelude: sequence,
                fallthrough: Vec::new(),
                untaken_target: Vec::new(),
                ..Default::default()
            });
        }
    }
}
