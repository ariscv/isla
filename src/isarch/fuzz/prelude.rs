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
    let sequence = vec![chosen; 2];
    match &mut sample.shadow {
        Some(spec) => {
            if spec.prelude.is_empty() && !spec.is_live_prefix() {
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
