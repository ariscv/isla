//! 认证样本生成测试程序的兼容入口。
use super::platform::legacy::{build_testcase, emit_riscv_case};
use super::TestcaseOptions;
use crate::isarch::isa::riscv::Riscv64Isa;
use crate::isarch::isa::{LoweredCase, SampleCodec};
use isla_lib::executor::samples::Sample;
use std::{
    ops::{Deref, DerefMut},
    path::Path,
};

pub use super::platform::legacy::check_exit_layout;
#[cfg(test)]
use super::platform::legacy::FAILURE_REASONS;
pub use super::platform::runners::BuiltArtifact as Built;
#[cfg(test)]
use crate::isarch::isa::riscv::sample;
pub use crate::isarch::isa::riscv::{
    Access, EntryMode, Harness, Instruction, PagingExtension, PagingIsa, Region, RiscvReplayConfig as Platform,
};
pub use crate::isarch::isa::{ExpectedOutcome as Expected, MemoryWrite as Word};
#[cfg(test)]
use std::{collections::BTreeMap, path::PathBuf};

#[derive(Debug)]
pub struct Generated {
    pub lowered: LoweredCase,
    pub assembly: String,
    pub linker: String,
}

impl Deref for Generated {
    type Target = LoweredCase;

    fn deref(&self) -> &Self::Target {
        &self.lowered
    }
}

impl DerefMut for Generated {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.lowered
    }
}

pub fn generate(sample: &Sample, platform: &Platform, mode: EntryMode) -> Result<Generated, String> {
    let lowered = Riscv64Isa::with_replay(platform.clone(), mode).lower(sample).map_err(|error| error.to_string())?;
    let prepared = emit_riscv_case(&lowered, mode);
    Ok(Generated { lowered, assembly: prepared.assembly, linker: prepared.linker })
}

pub fn build_case(
    sample: &Sample,
    platform: &Platform,
    options: &TestcaseOptions,
    output: &Path,
) -> Result<Built, String> {
    let generated = generate(sample, platform, options.entry_mode)?;
    build(&generated, options, output)
}

pub fn build(generated: &Generated, options: &TestcaseOptions, output: &Path) -> Result<Built, String> {
    build_testcase(generated, options, output)
}

#[cfg(test)]
#[path = "testcase/tests.rs"]
mod tests;
