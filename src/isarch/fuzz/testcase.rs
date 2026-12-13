//! 已生成的数据与执行器准备的测试程序。
use super::platform::runners::PreparedCase;
use crate::isarch::isa::GeneratedCase;
use std::ops::{Deref, DerefMut};

pub struct Generated {
    pub case: GeneratedCase,
    pub prepared: PreparedCase,
}

impl Deref for Generated {
    type Target = GeneratedCase;

    fn deref(&self) -> &Self::Target {
        &self.case
    }
}

impl DerefMut for Generated {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.case
    }
}

#[cfg(test)]
#[path = "testcase/tests.rs"]
pub(in crate::isarch::fuzz) mod tests;
