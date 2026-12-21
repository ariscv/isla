//! 最小平台只声明能力。安装字节、区域权限和载荷窗口均使用生产回放配置的查询。
use super::{A, PC};
use isla::isarch::isa::{
    riscv::{pma::PmaAttributes, Harness, Region, Riscv64Isa, RiscvReplayConfig},
    CaseGenerationError, ExpectedOutcome, FeedbackExtractor, FuzzIsa, GeneratedCase, Installation, RegBank,
    SampleCodec, ValueCoverage,
};
use isla_lib::executor::samples::Sample;
use serde_json::Value;
use std::collections::BTreeMap;

pub struct TestIsa {
    pub platform: RiscvReplayConfig,
    pub install_tags: bool,
    pub observe_tags: bool,
}

impl TestIsa {
    pub fn new() -> Self {
        let region = |base, executable| Region {
            base,
            size: 0x1000,
            attributes: PmaAttributes { executable, ..PmaAttributes::permissive_for_excluded() },
            backing: None,
            forbidden: false,
        };
        Self {
            platform: RiscvReplayConfig {
                xlen: 64,
                regions: vec![region(PC, true), region(A, false)],
                harness: Harness {
                    reserved: [PC, PC + 0x800],
                    payload_addr: None,
                    leaf_ppn_bits: None,
                    vlen_bits: None,
                },
                pmp: None,
                paging: None,
                csr_init: Value::Null,
                writable_misa_mask: 0,
                m_trap_mstatus_set_mask: 0,
                mstatus_clear_mask: 0,
                menvcfg_reset_zero: true,
                misaligned_access: false,
                zifencei: true,
                zmmul: false,
            },
            install_tags: true,
            observe_tags: true,
        }
    }
}

impl FuzzIsa for TestIsa {
    fn installation(&self) -> Option<&dyn Installation> {
        Some(&self.platform)
    }
    fn can_install_tags(&self) -> bool {
        self.install_tags
    }
    fn can_observe_tags(&self) -> bool {
        self.observe_tags
    }
    fn classify_register(&self, name: &str) -> Option<(RegBank, u8)> {
        Riscv64Isa::new().classify_register(name)
    }
    fn chain_entry_registers(&self) -> Option<(&'static str, &'static str)> {
        Riscv64Isa::new().chain_entry_registers()
    }
    fn chain_start_pc(&self, sample: &Sample) -> Option<u64> {
        Riscv64Isa::new().chain_start_pc(sample)
    }
    fn is_program_counter_register(&self, name: &str) -> bool {
        Riscv64Isa::new().is_program_counter_register(name)
    }
    fn is_valid_shadow_encoding_width(&self, width: u32) -> bool {
        Riscv64Isa::new().is_valid_shadow_encoding_width(width)
    }
    fn outcome_ctor_can_retire(&self, name: &str) -> bool {
        Riscv64Isa::new().outcome_ctor_can_retire(name)
    }
    fn shadow_encoding_allowed(&self, sample: &Sample, bytes: &[u8]) -> bool {
        Riscv64Isa::new().shadow_encoding_allowed(sample, bytes)
    }
    fn chain_encoding_allowed(&self, sample: &Sample, bytes: &[u8]) -> bool {
        self.shadow_encoding_allowed(sample, bytes)
    }
    fn chain_installable(&self, sample: &Sample) -> bool {
        let pc = self.chain_start_pc(sample).unwrap();
        let main = sample.pre_registers["$encoding"]["bits"].as_str().unwrap().len() / 8;
        let suffix = sample.shadow.as_ref().unwrap().chained_suffix.iter().map(Vec::len).sum::<usize>();
        self.platform.payload_allowed(pc, (main + suffix) as u64)
    }
}

impl SampleCodec for TestIsa {
    fn generate_case(&self, sample: &Sample) -> Result<GeneratedCase, CaseGenerationError> {
        Riscv64Isa::with_replay(self.platform.clone()).generate_case(sample)
    }
    fn expected_outcome(&self, sample: &Sample) -> Result<ExpectedOutcome, CaseGenerationError> {
        Riscv64Isa::new().expected_outcome(sample)
    }
    fn replay_fill_words(&self) -> &[u64] {
        &[]
    }
    fn align_replay_registers(
        &self,
        _: &mut BTreeMap<String, Value>,
        _: &mut BTreeMap<String, String>,
        _: &Sample,
    ) -> bool {
        unreachable!()
    }
    fn replay_patch_counter(&self) -> &'static str {
        unreachable!()
    }
}

impl FeedbackExtractor for TestIsa {
    fn extract_coverage(&self, sample: &Sample) -> ValueCoverage {
        Riscv64Isa::new().extract_coverage(sample)
    }
}
