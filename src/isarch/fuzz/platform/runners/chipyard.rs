//! 单核 Rocket 与 BOOM 使用同一份 ELF，通过 Chipyard 的 SimTSI 和 Spike 的 HTIF 取证。
use super::{
    htif, riscv, BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner,
};
use crate::isarch::fuzz::{
    options::EmuHost,
    platform::{CliOverrides, PlatformConfig},
};
use crate::isarch::isa::{
    riscv::{EntryMode, Riscv64Isa},
    CaseGenerationError, GeneratedCase,
};
use isla_lib::executor::samples::Sample;
use sha2::{Digest, Sha256};
use std::{fs, path::Path, process::Command, sync::Arc, time::Duration};

pub struct ChipyardRunner {
    config: Arc<PlatformConfig>,
    entry_mode: EntryMode,
    timeout: Duration,
    max_cycles: u64,
    ram_size: u64,
    pmp_regions: u64,
}

impl RegisteredRunner for ChipyardRunner {
    const KEY: &'static str = "chipyard";

    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        if overrides.runner_observer.is_some() || matches!(overrides.host, Some(EmuHost::Scheduler { .. })) {
            return Err("Chipyard 只支持本机 HTIF 观测".into());
        }
        let entry_mode = match overrides
            .runner_entry_mode
            .as_deref()
            .or_else(|| config.runner_config.get("entry_mode").and_then(toml::Value::as_str))
        {
            Some("mprv") => EntryMode::Mprv,
            Some("s") => EntryMode::S,
            _ => return Err("Chipyard 入口必须为 mprv 或 s".into()),
        };
        let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness)?;
        let [base, end] = replay.harness.reserved;
        let ram = replay
            .regions
            .iter()
            .find(|region| region.base == base && region.is_ram() && region.attributes.executable)
            .ok_or("Chipyard 测试窗口必须从可执行 DRAM 起点开始")?;
        if base != 0x8000_0000 || end <= base || end - base > ram.size || replay.harness.vlen_bits.is_some() {
            return Err("Chipyard 需要 RV64GC 和位于 0x80000000 的有效装载窗口".into());
        }
        #[derive(serde::Deserialize)]
        struct Limits {
            max_cycles: u64,
            timeout_seconds: u64,
        }
        let limits: Limits = config.harness.clone().try_into().map_err(|e| format!("Chipyard 运行限额：{e}"))?;
        let max_cycles = overrides.max_cycles.unwrap_or(limits.max_cycles);
        let timeout = overrides.timeout.unwrap_or(limits.timeout_seconds);
        if max_cycles == 0 || timeout == 0 {
            return Err("Chipyard 周期上限与超时秒数必须大于零".into());
        }
        let count =
            config.architecture["const_primops"].get("sys_pmp_usable_count").ok_or("Chipyard 缺少有效 PMP 条目数")?;
        let number = count
            .as_str()
            .and_then(|literal| literal.split_once(':'))
            .filter(|(_, ty)| ty.trim() == "%i64")
            .map(|(value, _)| toml::Value::String(value.trim().into()));
        let pmp_regions = isla_lib::config::parse_u64_value(number.as_ref().unwrap_or(count), "sys_pmp_usable_count")?;
        if pmp_regions != 8
            || replay.pmp.as_ref().is_none_or(|pmp| pmp.entries != 16 || pmp.address_bits != 30 || pmp.grain != 0)
        {
            return Err("Chipyard 需要 16 个 PMP 槽、8 个有效条目、30 位 pmpaddr 和 4 字节粒度".into());
        }
        Ok(Self {
            config,
            entry_mode,
            timeout: Duration::from_secs(timeout),
            max_cycles,
            ram_size: ram.size,
            pmp_regions,
        })
    }
}

impl PlatformRunner for ChipyardRunner {
    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        if !matches!(case.riscv().satp >> 60, 0 | 8) {
            return Err(CaseGenerationError::UnobservableState("Chipyard 仅支持 Bare 与 Sv39".into()));
        }
        let harness = riscv::prepare(case, self.entry_mode, None, true)?;
        Ok(htif::prepare(case, harness, htif::Exit::Tsi))
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        htif::verify(artifact, case, self.entry_mode)
    }

    fn execute(
        &self,
        sample: &Sample,
        case: &GeneratedCase,
        artifact: &BuiltArtifact,
        directory: &Path,
        request: ExecutionRequest<'_>,
    ) -> ExecutionResult {
        htif::execute(&self.config, sample, case, request, self.timeout, || {
            let dut_dir = directory.join("chipyard");
            let spike_dir = directory.join("spike");
            fs::create_dir(&dut_dir).and_then(|_| fs::create_dir(&spike_dir)).map_err(|e| e.to_string())?;
            let elf = artifact.elf.canonicalize().map_err(|e| e.to_string())?;
            let image = fs::read(&elf).map_err(|e| e.to_string())?;
            let elf_sha256 = format!("{:x}", Sha256::digest(&image));
            let mut dut = Command::new(&self.config.dut.executable);
            // 官方 LOADMEM=1 路径直接装载 DRAM，启动、控制台和退出仍由 TSI 完成。
            dut.arg("+permissive")
                .arg(format!("+max-cycles={}", self.max_cycles))
                .arg(format!("+loadmem={}", elf.display()))
                .arg("+permissive-off")
                .arg(&elf);
            let mut spike = Command::new(&self.config.reference.executable);
            spike
                .arg("--isa=rv64gc")
                .arg(format!("--pmpregions={}", self.pmp_regions))
                .arg(format!("-m0x80000000:{:#x}", self.ram_size))
                .arg(&elf);
            Ok(htif::Commands {
                dut,
                spike,
                dut_dir,
                spike_dir,
                elf_sha256,
                coverage_file: None,
                exit: htif::Exit::Tsi,
            })
        })
    }
}
