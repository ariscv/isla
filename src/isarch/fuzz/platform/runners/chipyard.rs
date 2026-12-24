//! 单核 Rocket 与 BOOM 使用同一份 ELF，通过 Chipyard 的 SimTSI 和 Spike 的 HTIF 取证。
use super::{
    riscv,
    spike::{self, Backend, ExitProtocol, PairCommands},
    BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner,
};
use crate::isarch::fuzz::{
    options::EmuHost,
    platform::{CliOverrides, PlatformConfig},
};
use crate::isarch::isa::{
    riscv::{EntryMode, Riscv64Isa},
    CaseGenerationError, ExpectedOutcome, GeneratedCase,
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
    pmp_regions: usize,
    have_fs_dirty: bool,
    tsi_putchar_evidence: bool,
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
            Some("mret") => EntryMode::Mret,
            _ => return Err("Chipyard 入口必须为 mprv、s 或 mret".into()),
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
        struct Settings {
            max_cycles: u64,
            timeout_seconds: u64,
            have_fs_dirty: bool,
        }
        let settings: Settings = config.harness.clone().try_into().map_err(|e| format!("Chipyard 测试桩配置：{e}"))?;
        let max_cycles = overrides.max_cycles.unwrap_or(settings.max_cycles);
        let timeout = overrides.timeout.unwrap_or(settings.timeout_seconds);
        if max_cycles == 0 || timeout == 0 {
            return Err("Chipyard 周期上限与超时秒数必须大于零".into());
        }
        let pmp = replay.pmp.as_ref().ok_or("Chipyard 缺少 PMP 配置")?;
        let pmp_regions = pmp.usable_entries;
        if pmp_regions != 8 || pmp.entries != 16 || pmp.address_bits != 30 || pmp.grain != 0 {
            return Err("Chipyard 需要 16 个 PMP 槽、8 个有效条目、30 位 pmpaddr 和 4 字节粒度".into());
        }
        let tsi_putchar_evidence = match config.runner_config.get("tsi_putchar_evidence") {
            None => false,
            Some(value) => value.as_bool().ok_or("Chipyard tsi_putchar_evidence 必须为布尔值")?,
        };
        Ok(Self {
            config,
            entry_mode,
            timeout: Duration::from_secs(timeout),
            max_cycles,
            ram_size: ram.size,
            pmp_regions,
            have_fs_dirty: settings.have_fs_dirty,
            tsi_putchar_evidence,
        })
    }
}

impl PlatformRunner for ChipyardRunner {
    fn supported_feedback(&self) -> Vec<&'static str> {
        let mut channels = vec!["dut_native_perf"];
        if self.config.dut.verilator_coverage {
            channels.push("verilator_cov");
        }
        channels
    }

    fn entry_mode_label(&self, case: &GeneratedCase) -> Option<&'static str> {
        Some(riscv::entry_mode_label(case, self.entry_mode))
    }

    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        let sys = case.riscv();
        if !matches!(sys.satp >> 60, 0 | 8) {
            return Err(CaseGenerationError::UnobservableState("Chipyard 仅支持 Bare 与 Sv39".into()));
        }
        let fs = (sys.status >> 13) & 3;
        if sys.status & 0x7fff_ffff_ff81_8655 != 0x0000_000a_0000_0000
            || !self.have_fs_dirty && matches!(fs, 1 | 2)
            || sys.status >> 63 != u64::from(fs == 3)
            || sys.status & 0x1800 == 0x1000
        {
            return Err(CaseGenerationError::UnobservableState("Chipyard 无法重放该 mstatus".into()));
        }
        let harness = riscv::prepare(case, self.entry_mode, None, true)?;
        Ok(spike::prepare_case(case, harness, ExitProtocol::Tsi { putchar_evidence: self.tsi_putchar_evidence }))
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        if !artifact.symbols.contains_key("tohost") || !artifact.symbols.contains_key("fromhost") {
            return Err("HTIF ELF 缺少 tohost/fromhost".into());
        }
        spike::verify_exits(artifact, case, self.entry_mode, 0x8000_0000, "HTIF").map(|_| ())
    }

    fn execute(
        &self,
        sample: &Sample,
        case: &GeneratedCase,
        artifact: &BuiltArtifact,
        directory: &Path,
        request: ExecutionRequest<'_>,
    ) -> ExecutionResult {
        let hardware_only = matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. });
        let capture_perf = request.feedback.enabled("dut_native_perf");
        let verilator_cov = self.config.dut.verilator_coverage && request.feedback.enabled("verilator_cov");
        let always_dump = self.config.dut.verilator_coverage
            && crate::isarch::fuzz::difftest::env_flag_enabled("ISLA_ALWAYS_DUMP_COV");
        spike::execute_pair(
            &self.config,
            sample,
            case,
            request,
            self.entry_mode,
            self.timeout,
            Backend::Tsi { hardware_only },
            Backend::TsiSpike { hardware_only },
            capture_perf,
            || {
                let directory = directory.canonicalize().map_err(|e| e.to_string())?;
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
                let coverage_file = if verilator_cov || always_dump {
                    let path = dut_dir.join("coverage.dat");
                    dut.env("ISLA_COVERAGE_FILE", &path);
                    verilator_cov.then_some(path)
                } else {
                    dut.env_remove("ISLA_COVERAGE_FILE");
                    None
                };
                let mut spike = Command::new(&self.config.reference.executable);
                spike
                    .arg("--isa=rv64gc")
                    .arg(format!("--pmpregions={}", self.pmp_regions))
                    .arg(format!("-m0x80000000:{:#x}", self.ram_size))
                    .arg(&elf);
                Ok(PairCommands { dut, spike, dut_dir, spike_dir, elf_sha256, coverage_file })
            },
        )
    }
}
