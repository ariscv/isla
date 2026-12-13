//! Ara 的装载窗口、双侧退出选择与仿真器命令。
use super::{
    htif, riscv, BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner,
};
use crate::isarch::fuzz::platform::{CliOverrides, PlatformConfig};
use crate::isarch::isa::{riscv::EntryMode, CaseGenerationError, ExpectedOutcome, GeneratedCase, Privilege};
use goblin::elf::{header, program_header as ph, Elf};
use isla_lib::executor::samples::Sample;
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::{fs, path::Path, process::Command, sync::Arc, time::Duration};

#[derive(Deserialize)]
struct Harness {
    vlen_bits: u32,
    elen_bits: u32,
    reserved: [toml::Value; 2],
    ram_size: u64,
    exit_address: u64,
    max_cycles: u64,
    timeout_seconds: u64,
}

pub struct AraRunner {
    config: Arc<PlatformConfig>,
    load_window: [u64; 2],
    ram_size: u64,
    exit_address: u64,
    vlen_bits: u32,
    spike_isa: String,
    max_cycles: u64,
    timeout: Duration,
}

impl AraRunner {
    pub fn new(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        let harness: Harness =
            config.harness.clone().try_into().map_err(|e| format!("Ara 的 [platform.harness]：{e}"))?;
        let mode = overrides
            .runner_entry_mode
            .as_deref()
            .or_else(|| config.runner_config.get("entry_mode").and_then(toml::Value::as_str));
        if mode.is_some_and(|mode| mode != "mprv")
            || overrides.runner_observer.is_some()
            || overrides.host.as_ref().is_some_and(|host| !matches!(host, crate::isarch::fuzz::options::EmuHost::Local))
        {
            return Err("Ara 配置只支持本机 M 态入口".into());
        }
        let parse = |index: usize| {
            isla_lib::config::parse_u64_value(&harness.reserved[index], &format!("platform.harness.reserved[{index}]"))
        };
        let load_window = [parse(0)?, parse(1)?];
        let max_cycles = overrides.max_cycles.unwrap_or(harness.max_cycles);
        let timeout = overrides.timeout.unwrap_or(harness.timeout_seconds);
        if harness.elen_bits != 64 || harness.vlen_bits < 128 || !harness.vlen_bits.is_power_of_two() {
            return Err("Ara 要求 ELEN 为 64，VLEN 为至少 128 的二次幂".into());
        }
        if harness.max_cycles > i32::MAX as u64 || max_cycles > i32::MAX as u64 {
            return Err(format!("Ara 的 max_cycles 不得超过 {}", i32::MAX));
        }
        if load_window[0] != 0x8000_0000
            || load_window[0] >= load_window[1]
            || load_window[0].checked_add(harness.ram_size).is_none_or(|end| end < load_window[1])
            || harness.exit_address % 8 != 0
            || max_cycles == 0
            || timeout == 0
        {
            return Err("Ara 的装载窗口、退出地址或运行限额无效".into());
        }
        Ok(Self {
            config,
            load_window,
            ram_size: harness.ram_size,
            exit_address: harness.exit_address,
            vlen_bits: harness.vlen_bits,
            spike_isa: format!("rv64gcv_zfh_zvfh_zvl{}b", harness.vlen_bits),
            max_cycles,
            timeout: Duration::from_secs(timeout),
        })
    }

    fn elf_image(&self, artifact: &BuiltArtifact) -> Result<(Vec<u8>, usize), String> {
        let symbol = |name: &str| artifact.symbols.get(name).copied().ok_or_else(|| format!("Ara ELF 缺少符号 {name}"));
        let tohost = symbol("tohost")?;
        let fromhost = symbol("fromhost")?;
        let bytes = fs::read(&artifact.elf).map_err(|e| format!("读取 Ara ELF 失败：{e}"))?;
        let elf = Elf::parse(&bytes).map_err(|e| format!("解析 Ara ELF 失败：{e}"))?;
        let [base, end] = self.load_window;
        if !elf.is_64
            || !elf.little_endian
            || elf.header.e_machine != header::EM_RISCV
            || elf.header.e_type != header::ET_EXEC
            || elf.entry != base
            || symbol("_start")? != base
            || elf.program_headers.iter().any(|segment| matches!(segment.p_type, ph::PT_DYNAMIC | ph::PT_INTERP))
        {
            return Err("Ara ELF 必须是入口位于装载窗口起点的静态小端 RISC-V ELF64".into());
        }
        let mut loads = elf.program_headers.iter().filter(|segment| segment.p_type == ph::PT_LOAD).collect::<Vec<_>>();
        if loads.iter().filter(|segment| segment.p_filesz != 0).map(|segment| segment.p_paddr).min() != Some(base)
            || loads.iter().any(|segment| {
                segment.p_vaddr != segment.p_paddr
                    || segment.p_paddr < base
                    || segment.p_paddr.checked_add(segment.p_memsz).is_none_or(|limit| limit > end)
                    || segment.p_filesz > segment.p_memsz
                    || segment.p_offset.checked_add(segment.p_filesz).is_none_or(|limit| limit > bytes.len() as u64)
            })
        {
            return Err("Ara ELF 的 PT_LOAD 段超出装载窗口或文件范围".into());
        }
        loads.sort_unstable_by_key(|segment| segment.p_paddr);
        let mut previous_end = base;
        for segment in loads.iter().filter(|segment| segment.p_memsz != 0) {
            if segment.p_paddr < previous_end {
                return Err("Ara ELF 的 PT_LOAD 内存区间重叠".into());
            }
            previous_end = segment.p_paddr + segment.p_memsz;
        }
        let file_offset = |address: u64, size: u64, flags: u32| {
            let limit = address.checked_add(size)?;
            loads.iter().find_map(|segment| {
                (segment.p_flags & flags == flags
                    && address >= segment.p_vaddr
                    && limit <= segment.p_vaddr + segment.p_filesz)
                    .then(|| (segment.p_offset + (address - segment.p_vaddr)) as usize)
            })
        };
        let stack_bottom = symbol("_stack_bottom")?;
        let stack_top = symbol("_stack_top")?;
        if stack_bottom % 16 != 0
            || stack_bottom.checked_add(4096) != Some(stack_top)
            || stack_top > tohost
            || !loads.iter().any(|segment| {
                segment.is_write()
                    && stack_bottom >= segment.p_vaddr + segment.p_filesz
                    && stack_top <= segment.p_vaddr + segment.p_memsz
            })
        {
            return Err("Ara ELF 的栈必须位于可写的 NOLOAD 区域".into());
        }
        let mailbox = file_offset(tohost, 16, ph::PF_W).ok_or("Ara ELF 的 tohost/fromhost 不在可写文件装载段")?;
        if tohost % 16 != 0 || tohost.checked_add(8) != Some(fromhost) || bytes[mailbox..mailbox + 16] != [0; 16] {
            return Err("Ara ELF 的 tohost/fromhost 对齐、间距或初值错误".into());
        }
        let target = symbol("exit_target")?;
        let selector = file_offset(target, 1, ph::PF_W).ok_or("Ara ELF 的退出选择字节不在可写文件装载段")?;
        if loads
            .iter()
            .filter(|segment| (segment.p_offset..segment.p_offset + segment.p_filesz).contains(&(selector as u64)))
            .count()
            > 1
        {
            return Err("Ara ELF 的退出选择字节文件偏移被多个 PT_LOAD 映射".into());
        }
        if target >= stack_bottom || bytes[selector] != 0 {
            return Err("Ara ELF 的退出选择字节位置或初值错误".into());
        }
        Ok((bytes, selector))
    }
}

impl RegisteredRunner for AraRunner {
    const KEY: &'static str = "ara";

    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        Self::new(config, overrides)
    }
}

impl PlatformRunner for AraRunner {
    fn supported_feedback(&self) -> Vec<&'static str> {
        let mut channels = vec!["dut_native_perf"];
        if self.config.dut.verilator_coverage {
            channels.push("verilator_cov");
        }
        channels
    }

    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        let sys = case.riscv();
        if sys.privilege != Privilege::Machine
            || sys.satp != 0
            || sys.status & (1 << 17) != 0
            || !sys.pmp_entries.is_empty()
            || matches!(
                case.expected,
                ExpectedOutcome::Retired { post_privilege: Privilege::Supervisor | Privilege::User, .. }
            )
        {
            return Err(CaseGenerationError::UnobservableState("Ara 仅支持机器态、Bare 与无 PMP".into()));
        }

        let harness = riscv::prepare(case, EntryMode::Mprv, Some(self.vlen_bits), false)?;
        Ok(htif::prepare(case, harness, htif::Exit::Ara(self.exit_address)))
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        htif::verify(artifact, case, EntryMode::Mprv)?;
        self.elf_image(artifact).map(|_| ())
    }

    fn execute(
        &self,
        sample: &Sample,
        case: &GeneratedCase,
        artifact: &BuiltArtifact,
        directory: &Path,
        request: ExecutionRequest<'_>,
    ) -> ExecutionResult {
        let feedback = request.feedback;
        htif::execute(&self.config, sample, case, request, self.timeout, || {
            let mut coverage_file = None;
            let directory = directory.canonicalize().map_err(|e| e.to_string())?;
            let ara_dir = directory.join("ara");
            let spike_dir = directory.join("spike");
            fs::create_dir(&ara_dir).and_then(|_| fs::create_dir(&spike_dir)).map_err(|e| e.to_string())?;
            let (mut image, selector) = self.elf_image(artifact)?;
            let elf_sha256 = format!("{:x}", Sha256::digest(&image));
            fs::write(ara_dir.join("program.elf"), &image).map_err(|e| e.to_string())?;
            // Spike 只需要改变可加载的选择字节，指令、数据与所有符号地址保持一致。
            image[selector] = 1;
            let spike_elf = spike_dir.join("program.elf");
            fs::write(&spike_elf, image).map_err(|e| e.to_string())?;
            let mut ara = Command::new(&self.config.dut.executable);
            ara.arg("-c").arg(self.max_cycles.to_string()).arg("-l").arg("ram,program.elf,elf");
            if self.config.dut.verilator_coverage && feedback.enabled("verilator_cov") {
                let path = ara_dir.join("coverage.dat");
                ara.env("ARA_COVERAGE_FILE", &path);
                coverage_file = Some(path);
            } else {
                ara.env_remove("ARA_COVERAGE_FILE");
            }
            let mut spike = Command::new(&self.config.reference.executable);
            spike
                .arg(format!("--isa={}", self.spike_isa))
                .arg("--pmpregions=0")
                .arg(format!("-m{:#x}:{:#x}", self.load_window[0], self.ram_size))
                .arg(spike_elf);

            Ok(htif::Commands {
                dut: ara,
                spike,
                dut_dir: ara_dir,
                spike_dir,
                elf_sha256,
                coverage_file,
                exit: htif::Exit::Ara(self.exit_address),
            })
        })
    }
}

#[cfg(test)]
mod tests;
