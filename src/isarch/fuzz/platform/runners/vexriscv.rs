//! VexRiscv 上游回归仿真器的 RUN_HEX 装载与串口。
use super::{
    spike::{check_bare_privileges, serial_exit, Backend, Dut, SpikeRunner},
    RegisteredRunner,
};
use crate::isarch::fuzz::platform::{CliOverrides, PlatformConfig};
use crate::isarch::isa::{CaseGenerationError, GeneratedCase};
use std::{
    path::{Path, PathBuf},
    process::Command,
    sync::{atomic::AtomicBool, Arc},
};

pub struct VexRiscv {
    objcopy: PathBuf,
}
pub type VexRiscvRunner = SpikeRunner<VexRiscv>;

impl RegisteredRunner for VexRiscvRunner {
    const KEY: &'static str = "vexriscv";
    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        // 与 build_elf 选择同一套工具，保留用户指定的目录和交叉编译前缀。
        let (tool, suffix) = match &overrides.compiler {
            Some(compiler) => (compiler.clone(), "gcc"),
            None => {
                (config.toolchain(overrides.toolchain.as_deref())?.nm.executable.ok_or("VexRiscv 缺少 nm 配置")?, "nm")
            }
        };
        let prefix = tool
            .to_str()
            .and_then(|name| name.strip_suffix(suffix))
            .ok_or_else(|| format!("无法从 {} 推导配套的 objcopy", tool.display()))?;
        let dut = VexRiscv { objcopy: format!("{prefix}objcopy").into() };
        Self::rv32(config, overrides, dut, 0x8000_0000)
    }
}

impl Dut for VexRiscv {
    const LINKER_NAME: &'static str = "rv32.ld";
    const XLEN: usize = 32;
    const PUTC: u64 = 0xf00fff00;
    const SPIKE_PRIV: Option<&'static str> = Some("m");
    // 上游回归仿真器在 RUN_HEX 模式下打印 "SUCCESS run" 后直接 exit(0)，
    // 不输出任何真实周期或性能计数，因此保持 NATIVE_PERF = false，严禁伪造周期数。
    const NATIVE_PERF: bool = false;
    fn backend(&self) -> Backend {
        Backend::VexRiscv
    }
    fn check_case(
        &self,
        case: &GeneratedCase,
        load_window: [u64; 2],
        ram_size: u64,
    ) -> Result<(), CaseGenerationError> {
        check_bare_privileges(case, "VexRiscv", false)?;
        // DBusSimplePlugin 未启用 catchAccessFault，窗口外可能是普通存储或仿真控制端口。
        // 即使 Sail 预期陷入，也不能让载荷在 DUT 上访问这些地址。
        if let Some(access) = case.riscv().scalar_access {
            if access.va < load_window[0]
                || access.va + access.width > load_window[0] + ram_size
                || !case.riscv().replay.ram_range(access.va, access.width)
            {
                return Err(CaseGenerationError::OutsideCommonRam(access.va));
            }
        }
        Ok(())
    }

    fn exit(&self) -> String {
        serial_exit(Self::PUTC as u32, 32, 0)
    }
    fn prepare(&self, _: &mut Command, directory: &Path, stop: &AtomicBool) -> Result<(), String> {
        let mut objcopy = Command::new(&self.objcopy);
        // 沿用编译时的工作目录，使相对工具路径仍然有效。
        objcopy.args(["-O", "ihex"]).arg(directory.join("program.elf")).arg(directory.join("program.hex"));
        let (status, _, stderr) = super::tool_output(&mut objcopy, directory, Some(stop))?;
        if status != 0 {
            return Err(format!("VexRiscv 转换 Intel HEX 失败：{}", String::from_utf8_lossy(&stderr)));
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn vexriscv_requires_one_exit_and_clean_completion() {
    use super::spike::{decode_exit, Failure, Outcome};
    let log = "ISLA=0040\nSUCCESS run\n";
    assert_eq!(decode_exit(log, "", 0, Backend::VexRiscv, None), Outcome::Observed { code: 64, failed_check: None });
    assert_eq!(
        decode_exit("ISLA=4440\nSUCCESS run\n", "", 0, Backend::VexRiscv, None),
        Outcome::Observed { code: 64, failed_check: Some("rd") }
    );
    for invalid in ["ISLA=0040\n", "ISLA=0040\nISLA=0040\nSUCCESS run\n", "ISLA=FFFF\nSUCCESS run\n"] {
        assert_eq!(decode_exit(invalid, "", 0, Backend::VexRiscv, None), Outcome::Unobserved(Failure::InvalidExit));
    }
}

#[cfg(test)]
#[test]
fn vexriscv_uses_selected_toolchain_prefix() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv32_vexriscv.toml");
    let mut config = PlatformConfig::load(&path, None).unwrap().unwrap();
    let tools = config.architecture["toolchain"].as_array_mut().unwrap();
    let mut selected = tools[0].clone();
    selected["name"] = "custom".into();
    selected["nm"] = "/opt/custom/bin/rv32-nm".into();
    tools.push(selected);
    let overrides = CliOverrides { toolchain: Some("custom".into()), ..Default::default() };
    let runner = VexRiscvRunner::from_config(Arc::new(config), &overrides).unwrap();
    assert_eq!(runner.dut.objcopy, Path::new("/opt/custom/bin/rv32-objcopy"));
}

#[cfg(test)]
#[test]
fn vexriscv_does_not_claim_dut_native_perf() {
    use super::PlatformRunner;
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv32_vexriscv.toml");
    let config = PlatformConfig::load(&path, None).unwrap().unwrap();
    let runner = VexRiscvRunner::from_config(Arc::new(config), &CliOverrides::default()).unwrap();
    assert!(!runner.supported_feedback().contains(&"dut_native_perf"));
    let (counters, gauges) = super::feedback::parse_perf("BOOT\n\nISLA=0040\nSUCCESS run\n");
    assert!(counters.is_empty() && gauges.is_empty());
}
