//! 平台执行器的公共接口与外部工具。
pub mod ara;
pub(in crate::isarch::fuzz) mod process;
pub(super) mod xiangshan;

use super::{CliOverrides, PlatformConfig};
pub use crate::isarch::fuzz::difftest::ExecutionResult;
use crate::isarch::fuzz::FeedbackSelection;
use crate::isarch::isa::LoweredCase;
use isla_lib::config::Toolchain;
use isla_lib::executor::samples::Sample;
use serde::Serialize;
use std::{
    collections::BTreeMap,
    fs::File,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{atomic::AtomicBool, Arc},
    time::Duration,
};

pub struct ExecutionRequest<'a> {
    pub submit_index: usize,
    pub stop: &'a AtomicBool,
    pub feedback: &'a FeedbackSelection,
}

pub trait PlatformRunner: Send + Sync {
    fn supported_feedback(&self) -> Vec<&'static str> {
        Vec::new()
    }
    fn emit_case(&self, case: &LoweredCase) -> Result<PreparedCase, String>;
    fn verify_elf(&self, artifact: &BuiltArtifact) -> Result<(), String>;
    fn execute(
        &self,
        sample: &Sample,
        case: &LoweredCase,
        artifact: &BuiltArtifact,
        directory: &Path,
        request: ExecutionRequest<'_>,
    ) -> ExecutionResult;
}

pub trait RegisteredRunner: PlatformRunner + Sized + 'static {
    const KEY: &'static str;
    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String>;
}

pub struct PreparedCase {
    pub assembly: String,
    pub linker: String,
    pub linker_name: &'static str,
    pub gcc_flags: &'static [&'static str],
}

#[derive(Debug, Serialize)]
pub struct BuiltArtifact {
    pub elf: PathBuf,
    pub symbols: BTreeMap<String, u64>,
    pub build_command: Vec<String>,
    #[serde(skip)]
    pub disassembly: String,
}

#[derive(Debug)]
pub(super) enum BuildTools {
    Gcc(PathBuf),
    Separate(Toolchain),
}

fn command_line(command: &Command) -> Vec<String> {
    std::iter::once(command.get_program())
        .chain(command.get_args())
        .map(|arg| arg.to_string_lossy().into_owned())
        .collect()
}

fn tool_output(
    command: &mut Command,
    output: &Path,
    stop: Option<&AtomicBool>,
) -> Result<(i64, Vec<u8>, Vec<u8>), String> {
    let stdout = output.join(".tool-stdout");
    let stderr = output.join(".tool-stderr");
    command
        .stdin(Stdio::null())
        .stdout(File::create(&stdout).map_err(|error| error.to_string())?)
        .stderr(File::create(&stderr).map_err(|error| error.to_string())?);
    // 写入普通文件，工具产生大量诊断时也能持续检查停止信号。
    let result = process::run_command(command, stop, Duration::MAX);
    let read = || {
        let status = result?;
        if status.cancelled {
            return Err("cancelled".into());
        }
        Ok((
            status.code().expect("构建工具必须带退出状态"),
            std::fs::read(&stdout).map_err(|error| error.to_string())?,
            std::fs::read(&stderr).map_err(|error| error.to_string())?,
        ))
    };
    let result = read();
    std::fs::remove_file(stdout).map_err(|error| error.to_string())?;
    std::fs::remove_file(stderr).map_err(|error| error.to_string())?;
    result
}

fn compile(command: &mut Command, log: &mut String, output: &Path, stop: Option<&AtomicBool>) -> Result<(), String> {
    let (status, stdout, stderr) = tool_output(command, output, stop)?;
    log.push_str(&String::from_utf8_lossy(&stdout));
    log.push_str(&String::from_utf8_lossy(&stderr));
    std::fs::write(output.join("build.log"), &log).map_err(|error| error.to_string())?;
    if status != 0 {
        return Err(format!("编译失败：{status}\n{log}"));
    }
    Ok(())
}

pub(super) fn build_elf(
    prepared: &PreparedCase,
    tools: &BuildTools,
    output: &Path,
    stop: Option<&AtomicBool>,
) -> Result<BuiltArtifact, String> {
    let assembly = output.join("program.S");
    let linker = output.join(prepared.linker_name);
    let elf = output.join("program.elf");
    std::fs::write(&assembly, &prepared.assembly).map_err(|error| error.to_string())?;
    std::fs::write(&linker, &prepared.linker).map_err(|error| error.to_string())?;
    let mut log = String::new();
    let (mut nm, mut objdump, mut build) = match tools {
        BuildTools::Gcc(compiler) => {
            let name = compiler.to_str().ok_or("编译器路径必须为 UTF-8")?;
            let prefix = name.strip_suffix("gcc").ok_or("编译器名必须以 gcc 结尾，以定位配套 nm/objdump")?;
            let mut build = Command::new(compiler);
            build
                .args(prepared.gcc_flags)
                .arg(format!("-Wl,-T,{}", linker.display()))
                .arg("-Wl,-e,_start")
                .arg("-o")
                .arg(&elf)
                .arg(&assembly);
            (Command::new(format!("{prefix}nm")), Command::new(format!("{prefix}objdump")), build)
        }
        BuildTools::Separate(tools) => {
            let object = output.join("program.o");
            let mut assembler = tools.assembler.command("差分汇编")?;
            assembler.arg("-o").arg(&object).arg(&assembly);
            compile(&mut assembler, &mut log, output, stop)?;
            let mut linker_command = tools.linker.command("差分链接")?;
            linker_command.arg("-T").arg(&linker).arg("-o").arg(&elf).arg(&object);
            (tools.nm.command("差分 ELF 符号检查")?, tools.objdump.command("差分 ELF 反汇编")?, linker_command)
        }
    };
    let build_command = command_line(&build);
    compile(&mut build, &mut log, output, stop)?;
    let (status, nm, stderr) = tool_output(nm.arg("-n").arg(&elf), output, stop)?;
    if status != 0 {
        return Err(format!("nm 失败：{}", String::from_utf8_lossy(&stderr)));
    }
    let nm = String::from_utf8(nm).map_err(|error| error.to_string())?;
    std::fs::write(output.join("symbols.txt"), &nm).map_err(|error| error.to_string())?;
    let mut symbols = BTreeMap::new();
    for line in nm.lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        if fields.len() == 3 {
            let address = u64::from_str_radix(fields[0], 16).map_err(|error| error.to_string())?;
            if symbols.insert(fields[2].to_owned(), address).is_some() {
                return Err("出口静态检查：重复符号".into());
            }
        }
    }
    let (status, disassembly, stderr) = tool_output(objdump.args(["-d", "-M", "no-aliases"]).arg(&elf), output, stop)?;
    if status != 0 {
        return Err(format!("objdump 失败：{}", String::from_utf8_lossy(&stderr)));
    }
    let disassembly = String::from_utf8(disassembly).map_err(|error| error.to_string())?;
    std::fs::write(output.join("objdump.txt"), &disassembly).map_err(|error| error.to_string())?;
    Ok(BuiltArtifact { elf, symbols, build_command, disassembly })
}

pub(in crate::isarch::fuzz) mod feedback;
