//! 平台执行器的公共接口与外部工具。
pub mod ara;
pub mod chipyard;
pub mod cva6;
mod elf;
pub mod ibex;
pub(in crate::isarch::fuzz) mod process;
pub(in crate::isarch) mod riscv;
mod spike;
pub mod testbench_server;
pub mod vexiiriscv;
pub mod vexiiriscv_testbench_server;
pub mod vexriscv;
pub(in crate::isarch::fuzz) mod xiangshan;

use super::{CliOverrides, PlatformConfig};
pub use crate::isarch::fuzz::difftest::ExecutionResult;
use crate::isarch::fuzz::FeedbackSelection;
use crate::isarch::isa::{CaseGenerationError, GeneratedCase};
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
    fn mismatch_predicates(&self) -> Vec<super::MismatchPredicate> {
        Vec::new()
    }

    fn supported_feedback(&self) -> Vec<&'static str> {
        Vec::new()
    }

    fn entry_mode_label(&self, _case: &GeneratedCase) -> Option<&'static str> {
        None
    }

    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError>;
    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String>;
    fn execute(
        &self,
        sample: &Sample,
        case: &GeneratedCase,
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
    pub elf_sha256: String,
    pub symbols: BTreeMap<String, u64>,
    pub build_command: Vec<String>,
}

#[derive(Debug)]
pub(in crate::isarch::fuzz) enum BuildTools {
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

pub(in crate::isarch::fuzz) fn build_elf(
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
    let mut build = match tools {
        BuildTools::Gcc(compiler) => {
            let mut build = Command::new(compiler);
            build
                .args(prepared.gcc_flags)
                .arg(format!("-Wl,-T,{}", linker.display()))
                .arg("-Wl,-e,_start")
                .arg("-o")
                .arg(&elf)
                .arg(&assembly);
            build
        }
        BuildTools::Separate(tools) => {
            let object = output.join("program.o");
            let mut assembler = tools.assembler.command("差分汇编")?;
            assembler.arg("-o").arg(&object).arg(&assembly);
            compile(&mut assembler, &mut log, output, stop)?;
            let mut linker_command = tools.linker.command("差分链接")?;
            linker_command.arg("-T").arg(&linker).arg("-o").arg(&elf).arg(&object);
            linker_command
        }
    };
    let build_command = command_line(&build);
    compile(&mut build, &mut log, output, stop)?;
    let elf_bytes = std::fs::read(&elf).map_err(|error| error.to_string())?;
    let elf_sha256 = {
        use sha2::{Digest, Sha256};
        let mut digest = Sha256::new();
        digest.input(&elf_bytes);
        format!("{:x}", digest.result())
    };
    let parsed = goblin::elf::Elf::parse(&elf_bytes).map_err(|error| format!("ELF 符号解析失败：{error}"))?;
    let mut symbols = BTreeMap::new();
    for sym in parsed.syms.iter() {
        if sym.st_shndx == goblin::elf::section_header::SHN_UNDEF as usize
            || matches!(sym.st_type(), goblin::elf::sym::STT_FILE | goblin::elf::sym::STT_SECTION)
        {
            continue;
        }
        let Some(name) = parsed.strtab.get_at(sym.st_name) else {
            continue;
        };
        if name.is_empty() || name.starts_with('$') {
            continue;
        }
        if symbols.insert(name.to_owned(), sym.st_value).is_some() {
            return Err("出口静态检查：重复符号".into());
        }
    }
    Ok(BuiltArtifact { elf, elf_sha256, symbols, build_command })
}

pub(in crate::isarch::fuzz) mod feedback;
