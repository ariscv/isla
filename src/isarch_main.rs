// BSD 2-Clause License
//
// Copyright (c) 2025
//
// All rights reserved.
//
// Redistribution and use in source and binary forms, with or without
// modification, are permitted provided that the following conditions are
// met:
//
// 1. Redistributions of source code must retain the above copyright
// notice, this list of conditions and the following disclaimer.
//
// 2. Redistributions in binary form must reproduce the above copyright
// notice, this list of conditions and the following disclaimer in the
// documentation and/or other materials provided with the distribution.
//
// THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
// "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
// LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
// A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
// HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
// SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
// LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
// DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
// THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
// (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
// OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

//! CLI tool for exploring RISC-V instruction execution through symbolic execution.
//!
//! This tool provides commands:
//! - `list-instructions`: List all available instructions in the architecture
//! - `tree <instruction>`: Show the execution path tree for an instruction
//! - `solve-state [--clause|--extension|--instruction-name|--all]`: Solve for concrete ISA state values

use sha2::{Digest, Sha256};
use std::fs;
use std::process::exit;
use std::time::Duration;

use isla_lib::bitvector::b129::B129;
use isla_lib::bitvector::BV;
use isla_lib::init::{try_initialize_architecture, InitArchWithConfig};
use isla_lib::ir::{set_global_shared_state, AssertionMode, Bindings, SharedState};
use isla_lib::log;
mod opts;
use isla::isarch;
use isla::isarch::target::{Target, RV32, RV64};
use opts::CommonOpts;

/// isarch 支持的子命令
#[derive(Debug, PartialEq)]
enum Subcommand {
    /// 列出所有可用指令
    ListInstructions,
    /// 显示指令执行路径树
    Tree { instruction: String },
    /// 离线路径缓存导出。
    ExportDag { output: std::path::PathBuf },
    /// 离线 ELF 重放与逐 ELF DAG Guard-Arm 打标器。
    ReplayDagCov,
    /// 复用 solve-state 的探索条件，常驻判定或回放变异记录。
    Fuzz { clauses: Vec<String>, extensions: Vec<String>, instruction_names: Vec<String>, run_all: bool },
    /// 求解具体 ISA 状态值，支持通过 clause/扩展/指令名筛选。
    SolveState { clauses: Vec<String>, extensions: Vec<String>, instruction_names: Vec<String>, run_all: bool },
}

fn resolve_export_dag_cache_dir(
    roots: &[std::path::PathBuf],
    encoding: isarch::path_cache::Encoding,
) -> Result<std::path::PathBuf, String> {
    let dirs = isarch::path_cache::discover_cache_dirs(roots, encoding)
        .map_err(|error| format!("路径缓存发现失败：{error}"))?;
    if dirs.len() != 1 {
        return Err(format!(
            "错误：export-dag 仅支持单个路径缓存目录，但共发现 {} 个缓存目录；请指定单一叶子缓存目录",
            dirs.len()
        ));
    }
    Ok(dirs.into_iter().next().unwrap())
}

/// 从命令行参数解析子命令
fn parse_subcommand(matches: &getopts::Matches) -> Result<Subcommand, String> {
    if matches.free.is_empty() {
        return Err("未指定子命令".to_string());
    }
    match matches.free[0].as_str() {
        "list-instructions" => Ok(Subcommand::ListInstructions),
        "tree" => {
            if matches.free.len() < 2 {
                return Err("'tree' 命令需要指定指令参数".to_string());
            }
            Ok(Subcommand::Tree { instruction: matches.free[1].clone() })
        }
        "export-dag" => {
            if matches.free.len() != 2 || !matches.opt_present("path-cache-read") {
                return Err(
                    "用法：isarch export-dag <新目录> --path-cache-read <缓存目录> [--path-cache-encoding bin]".into(),
                );
            }
            Ok(Subcommand::ExportDag { output: matches.free[1].clone().into() })
        }
        "replay-dag-cov" => {
            if !matches.opt_present("path-cache-read")
                || !matches.opt_present("replay-manifest")
                || !matches.opt_present("replay-output")
            {
                return Err(
                    "用法：isarch -A <ir> -C <toml> --path-cache-read <缓存目录> --replay-manifest <清单> --replay-output <jsonl> [--interval <secs>] [--spike <path>] replay-dag-cov"
                        .into(),
                );
            }
            if matches.opt_defined("filter-model-exception") && matches.opt_present("filter-model-exception") {
                return Err(
                    "replay-dag-cov 不支持 --filter-model-exception（路径缓存已在探索阶段固化，离线重放不做二次异常过滤）"
                        .into(),
                );
            }
            if matches.opt_defined("replay-timeseries-output")
                && matches.opt_present("replay-timeseries-output")
                && !(matches.opt_defined("interval") && matches.opt_present("interval"))
            {
                return Err("指定 --replay-timeseries-output 时必须同时指定 --interval <secs>".into());
            }
            Ok(Subcommand::ReplayDagCov)
        }
        "solve-state" | "fuzz" => {
            let clauses = matches.opt_strs("clause");
            let extensions = matches.opt_strs("extension");
            let instruction_names = matches.opt_strs("instruction-name");
            let run_all = matches.opt_present("all");
            if matches.free[0] == "fuzz" {
                Ok(Subcommand::Fuzz { clauses, extensions, instruction_names, run_all })
            } else {
                Ok(Subcommand::SolveState { clauses, extensions, instruction_names, run_all })
            }
        }
        other => Err(format!("未知命令 '{}'", other)),
    }
}

fn main() {
    // 调试构建的 worker 会展开栈。路径策略要求整个命令立即失败，不能等待其他 worker。
    let print_panic = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |panic| {
        print_panic(panic);
        if panic.payload().downcast_ref::<String>().is_some_and(|message| {
            message.starts_with(isla_lib::executor::stats::solver_failures::PATH_LIMIT_PANIC_PREFIX)
                || message.starts_with(isla_lib::smt::SMT_TIMEOUT_PANIC_PREFIX)
        }) {
            exit(101);
        }
    }));
    let code = isla_main();
    if !OFFLINE_NO_Z3_MODE.load(std::sync::atomic::Ordering::Relaxed) {
        unsafe { isla_lib::smt::finalize_solver() };
    }
    exit(code)
}

fn print_usage(opts: &getopts::Options, code: i32) -> ! {
    let brief = "用法：isarch [选项] <子命令> [参数]\n\
                 子命令：\n\
                   list-instructions   列出可用指令\n\
                   tree <instruction>  显示指令路径树\n\
                   export-dag <目录>   用 --path-cache-read 指定离线缓存并导出 DAG\n\
                   replay-dag-cov      离线重放 ELF 列表并输出逐 ELF DAG Guard-Arm JSONL\n\
                   solve-state         求解具体 ISA 状态\n\
                   fuzz                路径引导变异、常驻判定与变异记录回放\n\
                 solve-state / fuzz 共用筛选参数：\n\
                   --clause <name>             指定 clause，可重复\n\
                   --extension <ext>           指定扩展，可重复\n\
                   --instruction-name <name>   指定汇编指令名，可重复\n\
                   --all                       执行全部 clause\n\
                 选项：\n";
    eprintln!("fuzz 与 solve-state 共用全部探索参数，必须保留原 J1 的 IR、配置、指令和前态。");
    eprintln!("用法：isarch [探索参数] --fuzz-mode judge-only --fuzz-scenario ID --fuzz-corpus samples.jsonl --fuzz-inputs mutants.jsonl --fuzz-output /绝对路径/新目录 fuzz --clause STORE");
    eprintln!("回放：将模式改为 replay-log，指定 --fuzz-mutations mutations.json；原始输入由同目录 judge-batches.json 定位，也可指定 --fuzz-inputs。");
    eprintln!(
        "campaign：--fuzz-budget 2000 --fuzz-control-percent 0；形态 A 固定类换取值，形态 B 选择同一路径的邻近类。"
    );
    eprintln!("先认证 corpus，变异体使用快档；--fuzz-certify-all 供认证对拍。探索后导出 dag/；--executor difftest 连接 Python worker，默认 8 路 emu。");
    eprintln!(
        r#"配置枚举符号前态：-C TOML 的 [symbolic_registers] 中写 cur_privilege = {{ allowed = ["User", "Supervisor", "Machine"] }}；固定编码译码借用首项，执行保留完整集合。"#
    );
    eprintln!("allowed 必须是该枚举的非空、不重复成员名集合，不能与位约束混用；与 --prestate 或 registers.defaults 同名仍报错。");
    // 解析诊断原型参数，公共帮助只展示常规选项。
    for line in opts.usage(brief).lines().filter(|line| !line.contains("--judge-resident")) {
        eprintln!("{line}");
    }
    exit(code)
}

/* fn cmd_list_instructions<B: isla_lib::bitvector::BV>(
    matches: getopts::Matches,
    shared_state: &&isla_lib::ir::SharedState<B>,
    regs: &isla_lib::register::RegisterBindings<B>,
    lets: &Bindings<B>,
    iarch_config: isla_lib::init::InitArchWithConfig<B>,
    source_path: Option<std::path::PathBuf>,
) -> i32 {
    use isarch;

    log!(log::VERBOSE, &format!("Building instruction dictionary..."));

    match isarch::build_instruction_dict::<B129>(&[], &shared_state.symtab) {
        Ok(instructions) => {
            if instructions.is_empty() {
                eprintln!("警告: 未找到任何指令");
                eprintln!("这可能是由于 IR 文件格式不匹配或解析逻辑需要调整");
                return 1;
            }

            println!("可用指令 ({} 条):", instructions.len());
            println!();

            let mut names: Vec<_> = instructions.keys().collect();
            names.sort();

            for name in names {
                let info = &instructions[name];
                println!("  {} ({})", name, info.encoded_name);
            }

            0
        }
        Err(e) => {
            eprintln!("错误: 构建指令字典失败: {}", e);
            1
        }
    }
} */

#[allow(dead_code)]
fn cmd_tree<B: isla_lib::bitvector::BV>(
    matches: getopts::Matches,
    _: &&isla_lib::ir::SharedState<B>,
    _: &isla_lib::register::RegisterBindings<B>,
    _: &Bindings<B>,
    _: isla_lib::init::InitArchWithConfig<B>,
    _: Option<std::path::PathBuf>,
) -> i32 {
    let instruction = &matches.free[1];
    matches.opt_present("graphviz");

    log!(log::VERBOSE, &format!("Analyzing instruction: {}", instruction));

    // Execute symbolic execution to build execution tree
    /* match isarch::execute_instruction_tree::<B>(instruction, shared_state, regs, lets) {
           Ok(result) => {
               if graphviz {
                   // Generate Graphviz DOT output
                   let dot_output = isarch::format_tree_graphviz(&result);

                   // Create output directory
                   if let Err(e) = create_dir_all("out") {
                       eprintln!("错误: 无法创建 out 目录: {}", e);
                       return 1;
                   }

                   // Write DOT file
                   let dot_filename = format!("out/{}.dot", instruction);
                   if let Err(e) = std::fs::File::create(&dot_filename)
                       .and_then(|mut f| f.write_all(dot_output.as_bytes()))
                   {
                       eprintln!("错误: 无法写入 DOT 文件 {}: {}", dot_filename, e);
                       return 1;
                   }
                   println!("DOT 文件已保存到: {}", dot_filename);

                   // Generate PNG using dot command
                   let png_filename = format!("out/{}.png", instruction);
                   match Command::new("dot")
                       .arg("-Tpng")
                       .arg(&dot_filename)
                       .arg("-o")
                       .arg(&png_filename)
                       .output()
                   {
                       Ok(output) => {
                           if output.status.success() {
                               println!("图片已保存到: {}", png_filename);
                           } else {
                               eprintln!("警告: dot 命令执行失败: {}", String::from_utf8_lossy(&output.stderr));
                           }
                       }
                       Err(e) => {
                           eprintln!("警告: 无法执行 dot 命令生成图片: {}", e);
                           eprintln!("请安装 graphviz: apt install graphviz");
                       }
                   }

                   // Also print DOT to stdout
                   println!("\n--- DOT 输出 ---\n");
                   println!("{}", dot_output);
               } else {
                   println!("{}", isarch::format_tree_ascii(&result));
               }
               0
           }
           Err(e) => {
               eprintln!("错误: 符号执行失败: {:?}", e);
               1
           }
       }
    */
    0
}

#[allow(dead_code)]
fn cmd_solve_state<B: isla_lib::bitvector::BV>(
    matches: getopts::Matches,
    _: &isla_lib::init::Initialized<B>,
    _: Vec<isla_lib::ir::Def<isla_lib::ir::Name, B>>,
    _: isla_lib::config::ISAConfig<B>,
    _: Option<std::path::PathBuf>,
) -> i32 {
    let instruction = &matches.free[1];
    matches.opt_present("init-isa-with-config");

    log!(log::VERBOSE, &format!("Solving state for instruction: {}", instruction));

    // TODO: Implement symbolic execution and solving
    eprintln!("警告: 'solve-state' 命令尚未实现");
    eprintln!("这需要实现符号执行引擎和 Z3 约束求解");

    0
}

fn detect_xlen<B: BV>(shared_state: &SharedState<B>, lets: &Bindings<B>) -> u32 {
    let xlen_name = shared_state.symtab.lookup("zxlen");
    match lets.get(&xlen_name) {
        Some(isla_lib::ir::UVal::Init(isla_lib::ir::Val::I64(n))) => *n as u32,
        Some(isla_lib::ir::UVal::Init(isla_lib::ir::Val::I128(n))) => *n as u32,
        _ => panic!("unexpected xlen in lets: {:?}", lets.get(&xlen_name)),
    }
}

fn parse_timeout_seconds(value: Option<&str>) -> Result<Option<u64>, String> {
    let Some(value) = value else {
        return Ok(None);
    };
    let value = value.trim();
    if value.is_empty() {
        return Err("--timeout 不能为空".to_string());
    }

    let (number, multiplier): (&str, u64) = match value.as_bytes().last().unwrap() {
        b's' | b'S' => (&value[..value.len() - 1], 1),
        b'm' | b'M' => (&value[..value.len() - 1], 60),
        b'h' | b'H' => (&value[..value.len() - 1], 60 * 60),
        b'0'..=b'9' => (value, 1),
        unit => return Err(format!("--timeout 不支持单位 '{}': 使用纯数字秒数，或后缀 s/m/h", *unit as char)),
    };

    if number.is_empty() {
        return Err("--timeout 缺少数值".to_string());
    }
    if !number.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(format!("--timeout 数值必须是非负整数: {}", value));
    }

    let seconds = number.parse::<u64>().map_err(|error| format!("Failed to parse --timeout: {}", error))?;
    seconds.checked_mul(multiplier).map(Some).ok_or_else(|| format!("--timeout 超出 u64 秒范围: {}", value))
}

fn parse_duration_arg(flag: &str, value: Option<&str>, allow_milliseconds: bool) -> Result<Option<Duration>, String> {
    let Some(value) = value else {
        return Ok(None);
    };
    let value = value.trim();
    if value.is_empty() {
        return Err(format!("{} 不能为空", flag));
    }

    let (number, unit) = if let Some(number) = value.strip_suffix("ms").or_else(|| value.strip_suffix("MS")) {
        if !allow_milliseconds {
            return Err(format!("{} 不支持 ms 单位", flag));
        }
        (number, "ms")
    } else if let Some(number) = value.strip_suffix('s').or_else(|| value.strip_suffix('S')) {
        (number, "s")
    } else if let Some(number) = value.strip_suffix('m').or_else(|| value.strip_suffix('M')) {
        (number, "m")
    } else if let Some(number) = value.strip_suffix('h').or_else(|| value.strip_suffix('H')) {
        (number, "h")
    } else {
        (value, "s")
    };

    if number.is_empty() || !number.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(format!("{} 数值必须是非负整数: {}", flag, value));
    }
    let value = number.parse::<u64>().map_err(|error| format!("Failed to parse {}: {}", flag, error))?;
    let duration = match unit {
        "ms" => Duration::from_millis(value),
        "s" => Duration::from_secs(value),
        "m" => Duration::from_secs(value.checked_mul(60).ok_or_else(|| format!("{} 超出范围", flag))?),
        "h" => Duration::from_secs(value.checked_mul(60 * 60).ok_or_else(|| format!("{} 超出范围", flag))?),
        _ => unreachable!(),
    };
    if duration.as_millis() > u64::MAX as u128 {
        return Err(format!("{} 超出 u64 毫秒范围", flag));
    }
    Ok(Some(duration))
}

fn add_smt_timeout_options(opts: &mut getopts::Options) {
    opts.optopt("", "smt-timeout", "单次 SMT 操作限时，需启用 smt-thread-interrupt，默认不限", "<n[s|m|h]>");
    opts.optopt("", "smt-timeout-action", "超时后的操作，默认 panic", "<panic|silent>");
    opts.optopt("", "smt-timeout-dump-dir", "SMT2 文件导出目录，默认 output/smt-timeout", "<path>");
    opts.optopt("", "smt-timeout-dump-output", "逗号分隔的输出目标 file,stdout,itrace，默认 file", "<destinations>");
    opts.optopt("", "smt-timeout-dump-limit", "silent 模式最多导出份数，默认 5，0 表示关闭导出", "<n>");
}

fn parse_smt_timeout_options(
    matches: &getopts::Matches,
    itrace: Option<&std::path::Path>,
) -> Result<(Option<Duration>, isla_lib::smt::SmtTimeoutDumpConfig), String> {
    use isla_lib::smt::{SmtTimeoutAction, SmtTimeoutDumpConfig};

    if !cfg!(feature = "smt-thread-interrupt") && matches.opt_present("smt-timeout") {
        return Err("--smt-timeout 需要使用 --features smt-thread-interrupt 构建 isarch".into());
    }
    let timeout = parse_duration_arg("--smt-timeout", matches.opt_str("smt-timeout").as_deref(), false)?;
    if timeout.is_some_and(|duration| duration.is_zero()) {
        return Err("--smt-timeout 必须大于 0".into());
    }

    let mut dump = SmtTimeoutDumpConfig::default();
    if let Some(action) = matches.opt_str("smt-timeout-action") {
        dump.action = match action.as_str() {
            "panic" => SmtTimeoutAction::Panic,
            "silent" => SmtTimeoutAction::Silent,
            _ => return Err(format!("--smt-timeout-action 只支持 panic 或 silent，收到 {action:?}")),
        };
    }
    if let Some(directory) = matches.opt_str("smt-timeout-dump-dir") {
        dump.directory = directory.into();
    }
    if let Some(limit) = matches.opt_str("smt-timeout-dump-limit") {
        dump.limit = limit.parse().map_err(|_| "--smt-timeout-dump-limit 必须为非负整数".to_string())?;
    }
    if let Some(output) = matches.opt_str("smt-timeout-dump-output") {
        dump.file = false;
        for destination in output.split(',').map(str::trim) {
            match destination {
                "file" => dump.file = true,
                "stdout" => dump.stdout = true,
                "itrace" => {
                    let path = itrace.ok_or("--smt-timeout-dump-output 选择 itrace 时须同时配置 --itrace")?;
                    dump.trace_path = Some(path.to_owned());
                }
                "" => return Err("--smt-timeout-dump-output 包含空输出目标".into()),
                _ => {
                    return Err(format!("--smt-timeout-dump-output 不支持 {destination:?}，只支持 file,stdout,itrace"))
                }
            }
        }
    }
    Ok((timeout, dump))
}

fn parse_trace_options(matches: &getopts::Matches) -> Result<isla_lib::tracetool::TraceOptions, String> {
    let instruction_path = matches.opt_str("itrace");
    let output = matches.opt_str("trace-output");
    if let (Some(left), Some(right)) = (&instruction_path, &output) {
        if left != right {
            return Err("--itrace 与 --trace-output 必须指定同一路径".into());
        }
    }
    let options = isla_lib::tracetool::TraceOptions {
        output: instruction_path.clone().or(output).map(std::path::PathBuf::from),
        instructions: instruction_path.is_some(),
        functions: matches.opt_present("ftrace"),
        branches: matches.opt_present("btrace"),
    };
    let enabled = options.instructions || options.functions || options.branches;
    if enabled && options.output.is_none() {
        return Err("开启 ftrace/btrace 时需要 --trace-output 或 --itrace 指定输出文件".into());
    }
    if !enabled && options.output.is_some() {
        return Err("--trace-output 需要选择 --ftrace 或 --btrace".into());
    }
    if enabled && !cfg!(feature = "tracetool") {
        return Err("当前构建未启用轨迹支持，请启用 itrace/ftrace/btrace feature".into());
    }
    Ok(options)
}

fn resolve_witness_randomization(cli: Option<&str>, config: Option<&toml::Value>) -> Result<Option<u64>, String> {
    let seed = match cli {
        Some("off") => None,
        Some("auto") => Some(rand::random()),
        Some(seed) => Some(seed.parse().map_err(|_| "--witness-randomization 需要 off、auto 或 u64")?),
        None => match config {
            Some(toml::Value::Boolean(true)) => Some(rand::random()),
            Some(toml::Value::Integer(seed)) => {
                Some(u64::try_from(*seed).map_err(|_| "witness_randomization 需要非负的固定随机种子")?)
            }
            None | Some(toml::Value::Boolean(false)) => None,
            Some(_) => return Err("witness_randomization 需要布尔值或非负整数".into()),
        },
    };
    if let Some(seed) = seed {
        eprintln!("见证随机种子 {seed}");
    }
    Ok(seed)
}

fn resolve_fuzz_witness_randomization(cli: Option<&str>, fuzz_seed: Option<u64>) -> Result<Option<u64>, String> {
    match cli {
        None => Ok(None),
        Some("auto") => {
            let seed = fuzz_seed.unwrap_or_else(rand::random);
            eprintln!("见证随机种子 {seed}");
            Ok(Some(seed))
        }
        _ => resolve_witness_randomization(cli, None),
    }
}

fn program_timeout(cli: Option<String>, config: Option<&toml::Value>) -> Result<Duration, String> {
    let configured = if let Some(value) = config {
        let table = value.as_table().ok_or("[run_control] 必须是表")?;
        isla_lib::config::allowed_table_keys(table, "run_control", &["program_timeout"])?;
        match table.get("program_timeout") {
            Some(toml::Value::String(text)) => Some(text.clone()),
            Some(toml::Value::Integer(seconds)) if *seconds >= 0 => Some(seconds.to_string()),
            Some(_) => return Err("run_control.program_timeout 必须是非负整数秒或时长字符串".into()),
            None => None,
        }
    } else {
        None
    };
    Ok(parse_duration_arg("--program-timeout", cli.or(configured).as_deref(), true)?.unwrap_or_default())
}

static OFFLINE_NO_Z3_MODE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn run_replay_dag_cov_cli(matches: &getopts::Matches, program_started: std::time::Instant) -> i32 {
    let cache_opts = isarch::path_cache::Options::parse(matches);
    let encoding = cache_opts.encoding.unwrap_or(isarch::path_cache::Encoding::Bin);
    let dirs = match isarch::path_cache::discover_cache_dirs(&cache_opts.read_roots(), encoding) {
        Ok(dirs) => dirs,
        Err(error) => {
            eprintln!("路径缓存发现失败：{error}");
            return 1;
        }
    };
    let stages = isarch::path_cache::Stages::new(None, program_started);
    let interval_secs = match matches.opt_str("interval") {
        None => None,
        Some(raw) => match raw.parse::<f64>() {
            Ok(v) if v.is_finite() && v > 0.0 => Some(v),
            _ => {
                eprintln!("--interval 必须为有限正数秒，收到 {raw:?}");
                return 1;
            }
        },
    };
    let spike_timeout_secs = match matches.opt_str("spike-timeout") {
        None => 30u64,
        Some(raw) => match raw.parse::<u64>() {
            Ok(v) if v > 0 => v,
            _ => {
                eprintln!("--spike-timeout 必须为正整数秒，收到 {raw:?}");
                return 1;
            }
        },
    };
    let max_steps_per_elf = match matches.opt_str("replay-max-steps") {
        None => 100_000usize,
        Some(raw) => match raw.parse::<usize>() {
            Ok(v) if v > 0 => v,
            _ => {
                eprintln!("--replay-max-steps 必须为正整数，收到 {raw:?}");
                return 1;
            }
        },
    };
    let cli_spike_isa = matches.opt_str("spike-isa");
    let parse_cli_u64 = |flag: &str| -> Result<Option<u64>, String> {
        let Some(raw) = matches.opt_str(flag) else {
            return Ok(None);
        };
        let t = raw.trim();
        let parsed = if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
            u64::from_str_radix(hex, 16)
        } else {
            t.parse::<u64>()
        };
        parsed.map(Some).map_err(|_| format!("--{flag} 必须为无符号 64 位整数或 0x 十六进制，收到 {raw:?}"))
    };
    let cli_misa_mask = match parse_cli_u64("spike-misa-mask") {
        Ok(v) => v,
        Err(err) => {
            eprintln!("{err}");
            return 1;
        }
    };
    let cli_misa_value = match parse_cli_u64("spike-misa-value") {
        Ok(v) => v,
        Err(err) => {
            eprintln!("{err}");
            return 1;
        }
    };
    let pmpaddr_override_mask = matches
        .opt_str("C")
        .and_then(|p| isarch::fuzz::replay_dag_cov::derive_pmpaddr_mask_from_toml(std::path::Path::new(&p)))
        .unwrap_or(u64::MAX);
    let (misa_override_mask, misa_override_value) = match (cli_misa_mask, cli_misa_value) {
        (Some(mask), Some(val)) => (mask, val),
        (Some(mask), None) => (mask, mask),
        (None, Some(_)) => {
            eprintln!("传入 --spike-misa-value 时必须同时指定 --spike-misa-mask");
            return 1;
        }
        (None, None) => matches
            .opt_str("C")
            .and_then(|p| isarch::fuzz::replay_dag_cov::derive_misa_override_from_toml(std::path::Path::new(&p)))
            .unwrap_or((0, 0)),
    };
    let manifest_path: std::path::PathBuf = matches.opt_str("replay-manifest").unwrap().into();
    let output_path: std::path::PathBuf = matches.opt_str("replay-output").unwrap().into();
    let timeseries_output_path = matches.opt_str("replay-timeseries-output").map(Into::into);
    let spike_bin: std::path::PathBuf = matches.opt_str("spike").unwrap_or_else(|| "spike".into()).into();

    let mut protected_paths: Vec<std::path::PathBuf> = vec![spike_bin.clone()];
    // 保护命令行传入的 IR/配置（含 TOML includes）/源目录等全部输入路径。
    for flag in ["A", "S"] {
        if let Some(p) = matches.opt_str(flag) {
            protected_paths.push(p.into());
        }
    }
    for flag in ["C", "path-merge-config", "execution-limits-config", "encoding-slices-config"] {
        if let Some(p) = matches.opt_str(flag) {
            isarch::fuzz::replay_dag_cov::collect_toml_with_includes(std::path::Path::new(&p), &mut protected_paths);
        }
    }
    for root in cache_opts.read_roots() {
        isarch::fuzz::replay_dag_cov::collect_cache_protected_paths(&root, &mut protected_paths);
    }
    for dir in &dirs {
        isarch::fuzz::replay_dag_cov::collect_cache_protected_paths(dir, &mut protected_paths);
    }

    let bit_width = match isarch::path_cache::peek_cache_bit_width(&dirs[0]) {
        Ok(w) => w,
        Err(error) => {
            eprintln!("replay-dag-cov 执行失败：{error}");
            return 1;
        }
    };
    let resolve_isa_and_xlen =
        |detected_xlen: Option<u32>| -> Result<(String, u32), String> {
            match &cli_spike_isa {
                Some(isa) => {
                    let isa_lower = isa.to_ascii_lowercase();
                    let isa_xlen = if isa_lower.starts_with("rv32") {
                        Some(32)
                    } else if isa_lower.starts_with("rv64") {
                        Some(64)
                    } else {
                        None
                    };
                    if let (Some(explicit_xlen), Some(cache_xlen)) = (isa_xlen, detected_xlen) {
                        if explicit_xlen != cache_xlen {
                            return Err(format!(
                                "--spike-isa={isa}（XLEN={explicit_xlen}）与路径缓存检测到的 XLEN={cache_xlen} 不一致"
                            ));
                        }
                    }
                    let xlen = match detected_xlen.or(isa_xlen) {
                        Some(w) => w,
                        None => {
                            return Err(format!(
                                "无法从 --spike-isa={isa} 或路径缓存判定目标 XLEN（仅支持 rv32* / rv64*）"
                            ));
                        }
                    };
                    Ok((isa.clone(), xlen))
                }
                None => match detected_xlen {
                    Some(32) => Ok(("rv32imac".to_owned(), 32)),
                    Some(64) => Ok(("rv64gc".to_owned(), 64)),
                    Some(other) => Err(format!("路径缓存检测到不支持的 XLEN={other}，请显式传入 --spike-isa")),
                    None => Err("路径缓存无法自动判定目标 XLEN（例如零路径且未记录 PC 位宽），请显式传入 --spike-isa"
                        .to_owned()),
                },
            }
        };

    let run_result = match bit_width {
        64 => isarch::path_cache::with_offline_replay_cache::<isla_lib::bitvector::b64::B64, _>(
            &dirs,
            encoding,
            cache_opts.crosscheck,
            &stages,
            |resident_paths, shared, detected_xlen, pc_tracking_verified| {
                let (spike_isa, xlen) = resolve_isa_and_xlen(detected_xlen)?;
                let config = isarch::fuzz::replay_dag_cov::ReplayDagCovConfig {
                    manifest_path: manifest_path.clone(),
                    output_path: output_path.clone(),
                    interval_secs,
                    timeseries_output_path: timeseries_output_path.clone(),
                    spike_bin: spike_bin.clone(),
                    spike_isa,
                    spike_timeout: Duration::from_secs(spike_timeout_secs),
                    max_steps_per_elf,
                    protected_paths: protected_paths.clone(),
                    misa_override_mask,
                    misa_override_value,
                    pmpaddr_override_mask,
                };
                isarch::fuzz::replay_dag_cov::run_replay_dag_cov(
                    &config,
                    resident_paths,
                    shared,
                    xlen,
                    pc_tracking_verified,
                )
            },
        ),
        129 => isarch::path_cache::with_offline_replay_cache::<B129, _>(
            &dirs,
            encoding,
            cache_opts.crosscheck,
            &stages,
            |resident_paths, shared, detected_xlen, pc_tracking_verified| {
                let (spike_isa, xlen) = resolve_isa_and_xlen(detected_xlen)?;
                let config = isarch::fuzz::replay_dag_cov::ReplayDagCovConfig {
                    manifest_path: manifest_path.clone(),
                    output_path: output_path.clone(),
                    interval_secs,
                    timeseries_output_path: timeseries_output_path.clone(),
                    spike_bin: spike_bin.clone(),
                    spike_isa,
                    spike_timeout: Duration::from_secs(spike_timeout_secs),
                    max_steps_per_elf,
                    protected_paths: protected_paths.clone(),
                    misa_override_mask,
                    misa_override_value,
                    pmpaddr_override_mask,
                };
                isarch::fuzz::replay_dag_cov::run_replay_dag_cov(
                    &config,
                    resident_paths,
                    shared,
                    xlen,
                    pc_tracking_verified,
                )
            },
        ),
        other => Err(format!("replay-dag-cov 不支持的路径缓存位宽 {other}（仅支持 64 或 129）")),
    };
    match run_result {
        Ok((records, report, diag)) => {
            eprintln!(
                "[REPLAY_DAG_COV_SUMMARY] {}",
                serde_json::json!({
                    "elves": records.len(),
                    "cum_covered": report.covered_guards(),
                    "total_guards": report.total_guards(),
                    "diagnostics": diag,
                })
            );
            0
        }
        Err(error) => {
            eprintln!("replay-dag-cov 执行失败：{error}");
            1
        }
    }
}

fn isla_main() -> i32 {
    use isla_lib::executor::program_control::{self, ProgramControl};
    let program_started = std::time::Instant::now();
    let mut opts = opts::common_opts();
    isarch::path_cache::Options::add_cli(&mut opts);
    isarch::region_options::add_cli(&mut opts);
    opts.optmulti(
        "",
        "filter-model-exception",
        "过滤指定 Sail 异常构造子，可重复；整体覆盖 TOML 集合",
        "<constructor>",
    );
    opts.optflag("", "filter-match-failures", "在 Sail match 失败出口丢弃路径，默认关闭");
    opts.optflag("", "memory-stats", "周期输出 Rust 内存估算、采样年龄及 RSS；默认关闭");
    opts.optopt("", "merge-diagnostics", "合并拒绝诊断，默认 off", "off|summary|detail");
    opts.optflag("", "init-isa-with-config", "使用配置默认值初始化ISA");
    opts.optflag("g", "graphviz", "输出 Graphviz 格式");
    opts.optopt("", "program-timeout", "solve-state 或 fuzz campaign 整场墙钟限时，0 表示不限", "<duration>");
    opts.optopt(
        "",
        "program-cpu-timeout",
        "可选的进程累计 CPU 时间预算（按线程数折算），0 表示不限；未设置时仅使用墙钟 --program-timeout",
        "<duration>",
    );
    opts.optopt("", "timeout", "超时时间，默认秒；支持 s/m/h 后缀", "<n[s|m|h]>");
    add_smt_timeout_options(&mut opts);
    opts.optmulti("", "clause", "指定要符号执行的clause名", "<name>");
    opts.optmulti("", "extension", "指定扩展名（如 i, m, c）", "<ext>");
    opts.optmulti("", "instruction-name", "指定指令汇编名称", "<name>");
    opts.optopt("", "instruction-bits", "定向执行真实16/32位编码（需单一--clause）", "<0xNNNN|0xNNNNNNNN>");
    opts.optopt("", "check-samples", "在每条完成路径上检查 JSON Lines 样本", "<path>");
    opts.optopt("", "check-samples-limit", "只检查前 N 个样本（正整数）", "<N>");
    opts.optopt("", "check-samples-report", "样本检查报告 JSON 文件；同时输出 stderr", "<path>");
    opts.optopt("", "check-samples-judge", "输出接纳路径、规范守卫向量和唯一后态 JSON Lines", "<path>");
    opts.optopt("", "fuzz-mode", "fuzz 模式：judge-only、replay-log、campaign", "<mode>");
    opts.optopt("", "fuzz-scenario", "场景配置 id，须区分不同 IR、配置、指令和前态语义", "<id>");
    opts.optopt("", "fuzz-corpus", "由当前模型重新认证的语料，也可用实时写出的 corpus.jsonl 续跑", "<samples.jsonl>");
    opts.optopt("", "fuzz-inputs", "mutant 输入（samples v1）；回放时可由 judge-batches.json 定位", "<mutants.jsonl>");
    opts.optopt("", "fuzz-mutations", "Python 变异记录；读取父 corpus entry 并逐字节应用改动", "<mutations.json>");
    opts.optopt("", "fuzz-output", "输出目录（绝对路径），campaign 可续用 corpus.jsonl 所在的目录", "<directory>");
    opts.optopt("", "fuzz-seed", "随机数初值，每个 mutant 按场景与编号派生独立随机流，默认 0", "<u64>");
    opts.optopt("", "fuzz-budget", "campaign 的变异体数量上限，缺省不限", "<number>");
    opts.optopt("", "fuzz-max-rounds", "完整覆盖全部活跃类的调度圈数上限", "<number>");
    opts.optopt("", "fuzz-stop-on-bugs", "达到指定数量的未知缺陷后停止", "<number>");
    opts.optopt("", "fuzz-stall-samples", "连续无新增反馈的样本数上限", "<number>");
    opts.optopt("", "fuzz-stall-seconds", "连续无新增反馈的墙钟秒数上限", "<number>");
    opts.optopt("", "fuzz-time-limit", "campaign 墙钟时间上限（秒，从循环启动计）", "<number>");
    opts.optopt("", "fuzz-producers", "SMT 变异生产者并发数，缺省沿用 -T/--threads", "<number>");
    opts.optopt(
        "",
        "fuzz-core-budget",
        "供需自平衡总活跃核心预算（>= 2 开启自平衡并可与 --fuzz-producers/--difftest-workers 同传作为起跑初值；< 0 如 -1 表示关闭自平衡）",
        "<number>",
    );
    opts.optopt(
        "",
        "fuzz-control-file",
        "运行时调度参数热重载控制文件（TOML，支持 core_budget >= 2 切自平衡、core_budget < 0 或 producers/workers 切手动；自平衡默认监听 <fuzz-output>/runtime-control.toml，手动模式需显式传入）",
        "<path>",
    );
    opts.optopt("", "fuzz-class-limit", "初始 corpus 导出的守卫类上限，缺省全量枚举", "<number>");
    opts.optmulti(
        "",
        "fuzz-target-scope",
        "限定被测 payload 的子句范围（逗号分隔或重复传参，如 LOAD,STORE 或 zLOAD,zSTORE；缺省为全部已加载路径，辅助上下文池仍使用全量缓存）",
        "<clauses>",
    );
    opts.optopt(
        "",
        "fuzz-control-percent",
        "campaign 从 replay-log 记录池抽取对照的百分比，默认 0，传入 --fuzz-mutations 后默认 5",
        "<number>",
    );
    opts.optopt("", "executor", "campaign 执行器：model 或 difftest，默认由 -C 是否声明平台决定", "<executor>");
    opts.optopt("", "platform-dir", "统一平台配置的相对执行资产所在目录", "<dir>");
    opts.optopt("", "difftest-workers", "执行池并发数，本机默认 4，scheduler 固定 1", "<number>");
    opts.optopt("", "difftest-host", "emu 执行位置：local（默认）或 scheduler", "<host>");
    opts.optopt("", "difftest-scheduler", "已有 scheduler/scripts/run_remote.py 入口", "<path>");
    opts.optopt("", "difftest-scheduler-config", "已有 scheduler/nodes.conf 节点配置", "<path>");
    opts.optopt("", "difftest-node", "scheduler 节点名，默认 public-4090server", "<name>");
    opts.optopt("", "difftest-remote-bundle", "节点已有 emu 运行包目录", "<path>");
    opts.optopt("", "difftest-scheduler-cores", "每次 emu 声明的资源核数，默认 4", "<number>");
    opts.optopt("", "difftest-max-cycles", "原生 emu 周期上限，缺省值由平台决定", "<number>");
    opts.optopt("", "testcase-compiler", "本机 RISC-V GCC，缺省沿用配置的工具链", "<path>");
    opts.optopt("", "testcase-entry-mode", "测试程序入口：mprv（默认）、s 或 mret", "<mode>");
    opts.optopt("", "difftest-timeout", "单例 emu 超时秒数，缺省值由平台决定", "<seconds>");
    opts.optopt("", "difftest-allowed-mismatches", "外部规范允许差异 JSON 数组（规则或精确 key）", "<path>");
    opts.optopt("", "difftest-known-bugs", "外部已知硬件缺陷 JSON 数组（规则或精确 key）", "<path>");
    opts.optopt("", "fuzz-known-bug-policy", "已知硬件缺陷策略：filter（默认）、guide 或 seed", "<policy>");
    opts.optopt("", "difftest-observer", "香山独立 NEMU 观察器", "<path>");
    opts.optflag("", "fuzz-dag-cov", "开启在线 DAG Guard-Arm 覆盖率独立计时线程采样");
    opts.optopt("", "fuzz-dag-cov-interval", "在线 DAG 覆盖率采样间隔（秒，默认 120，须 > 0）", "<secs>");
    opts.optopt(
        "",
        "fuzz-dag-cov-output",
        "在线 DAG 覆盖率时间序列 JSONL 路径（默认 <fuzz-output>/dag-coverage-timeseries.jsonl）",
        "<path>",
    );
    opts.optopt("", "replay-manifest", "replay-dag-cov 输入清单（纯 ELF 列表或 id [ts] elf_path TSV）", "<path>");
    opts.optopt("", "replay-output", "replay-dag-cov 逐 ELF 打标输出 JSONL 路径", "<path>");
    opts.optopt("", "interval", "replay-dag-cov 可选时间分桶间隔（秒，> 0；传入时额外输出时间序列）", "<secs>");
    opts.optopt("", "replay-timeseries-output", "replay-dag-cov 可选时间分桶 JSONL 自定义输出路径", "<path>");
    opts.optopt("", "spike", "replay-dag-cov 使用的 Spike 可执行文件路径（默认 PATH 中的 spike）", "<path>");
    opts.optopt("", "spike-isa", "replay-dag-cov 传给 Spike 的 --isa 字符串（默认按 XLEN 自动选择）", "<isa>");
    opts.optopt("", "spike-misa-mask", "replay-dag-cov 可选 misa 前态对齐位掩码（默认按 -C 配置 csr_init.misa 差异自动推导）", "<u64|hex>");
    opts.optopt("", "spike-misa-value", "replay-dag-cov 可选 misa 前态对齐目标值（需与 --spike-misa-mask 联用）", "<u64|hex>");
    opts.optopt("", "spike-timeout", "replay-dag-cov 单 ELF Spike 超时秒数（默认 30）", "<secs>");
    opts.optopt("", "replay-max-steps", "replay-dag-cov 单 ELF 最大重放指令步数（默认 100000）", "<n>");
    opts.optflag("", "fuzz-certify-all", "验收审计：所有接纳的 mutant 再经认证档，与快档逐字段对拍");
    #[cfg(feature = "fuzz-ablation")]
    {
        opts.optflag("", "fuzz-no-structured-mut", "消融开关：关闭模型无关结构化 SMT 位向量变异偏好");
        opts.optflag("", "fuzz-no-shadow", "消融开关：关闭投机冲刷阴影指令合成");
        opts.optopt(
            "",
            "fuzz-shadow-mode",
            "消融开关：阴影指令合成模式（native 默认，或 random 随机合法指令对照）",
            "<mode>",
        );
        opts.optflag("", "fuzz-no-auto-grow", "消融开关：关闭阴影窗口自动生长，固定为初始小窗口");
        opts.optflag("", "fuzz-no-prelude", "消融开关：关闭通用前导序列化屏障附着");
        opts.optflag("", "fuzz-generic-mut", "消融开关：关闭 Isla 语义求解变异，对同种子库做通用黑盒变异 + 硬件差分");
    }
    #[cfg(feature = "fuzz-drvfuzz")]
    opts.optopt(
        "",
        "fuzz-drvfuzz-mode",
        "DRVFuzz (USENIX'26) 策略模式：off（默认）、only（纯 SDModel+转换反馈）、hybrid（IsArchFuzz+DRVFuzz 协同）",
        "<off|only|hybrid>",
    );
    #[cfg(feature = "fuzz-divefuzz")]
    opts.optopt(
        "",
        "fuzz-divefuzz-mode",
        "DiveFuzz (CCS'25) StatefulXORCache 反馈模式：off（默认）、only（纯写回哈希多样性）、hybrid（IsArchFuzz+DiveFuzz 协同）",
        "<off|only|hybrid>",
    );
    #[cfg(feature = "fuzz-mab")]
    opts.optopt(
        "",
        "fuzz-mab-mode",
        "ReFuzzRTL (2026) 多臂老虎机变异算子调度：off（默认）、ucb1 或 eps-greedy",
        "<off|ucb1|eps-greedy>",
    );
    #[cfg(feature = "fuzz-simfuzz")]
    opts.optopt(
        "",
        "fuzz-simfuzz-mode",
        "SimFuzz (DATE'26) 无覆盖相似度引导块级变异：off（默认）、only（纯相似度变异与调度）、hybrid（IsArchFuzz+SimFuzz 协同）",
        "<off|only|hybrid>",
    );
    opts.optopt(
        "",
        "fuzz-path-jump-mode",
        "主动语义路径跳转模式：off（默认）、near75_far25 或 near75_far25_guided（附加 DAG 稀有度/邻域加权与历史节流）",
        "<off|near75_far25|near75_far25_guided>",
    );
    opts.optopt(
        "",
        "fuzz-shadow-prob",
        "投机冲刷阴影算子在具备冲刷槽位父本上的触发概率百分比（0..=100，缺省沿用既有权重）",
        "<0..100>",
    );
    opts.optopt(
        "",
        "fuzz-mut-smt-timeout",
        "跨路径 SMT 变异单次可中断看门超时（秒；启用 path-jump 时默认 3 秒）",
        "<secs>",
    );
    opts.optopt(
        "",
        "fuzz-prior-table",
        "模型无关 Sail 语义先验表 × 平滑滑窗效率比调度：auto（默认）、on 或 off（消融 w/o prior_table）",
        "<auto|on|off>",
    );
    opts.optopt("", "fuzz-feedback", "campaign 反馈：all（默认）、none 或以逗号分隔的通道名", "<mode>");
    opts.optopt(
        "",
        "fuzz-feedback-mode",
        "反馈聚合与微架构解掩蔽模式：scalar（默认）、vector_uarch、fcov_isa、data_diversity 或 fcov_data（fcov_isa+data_diversity）",
        "<scalar|vector_uarch|fcov_isa|data_diversity|fcov_data>",
    );
    opts.optopt("", "judge-resident", "", "<mutants.jsonl>");
    opts.optopt("", "judge-resident-out", "", "<judged.jsonl>");
    opts.optflag("", "judge-resident-fast", "");
    opts.optopt("", "judge-resident-batch-size", "resident judge 每批恢复的路径数，默认等于 -T", "<number>");
    opts.optmulti("", "prestate", "定向固定完整顶层寄存器初态（需单一--clause）", "<reg>=<value>");
    opts.optopt("", "encoding-slices-config", "加载编码分片 TOML（[[encoding_slices]]，叠加到 -C 配置之上）", "<file>");
    opts.optflag("", "all", "执行所有clause");
    opts.optopt("", "itrace", "把完整逐指令轨迹写入文件，可与 ftrace/btrace 组合", "<path>");
    opts.optflag("", "ftrace", "记录函数调用和返回");
    opts.optflag("", "btrace", "输出静态分支清单和实际条件分支轨迹");
    opts.optopt(
        "",
        "witness-randomization",
        "solve-state/fuzz 的 gen 代表值及样本导出随机化，接受 off、auto 或固定随机种子；fuzz 的 auto 可复用 --fuzz-seed",
        "<mode>",
    );
    opts.optopt("", "trace-output", "ftrace/btrace 的输出文件；与 --itrace 共用时路径须一致", "<path>");

    if std::env::args().any(|arg| arg == "--help" || arg == "-h") {
        print_usage(&opts, 0);
    }
    // 先纯 CLI 解析子命令位置参数（不初始化 Z3）：仅当子命令位置 `free[0] == "replay-dag-cov"` 时走零 Z3 离线路径。
    let raw_args: Vec<String> = std::env::args().skip(1).collect();
    if let Ok(pre_matches) = opts.parse(&raw_args) {
        if !pre_matches.opt_present("version") && pre_matches.free.first().map(String::as_str) == Some("replay-dag-cov")
        {
            OFFLINE_NO_Z3_MODE.store(true, std::sync::atomic::Ordering::Relaxed);
            if let Err(error) = parse_subcommand(&pre_matches) {
                eprintln!("Error: {error}");
                return 1;
            }
            return run_replay_dag_cov_cli(&pre_matches, program_started);
        }
    }
    let mut hasher = Sha256::new();
    let matches = opts::parse_matches(&opts);
    if let Err(error) = isla_lib::executor::stats::merge_diagnostics::configure(
        matches.opt_str("merge-diagnostics").as_deref().unwrap_or("off"),
    ) {
        eprintln!("{error}");
        return 1;
    }
    isla_lib::executor::stats::memory_stats::configure(matches.opt_present("memory-stats"));
    let trace_options = match parse_trace_options(&matches) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("{}", error);
            return 1;
        }
    };
    let arch_path = matches.opt_str("arch").map(std::path::PathBuf::from);
    let timeout_arg = matches.opt_str("timeout");
    let timeout: Option<u64> = match parse_timeout_seconds(timeout_arg.as_deref()) {
        Ok(timeout) => timeout,
        Err(e) => {
            eprintln!("{}", e);
            return 1;
        }
    };
    let itrace = trace_options.output.as_deref().filter(|_| trace_options.instructions);
    let (smt_timeout, timeout_dump) = match parse_smt_timeout_options(&matches, itrace) {
        Ok(parsed) => parsed,
        Err(error) => {
            eprintln!("{error}");
            return 1;
        }
    };

    if matches.free.is_empty() {
        print_usage(&opts, 1);
    }

    let subcommand = match parse_subcommand(&matches) {
        Ok(cmd) => cmd,
        Err(e) => {
            eprintln!("Error: {}", e);
            print_usage(&opts, 1);
        }
    };
    if let Subcommand::ExportDag { output } = &subcommand {
        let cache = isarch::path_cache::Options::parse(&matches);
        let encoding = cache.encoding.unwrap();
        let dir = match resolve_export_dag_cache_dir(&cache.read_roots(), encoding) {
            Ok(dir) => dir,
            Err(error) => {
                eprintln!("{error}");
                return 1;
            }
        };
        isarch::path_cache::export_cache(&dir, output, encoding, cache.crosscheck);
        return 0;
    }
    if matches!(subcommand, Subcommand::ReplayDagCov) {
        return run_replay_dag_cov_cli(&matches, program_started);
    }

    if matches.opt_present("witness-randomization")
        && !matches!(subcommand, Subcommand::SolveState { .. } | Subcommand::Fuzz { .. })
    {
        eprintln!("--witness-randomization 仅用于 solve-state 和 fuzz");
        return 1;
    }
    let fuzz_options = if matches!(subcommand, Subcommand::Fuzz { .. }) {
        match isarch::fuzz::Options::parse(&matches) {
            Ok(options) => Some(options),
            Err(error) => {
                eprintln!("{error}");
                return 1;
            }
        }
    } else {
        None
    };
    let campaign = fuzz_options.as_ref().is_some_and(|options| matches!(options.mode, isarch::fuzz::Mode::Campaign));
    let mut control = (matches!(subcommand, Subcommand::SolveState { .. }) || campaign).then(ProgramControl::install);
    if control.is_none() && (matches.opt_present("program-timeout") || matches.opt_present("program-cpu-timeout")) {
        eprintln!("--program-timeout 与 --program-cpu-timeout 只适用于 solve-state 和 fuzz campaign");
        return 1;
    }
    isla_lib::smt::configure_z3_timeout(smt_timeout);
    #[cfg(feature = "smt-thread-interrupt")]
    isla_lib::smt::configure_smt_timeout_dump(timeout_dump);
    #[cfg(not(feature = "smt-thread-interrupt"))]
    drop(timeout_dump);

    let arch = opts::architecture::<B129>(&mut hasher, &matches);
    let CommonOpts { num_threads, mut arch, mut symtab, type_info, mut isa_config, mut merged_config, source_path } =
        opts::parse_with_arch(&mut hasher, &opts, &matches, &arch);

    if let Some(control) = &mut control {
        let wall_limit = match program_timeout(matches.opt_str("program-timeout"), merged_config.get("run_control")) {
            Ok(limit) => limit,
            Err(error) => {
                eprintln!("{error}");
                return 1;
            }
        };
        let cpu_limit = match matches.opt_str("program-cpu-timeout") {
            Some(cpu_raw) => match program_timeout(Some(cpu_raw), None) {
                Ok(limit) => Some((limit, num_threads)),
                Err(error) => {
                    eprintln!("{error}");
                    return 1;
                }
            },
            None => None,
        };
        control.set_timeouts(program_started, wall_limit, cpu_limit);
    }
    let witness_randomization_seed = match subcommand {
        Subcommand::SolveState { .. } => resolve_witness_randomization(
            matches.opt_str("witness-randomization").as_deref(),
            merged_config.get("witness_randomization"),
        ),
        Subcommand::Fuzz { .. } => resolve_fuzz_witness_randomization(
            matches.opt_str("witness-randomization").as_deref(),
            matches.opt_present("fuzz-seed").then(|| fuzz_options.as_ref().unwrap().random_seed),
        ),
        _ => Ok(None),
    };
    let witness_randomization_seed = match witness_randomization_seed {
        Ok(seed) => seed,
        Err(error) => {
            eprintln!("{error}");
            return 1;
        }
    };

    if trace_options.functions {
        // 复用已有 --trace-all 的函数事件采集，无第二套调用跟踪器。
        isa_config.trace_functions.extend(symtab.all_names());
    }

    if let Err(error) = isarch::region_options::apply_cli(&matches, &mut isa_config.execution) {
        eprintln!("{error}");
        return 1;
    }
    isa_config.execution.execution_limits.filter_match_failures |= matches.opt_present("filter-match-failures");
    let solver_region_options = isla_lib::config::RegionOptions::from_config(&isa_config.execution);
    if let Err(error) = isarch::region_options::validate_no_smt_mode(&matches, &solver_region_options) {
        eprintln!("{error}");
        return 1;
    }
    isla_lib::smt::configure_solver_options(isla_lib::smt::SolverOptions::from_config(&isa_config.execution));
    if solver_region_options.no_smt {
        eprintln!("未认证候选构造，no_smt=true");
    }
    let assertion_mode = AssertionMode::Optimistic;
    let use_model_reg_init = !matches.opt_present("no-model-reg-init");

    // 缓存校验保留配置文件中的 runner_config.entry_mode，命令行入口覆盖只用于回放。
    let path_cache = matches!(subcommand, Subcommand::SolveState { .. } | Subcommand::Fuzz { .. })
        .then(|| isarch::path_cache::Options::parse(&matches).with_merged_config(&merged_config));

    // RISC-V target 解释平台配置并准备具体默认值，CLI 不解释 PMA 字段。
    if let (Some(mode), Some(platform)) = (matches.opt_str("testcase-entry-mode"), merged_config.get_mut("platform")) {
        let runner = platform
            .as_table_mut()
            .expect("平台必须为表")
            .entry("runner_config")
            .or_insert_with(|| toml::Value::Table(Default::default()));
        runner.as_table_mut().expect("运行器配置必须为表").insert("entry_mode".into(), mode.into());
    }
    let mut model_target = RV64::default();
    if let Err(error) = model_target.validate_initial_state(&isa_config.initial_state) {
        eprintln!("{error}");
        return 1;
    }
    if let Err(error) =
        model_target.configure_model(&merged_config, &symtab, &type_info, &mut isa_config.default_registers)
    {
        eprintln!("{}", error);
        return 1;
    }

    if let Err(error) = isarch::target::riscv::configure_disabled_extensions(&merged_config, &symtab, &mut arch) {
        eprintln!("{error}");
        return 1;
    }

    if let Err(error) =
        isarch::target::riscv::configure_excluded_accesses(&merged_config, &isa_config, &mut symtab, &mut arch)
    {
        eprintln!("{error}");
        return 1;
    }

    if let Err(error) = isarch::target::riscv::cva6::configure(&merged_config, &symtab, &mut arch, &mut isa_config) {
        eprintln!("{error}");
        return 1;
    }

    // 符号化 CSR 与具体默认值的冲突兜底。[registers.defaults] 的同名
    // 冲突在配置解析期已硬失败；PMP 规则在上面才注入 default_registers，
    // 这里对注入后的全集复查一次。
    if !isa_config.symbolic_registers.is_empty() {
        let conflict = isa_config.symbolic_registers.iter().find_map(|csr| {
            let name = symtab.get(&isla_lib::zencode::encode(csr.register_name()))?;
            isa_config.default_registers.contains_key(&name).then_some(csr.name.clone())
        });
        if let Some(name) = conflict {
            eprintln!("错误: symbolic_registers.{} 与具体默认值（registers.defaults 或 [pmp] 注入）同名冲突", name);
            return 1;
        }
    }

    let iarch = match try_initialize_architecture(
        &mut arch,
        symtab,
        type_info,
        &isa_config,
        assertion_mode,
        use_model_reg_init,
    ) {
        Ok(initialized) => initialized,
        Err(error) => {
            eprintln!("{error}");
            return 1;
        }
    };
    let iarch_config = InitArchWithConfig::from_initialized(&iarch, &isa_config);
    let regs = &iarch.regs;
    let lets = &iarch.lets;
    let shared_state = &&iarch.shared_state;

    {
        let config = &isa_config.execution;
        if let Err(error) = shared_state.validate_merge_policy(&config.path_merge) {
            eprintln!("{}", error);
            return 1;
        }
        let limits = if matches!(subcommand, Subcommand::SolveState { .. }) {
            isla_lib::executor::ExecutionOptions::for_symbolic_dag(config, &shared_state.symtab)
        } else {
            isla_lib::executor::ExecutionOptions::from_config(config, &shared_state.symtab)
        };
        if let Err(error) = isla_lib::executor::validate_force_regions(shared_state, &limits.path_merge) {
            eprintln!("{}", error);
            return isla_lib::executor::FORCE_MERGE_EXIT_CODE;
        }
    }

    set_global_shared_state(*shared_state);

    match subcommand {
        Subcommand::ExportDag { .. } | Subcommand::ReplayDagCov => unreachable!(),
        Subcommand::ListInstructions => {
            let instructions = isarch::list_instructions(&model_target, *shared_state, regs, lets);
            let total_inst: usize = instructions.iter().map(|(_, names)| names.len()).sum();
            let total_clause = instructions.len();
            println!("共 {} 个 clause，{} 条指令：", total_clause, total_inst);
            println!();
            for (clause, names) in &instructions {
                if names.is_empty() {
                    println!("  [{}] (无汇编名称)", clause);
                } else {
                    println!("  [{}] {}", clause, names.join(", "));
                }
            }
            0
        }
        Subcommand::Tree { .. } => cmd_tree(matches, shared_state, regs, lets, iarch_config, source_path),
        Subcommand::SolveState { clauses, extensions, instruction_names, run_all }
        | Subcommand::Fuzz { clauses, extensions, instruction_names, run_all } => {
            // P2 编码分片：独立 TOML 叠加（[[encoding_slices]] 可与主配置分离维护）
            let mut encoding_slices = isa_config.encoding_slices.clone();
            if let Some(slices_file) = matches.opt_str("encoding-slices-config") {
                let contents = fs::read_to_string(&slices_file)
                    .unwrap_or_else(|error| panic!("读取编码分片配置 {} 失败: {}", slices_file, error));
                let value: toml::Value =
                    contents.parse().unwrap_or_else(|error| panic!("解析编码分片配置 {} 失败: {}", slices_file, error));
                match isla_lib::config::get_encoding_slices(&value) {
                    Ok(Some(slices)) => encoding_slices.extend(slices),
                    Ok(None) => eprintln!("警告: 编码分片配置 {} 不含 [[encoding_slices]] 声明", slices_file),
                    Err(error) => {
                        eprintln!("错误: 编码分片配置 {} 解析失败: {}", slices_file, error);
                        return 1;
                    }
                }
            }
            let instruction_bits = matches.opt_str("instruction-bits");
            let prestate_args = matches.opt_strs("prestate");
            if (instruction_bits.is_some() || !prestate_args.is_empty())
                && (clauses.len() != 1 || !extensions.is_empty() || !instruction_names.is_empty() || run_all)
            {
                eprintln!("--instruction-bits/--prestate 只支持单一 --clause，不能与 --extension/--instruction-name/--all 混用");
                return 1;
            }
            let instruction = match instruction_bits
                .as_deref()
                .map(|text| isarch::exec::parse_fixed_instruction_bits(text, &model_target))
            {
                Some(Ok(instruction)) => Some(instruction),
                Some(Err(error)) => {
                    eprintln!("{}", error);
                    return 1;
                }
                None => None,
            };
            let prestate =
                match isarch::exec::parse_fixed_prestate(&model_target, &prestate_args, shared_state, regs, lets) {
                    Ok(prestate) => prestate,
                    Err(error) => {
                        eprintln!("{}", error);
                        return 1;
                    }
                };
            // --prestate 与 [symbolic_registers] 同名冲突（防歧义，硬失败）
            if !isa_config.symbolic_registers.is_empty() {
                let conflict = isa_config.symbolic_registers.iter().find_map(|csr| {
                    let name = shared_state.symtab.get(&isla_lib::zencode::encode(csr.register_name()))?;
                    prestate.contains_key(&name).then_some(csr.name.clone())
                });
                if let Some(name) = conflict {
                    eprintln!("错误: --prestate {} 与 [symbolic_registers] 同名冲突：符号化 CSR 不能再钉具体值", name);
                    return 1;
                }
            }
            let fixed_inputs = isarch::exec::FixedSolveInputs { instruction, prestate };
            let sample_options = isarch::samples::SampleOptions {
                witness_randomization_seed,
                filter_model_exceptions: if matches.opt_present("filter-model-exception") {
                    matches.opt_strs("filter-model-exception")
                } else {
                    isa_config.execution.execution_limits.filter_model_exceptions.clone()
                },
                path_cache: path_cache.expect("solve-state 和 fuzz 必须已解析缓存选项"),
                fuzz: fuzz_options,
                check: matches.opt_str("check-samples").map(std::path::PathBuf::from),
                limit: match matches.opt_str("check-samples-limit").map(|text| text.parse::<usize>()) {
                    Some(Ok(limit)) => Some(limit),
                    Some(Err(error)) => {
                        eprintln!("--check-samples-limit 无效：{error}");
                        return 1;
                    }
                    None => None,
                },
                report: matches.opt_str("check-samples-report").map(std::path::PathBuf::from),
                judge: matches.opt_str("check-samples-judge").map(std::path::PathBuf::from),
                resident: matches.opt_str("judge-resident").map(std::path::PathBuf::from),
                resident_out: matches.opt_str("judge-resident-out").map(std::path::PathBuf::from),
                resident_fast: matches.opt_present("judge-resident-fast"),
                resident_batch_size: match matches.opt_str("judge-resident-batch-size") {
                    Some(text) => match text.parse::<usize>() {
                        Ok(size) if size > 0 => Some(size),
                        _ => {
                            eprintln!("--judge-resident-batch-size 必须为正整数");
                            return 1;
                        }
                    },
                    None => isa_config.execution.execution_limits.judge_resident_batch_size,
                },
            };
            if let Err(error) = sample_options.validate() {
                eprintln!("{error}");
                return 1;
            }

            let value_hints = isa_config.value_hints.clone();
            let xlen = detect_xlen(*shared_state, lets);
            let success = match xlen {
                32 => {
                    let mut target = RV32::default();
                    target.pmp_symbolic = model_target.pmp_symbolic;
                    target.platform = model_target.platform;
                    if let Err(error) = target.configure_replay(&merged_config) {
                        eprintln!("{error}");
                        return 1;
                    }
                    target.initial_state = isa_config.initial_state.clone();
                    target.symbolic_csrs = isa_config.symbolic_registers.clone();
                    let initial_memory = Some(
                        isla::isarch::target::riscv::MemoryBuilder::from_config(&target, &isa_config)
                            .and_then(|builder| builder.build())
                            .unwrap_or_else(|e| panic!("MemoryBuilder 构建初始内存失败: {}", e)),
                    );
                    isarch::exec::solve_state_main(
                        shared_state,
                        regs,
                        lets,
                        initial_memory,
                        &mut target,
                        &clauses,
                        &extensions,
                        &instruction_names,
                        run_all,
                        trace_options.clone(),
                        arch_path.clone(),
                        num_threads,
                        timeout,
                        &isa_config.execution,
                        &fixed_inputs,
                        &value_hints,
                        isa_config.memory_regions.as_deref(),
                        &encoding_slices,
                        &sample_options,
                    )
                }
                64 => {
                    let mut target = model_target;
                    target.initial_state = isa_config.initial_state.clone();
                    target.symbolic_csrs = isa_config.symbolic_registers.clone();
                    let initial_memory = Some(
                        isla::isarch::target::riscv::MemoryBuilder::from_config(&target, &isa_config)
                            .and_then(|builder| builder.build())
                            .unwrap_or_else(|e| panic!("MemoryBuilder 构建初始内存失败: {}", e)),
                    );
                    isarch::exec::solve_state_main(
                        shared_state,
                        regs,
                        lets,
                        initial_memory,
                        &mut target,
                        &clauses,
                        &extensions,
                        &instruction_names,
                        run_all,
                        trace_options.clone(),
                        arch_path.clone(),
                        num_threads,
                        timeout,
                        &isa_config.execution,
                        &fixed_inputs,
                        &value_hints,
                        isa_config.memory_regions.as_deref(),
                        &encoding_slices,
                        &sample_options,
                    )
                }
                _ => panic!("不支持 XLEN={} 的 solve-state", xlen),
            };
            let code = if let Some(reason) = program_control::reason() {
                eprintln!(
                    "[PROGRAM_STOP] reason={reason} elapsed_seconds={:.3}",
                    program_started.elapsed().as_secs_f64()
                );
                124
            } else if success {
                0
            } else {
                1
            };
            isarch::exec::exploration_exit_code(code, shared_state)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn path_merge_cli_supports_explicit_disable() {
        let mut opts = getopts::Options::new();
        opts::add_path_merge_flags(&mut opts);
        assert_eq!(opts::path_merge_cli(&opts.parse(Vec::<String>::new()).unwrap()), Ok(None));
        assert_eq!(opts::path_merge_cli(&opts.parse(["--path-merging"]).unwrap()), Ok(Some(true)));
        assert_eq!(opts::path_merge_cli(&opts.parse(["--no-path-merging"]).unwrap()), Ok(Some(false)));
        assert!(opts::path_merge_cli(&opts.parse(["--path-merging", "--no-path-merging"]).unwrap()).is_err());
    }

    #[test]
    fn fuzz_inherits_solve_state_filters() {
        let args = ["fuzz", "--clause", "STORE", "--extension", "i", "--instruction-name", "sd"];
        assert_eq!(
            parse_subcommand(&make_matches(&args)).unwrap(),
            Subcommand::Fuzz {
                clauses: vec!["STORE".into()],
                extensions: vec!["i".into()],
                instruction_names: vec!["sd".into()],
                run_all: false
            }
        );
    }

    #[test]
    fn fuzz_见证随机化复用显式_fuzz_种子() {
        assert_eq!(resolve_fuzz_witness_randomization(None, Some(19)).unwrap(), None);
        assert_eq!(resolve_fuzz_witness_randomization(Some("23"), Some(19)).unwrap(), Some(23));
        assert_eq!(resolve_fuzz_witness_randomization(Some("auto"), Some(19)).unwrap(), Some(19));
    }

    fn make_matches(args: &[&str]) -> getopts::Matches {
        let mut opts = opts::common_opts();
        opts.optflag("g", "graphviz", "");
        opts.optmulti("", "clause", "", "<name>");
        opts.optmulti("", "extension", "", "<ext>");
        opts.optmulti("", "instruction-name", "", "<name>");
        opts.optflag("", "all", "");
        opts.parse(args).unwrap()
    }

    #[test]
    fn loaded_merge_policy_rejects_missing_function_and_unmatched_strict_region() {
        use isla_lib::ir::{Def, IRTypeInfo, Instr, Name, Symtab};
        use isla_lib::source_loc::SourceLoc;
        use std::collections::HashSet;
        let mut symtab = Symtab::new();
        symtab.set_files(vec!["merge.sail"]);
        let function = symtab.intern("zpresent");
        // 名字存在于符号表但不是 IR 函数，也必须拒绝。
        symtab.intern("zmissing");
        let definitions: Vec<Def<Name, B129>> = vec![
            Def::Val(function, Vec::new(), isla_lib::ir::Ty::Bool),
            Def::Fn(
                function,
                Vec::new(),
                vec![Instr::Jump(isla_lib::ir::Exp::Bool(true), 1, SourceLoc::new(0, 3, 0, 3, 8)), Instr::End],
            ),
        ];
        let types = IRTypeInfo::new(&definitions);
        let shared = SharedState::new(
            symtab,
            &definitions,
            types,
            HashSet::new(),
            HashSet::new(),
            HashSet::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        for (rule, expected) in [
            (r#"function = "missing""#, "不存在"),
            (
                "file = \"merge.sail\"\nstart_line = 20\nstart_column = 0\nend_line = 21\nend_column = 0",
                "未匹配任何 IR 分支",
            ),
        ] {
            let text = format!("[path_merge]\nstrict = true\nir_sha256 = \"{}\"\n[[path_merge.regions]]\nkind = \"merge_policy\"\nmode = \"adaptive\"\n{}", "0".repeat(64), rule);
            let path = std::env::temp_dir().join(format!("loaded-region-policy-{}.toml", std::process::id()));
            std::fs::write(&path, text).unwrap();
            let config = isla_lib::config::PathMergeConfig::from_file(&path).unwrap();
            std::fs::remove_file(path).unwrap();
            let error = shared.validate_merge_policy(&config).unwrap_err();
            assert!(error.contains(expected), "{error}");
        }
    }

    #[test]
    fn trace_cli_composes_and_rejects_incomplete_options() {
        let mut opts = getopts::Options::new();
        opts.optopt("", "itrace", "", "path");
        opts.optopt("", "trace-output", "", "path");
        opts.optflag("", "ftrace", "");
        opts.optflag("", "btrace", "");
        let parse = |args: &[&str]| parse_trace_options(&opts.parse(args).unwrap());
        assert!(parse(&[]).unwrap().output.is_none());
        assert!(parse(&["--ftrace"]).is_err());
        assert!(parse(&["--trace-output=out"]).is_err());
        assert!(parse(&["--itrace=a", "--trace-output=b"]).is_err());
        for (args, expected) in [
            (vec!["--itrace=out"], (true, false, false)),
            (vec!["--ftrace", "--trace-output=out"], (false, true, false)),
            (vec!["--btrace", "--trace-output=out"], (false, false, true)),
            (vec!["--ftrace", "--btrace", "--trace-output=out"], (false, true, true)),
            (vec!["--itrace=out", "--ftrace", "--btrace"], (true, true, true)),
        ] {
            let result = parse(&args);
            if cfg!(feature = "tracetool") {
                let options = result.unwrap();
                assert_eq!((options.instructions, options.functions, options.branches), expected);
                assert_eq!(options.output.unwrap(), std::path::PathBuf::from("out"));
            } else {
                assert!(result.is_err());
            }
        }
    }

    #[test]
    fn parse_tastic_option() {
        let matches = make_matches(&["--tastic", "qfaufbv", "list-instructions"]);
        assert_eq!(matches.opt_str("tastic").as_deref(), Some("qfaufbv"));
    }

    #[test]
    fn parse_timeout_defaults_to_seconds() {
        assert_eq!(parse_timeout_seconds(None).unwrap(), None);
        assert_eq!(parse_timeout_seconds(Some("360")).unwrap(), Some(360));
        assert_eq!(parse_timeout_seconds(Some("360s")).unwrap(), Some(360));
        assert_eq!(parse_timeout_seconds(Some("360S")).unwrap(), Some(360));
    }

    #[test]
    fn parse_timeout_accepts_minutes_and_hours() {
        assert_eq!(parse_timeout_seconds(Some("6m")).unwrap(), Some(360));
        assert_eq!(parse_timeout_seconds(Some("6M")).unwrap(), Some(360));
        assert_eq!(parse_timeout_seconds(Some("1h")).unwrap(), Some(3600));
        assert_eq!(parse_timeout_seconds(Some("1H")).unwrap(), Some(3600));
    }

    #[test]
    fn parse_timeout_rejects_invalid_values() {
        assert!(parse_timeout_seconds(Some("")).is_err());
        assert!(parse_timeout_seconds(Some("m")).is_err());
        assert!(parse_timeout_seconds(Some("1d")).is_err());
        assert!(parse_timeout_seconds(Some("1.5h")).is_err());
        assert!(parse_timeout_seconds(Some("18446744073709551615h")).is_err());
    }

    #[test]
    fn parse_smt_duration_supports_query_units() {
        assert_eq!(parse_duration_arg("--smt-timeout", Some("10m"), false).unwrap(), Some(Duration::from_secs(600)));
        assert!(parse_duration_arg("--smt-timeout", Some("250ms"), false).is_err());
    }

    #[test]
    fn parse_smt_timeout_rejects_values_outside_u64_milliseconds() {
        let largest_whole_seconds = u64::MAX / 1000;
        let accepted = format!("{}s", largest_whole_seconds);
        let rejected = format!("{}s", largest_whole_seconds + 1);

        assert!(parse_duration_arg("--smt-timeout", Some(&accepted), false).is_ok());
        assert!(parse_duration_arg("--smt-timeout", Some(&rejected), false).is_err());
    }

    #[test]
    fn smt_timeout_output_accepts_combinations_and_rejects_unknown_values() {
        let mut opts = getopts::Options::new();
        add_smt_timeout_options(&mut opts);
        let trace = std::path::Path::new("trace.txt");
        let matches = opts.parse(Vec::<String>::new()).unwrap();
        let (_, dump) = parse_smt_timeout_options(&matches, Some(trace)).unwrap();
        assert!(dump.file);
        assert!(!dump.stdout);
        assert!(dump.trace_path.is_none());

        let matches = opts.parse(["--smt-timeout-dump-output", "file,stdout,itrace"]).unwrap();
        let (_, dump) = parse_smt_timeout_options(&matches, Some(trace)).unwrap();
        assert!(dump.file);
        assert!(dump.stdout);
        assert_eq!(dump.trace_path.as_deref(), Some(trace));
        assert!(parse_smt_timeout_options(&matches, None).is_err());
        for invalid in ["", "file,network", "file,"] {
            let matches = opts.parse(["--smt-timeout-dump-output", invalid]).unwrap();
            assert!(parse_smt_timeout_options(&matches, Some(trace)).is_err());
        }
    }

    #[test]
    fn smt_timeout_cli_parses_defaults_and_action() {
        use isla_lib::smt::SmtTimeoutAction;

        let mut opts = getopts::Options::new();
        add_smt_timeout_options(&mut opts);
        let (timeout, dump) = parse_smt_timeout_options(&opts.parse(Vec::<String>::new()).unwrap(), None).unwrap();
        assert_eq!(timeout, None);
        assert_eq!(dump.action, SmtTimeoutAction::Panic);
        assert_eq!(dump.directory, std::path::Path::new("output/smt-timeout"));
        assert_eq!(dump.limit, 5);

        let matches = opts.parse(["--smt-timeout-action", "silent", "--smt-timeout-dump-limit", "0"]).unwrap();
        let (_, dump) = parse_smt_timeout_options(&matches, None).unwrap();
        assert_eq!(dump.action, SmtTimeoutAction::Silent);
        assert_eq!(dump.limit, 0);

        let matches = opts.parse(["--smt-timeout-action", "unknown"]).unwrap();
        assert!(parse_smt_timeout_options(&matches, None).unwrap_err().contains("--smt-timeout-action"));
    }

    #[test]
    fn smt_timeout_cli_checks_feature_and_rejects_old_options() {
        let mut opts = getopts::Options::new();
        add_smt_timeout_options(&mut opts);
        let matches = opts.parse(["--smt-timeout", "2m"]).unwrap();
        let parsed = parse_smt_timeout_options(&matches, None);
        if cfg!(feature = "smt-thread-interrupt") {
            assert_eq!(parsed.unwrap().0, Some(Duration::from_secs(120)));
            let matches = opts.parse(["--smt-timeout", "0"]).unwrap();
            assert!(parse_smt_timeout_options(&matches, None).unwrap_err().contains("大于 0"));
        } else {
            assert!(parsed.unwrap_err().contains("smt-thread-interrupt"));
        }

        for old in [
            "--slow-query-dump-dir",
            "--slow-query-threshold",
            "--slow-query-dump-limit",
            "--timeout-smt-output",
            "--timeout-smt-dir",
        ] {
            assert!(matches!(opts.parse([old, "5"]), Err(getopts::Fail::UnrecognizedOption(_))));
        }
    }

    #[test]
    fn test_no_subcommand() {
        let matches = make_matches(&[]);
        let result = parse_subcommand(&matches);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("未指定子命令"));
    }

    #[test]
    fn test_unknown_command() {
        let matches = make_matches(&["foobar"]);
        let result = parse_subcommand(&matches);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("foobar"));
    }

    #[test]
    fn test_list_instructions() {
        let matches = make_matches(&["list-instructions"]);
        assert_eq!(parse_subcommand(&matches).unwrap(), Subcommand::ListInstructions);
    }

    #[test]
    fn test_tree_with_instruction() {
        let matches = make_matches(&["tree", "mret"]);
        assert_eq!(parse_subcommand(&matches).unwrap(), Subcommand::Tree { instruction: "mret".to_string() });
    }

    #[test]
    fn test_tree_missing_instruction() {
        let matches = make_matches(&["tree"]);
        let result = parse_subcommand(&matches);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("tree"));
    }

    #[test]
    fn test_solve_state_no_filter() {
        let matches = make_matches(&["solve-state"]);
        assert_eq!(
            parse_subcommand(&matches).unwrap(),
            Subcommand::SolveState { clauses: vec![], extensions: vec![], instruction_names: vec![], run_all: false }
        );
    }

    #[test]
    fn test_solve_state_with_clause() {
        let matches = make_matches(&["solve-state", "--clause", "zADD"]);
        assert_eq!(
            parse_subcommand(&matches).unwrap(),
            Subcommand::SolveState {
                clauses: vec!["zADD".to_string()],
                extensions: vec![],
                instruction_names: vec![],
                run_all: false,
            }
        );
    }

    #[test]
    fn test_solve_state_with_extension() {
        let matches = make_matches(&["solve-state", "--extension", "i"]);
        assert_eq!(
            parse_subcommand(&matches).unwrap(),
            Subcommand::SolveState {
                clauses: vec![],
                extensions: vec!["i".to_string()],
                instruction_names: vec![],
                run_all: false,
            }
        );
    }

    #[test]
    fn test_solve_state_with_instruction_name() {
        let matches = make_matches(&["solve-state", "--instruction-name", "add"]);
        assert_eq!(
            parse_subcommand(&matches).unwrap(),
            Subcommand::SolveState {
                clauses: vec![],
                extensions: vec![],
                instruction_names: vec!["add".to_string()],
                run_all: false,
            }
        );
    }

    #[test]
    fn test_solve_state_with_all() {
        let matches = make_matches(&["solve-state", "--all"]);
        assert_eq!(
            parse_subcommand(&matches).unwrap(),
            Subcommand::SolveState { clauses: vec![], extensions: vec![], instruction_names: vec![], run_all: true }
        );
    }

    #[test]
    fn test_solve_state_with_multiple_filters() {
        let matches =
            make_matches(&["solve-state", "--clause", "zSTORE", "--extension", "i", "--instruction-name", "add"]);
        assert_eq!(
            parse_subcommand(&matches).unwrap(),
            Subcommand::SolveState {
                clauses: vec!["zSTORE".to_string()],
                extensions: vec!["i".to_string()],
                instruction_names: vec!["add".to_string()],
                run_all: false,
            }
        );
    }

    #[test]
    fn test_debug_instruction_removed() {
        let matches = make_matches(&["debug-instruction"]);
        let result = parse_subcommand(&matches);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("debug-instruction"));
    }

    #[test]
    fn test_debug_clause_args_removed() {
        let matches = make_matches(&["debug-clause-args"]);
        let result = parse_subcommand(&matches);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("debug-clause-args"));
    }

    #[test]
    fn test_debug_clause_args_yaml_removed() {
        let matches = make_matches(&["debug-clause-args-yaml"]);
        let result = parse_subcommand(&matches);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("debug-clause-args-yaml"));
    }

    #[test]
    fn export_dag_resolves_single_nested_cache_and_rejects_multiple() {
        use std::time::{SystemTime, UNIX_EPOCH};

        struct TempDir(std::path::PathBuf);
        impl Drop for TempDir {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }

        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let root = TempDir(std::env::temp_dir().join(format!("isla-export-dag-test-{}-{nanos}", std::process::id())));
        let single_parent = root.0.join("single_parent");
        let leaf1 = single_parent.join("nested/ITYPE");
        std::fs::create_dir_all(&leaf1).unwrap();
        std::fs::write(leaf1.join("manifest.json"), b"{\"clause\":\"zITYPE\"}").unwrap();
        std::fs::write(leaf1.join("paths.bin"), b"stub").unwrap();
        std::fs::write(leaf1.join("segments.bin"), b"stub").unwrap();

        let resolved =
            resolve_export_dag_cache_dir(&[single_parent.clone()], isarch::path_cache::Encoding::Bin).unwrap();
        assert_eq!(resolved, leaf1);

        let leaf2 = single_parent.join("nested/BTYPE");
        std::fs::create_dir_all(&leaf2).unwrap();
        std::fs::write(leaf2.join("manifest.json"), b"{\"clause\":\"zBTYPE\"}").unwrap();
        std::fs::write(leaf2.join("paths.bin"), b"stub").unwrap();
        std::fs::write(leaf2.join("segments.bin"), b"stub").unwrap();

        let err = resolve_export_dag_cache_dir(&[single_parent], isarch::path_cache::Encoding::Bin).unwrap_err();
        assert_eq!(err, "错误：export-dag 仅支持单个路径缓存目录，但共发现 2 个缓存目录；请指定单一叶子缓存目录");
    }

    #[test]
    fn replay_dag_cov_subcommand_requires_cache_manifest_and_output() {
        let mut opts = getopts::Options::new();
        isarch::path_cache::Options::add_cli(&mut opts);
        opts.optopt("", "replay-manifest", "", "<path>");
        opts.optopt("", "replay-output", "", "<path>");
        opts.optopt("", "interval", "", "<secs>");
        opts.optopt("", "replay-timeseries-output", "", "<path>");
        opts.optmulti("", "filter-model-exception", "", "<constructor>");

        // Missing required flags -> error.
        let m_missing = opts.parse(["replay-dag-cov"]).unwrap();
        assert!(parse_subcommand(&m_missing).is_err());

        // All required flags present without --interval -> Ok(ReplayDagCov).
        let m_ok = opts
            .parse([
                "--path-cache-read",
                "/tmp/cache",
                "--replay-manifest",
                "/tmp/elves.txt",
                "--replay-output",
                "/tmp/out.jsonl",
                "replay-dag-cov",
            ])
            .unwrap();
        assert_eq!(parse_subcommand(&m_ok).unwrap(), Subcommand::ReplayDagCov);

        // --filter-model-exception is rejected for replay-dag-cov instead of silently ignored.
        let m_filter = opts
            .parse([
                "--path-cache-read",
                "/tmp/cache",
                "--replay-manifest",
                "/tmp/elves.txt",
                "--replay-output",
                "/tmp/out.jsonl",
                "--filter-model-exception",
                "E_Illegal_Instruction",
                "replay-dag-cov",
            ])
            .unwrap();
        assert!(parse_subcommand(&m_filter).is_err());

        // --replay-timeseries-output without --interval is rejected.
        let m_ts_no_interval = opts
            .parse([
                "--path-cache-read",
                "/tmp/cache",
                "--replay-manifest",
                "/tmp/elves.txt",
                "--replay-output",
                "/tmp/out.jsonl",
                "--replay-timeseries-output",
                "/tmp/ts.jsonl",
                "replay-dag-cov",
            ])
            .unwrap();
        assert!(parse_subcommand(&m_ts_no_interval).is_err());
    }

    #[test]
    fn fuzz_dag_cov_cli_options_validate_interval_and_default_output() {
        let mut opts = getopts::Options::new();
        opts.optopt("", "fuzz-mode", "", "<mode>");
        opts.optopt("", "fuzz-scenario", "", "<id>");
        opts.optopt("", "fuzz-output", "", "<dir>");
        opts.optopt("", "fuzz-corpus", "", "<path>");
        opts.optopt("", "fuzz-inputs", "", "<path>");
        opts.optopt("", "fuzz-mutations", "", "<path>");
        opts.optopt("", "fuzz-seed", "", "<u64>");
        opts.optopt("", "fuzz-budget", "", "<n>");
        opts.optopt("", "fuzz-producers", "", "<n>");
        opts.optopt("", "fuzz-class-limit", "", "<n>");
        opts.optopt("", "fuzz-control-percent", "", "<n>");
        opts.optflag("", "fuzz-certify-all", "");
        opts.optopt("", "fuzz-known-bug-policy", "", "<p>");
        opts.optopt("", "difftest-known-bugs", "", "<p>");
        opts.optflag("", "fuzz-dag-cov", "");
        opts.optopt("", "fuzz-dag-cov-interval", "", "<secs>");
        opts.optopt("", "fuzz-dag-cov-output", "", "<path>");
        opts.optopt("", "check-samples", "", "<p>");
        opts.optopt("", "check-samples-judge", "", "<p>");
        opts.optopt("", "judge-resident", "", "<p>");
        opts.optopt("", "judge-resident-out", "", "<p>");
        opts.optflag("", "judge-resident-fast", "");
        opts.optopt("", "judge-resident-batch-size", "", "<n>");

        let base =
            ["--fuzz-mode", "campaign", "--fuzz-scenario", "S", "--fuzz-output", "/tmp/fuzz-out", "--fuzz-dag-cov"];
        let parsed = isarch::fuzz::Options::parse(&opts.parse(base).unwrap()).unwrap();
        assert!(parsed.dag_cov_enabled);
        assert_eq!(parsed.dag_cov_interval_secs, 120);
        assert_eq!(
            parsed.dag_cov_output_path(),
            std::path::PathBuf::from("/tmp/fuzz-out/dag-coverage-timeseries.jsonl")
        );

        let custom = [
            "--fuzz-mode",
            "campaign",
            "--fuzz-scenario",
            "S",
            "--fuzz-output",
            "/tmp/fuzz-out",
            "--fuzz-dag-cov",
            "--fuzz-dag-cov-interval",
            "30",
            "--fuzz-dag-cov-output",
            "/tmp/custom.jsonl",
        ];
        let parsed_custom = isarch::fuzz::Options::parse(&opts.parse(custom).unwrap()).unwrap();
        assert_eq!(parsed_custom.dag_cov_interval_secs, 30);
        assert_eq!(parsed_custom.dag_cov_output_path(), std::path::PathBuf::from("/tmp/custom.jsonl"));

        let zero_interval = [
            "--fuzz-mode",
            "campaign",
            "--fuzz-scenario",
            "S",
            "--fuzz-output",
            "/tmp/fuzz-out",
            "--fuzz-dag-cov",
            "--fuzz-dag-cov-interval",
            "0",
        ];
        assert!(isarch::fuzz::Options::parse(&opts.parse(zero_interval).unwrap()).is_err());

        let judge_only = [
            "--fuzz-mode",
            "judge-only",
            "--fuzz-scenario",
            "S",
            "--fuzz-output",
            "/tmp/fuzz-out",
            "--fuzz-corpus",
            "/tmp/corpus.jsonl",
            "--fuzz-inputs",
            "/tmp/mutants.jsonl",
            "--fuzz-dag-cov",
        ];
        assert!(isarch::fuzz::Options::parse(&opts.parse(judge_only).unwrap()).is_err());

        let replay_log = [
            "--fuzz-mode",
            "replay-log",
            "--fuzz-scenario",
            "S",
            "--fuzz-output",
            "/tmp/fuzz-out",
            "--fuzz-corpus",
            "/tmp/corpus.jsonl",
            "--fuzz-mutations",
            "/tmp/mutations.json",
            "--fuzz-dag-cov",
        ];
        assert!(isarch::fuzz::Options::parse(&opts.parse(replay_log).unwrap()).is_err());

        // --fuzz-dag-cov-output / --fuzz-dag-cov-interval without --fuzz-dag-cov are rejected.
        let orphan_out = [
            "--fuzz-mode",
            "campaign",
            "--fuzz-scenario",
            "S",
            "--fuzz-output",
            "/tmp/fuzz-out",
            "--fuzz-dag-cov-output",
            "/tmp/ts.jsonl",
        ];
        assert!(isarch::fuzz::Options::parse(&opts.parse(orphan_out).unwrap()).is_err());

        let orphan_interval = [
            "--fuzz-mode",
            "campaign",
            "--fuzz-scenario",
            "S",
            "--fuzz-output",
            "/tmp/fuzz-out",
            "--fuzz-dag-cov-interval",
            "30",
        ];
        assert!(isarch::fuzz::Options::parse(&opts.parse(orphan_interval).unwrap()).is_err());
    }
}
