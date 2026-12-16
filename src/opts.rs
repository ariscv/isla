// BSD 2-Clause License
//
// Copyright (c) 2020 Alasdair Armstrong
// Copyright (c) 2020 Brian Campbell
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

use getopts::{Matches, Options};
use isla_lib::ir_lexer::new_ir_lexer;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::ffi::OsStr;
use std::fs::File;
use std::io::prelude::*;
use std::path::{Path, PathBuf};
use std::process::exit;

use isla_lib::bitvector::BV;
use isla_lib::config::ISAConfig;
use isla_lib::ir;
use isla_lib::ir::linearize;
use isla_lib::ir::partial_linearize;
use isla_lib::ir::serialize::{read_serialized_architecture, DeserializedArchitecture, SerializationError};
use isla_lib::ir::*;
use isla_lib::ir_parser;
use isla_lib::log;
use isla_lib::smt::{configure_solver, z3_version, Tactic, Z3Backend};
use isla_lib::smt_parser;
use isla_lib::value_parser;
use isla_lib::zencode;

fn tool_name() -> Option<String> {
    match std::env::current_exe() {
        Ok(path) => Some(path.components().last()?.as_os_str().to_str()?.to_string()),
        Err(_) => None,
    }
}

pub fn print_usage(opts: &Options, free: &str, code: i32) -> ! {
    let tool = match tool_name() {
        Some(name) => name,
        None => "[tool]".to_string(),
    };
    let brief = format!("Usage: {} [options]{}{}", tool, if free.is_empty() { "" } else { " " }, free);
    // 共享解析器只在公共帮助中展示常规选项。
    for line in opts.usage(&brief).lines().filter(|line| !line.contains("--judge-resident")) {
        eprintln!("{line}");
    }
    exit(code)
}

const VERSION: &str = env!("CARGO_PKG_VERSION");

pub fn print_version() -> ! {
    eprintln!("v{}/z3-{}", VERSION, z3_version());
    exit(0)
}

fn path_merge_toggle() -> &'static isla_lib::config::path_merge::PathMergeCli {
    use isla_lib::config::path_merge::{PathMergeCli, PATH_MERGE_CLI};
    PATH_MERGE_CLI
        .iter()
        .find(|option| matches!(option, PathMergeCli::Toggle { .. }))
        .expect("路径合并启用参数必须已定义")
}

pub fn add_path_merge_flags(opts: &mut Options) {
    let isla_lib::config::path_merge::PathMergeCli::Toggle { enable, disable, help, disable_help, .. } =
        path_merge_toggle()
    else {
        unreachable!("路径合并启用参数必须是一对开关")
    };
    opts.optopt("", "path-merge-config", "用独立 TOML 整体替换 -C 的 [path_merge]，具体命令行参数优先", "<path>");
    opts.optopt("", "execution-limits-config", "用独立 TOML 整体替换 -C 的 [execution_limits]", "<path>");
    opts.optflag("", enable, help);
    opts.optflag("", disable, disable_help);
}

pub fn apply_execution_files(matches: &Matches, config: &mut isla_lib::config::ExecutionConfig) -> Result<(), String> {
    if let Some(path) = matches.opt_str("execution-limits-config") {
        config.execution_limits = isla_lib::config::ExecutionLimitsConfig::from_file(path)?;
    }
    if let Some(path) = matches.opt_str("path-merge-config") {
        config.path_merge = isla_lib::config::PathMergeConfig::from_file(path)?;
    }
    if config.execution_limits.strict || config.path_merge.strict {
        let path = matches.opt_str("arch").expect("必须指定 IR 文件");
        let contents = std::fs::read(path).map_err(|error| format!("无法读取 IR：{error}"))?;
        let digest = format!("{:x}", Sha256::digest(&contents));
        config.execution_limits.validate_ir_sha256(&digest)?;
        config.path_merge.validate_ir_sha256(&digest)?;
    }
    Ok(())
}

/// 普通执行和性质验证都必须用 SMT 认证路径。
pub fn configure_smt_execution(
    matches: &Matches,
    config: &mut isla_lib::config::ExecutionConfig,
) -> Result<(), String> {
    apply_execution_files(matches, config)?;
    if let Some(enabled) = path_merge_cli(matches)? {
        config.path_merge.enabled = Some(enabled);
    }
    let options = isla_lib::smt::SolverOptions::from_config(config);
    if options.no_smt {
        return Err("no_smt 只支持 solve-state --path-cache-only --path-cache-write".into());
    }
    isla_lib::smt::configure_solver_options(options);
    Ok(())
}

pub fn path_merge_cli(matches: &getopts::Matches) -> Result<Option<bool>, &'static str> {
    let isla_lib::config::path_merge::PathMergeCli::Toggle { enable, disable, conflict, .. } = path_merge_toggle()
    else {
        unreachable!("路径合并启用参数必须是一对开关")
    };
    match (matches.opt_present(enable), matches.opt_present(disable)) {
        (true, true) => Err(conflict),
        (true, false) => Ok(Some(true)),
        (false, true) => Ok(Some(false)),
        (false, false) => Ok(None),
    }
}

pub fn common_opts() -> Options {
    let mut opts = Options::new();
    opts.optopt("T", "threads", "use this many worker threads", "<n>");
    opts.optopt("A", "arch", "load architecture file", "<file>");
    opts.optopt("C", "config", "load custom config for architecture", "<file>");
    opts.optopt("", "toolchain", "use specified toolchain from config", "<name>");
    opts.optmulti("R", "register", "set a register, via the reset_registers builtin", "<register>=<value>");
    opts.optmulti("I", "initial", "set a register in the initial state", "<register>=<value>");
    opts.optflag("h", "help", "print this help message");
    opts.optflag("", "verbose", "print verbose output");
    opts.optopt("D", "debug", "set debugging flags", "<flags>");
    opts.optmulti("", "probe", "trace specified function calls or location assignments in debug output", "<id>");
    opts.optflag("", "probe-all", "probe everything (very verbose)");
    opts.optmulti("", "probe-function", "probe everything under the specified function (very verbose)", "<id>");
    opts.optmulti("", "trace-function", "trace specified function calls in the trace output", "<id>");
    opts.optflag("", "trace-all", "trace everything");
    opts.optmulti("L", "linearize", "rewrite function into linear form", "<id>");
    opts.optmulti("P", "partial-linearize", "rewrite function into linear form", "<id>");
    opts.optopt("S", "source", "directory containing the Sail source used to generate the IR", "<path>");
    opts.optflag("", "test-linearize", "test that linearization rewrite has been performed correctly");
    opts.optmulti("", "abstract", "make function abstract", "<id>");
    opts.optmulti("", "debug-id", "print the name of an interned identifier (for debugging)", "<name id>");
    opts.optmulti("", "reset-constraint", "property to enforce at the reset_registers builtin", "<constraint>");
    opts.optmulti("", "fun-assumption", "add an assumption about the behaviour of a Sail function", "<assumption>");
    opts.optflag("", "no-model-reg-init", "don't use register initializers from the model");
    opts.optopt("", "z3-backend", "选择 sat_lowering 的求解后端（默认 cadical）", "<cadical|kissat|bitwuzla|z3>");
    opts.optopt("", "tastic", "指定 Z3 tactic：default、qfaufbv、qffp、smt（默认 default）", "<name>");
    opts.optflag("", "version", "print out version and stop.");
    opts
}

/// An architecture passed on the command line (via the -A flag) can
/// either be an unparsed Sail IR file, or a serialized pre-parsed
/// file.
pub enum Architecture<B> {
    Unparsed(String),
    Deserialized(DeserializedArchitecture<B>),
}

fn parse_ir<'input, B: BV>(contents: &'input str, symtab: &mut Symtab<'input>) -> Vec<Def<Name, B>> {
    match ir_parser::IrParser::new().parse(symtab, new_ir_lexer(contents)) {
        Ok(ir) => ir,
        Err(parse_error) => {
            eprintln!("Parse error: {}", parse_error);
            exit(1)
        }
    }
}

fn load_ir<P, B>(hasher: &mut Sha256, file: P) -> Result<Architecture<B>, SerializationError>
where
    P: AsRef<Path>,
    B: BV,
{
    use SerializationError::*;

    let file = file.as_ref();
    if !file.exists() {
        eprintln!("-A/--architecture file '{}' does not exist", file.display());
        exit(1)
    }

    match file.extension().and_then(OsStr::to_str) {
        Some("irx") => read_serialized_architecture(file, true).map(Architecture::Deserialized),
        _ => {
            let mut buf = File::open(file).map_err(IOError)?;
            let mut contents = String::new();
            buf.read_to_string(&mut contents).map_err(IOError)?;
            hasher.input(&contents);
            Ok(Architecture::Unparsed(contents))
        }
    }
}

pub struct CommonOpts<'ir, B> {
    pub num_threads: usize,
    pub arch: Vec<Def<Name, B>>,
    pub symtab: Symtab<'ir>,
    pub type_info: IRTypeInfo,
    pub isa_config: ISAConfig<B>,
    pub merged_config: toml::Value,
    pub source_path: Option<PathBuf>,
}

pub fn parse<B: BV>(hasher: &mut Sha256, opts: &Options) -> (Matches, Architecture<B>) {
    let matches = parse_matches(opts);
    let arch = architecture(hasher, &matches);
    (matches, arch)
}

pub fn parse_matches(opts: &Options) -> Matches {
    let args: Vec<String> = std::env::args().collect();

    let matches = match opts.parse(&args[1..]) {
        Ok(m) => m,
        Err(f) => {
            println!("{}", f);
            print_usage(opts, "", 1)
        }
    };

    if matches.opt_present("help") {
        print_usage(opts, "", 0)
    }

    if matches.opt_present("version") {
        print_version()
    }

    let tactic = match matches.opt_str("tastic") {
        Some(name) => name.parse::<Tactic>().unwrap_or_else(|error| {
            eprintln!("{error}");
            print_usage(opts, "", 1)
        }),
        None => Tactic::default(),
    };
    let backend = matches.opt_str("z3-backend").map_or_else(Z3Backend::default, |name| {
        name.parse::<Z3Backend>().unwrap_or_else(|error| {
            eprintln!("{error}");
            print_usage(opts, "", 1)
        })
    });
    if backend == Z3Backend::Bitwuzla && !Z3Backend::BITWUZLA_AVAILABLE {
        eprintln!("当前构建未启用 Bitwuzla，请设置 ISLA_BITWUZLA_PREFIX 后重新构建");
        print_usage(opts, "", 1)
    }
    configure_solver(tactic, backend);

    let debug_opts = matches.opt_str("debug").unwrap_or_else(|| "".to_string());
    let logging_flags =
        (if matches.opt_present("verbose") { log::VERBOSE } else { 0u32 }) | log::flags_from_debug_opts(&debug_opts);
    log::set_flags(logging_flags);

    matches
}

pub fn architecture<B: BV>(hasher: &mut Sha256, matches: &Matches) -> Architecture<B> {
    let file = matches.opt_str("arch").unwrap_or_else(|| {
        eprintln!("缺少必需选项 --arch");
        exit(1);
    });
    load_ir(hasher, &file).unwrap_or_else(|error| {
        eprintln!("Error when loading architecture: {error}");
        exit(1)
    })
}

pub fn reset_from_string<B: BV>(arg: String, symtab: &Symtab, type_info: &IRTypeInfo) -> (Loc<Name>, URVal<B>) {
    match value_parser::UAssignParser::new().parse::<B, _, _>(symtab, type_info, new_ir_lexer(&arg)) {
        Ok((loc, value)) => {
            if let Some(loc) = symtab.get_loc(&loc) {
                (loc, value)
            } else {
                eprintln!("Register {:?} does not exist in the specified architecture", loc);
                exit(1)
            }
        }
        Err(_) => {
            eprintln!("Could not parse register assignment: {}", arg);
            exit(1)
        }
    }
}

fn default_parallelism() -> usize {
    std::thread::available_parallelism().map(usize::from).unwrap_or(1)
}

pub fn parse_with_arch<'ir, B: BV>(
    hasher: &mut Sha256,
    opts: &Options,
    matches: &Matches,
    arch: &'ir Architecture<B>,
) -> CommonOpts<'ir, B> {
    parse_with_arch_config(hasher, opts, matches, arch, matches.opt_str("config").as_deref())
}

pub fn parse_with_arch_config<'ir, B: BV>(
    hasher: &mut Sha256,
    opts: &Options,
    matches: &Matches,
    arch: &'ir Architecture<B>,
    config: Option<&str>,
) -> CommonOpts<'ir, B> {
    let num_threads = match matches.opt_get_default("threads", default_parallelism()) {
        Ok(t) => t,
        Err(f) => {
            eprintln!("Could not parse --threads option: {}", f);
            print_usage(opts, "", 1)
        }
    };

    let (mut symtab, mut arch) = match arch {
        Architecture::Unparsed(arch) => {
            let mut symtab = Symtab::new();
            let arch = parse_ir(arch, &mut symtab);
            (symtab, arch)
        }
        Architecture::Deserialized(arch) => {
            let symtab = Symtab::from_raw_table(&arch.strings, &arch.files);
            (symtab, arch.ir.clone())
        }
    };

    let type_info = IRTypeInfo::new(&arch);

    // Sometimes our debug output prints interned identifiers which
    // are just wrapped u32 numbers (as the code printing may not have
    // access to the symbol table). This flag allows us to print their
    // original name.
    matches.opt_strs("debug-id").iter().for_each(|arg| {
        if let Ok(id) = arg.parse::<u32>() {
            let id_str = zencode::decode(symtab.to_str(Name::from_u32(id)));
            eprintln!("Identifier {} is {}", id, id_str)
        } else {
            eprintln!("--debug-id argument '{}' must be an integer", arg);
            exit(1)
        }
    });

    let loaded = if let Some(file) = config {
        match isla::model_config::load(
            hasher,
            file,
            matches.opt_str("toolchain").as_deref(),
            &symtab,
            &type_info,
            &arch,
        ) {
            Ok(isa_config) => isa_config,
            Err(e) => {
                eprintln!("{}", e);
                exit(1)
            }
        }
    } else {
        eprintln!("A configuration must be supplied with the -C/--config flag");
        exit(1)
    };

    let mut isa_config = loaded.isa;
    let merged_config = loaded.merged;

    matches.opt_strs("probe").iter().for_each(|arg| {
        if let Some(id) = symtab.get(&zencode::encode(arg)) {
            isa_config.probes.insert(id);
        } else {
            // Also allow raw names, such as throw_location
            if let Some(id) = symtab.get(arg) {
                isa_config.probes.insert(id);
            } else {
                eprintln!("Function {} does not exist in the specified architecture", arg);
                exit(1)
            }
        }
    });

    if matches.opt_present("probe-all") {
        isa_config.probes.extend(symtab.all_names());
    }

    matches.opt_strs("probe-function").iter().for_each(|arg| {
        if let Some(id) = symtab.get(&zencode::encode(arg)) {
            isa_config.probe_functions.insert(id);
        } else {
            eprintln!("probe-function: Function {} does not exist in the specified architecture", arg);
            exit(1)
        }
    });

    matches.opt_strs("trace-function").iter().for_each(|arg| {
        if let Some(id) = symtab.get(&zencode::encode(arg)) {
            isa_config.trace_functions.insert(id);
        } else {
            eprintln!("Function {} does not exist in the specified architecture", arg);
            exit(1)
        }
    });

    if matches.opt_present("trace-all") {
        isa_config.trace_functions.extend(symtab.all_names());
    }

    matches.opt_strs("register").drain(..).for_each(|arg| {
        let (loc, reset) = reset_from_string(arg, &symtab, &type_info);
        isa_config.reset_registers.push((loc, reset));
    });

    matches.opt_strs("initial").iter().for_each(|arg| {
        match value_parser::AssignParser::new().parse(&symtab, &type_info, new_ir_lexer(arg)) {
            Ok((Loc::Id(reg), value)) => {
                if let Some(reg) = symtab.get(&reg) {
                    isa_config.default_registers.insert(reg, value);
                } else {
                    eprintln!("Register {} does not exist in the specified architecture", reg);
                    exit(1)
                }
            }
            _ => {
                eprintln!("Could not parse register assignment: {}", arg);
                exit(1)
            }
        }
    });

    matches.opt_strs("abstract").iter().for_each(|arg| {
        if let Some((id, property_id)) = arg.split_once(|c| c == ' ' || c == ':') {
            let target = symtab.get(&zencode::encode(id.trim()));
            let property = symtab.get(&zencode::encode(property_id.trim()));
            if target.is_none() || property.is_none() {
                eprintln!(
                    "Function {} or property {} could not be found when processing --abstract option",
                    id, property_id
                )
            } else if ir::abstract_function_with_property(&mut arch, &mut symtab, target.unwrap(), property.unwrap())
                .is_none()
            {
                eprintln!("Failed to abstract function {}", id)
            }
        } else if let Some(target) = symtab.get(&zencode::encode(arg)) {
            ir::abstract_function(&mut arch, target)
        } else {
            eprintln!("Function {} could not be found when processing --abstract option", arg)
        }
    });

    if merged_config.get("linearize").is_some() {
        let cli_targets: Vec<_> = matches
            .opt_strs("partial-linearize")
            .into_iter()
            .chain(matches.opt_strs("linearize"))
            .filter_map(|name| symtab.get(&zencode::encode(&name)))
            .collect();
        if let Err(error) = ir::linearize_policy::rewrite_configured(
            &mut arch,
            &mut symtab,
            &type_info,
            &isa_config,
            &merged_config,
            &cli_targets,
            matches.opt_present("test-linearize"),
            num_threads,
        ) {
            eprintln!("{error}");
            exit(1);
        }
    }

    #[rustfmt::skip]
    matches.opt_strs("partial-linearize").iter().for_each(|id| {
        if let Some(target) = symtab.get(&zencode::encode(id)) {
            let mut arg_tys: Option<&[Ty<Name>]> = None;
            let mut ret_ty: Option<&Ty<Name>> = None;

            let mut rewrites = HashMap::new();

            for def in arch.iter() {
                match def {
                    Def::Val(f, tys, ty) if *f == target => {
                        arg_tys = Some(tys);
                        ret_ty = Some(ty)
                    }

                    Def::Fn(f, args, body) if *f == target => {
                        if let (Some(arg_tys), Some(ret_ty)) = (arg_tys, ret_ty) {
                            let rewritten_body = partial_linearize::partial_linearize(body.to_vec(), args, arg_tys, ret_ty, &mut symtab);

                            if matches.opt_present("test-linearize") {
                                let success = linearize::self_test(
                                    num_threads,
                                    arch.clone(),
                                    symtab.clone(),
                                    type_info.clone(),
                                    &isa_config,
                                    args,
                                    arg_tys,
                                    ret_ty,
                                    body.to_vec(),
                                    rewritten_body.to_vec()
                                );
                                if success {
                                    log!(log::VERBOSE, &format!("Successfully proved linearization of {} equivalent", id))
                                } else {
                                    eprintln!("Failed to linearize {}", id);
                                    exit(1)
                                }
                            }

                            rewrites.insert(*f, rewritten_body);
                        } else {
                            eprintln!("Found function body before type signature when processing -P/--partial-linearize option for function {}", id);
                            exit(1)
                        }
                    }

                    _ => (),
                }
            }

            for def in arch.iter_mut() {
                if let Def::Fn(f, _, body) = def {
                    if *f == target {
                        *body = rewrites.remove(f).unwrap()
                    }
                }
            }
        } else {
            eprintln!("Function {} could not be found when processing -P/--partial-linearize option", id)
        }
    });

    #[rustfmt::skip]
    matches.opt_strs("linearize").iter().for_each(|id| {
        if let Some(target) = symtab.get(&zencode::encode(id)) {
            let mut arg_tys: Option<&[Ty<Name>]> = None;
            let mut ret_ty: Option<&Ty<Name>> = None;

            let mut rewrites = HashMap::new();

            for def in arch.iter() {
                match def {
                    Def::Val(f, tys, ty) if *f == target => {
                        arg_tys = Some(tys);
                        ret_ty = Some(ty)
                    }

                    Def::Fn(f, args, body) if *f == target => {
                        if let (Some(arg_tys), Some(ret_ty)) = (arg_tys, ret_ty) {
                            let rewritten_body = linearize::linearize(body.to_vec(), ret_ty, &mut symtab);

                            if matches.opt_present("test-linearize") {
                                let success = linearize::self_test(
                                    num_threads,
                                    arch.clone(),
                                    symtab.clone(),
                                    type_info.clone(),
                                    &isa_config,
                                    args,
                                    arg_tys,
                                    ret_ty,
                                    body.to_vec(),
                                    rewritten_body.to_vec()
                                );
                                if success {
                                    log!(log::VERBOSE, &format!("Successfully proved linearization of {} equivalent", id))
                                } else {
                                    eprintln!("Failed to linearize {}", id);
                                    exit(1)
                                }
                            }

                            rewrites.insert(*f, rewritten_body);
                        } else {
                            eprintln!("Found function body before type signature when processing -L/--linearize option for function {}", id);
                            exit(1)
                        }
                    }

                    _ => (),
                }
            }

            for def in arch.iter_mut() {
                if let Def::Fn(f, _, body) = def {
                    if *f == target {
                        *body = rewrites.remove(f).unwrap()
                    }
                }
            }
        } else {
            eprintln!("Function {} could not be found when processing -L/--linearize option", id)
        }
    });

    for constraint in matches.opt_strs("reset-constraint") {
        // NB: this doesn't have enough information to check if the locations exist
        match smt_parser::ExpParser::new().parse(&constraint) {
            Ok(exp) => isa_config.reset_constraints.push(exp),
            Err(e) => {
                eprintln!("Constraint parse error: {}", e);
                exit(1)
            }
        }
    }

    for assumption in matches.opt_strs("fun-assumption") {
        match smt_parser::FunAssumptionParser::new().parse(&assumption) {
            Ok(asm) => isa_config.function_assumptions.push(asm),
            Err(e) => {
                eprintln!("Function assumption parse error: {}", e);
                exit(1)
            }
        }
    }

    let source_path = matches.opt_str("source").map(PathBuf::from);
    symtab.set_directory(source_path.clone());

    CommonOpts { num_threads, arch, symtab, type_info, isa_config, merged_config, source_path }
}
