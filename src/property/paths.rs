//! property 的路径计数与诊断。性质判定沿用执行器的原收集器。
use std::collections::{BTreeMap, HashMap};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use isla_lib::bitvector::BV;
use isla_lib::error::ExecError;
use isla_lib::executor::{self, LocalFrame, Run, Task, TaskId, TaskState};
use isla_lib::ir::{SharedState, Val, READ_REGISTER_FROM_VECTOR, WRITE_REGISTER_FROM_VECTOR};
use isla_lib::primop_util::{guarded_integer_expr, length_bits, replace_mixed_bits, smt_value};
use isla_lib::smt::{
    checkpoint, enable_scenario_access_events, enable_scenario_join_probes, enable_trace_event_guards,
    smtlib::{Def, Exp, Ty},
    Config, Context, Event, SmtResult, Solver, Sym,
};
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;
use serde::Serialize;

#[path = "control_trace.rs"]
mod control_trace;

pub fn add_options(opts: &mut getopts::Options) {
    opts.optflag("", "path-merging", "启用区域路径合并，策略从 -C 读取");
    opts.optopt("", "expect-paths", "要求可满足的完成路径数恰好为指定值", "<N>");
    opts.optflag("", "print-paths", "打印完成路径数、守卫与返回值");
    opts.optopt("", "dump-paths", "将完成路径的守卫、返回值和合并记录数写入 JSON", "<文件>");
    opts.optflag("", "dump-paths-jsonl", "以 JSONL 导出场景路径和控制边");
    opts.optopt("", "dump-assertions", "将失败断言的守卫和观测寄存器写入 JSON", "<文件>");
    opts.optflag("", "reverse-region-ready", "逆转同一分叉片段的就绪顺序");
    opts.optflag("", "observe-assertion-failures", "将可达断言失败导出为独立场景终态");
    opts.optflag("", "observe-uncaught-exceptions", "将未捕获的 Sail 异常导出为独立场景终态");
    opts.optflag("", "sequential-ram", "用顺序字节数组建模 RAM 读写");
    opts.optflag("", "scenario-observations", "在路径 JSON 中保留场景观测及有序读写和抽象原语事件");
    opts.optmulti("", "join-probe", "从交付的执行迹导出指定函数的各次调用", "<函数>");
    opts.optopt("", "scenario-stats", "输出被测执行的区域尝试数和原生 Z3 检查数", "<文件>");
    opts.optopt("", "merge-diagnostics", "输出区域合并诊断，默认 off", "off|summary|detail");
}

pub struct PathOptions {
    expected: Option<usize>,
    print: bool,
    dump: Option<PathBuf>,
    dump_jsonl: bool,
    dump_assertions: Option<PathBuf>,
    scenario_observations: bool,
    sequential_ram: bool,
    reverse_region_ready: bool,
    observe_assertion_failures: bool,
    observe_uncaught_exceptions: bool,
    scenario_stats: Option<PathBuf>,
    join_probes: Vec<String>,
}

impl PathOptions {
    pub fn parse(matches: &getopts::Matches) -> Result<Self, String> {
        if let Some(mode) = matches.opt_str("merge-diagnostics") {
            executor::stats::merge_diagnostics::configure(&mode)?;
        }
        let dump = matches.opt_str("dump-paths").map(PathBuf::from);
        let dump_assertions = matches.opt_str("dump-assertions").map(PathBuf::from);
        let scenario_observations = matches.opt_present("scenario-observations");
        let dump_jsonl = matches.opt_present("dump-paths-jsonl");
        if dump_jsonl && !scenario_observations {
            return Err("--dump-paths-jsonl 需要 --scenario-observations".into());
        }
        let join_probes = matches.opt_strs("join-probe");
        if !join_probes.is_empty() && !scenario_observations {
            return Err("--join-probe 需要 --scenario-observations".into());
        }
        let observe_assertion_failures = matches.opt_present("observe-assertion-failures");
        let observe_uncaught_exceptions = matches.opt_present("observe-uncaught-exceptions");
        if observe_assertion_failures && !scenario_observations {
            return Err("--observe-assertion-failures 需要 --scenario-observations".into());
        }
        if observe_uncaught_exceptions && !scenario_observations {
            return Err("--observe-uncaught-exceptions 需要 --scenario-observations".into());
        }
        if scenario_observations && dump.is_none() {
            return Err("--scenario-observations 需要 --dump-paths".to_string());
        }
        if dump_assertions.is_some() && !scenario_observations {
            return Err("--dump-assertions 需要 --scenario-observations".to_string());
        }
        Ok(Self {
            expected: matches
                .opt_str("expect-paths")
                .map(|value| value.parse())
                .transpose()
                .map_err(|error| format!("--expect-paths 需要非负整数：{error}"))?,
            print: matches.opt_present("print-paths"),
            dump,
            dump_jsonl,
            dump_assertions,
            scenario_observations,
            sequential_ram: matches.opt_present("sequential-ram"),
            reverse_region_ready: matches.opt_present("reverse-region-ready"),
            observe_assertion_failures,
            observe_uncaught_exceptions,
            scenario_stats: matches.opt_str("scenario-stats").map(PathBuf::from),
            join_probes,
        })
    }

    pub fn task_state<B>(&self, state: TaskState<B>) -> TaskState<B> {
        state.with_reversed_region_ready(self.reverse_region_ready)
    }

    pub fn task<'ir, 'task, B: BV>(
        &self,
        frame: &mut LocalFrame<'ir, B>,
        state: &'task TaskState<B>,
    ) -> Task<'ir, 'task, B> {
        if self.dump_jsonl {
            frame.enable_control_observation();
        }
        let id = TaskId::fresh();
        if self.sequential_ram {
            let context = Context::new(Config::new());
            let mut solver = Solver::new(&context);
            isla_lib::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
            frame.task_with_checkpoint(id, state, checkpoint(&mut solver))
        } else {
            frame.task(id, state)
        }
    }

    pub fn run<'ir, B: BV>(&self, threads: usize, task: Task<'ir, '_, B>, shared: &SharedState<'ir, B>) -> i32 {
        if !self.join_probes.is_empty() {
            let mut probes = std::collections::HashSet::new();
            for probe in &self.join_probes {
                let Some(name) = shared.symtab.get(&zencode::encode(probe)) else {
                    eprintln!("找不到汇合探针 {probe}");
                    return 3;
                };
                if !shared.functions.contains_key(&name) || !probes.insert(name) {
                    eprintln!("汇合探针须为互不相同的 Sail 函数：{probe}");
                    return 3;
                }
            }
            enable_scenario_join_probes(probes);
        }
        if self.scenario_stats.is_some() {
            assert!(shared.execution_stats.enabled(), "--scenario-stats 需要 ISLA_STATS=1");
            isla_lib::smt::enable_native_check_count();
            executor::stats::merge_diagnostics::begin_loop_observations();
        }
        let (passed, path_status) = if self.expected.is_none() && !self.print && self.dump.is_none() {
            let result = Arc::new(AtomicBool::new(true));
            executor::start_multi(threads, None, vec![task], shared, result.clone(), &executor::all_unsat_collector);
            (result.load(Ordering::Acquire), 0)
        } else {
            if self.scenario_observations {
                enable_trace_event_guards();
                enable_scenario_access_events();
            }
            let collected = Arc::new(PathResults {
                passed: AtomicBool::new(true),
                incomplete: AtomicBool::new(false),
                paths: Mutex::new(Vec::new()),
                assertions: self.dump_assertions.as_ref().map(|_| Mutex::new(Vec::new())),
                scenario_observations: self.scenario_observations,
                observe_assertion_failures: self.observe_assertion_failures,
                observe_uncaught_exceptions: self.observe_uncaught_exceptions,
            });
            executor::start_multi(threads, None, vec![task], shared, collected.clone(), &collect_path);
            if executor::stats::merge_diagnostics::enabled() {
                shared.execution_stats.print(shared);
            }
            (collected.passed.load(Ordering::Acquire), self.report(&collected))
        };
        if let Some(file) = &self.scenario_stats {
            let mut data = serde_json::json!({
                "region_attempts": shared.execution_stats.merge_json()["attempts"],
                "native_z3_checks": isla_lib::smt::native_check_count(),
            });
            if let Some(observations) = executor::stats::merge_diagnostics::loop_observations() {
                data["loop_observations"] = observations;
            }
            let result = File::create(file)
                .map_err(serde_json::Error::io)
                .and_then(|file| serde_json::to_writer_pretty(file, &data));
            if let Err(error) = result {
                eprintln!("无法写入场景计数 JSON {}：{error}", file.display());
                return 3;
            }
        }
        println!("{}", if passed { "ok" } else { "fail" });
        if path_status == 0 {
            i32::from(!passed)
        } else {
            path_status
        }
    }

    fn report(&self, collected: &PathResults) -> i32 {
        let mut paths = collected.paths.lock().unwrap();
        paths.sort_by(|a, b| (&a.guard_smtlib, &a.return_value).cmp(&(&b.guard_smtlib, &b.return_value)));
        let complete = paths.iter().filter(|path| path.terminal.is_none()).count();
        let wrong_count = self.expected.is_some_and(|n| n != complete);
        let incomplete = collected.incomplete.load(Ordering::Acquire);
        println!("Paths: {complete}");
        if self.print || wrong_count || incomplete {
            for (i, path) in paths.iter().enumerate() {
                println!(
                    "路径 {}，返回 {}，合并记录 {}\n{}",
                    i + 1,
                    path.return_value,
                    path.merge_records,
                    path.guard_smtlib.trim_end()
                );
            }
        }
        if wrong_count {
            eprintln!("期望 {} 条完成路径，实际 {} 条", self.expected.unwrap(), complete);
        }
        if incomplete {
            eprintln!("至少一条路径未完成或求解失败");
        }
        if let Some(file) = &self.dump {
            let result = File::create(file).map_err(serde_json::Error::io).and_then(|file| {
                let mut writer = BufWriter::new(file);
                if self.dump_jsonl {
                    for path in paths.iter() {
                        serde_json::to_writer(&mut writer, path)?;
                        writer.write_all(b"\n").map_err(serde_json::Error::io)?;
                    }
                } else {
                    serde_json::to_writer_pretty(&mut writer, &*paths)?;
                }
                writer.flush().map_err(serde_json::Error::io)
            });
            if let Err(error) = result {
                eprintln!("无法写入路径 JSON {}：{error}", file.display());
                return 3;
            }
        }
        if let Some(file) = &self.dump_assertions {
            let mut assertions = collected.assertions.as_ref().unwrap().lock().unwrap();
            assertions.sort_by(|a, b| a.guard_smtlib.cmp(&b.guard_smtlib));
            let result = File::create(file)
                .map_err(serde_json::Error::io)
                .and_then(|file| serde_json::to_writer_pretty(file, &*assertions));
            if let Err(error) = result {
                eprintln!("无法写入失败断言 JSON {}：{error}", file.display());
                return 3;
            }
        }
        if incomplete {
            3
        } else if wrong_count {
            2
        } else {
            0
        }
    }
}

#[derive(Serialize)]
struct PathSummary {
    guard_smtlib: String,
    return_value: String,
    merge_records: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    control_events: Option<Vec<control_trace::ControlEvent>>,
    register_writes: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    register_values: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    register_initialized: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    terminal: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    exception: Option<ExceptionSummary>,
    #[serde(skip_serializing_if = "Option::is_none")]
    memory_events: Option<Vec<MemoryEvent>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    memory_event_guards: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    register_reads: Option<Vec<RegisterRead>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    register_write_events: Option<Vec<RegisterWrite>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    abstract_calls: Option<Vec<AbstractCall>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    join_probes: Vec<JoinProbe>,
}

#[derive(Serialize)]
struct ExceptionSummary {
    constructor: String,
    payload: String,
}

#[derive(Serialize)]
struct MemoryEvent {
    trace_index: usize,
    operation: &'static str,
    kind: Option<String>,
    address: String,
    bytes: u32,
    data: String,
    tag: Option<String>,
    exclusive: bool,
    ifetch: bool,
    region: &'static str,
}

#[derive(Serialize)]
struct RegisterRead {
    trace_index: usize,
    register: String,
    accessors: Vec<String>,
    data: String,
    guard_smtlib: String,
}

#[derive(Serialize)]
struct RegisterWrite {
    trace_index: usize,
    register: String,
    data: String,
    guard_smtlib: String,
}

#[derive(Serialize)]
struct AbstractCall {
    trace_index: usize,
    primitive: String,
    args: Vec<String>,
    guard_smtlib: String,
}

#[derive(Serialize)]
struct JoinProbe {
    probe: String,
    occurrence: usize,
    guard_smtlib: String,
}

struct PathResults {
    passed: AtomicBool,
    incomplete: AtomicBool,
    paths: Mutex<Vec<PathSummary>>,
    assertions: Option<Mutex<Vec<PathSummary>>>,
    scenario_observations: bool,
    observe_assertion_failures: bool,
    observe_uncaught_exceptions: bool,
}

fn value_expression<B: BV>(
    value: &Val<B>,
    solver: &mut Solver<B>,
    shared: &SharedState<B>,
    observed: &mut Option<HashMap<Sym, Sym>>,
) -> String {
    assert!(!value.contains_sym_bits(), "观测的位宽必须在执行器出口收束");
    if observed.is_some() {
        match value {
            Val::MixedBits(_) => {
                let value = replace_mixed_bits(value.clone(), solver, SourceLoc::unknown()).unwrap();
                return value_expression(&value, solver, shared, observed);
            }
            Val::I64(_) | Val::I128(_) => {
                return solver.exp_to_str(&smt_value(value, SourceLoc::unknown()).unwrap());
            }
            Val::Guarded(..) => {
                if let Ok(expression) = guarded_integer_expr(value, SourceLoc::unknown()) {
                    let symbol = solver.define_const(expression, SourceLoc::unknown());
                    return value_expression(&Val::Symbolic(symbol), solver, shared, observed);
                }
            }
            _ => (),
        }
    }
    match value {
        Val::Symbolic(sym) => {
            // 别名把观测值引用的符号带进 SMT 导出，也让重放器只需读取一个标量。
            let sym = observed.as_mut().map_or(*sym, |aliases| {
                *aliases.entry(*sym).or_insert_with(|| {
                    let ty = if solver.is_bool(*sym) {
                        Ty::Bool
                    } else if let Some(width) = solver.length(*sym) {
                        Ty::BitVec(width)
                    } else {
                        return *sym;
                    };
                    let alias = solver.declare_const(ty, SourceLoc::unknown());
                    solver.add(Def::Assert(Exp::Eq(Box::new(Exp::Var(alias)), Box::new(Exp::Var(*sym)))));
                    alias
                })
            });
            solver.exp_to_str(&Exp::Var(sym))
        }
        // 空位向量使用执行迹的现有格式。SMT-LIB 的位向量 sort 要求正位宽。
        Val::Bits(bits) if bits.len() > 0 => solver.exp_to_str(&Exp::Bits(bits.to_vec())),
        _ => value.to_string(shared),
    }
}

fn path_summary<B: BV>(
    value: &Val<B>,
    frame: &LocalFrame<B>,
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
    scenario_observations: bool,
) -> PathSummary {
    let mut observed = scenario_observations.then(HashMap::new);
    let events = solver.trace().to_vec();
    let writes: Vec<_> = events
        .iter()
        .filter_map(|event| match event {
            Event::WriteReg(reg, accessors, value) if accessors.is_empty() => Some((*reg, value.clone())),
            _ => None,
        })
        .collect();
    let control_events = control_trace::collect(frame, shared, |selector| {
        value_expression(&Val::Symbolic(selector), solver, shared, &mut observed)
    });
    let mut memory_events = scenario_observations.then(Vec::new);
    let mut memory_event_guards = scenario_observations.then(Vec::new);
    let mut register_reads = scenario_observations.then(Vec::new);
    let mut register_write_events = scenario_observations.then(Vec::new);
    let mut abstract_calls = scenario_observations.then(Vec::new);
    let mut join_probes = Vec::new();
    if scenario_observations {
        let event_trace: Vec<_> = solver
            .trace()
            .events_with_guards_rev()
            .filter(|(event, _)| {
                event.is_memory_read_or_write()
                    || matches!(
                        event,
                        Event::ReadReg(..)
                            | Event::ScenarioWriteReg { .. }
                            | Event::Abstract { primitive: true, .. }
                            | Event::ScenarioJoinProbe { .. }
                            | Event::Branch { .. }
                            | Event::Cycle
                    )
            })
            .map(|(event, guard)| (event.clone(), guard.cloned()))
            .collect();
        for (trace_index, (event, guard)) in event_trace.iter().rev().enumerate() {
            let selected = match event {
                Event::ScenarioWriteReg { selected, .. } => selected.map(Exp::Var),
                _ => None,
            };
            let guard = match (guard, selected) {
                (Some(guard), Some(selected)) => Some(Exp::And(Box::new(guard.clone()), Box::new(selected))),
                (Some(guard), None) => Some(guard.clone()),
                (None, selected) => selected,
            };
            let guard_smtlib = if let Some(guard) = guard {
                // 别名的等式让 Z3 在守卫文本中保留事件条件所需的全部符号。
                let alias = solver.declare_const(Ty::Bool, SourceLoc::unknown());
                solver.add(Def::Assert(Exp::Eq(Box::new(Exp::Var(alias)), Box::new(guard))));
                solver.exp_to_str(&Exp::Var(alias))
            } else {
                "true".to_string()
            };
            match event {
                Event::ReadReg(reg, accessors, value) => register_reads.as_mut().unwrap().push(RegisterRead {
                    trace_index,
                    register: zencode::decode(shared.symtab.to_str(*reg)),
                    accessors: accessors.iter().map(|accessor| accessor.to_string(&shared.symtab)).collect(),
                    data: value_expression(value, solver, shared, &mut observed),
                    guard_smtlib,
                }),
                Event::ScenarioWriteReg { register, data, .. } => {
                    register_write_events.as_mut().unwrap().push(RegisterWrite {
                        trace_index,
                        register: zencode::decode(shared.symtab.to_str(*register)),
                        data: value_expression(data, solver, shared, &mut observed),
                        guard_smtlib,
                    })
                }
                Event::Abstract { name: READ_REGISTER_FROM_VECTOR, primitive: true, args, return_value } => {
                    // 符号下标的读取在执行迹中是一次摘要。每个输入只观察它选中的寄存器。
                    let [index, Val::Vector(refs), _] = args.as_slice() else {
                        panic!("寄存器组读摘要必须包含下标、引用向量和原值向量")
                    };
                    let width = length_bits(index, solver, SourceLoc::unknown()).unwrap();
                    let index = value_expression(index, solver, shared, &mut observed);
                    let data = value_expression(return_value, solver, shared, &mut observed);
                    for (slot, reg) in refs.iter().enumerate() {
                        let Val::Ref(reg) = reg else { panic!("寄存器组必须包含寄存器引用") };
                        if shared.untraced_registers.contains(reg) || slot.checked_shr(width).is_some_and(|hi| hi != 0)
                        {
                            continue;
                        }
                        register_reads.as_mut().unwrap().push(RegisterRead {
                            trace_index,
                            register: zencode::decode(shared.symtab.to_str(*reg)),
                            accessors: Vec::new(),
                            data: data.clone(),
                            guard_smtlib: format!("(and {guard_smtlib} (= {index} (_ bv{slot} {width})))"),
                        });
                    }
                }
                // 符号写已生成逐槽带守卫的 ScenarioWriteReg，摘要和这些事件描述同一次写。
                Event::Abstract { name: WRITE_REGISTER_FROM_VECTOR, primitive: true, .. } => (),
                Event::Abstract { name, primitive: true, args, .. } => {
                    abstract_calls.as_mut().unwrap().push(AbstractCall {
                        trace_index,
                        primitive: zencode::decode(shared.symtab.to_str(*name)),
                        args: args
                            .iter()
                            .map(|arg| match arg {
                                Val::Bits(bits) if bits.len() == 0 => "#b".to_string(),
                                _ => value_expression(arg, solver, shared, &mut observed),
                            })
                            .collect(),
                        guard_smtlib,
                    })
                }
                Event::ScenarioJoinProbe { name, occurrence } => join_probes.push(JoinProbe {
                    probe: zencode::decode(shared.symtab.to_str(*name)),
                    occurrence: *occurrence,
                    guard_smtlib,
                }),
                Event::Branch { address } => {
                    // 分支公告的位宽由 Sail 签名约束为目标地址的位宽。
                    let width = length_bits(address, solver, SourceLoc::unknown()).unwrap();
                    abstract_calls.as_mut().unwrap().push(AbstractCall {
                        trace_index,
                        primitive: "branch_announce".to_string(),
                        args: vec![
                            value_expression(&Val::I128(i128::from(width)), solver, shared, &mut observed),
                            value_expression(address, solver, shared, &mut observed),
                        ],
                        guard_smtlib,
                    });
                }
                Event::Cycle => abstract_calls.as_mut().unwrap().push(AbstractCall {
                    trace_index,
                    primitive: "cycle_count".to_string(),
                    args: Vec::new(),
                    guard_smtlib,
                }),
                _ => {
                    memory_events.as_mut().unwrap().push(memory_event(
                        trace_index,
                        event,
                        solver,
                        shared,
                        &mut observed,
                    ));
                    memory_event_guards.as_mut().unwrap().push(guard_smtlib);
                }
            }
        }
    }
    let mut register_writes = BTreeMap::new();
    for (reg, value) in writes {
        let name = zencode::decode(shared.symtab.to_str(reg));
        register_writes.entry(name).or_insert_with(|| value_expression(&value, solver, shared, &mut observed));
    }
    let register_values = scenario_observations.then(|| {
        let initialized: BTreeMap<_, _> = frame
            .regs()
            .into_iter()
            .filter_map(|(reg, value)| {
                let name = zencode::decode(shared.symtab.to_str(*reg));
                value.read_last_if_initialized().map(|value| (name, value))
            })
            .collect();
        initialized
            .into_iter()
            .map(|(name, value)| (name, value_expression(value, solver, shared, &mut observed)))
            .collect()
    });
    let register_initialized = scenario_observations.then(|| {
        let registers: BTreeMap<_, _> =
            frame.regs().into_iter().map(|(reg, value)| (zencode::decode(shared.symtab.to_str(*reg)), value)).collect();
        registers
            .into_iter()
            .map(|(name, register)| (name, value_expression(&register.initialization(), solver, shared, &mut observed)))
            .collect()
    });
    let exception = if scenario_observations && matches!(value, Val::Poison) {
        let (Val::Ctor(name, payload), _) = frame.get_exception().expect("异常出口须保留异常值") else {
            panic!("可观测异常须保留单一的 Sail 构造子");
        };
        Some(ExceptionSummary {
            constructor: zencode::decode(shared.symtab.to_str(*name)),
            payload: value_expression(payload, solver, shared, &mut observed),
        })
    } else {
        None
    };
    let return_value = value_expression(value, solver, shared, &mut observed);
    let mut guard = Vec::new();
    solver.write_smtlib(&mut guard).unwrap();
    PathSummary {
        guard_smtlib: String::from_utf8(guard).unwrap(),
        return_value,
        merge_records: frame.region_merge_records().len(),
        control_events,
        register_writes,
        register_values,
        register_initialized,
        terminal: exception.as_ref().map(|_| "uncaught_exception"),
        exception,
        memory_events,
        memory_event_guards,
        register_reads,
        register_write_events,
        abstract_calls,
        join_probes,
    }
}

fn memory_event<B: BV>(
    trace_index: usize,
    event: &Event<B>,
    solver: &mut Solver<B>,
    shared: &SharedState<B>,
    observed: &mut Option<HashMap<Sym, Sym>>,
) -> MemoryEvent {
    let (operation, kind, address, bytes, data, tag, exclusive, ifetch, region) = match event {
        Event::ReadMem { value, read_kind, address, bytes, tag_value, opts, region } => {
            ("read", read_kind, address, bytes, value, tag_value, opts.is_exclusive, opts.is_ifetch, region)
        }
        Event::WriteMem { write_kind, address, data, bytes, tag_value, opts, region, .. } => {
            ("write", write_kind, address, bytes, data, tag_value, opts.is_exclusive(), false, region)
        }
        _ => unreachable!("观测事件必须为访存读写"),
    };
    MemoryEvent {
        trace_index,
        operation,
        kind: kind.symbolic_variables().is_empty().then(|| kind.to_string(shared)),
        address: value_expression(address, solver, shared, observed),
        bytes: *bytes,
        data: value_expression(data, solver, shared, observed),
        tag: tag.as_ref().map(|tag| value_expression(tag, solver, shared, observed)),
        exclusive,
        ifetch,
        region,
    }
}

fn collect_path<'ir, B: BV>(
    tid: usize,
    task_id: TaskId,
    result: Result<(Run<B>, LocalFrame<'ir, B>), (ExecError, LocalFrame<'ir, B>)>,
    shared: &SharedState<'ir, B>,
    mut solver: Solver<B>,
    collected: &PathResults,
) {
    match &result {
        Ok((Run::Finished(value), frame)) => {
            let poison = collected.scenario_observations && matches!(value, Val::Poison);
            if poison && (!collected.observe_uncaught_exceptions || frame.get_exception().is_none()) {
                eprintln!("场景遇到未登记的异常或无值终态：{:?}", frame.get_exception());
                collected.incomplete.store(true, Ordering::Release);
                return;
            }
            match solver.check_sat(SourceLoc::unknown()) {
                SmtResult::Sat => {
                    let summary = if collected.scenario_observations {
                        // 单独重放到未求解的 solver，避免把 Z3 的模型转换器写进守卫。
                        let context = Context::new(Config::new());
                        let mut replay = Solver::from_observation_checkpoint(&context, checkpoint(&mut solver));
                        path_summary(value, frame, shared, &mut replay, true)
                    } else {
                        path_summary(value, frame, shared, &mut solver, false)
                    };
                    collected.paths.lock().unwrap().push(summary);
                }
                SmtResult::Unsat => (),
                SmtResult::Unproven(error) | SmtResult::Error(error) => {
                    eprintln!("路径求解失败：{error}");
                    collected.incomplete.store(true, Ordering::Release);
                }
            }
            if poison {
                return;
            }
        }
        Ok((Run::Exit, frame)) if collected.scenario_observations => match solver.check_sat(SourceLoc::unknown()) {
            SmtResult::Sat => {
                let context = Context::new(Config::new());
                let mut replay = Solver::from_observation_checkpoint(&context, checkpoint(&mut solver));
                let mut summary = path_summary(&Val::Unit, frame, shared, &mut replay, true);
                summary.terminal = Some("exit");
                collected.paths.lock().unwrap().push(summary);
            }
            SmtResult::Unsat => (),
            SmtResult::Unproven(error) | SmtResult::Error(error) => {
                eprintln!("显式退出路径求解失败：{error}");
                collected.incomplete.store(true, Ordering::Release);
            }
        },
        Ok((Run::Dead, _)) => (),
        Ok((Run::Exit | Run::Suspended { .. }, _)) => collected.incomplete.store(true, Ordering::Release),
        Err((ExecError::AssertionFailure(..), frame))
            if collected.observe_assertion_failures || collected.assertions.is_some() =>
        {
            match solver.check_sat(SourceLoc::unknown()) {
                SmtResult::Sat => {
                    let context = Context::new(Config::new());
                    let mut replay = Solver::from_observation_checkpoint(&context, checkpoint(&mut solver));
                    if let Some(assertions) = &collected.assertions {
                        let summary = path_summary(&Val::Unit, frame, shared, &mut replay, true);
                        assertions.lock().unwrap().push(summary);
                    }
                    if collected.observe_assertion_failures {
                        let mut summary = path_summary(&Val::Bool(false), frame, shared, &mut replay, true);
                        summary.terminal = Some("assertion_failure");
                        collected.paths.lock().unwrap().push(summary);
                    }
                }
                SmtResult::Unsat => (),
                SmtResult::Unproven(error) | SmtResult::Error(error) => {
                    eprintln!("断言路径求解失败：{error}");
                    collected.incomplete.store(true, Ordering::Release);
                }
            }
            return;
        }
        Err((error, _)) => {
            eprintln!("路径执行失败：{error:?}");
            collected.incomplete.store(true, Ordering::Release);
        }
    }
    // 收集器求解返回值的否定式。保存原守卫后再交给它。
    executor::all_unsat_collector(tid, task_id, result, shared, solver, &collected.passed);
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::bitvector::b64::B64;
    use isla_lib::executor::ExecutionLimits;
    use isla_lib::ir::{Def, Exp, IRTypeInfo, Instr, Loc, Symtab, Ty, RETURN};

    fn check_diamond_path_events(enabled: bool) {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        symtab.set_files(vec!["diamond.sail"]);
        let prop = symtab.intern("zprop");
        let input = symtab.intern("zx");
        let selected = symtab.intern("zselected");
        let at = |line| SourceLoc::new(0, line, 1, line, 2);
        let defs = [
            Def::Val(prop, vec![Ty::Bool], Ty::Bool),
            Def::Fn(
                prop,
                vec![input],
                vec![
                    Instr::Decl(selected, Ty::Bool, at(10)),
                    Instr::Jump(Exp::Id(input), 4, at(11)),
                    Instr::Copy(Loc::Id(selected), Exp::Bool(false), at(12)),
                    Instr::Goto(5),
                    Instr::Copy(Loc::Id(selected), Exp::Bool(true), at(13)),
                    Instr::Copy(Loc::Id(RETURN), Exp::Id(selected), at(14)),
                    Instr::End,
                ],
            ),
        ];
        let shared = SharedState::<B64>::new(
            symtab,
            &defs,
            IRTypeInfo::new(&defs),
            Default::default(),
            Default::default(),
            Default::default(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let (args, ret, instructions) = &shared.functions[&prop];
        let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(enabled));
        let mut frame = LocalFrame::new(prop, args, ret, None, instructions);
        frame.enable_control_observation();
        let collected = PathResults {
            passed: AtomicBool::new(true),
            incomplete: AtomicBool::new(false),
            paths: Mutex::new(Vec::new()),
            assertions: None,
            scenario_observations: true,
            observe_assertion_failures: false,
            observe_uncaught_exceptions: false,
        };
        executor::start_single(frame.task(TaskId::fresh(), &state), &shared, &collected, &collect_path);
        let paths = collected.paths.into_inner().unwrap();
        assert_eq!(paths.len(), if enabled { 1 } else { 2 });
        let mut targets = Vec::new();
        for path in paths {
            let json = serde_json::to_value(&path).unwrap();
            let native = json["control_events"].as_array().unwrap();
            assert_eq!(native.first().unwrap()["kind"], "entry");
            assert_eq!(native.last().unwrap()["kind"], "end");
            let branches: Vec<_> = native.iter().filter(|event| event["kind"] == "jump").collect();
            assert_eq!(branches.len(), 1);
            assert_eq!(branches[0]["function"], "prop");
            assert_eq!(branches[0]["location"]["line1"], 11);
            let joins: Vec<_> = native.iter().filter(|event| event["kind"] == "join").collect();
            if enabled {
                assert_eq!(joins.len(), 1);
                assert_eq!(joins[0]["pc"], 5);
                assert_eq!(joins[0]["location"]["line1"], 14);
                let parents = joins[0]["parents"].as_array().unwrap();
                assert!(parents.iter().all(serde_json::Value::is_u64));
                assert_ne!(parents[0], parents[1]);
                let selector = joins[0]["choose_left"].as_str().unwrap();
                assert!(path.guard_smtlib.contains(selector));
            } else {
                assert!(joins.is_empty());
                targets.push(
                    native.iter().find(|event| event["pc"] == 2 || event["pc"] == 4).unwrap()["pc"].as_u64().unwrap(),
                );
            }
        }
        if !enabled {
            targets.sort_unstable();
            assert_eq!(targets, vec![2, 4]);
        }
    }

    #[test]
    fn diamond_path_events_off() {
        check_diamond_path_events(false);
    }

    #[test]
    fn diamond_path_events_merged() {
        check_diamond_path_events(true);
    }
}
