use super::clause::normalize_clause_name;
use super::encoding::encoding_paths;
use super::solve_summary::SolveSummary;
use super::target::{validate_fixed_prestate_value, InstructionCodec, Target};
use super::{get_all_clause_names, list_instructions, try_encode_instruction, try_get_assembly_name};
use isla_lib::bitvector::BV;
use isla_lib::config::{ExecutionConfig, MergeEnumerationMode};
use isla_lib::error::IslaError;
use isla_lib::error::{ExecError, SmtError, Z3Timeout};
use isla_lib::executor::program_control;
use isla_lib::executor::stats::solver_failures::{handle_solver_path_failure, is_solver_failure};
use isla_lib::executor::{
    backtrace_string, execute_ir_function_with_limits, LocalFrame, Run, ScopedCollector, SpeculativeRejectReason,
};
use isla_lib::executor::{ExecutionOptions, MergeEnumeration, TaskId, TaskState};
use isla_lib::fmtval::FmtVal;
use isla_lib::ir::*;
use isla_lib::ir_lexer::new_ir_lexer;
use isla_lib::log;
use isla_lib::memory::MemoryByteOrder;
use isla_lib::primop_util::{smt_value, symbolic};
use isla_lib::register::RegisterBindings;
use isla_lib::smt::smtlib::Exp;
#[cfg(test)]
use isla_lib::smt::Trace;
use isla_lib::smt::{Config, Context, Event, Model, ModelVal};
use isla_lib::smt::{Solver, Sym};
use isla_lib::source_loc::SourceLoc;
use isla_lib::value_parser;
use isla_lib::zencode;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::Duration;

mod entry;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FixedInstruction {
    pub bits: u64,
    pub width: u32,
}

pub struct FixedSolveInputs<B: BV> {
    pub instruction: Option<FixedInstruction>,
    pub prestate: HashMap<Name, Val<B>>,
}

impl<B: BV> Default for FixedSolveInputs<B> {
    fn default() -> Self {
        FixedSolveInputs { instruction: None, prestate: HashMap::new() }
    }
}

pub fn parse_fixed_instruction_bits<B: BV>(text: &str, target: &dyn Target<B>) -> Result<FixedInstruction, String> {
    let digits = text.strip_prefix("0x").ok_or_else(|| "--instruction-bits 需要 0x 前缀".to_string())?;
    if digits.is_empty() || digits.len() > 16 {
        return Err("--instruction-bits 需要 1 至 16 位十六进制编码".to_string());
    }
    let bits = u64::from_str_radix(digits, 16).map_err(|_| "--instruction-bits 含非十六进制字符".to_string())?;
    if !digits.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return Err("--instruction-bits 含非十六进制字符".to_string());
    }
    let instruction = FixedInstruction { bits, width: (digits.len() * 4) as u32 };
    target.validate_fixed_instruction(instruction)?;
    Ok(instruction)
}

pub fn parse_fixed_prestate<B: BV>(
    target: &dyn Target<B>,
    args: &[String],
    shared_state: &SharedState<B>,
    regs: &RegisterBindings<B>,
    lets: &Bindings<B>,
) -> Result<HashMap<Name, Val<B>>, String> {
    let mut fixed = HashMap::new();
    for arg in args {
        let (loc, value) = value_parser::AssignParser::new()
            .parse(&shared_state.symtab, &shared_state.type_info, new_ir_lexer(arg))
            .map_err(|error| format!("--prestate '{}' 无法解析: {}", arg, error))?;
        let Loc::Id(reg_text) = loc else {
            return Err(format!("--prestate 只支持完整顶层寄存器赋值: {}", arg));
        };
        let reg_name = zencode::decode(&reg_text);
        let reg_id =
            shared_state.symtab.get(&reg_text).ok_or_else(|| format!("--prestate 未知寄存器: {}", reg_name))?;
        let ty = shared_state.registers.get(&reg_id).ok_or_else(|| format!("--prestate {} 不是寄存器", reg_name))?;
        if fixed.contains_key(&reg_id) {
            return Err(format!("--prestate 重复指定寄存器 {}", reg_name));
        }
        let declared_width = if matches!(ty, Ty::AnyBits) {
            target.register_bit_width(&reg_name, lets, &shared_state.symtab)
        } else {
            None
        };
        validate_fixed_prestate_value(&reg_name, reg_id, &value, ty, shared_state, declared_width, regs)?;
        fixed.insert(reg_id, value);
    }
    Ok(fixed)
}

fn fixed_value_is_concrete<B: BV>(value: &Val<B>) -> bool {
    match value {
        Val::Symbolic(_) | Val::SymbolicCtor(..) | Val::Poison => false,
        Val::MixedBits(segments) => segments.iter().all(|segment| matches!(segment, BitsSegment::Concrete(_))),
        Val::Vector(values) | Val::List(values) => values.iter().all(fixed_value_is_concrete),
        Val::Struct(fields) => fields.values().all(fixed_value_is_concrete),
        Val::Ctor(_, payload) => fixed_value_is_concrete(payload),
        _ => true,
    }
}

pub(crate) fn concrete_function_result<'ir, B: BV + Send + Sync>(
    function: &str,
    arg: Val<B>,
    shared_state: &'ir SharedState<'ir, B>,
    regs: &RegisterBindings<'ir, B>,
    lets: &Bindings<'ir, B>,
) -> Result<Val<B>, String> {
    let outcomes: Mutex<Vec<Result<Val<B>, String>>> = Mutex::new(Vec::new());
    execute_ir_function_with_limits(
        function,
        &[arg],
        shared_state,
        regs,
        lets,
        &outcomes,
        &|_, _, result, shared_state, mut solver, outcomes| match result {
            Ok((Run::Finished(Val::Poison), frame)) => {
                outcomes.lock().unwrap().push(Err(super::poison_diagnostic(&frame, shared_state)));
            }
            Ok((Run::Finished(value), _)) => match solver.check_sat(SourceLoc::unknown()) {
                isla_lib::smt::SmtResult::Sat => {
                    outcomes.lock().expect("decode outcomes mutex poisoned").push(Ok(value))
                }
                isla_lib::smt::SmtResult::Unsat => (),
                other => outcomes
                    .lock()
                    .expect("decode outcomes mutex poisoned")
                    .push(Err(format!("{} SMT 未得到 Sat/Unsat: {:?}", function, other))),
            },
            Ok((Run::Dead, _)) => (),
            Ok((Run::Exit | Run::Suspended { .. }, _)) => {
                outcomes.lock().expect("decode outcomes mutex poisoned").push(Err(format!("{} 未完成", function)))
            }
            Err((error, _)) => outcomes
                .lock()
                .expect("decode outcomes mutex poisoned")
                .push(Err(format!("{} 执行失败: {}", function, error))),
        },
        TaskState::new().for_validation(),
    );
    let outcomes = outcomes.into_inner().expect("decode outcomes mutex poisoned");
    if outcomes.is_empty() {
        return Err(format!("{} 没有可满足路径", function));
    }
    let mut values = Vec::with_capacity(outcomes.len());
    for outcome in outcomes {
        values.push(outcome?);
    }
    if values.iter().any(|value| !fixed_value_is_concrete(value)) {
        return Err(format!("{} 返回依赖符号状态的值，不能跨solver复用", function));
    }
    if !values.iter().all(|value| *value == values[0]) {
        return Err(format!("{} 的多个可满足路径返回不同值", function));
    }
    Ok(values.remove(0))
}

/// 固定指令译码使用的
/// 寄存器环境：初始具体寄存器表 + `--prestate`/分片钉值覆盖。
///
/// 根因修复（G6/E/P1 三次撞到的 smt.rs:2168 "Could not get Z3 func_decl" 启动期
/// panic）：译码在独立 solver 中执行，而 setup_pre_state 之后的 symbolic_regs
/// 携带的是主 solver 声明的符号值；向量 clause 的译码守卫
/// （zencdec_backwards 分支经 zcurrentlyEnabled 读 zmstatus/zmisa）对这些符号
/// 做 neq 时，符号从未在译码 solver 里声明，translate_exp 直接 panic。译码
/// 语义只依赖固定编码位与用户钉定的架构状态，因此改用初始具体表加钉值：
/// 枚举允许集合使用首项供固定编码译码；其他未钉值寄存器取 IR/config 初始化的具体默认值。
/// 如 mstatus.VS=Off，向量
/// 编码需按 E 线先例用 --prestate 钉 mstatus/cur_privilege 打开扩展域）。
pub(crate) fn decode_register_bindings<'ir, B: BV>(
    regs: &RegisterBindings<'ir, B>,
    prestate: &HashMap<Name, Val<B>>,
    shared_state: &SharedState<'ir, B>,
    symbolic_registers: &[isla_lib::config::SymbolicRegisterConfig],
) -> RegisterBindings<'ir, B> {
    let mut decode_regs = regs.clone();
    // 固定编码需在独立求解器中具体译码；显式使用允许集合首项，不缩减执行域。
    // 调用前已由符号初态注入验证类型和成员；不接受同名具体前态。
    for register in symbolic_registers {
        if let Some(allowed) = &register.allowed {
            let name = shared_state.symtab.lookup(&zencode::encode(&register.name));
            assert!(!prestate.contains_key(&name), "枚举符号初态与具体前态冲突");
            let member = shared_state.symtab.lookup(&zencode::encode(allowed.first().expect("允许集合不能为空")));
            decode_regs.assign(
                name,
                Val::Enum(isla_lib::smt::EnumMember::from_name(member, shared_state)),
                shared_state,
            );
        }
    }
    for (&name, value) in prestate {
        decode_regs.assign(name, value.clone(), shared_state);
    }
    decode_regs
}

fn decode_fixed_instruction<'ir, B: BV + Send + Sync>(
    codec: &InstructionCodec,
    fixed: FixedInstruction,
    instruction_name: &str,
    shared_state: &'ir SharedState<'ir, B>,
    regs: &RegisterBindings<'ir, B>,
    lets: &Bindings<'ir, B>,
) -> Result<Val<B>, String> {
    let decoded =
        concrete_function_result(codec.decoder, Val::Bits(B::new(fixed.bits, fixed.width)), shared_state, regs, lets)?;
    let Val::Ctor(ctor, _) = &decoded else {
        return Err("固定编码没有译码为指令构造子".to_string());
    };
    let expected = shared_state.symtab.lookup(instruction_name);
    if *ctor != expected {
        return Err(format!(
            "固定编码译码为 {}，与 --clause {} 不符",
            zencode::decode(shared_state.symtab.to_str_demangled(*ctor)),
            zencode::decode(shared_state.symtab.to_str_demangled(expected))
        ));
    }
    let encoded = concrete_function_result(codec.encoder, decoded.clone(), shared_state, regs, lets)?;
    if encoded != Val::Bits(B::new(fixed.bits, fixed.width)) {
        return Err(format!("固定编码译码后重新编码不一致: {:?}", encoded));
    }
    Ok(decoded)
}

/// 用目标的译码入口回环检查编码守卫，确认译码所得构造子与原指令一致。
///
/// 返回 `Ok(false)` 表示编码被守卫拒绝（调用方丢弃该路径并计数
/// `encdec-guard-reject`）；`Err` 表示译码器本身执行出错（内部错误按
/// "查不到不编造"丢弃路径并记诊断，不静默放行）。
pub(crate) fn encdec_guard_roundtrip_ok<B: BV>(
    codecs: &[InstructionCodec],
    instruction_ctor: Name,
    encdec_bits: &Val<B>,
    shared_state: &SharedState<B>,
    regs: &RegisterBindings<B>,
    lets: &Bindings<B>,
    execution_options: &ExecutionOptions,
) -> Result<bool, ExecError> {
    let bits_len = match encdec_bits {
        Val::Bits(bits) => bits.len(),
        other => return Err(ExecError::Unreachable(format!("编码函数返回非位向量: {:?}", other))),
    };
    let function = codecs
        .iter()
        .find(|codec| codec.width == bits_len)
        .ok_or_else(|| ExecError::Unreachable(format!("目标没有 {} 位编码的译码入口", bits_len)))?
        .decoder;
    let collected: Arc<Mutex<Vec<Result<Option<Val<B>>, ExecError>>>> = Arc::new(Mutex::new(Vec::new()));
    {
        let sink = Arc::clone(&collected);
        isla_lib::executor::execute_ir_function_with_limits(
            function,
            &[encdec_bits.clone()],
            shared_state,
            regs,
            lets,
            &sink,
            &move |_, _, exec_result, shared_state, mut solver, sink| match exec_result {
                // MatchFailure 是"该编码在译码器里无可走分支"（守卫拒绝的
                // 正常形态），静默保持 None——与 try_get_assembly_* 的处理
                // 一致。
                Err((ExecError::MatchFailure(_), _)) => {
                    sink.lock().expect("回环译码收集器 mutex poisoned").push(Ok(None))
                }
                Ok((Run::Dead, _)) => {
                    sink.lock().expect("回环译码收集器 mutex poisoned").push(Ok(None));
                }
                Err((error, frame)) => {
                    frame.configure_timeout_smt_dump(&error, shared_state);
                    sink.lock().expect("回环译码收集器 mutex poisoned").push(Err(error));
                }
                Ok((Run::Finished(Val::Poison), frame)) => {
                    sink.lock()
                        .unwrap()
                        .push(Err(ExecError::Unreachable(super::poison_diagnostic(&frame, shared_state))));
                }
                Ok((Run::Finished(ret), frame)) => {
                    let outcome = if frame.has_sampled_branch() {
                        Err(ExecError::Unreachable("译码回环经过分支采样".to_string()))
                    } else {
                        match solver.check_sat(SourceLoc::unknown()) {
                            isla_lib::smt::SmtResult::Sat => Ok(Some(ret)),
                            isla_lib::smt::SmtResult::Unsat => Ok(None),
                            isla_lib::smt::SmtResult::Unproven(error) => Err(ExecError::Unproven(error)),
                            isla_lib::smt::SmtResult::Error(error) => {
                                let error = ExecError::Smt(error);
                                frame.configure_timeout_smt_dump(&error, shared_state);
                                Err(error)
                            }
                        }
                    };
                    sink.lock().expect("回环译码收集器 mutex poisoned").push(outcome);
                }
                Ok((_, _)) => sink
                    .lock()
                    .expect("回环译码收集器 mutex poisoned")
                    .push(Err(ExecError::Unreachable("译码回环未完成".to_string()))),
            },
            TaskState::new().with_execution_options(execution_options.clone()).for_validation(),
        );
    }
    let mut decoded = None;
    for outcome in collected.lock().expect("回环译码收集器 mutex poisoned").drain(..) {
        let Some(value) = outcome? else {
            continue;
        };
        if !fixed_value_is_concrete(&value) {
            return Err(ExecError::Unreachable(format!("{} 译码回环返回非具体值: {:?}", function, value)));
        }
        let Val::Ctor(ctor, _) = value else {
            return Err(ExecError::Unreachable(format!("{} 译码结果不是指令构造子: {:?}", function, value)));
        };
        if let Some(previous) = decoded {
            if previous != ctor {
                return Err(ExecError::Unreachable(format!("{} 译码回环存在不同构造子", function)));
            }
        }
        decoded = Some(ctor);
    }
    Ok(decoded.is_some_and(|ctor| ctor == instruction_ctor))
}

/// 按目标声明的 `instruction_codecs()` 与当前具体寄存器前态，用 Sail IR 译码器
/// 将具体 `$encoding` 位串规范译码为唯一 `"$instruction"` JSON 值。
///
/// 当目标未声明匹配位宽的 `InstructionCodec`、或 `shared_state.functions` 中不含
/// 对应 `codec.decoder`（如手造最小 `SharedState` 单测）、或译码无匹配/返回非具体值/
/// 多路径返回不同值时返回 `Ok(None)`；译码器自身执行或 SMT 内部错误原样向上传播。
pub(crate) fn decode_concrete_instruction_json<'ir, B: BV>(
    encoding_bits: &str,
    pre_registers: &BTreeMap<String, serde_json::Value>,
    forbidden: Option<&BTreeSet<String>>,
    shared_state: &'ir SharedState<'ir, B>,
    target: &dyn Target<B>,
    base_regs: &RegisterBindings<'ir, B>,
    lets: &Bindings<'ir, B>,
) -> Result<Option<serde_json::Value>, ExecError> {
    let width = u32::try_from(encoding_bits.len()).ok();
    let Some(width) = width.filter(|&w| w > 0 && w <= B::MAX_WIDTH) else {
        return Ok(None);
    };
    let Some(codec) = target.instruction_codecs().iter().find(|codec| codec.width == width) else {
        return Ok(None);
    };
    let Some(decoder_id) = shared_state.symtab.get(codec.decoder) else {
        return Ok(None);
    };
    if !shared_state.functions.contains_key(&decoder_id) {
        return Ok(None);
    }
    let mut raw_bits = B::zeros(width);
    for byte in encoding_bits.bytes() {
        let bit = match byte {
            b'0' => 0u64,
            b'1' => 1u64,
            _ => return Ok(None),
        };
        raw_bits = (raw_bits << B::new(1, width)) | B::new(bit, width);
    }
    let mut decode_regs = base_regs.clone();
    if let Some(forbidden_set) = forbidden {
        for name in forbidden_set {
            let Some(reg_id) = shared_state.symtab.get(&zencode::encode(name)) else {
                continue;
            };
            let Some(ty) = shared_state.registers.get(&reg_id) else {
                continue;
            };
            if decode_regs.get_last_if_initialized(reg_id).is_some() {
                decode_regs.insert(reg_id, false, UVal::Uninit(ty));
            }
        }
    }
    for (name, value_json) in pre_registers {
        if name.starts_with('$') || forbidden.is_some_and(|set| set.contains(name)) {
            continue;
        }
        let Some(reg_id) = shared_state.symtab.get(&zencode::encode(name)) else {
            continue;
        };
        if !shared_state.registers.contains_key(&reg_id) {
            continue;
        }
        if let Some(val) = isla_lib::executor::samples::try_decode_concrete_val(value_json, shared_state) {
            decode_regs.insert(reg_id, false, UVal::Init(val));
        }
    }
    let collected: Arc<Mutex<Vec<Result<Option<Val<B>>, ExecError>>>> = Arc::new(Mutex::new(Vec::new()));
    {
        let sink = Arc::clone(&collected);
        execute_ir_function_with_limits(
            codec.decoder,
            &[Val::Bits(raw_bits)],
            shared_state,
            &decode_regs,
            lets,
            &sink,
            &move |_, _, exec_result, shared_state, mut solver, sink| match exec_result {
                Err((ExecError::MatchFailure(_), _)) | Ok((Run::Dead, _)) => {
                    sink.lock().expect("规范译码收集器 mutex poisoned").push(Ok(None));
                }
                Err((error, _)) => {
                    sink.lock().expect("规范译码收集器 mutex poisoned").push(Err(error));
                }
                Ok((Run::Finished(Val::Poison), frame)) => {
                    sink.lock()
                        .expect("规范译码收集器 mutex poisoned")
                        .push(Err(ExecError::Unreachable(super::poison_diagnostic(&frame, shared_state))));
                }
                Ok((Run::Finished(ret), _)) => {
                    let outcome = match solver.check_sat(SourceLoc::unknown()) {
                        isla_lib::smt::SmtResult::Sat => Ok(Some(ret)),
                        isla_lib::smt::SmtResult::Unsat => Ok(None),
                        isla_lib::smt::SmtResult::Unproven(error) => Err(ExecError::Unproven(error)),
                        isla_lib::smt::SmtResult::Error(error) => Err(ExecError::Smt(error)),
                    };
                    sink.lock().expect("规范译码收集器 mutex poisoned").push(outcome);
                }
                Ok((_, _)) => sink
                    .lock()
                    .expect("规范译码收集器 mutex poisoned")
                    .push(Err(ExecError::Unreachable(format!("{} 规范译码未完成", codec.decoder)))),
            },
            TaskState::new().for_validation(),
        );
    }
    let mut decoded: Option<Val<B>> = None;
    for outcome in collected.lock().expect("规范译码收集器 mutex poisoned").drain(..) {
        let Some(value) = outcome? else {
            continue;
        };
        if !fixed_value_is_concrete(&value) {
            return Ok(None);
        }
        if let Some(previous) = &decoded {
            if *previous != value {
                return Ok(None);
            }
        } else {
            decoded = Some(value);
        }
    }
    Ok(decoded.map(|value| isla_lib::executor::samples::encode_concrete_val(&value, shared_state)))
}

/// 执行轨迹中访存事件（Event::ReadMem/WriteMem）的物化结果。
/// 地址、读值、写数据和写入结果必须由同一最终求解模型取得；失败时整例拒绝。
/// 同一事件可能跨路径重复，按 trace 顺序原样输出，不去重。
#[derive(Serialize, Deserialize, Clone)]
struct MemoryEventJson {
    kind: String,
    /// exclusive/CAS 写的 Bool 决定是否提交；普通写的 Bool 不表示提交成败。
    exclusive: bool,
    region: String,
    address: Option<String>,
    bytes: u32,
    /// read：读出的值；write：返回 Bool（仅独占写用作提交条件）
    value: Option<String>,
    /// write：写入的数据
    data: Option<String>,
}

/// 经最终求解模型把值格式化；保留求值错误的原始分类。
fn fmt_val_str<B: BV>(
    val: &Val<B>,
    model: &mut Model<'_, B>,
    shared_state: &SharedState<B>,
) -> Result<String, ExecError> {
    FmtVal::from_val(val, model).map(|fmt_val| fmt_val.to_str(shared_state))
}

/// pre/post 内存输出的稀疏记录：address 是连续段起始地址，bytes 是段长（不超过 8），
/// value 是把段内字节按目标字节序拼成位向量后的 FmtVal 十六进制（如 `32'h1122_3344`）；
/// 首触是写入时，未被观测的旧字节 value 为 null。
#[derive(Serialize, Deserialize, Clone)]
struct MemorySpanJson {
    address: String,
    bytes: u32,
    value: Option<String>,
}

/// 轨迹按真实执行顺序返回的访存事件（ReadMem/WriteMem）。
///
/// `smt.rs` 的 `Trace::to_vec` 先访问最新段、段内反向遍历，整体是逆时间序
/// （事件 push 在段 head 末尾）；这里先取出再整体反转，恢复事件发生的先后顺序。
#[cfg(test)]
fn memory_events_chronological<B: BV>(trace: &Trace<B>) -> Vec<&Event<B>> {
    let mut events = trace.to_vec();
    events.reverse();
    events.into_iter().filter(|event| event.is_memory_read_or_write()).collect()
}

/// 单条访存事件物化后的重放输入。
///
/// payload 是读事件的读值或写事件的写数据按目标字节序拆出的字节序列，长度等于事件
/// 的 bytes；地址或数值分量查不到模型具体值时对应字段为 None（不编造）。
struct ReplayAccess {
    is_read: bool,
    is_exclusive: bool,
    /// 仅 exclusive 写事件使用；None 表示 model 无法判定是否提交。
    write_success: Option<bool>,
    address: Option<u64>,
    bytes: u32,
    payload: Option<Vec<u8>>,
}

/// pre/post 内存重放结果（字节 → 内容稀疏映射）。
struct ReplayMemory {
    /// 每个触碰字节在首次被触碰时的内容：首触是读则取该读值的对应字节；
    /// 首触是已提交写则该字节初值自由，记 None（输出 null）。
    pre: BTreeMap<u64, Option<u8>>,
    /// 重放结束后的最终字节内容：只读未写的字节取最后一次读值（数组模型下同址
    /// 读值一致，与写数据一致）；最后一次触碰的分量未知时记 None。
    post: BTreeMap<u64, Option<u8>>,
    /// 地址或数值分量查不到模型值的事件分量计数（物化失败的诊断计数）。
    unknown_components: usize,
}

/// 按真实执行顺序重放访存事件，维护"字节 → 当前内容"映射。
///
/// 读写载荷按目标字节序拆分为地址递增的字节。
/// 地址未知的事件整体跳过并计数。
fn replay_memory(address_width: u32, accesses: &[ReplayAccess]) -> ReplayMemory {
    assert!((1..=64).contains(&address_width), "输出内存地址位宽须在 1 至 64 位之间");
    let address_mask = u64::MAX >> (64 - address_width);
    let mut replay = ReplayMemory { pre: BTreeMap::new(), post: BTreeMap::new(), unknown_components: 0 };
    for access in accesses {
        if !access.is_read && access.is_exclusive {
            match access.write_success {
                Some(false) => continue,
                None => {
                    replay.unknown_components += 1;
                    if let Some(address) = access.address {
                        for index in 0..access.bytes {
                            let byte_address = address.wrapping_add(u64::from(index)) & address_mask;
                            replay.pre.entry(byte_address).or_insert(None);
                            replay.post.insert(byte_address, None);
                        }
                    } else {
                        replay.unknown_components += 1;
                    }
                    continue;
                }
                Some(true) => (),
            }
        }
        let Some(address) = access.address else {
            replay.unknown_components += 1;
            continue;
        };
        let payload = match &access.payload {
            Some(payload) => payload.as_slice(),
            None => {
                replay.unknown_components += 1;
                &[]
            }
        };
        for index in 0..access.bytes as usize {
            let byte_address = address.wrapping_add(index as u64) & address_mask;
            let byte = payload.get(index).copied();
            // 首触是读：pre 取读值对应字节；首触是写：初值自由记 None，
            // 不拿写数据编造初值；首触分量查不到模型值（byte 为 None）同样记 None
            replay.pre.entry(byte_address).or_insert_with(|| if access.is_read { byte } else { None });
            replay.post.insert(byte_address, byte);
        }
    }
    replay
}

/// 小端字节序列（不超过 8 字节）转 u64；超长返回 None。
fn le_bytes_to_u64(bytes: &[u8]) -> Option<u64> {
    if bytes.len() > 8 {
        return None;
    }
    let mut buffer = [0u8; 8];
    buffer[..bytes.len()].copy_from_slice(bytes);
    Some(u64::from_le_bytes(buffer))
}

/// 位序列（下标 0 是最低位）按小端拼成字节序列。
fn le_bytes_from_bits(bits: &[bool]) -> Vec<u8> {
    bits.chunks(8)
        .map(|chunk| chunk.iter().enumerate().fold(0u8, |acc, (i, bit)| acc | (u8::from(*bit) << i)))
        .collect()
}

/// 使用求解模型将位向量具体化为小端字节序列。
///
/// 支持 Symbolic / Bits / MixedBits；模型取值失败保留原错误，类型不符报错。
fn concretize_le_bytes<B: BV>(val: &Val<B>, model: &mut Model<'_, B>) -> Result<Vec<u8>, ExecError> {
    let invalid = || ExecError::Type(format!("访存值不是具体位向量: {:?}", val), SourceLoc::unknown());
    let concrete = match val {
        Val::Bits(bv) => return Ok(bv.to_le_bytes()),
        Val::Symbolic(sym) => model.get_var(*sym)?,
        Val::MixedBits(_) => model.get_exp(&smt_value(val, SourceLoc::unknown())?)?,
        _ => return Err(invalid()),
    };
    match &concrete {
        ModelVal::Exp(Exp::Bits64(bv)) => Ok(bv.to_le_bytes()),
        ModelVal::Exp(Exp::Bits(bits)) => Ok(le_bytes_from_bits(bits)),
        _ => Err(invalid()),
    }
}

/// 将一条事件的必需地址和载荷具体化；错误保留原 SMT Timeout/Type 分类。
fn concretize_replay_access<B: BV>(
    is_read: bool,
    is_exclusive: bool,
    write_success: Option<bool>,
    payload: &Val<B>,
    address: &Val<B>,
    bytes: u32,
    model: &mut Model<'_, B>,
    byte_order: MemoryByteOrder,
) -> Result<ReplayAccess, ExecError> {
    let address = le_bytes_to_u64(&concretize_le_bytes(address, model)?)
        .ok_or_else(|| ExecError::Type("访存地址超过64位".to_string(), SourceLoc::unknown()))?;
    let mut payload = concretize_le_bytes(payload, model)?;
    if byte_order == MemoryByteOrder::Big {
        payload.reverse();
    }
    assert_eq!(payload.len(), bytes as usize, "访存事件的载荷位宽必须与 bytes 一致");
    Ok(ReplayAccess { is_read, is_exclusive, write_success, address: Some(address), bytes, payload: Some(payload) })
}

/// 把重放得到的字节映射序列化为稀疏连续段：相邻字节且已知性一致时合并为一段，
/// 段长封顶 8 字节（FmtVal 位向量以 64 位为限）。
fn memory_spans_json<B: BV>(
    bytes: &BTreeMap<u64, Option<u8>>,
    shared_state: &SharedState<B>,
    address_width: u32,
    byte_order: MemoryByteOrder,
) -> Vec<MemorySpanJson> {
    let fmt_bits = |value: u64, len: u32| -> String {
        FmtVal::from_exp(&Exp::Bits64(isla_lib::bitvector::b64::B64::new(value, len)))
            .expect("FmtVal 必须能格式化 64 位以内的具体位向量")
            .to_str(shared_state)
    };

    let mut spans = Vec::new();
    let mut entries = bytes.iter().peekable();
    while let Some((&address, &first)) = entries.next() {
        let mut run = vec![first];
        while let Some((&next_address, &next_value)) = entries.peek() {
            if address.checked_add(run.len() as u64) == Some(next_address)
                && next_value.is_some() == first.is_some()
                && run.len() < 8
            {
                run.push(next_value);
                entries.next();
            } else {
                break;
            }
        }
        let value = if first.is_some() {
            let mut value = 0u64;
            for (index, byte) in run.iter().enumerate() {
                let bit = byte_order.value_byte_index(index as u32, run.len() as u32) * 8;
                value |= u64::from(byte.expect("已知段内的字节内容必须存在")) << bit;
            }
            Some(fmt_bits(value, (run.len() * 8) as u32))
        } else {
            None
        };
        spans.push(MemorySpanJson { address: fmt_bits(address, address_width), bytes: run.len() as u32, value });
    }
    spans
}

/// 一次模型求值同时取得访存事件及其前后态。只有首次写入且从未读过的旧字节
/// 没有观测值；地址、读值、写数据和写入结果均是必需字段。
fn materialize_memory_witness<B: BV>(
    target: &dyn Target<B>,
    events: &[(Event<B>, Option<Exp<Sym>>)],
    model: &mut Model<'_, B>,
    shared_state: &SharedState<B>,
) -> Result<(Vec<MemoryEventJson>, Vec<MemorySpanJson>, Vec<MemorySpanJson>), ExecError> {
    let invalid = |index: usize, field: &str| {
        ExecError::Type(format!("第 {} 个访存事件的 {} 无法从最终求解模型具体化", index, field), SourceLoc::unknown())
    };
    let mut memory_events = Vec::with_capacity(events.len());
    let mut replay_accesses = Vec::with_capacity(events.len());
    let byte_order = target.memory_byte_order();
    for (index, (event, guard)) in events.iter().enumerate() {
        if let Some(guard) = guard {
            match model.get_exp(guard)? {
                ModelVal::Exp(Exp::Bool(true)) => (),
                ModelVal::Exp(Exp::Bool(false)) => continue,
                _ => return Err(invalid(index, "guard")),
            }
        }
        match event {
            Event::ReadMem { value, address, bytes, region, opts, .. } => {
                let access = concretize_replay_access(true, false, None, value, address, *bytes, model, byte_order)?;
                if access.address.is_none() {
                    return Err(invalid(index, "address"));
                }
                if access.payload.is_none() {
                    return Err(invalid(index, "read-value"));
                }
                memory_events.push(MemoryEventJson {
                    kind: "read".to_string(),
                    exclusive: opts.is_exclusive,
                    region: region.to_string(),
                    address: Some(fmt_val_str(address, model, shared_state)?),
                    bytes: *bytes,
                    value: Some(fmt_val_str(value, model, shared_state)?),
                    data: None,
                });
                replay_accesses.push(access);
            }
            Event::WriteMem { value, address, data, bytes, region, opts, .. } => {
                let result = match model.get_var(*value)? {
                    ModelVal::Exp(Exp::Bool(result)) => result,
                    _ => return Err(invalid(index, "write-result")),
                };
                let access = concretize_replay_access(
                    false,
                    opts.is_exclusive(),
                    if opts.is_exclusive() { Some(result) } else { None },
                    data,
                    address,
                    *bytes,
                    model,
                    byte_order,
                )?;
                if access.address.is_none() {
                    return Err(invalid(index, "address"));
                }
                if access.payload.is_none() {
                    return Err(invalid(index, "write-data"));
                }
                memory_events.push(MemoryEventJson {
                    kind: "write".to_string(),
                    exclusive: opts.is_exclusive(),
                    region: region.to_string(),
                    address: Some(fmt_val_str(address, model, shared_state)?),
                    bytes: *bytes,
                    value: Some(
                        FmtVal::from_model_val(&ModelVal::Exp(Exp::Bool(result)))
                            .expect("布尔结果必须可格式化")
                            .to_str(shared_state),
                    ),
                    data: Some(fmt_val_str(data, model, shared_state)?),
                });
                replay_accesses.push(access);
            }
            _ => panic!("materialize_memory_witness 仅接收访存事件"),
        }
    }
    let address_width = target.memory_address_width();
    let replay = replay_memory(address_width, &replay_accesses);
    assert_eq!(replay.unknown_components, 0, "已完整具体化的访存事件不得产生未知分量");
    Ok((
        memory_events,
        memory_spans_json(&replay.pre, shared_state, address_width, byte_order),
        memory_spans_json(&replay.post, shared_state, address_width, byte_order),
    ))
}

#[allow(non_camel_case_types)]
#[derive(Serialize, Deserialize, Clone)]
struct AssemGenJsonItem {
    #[serde(rename = "path-signature")]
    path_signature: u64,
    arch: BTreeMap<String, String>,
    #[serde(rename = "test-ins")]
    test_ins: String,
    #[serde(rename = "test-ins-encdec")]
    test_ins_encdec: String,
    #[serde(rename = "instruction-representations", default)]
    instruction_representations: serde_json::Value,
    #[serde(rename = "isa-state")]
    isa_state: BTreeMap<String, String>,
    ret_val: String,
    /// 按真实执行顺序排列的访存事件；必需字段取值失败时整例拒绝。
    #[serde(rename = "memory-events")]
    memory_events: Vec<MemoryEventJson>,
    /// 指令执行前每个被触碰字节的初始内容（稀疏连续段；首触是写的字节初值自由，输出 null）
    #[serde(rename = "pre-memory")]
    pre_memory: Vec<MemorySpanJson>,
    /// 指令执行后每个被触碰字节的最终内容（稀疏连续段；只读未写的字节取最后一次读值）
    #[serde(rename = "post-memory")]
    post_memory: Vec<MemorySpanJson>,
    /// P1 值域 signposting：产出该用例的 hint 批标签（自由批为 None，不序列化，
    /// 保证无 hints 配置的 JSON 输出与既有逐项一致）
    #[serde(rename = "value-hint", skip_serializing_if = "Option::is_none")]
    value_hint: Option<String>,
    /// P2 编码维度预分片：产出该用例的分片标签（自由批为 None，不序列化，
    /// 保证无分片配置的 JSON 输出与既有逐项一致）
    #[serde(rename = "encoding-slice", skip_serializing_if = "Option::is_none")]
    encoding_slice: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    merge_enumeration: Option<serde_json::Value>,
    #[serde(default, rename = "witness-randomization", skip_serializing_if = "Option::is_none")]
    witness_randomization: Option<isla_lib::smt::WitnessRandomization>,
    #[serde(rename = "requested-instruction")]
    requested_instruction: String,
    #[serde(rename = "isa-state-complete")]
    isa_state_complete: BTreeMap<String, String>,
    #[serde(rename = "isa-state-post")]
    isa_state_post: BTreeMap<String, String>,
}
impl AssemGenJsonItem {
    fn instruction_text<B: BV>(value: &Val<B>, shared_state: &SharedState<B>) -> String {
        match value {
            Val::Ctor(ctor, inner) => format!(
                "{}({})",
                zencode::decode(shared_state.symtab.to_str_demangled(*ctor)),
                Self::instruction_text(inner, shared_state)
            ),
            Val::Struct(fields) => {
                let mut fields: Vec<_> = fields.iter().collect();
                fields.sort_by_key(|(name, _)| shared_state.symtab.to_str(**name));
                let fields = fields
                    .into_iter()
                    .map(|(name, value)| {
                        format!(
                            "{}:{}",
                            zencode::decode(shared_state.symtab.to_str_demangled(*name)),
                            Self::instruction_text(value, shared_state)
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(",");
                format!("{{{fields}}}")
            }
            Val::Vector(values) | Val::List(values) => {
                let values = values.iter().map(|value| Self::instruction_text(value, shared_state)).collect::<Vec<_>>();
                format!("[{}]", values.join(","))
            }
            _ => value.to_str(shared_state),
        }
    }

    pub fn new<B: BV>(
        target: &dyn Target<B>,
        test_ins: String,
        test_ins_encdec: String,
        isa_state: BTreeMap<String, String>,
        ret_val: String,
        path_signature: u64,
        requested_instruction: String,
        isa_state_complete: BTreeMap<String, String>,
        isa_state_post: BTreeMap<String, String>,
        memory_events: Vec<MemoryEventJson>,
        pre_memory: Vec<MemorySpanJson>,
        post_memory: Vec<MemorySpanJson>,
    ) -> Self {
        let mut arch = BTreeMap::new();
        arch.insert("pretty-name".to_string(), target.arch_pretty_name().to_string());
        arch.insert("name".to_string(), target.arch_name().to_string());
        arch.insert("xlen".to_string(), target.xlen().to_string());
        arch.insert("ext".to_string(), "IMACFD".to_string());
        AssemGenJsonItem {
            arch,
            instruction_representations: super::representation::instruction_representations(
                &test_ins,
                &test_ins_encdec,
            ),
            test_ins,
            test_ins_encdec,
            isa_state,
            ret_val,
            path_signature,
            requested_instruction,
            isa_state_complete,
            isa_state_post,
            memory_events,
            pre_memory,
            post_memory,
            value_hint: None,
            encoding_slice: None,
            merge_enumeration: None,
            witness_randomization: None,
        }
    }

    /// P1 值域 signposting：批调度层为 hint 批的产出打上批标签。
    fn with_hint_label(mut self, label: Option<&str>) -> Self {
        self.value_hint = label.map(str::to_string);
        self
    }

    /// P2 编码维度预分片：批调度层为分片批的产出打上批标签。
    fn with_slice_label(mut self, label: Option<&str>) -> Self {
        self.encoding_slice = label.map(str::to_string);
        self
    }
}
trait ToJSON: Serialize {
    #[allow(dead_code)]
    fn to_json_str(&self) -> String {
        serde_json::to_string_pretty(self).unwrap()
    }
    fn to_json(&self, file_path: Option<String>) {
        let mut value = serde_json::to_value(self).unwrap();
        if value.get("gen").is_some() {
            value["provenance"] = super::solve_summary::input_manifest();
        }
        let json = serde_json::to_string_pretty(&value).unwrap();
        // 若未指定输出路径，则默认写到当前目录下的 assem_gen.json
        let path = file_path.unwrap_or_else(|| "assem_gen.json".to_string());
        // 支持类似 "output/a/b.json" 的路径：先提取父目录并递归创建（等价 mkdir -p）
        if let Some(parent) = Path::new(&path).parent() {
            // parent 可能为空（例如仅文件名 "a.json"），空路径时无需创建目录
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).unwrap();
            }
        }
        // 目录准备好之后再写文件
        fs::write(path, json).unwrap();
    }
}
#[allow(non_camel_case_types)]
#[derive(Serialize, Deserialize)]
struct AssemGenJson {
    summary: serde_json::Value,
    diagnostics: Vec<serde_json::Value>,
    gen: Vec<AssemGenJsonItem>,
    /// P3 encdec 守卫过滤：被丢弃的非法编码变体计数（reason → 条数）。
    /// 为空时不序列化，保证零拒绝时 JSON 输出与既有逐字节一致。
    #[serde(skip_serializing_if = "BTreeMap::is_empty", default)]
    skip: BTreeMap<String, u64>,
    #[serde(rename = "state-domain")]
    state_domain: BTreeMap<String, String>,
}
impl ToJSON for AssemGenJson {}
impl ToJSON for AssemGenJsonItem {}
impl AssemGenJson {
    fn new(gen: Vec<AssemGenJsonItem>, state_domain: BTreeMap<String, String>) -> Self {
        AssemGenJson {
            gen,
            state_domain,
            skip: BTreeMap::new(),
            summary: SolveSummary::default().json(),
            diagnostics: Vec::new(),
        }
    }
}

/// 一条完成的用例 + 它的路径签名。签名用于收尾阶段的稳定排序与配额取样，让多线程下
/// 的产出顺序不影响最终落盘的用例集合（按 codex 评审意见的"路径局部指纹 + 全量 canonical sort"）。
#[derive(Clone)]
struct CollectedCase {
    path_signature: u64,
    item: AssemGenJsonItem,
    /// 终值查询超时的路径仅供diagnostics使用，不进入gen。
    materialization_timed_out: bool,
}

struct SolveCollectorState {
    summary: SolveSummary,
    cases: Vec<CollectedCase>,
    case_quota: Option<CaseQuota>,
    first_error: Option<ExecError>,
    diagnostics: Vec<serde_json::Value>,
    /// 终值查询（最终 check_sat + 取模型）超过时间盒而拒绝输出的路径数。
    model_query_timeouts: usize,
    /// P3 encdec 守卫过滤：编码未被译码器认回（execute 域越过 encdec 守卫
    /// 的非法变体，如 RV64 的 ldu）而被丢弃的路径数。
    encdec_guard_rejects: usize,
}

impl SolveCollectorState {
    fn new() -> Self {
        Self::with_case_quota(None)
    }

    fn with_case_quota(case_quota: Option<CaseQuota>) -> Self {
        SolveCollectorState {
            summary: SolveSummary { uncertified: isla_lib::smt::no_smt::options().no_smt, ..Default::default() },
            first_error: None,
            diagnostics: Vec::new(),
            cases: Vec::new(),
            case_quota,
            model_query_timeouts: 0,
            encdec_guard_rejects: 0,
        }
    }

    fn record_error(&mut self, error: &ExecError) {
        self.summary.errors += 1;
        if let Some(reason) = error.rejection_reason() {
            *self.summary.failure_reasons.entry(reason.to_string()).or_default() += 1;
        }
        self.summary.execution_timeouts += usize::from(matches!(error, ExecError::Timeout));
        self.summary.smt_timeouts += usize::from(matches!(error, ExecError::Smt(SmtError::Z3Timeout(_))));
        if self.first_error.is_none() {
            self.first_error = Some(error.clone());
        }
    }

    fn record_model_query_timeout(&mut self) {
        self.model_query_timeouts += 1;
    }

    /// P3：encdec 守卫回环拒绝一条非法编码变体路径。
    fn record_encdec_guard_reject(&mut self) {
        self.encdec_guard_rejects += 1;
    }
}

struct ErrorRecorder<'a> {
    collected: &'a Mutex<SolveCollectorState>,
    on_unknown: Option<isla_lib::config::PathFailureAction>,
}

impl ErrorRecorder<'_> {
    /// 每次查询都重新扣除路径已用时间。偏好冲突时事务恢复原路径的见证。
    fn check_terminal_model<B: BV>(
        &self,
        solver: &mut Solver<B>,
        idle: Option<Exp<Sym>>,
        path_budget: Option<(Duration, Duration, std::time::Instant)>,
        model_timeout: Option<Duration>,
        on_path_timeout: isla_lib::config::PathFailureAction,
        frame: &LocalFrame<'_, B>,
        shared: &SharedState<'_, B>,
    ) -> Result<bool, ExecError> {
        let check = |solver: &mut Solver<'_, B>| {
            let remaining =
                path_budget.map(|(limit, active, started)| limit.saturating_sub(active + started.elapsed()));
            let info = SourceLoc::unknown();
            match remaining.into_iter().chain(model_timeout).min() {
                Some(Duration::ZERO) => Err(ExecError::Timeout),
                Some(deadline) => {
                    let deadline = isla_lib::smt::configured_smt_operation_timeout()
                        .map_or(deadline, |operation| deadline.min(operation));
                    solver.check_sat_deadline(info, deadline).is_sat()
                }
                None => solver.check_sat(info).is_sat(),
            }
        };
        let result = (|| {
            if !solver.has_stashed_model() && !check(solver)? {
                return Ok(false);
            }
            solver.try_witness_preference_with(idle, check)?;
            Ok(true)
        })();
        if matches!(result, Err(ExecError::Timeout)) {
            let (limit, active, started) = path_budget.expect("终值专用时限必须为正数");
            isla_lib::executor::enforce_path_timeout(
                on_path_timeout,
                limit,
                active + started.elapsed(),
                "terminal_model",
                frame,
                shared,
            );
        }
        if matches!(result, Err(ExecError::Timeout | ExecError::Smt(SmtError::Z3Timeout(_)))) {
            self.collected.lock().expect("solve collector mutex poisoned").record_model_query_timeout();
        }
        result
    }

    fn record_terminal_stop(&self, error: &ExecError) -> bool {
        if error.rejection_reason() != Some(SpeculativeRejectReason::ProgramStopped) {
            return false;
        }
        self.collected.lock().expect("solve collector mutex poisoned").summary.record_program_stop(1);
        true
    }

    fn terminal_work_or_stop<T>(&self, result: Result<T, ExecError>, failure: &str) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(error) if self.record_terminal_stop(&error) => None,
            Err(error) => panic!("{failure}: {error:?}"),
        }
    }

    fn terminal_path_is_sat<'ir, B: BV>(
        &self,
        result: isla_lib::smt::SmtResult,
        frame: &LocalFrame<'ir, B>,
        shared_state: &SharedState<'ir, B>,
    ) -> bool {
        match result.is_sat() {
            Ok(sat) => sat,
            Err(error) if self.record_terminal_stop(&error) => false,
            Err(error) => {
                let diagnostics = self.record_error_diagnostic(&error, frame, shared_state);
                eprintln!(
                    "[TERMINAL_QUERY_REJECT] {}",
                    serde_json::json!({"path-signature": frame.path_signature(), "error": error.to_string()}),
                );
                isla_lib::executor::submit_trace_for_local_frame_with_diagnostics(frame, shared_state, diagnostics);
                false
            }
        }
    }

    fn record_error_diagnostic<'ir, B: BV>(
        &self,
        error: &ExecError,
        frame: &LocalFrame<'ir, B>,
        shared_state: &SharedState<'ir, B>,
    ) -> Vec<(isla_lib::timeout::TimeoutDiagnostic, bool)> {
        if self.record_terminal_stop(error) {
            return Vec::new();
        }
        handle_solver_path_failure(self.on_unknown, error, frame, shared_state);
        frame.configure_timeout_smt_dump(error, shared_state);
        if let ExecError::Smt(SmtError::NoSmt { reason, source_loc }) = error {
            eprintln!(
                "{}",
                serde_json::json!({"kind":"no_smt_terminated_path", "reason":error.rejection_reason(), "purpose":reason,"source":source_loc,"signature":frame.path_signature(),"certification":"uncertified"})
            );
        }
        let mut collected = self.collected.lock().expect("solve collector mutex poisoned");
        collected.diagnostics.push(serde_json::json!({
            "status": "incomplete",
            "reason": error.rejection_reason().map_or_else(|| "path-error".to_owned(), |reason| reason.to_string()),
            "cause": error.query_failure().map(SmtError::diagnostic),
            "source": error.source_loc(),
            "path-signature": frame.path_signature(),
            "error": error.to_string(),
        }));
        collected.record_error(error);
        match error {
            ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) => {
                let diagnostic = isla_lib::timeout::TimeoutDiagnostic::Smt(timeout.clone());
                vec![(diagnostic, false)]
            }
            _ => Vec::new(),
        }
    }
}

pub fn exploration_exit_code<B: BV>(code: i32, shared: &SharedState<'_, B>) -> i32 {
    super::solve_summary::exploration_exit_code(code, &shared.execution_stats.solver_path_drops_since(0))
}

fn should_collect_unfinished_path<B: BV>(run: &Run<B>) -> bool {
    !matches!(run, Run::Dead)
}

/// 收集一个值里出现的全部符号变量，按出现顺序去重。
///
/// 结构体字段按 `Name`（符号 ID）访问，使候选字段序号固定。
fn collect_symbolic_vars<B: BV>(value: &Val<B>, symbols: &mut Vec<Sym>) {
    match value {
        Val::Symbolic(sym) => {
            if !symbols.contains(sym) {
                symbols.push(*sym)
            }
        }
        Val::Vector(values) | Val::List(values) => {
            for value in values {
                collect_symbolic_vars(value, symbols)
            }
        }
        Val::Struct(fields) => {
            for value in fields.values() {
                collect_symbolic_vars(value, symbols)
            }
        }
        Val::Ctor(_, value) => collect_symbolic_vars(value, symbols),
        Val::SymbolicCtor(sym, fields) => {
            if !symbols.contains(sym) {
                symbols.push(*sym)
            }
            for value in fields.values() {
                collect_symbolic_vars(value, symbols)
            }
        }
        _ => (),
    }
}

/// SplitMix64 的单轮混合；同一路径和字段序号始终得到同一候选值。
fn splitmix64(mut value: u64) -> u64 {
    value = value.wrapping_add(0x9e37_79b9_7f4a_7c15);
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

/// 生成给定宽度位向量的一个确定性候选值。
///
/// 位宽超过 64 时仍是有限域，但不能只复用一个 64 位随机数；这里每 64 位独立混合一次，
/// 并保持 `Exp::Bits` 所要求的低位在前的位序。
fn bitvector_candidate(seed: u64, width: u32) -> isla_lib::smt::smtlib::Exp<Sym> {
    if width <= 64 {
        let value = if width == 64 { splitmix64(seed) } else { splitmix64(seed) & ((1u64 << width) - 1) };
        return isla_lib::smt::smtlib::Exp::Bits64(isla_lib::bitvector::b64::B64::new(value, width));
    }

    let mut bits = Vec::with_capacity(width as usize);
    for word_index in 0..((width + 63) / 64) {
        let word = splitmix64(seed.wrapping_add(word_index as u64));
        let word_width = (width - word_index * 64).min(64);
        for bit_index in 0..word_width {
            bits.push((word >> bit_index) & 1 == 1);
        }
    }
    isla_lib::smt::smtlib::Exp::Bits(bits)
}

/// 为路径未约束到的有限域字段选择不同的代表值。
///
/// `funct6` 等枚举字段若在 dispatch 前就走到 `Illegal_Instruction()`，Z3 会在每条这样的
/// 非法路径上都返回同一个默认成员，致使全部非法用例集中标到同一条子指令。布尔值和位向量也有同样
/// 问题，例如未约束的寄存器号会反复取 `v0`。这里按路径签名和字段序号为 enum、bool、
/// bitvector 各生成一个确定性候选；位向量虽可能很宽，但每条非法路径只尝试一个候选，绝不
/// 枚举指数大小的完整取值空间。bool/bitvector 只处理模型明确标为 `Arbitrary` 的字段，并把
/// 全部候选合并成一次 `check_sat_with`；成功路径不会调用本函数，避免不必要地增加高路径数
/// 指令的 SMT 查询。
///
/// 每个候选必须先经 `check_sat_with` 验证才能 `Assert`。路径已约束到其它值时验证为
/// `Unsat`，不会被改动；可满足时钉住的值本来就是该路径的模型，因此只影响原先的
/// "任意值"如何实例化，不改变路径语义。
fn diversify_unconstrained_finite_domains<'ir, B: BV>(
    args: &[Val<B>],
    signature: u64,
    shared_state: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
) -> Result<(), ExecError> {
    let mut symbols = Vec::new();
    for arg in args {
        collect_symbolic_vars(arg, &mut symbols)
    }
    if symbols.is_empty() {
        return Ok(());
    }

    // 先用一个模型识别各符号的有限域类型。bool/bitvector 只有在模型明确标为 Arbitrary
    // 时才多样化；有具体模型值说明路径至少部分依赖它，不能为每个这样的字段额外做 SMT 查询。
    let mut finite_domain_symbols = Vec::new();
    match solver.check_sat(SourceLoc::unknown()) {
        isla_lib::smt::SmtResult::Sat => (),
        isla_lib::smt::SmtResult::Unsat | isla_lib::smt::SmtResult::Unproven(_) => return Ok(()),
        isla_lib::smt::SmtResult::Error(error) => return Err(ExecError::Smt(error)),
    }
    {
        let mut model = Model::new(solver);
        for sym in symbols {
            match model.get_finite_domain_var(sym)? {
                Some(isla_lib::smt::ModelVal::Exp(isla_lib::smt::smtlib::Exp::Enum(member))) => {
                    finite_domain_symbols.push((sym, FiniteDomain::Enum(member)))
                }
                Some(isla_lib::smt::ModelVal::Arbitrary(isla_lib::smt::smtlib::Ty::Bool)) => {
                    finite_domain_symbols.push((sym, FiniteDomain::ArbitraryBool))
                }
                Some(isla_lib::smt::ModelVal::Arbitrary(isla_lib::smt::smtlib::Ty::BitVec(width))) => {
                    finite_domain_symbols.push((sym, FiniteDomain::ArbitraryBitVec(width)))
                }
                Some(_) | None => (),
            }
        }
    }

    // 枚举保留旧实现的成员轮转顺序，避免无关 bool/bitvector 字段的加入改变既有 enum 用例。
    let mut enum_index = 0;
    let mut arbitrary_preferred = None;
    for (index, (sym, domain)) in finite_domain_symbols.into_iter().enumerate() {
        let seed = signature ^ index as u64;
        match domain {
            FiniteDomain::Enum(member) => {
                let member_index = enum_index;
                enum_index += 1;
                let members = match shared_state.type_info.enums.get(&member.enum_id.to_name()) {
                    Some(members) if members.len() > 1 => members.len(),
                    _ => continue,
                };
                let candidate = (signature.wrapping_add(member_index) % members as u64) as usize;
                if candidate == member.member {
                    continue;
                }
                let candidate = isla_lib::smt::smtlib::Exp::Enum(isla_lib::smt::EnumMember {
                    enum_id: member.enum_id,
                    member: candidate,
                });
                let preferred =
                    isla_lib::smt::smtlib::Exp::Eq(Box::new(isla_lib::smt::smtlib::Exp::Var(sym)), Box::new(candidate));
                // Unsat 说明这条路径已经把该字段约束成别的值了，保持原样。
                match solver.check_sat_with(&preferred, SourceLoc::unknown()) {
                    isla_lib::smt::SmtResult::Sat => solver.add(isla_lib::smt::smtlib::Def::Assert(preferred)),
                    isla_lib::smt::SmtResult::Unsat | isla_lib::smt::SmtResult::Unproven(_) => (),
                    isla_lib::smt::SmtResult::Error(error) => return Err(ExecError::Smt(error)),
                }
            }
            FiniteDomain::ArbitraryBool | FiniteDomain::ArbitraryBitVec(_) => {
                let candidate = match domain {
                    FiniteDomain::ArbitraryBool => isla_lib::smt::smtlib::Exp::Bool(splitmix64(seed) & 1 == 1),
                    FiniteDomain::ArbitraryBitVec(width) => bitvector_candidate(seed, width),
                    FiniteDomain::Enum(_) => unreachable!(),
                };
                let preferred =
                    isla_lib::smt::smtlib::Exp::Eq(Box::new(isla_lib::smt::smtlib::Exp::Var(sym)), Box::new(candidate));
                arbitrary_preferred = Some(match arbitrary_preferred {
                    Some(previous) => isla_lib::smt::smtlib::Exp::And(Box::new(previous), Box::new(preferred)),
                    None => preferred,
                });
            }
        }
    }
    // 同一条路径的全部无解释 bool/bitvector 候选一起验证，避免字段数线性放大 SMT 查询数。
    if let Some(preferred) = arbitrary_preferred {
        match solver.check_sat_with(&preferred, SourceLoc::unknown()) {
            isla_lib::smt::SmtResult::Sat => solver.add(isla_lib::smt::smtlib::Def::Assert(preferred)),
            isla_lib::smt::SmtResult::Unsat | isla_lib::smt::SmtResult::Unproven(_) => (),
            isla_lib::smt::SmtResult::Error(error) => return Err(ExecError::Smt(error)),
        }
    }
    Ok(())
}

enum FiniteDomain {
    Enum(isla_lib::smt::EnumMember),
    ArbitraryBool,
    ArbitraryBitVec(u32),
}

/// 输出层配额：按 `(助记符, 完整 test-ins, ret_val 类别)` 分组，每组最多保留 N 条。
///
/// 这是 KLEE `emittedErrors` 的可复现改写——把"限流只作用在输出层、执行路径一条不少"
/// 的设计原样保留，把全局 static 集合换成"所有 worker join 后做一次确定性归并"。
/// 成功用例（`Retire_Success`）默认不限量，配额只压非法用例。
///
/// 分组键带了完整 `test-ins`：同一个非法编码配不同 vtype 各算一条是主要冗余形态，
/// 按 `(助记符, test-ins)` 分组能让这些落在同一个桶里被均匀取样。
#[derive(Clone, Debug, Default)]
pub struct CaseQuota {
    /// 按 `ret_val` 类别名做前缀过滤的配额。key 是 ret_val 字符串里的构造子名
    /// （例如 `Illegal_Instruction`、`Retire_Success`），value 是每组上限。
    /// 未列出的类别不限量。
    pub per_class: BTreeMap<String, u32>,
}

impl CaseQuota {
    fn from_config(map: &BTreeMap<String, u32>) -> Self {
        CaseQuota { per_class: map.clone() }
    }

    fn limit_for(&self, ret_val: &str) -> Option<u32> {
        // ret_val 形如 "Illegal_Instruction(())" / "Retire_Success(())"，取构造子名做匹配。
        let name = ret_val.split('(').next().unwrap_or(ret_val);
        self.per_class.get(name).copied()
    }
}

/// 收尾阶段的确定性归并：分组配额 + 全量 canonical sort。
///
/// 顺序由 `path_signature` + 序列化文本（tie-breaker）决定，与 worker 调度无关，
/// 因此 THREADS=1/4/64 跑出来的 JSON 逐字节一致。
fn finalize_cases(mut cases: Vec<CollectedCase>, quota: &Option<CaseQuota>) -> Vec<AssemGenJsonItem> {
    // gen只保留已具体化的可重放见证，超时终态由批次层单独写入diagnostics。
    cases.retain(|case| {
        !case.materialization_timed_out && !case.item.test_ins.is_empty() && !case.item.test_ins_encdec.is_empty()
    });
    // 1. 组内配额：按 (助记符, 完整 test-ins, ret_val 类别) 分桶，每组按签名均匀取样。
    if let Some(quota) = quota {
        cases = apply_case_quota(cases, quota);
    }
    // 2. 全量稳定排序：签名 + 序列化文本做 tie-breaker，杜绝签名碰撞时的调度依赖。
    cases.sort_by(|a, b| {
        let a_text = serde_json::to_string(&a.item).expect("AssemGenJsonItem 序列化失败");
        let b_text = serde_json::to_string(&b.item).expect("AssemGenJsonItem 序列化失败");
        a.path_signature.cmp(&b.path_signature).then_with(|| a_text.cmp(&b_text))
    });
    cases
        .into_iter()
        .map(|mut case| {
            case.item.path_signature = case.path_signature;
            case.item
        })
        .collect()
}

fn apply_case_quota(cases: Vec<CollectedCase>, quota: &CaseQuota) -> Vec<CollectedCase> {
    use std::collections::HashMap;
    // 先按分组键装桶。
    let mut buckets: HashMap<(String, String, String), Vec<CollectedCase>> = HashMap::new();
    for case in cases {
        let mnemonic = case.item.test_ins.split_whitespace().next().unwrap_or("").to_string();
        let ret_class = case.item.ret_val.split('(').next().unwrap_or("").to_string();
        let key = (mnemonic, case.item.test_ins.clone(), ret_class);
        buckets.entry(key).or_default().push(case);
    }
    // 每个桶按 ret_val 类别查配额；超过配额的按签名均匀取样。
    let mut kept = Vec::with_capacity(buckets.values().map(|v| v.len()).sum());
    for (_, mut bucket) in buckets {
        let limit = bucket.first().and_then(|c| quota.limit_for(&c.item.ret_val));
        match limit {
            Some(0) => {}
            Some(n) if (n as usize) < bucket.len() => {
                bucket.sort_by(|a, b| {
                    let a_text = serde_json::to_string(&a.item).expect("AssemGenJsonItem 序列化失败");
                    let b_text = serde_json::to_string(&b.item).expect("AssemGenJsonItem 序列化失败");
                    a.path_signature.cmp(&b.path_signature).then_with(|| a_text.cmp(&b_text))
                });
                let k = bucket.len();
                for i in 0..n as usize {
                    // 均匀取样：在排序后的桶里等间距取 n 个，比取前 n 更能让 vtype/操作数分散。
                    let idx = if n == 1 { 0 } else { i * (k - 1) / (n as usize - 1) };
                    kept.push(bucket[idx].clone());
                }
            }
            _ => kept.extend(bucket),
        }
    }
    kept
}

fn solve_execution_options(symtab: &Symtab, config: &ExecutionConfig) -> ExecutionOptions {
    ExecutionOptions::for_symbolic_dag(config, symtab)
}

/// 基于用户指定的 itrace 基路径和 clause 名，生成每个 clause 独立的输出文件路径。
/// 规则：`output/itrace.txt` + clause `zadd` → `output/itrace_zadd.txt`
#[cfg(feature = "tracetool")]
fn clause_trace_output_path(base_path: &Path, clause: &str) -> PathBuf {
    let stem = base_path.file_stem().and_then(|s| s.to_str()).unwrap_or("itrace");
    let extension = base_path.extension().and_then(|s| s.to_str()).unwrap_or("txt");
    let new_name = format!("{}_{}.{}", stem, clause, extension);
    base_path.with_file_name(new_name)
}

use isla_lib::tracetool::TraceOptions;

/// solve-state 子命令的主入口函数
/// 支持通过 clause 名、扩展名、汇编指令名或 --all 来筛选需要符号执行的 clause
pub fn solve_state_main<'ir, B: BV>(
    shared_state: &SharedState<'ir, B>,
    regs: &'ir RegisterBindings<'ir, B>,
    lets: &'ir Bindings<'ir, B>,
    initial_memory: Option<isla_lib::memory::Memory<B>>,
    target: &mut dyn Target<B>,
    clauses: &[String],
    extensions: &[String],
    instruction_names: &[String],
    run_all: bool,
    trace_options: TraceOptions,
    ir_file_path: Option<PathBuf>,
    num_threads: usize,
    timeout: Option<u64>,
    execution_config: &ExecutionConfig,
    fixed_inputs: &FixedSolveInputs<B>,
    value_hints: &[isla_lib::config::ValueHintConfig],
    memory_regions: Option<&[isla_lib::config::MemoryRegionConfig]>,
    encoding_slices: &[isla_lib::config::EncodingSliceConfig],
    sample_options: &super::samples::SampleOptions,
) -> bool {
    let model_timeout =
        execution_config.execution_limits.solver.model_timeout_ms.map(|value| Duration::from_millis(value.get()));
    #[cfg(not(feature = "smt-thread-interrupt"))]
    if model_timeout.is_some() {
        eprintln!("execution_limits.solver.model_timeout_ms 需要使用 --features smt-thread-interrupt 构建 isarch");
        return false;
    }

    let mut samples =
        match super::samples::SampleSession::new(sample_options, execution_config.path_merge.enumeration.as_ref()) {
            Ok(samples) => samples,
            Err(error) => {
                eprintln!("样本配置错误：{error}");
                return false;
            }
        };
    let trace_path = trace_options.output.clone();
    let case_quota = execution_config.execution_limits.case_quota.as_ref().map(CaseQuota::from_config);
    let mut clause_set: HashSet<String> = HashSet::new();
    let mut success = true;
    let mut sample_paths_complete = true;

    // 添加显式指定的 clause
    clause_set.extend(clauses.iter().map(|clause| normalize_clause_name(clause)));

    // 添加扩展对应的 clause
    for ext in extensions {
        let ext_clauses = target.extension_clauses(ext);
        if ext_clauses.is_empty() {
            log!(log::SYM_EXEC, &format!("警告: 未知扩展 '{}'", ext));
            success = false;
        }
        clause_set.extend(ext_clauses);
    }

    // 根据汇编指令名查找对应的 clause
    if !instruction_names.is_empty() {
        let instruction_map = list_instructions(target, shared_state, regs, lets);
        for inst_name in instruction_names {
            let mut found = false;
            for (clause_display_name, names) in &instruction_map {
                if names.iter().any(|n| n == inst_name) {
                    clause_set.insert(zencode::encode(clause_display_name));
                    found = true;
                }
            }
            if !found {
                log!(log::SYM_EXEC, &format!("警告: 未找到指令 '{}' 对应的 clause", inst_name));
                success = false;
            }
        }
    }

    // --all 模式：执行所有 clause
    if run_all {
        clause_set.extend(get_all_clause_names(target, shared_state));
    }

    #[cfg(not(feature = "tracetool"))]
    let _ = (&trace_path, &ir_file_path);

    #[cfg(feature = "tracetool")]
    if trace_path.is_some() && ir_file_path.is_none() {
        panic!("itrace: 使用 --itrace 时必须同时指定 --arch/-A 提供 IR 文件路径");
    }

    let mut resolved_cache_dirs = if samples.path_cache.read.is_some() {
        let encoding = samples.path_cache.encoding.unwrap();
        match super::path_cache::discover_cache_dirs(&samples.path_cache.read_roots(), encoding) {
            Ok(dirs) => dirs,
            Err(error) => {
                eprintln!("路径缓存发现失败：{error}");
                return false;
            }
        }
    } else {
        Vec::new()
    };

    let derive_from_cache = clause_set.is_empty() && samples.fuzz.is_some() && !resolved_cache_dirs.is_empty();
    if derive_from_cache {
        match super::path_cache::discover_manifest_clauses(&resolved_cache_dirs) {
            Ok(derived) => clause_set.extend(derived),
            Err(error) => {
                eprintln!("从路径缓存推导 clause 失败：{error}");
                return false;
            }
        }
    }

    if let Some(path) = &samples.path_cache.cache_tiers {
        let tiers = match super::path_cache::tiers::TierManifest::load(path) {
            Ok(tiers) => tiers,
            Err(error) => {
                eprintln!("{error}");
                return false;
            }
        };
        let mut candidates: Vec<_> = clause_set.iter().cloned().collect();
        candidates.sort_unstable();
        eprintln!("[CACHE_TIERS] {}\n{}", tiers.model, tiers.summarize(&candidates).format_summary());
        if let Some(tier) = samples.path_cache.cache_tier_filter {
            clause_set = tiers.filter_clauses(&candidates, tier).into_iter().collect();
            if clause_set.is_empty() {
                eprintln!("缓存分级筛选后没有可执行的子句");
                return false;
            }
        }
    }

    // 分级筛选也适用于 --all 和从缓存推导子句的 fuzz，目录必须与筛选结果同步。
    if !clause_set.is_empty()
        && !resolved_cache_dirs.is_empty()
        && ((!derive_from_cache && !run_all) || samples.path_cache.cache_tier_filter.is_some())
    {
        match super::path_cache::filter_cache_dirs_by_clauses(&resolved_cache_dirs, &clause_set) {
            Ok(filtered) => resolved_cache_dirs = filtered,
            Err(error) => {
                eprintln!("按子句筛选路径缓存失败：{error}");
                return false;
            }
        }
    }

    if clause_set.is_empty() {
        eprintln!("错误: 未指定任何要符号执行的 clause");
        eprintln!("请使用 --clause, --extension, --instruction-name 或 --all 指定");
        return false;
    }

    shared_state.execution_stats.reset();
    let stats_reporter = if shared_state.execution_stats.enabled()
        || isla_lib::executor::stats::merge_diagnostics::enabled()
        || isla_lib::executor::stats::memory_stats::enabled()
    {
        let stats = shared_state.execution_stats.clone();
        if stats.enabled() {
            stats.prepare_snapshot(&shared_state.symtab);
        }
        Some(isla_lib::executor::stats::merge_diagnostics::SnapshotReporter::start(
            stats,
            std::time::Duration::from_secs(15),
        ))
    } else {
        None
    };
    let num_clauses = clause_set.len();
    let multi_cache_fuzz = resolved_cache_dirs.len() > 1;
    if multi_cache_fuzz {
        assert!(samples.fuzz.is_some(), "多目录/多子句 --path-cache-read 仅支持 fuzz 模式");
    } else {
        assert!(!samples.path_cache.enabled() || num_clauses == 1, "缓存一次只能保存或恢复一个 clause");
        if let Some(single_dir) = resolved_cache_dirs.first() {
            samples.path_cache.read = Some(single_dir.clone());
            samples.path_cache.extra_reads.clear();
        }
    }
    log!(log::SYM_EXEC, &format!("solve_state: 共 {} 个 clause 待执行", num_clauses));
    let mut execution_options = solve_execution_options(&shared_state.symtab, execution_config);
    // 样本入口已经决定 CLI 与 TOML 的优先级，执行器及终态过滤使用同一份有效配置。
    execution_options.filter_model_exceptions = samples.filter_model_exceptions.clone().into();

    if multi_cache_fuzz {
        target.validate_cached_idle_masks(shared_state, lets).expect("多目录缓存的空闲偏好配置无效");
        let session = samples.fuzz.as_ref().unwrap();
        let mut cache = super::path_cache::Run::new(&samples.path_cache, "multi", session.output());
        let mut seen_clauses = std::collections::BTreeSet::new();
        let mut caches = super::path_cache::MultiCache::new();
        let mut have_binding_scope = false;
        let mut total_summary = super::solve_summary::SolveSummary::default();
        let current_memory_layout = super::path_cache::build_manifest_memory_layout(target, initial_memory.as_ref());
        cache.memory_layout = current_memory_layout.clone();
        let load_workers = num_threads.max(1).min(resolved_cache_dirs.len().max(1));
        let loaded_caches: Vec<_> = if load_workers <= 1 || resolved_cache_dirs.len() <= 1 {
            resolved_cache_dirs
                .iter()
                .map(|dir| {
                    super::path_cache::load_with_manifest_clause(
                        dir,
                        &samples.path_cache,
                        shared_state,
                        current_memory_layout.as_ref(),
                        &cache.stages,
                    )
                })
                .collect()
        } else {
            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            let slots: Vec<std::sync::Mutex<Option<_>>> =
                (0..resolved_cache_dirs.len()).map(|_| std::sync::Mutex::new(None)).collect();
            let dirs_ref = &resolved_cache_dirs;
            let path_cache_ref = &samples.path_cache;
            let layout_ref = current_memory_layout.as_ref();
            let stages_ref = &cache.stages;
            std::thread::scope(|scope| {
                let next_ref = &next_idx;
                let slots_ref = &slots;
                let handles: Vec<_> = (0..load_workers)
                    .map(|_| {
                        scope.spawn(move || loop {
                            let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            if idx >= dirs_ref.len() {
                                break;
                            }
                            let loaded = super::path_cache::load_with_manifest_clause(
                                &dirs_ref[idx],
                                path_cache_ref,
                                shared_state,
                                layout_ref,
                                stages_ref,
                            );
                            *slots_ref[idx].lock().unwrap() = Some(loaded);
                        })
                    })
                    .collect();
                for handle in handles {
                    handle.join().expect("并行加载多子句路径缓存线程异常");
                }
            });
            slots.into_iter().map(|slot| slot.into_inner().unwrap().expect("多子句缓存槽位缺失")).collect()
        };
        for mut loaded in loaded_caches {
            assert!(
                seen_clauses.insert(loaded.manifest.clause.clone()),
                "多子句缓存重复加载子句 {}",
                loaded.manifest.clause
            );
            if seen_clauses.len() > 1 {
                if !loaded.manifest.path_signatures.is_empty() {
                    if !have_binding_scope {
                        let bindings = loaded
                            .manifest
                            .model_bindings
                            .iter()
                            .map(|(key, sym)| (key.clone(), isla_lib::smt::Sym::from_u32(*sym)))
                            .collect::<Vec<_>>();
                        target.restore_model_bindings(&bindings).expect("缓存模型绑定与当前 target 配置不匹配");
                    } else {
                        let expected = target
                            .model_bindings()
                            .iter()
                            .map(|(key, sym)| (key.clone(), sym.as_u32()))
                            .collect::<Vec<_>>();
                        assert_eq!(
                            loaded.manifest.model_bindings, expected,
                            "多子句缓存 {} 的模型绑定不一致",
                            loaded.manifest.clause
                        );
                    }
                }
            } else {
                super::path_cache::restore_target(&loaded.manifest, target);
            }
            // 无路径时没有符号声明域。非空缓存的空绑定表也必须参与后续一致性检查。
            have_binding_scope |= !loaded.manifest.path_signatures.is_empty();
            let summary = loaded.filter_model_exceptions(&samples.filter_model_exceptions, shared_state);
            for path in &loaded.paths {
                total_summary.path_count.add_path(path.records.iter());
            }
            total_summary.model_exception_paths += summary.model_exception_paths;
            caches.push(loaded).unwrap_or_else(|e| panic!("{e}"));
        }
        for requested in &clause_set {
            assert!(
                seen_clauses.contains(requested),
                "--clause {} 未出现在已加载的多子句缓存集合 {:?} 中",
                requested,
                seen_clauses
            );
        }
        let mut master = caches.merge(target);
        let mut paths = std::mem::take(&mut master.paths);
        let memory_layout = session.difftest_memory_layout();
        super::path_cache::adapt_paths_to_target(&mut paths, shared_state, target, memory_layout.as_ref());
        eprintln!("[PATH_COUNT] {}", total_summary.path_count.json(false));
        cache.summary = total_summary;
        cache.loaded = Some(master);
        drop(stats_reporter);
        return match super::fuzz::run(
            session,
            paths,
            shared_state,
            regs,
            lets,
            target,
            num_threads,
            0.0,
            cache,
            &execution_options,
            samples.witness_randomization_seed,
        ) {
            Ok(()) => true,
            Err(error) => {
                eprintln!("{error}");
                false
            }
        };
    }

    for clause in clause_set {
        #[cfg(feature = "tracetool")]
        if let Some(base_path) = &trace_path {
            // 多个 clause 同时执行时，为每个 clause 生成独立 itrace 输出文件，避免互相覆盖。
            let output_path =
                if num_clauses > 1 { clause_trace_output_path(base_path, &clause) } else { base_path.clone() };
            if let Some(ir) = ir_file_path.as_ref() {
                // 每次执行前用当前 clause、IR 文件和输出路径配置 itrace 追踪器。
                shared_state.trace.configure(clause.as_str(), ir.clone(), Some(output_path), &shared_state.symtab);
                shared_state.trace.set_traces(
                    trace_options.instructions,
                    trace_options.functions,
                    trace_options.branches,
                );
                shared_state.trace.write_branch_sites(shared_state);
            }
        }

        // P2 编码维度预分片：配置声明了该 clause 的分片时接管批计划（自由
        // 对照批 + 每片钉死编码的求解批）。两套钉值通道（编码分片 × 值域
        // hint）组合是配置级爆炸面，分片激活时该 clause 的 value_hints 批
        // 让位并记日志；无分片声明时维持 P1 的 hint 批计划。
        let slice_batches = match super::encoding_slices::plan_slice_batches(
            target,
            encoding_slices,
            &clause,
            shared_state,
            regs,
            lets,
            &fixed_inputs.prestate,
            fixed_inputs.instruction,
        ) {
            Ok(batches) => batches,
            Err(error) => {
                eprintln!("错误: clause '{}' 编码分片批计划失败: {}", clause, error);
                log!(log::SYM_EXEC, &format!("solve_state: {} 编码分片批计划错误 {}", clause, error));
                success = false;
                continue;
            }
        };
        if slice_batches.is_some() {
            // 同名 CSR 的冲突在计划期拦下（分片 prestate 与 [symbolic_registers] 的
            // 矛盾不该等到执行期防御 panic）
            let csr_conflict = target.symbolic_csrs().iter().find_map(|csr| {
                let conflict = encoding_slices
                    .iter()
                    .filter(|slice| normalize_clause_name(&slice.clause) == clause)
                    .any(|slice| slice.prestate.contains_key(csr.register_name()));
                conflict.then(|| {
                    format!(
                        "编码分片 prestate 钉值 {} 与 [symbolic_registers] 同名冲突（符号化 CSR 不能再钉具体值）",
                        csr.name
                    )
                })
            });
            if let Some(error) = csr_conflict {
                eprintln!("错误: clause '{}' {}", clause, error);
                log!(log::SYM_EXEC, &format!("solve_state: {} {}", clause, error));
                success = false;
                continue;
            }
            let has_hints = value_hints.iter().any(|hint| super::value_hints::hint_matches_clause(hint, &clause));
            if has_hints {
                log!(
                    log::SYM_EXEC,
                    &format!(
                        "solve_state: {} 编码分片激活，value_hints 批让位（分片批已钉编码，避免两套钉值笛卡尔积）",
                        clause
                    )
                );
            }
        }
        // P1 值域 signposting：批调度——首批恒为自由批（无提示档对照，保证
        // signposting 不压缩纯符号路径），其后为作用域内 hint 候选批。批间不
        // 共享假设：每批独立重置 checkpoint 求解，产出合并写入同一 JSON。
        let batches = match slice_batches {
            Some(batches) => batches,
            None => match super::value_hints::plan_solve_batches(
                target,
                value_hints,
                &clause,
                memory_regions,
                shared_state,
                regs,
                &fixed_inputs.prestate,
            ) {
                Ok(batches) => batches,
                Err(error) => {
                    eprintln!("错误: clause '{}' 值域 hint 批计划失败: {}", clause, error);
                    log!(log::SYM_EXEC, &format!("solve_state: {} hint 计划错误 {}", clause, error));
                    success = false;
                    continue;
                }
            },
        };
        assert!(!samples.path_cache.enabled() || batches.len() == 1, "缓存一次只能保存或恢复一个探索批次");
        if batches.len() > 1 {
            log!(
                log::SYM_EXEC,
                &format!(
                    "solve_state: {} 共 {} 个求解批（1 自由批 + {} 个钉值批）",
                    clause,
                    batches.len(),
                    batches.len() - 1
                )
            );
        }

        let mut merged_summary = SolveSummary::default();
        let mut merged_diagnostics = Vec::new();
        let mut merged_items: Vec<AssemGenJsonItem> = Vec::new();
        // P3 encdec 守卫过滤：跨批累计被拒条数，随 JSON 落盘（reason 固定
        // encdec-guard-reject），下游 build/summary 与重放侧可见。
        let mut merged_encdec_guard_rejects: u64 = 0;
        for (batch_index, batch) in batches.iter().enumerate() {
            if batch_index != 0 && isla_lib::executor::program_control::reason().is_some() {
                break;
            }
            let batch_label = batch.label.as_deref();
            log!(
                log::SYM_EXEC,
                &format!(
                    "solve_state: {} 求解批 {}/{}: {}",
                    clause,
                    batch_index + 1,
                    batches.len(),
                    batch_label.unwrap_or("自由批（无 hint）")
                )
            );
            let batch_inputs = FixedSolveInputs {
                instruction: batch.instruction.or(fixed_inputs.instruction),
                prestate: batch.prestate.clone(),
            };
            // P2 分片预算：时间盒取分片覆写与全局 --timeout 的较小值
            let batch_timeout = match batch.timeout {
                Some(timebox) => Some(timeout.map(|global| global.min(timebox)).unwrap_or(timebox)),
                None => timeout,
            };
            match run_symbolic_execute_with_target(
                target,
                &clause,
                shared_state,
                regs,
                lets,
                initial_memory.clone(),
                num_threads,
                batch_timeout,
                model_timeout,
                &execution_options,
                case_quota.clone(),
                &batch_inputs,
                batch_label,
                batch.label.as_deref().filter(|label| label.starts_with("enc-slice:")),
                batch.case_limit,
                &samples,
            ) {
                Ok(outcome) => {
                    sample_paths_complete &= matches!(outcome.summary.status(), "finished" | "not-applicable");
                    log!(
                        log::SYM_EXEC,
                        &format!(
                            "solve_state: {} 批 {}/{} status={}，产出 {} 条用例{}",
                            clause,
                            batch_index + 1,
                            batches.len(),
                            outcome.summary.status(),
                            outcome.items.len(),
                            if outcome.error.is_some() { "（含执行错误，已保留部分产出）" } else { "" }
                        )
                    );
                    // 出错批已物化的部分用例仍保留（与既有"错误路径也落盘"语义
                    // 一致）；执行期错误只终止本批，继续跑剩余批——单批超时不
                    // 应吞掉其他批的产出
                    if let Some(error) = outcome.error {
                        eprintln!(
                            "错误: clause '{}' 符号执行失败（批 {}/{} {}）: {}",
                            clause,
                            batch_index + 1,
                            batches.len(),
                            batch_label.unwrap_or("自由批"),
                            error
                        );
                        log!(
                            log::SYM_EXEC,
                            &format!(
                                "solve_state: {}运行错误 {} (批 {})",
                                clause,
                                error,
                                batch_label.unwrap_or("自由批")
                            )
                        );
                        if samples.fuzz.is_none() || is_solver_failure(&error) {
                            success = false;
                        }
                    }
                    merged_summary.merge(&outcome.summary);
                    merged_diagnostics.extend(outcome.diagnostics);
                    merged_items.extend(outcome.items);
                    merged_encdec_guard_rejects += outcome.encdec_guard_rejects as u64;
                }
                Err(error) => {
                    eprintln!(
                        "错误: clause '{}' 符号执行启动失败（批 {}/{} {}）: {}",
                        clause,
                        batch_index + 1,
                        batches.len(),
                        batch_label.unwrap_or("自由批"),
                        error
                    );
                    log!(
                        log::SYM_EXEC,
                        &format!("solve_state: {}启动错误 {} (批 {})", clause, error, batch_label.unwrap_or("自由批"))
                    );
                    success = false;
                    merged_summary.errors += 1;
                }
            }
            // 每批后增量落盘（覆写为已合并全集）：外层时间盒硬杀时，已完成批的
            // 产出不随进程丢失
            let mut json = AssemGenJson::new(merged_items.clone(), target.domain_manifest(shared_state));
            merged_summary.pending_batches = batches.len() - batch_index - 1;
            json.summary = merged_summary.json();
            json.summary["target-clause"] = serde_json::json!(clause);
            json.diagnostics = merged_diagnostics.clone();
            if merged_encdec_guard_rejects > 0 {
                json.skip.insert("encdec-guard-reject".to_string(), merged_encdec_guard_rejects);
            }
            json.to_json(Some(format!("output/{}_{}.json", target.arch_pretty_name(), clause)));
        }

        #[cfg(feature = "tracetool")]
        if trace_path.is_some() {
            shared_state.trace.dump();
        }
        if isla_lib::executor::program_control::reason().is_some() {
            break;
        }
    }

    drop(stats_reporter);
    super::solve_summary::print_execution_stats(shared_state);
    samples.finish(
        sample_options,
        success && sample_paths_complete && isla_lib::executor::program_control::reason().is_none(),
    );
    success
}

#[allow(non_snake_case)]
fn symbolic_args_from_types<B: BV>(
    execution_function: Name,
    instruction_name: &str,
    shared_state: &SharedState<B>,
    solver: &mut Solver<B>,
) -> Result<Val<B>, ExecError> {
    let ctor_name = shared_state.symtab.lookup(instruction_name);
    let (args, _, _) = shared_state.functions.get(&execution_function).expect("指令执行入口必须存在");
    let [(_, Ty::Union(instruction_union))] = args.as_slice() else {
        panic!("指令执行入口必须接收一个指令联合类型参数");
    };
    let union_members = shared_state.type_info.unions.get(instruction_union).expect("指令联合类型必须存在");
    let Some((_, ctor_ty)) = union_members.iter().find(|(n, _ty)| *n == ctor_name) else {
        return Err(ExecError::Type(
            format!("指令 '{}' 不在 {} 联合类型中", instruction_name, shared_state.symtab.to_str(*instruction_union)),
            SourceLoc::unknown(),
        ));
    };

    symbolic(ctor_ty, shared_state, solver, SourceLoc::unknown())
}

pub(super) struct BatchOutcome {
    items: Vec<AssemGenJsonItem>,
    summary: SolveSummary,
    diagnostics: Vec<serde_json::Value>,
    error: Option<ExecError>,
    encdec_guard_rejects: usize,
}

#[cfg(test)]
impl BatchOutcome {
    pub(super) fn json_items(&self) -> serde_json::Value {
        serde_json::to_value(&self.items).unwrap()
    }
}

fn can_share_entries(limits: &ExecutionOptions, has_case_budget: bool) -> bool {
    // 旧的有限配额按路径签名选样；各原路径也各自扣除控制流预算。
    !has_case_budget
        && !limits.limits.has_control_flow_budget()
        && limits.limits.on_limit_reached != Some(isla_lib::executor::LimitBehavior::Concretize)
}

pub(super) fn run_symbolic_execute_with_target<'ir, B: BV>(
    target: &mut dyn Target<B>,
    instruction_name: &str,
    shared_state: &SharedState<'ir, B>,
    regs: &'ir RegisterBindings<'ir, B>,
    lets: &'ir Bindings<'ir, B>,
    initial_memory: Option<isla_lib::memory::Memory<B>>,
    num_threads: usize,
    timeout: Option<u64>,
    model_timeout: Option<Duration>,
    execution_options: &ExecutionOptions,
    case_quota: Option<CaseQuota>,
    fixed_inputs: &FixedSolveInputs<B>,
    hint_label: Option<&str>,
    slice_label: Option<&str>,
    case_limit: Option<u32>,
    samples: &super::samples::SampleSession,
) -> Result<BatchOutcome, ExecError> {
    use isla_lib::smt::checkpoint;

    let drop_start = shared_state.execution_stats.solver_path_drop_count();
    let enumeration = &execution_options.path_merge.merge_enumeration;
    let bound_enabled = enumeration.enabled && enumeration.mode == MergeEnumerationMode::Bound;
    let mut cache = super::path_cache::Run::new(
        &samples.path_cache,
        instruction_name,
        samples.fuzz.as_ref().map_or(std::path::Path::new("output"), |session| session.output()),
    );
    let current_memory_layout = super::path_cache::build_manifest_memory_layout(target, initial_memory.as_ref());
    cache.memory_layout = current_memory_layout.clone();
    if let Some(directory) = &samples.path_cache.read {
        target.validate_cached_idle_masks(shared_state, lets)?;
        let judge_candidates = samples.fuzz.is_none()
            && samples.writer.is_none()
            && (samples.checker.is_some() || samples.resident.is_some());
        let load = if judge_candidates { super::path_cache::load_for_judge } else { super::path_cache::load };
        let mut loaded = load(
            directory,
            &samples.path_cache,
            shared_state,
            instruction_name,
            current_memory_layout.as_ref(),
            &cache.stages,
        );
        super::path_cache::restore_target(&loaded.manifest, target);
        let mut summary = loaded.filter_model_exceptions(&samples.filter_model_exceptions, shared_state);
        let memory_layout = samples.fuzz.as_ref().and_then(|s| s.difftest_memory_layout());
        super::path_cache::adapt_paths_to_target(&mut loaded.paths, shared_state, target, memory_layout.as_ref());
        for path in &loaded.paths {
            summary.path_count.add_path(path.records.iter());
        }
        if bound_enabled {
            summary.path_count.enable_bound();
            // 上界模式对每条缓存路径重放检查点。大型缓存的重放可能很慢。
            let context = Context::new(Config::new());
            for path in &loaded.paths {
                if isla_lib::executor::program_control::reason().is_some() {
                    break;
                }
                let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
                let frame = MergeEnumeration {
                    records: &path.records,
                    pure_definitions: &path.pure_definitions,
                    signature: path.signature,
                };
                match frame.bound(&mut solver) {
                    Ok(bound) => summary.path_count.add_bound(bound),
                    Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => break,
                    Err(error) => return Err(error),
                }
            }
            if let Some(reason) = isla_lib::executor::program_control::reason() {
                summary.stop_reason = Some(reason.into());
            }
        }
        eprintln!("[PATH_COUNT] {}", summary.path_count.json(summary.stop_reason.is_some()));
        if samples.fuzz.is_none()
            && samples.path_cache.recompute_facts
            && isla_lib::executor::program_control::reason().is_none()
        {
            let started = std::time::Instant::now();
            super::path_cache::recompute_facts(&loaded.paths, &loaded.facts, &mut loaded.timing)?;
            cache.stages.record(
                "fast_facts",
                started.elapsed().as_secs_f64(),
                serde_json::json!({"recomputed":true,"paths":loaded.paths.len()}),
            );
        }
        let paths = std::mem::take(&mut loaded.paths);
        cache.summary = summary.clone();
        cache.loaded = Some(loaded);
        let proceed = isla_lib::executor::program_control::reason().is_none();
        if let Some(session) = samples.fuzz.as_ref().filter(|_| proceed) {
            super::fuzz::run(
                session,
                paths,
                shared_state,
                regs,
                lets,
                target,
                num_threads,
                0.0,
                cache,
                execution_options,
                samples.witness_randomization_seed,
            )
            .map_err(|error| ExecError::Type(error, SourceLoc::unknown()))?;
        } else if let Some(checker) = samples.resident.as_ref().filter(|_| proceed) {
            super::resident::run(
                paths,
                checker,
                shared_state,
                target,
                num_threads,
                0.0,
                samples.resident_fast,
                samples.resident_batch_size,
            );
        } else if samples.writer.is_some() || samples.checker.is_some() {
            let config = Config::for_sample(judge_candidates);
            let context = Context::new(config);
            for path in paths {
                if isla_lib::executor::program_control::reason().is_some() {
                    break;
                }
                let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
                super::samples::export_cached_path(
                    &path,
                    &mut solver,
                    shared_state,
                    target,
                    execution_options,
                    samples.writer.as_ref(),
                    samples.checker.as_ref(),
                    samples.witness_randomization_seed,
                )?;
            }
        }
        return Ok(BatchOutcome {
            items: Vec::new(),
            summary,
            diagnostics: Vec::new(),
            error: None,
            encdec_guard_rejects: 0,
        });
    }
    let state_regs = target.reg_list();

    let mut cfg = Config::new();
    cfg.set_param_value("model", "true");
    let ctx = Context::new(cfg);
    let mut solver = Solver::new(&ctx);
    let mut symbolic_regs = regs.clone();

    // 数组和其他目标回调须先于 checkpoint 声明共享符号。
    let initial_memory = target.initialize_memory(initial_memory, &mut solver);

    let entry_registers = target.instruction_entry_registers().and_then(|entry| {
        let symtab = &shared_state.symtab;
        let pc = symtab.get(&zencode::encode(entry.pc));
        let next_pc = symtab.get(&zencode::encode(entry.next_pc));
        match (pc, next_pc) {
            (None, None) => None,
            (Some(pc), Some(next_pc)) => Some((entry, pc, next_pc)),
            _ => panic!("单指令入口的 PC 与 nextPC 必须同时存在"),
        }
    });
    let independent = (samples.path_cache.write.is_some() || samples.fuzz.is_some())
        && target.sample_isa().and_then(|isa| isa.chain_entry_registers()).is_some()
        && fixed_inputs.instruction.is_none()
        && fixed_inputs.prestate.is_empty();
    let mut original_pc = None;
    if let Some((entry, pc, _)) = &entry_registers {
        // Sail 的 reset 将 pc_reset_address 装入 PC。无寄存器缺省配置的 IR 通过该寄存器提供默认入口。
        let value = match fixed_inputs.prestate.get(pc).or_else(|| regs.get_last_if_initialized(*pc)) {
            Some(value) => value,
            None => {
                let reset = shared_state.symtab.lookup(&zencode::encode(entry.reset_address));
                regs.get_last_if_initialized(reset).expect("模型必须初始化复位地址")
            }
        };
        let Val::Bits(address) = value else { panic!("模型入口 PC 必须是具体位向量") };
        original_pc = Some(*address);
        if let Some(payload_addr) = entry.payload_addr.filter(|_| !independent) {
            if address.lower_u64() != payload_addr {
                return Err(ExecError::Type(
                    format!(
                        "入口 PC {:#x} 与 platform.harness.payload_addr {payload_addr:#x} 不一致",
                        address.lower_u64()
                    ),
                    SourceLoc::command_line(),
                ));
            }
        }
        // 显式位置初态约束必须施加在符号入口上。其余目标先按原顺序分配非位置寄存器和平台符号。
        let initial = if independent && target.initial_state().iter().any(|reg| reg.name == entry.pc) {
            Val::Symbolic(solver.declare_bitvector(address.len(), SourceLoc::unknown()))
        } else {
            value.clone()
        };
        symbolic_regs.assign(*pc, initial, shared_state);
    }

    // pre-state 主动符号化：遍历 target 提供的寄存器、按类型符号化并覆盖，返回 PreStateCtx 供求解后取 pre-state。
    target.setup_pre_state(&mut symbolic_regs, lets, shared_state, &mut solver, &fixed_inputs.prestate)?;

    let constrained_next_pc = entry_registers.as_ref().and_then(|(entry, _, next_pc)| {
        let referenced = shared_state.initial_constraints.iter().any(|constraint| {
            constraint.subexpressions().any(|exp| {
                matches!(exp, Exp::Var(reference) if shared_state.symtab.get_loc(reference).is_some_and(|location| location.id() == *next_pc))
            })
        });
        (referenced || target.initial_state().iter().any(|register| register.name == entry.next_pc))
            .then_some((*next_pc, referenced))
    });
    if let Some((next_pc, true)) = constrained_next_pc {
        if target.pre_state().get(&next_pc).is_none() {
            let initial = symbolic(&shared_state.registers[&next_pc], shared_state, &mut solver, SourceLoc::unknown())
                .expect("入口 nextPC 必须能表示为位向量");
            symbolic_regs.assign(next_pc, initial, shared_state);
        }
    }

    // [symbolic_registers] 声明的 CSR 在这里注入——必须在 setup_pre_state
    // 之后（覆盖 reg_list 全量符号化产生的"整寄存器一个符号"，换成带位约束的
    // 声明并同步 pre_state 记录）、checkpoint 之前（所有路径共享同一组符号
    // 声明与位约束断言）。CLI --prestate 与符号化声明同名是配置矛盾
    // （isarch_main 已给出用户友好报错，此处是防御兜底）。
    if !target.symbolic_csrs().is_empty() {
        for csr in target.symbolic_csrs() {
            let Some(name) = shared_state.symtab.get(&zencode::encode(csr.register_name())) else {
                panic!("防御性编程：符号化 CSR {} 不在当前 IR symtab", csr.name);
            };
            if fixed_inputs.prestate.contains_key(&name) {
                panic!("防御性编程：--prestate {} 与 [symbolic_registers] 同名冲突", csr.name);
            }
        }
        target.apply_symbolic_csrs_to_registers(&mut symbolic_regs, shared_state, lets, &mut solver)?;
    }

    // target 的执行期初始化须先于首次 SAT 与 checkpoint，声明由后续所有路径共享。
    target.initialize_execution(&mut symbolic_regs, shared_state, &mut solver)?;

    if let Some((_, pc, _)) = &entry_registers {
        let original = original_pc.unwrap();
        if independent {
            if target.pre_state().get(pc).is_none() {
                let position = solver.declare_bitvector(original.len(), SourceLoc::unknown());
                symbolic_regs.assign(*pc, Val::Symbolic(position), shared_state);
            }
        }
    }
    // 同步由目标记录且仍对应同一执行初值的前态。其他初态值由样本直接从寄存器表读取。
    let pre_state = target.pre_state_mut();
    let tracked: Vec<_> = if shared_state.initial_constraints.is_empty() {
        Vec::new()
    } else {
        pre_state
            .iter()
            .filter_map(|(&name, value)| (symbolic_regs.get_last_if_initialized(name) == Some(value)).then_some(name))
            .collect()
    };
    symbolic_regs.apply_constraints(
        &shared_state.initial_constraints,
        lets,
        shared_state,
        &mut solver,
        SourceLoc::unknown(),
    )?;
    for name in tracked {
        let value = symbolic_regs.get_last_if_initialized(name).unwrap();
        if pre_state.get(&name) != Some(value) {
            pre_state.insert(name, value.clone());
        }
    }

    // 先区分互相矛盾的前态与真正的空编码域，求解不确定仍作为错误传播。
    match solver.check_candidate_sat(SourceLoc::unknown()) {
        None | Some(isla_lib::smt::SmtResult::Sat) => (),
        Some(isla_lib::smt::SmtResult::Unsat) => {
            return Err(ExecError::Unreachable("当前初态约束不可满足，不能判为编码域不适用".into()))
        }
        Some(isla_lib::smt::SmtResult::Unproven(error)) => return Err(ExecError::Unproven(error)),
        Some(isla_lib::smt::SmtResult::Error(error)) => return Err(ExecError::Smt(error)),
    }

    let codecs = target.instruction_codecs();
    let codecs = if let Some(fixed) = fixed_inputs.instruction {
        let codec = codecs.iter().find(|codec| codec.width == fixed.width).ok_or_else(|| {
            ExecError::Type(format!("目标没有 {} 位固定编码的译码入口", fixed.width), SourceLoc::command_line())
        })?;
        std::slice::from_ref(codec)
    } else {
        codecs
    };
    let mut entry_regs = BTreeMap::new();
    let mut entry_assertions = BTreeMap::new();
    let mut incompatible_widths = BTreeSet::new();
    for codec in codecs {
        let width = codec.width;
        if entry_regs.contains_key(&width) {
            continue;
        }
        let mut initial = symbolic_regs.clone();
        if let Some((_, pc, next_pc)) = &entry_registers {
            let address = symbolic_regs.get_last_if_initialized(*pc).unwrap();
            assert!(width > 0 && width % 8 == 0, "指令编码必须由完整字节组成");
            let delta = B::new(u64::from(width / 8), original_pc.unwrap().len());
            let sequential = match address {
                Val::Bits(address) => Val::Bits(*address + delta),
                Val::Symbolic(sym) => Val::Symbolic(solver.define_bitvector(
                    Exp::Bvadd(Box::new(Exp::Var(*sym)), Box::new(smt_value(&Val::Bits(delta), SourceLoc::unknown())?)),
                    SourceLoc::unknown(),
                )),
                _ => panic!("入口位置必须为位向量"),
            };
            if fixed_inputs.prestate.get(next_pc).is_some_and(|fixed| *fixed != sequential) {
                if fixed_inputs.instruction.is_some() {
                    return Err(ExecError::Type(
                        "固定前态 nextPC 与单指令顺序地址不一致".into(),
                        SourceLoc::command_line(),
                    ));
                }
                incompatible_widths.insert(width);
            }
            if let Some((register, _)) = constrained_next_pc {
                let loc = SourceLoc::unknown();
                let constrained =
                    symbolic_regs.get_last_if_initialized(register).expect("nextPC 初态约束必须绑定入口值");
                if constrained != &sequential {
                    let assertion =
                        Exp::Eq(Box::new(smt_value(constrained, loc)?), Box::new(smt_value(&sequential, loc)?));
                    entry_assertions.insert(width, assertion);
                }
            }
            initial.assign(*next_pc, sequential, shared_state);
        }
        entry_regs.insert(width, initial);
    }

    let execution_function = target.execution_function(&shared_state.symtab);
    let instruction = if let Some(fixed) = fixed_inputs.instruction {
        // 独立译码求解器使用具体寄存器表，并沿用该宽度的 PC 与 nextPC。
        let mut decode_regs =
            decode_register_bindings(regs, &fixed_inputs.prestate, shared_state, target.symbolic_csrs());
        if let Some((_, pc, next_pc)) = &entry_registers {
            let initial = &entry_regs[&fixed.width];
            for register in [*pc, *next_pc] {
                decode_regs.assign(register, initial.get_last_if_initialized(register).unwrap().clone(), shared_state);
            }
        }
        decode_fixed_instruction(&codecs[0], fixed, instruction_name, shared_state, &decode_regs, lets)
            .map_err(|error| ExecError::Type(error, SourceLoc::command_line()))?
    } else {
        let ctor_name = shared_state.symtab.lookup(instruction_name);
        Val::<B>::Ctor(
            ctor_name,
            Box::new(symbolic_args_from_types(
                execution_function.expect("目标模型缺少执行入口"),
                instruction_name,
                shared_state,
                &mut solver,
            )?),
        )
    };
    let fun_args = vec![instruction];
    log!(log::SYM_EXEC, &format!("fun_args:{:?}", fun_args));
    log!(log::ARCH_INFO, &format!("{:?}", state_regs));

    // 生成参数（暂时使用默认值，测试checkpoint机制）

    // 构造指令值

    // 创建checkpoint，包含符号化变量
    let cp = checkpoint(&mut solver);
    // 复用真实编码映射的载荷和守卫；执行入口只接受当前配置中可编码的指令域。
    let entry_bases: BTreeMap<_, _> = entry_regs
        .keys()
        .map(|&width| {
            let point = match entry_assertions.remove(&width) {
                Some(assertion) => cp.with_assertion(assertion, SourceLoc::unknown()),
                None => cp.clone(),
            };
            (width, point)
        })
        .collect();
    let entry_encodings = encoding_paths(codecs, &fun_args[0], shared_state, lets, &cp, |width| {
        (&entry_regs[&width], &entry_bases[&width])
    })?;
    if entry_encodings.iter().any(|encoding| incompatible_widths.contains(&encoding.width)) {
        return Err(ExecError::Type("固定前态 nextPC 与单指令顺序地址不一致".into(), SourceLoc::command_line()));
    }
    let encoding_roots = entry_encodings.len();

    let function = execution_function.expect("目标模型缺少执行入口");
    let mut path_limits = execution_options.clone();
    path_limits.path_merge.collect_merge_definitions |= samples.path_cache.write.is_some();
    let task_state = TaskState::new().with_execution_options(path_limits).with_program_control();

    let root_encodings: Arc<[Val<B>]> = entry_encodings.iter().map(|encoding| encoding.value.clone()).collect();
    let root_widths: Vec<_> = entry_encodings.iter().map(|encoding| encoding.width).collect();
    let entry_event_counts: Vec<_> = entry_encodings
        .iter()
        .map(|encoding| {
            encoding.checkpoint.trace().as_ref().map_or(0, |trace| trace.segment_event_counts().into_iter().sum())
        })
        .collect();
    let entry_checkpoints = entry_encodings.into_iter().map(|encoding| (encoding.width, encoding.checkpoint)).collect();
    let entries = if fixed_inputs.instruction.is_none()
        && can_share_entries(execution_options, case_quota.is_some() || case_limit.is_some())
    {
        entry::plan(entry_checkpoints, &cp, function, &fun_args, shared_state, &task_state)
    } else {
        entry::entries(entry_checkpoints)
    };

    // 使用checkpoint执行函数，支持错误传播
    let result: Arc<Mutex<SolveCollectorState>> =
        Arc::new(Mutex::new(SolveCollectorState::with_case_quota(case_quota)));
    {
        let mut state = result.lock().unwrap();
        // 空编码域不启动执行任务，仍须走同一份探索摘要、缓存发布和 fuzz 收尾。
        if encoding_roots == 0 {
            state.summary.inapplicable_batches = 1;
        } else {
            state.summary.applicable_batches = 1;
        }
        if bound_enabled {
            state.summary.path_count.enable_bound();
        }
    }

    // 续接仍属于同一条机器指令。new_call 保留该路径的寄存器、内存、
    // 路径身份、累计执行时间及分支预算；checkpoint 保留前段约束。
    let profile_paths = std::env::var("ISLA_PROFILE_PATHS").as_deref() == Ok("1");
    isla_lib::executor::stats::memory_stats::reset_resident();
    let resident_paths = Mutex::new(Vec::new());
    let continuations = Arc::new(Mutex::new(Vec::new()));
    let queued_continuations = continuations.clone();
    let target = &*target;
    let collect_path: &ScopedCollector<'ir, '_, B, Mutex<SolveCollectorState>> =
        &|thread, task_id, mut exec_result, shared_state, mut solver, collected| {
            if matches!(exec_result, Err((ExecError::ProgramStopped, _))) {
                let mut state = collected.lock().expect("solve collector mutex poisoned");
                state.summary.record_program_stop(1);
                return;
            }
            let path_profile = profile_paths.then(|| {
                let frame = match &exec_result {
                    Ok((_, frame)) | Err((_, frame)) => frame,
                };
                let timing = frame.path_time_snapshot();
                let smt = isla_lib::smt::path_smt_stats();
                let mut sites = smt.hottest_sites(usize::MAX);
                sites.sort_by(|a, b| b.wall.cmp(&a.wall));
                // 路径累计包含共享前缀，不可跨路径相加当作整项墙钟。
                eprintln!(
                    "[PATH_COST] {}",
                    serde_json::json!({
                        "signature":frame.path_signature(), "scope":"logical-path-with-shared-prefix",
                        "active_seconds":timing.active_wall.as_secs_f64(),
                        "executor_cpu_seconds":timing.executor_cpu.as_secs_f64(),
                        "smt_seconds":smt.wall.as_secs_f64(), "smt_calls":smt.calls,
                        "smt_timeouts":smt.timeouts,
                        "top_sites":sites.iter().take(12).map(|site| serde_json::json!({
                            "location":site.source_loc.location_string(shared_state.symtab.files()),
                            "calls":site.calls, "seconds":site.wall.as_secs_f64(),
                        })).collect::<Vec<_>>(),
                    })
                );
                (std::time::Instant::now(), smt.wall)
            });
            // 仅检查正常完成帧的通用异常槽；错误、超时及未知 Poison 不经过过滤。
            // 早于见证查询、终态计数和 ResidentPath 保存，避免异常进入 DAG 或样本。
            if let Ok((Run::Finished(_), frame)) = &exec_result {
                if frame.get_exception().is_some_and(|(exception, _)| {
                    isla_lib::executor::model_exception::filtered_exception(
                        &samples.filter_model_exceptions,
                        exception,
                        &shared_state.symtab,
                    )
                }) {
                    return;
                }
            }
            // 仅将带有明确 Sail 异常状态的完成终态独立保存；未知 Poison 与执行错误仍失败。
            // 用异常值替换无意义返回槽，终态类型与抛出位置由 samples::path 单独记录。
            let sail_exception = if samples.enabled() {
                if let Ok((Run::Finished(result), frame)) = &mut exec_result {
                    if let Some((exception, _)) = frame.get_exception() {
                        *result = exception.clone();
                        true
                    } else {
                        false
                    }
                } else {
                    false
                }
            } else {
                false
            };
            if !sail_exception {
                if let Ok((Run::Finished(result), frame)) = &exec_result {
                    if let Some((function, argument)) = target.execution_continuation(result, &shared_state.symtab) {
                        let (args, ret_ty, instrs) =
                            shared_state.functions.get(&function).expect("目标模型缺少续接函数");
                        let next_frame =
                            frame.new_call(function, args, ret_ty, Some(std::slice::from_ref(argument)), instrs);
                        queued_continuations.lock().expect("续执行队列锁已损坏").push((
                            task_id,
                            next_frame,
                            checkpoint(&mut solver),
                        ));
                        return;
                    }
                }
            }
            // 每个交付的终态路径计一次，包含显式退出、异常和执行错误。
            match &exec_result {
                Ok((Run::Dead | Run::Suspended, _)) => (),
                Ok((_, frame)) | Err((_, frame)) => {
                    collected.lock().unwrap().summary.path_count.add_path(frame.region_merge_records().iter());
                    if bound_enabled {
                        match frame.merge_bound(&mut solver) {
                            Ok(bound) => {
                                collected.lock().unwrap().summary.path_count.add_bound(bound);
                            }
                            Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => {
                                collected.lock().unwrap().summary.record_program_stop(1);
                                return;
                            }
                            Err(error) => panic!("完成路径的上界计数失败：{error}"),
                        }
                    }
                }
            }
            if let Err((error, frame)) = &exec_result {
                if frame.arm_error().is_some() {
                    let certified = frame.arm_error_certified();
                    let certification = if certified { "checked" } else { "uncertified" };
                    let mut state = collected.lock().expect("solve collector mutex poisoned");
                    state.summary.uncertified |= !certified;
                    state.summary.errors += 1;
                    state.diagnostics.push(serde_json::json!({
                        "status":certification, "reason":"arm-error-leaf",
                        "path-signature":frame.path_signature(), "error":error.to_string(),
                        "source":error.source_loc().location_string(shared_state.symtab.files()),
                    }));
                    drop(state);
                    if samples.checker.is_some() || samples.resident.is_some() || samples.path_cache.write.is_some() {
                        let sample_path = super::samples::path(
                            target,
                            &entry_regs[&root_widths[frame.encoding_root()]],
                            frame,
                            entry_event_counts[frame.encoding_root()],
                            shared_state,
                            &fun_args[0],
                            &root_encodings[frame.encoding_root()],
                            &Val::Unit,
                            &mut solver,
                        );
                        let point = checkpoint(&mut solver);
                        // 驻留记录只持有共享检查点和重放所需的路径数据。
                        drop(solver);
                        let resident = super::resident::ResidentPath {
                            coverage: super::resident::ClauseCoverage {
                                entry_events: entry_event_counts[frame.encoding_root()],
                                ..Default::default()
                            },
                            clause_id: instruction_name.into(),
                            checkpoint: point,
                            path: sample_path,
                            records: frame.region_merge_records().clone(),
                            signature: frame.path_signature(),
                            pure_definitions: frame.pure_definitions().to_vec(),
                        };
                        if let Some(checker) = &samples.checker {
                            let config = Config::for_sample(true);
                            let context = Context::new(config);
                            let mut judge = Solver::from_checkpoint(&context, resident.checkpoint.clone());
                            checker
                                .check_path_with_judge(
                                    &resident.path,
                                    &mut judge,
                                    shared_state,
                                    resident.signature,
                                    &resident.records,
                                    |_, _| panic!("执行错误叶子不得具体化为样本"),
                                )
                                .expect("执行错误叶子检查失败");
                        }
                        if samples.resident.is_some() || samples.path_cache.write.is_some() {
                            isla_lib::executor::stats::memory_stats::retain(
                                &resident.checkpoint,
                                &resident.path,
                                &resident.records,
                                resident.pure_definitions.capacity() * std::mem::size_of::<(u32, u32)>()
                                    + std::mem::size_of_val(&resident)
                                    - std::mem::size_of_val(&resident.checkpoint)
                                    - std::mem::size_of_val(&resident.path),
                            );
                            resident_paths.lock().unwrap().push(resident);
                            shared_state.execution_stats.terminal_path_retained(frame.region_merge_records().len());
                        }
                    }
                    eprintln!("[PATH_CACHE_TERMINAL] paths={} terminal=execution_error certification={certification} source={} error={}",
                        resident_paths.lock().unwrap().len(),error.source_loc().location_string(shared_state.symtab.files()),error);
                    isla_lib::executor::submit_trace_for_local_frame_with_diagnostics(frame, shared_state, Vec::new());
                    return;
                }
            }
            {
                let frame = match &exec_result {
                    Ok((_, frame)) | Err((_, frame)) => frame,
                };
                let mut state = collected.lock().expect("solve collector mutex poisoned");
                state.summary.sampled_paths += usize::from(frame.has_sampled_branch());
                match &exec_result {
                    Ok((Run::Finished(Val::Poison) | Run::Exit | Run::Suspended, _)) => {
                        state.summary.unfinished_paths += 1
                    }
                    Err((ExecError::AssertionFailure(_, _), _)) => state.summary.assertion_filtered_paths += 1,
                    Err((ExecError::MatchFailure(_), _)) => state.summary.errors += 1,
                    _ => (),
                }
            }
            let mut trace_diagnostics = Vec::new();
            let submit_trace =
                |frame: &LocalFrame<'ir, B>, diagnostics: &mut Vec<(isla_lib::timeout::TimeoutDiagnostic, bool)>| {
                    isla_lib::executor::submit_trace_for_local_frame_with_diagnostics(
                        frame,
                        shared_state,
                        std::mem::take(diagnostics),
                    );
                };
            let error_recorder = ErrorRecorder { collected, on_unknown: solver.exploration_on_unknown() };
            if let Err((error, _)) = &exec_result {
                error.assert_normal_execution();
            }
            let should_submit_trace = match &exec_result {
                Ok((Run::Finished(_), _)) => true,
                Ok((run, _)) => should_collect_unfinished_path(run),
                Err((ExecError::AssertionFailure(_, _), _)) => false,
                Err((ExecError::MatchFailure(_), _)) => true,
                Err((error, frame)) => {
                    trace_diagnostics = error_recorder.record_error_diagnostic(error, frame, shared_state);
                    true
                }
            };

            match &mut exec_result {
                Ok((run, frame)) => match run {
                    Run::Finished(value @ Val::Poison) => {
                        let reason = super::poison_diagnostic(frame, shared_state);
                        eprintln!("{} 未完成路径: {}", instruction_name, reason);
                        collected.lock().unwrap().diagnostics.push(serde_json::json!({
                            "status": "incomplete", "reason": format!("{}::{value:?}", stringify!(Val)),
                            "path-signature": frame.path_signature(), "detail": reason,
                        }));
                    }
                    Run::Finished(ret_val) => {
                        let path_budget = timeout.map(|seconds| {
                            (
                                Duration::from_secs(seconds),
                                frame.path_time_snapshot().active_wall,
                                std::time::Instant::now(),
                            )
                        });
                        // 检查原路径约束：必须早于有限域代表值钉选和 encdec/输出过滤。
                        // 样本功能独立于旧 JSON 是否被消费方过滤，每条可行完成路径均参与。
                        let count_enumeration = enumeration.enabled
                            && matches!(enumeration.mode, MergeEnumerationMode::Count | MergeEnumerationMode::Predict);
                        let idle_preference = |solver: &Solver<B>| {
                            super::target::idle_register_preference(
                                target.symbolic_csrs(),
                                &shared_state.symtab,
                                solver,
                                |name| target.pre_state().get_from_str(name, &shared_state.symtab),
                            )
                        };
                        let sample_enumeration = if count_enumeration && !samples.enabled() {
                            // 计数必须早于代表值钉选与输出过滤，和完整样本使用同一原路径条件。
                            let Some(enumeration) = error_recorder.terminal_work_or_stop(
                                frame.enumerate_merges(&mut solver, &task_state, shared_state, ret_val),
                                "完成路径的合并计数失败",
                            ) else {
                                return;
                            };
                            enumeration
                        } else if samples.enabled() {
                            if !solver.has_stashed_model() {
                                if program_control::stopping() {
                                    collected.lock().unwrap().summary.record_program_stop(1);
                                    return;
                                }
                                if let Some(result) = solver.check_candidate_sat(SourceLoc::unknown()) {
                                    if !error_recorder.terminal_path_is_sat(result, frame, shared_state) {
                                        return;
                                    }
                                }
                            }
                            let copy_profile = isla_lib::config::RegionOptions::current().probe_round_cost;
                            let path_cpu = copy_profile.then(isla_lib::timing::thread_cpu_time);
                            let sample_path = super::samples::path(
                                target,
                                &entry_regs[&root_widths[frame.encoding_root()]],
                                frame,
                                entry_event_counts[frame.encoding_root()],
                                shared_state,
                                &fun_args[0],
                                &root_encodings[frame.encoding_root()],
                                ret_val,
                                &mut solver,
                            );
                            // 前态投影中的可选证明可能因程序限时中断。发布缓存前先拦下该路径。
                            if program_control::stopping() {
                                collected.lock().unwrap().summary.record_program_stop(1);
                                return;
                            }
                            collected.lock().unwrap().summary.model_exception_paths += usize::from(sail_exception);
                            if samples.resident.is_some()
                                || samples.fuzz.is_some()
                                || samples.path_cache.write.is_some()
                            {
                                let path_cpu_seconds = path_cpu.map(|start| {
                                    isla_lib::timing::thread_cpu_time().saturating_sub(start).as_secs_f64()
                                });
                                let records_cpu = copy_profile.then(isla_lib::timing::thread_cpu_time);
                                let records = frame.region_merge_records().clone();
                                if let Some(start) = records_cpu {
                                    eprintln!(
                                        "[PATH_STATE_COPY_COST] {}",
                                        serde_json::json!({
                                            "signature":frame.path_signature(), "records":records.len(),
                                            "record_bytes":records.len() * std::mem::size_of::<isla_lib::executor::RegionMergeRecord<B>>(),
                                            "copied_record_bytes":0,
                                            "handle_bytes":std::mem::size_of_val(&records),
                                            "records_cpu_seconds":isla_lib::timing::thread_cpu_time().saturating_sub(start).as_secs_f64(),
                                            "sample_path_cpu_seconds":path_cpu_seconds
                                        })
                                    );
                                }
                                let resident = super::resident::ResidentPath {
                                    coverage: super::resident::ClauseCoverage {
                                        entry_events: entry_event_counts[frame.encoding_root()],
                                        ..Default::default()
                                    },
                                    clause_id: instruction_name.into(),
                                    checkpoint: checkpoint(&mut solver),
                                    path: sample_path.clone(),
                                    records,
                                    signature: frame.path_signature(),
                                    pure_definitions: frame.pure_definitions().to_vec(),
                                };
                                isla_lib::executor::stats::memory_stats::retain(
                                    &resident.checkpoint,
                                    &resident.path,
                                    &resident.records,
                                    resident.pure_definitions.capacity() * std::mem::size_of::<(u32, u32)>()
                                        + std::mem::size_of_val(&resident)
                                        - std::mem::size_of_val(&resident.checkpoint)
                                        - std::mem::size_of_val(&resident.path),
                                );
                                resident_paths.lock().unwrap().push(resident);
                                shared_state.execution_stats.terminal_path_retained(frame.region_merge_records().len());
                            }
                            if samples.path_cache.dag_only {
                                // 不生成代表值，也不枚举守卫组合；恢复入口保留原公式及全部守卫。
                                // 普通终态在上方检查SAT；无SMT候选明确未认证，错误仍计入摘要。
                                eprintln!(
                                    "[PATH_CACHE_TERMINAL] paths={} terminal={} certification={} merged_records={} fork_count={} region_fallbacks={}",
                                    resident_paths.lock().unwrap().len(),
                                    if sail_exception { "sail_exception" } else { "normal" },
                                    if solver.no_smt() { "uncertified" } else { "checked" },
                                    frame.region_merge_records().len(), frame.forks(), frame.region_fallbacks()
                                );
                                if let Some((started, smt_before)) = path_profile {
                                    eprintln!(
                                        "[PATH_COLLECTOR_COST] {}",
                                        serde_json::json!({
                                            "signature":frame.path_signature(),
                                            "seconds":started.elapsed().as_secs_f64(),
                                            "smt_seconds":isla_lib::smt::path_smt_stats().wall.saturating_sub(smt_before).as_secs_f64(),
                                        })
                                    );
                                }
                                submit_trace(frame, &mut trace_diagnostics);
                                return;
                            }
                            if let Some(checker) = &samples.checker {
                                if error_recorder
                                    .terminal_work_or_stop(
                                        checker.check_path_with_installation(
                                            &sample_path,
                                            &mut solver,
                                            shared_state,
                                            frame.path_signature(),
                                            frame.region_merge_records(),
                                            |sample, model| {
                                                sample.isa_state =
                                                    super::samples::isa_state(target, sample, model, shared_state)?;
                                                Ok(())
                                            },
                                            |input, judged| {
                                                if let Some(isa) = target.sample_isa() {
                                                    isa.restore_replay_inputs(input, judged)
                                                }
                                            },
                                        ),
                                        "样本成员检查失败",
                                    )
                                    .is_none()
                                {
                                    return;
                                }
                            }
                            let replay = if samples.writer.is_some() {
                                let Some(Some(plan)) = error_recorder.terminal_work_or_stop(
                                    super::samples::bind_export(&sample_path, target, shared_state, &mut solver),
                                    "绑定具体入口失败",
                                ) else {
                                    submit_trace(frame, &mut trace_diagnostics);
                                    return;
                                };
                                plan
                            } else {
                                Default::default()
                            };
                            let output_path =
                                samples.writer.as_ref().map(|writer| writer.start_path(frame.path_signature()));
                            let mode = if execution_options.path_merge.path_merging
                                || !frame.region_merge_records().is_empty()
                            {
                                "merge"
                            } else {
                                "fork"
                            };
                            let grouped = samples.writer.as_ref().is_some_and(|writer| writer.grouped());
                            let complete_class = |class_id, metadata: &serde_json::Value| {
                                samples.writer.as_ref().unwrap().finish_class(
                                    output_path.unwrap(),
                                    Some(class_id),
                                    metadata,
                                );
                                Ok(())
                            };
                            let merge_enumeration = if bound_enabled {
                                None
                            } else {
                                let preference =
                                    super::samples::idle_preference(&sample_path, target, shared_state, &solver);
                                let output = frame.merge_enumeration().enumerate_merges_with_preference(
                                    &mut solver,
                                    &task_state,
                                    shared_state,
                                    ret_val,
                                    &|class_id, solution, slices, truncated, model| {
                                        if let Some(writer) = &samples.writer {
                                            if let Some(reason) = writer.stop_reason() {
                                                return Err(ExecError::SampleOutputStopped(reason));
                                            }
                                            let mut sample = sample_path.materialize(
                                                model,
                                                shared_state,
                                                mode,
                                                frame.path_signature(),
                                                Some(class_id),
                                            )?;
                                            replay.concretize(&mut sample, model)?;
                                            sample.isa_state =
                                                super::samples::isa_state(target, &sample, model, shared_state)?;
                                            sample.truncated = truncated;
                                            if !writer.append(output_path.unwrap(), solution, slices, sample) {
                                                return Err(ExecError::SampleOutputStopped(
                                                    writer.stop_reason().unwrap(),
                                                ));
                                            }
                                        }
                                        Ok(())
                                    },
                                    if grouped { Some(&complete_class) } else { None },
                                    samples.retain_solutions,
                                    samples.writer.as_ref().and(samples.witness_randomization_seed),
                                    preference.as_ref(),
                                );
                                let Some(enumeration) =
                                    error_recorder.terminal_work_or_stop(output, "完成路径的合并枚举失败")
                                else {
                                    if let Some(writer) = &samples.writer {
                                        writer.finish_interrupted_path(output_path.unwrap());
                                    }
                                    return;
                                };
                                enumeration
                            };
                            if let Some(writer) = &samples.writer {
                                // 未启动投影枚举时，每条终态路径输出一份原路径模型作为代表。
                                if merge_enumeration.is_none() && writer.stop_reason().is_none() {
                                    let result = super::samples::concretize_path_sample(
                                        &sample_path,
                                        &mut solver,
                                        shared_state,
                                        target,
                                        mode,
                                        frame.path_signature(),
                                        samples.witness_randomization_seed,
                                        &replay,
                                    );
                                    let Some(sample) = error_recorder.terminal_work_or_stop(result, "样本具体化失败")
                                    else {
                                        writer.finish_interrupted_path(output_path.unwrap());
                                        return;
                                    };
                                    let Some(sample) = sample else {
                                        writer.finish_path(output_path.unwrap(), false);
                                        submit_trace(frame, &mut trace_diagnostics);
                                        return;
                                    };
                                    let accepted = writer.append(output_path.unwrap(), 0, &[], sample);
                                    if grouped && accepted {
                                        writer.finish_class(
                                            output_path.unwrap(),
                                            None,
                                            &serde_json::json!({
                                "solution_count":1,"guard_assignment":{},"tested_slices":[],"truncated":false}),
                                        );
                                    }
                                }
                            }
                            if let Some(writer) = &samples.writer {
                                writer.finish_path(
                                    output_path.unwrap(),
                                    merge_enumeration
                                        .as_ref()
                                        .is_some_and(|value| value["path_truncated"].as_bool().unwrap()),
                                );
                            }
                            merge_enumeration
                        } else if !bound_enabled {
                            let idle = idle_preference(&solver);
                            let Some(enumeration) = error_recorder.terminal_work_or_stop(
                                frame.merge_enumeration().enumerate_merges_with_preference(
                                    &mut solver,
                                    &task_state,
                                    shared_state,
                                    ret_val,
                                    &|_, _, _, _, _| Ok(()),
                                    None,
                                    true,
                                    None,
                                    idle.as_ref(),
                                ),
                                "完成路径的合并枚举失败",
                            ) else {
                                return;
                            };
                            enumeration
                        } else {
                            None
                        };
                        if sail_exception {
                            // 异常只走带类型的样本／缓存通道，不生成正常指令的旧 JSON 后态。
                            submit_trace(frame, &mut trace_diagnostics);
                            return;
                        }
                        let ret_val_str = ret_val.to_str(shared_state).to_string();
                        let illegal_instruction = target.is_illegal_instruction(ret_val, &shared_state.symtab);
                        log!(
                            log::PATH_RESULT,
                            &format!(
                                "1. tid:{} 执行好一条路径，fork={}，ret_val={}",
                                thread,
                                frame.forks(),
                                ret_val_str
                            )
                        );
                        match solver.check_sat(SourceLoc::unknown()) {
                            isla_lib::smt::SmtResult::Sat => (),
                            isla_lib::smt::SmtResult::Unsat => {
                                target.dump_unsat_path(&mut solver, instruction_name, thread);
                                return;
                            }
                            other => {
                                let error = match other {
                                    isla_lib::smt::SmtResult::Unproven(error) => ExecError::Unproven(error),
                                    isla_lib::smt::SmtResult::Error(error) => ExecError::Smt(error),
                                    _ => unreachable!(),
                                };
                                trace_diagnostics = error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                submit_trace(frame, &mut trace_diagnostics);
                                return;
                            }
                        }
                        let width = root_widths[frame.encoding_root()];
                        let initial = &entry_regs[&width];
                        let codecs = std::slice::from_ref(codecs.iter().find(|codec| codec.width == width).unwrap());
                        let terminal = checkpoint(&mut solver);
                        let encodings =
                            match encoding_paths(codecs, &fun_args[0], shared_state, lets, &terminal, |_| {
                                (initial, &terminal)
                            }) {
                                Ok(paths) => paths,
                                Err(error) => {
                                    trace_diagnostics =
                                        error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                    log!(
                                        log::PATH_RESULT,
                                        &format!("clause{} 符号编码失败: {}", instruction_name, error)
                                    );
                                    submit_trace(frame, &mut trace_diagnostics);
                                    return;
                                }
                            };
                        if encodings.is_empty() && !illegal_instruction {
                            let error = ExecError::Unreachable("当前执行路径不存在合法机器编码".to_string());
                            trace_diagnostics = error_recorder.record_error_diagnostic(&error, frame, shared_state);
                            log!(log::PATH_RESULT, &format!("clause{} {}", instruction_name, error));
                            submit_trace(frame, &mut trace_diagnostics);
                            return;
                        }
                        // 旧 gen 为每个可编码分支具体化一个代表，完整投影见证在上方按原路径枚举。
                        for encoding in encodings {
                            let symbolic_encoding = encoding.value;
                            let encoding_checkpoint = encoding.checkpoint;
                            // 复用当前执行的AST管理器，避免每个终态再次复制完整数学表达式。
                            // 新Solver仍独立保存全部编码／执行约束，不沿用其他分支的断言。
                            let mut solver = Solver::from_checkpoint(solver.context(), encoding_checkpoint);
                            let preference =
                                target.witness_preference(instruction_name, &shared_state.symtab).and_then(|p| {
                                    if let Some(preferred) = p {
                                        match solver.check_sat_with(&preferred, SourceLoc::unknown()) {
                                            isla_lib::smt::SmtResult::Sat => solver.assert(preferred),
                                            isla_lib::smt::SmtResult::Unsat | isla_lib::smt::SmtResult::Unproven(_) => {
                                                ()
                                            }
                                            isla_lib::smt::SmtResult::Error(error) => {
                                                return Err(ExecError::Smt(error))
                                            }
                                        }
                                    }
                                    Ok(())
                                });
                            if let Err(error) = preference {
                                trace_diagnostics = error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                submit_trace(frame, &mut trace_diagnostics);
                                return;
                            }
                            let concrete_ret_val_str;
                            let mut requested_instruction = String::new();
                            let mut isa_state_complete = BTreeMap::new();
                            let mut isa_state_post = BTreeMap::new();
                            let mut test_ins = String::new();
                            let mut test_ins_encdec = String::new();
                            let mut isa_state: BTreeMap<String, String> = BTreeMap::new();
                            if illegal_instruction {
                                // 未被这条非法路径约束的有限域字段（典型是提前返回 Illegal 的路径上的
                                // funct6）先按路径签名挑一个代表值钉住，否则所有这类用例都会被标注
                                // 成同一条子指令，寄存器号等位向量字段也会反复取 Z3 默认值。
                                match diversify_unconstrained_finite_domains(
                                    &fun_args,
                                    frame.path_signature(),
                                    shared_state,
                                    &mut solver,
                                ) {
                                    Ok(()) => (),
                                    Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => {
                                        collected.lock().unwrap().summary.record_program_stop(1);
                                        return;
                                    }
                                    Err(error @ (ExecError::Timeout | ExecError::Smt(_))) => {
                                        trace_diagnostics =
                                            error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                        log!(
                                            log::SYM_EXEC,
                                            &format!("finite-domain diversification failed: {}", error)
                                        );
                                        submit_trace(frame, &mut trace_diagnostics);
                                        return;
                                    }
                                    Err(error) => {
                                        panic!("finite-domain diversification invariant violated: {}", error)
                                    }
                                }
                            }
                            let idle = idle_preference(&solver);
                            match error_recorder.check_terminal_model(
                                &mut solver,
                                idle,
                                path_budget,
                                model_timeout,
                                execution_options.limits.on_path_timeout,
                                frame,
                                shared_state,
                            ) {
                                Ok(true) => (),
                                Ok(false) => {
                                    target.dump_unsat_path(&mut solver, instruction_name, thread);
                                    return;
                                }
                                Err(error) => {
                                    trace_diagnostics =
                                        error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                    log!(log::SYM_EXEC, &format!("终值查询失败：{error}"));
                                    submit_trace(frame, &mut trace_diagnostics);
                                    return;
                                }
                            }
                            let witness_randomization = samples.witness_randomization_seed.map(|seed| {
                                let mut symbols = Default::default();
                                for (_, value) in target.pre_state().iter() {
                                    value.collect_symbolic_variables(&mut symbols);
                                }
                                let symbols: Vec<_> = symbols.into_iter().collect();
                                solver.randomize_witness(&symbols, seed, frame.path_signature())
                            });
                            let mut trace_events: Vec<_> = solver
                                .trace()
                                .events_with_guards_rev()
                                .filter(|(event, _)| event.is_memory_read_or_write())
                                .map(|(event, guard)| (event.clone(), guard.cloned()))
                                .collect();
                            trace_events.reverse();
                            let (memory_events, pre_memory, post_memory);
                            {
                                {
                                    // 代表的前态、后态和返回值均从同一个最终求解模型具体化。
                                    let mut model = solver.take_stashed_model().expect("SAT 路径必须持有最终求解模型");
                                    // pre-state 取值：通过 target 和 setup 阶段生成的 PreStateCtx 查询具体解。
                                    match target.solve_pre_state(&mut model, shared_state) {
                                        Ok(state) => isa_state.extend(state),
                                        Err(error) => {
                                            trace_diagnostics =
                                                error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                            log!(
                                                log::PATH_RESULT,
                                                &format!(
                                                    "警告: clause{} pre-state求解失败 {:?}",
                                                    instruction_name, error
                                                )
                                            );
                                            submit_trace(frame, &mut trace_diagnostics);
                                            return;
                                        }
                                    }
                                    model.set_complete_model(true);
                                    log!(log::PATH_RESULT, &format!("2. === ISA State (Thread {}) ===", thread));
                                    // dlog!("fun_args={:#?}", model.get_val(&fun_args[0]));
                                    match model.get_val(&fun_args[0]) {
                                        Ok(arg_val) => {
                                            if !fixed_value_is_concrete(&arg_val) {
                                                let error = ExecError::Type(
                                                    "指令字段含未具体化或 Poison 值".to_string(),
                                                    SourceLoc::unknown(),
                                                );
                                                trace_diagnostics =
                                                    error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                                submit_trace(frame, &mut trace_diagnostics);
                                                return;
                                            }
                                            requested_instruction =
                                                AssemGenJsonItem::instruction_text(&arg_val, shared_state);
                                            let mut concrete_regs = initial.clone();
                                            for (name, value) in target.pre_state().iter() {
                                                let concrete = match model.get_val(value) {
                                                    Ok(value) => value,
                                                    Err(error) => {
                                                        trace_diagnostics = error_recorder.record_error_diagnostic(
                                                            &error,
                                                            frame,
                                                            shared_state,
                                                        );
                                                        submit_trace(frame, &mut trace_diagnostics);
                                                        return;
                                                    }
                                                };
                                                concrete_regs.assign(*name, concrete, shared_state);
                                            }
                                            let asm_opt = match try_get_assembly_name(
                                                target,
                                                arg_val.clone(),
                                                shared_state,
                                                &concrete_regs,
                                                lets,
                                            ) {
                                                Ok(assembly) => assembly,
                                                Err(error) => {
                                                    trace_diagnostics = error_recorder.record_error_diagnostic(
                                                        &error,
                                                        frame,
                                                        shared_state,
                                                    );
                                                    log!(
                                                        log::PATH_RESULT,
                                                        &format!(
                                                            "警告: clause{} 汇编名称求解失败 {:?}",
                                                            instruction_name, error
                                                        )
                                                    );
                                                    submit_trace(frame, &mut trace_diagnostics);
                                                    return;
                                                }
                                            };
                                            log!(log::PATH_RESULT, &format!("当前汇编：{:?}", asm_opt));
                                            match asm_opt {
                                                Some(asm) => test_ins = asm,
                                                None => continue,
                                            }
                                            let asm_encdec_opt = match try_encode_instruction(
                                                codecs,
                                                arg_val.clone(),
                                                shared_state,
                                                &concrete_regs,
                                                lets,
                                            ) {
                                                Ok(encoded) => {
                                                    // mapping 成功后，分别处理无编码和编码格式化失败。
                                                    match encoded {
                                                        Some(val) => {
                                                            if !target.allow_reserved_encodings() {
                                                                let expected_ctor = match &arg_val {
                                                                    Val::Ctor(ctor, _) => *ctor,
                                                                    other => {
                                                                        panic!("指令参数应是构造子值，实际 {:?}", other)
                                                                    }
                                                                };
                                                                match encdec_guard_roundtrip_ok(
                                                                    codecs,
                                                                    expected_ctor,
                                                                    &val,
                                                                    shared_state,
                                                                    &concrete_regs,
                                                                    lets,
                                                                    execution_options,
                                                                ) {
                                                                    Ok(true) => (),
                                                                    Ok(false) => {
                                                                        collected
                                                                            .lock()
                                                                            .expect("solve collector mutex poisoned")
                                                                            .record_encdec_guard_reject();
                                                                        continue;
                                                                    }
                                                                    Err(error) => {
                                                                        trace_diagnostics = error_recorder
                                                                            .record_error_diagnostic(
                                                                                &error,
                                                                                frame,
                                                                                shared_state,
                                                                            );
                                                                        submit_trace(frame, &mut trace_diagnostics);
                                                                        return;
                                                                    }
                                                                }
                                                            }
                                                            match FmtVal::from_val(&val, &mut model) {
                                                                Ok(fmt_val) => Some(fmt_val.to_str(shared_state)),
                                                                Err(err) => {
                                                                    trace_diagnostics = error_recorder
                                                                        .record_error_diagnostic(
                                                                            &err,
                                                                            frame,
                                                                            shared_state,
                                                                        );
                                                                    log!(
                                                                        log::PATH_RESULT,
                                                                        &format!(
                                                                            "警告: {}汇编编码不可格式化 {:?}",
                                                                            instruction_name, err
                                                                        )
                                                                    );
                                                                    None
                                                                }
                                                            }
                                                        }
                                                        None => None,
                                                    }
                                                }
                                                Err(error) => {
                                                    trace_diagnostics = error_recorder.record_error_diagnostic(
                                                        &error,
                                                        frame,
                                                        shared_state,
                                                    );
                                                    log!(
                                                        log::PATH_RESULT,
                                                        &format!(
                                                            "警告: clause{} 汇编编码求解失败 {:?}",
                                                            instruction_name, error
                                                        )
                                                    );
                                                    submit_trace(frame, &mut trace_diagnostics);
                                                    return;
                                                }
                                            };
                                            let expected_encoding =
                                                match FmtVal::from_val(&symbolic_encoding, &mut model) {
                                                    Ok(value) => value.to_str(shared_state),
                                                    Err(error) => {
                                                        trace_diagnostics = error_recorder.record_error_diagnostic(
                                                            &error,
                                                            frame,
                                                            shared_state,
                                                        );
                                                        submit_trace(frame, &mut trace_diagnostics);
                                                        return;
                                                    }
                                                };
                                            if asm_encdec_opt.as_deref() != Some(expected_encoding.as_str()) {
                                                panic!("符号编码与同一模型的具体前态编码不一致");
                                            }
                                            log!(log::PATH_RESULT, &format!("当前汇编encdec：{:?}", asm_encdec_opt));
                                            match asm_encdec_opt {
                                                Some(encdec) => test_ins_encdec = encdec,
                                                None => {
                                                    if illegal_instruction {
                                                        submit_trace(frame, &mut trace_diagnostics);
                                                    } else {
                                                        let error = ExecError::Unreachable(
                                                            "成功执行路径没有合法机器编码".to_string(),
                                                        );
                                                        trace_diagnostics = error_recorder.record_error_diagnostic(
                                                            &error,
                                                            frame,
                                                            shared_state,
                                                        );
                                                        submit_trace(frame, &mut trace_diagnostics);
                                                    }
                                                    return;
                                                }
                                            }
                                        }
                                        Err(e) => {
                                            trace_diagnostics =
                                                error_recorder.record_error_diagnostic(&e, frame, shared_state);
                                            log!(
                                                log::PATH_RESULT,
                                                &format!("警告: clause{} model.get_val失败 {:?}", instruction_name, e)
                                            );
                                            submit_trace(frame, &mut trace_diagnostics);
                                            return;
                                        }
                                    }

                                    log!(
                                        log::PATH_RESULT,
                                        &format!("isa_state={}", serde_json::to_string_pretty(&isa_state).unwrap())
                                    );
                                    // 遍历lets中的特殊变量（如current_privilege等）
                                    /* for (let_name, let_val) in frame.lets().iter() {
                                        let let_name_str = shared_state.symtab.to_str(*let_name);
                                        // 过滤掉一些内部变量
                                        if !let_name_str.starts_with("__") && let_name_str != "NULL" {
                                            match let_val {
                                                UVal::Init(Val::Symbolic(sym)) => match model.get_var(*sym) {
                                                    Ok(isla_lib::smt::ModelVal::Exp(isla_lib::smt::smtlib::Exp::Bits64(bv))) => {
                                                        println!("  let {} = 0x{:x}", let_name_str, bv.lower_u64());
                                                    }
                                                    Ok(isla_lib::smt::ModelVal::Exp(isla_lib::smt::smtlib::Exp::Bits(bv))) => {
                                                        let hex_str: String = bv
                                                            .chunks(4)
                                                            .rev()
                                                            .map(|chunk: &[bool]| {
                                                                let mut n = 0u8;
                                                                for (i, bit) in chunk.iter().enumerate() {
                                                                    if *bit {
                                                                        n |= 1 << i;
                                                                    }
                                                                }
                                                                format!("{:x}", n)
                                                            })
                                                            .collect();
                                                        println!("  let {} = 0b{}", let_name_str, hex_str);
                                                    }
                                                    Ok(isla_lib::smt::ModelVal::Exp(isla_lib::smt::smtlib::Exp::Bool(b))) => {
                                                        println!("  let {} = {}", let_name_str, b);
                                                    }
                                                    Ok(isla_lib::smt::ModelVal::Exp(isla_lib::smt::smtlib::Exp::Enum(
                                                        member,
                                                    ))) => {
                                                        let name = member.to_name(shared_state);
                                                        println!(
                                                            "  let {} = {}",
                                                            let_name_str,
                                                            shared_state.symtab.to_str(name)
                                                        );
                                                    }
                                                    _ => {}
                                                },
                                                UVal::Init(Val::Bits(bv)) => {
                                                    println!("  let {} = 0x{:x}", let_name_str, bv.lower_u64());
                                                }
                                                UVal::Init(Val::Bool(b)) => {
                                                    println!("  let {} = {}", let_name_str, b);
                                                }
                                                _ => {}
                                            }
                                        }
                                    } */

                                    // events
                                    /* let mut events_vec = solver.trace().to_vec();
                                    let events: Vec<Event<B>> = events_vec.drain(..).cloned().collect();
                                    for event in events {
                                        match event {
                                            Event::Fork(fork_id, sym, branch_number, _) => {
                                                println!(
                                                    " [event] Fork({}, {:?}, {}, _ )",
                                                    fork_id,
                                                    model.get_var(sym).unwrap(),
                                                    branch_number
                                                )
                                            }
                                            _ => println!(" [event] {:?}", event),
                                        }
                                    } */
                                    isa_state_complete = match target.solve_pre_state_complete(&mut model, shared_state)
                                    {
                                        Ok(value) => value,
                                        Err(error) => {
                                            trace_diagnostics =
                                                error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                            submit_trace(frame, &mut trace_diagnostics);
                                            return;
                                        }
                                    };
                                    isa_state_post =
                                        match target.solve_post_state(frame.regs(), &mut model, shared_state) {
                                            Ok(value) => value,
                                            Err(error) => {
                                                trace_diagnostics =
                                                    error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                                submit_trace(frame, &mut trace_diagnostics);
                                                return;
                                            }
                                        };
                                    concrete_ret_val_str = match model.get_val(ret_val) {
                                        Ok(value) if fixed_value_is_concrete(&value) => value.to_str(shared_state),
                                        Ok(value) => {
                                            let error = ExecError::Type(
                                                format!("返回值含未具体化或 Poison 分量: {:?}", value),
                                                SourceLoc::unknown(),
                                            );
                                            trace_diagnostics =
                                                error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                            submit_trace(frame, &mut trace_diagnostics);
                                            return;
                                        }
                                        Err(error) => {
                                            trace_diagnostics =
                                                error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                            submit_trace(frame, &mut trace_diagnostics);
                                            return;
                                        }
                                    };
                                    let witness =
                                        materialize_memory_witness(target, &trace_events, &mut model, shared_state);
                                    (memory_events, pre_memory, post_memory) = match witness {
                                        Ok(witness) => witness,
                                        Err(error) => {
                                            trace_diagnostics =
                                                error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                            submit_trace(frame, &mut trace_diagnostics);
                                            return;
                                        }
                                    };
                                    #[cfg(feature = "tracetool")]
                                    if shared_state.trace.ftrace_enabled() {
                                        if let Err(error) = frame.concretize_function_trace(&mut model) {
                                            trace_diagnostics =
                                                error_recorder.record_error_diagnostic(&error, frame, shared_state);
                                            submit_trace(frame, &mut trace_diagnostics);
                                            return;
                                        }
                                    }
                                    log!(log::PATH_RESULT, "3. ==============================");
                                }
                            }
                            let mut single_instruction_json = AssemGenJsonItem::new(
                                target,
                                test_ins,
                                test_ins_encdec,
                                isa_state,
                                concrete_ret_val_str,
                                frame.path_signature(),
                                requested_instruction,
                                isa_state_complete,
                                isa_state_post,
                                memory_events,
                                pre_memory,
                                post_memory,
                            )
                            .with_hint_label(hint_label)
                            .with_slice_label(slice_label);
                            single_instruction_json.merge_enumeration = sample_enumeration.clone();
                            single_instruction_json.witness_randomization = witness_randomization;
                            collected.lock().expect("solve collector mutex poisoned").cases.push(CollectedCase {
                                path_signature: frame.path_signature(),
                                item: single_instruction_json,
                                materialization_timed_out: false,
                            });
                        }
                    }
                    Run::Exit => {
                        log!(log::PATH_RESULT, &format!("tid:{} 执行好一条路径(Exit)，fork={}", thread, frame.forks()))
                    }
                    Run::Dead => {}

                    Run::Suspended => {
                        log!(
                            log::PATH_RESULT,
                            &format!("tid:{} 执行好一条路径(Suspended)，fork={}", thread, frame.forks())
                        )
                    }
                },
                Err((error, frame)) => {
                    match error {
                        ExecError::MatchFailure(_) => {
                            // 静默处理
                        }
                        ExecError::AssertionFailure(_, _) => {
                            // assert 失败表示当前路径不满足模型前置条件，丢弃该路径。
                        }
                        _ => {
                            log!(
                                log::SYM_EXEC,
                                &format!(
                                    "执行错误: {}({:?})[{}]",
                                    error,
                                    error,
                                    error.source_loc().location_string(shared_state.symtab.files())
                                )
                            );
                            log!(
                                log::SYM_EXEC,
                                &format!("调用栈: {}", backtrace_string(frame.backtrace(), &shared_state.symtab))
                            );
                        }
                    }
                }
            }
            if should_submit_trace {
                let frame = match &exec_result {
                    Ok((_, frame)) | Err((_, frame)) => frame,
                };
                submit_trace(frame, &mut trace_diagnostics);
            }
        };

    let collector: &ScopedCollector<'ir, '_, B, Mutex<SolveCollectorState>> =
        &|thread, task_id, mut outcome, shared_state, mut solver, collected| {
            let siblings = match &mut outcome {
                Ok((Run::Finished(_) | Run::Exit, frame)) => frame.restore_entries(&mut solver),
                Err((error, frame))
                    if frame.arm_error().is_some()
                        || matches!(
                            error,
                            ExecError::Type(..)
                                | ExecError::VariableNotFound(..)
                                | ExecError::Unimplemented
                                | ExecError::AssertionFailure(..)
                                | ExecError::ReachableExecutionError { .. }
                                | ExecError::NoFunction(..)
                                | ExecError::Overflow
                                | ExecError::NoSymbolicType
                                | ExecError::Unreachable(_)
                                | ExecError::Unmapped
                                | ExecError::BadRead(_)
                                | ExecError::BadWrite(_)
                                | ExecError::NoElfEntry
                                | ExecError::OutOfBounds(_)
                                | ExecError::MatchFailure(_)
                                | ExecError::InconsistentRegisterReset
                                | ExecError::BadInterrupt(_)
                        ) =>
                {
                    frame.restore_entries(&mut solver)
                }
                _ => None,
            };
            if let Some(siblings) = siblings {
                for (frame, checkpoint) in siblings {
                    let sibling = match &outcome {
                        Ok((run, _)) => Ok((run.clone(), frame)),
                        Err((error, _)) => Err((error.clone(), frame)),
                    };
                    let solver = Solver::from_checkpoint(solver.context(), checkpoint);
                    collect_path(thread, task_id, sibling, shared_state, solver, collected);
                }
            }
            collect_path(thread, task_id, outcome, shared_state, solver, collected);
        };

    let (args, ret_ty, instrs) = shared_state.functions.get(&function).unwrap();
    let mut initial_frame = LocalFrame::new(function, args, ret_ty, Some(&fun_args), instrs);
    initial_frame.add_lets(lets);
    if let Some(memory) = initial_memory {
        initial_frame.set_memory(memory);
    }
    let exploration_started = std::time::Instant::now();
    let mut tasks: Vec<_> = entries
        .into_iter()
        .map(|entry| {
            let id = TaskId::fresh();
            let mut frame = initial_frame.clone();
            *frame.regs_mut() = entry_regs[&entry.width].clone();
            entry.with_frame(frame, encoding_roots).task_with_checkpoint(id, &task_state, entry.checkpoint)
        })
        .collect();
    while !tasks.is_empty() {
        isla_lib::executor::start_multi(num_threads, timeout, tasks, shared_state, result.clone(), collector);
        let next = std::mem::take(&mut *continuations.lock().expect("续执行队列锁已损坏"));
        tasks = next
            .into_iter()
            .map(|(task_id, frame, checkpoint)| frame.task_with_checkpoint(task_id, &task_state, checkpoint))
            .collect();
    }
    isla_lib::executor::stats::memory_stats::print();
    let exploration_seconds = exploration_started.elapsed().as_secs_f64();
    cache.stages.record(
        "exploration",
        exploration_seconds,
        serde_json::json!({"paths":resident_paths.lock().unwrap().len()}),
    );
    // collector 的引用不再使用后释放，随后才能取得 result 的唯一所有权。

    // 提取字符串结果
    let result_mutex = match Arc::try_unwrap(result) {
        Ok(result_mutex) => result_mutex,
        Err(_) => panic!("{} 执行结束后 result 收集器仍有共享引用", instruction_name),
    };
    let mut state = result_mutex.into_inner().expect("solve collector mutex poisoned");
    if let Some(reason) = isla_lib::executor::program_control::reason() {
        state.summary.record_program_stop(task_state.stopped_paths());
        state.summary.stop_reason = Some(reason.into());
        eprintln!(
            "[PROGRAM_STOP] clause={instruction_name} reason={reason} unfinished_paths={}",
            state.summary.unfinished_paths
        );
    }
    let quota = state.case_quota;
    if state.model_query_timeouts > 0 {
        log!(
            log::SYM_EXEC,
            &format!(
                "{} 有 {} 条完成路径的终值查询超过时间盒，已写入不完整诊断，不进入gen",
                instruction_name, state.model_query_timeouts
            )
        );
    }
    let mut diagnostics: Vec<serde_json::Value> = std::mem::take(&mut state.diagnostics);
    diagnostics.extend(
        state
            .cases
            .iter()
            .filter(|case| case.materialization_timed_out)
            .map(|case| {
                serde_json::json!({"status":"incomplete", "reason":isla_lib::executor::SpeculativeRejectReason::Z3Timeout,
            "path-signature":case.path_signature, "symbolic-return-value":case.item.ret_val})
            })
            .collect::<Vec<_>>(),
    );
    diagnostics.sort_by_cached_key(|diagnostic| serde_json::to_string(diagnostic).unwrap());
    let collected_count = state.cases.iter().filter(|case| !case.materialization_timed_out).count();
    let mut items = finalize_cases(state.cases, &quota);
    // P2 分片预算：case_limit 是每片产出条数硬上限（在确定性归并之后截断，
    // 保证截断结果与配额取样后的排序一致）
    if let Some(limit) = case_limit {
        items.truncate(limit as usize);
    }
    if state.encdec_guard_rejects > 0 {
        log!(
            log::SYM_EXEC,
            &format!(
                "{} encdec 守卫过滤拒绝 {} 条非法编码变体（execute 域越过 encdec 守卫）",
                instruction_name, state.encdec_guard_rejects
            )
        );
    }
    state.summary.omitted_cases = collected_count - items.len();
    state.summary.model_query_timeouts = state.model_query_timeouts;
    state.summary.encoding_filtered_paths = state.encdec_guard_rejects;
    state.summary.solver_path_drops = shared_state.execution_stats.solver_path_drops_since(drop_start);
    let invalid_exploration = state.summary.solver_path_drops.count > 0;
    let start_consumers = !invalid_exploration && isla_lib::executor::program_control::reason().is_none();
    let mut paths = resident_paths.into_inner().unwrap();
    let count = paths.len();
    let position = if independent {
        super::resident::PathPositionSemantics::Independent
    } else if let Some(pc) = original_pc {
        super::resident::PathPositionSemantics::Fixed { pc: pc.lower_u64() }
    } else {
        super::resident::PathPositionSemantics::EntryOnly
    };
    // 即使没有保留任何终态，子句的探索范围也独立存在。
    let coverage = super::resident::ClauseCoverage {
        position,
        complete: matches!(state.summary.status(), "finished" | "not-applicable")
            && state.summary.assertion_filtered_paths == 0
            && state.summary.execution_timeouts == 0
            && state.summary.smt_timeouts == 0
            && fixed_inputs.instruction.is_none()
            && fixed_inputs.prestate.is_empty()
            && hint_label.is_none()
            && slice_label.is_none()
            && case_limit.is_none()
            && quota.is_none()
            && !execution_options.limits.has_control_flow_budget()
            && start_consumers,
        filtered: !samples.filter_model_exceptions.is_empty() || !execution_options.filter_model_exceptions.is_empty(),
        ..super::resident::ClauseCoverage::complete(count)
    };
    for path in &mut paths {
        path.coverage = super::resident::ClauseCoverage { entry_events: path.coverage.entry_events, ..coverage };
    }
    if let Some(session) = samples.fuzz.as_ref().filter(|_| start_consumers) {
        cache.coverage = Some(coverage);
        if let Some(memory_layout) = session.difftest_memory_layout() {
            super::path_cache::adapt_paths_to_target(&mut paths, shared_state, target, Some(&memory_layout));
        }
        cache.summary = state.summary.clone();
        super::fuzz::run(
            session,
            paths,
            shared_state,
            regs,
            lets,
            target,
            num_threads,
            exploration_seconds,
            cache,
            execution_options,
            samples.witness_randomization_seed,
        )
        .map_err(|error| ExecError::Type(error, SourceLoc::unknown()))?;
    } else if samples.path_cache.write.is_some() {
        paths.sort_by_key(|p| p.signature);
        let mut timing = super::path_cache::Timing::default();
        let facts_started = std::time::Instant::now();
        let facts = if samples.path_cache.dag_only || invalid_exploration || state.summary.stop_reason.is_some() {
            // 三个 false 都只表示没有充分证明，恢复后的完整 judge 仍走原求解。
            // 这避免 DAG 写出之前为可选快档重放每条路径，不改变可接受输入集合。
            paths
                .iter()
                .map(|_| {
                    isla_lib::executor::path_cache::Facts {
                        proof_version: Some(2),
                        guard_unique: false,
                        post_unique: false,
                        simple_pre: false,
                    }
                    .into()
                })
                .collect()
        } else {
            super::path_cache::analyze(&paths, &mut timing)?
        };
        cache.stages.record("fast_facts", facts_started.elapsed().as_secs_f64(), serde_json::json!({"z3_replay_seconds":timing.facts_replay_seconds,"analysis_seconds":timing.facts_seconds}));
        super::path_cache::save(
            &samples.path_cache,
            instruction_name,
            coverage,
            &paths,
            &facts,
            shared_state,
            target,
            current_memory_layout.clone(),
            &state.summary.json(),
            &super::path_cache::current_source(&samples.path_cache),
            &mut timing,
            &cache.stages,
        );
        if let Some(reason) = isla_lib::executor::program_control::reason() {
            state.summary.stop_reason = Some(reason.into());
        }
    } else if let Some(checker) = samples.resident.as_ref().filter(|_| start_consumers && encoding_roots != 0) {
        super::resident::run(
            paths,
            checker,
            shared_state,
            target,
            num_threads,
            exploration_seconds,
            samples.resident_fast,
            samples.resident_batch_size,
        );
    }
    isla_lib::executor::stats::memory_stats::reset_resident();
    Ok(BatchOutcome {
        items,
        summary: state.summary,
        diagnostics,
        error: state.first_error,
        encdec_guard_rejects: state.encdec_guard_rejects,
    })
}

#[cfg(test)]
mod tests {
    use super::super::target::riscv::INSTRUCTION_CODECS;
    use super::*;
    use isla_lib::bitvector::b129::B129;
    use isla_lib::bitvector::b64::B64;
    use isla_lib::config::{LimitBehaviorConfig, RegionForkLimitConfig};
    use isla_lib::executor::{LimitBehavior, SampleBias};
    use isla_lib::smt::smtlib;
    use isla_lib::smt::{ReadOpts, WriteOpts};
    use isla_lib::source_loc::SourceRegionSpec;
    use isla_lib::timeout::{SmtDumpNames, SmtDumpSource, SmtOperation, SmtTimeout, TimeoutSmtDump};
    use std::time::Duration;

    #[test]
    fn cache_fuzz_restore_enumerates_same_classes_and_judges_without_execute_ir() {
        cache_fuzz_restore_fixture(false, false);
    }

    #[test]
    fn sail_exception_corpus_restores_enumerates_and_certifies() {
        cache_fuzz_restore_fixture(true, false);
    }

    #[test]
    fn ladder_store_cache_restores_write_and_certifies_corpus() {
        cache_fuzz_restore_fixture(false, true);
    }

    #[test]
    fn ladder_store_exception_cache_preserves_prior_write_and_certifies_corpus() {
        cache_fuzz_restore_fixture(true, true);
    }

    fn cache_fuzz_restore_fixture(sail_exception: bool, store: bool) {
        use crate::isarch::{
            fuzz, path_cache,
            resident::ResidentPath,
            samples::{SampleOptions, SampleSession},
            target::RV64,
        };
        use isla_lib::config::{SampleOutputConfig, SampleOutputFormat};
        use isla_lib::executor::{
            samples::{SampleChecker, SamplePath},
            RegionMergeRecord,
        };
        use isla_lib::ir::regions::RegionPoint;
        use isla_lib::smt::{
            checkpoint,
            smtlib::{Exp, Ty as SmtTy},
        };
        use std::collections::{BTreeMap, HashSet};
        use std::time::Instant;
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join(format!("output/cache-fuzz-{}-{nonce}-{sail_exception}-{store}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let clause = if store { "STORE" } else { "generic" };
        let shared = SharedState::<B64>::empty(Symtab::new());
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let loc = SourceLoc::unknown();
        let input = solver.declare_const(SmtTy::BitVec(2), loc);
        let start = solver.fresh();
        let derived = solver.declare_const(SmtTy::BitVec(2), loc);
        solver.assert(Exp::Eq(Box::new(Exp::Var(derived)), Box::new(Exp::Var(input))));
        let end = solver.fresh();
        let guard = solver.define_const(
            Exp::Eq(Box::new(Exp::Extract(0, 0, Box::new(Exp::Var(derived)))), Box::new(smtlib::bits64(1, 1))),
            loc,
        );
        let records = vec![RegionMergeRecord {
            record_id: 7,
            parent_record: None,
            arm: "root",
            function: TOP_LEVEL_LET,
            branch_pc: 0,
            join: RegionPoint::FunctionExit,
            condition: guard,
            source_loc: loc,
            depth: 0,
            outcome: isla_lib::executor::RegionRecordOutcome::Merged,
            value_symbols: HashSet::new().into(),
            input_symbols: HashSet::new().into(),
            single_arm_reads: vec![].into(),
            memory_reads: vec![].into(),
        }];
        let ranges = vec![(start.as_u32(), end.as_u32())];
        let memory = if store {
            // 写数据依赖自由输入；异常终态也必须保留抛出前已发生的写入。
            let written = solver.declare_const(SmtTy::Bool, loc);
            solver.assert(Exp::Var(written));
            let data = solver.define_const(Exp::ZeroExtend(6, Box::new(Exp::Var(input))), loc);
            vec![
                isla_lib::smt::Event::ReadMem {
                    value: Val::Bits(B64::new(0, 8)),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x80000000, 64)),
                    bytes: 1,
                    tag_value: None,
                    opts: Default::default(),
                    region: "store-fixture",
                },
                isla_lib::smt::Event::WriteMem {
                    value: written,
                    write_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x80000000, 64)),
                    data: Val::Symbolic(data),
                    bytes: 1,
                    tag_value: None,
                    opts: Default::default(),
                    region: "store-fixture",
                },
            ]
        } else {
            vec![]
        };
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("input".into(), Val::Symbolic(input))]),
            post: BTreeMap::new(),
            result: Val::Symbolic(guard),
            memory,
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        let path = if sail_exception {
            let mut encoded = serde_json::to_value(isla_lib::executor::path_cache::PathData::from(path)).unwrap();
            encoded["terminal"] = serde_json::json!({"SailException":{"throw_location":"fixture.sail:42"}});
            let decoded: isla_lib::executor::path_cache::PathData<B64> = serde_json::from_value(encoded).unwrap();
            decoded.into()
        } else {
            path
        };
        let mut limits = ExecutionOptions::default();
        limits.path_merge.merge_enumeration.enabled = true;
        limits.path_merge.merge_enumeration.class_cap = Some(1);
        limits.path_merge.merge_enumeration.enumeration_threads = 1;
        let state = TaskState::new().with_execution_options(limits.clone());
        let mut frame = LocalFrame::new(TOP_LEVEL_LET, &[], &Ty::Unit, None, &[]);
        frame.restore_merge_history((records.clone().into(), ranges.clone()));
        let expected = Mutex::new(Vec::new());
        let enumeration = frame
            .enumerate_merges_output_with(
                &mut solver,
                &state,
                &shared,
                &path.result,
                &|class, _, _, _, model| {
                    expected.lock().unwrap().push(path.materialize(model, &shared, "merge", 42, Some(class))?);
                    Ok(())
                },
                None,
                false,
                None,
            )
            .unwrap()
            .unwrap();
        if sail_exception {
            let first = serde_json::to_value(&expected.lock().unwrap()[0]).unwrap();
            assert_eq!(
                first["terminal"],
                serde_json::json!({"SailException":{"throw_location":"fixture.sail:42"}}),
                "异常corpus导出不得丢失终态类型"
            );
        }
        assert_eq!(enumeration["counted_classes"], 2);
        assert_eq!(enumeration["tested_slices"][0]["symbol"], format!("v{}", input.as_u32()));
        let mut expected = expected.into_inner().unwrap();
        expected.sort_by_key(|sample| sample.class_id);
        for (id, sample) in expected.iter_mut().enumerate() {
            sample.sample_id = id as u64;
            sample.clause_id = clause.into();
        }
        if store {
            for sample in &expected {
                assert_eq!(sample.pre_memory.len(), 1);
                assert_eq!(sample.pre_memory[0].value, Some(0));
                assert_eq!(sample.post_memory.len(), 1);
                let input = &sample.pre_registers["input"]["bits"].as_str().unwrap();
                assert_eq!(sample.post_memory[0].value, Some(u8::from_str_radix(input, 2).unwrap()));
                let mut wrong = sample.clone();
                wrong.post_memory[0].value = Some(sample.post_memory[0].value.unwrap() ^ 1);
                assert_eq!(path.check(&mut solver, &shared, &wrong).unwrap(), Some(false));
            }
        }
        let mut target = RV64::default();
        let paths = vec![ResidentPath {
            coverage: super::super::resident::ClauseCoverage::complete(1),
            clause_id: clause.into(),
            signature: 42,
            checkpoint: checkpoint(&mut solver),
            path,
            records: records.into(),
            pure_definitions: ranges.clone(),
        }];
        let cache_dir = root.join("cache");
        path_cache::save(
            &path_cache::Options {
                write: Some(cache_dir.clone()),
                format: vec![path_cache::Encoding::Json, path_cache::Encoding::Bin],
                ..Default::default()
            },
            clause,
            super::super::resident::ClauseCoverage::complete(paths.len()),
            &paths,
            &[isla_lib::executor::path_cache::Facts {
                proof_version: Some(2),
                guard_unique: false,
                post_unique: false,
                simple_pre: false,
            }
            .into()],
            &shared,
            &target,
            path_cache::build_manifest_memory_layout(&target, None),
            &SolveSummary { model_exception_paths: usize::from(sail_exception), ..Default::default() }.json(),
            &serde_json::json!({"command":[],"inputs":{},"binary":{"path":"synthetic","sha256":"synthetic"}}),
            &mut path_cache::Timing::default(),
            &path_cache::Stages::new(None, Instant::now()),
        );
        let loaded = path_cache::load::<B64>(
            &cache_dir,
            &path_cache::Options::test_read(path_cache::Encoding::Bin, true),
            &shared,
            clause,
            None,
            &path_cache::Stages::new(None, Instant::now()),
        );
        assert_eq!(loaded.paths[0].pure_definitions, ranges);
        let inputs = root.join("inputs.jsonl");
        std::fs::write(&inputs, "").unwrap();
        let output = root.join("bootstrap");
        let options = SampleOptions {
            path_cache: path_cache::Options {
                read: Some(cache_dir.clone()),
                encoding: Some(path_cache::Encoding::Bin),
                crosscheck: true,
                recompute_facts: true,
                ..Default::default()
            },
            fuzz: Some(fuzz::Options {
                mode: fuzz::Mode::JudgeOnly,
                scenario: "fixture".into(),
                corpus: None,
                inputs: Some(inputs),
                mutations: None,
                output: output.clone(),
                random_seed: 0,
                budget: Some(2),
                fuzz_producers: None,
                fuzz_init_workers: None,
                fuzz_core_budget: None,
                fuzz_core_budget_disabled: false,
                fuzz_control_file: None,
                class_limit: None,
                target_scope: crate::isarch::fuzz::TargetScope::default(),
                control_percent: 0,
                certify_all: true,
                #[cfg(feature = "fuzz-ablation")]
                ablation: Default::default(),
                #[cfg(feature = "fuzz-drvfuzz")]
                drvfuzz_mode: Default::default(),
                #[cfg(feature = "fuzz-divefuzz")]
                divefuzz_mode: Default::default(),
                #[cfg(feature = "fuzz-mab")]
                mab_mode: Default::default(),
                #[cfg(feature = "fuzz-simfuzz")]
                simfuzz_mode: Default::default(),
                path_jump_mode: Default::default(),
                prior_table_mode: Default::default(),
                shadow_prob: None,
                mut_smt_timeout_secs: None,
                feedback: fuzz::FeedbackSelection::All,
                feedback_mode: Default::default(),
                max_rounds: None,
                stop_on_bugs: None,
                stall_samples: None,
                stall_seconds: None,
                time_limit_seconds: None,
                known_bug_policy: fuzz::KnownBugPolicy::Filter,
                dag_cov_enabled: false,
                dag_cov_interval_secs: 120,
                dag_cov_output: None,
                dag_cov_protected_paths: Vec::new(),
                difftest: None,
            }),
            ..Default::default()
        };
        let samples = SampleSession::new(&options, Some(&limits.path_merge.merge_enumeration)).unwrap();
        // SharedState 没有 execute 函数；若误入探索，此处必然失败。
        let result = run_symbolic_execute_with_target(
            &mut target,
            clause,
            &shared,
            &RegisterBindings::new(),
            &Bindings::default(),
            None,
            1,
            None,
            None,
            &limits,
            None,
            &FixedSolveInputs::default(),
            None,
            None,
            None,
            &samples,
        )
        .unwrap();
        assert!(result.items.is_empty());
        let actual = SampleChecker::load(&output.join("initial-corpus.jsonl"), None).unwrap().samples;
        assert_eq!(serde_json::to_value(&actual).unwrap(), serde_json::to_value(&expected).unwrap());
        let certified: serde_json::Value =
            serde_json::from_reader(std::fs::File::open(output.join("reconfirm.json")).unwrap()).unwrap();
        assert_eq!(certified["certified"], true);
        assert_eq!(certified["corpus_entries"], 2);
        // 同一缓存也支持普通 solve-state 导出与完整样本检查。
        let mut target = RV64::default();
        let mut normal_limits = limits.clone();
        let normal = root.join("normal.jsonl");
        normal_limits.path_merge.merge_enumeration.outputs =
            vec![SampleOutputConfig { format: SampleOutputFormat::V1Jsonl, path: normal.clone() }];
        let options = SampleOptions {
            path_cache: options.path_cache.clone(),
            check: Some(output.join("initial-corpus.jsonl")),
            ..Default::default()
        };
        let samples = SampleSession::new(&options, Some(&normal_limits.path_merge.merge_enumeration)).unwrap();
        run_symbolic_execute_with_target(
            &mut target,
            clause,
            &shared,
            &RegisterBindings::new(),
            &Bindings::default(),
            None,
            1,
            None,
            None,
            &normal_limits,
            None,
            &FixedSolveInputs::default(),
            None,
            None,
            None,
            &samples,
        )
        .unwrap();
        samples.finish(&options, true);
        assert!(samples.checker.as_ref().unwrap().report()["inconsistent"].as_array().unwrap().is_empty());
        assert_eq!(
            serde_json::to_value(SampleChecker::load(&normal, None).unwrap().samples).unwrap(),
            serde_json::to_value(&expected).unwrap()
        );
        std::fs::remove_dir_all(root).unwrap();
    }

    fn batch_json(outcome: &BatchOutcome) -> serde_json::Value {
        serde_json::json!({
            "gen": outcome.items,
            "summary": outcome.summary.json(),
            "diagnostics": outcome.diagnostics,
        })
    }

    #[test]
    fn fixed_instruction_bits保留压缩和普通编码宽度() {
        let target = super::super::target::RV64::<B64>::default();
        assert_eq!(
            parse_fixed_instruction_bits("0x6008", &target).unwrap(),
            FixedInstruction { bits: 0x6008, width: 16 }
        );
        assert_eq!(
            parse_fixed_instruction_bits("0x0000b183", &target).unwrap(),
            FixedInstruction { bits: 0x0000b183, width: 32 }
        );
        assert!(parse_fixed_instruction_bits("0x6", &target).is_err());
        assert!(parse_fixed_instruction_bits("0x00006008", &target).is_err());
        assert!(parse_fixed_instruction_bits("6008", &target).is_err());
    }

    /// 译码守卫读寄存器的最小 IR 函数：`return = (mstatus != 0x600)`。
    /// 模拟真实 rv64d IR 中 zencdec_backwards 向量分支经 zcurrentlyEnabled
    /// 读取 zmstatus 的形态（Exp::Id 直接引用寄存器名 + neq primop）。
    /// 返回（shared_state，mstatus 寄存器名），并把函数注册进 shared_state。
    fn decode_probe_shared_state() -> (SharedState<'static, B64>, Name) {
        use isla_lib::ir::Exp as IrExp;
        let mut symtab = Symtab::new();
        let mstatus_text: &'static str = Box::leak(zencode::encode("mstatus").into_boxed_str());
        // 函数名用 IR 原文（z 前缀形式），symtab.lookup 按原文匹配
        let probe_text: &'static str = "zdecode_probe";
        let mstatus_name = symtab.intern(mstatus_text);
        let probe_name = symtab.intern(probe_text);
        let mut shared_state: SharedState<B64> = SharedState::empty(symtab);
        shared_state.registers.insert(mstatus_name, Ty::Bits(64));
        let result_text: &'static str = Box::leak(zencode::encode("zz_result").into_boxed_str());
        let result = shared_state.symtab.intern(result_text);
        let instrs: &'static [Instr<Name, B64>] = Box::leak(
            vec![
                Instr::Decl(result, Ty::Bool, SourceLoc::unknown()),
                Instr::Copy(
                    Loc::Id(result),
                    IrExp::Call(Op::Neq, vec![IrExp::Id(mstatus_name), IrExp::Bits(B64::new(0x600, 64))]),
                    SourceLoc::unknown(),
                ),
                Instr::Copy(Loc::Id(RETURN), IrExp::Id(result), SourceLoc::unknown()),
                Instr::End,
            ]
            .into_boxed_slice(),
        );
        let ret_ty: &'static Ty<Name> = Box::leak(Box::new(Ty::Bool));
        shared_state.functions.insert(probe_name, (Vec::new(), ret_ty, instrs));
        (shared_state, mstatus_name)
    }

    /// concrete_function_result 在独立求解器中执行译码函数。译码守卫的 neq 若
    /// 收到主求解器声明的符号，choice_relation 查询缺失的声明时会 panic。
    /// decode_fixed_instruction 必须传入 decode_register_bindings 生成的具体环境。
    #[test]
    #[should_panic(expected = "常量绑定必须存在")]
    fn concrete_function_result外部solver符号寄存器硬失败() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let (shared_state, mstatus_name) = decode_probe_shared_state();
        let context = Context::new(Config::new());
        let mut main_solver = Solver::<B64>::new(&context);
        // 模拟 setup_pre_state：在主 solver 里符号化 mstatus
        let symbolic_mstatus = symbolic(&Ty::Bits(64), &shared_state, &mut main_solver, SourceLoc::unknown()).unwrap();
        let mut symbolic_regs = RegisterBindings::new();
        symbolic_regs.insert(mstatus_name, false, UVal::Init(symbolic_mstatus));

        // 在 fresh solver（concrete_function_result 内部自建）里执行：符号未声明 → panic
        let outcome =
            concrete_function_result("zdecode_probe", Val::Unit, &shared_state, &symbolic_regs, &Bindings::default());
        panic!("防御性编程：外部 solver 符号应在上游 panic，不应返回 {:?}", outcome);
    }

    /// 具体寄存器环境下译码函数正常返回具体值——decode_register_bindings 的
    /// 语义约束：初始具体值 + --prestate 钉值即可安全跨 solver 复用。
    #[test]
    fn concrete_function_result具体寄存器环境成功() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let (shared_state, mstatus_name) = decode_probe_shared_state();
        let mut regs = RegisterBindings::new();
        regs.insert(mstatus_name, false, UVal::Init(Val::Bits(B64::new(0x600, 64))));
        let outcome =
            concrete_function_result("zdecode_probe", Val::Unit, &shared_state, &regs, &Bindings::default()).unwrap();
        assert_eq!(outcome, Val::Bool(false), "0x600 != 0x600 为假");
    }

    #[test]
    fn concrete_function_result跳过断言判死路径() {
        use isla_lib::ir::Exp;
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let function = symtab.intern("zdecode_with_assertion");
        let condition = symtab.intern("zcondition");
        let arg = symtab.intern("zarg");
        let mut shared = SharedState::<B64>::empty(symtab);
        let loc = SourceLoc::unknown();
        let instructions = [
            Instr::Decl(condition, Ty::Bool, loc),
            Instr::Jump(Exp::Id(condition), 3, loc),
            Instr::Exit(isla_lib::ir::ExitCause::AssertionFailure, loc),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), loc),
            Instr::End,
        ];
        shared.functions.insert(function, (vec![(arg, &Ty::Unit)], &Ty::Bool, &instructions));
        assert_eq!(
            concrete_function_result(
                "zdecode_with_assertion",
                Val::Unit,
                &shared,
                &RegisterBindings::new(),
                &Bindings::default(),
            ),
            Ok(Val::Bool(true))
        );
    }

    /// --instruction-bits 的译码环境构造：初始寄存器表 + --prestate 钉值覆盖。
    /// 未钉值寄存器保留初始具体值（不被主求解的符号化污染），钉值寄存器按
    /// CLI/分片注入的具体值覆盖。
    #[test]
    fn decode_register_bindings枚举集合首项仅供译码() {
        let mut symtab = Symtab::new();
        let register = symtab.intern("zcur_privilege");
        let enum_name = symtab.intern("zPrivilege");
        let user = symtab.intern("zUser");
        let supervisor = symtab.intern("zSupervisor");
        let mut shared = SharedState::empty(symtab);
        shared.registers.insert(register, Ty::Enum(enum_name));
        shared.type_info.enums.insert(enum_name, vec![user, supervisor]);
        shared.type_info.enum_members.insert(user, (0, 2, enum_name));
        shared.type_info.enum_members.insert(supervisor, (1, 2, enum_name));
        let mut regs = RegisterBindings::<B64>::new();
        regs.insert(register, false, UVal::Uninit(shared.registers.get(&register).unwrap()));
        let config = isla_lib::config::SymbolicRegisterConfig {
            name: "cur_privilege".into(),
            pin_mask: 0u64.into(),
            pin_value: 0u64.into(),
            idle_mask: Default::default(),
            idle_value: Default::default(),
            nonzero_groups: vec![],
            derive_bit: None,
            allowed: Some(vec!["User".into(), "Supervisor".into()]),
        };
        let decoded = decode_register_bindings(&regs, &HashMap::new(), &shared, &[config]);
        assert_eq!(
            decoded.get_last_if_initialized(register),
            Some(&Val::Enum(isla_lib::smt::EnumMember::from_name(user, &shared)))
        );
        assert!(regs.get_last_if_initialized(register).is_none());
    }

    #[test]
    fn decode_register_bindings初始值加钉值() {
        let (mut shared_state, mstatus_name) = decode_probe_shared_state();
        let x6_text = zencode::encode("x6");
        let x6_name = shared_state.symtab.intern(&x6_text);
        let mut regs = RegisterBindings::new();
        let ty = Ty::<Name>::Bits(64);
        regs.insert(mstatus_name, false, UVal::Init(Val::Bits(B64::new(0x600, 64))));
        regs.insert(x6_name, false, UVal::Uninit(&ty));

        let pinned = Val::Bits(B64::new(0x8000_1000, 64));
        let prestate = HashMap::from([(x6_name, pinned.clone())]);
        let decode_regs = decode_register_bindings(&regs, &prestate, &shared_state, &[]);
        assert_eq!(decode_regs.get_last_if_initialized(x6_name), Some(&pinned), "钉值寄存器被覆盖");
        assert_eq!(
            decode_regs.get_last_if_initialized(mstatus_name),
            Some(&Val::Bits(B64::new(0x600, 64))),
            "未钉值寄存器保留初始具体值"
        );
        // 原表不被修改（批间复用同一初始表）
        assert_eq!(regs.get_last_if_initialized(x6_name), None, "原表保持 Uninit");
    }

    /// 构造一个内联的 `ExecutionLimitsConfig`，用来测 `solve_execution_options` 这个函数本身的
    /// 行为（region 解析、文件名匹配、偏置/预算传递）。不读任何真实配置文件 / IR / Sail 源码，
    /// 测试使用固定的执行限制配置。
    fn inline_config(max_forks_per_branch: u32, region_limits: Vec<RegionForkLimitConfig>) -> ExecutionConfig {
        ExecutionConfig {
            execution_limits: isla_lib::config::ExecutionLimitsConfig {
                max_forks_per_branch: Some(max_forks_per_branch),
                on_limit_reached: Some(LimitBehaviorConfig::Concretize),
                regions: if region_limits.is_empty() {
                    None
                } else {
                    Some(region_limits.into_iter().map(isla_lib::config::LimitRegionConfig::ForkLimit).collect())
                },
                ..Default::default()
            },
            ..Default::default()
        }
    }

    fn vext_arith_region(start: (u32, u16), end: (u32, u16)) -> SourceRegionSpec {
        SourceRegionSpec::new("extensions/V/vext_arith_insts.sail", start, end)
    }

    /// 含 vext_arith / vext_utils / vext_control 三个文件的 symtab，方便测试里构造 SourceLoc。
    fn vext_symtab() -> Symtab<'static> {
        let mut symtab = Symtab::new();
        symtab.set_files(vec![
            "extensions/V/vext_arith_insts.sail",
            "extensions/V/vext_utils_insts.sail",
            "extensions/V/vext_control.sail",
        ]);
        symtab
    }

    struct NamesDump;

    impl SmtDumpSource for NamesDump {
        fn materialize(&self) -> Result<String, String> {
            panic!("timeout dump test must materialize with configured names")
        }

        fn materialize_with_names(&self, names: &SmtDumpNames) -> Result<String, String> {
            Ok(format!("{:?}", names))
        }
    }

    #[test]
    fn error_diagnostic_records_timeout_with_frame_names() {
        let argument_text = zencode::encode("test_argument");
        let function_text = zencode::encode("test_function");
        let mut symtab = Symtab::new();
        let argument = symtab.intern(&argument_text);
        let function_name = symtab.intern(&function_text);
        let shared_state: SharedState<B64> = SharedState::empty(symtab);
        let instrs: Vec<Instr<Name, B64>> = Vec::new();
        let mut frame = LocalFrame::new(function_name, &[], &Ty::Unit, None, &instrs);
        frame.vars_mut().insert(argument, UVal::Init(Val::Symbolic(Sym::from_u32(17))));
        let timeout = Arc::new(SmtTimeout {
            source_loc: SourceLoc::unknown(),
            operation: SmtOperation::CheckSat,
            query_purpose: "unclassified",
            limit: Duration::from_secs(1),
            operation_wall: Duration::from_secs(1),
            dump: Arc::new(TimeoutSmtDump::new(Arc::new(NamesDump))),
        });
        let error = ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout.clone())));
        let collected = Mutex::new(SolveCollectorState::new());

        let recorder = ErrorRecorder { collected: &collected, on_unknown: None };
        let diagnostics = recorder.record_error_diagnostic(&error, &frame, &shared_state);

        let state = collected.into_inner().unwrap();
        let Some(ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Interrupted(recorded)))) = state.first_error else {
            panic!("SMT timeout was not recorded")
        };
        assert!(Arc::ptr_eq(&recorded, &timeout));
        assert_eq!(diagnostics.len(), 1);
        assert!(timeout.dump.materialize().unwrap().contains("isla_test_argument__s17"));
    }

    #[test]
    fn idle_terminal_timeout_restores_stashed_model_and_counts_once() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let name = symtab.intern("ztest");
        let shared = SharedState::<B64>::empty(symtab);
        let frame = LocalFrame::new(name, &[], &Ty::Unit, None, &[]);
        let context = Context::new(Config::for_model());
        let mut solver = Solver::new(&context);
        let loc = SourceLoc::unknown();
        let flag = solver.declare_const(smtlib::Ty::Bool, loc);
        assert!(solver.check_sat(loc).is_sat().unwrap());
        let original = solver.trace().to_vec().len();
        let limit = Duration::from_secs(60);
        for (active, model_limit) in [
            (limit, limit),
            #[cfg(feature = "smt-thread-interrupt")]
            (Duration::ZERO, Duration::from_nanos(1)),
        ] {
            let collected = Mutex::new(SolveCollectorState::new());
            let recorder = ErrorRecorder { collected: &collected, on_unknown: None };
            let result = recorder.check_terminal_model(
                &mut solver,
                Some(Exp::Var(flag)),
                Some((limit, active, std::time::Instant::now())),
                Some(model_limit),
                isla_lib::config::PathFailureAction::Dead,
                &frame,
                &shared,
            );
            if active == limit {
                assert!(matches!(result, Err(ExecError::Timeout)));
            } else {
                assert!(
                    matches!(result, Err(ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Interrupted(ref t))))
                    if t.limit == Duration::from_nanos(1) && t.query_purpose == "terminal_model"),
                    "{result:?}"
                );
            }
            assert_eq!(collected.into_inner().unwrap().model_query_timeouts, 1);
            assert_eq!(solver.transaction_depth(), 0);
            assert_eq!(solver.trace().to_vec().len(), original);
            assert!(solver.has_stashed_model());
        }
        assert!(solver.check_sat_with(&Exp::Not(Box::new(Exp::Var(flag))), loc).is_sat().unwrap());
    }

    #[test]
    fn terminal_query_solver_failures_follow_path_policy() {
        let function_text = zencode::encode("test_function");
        let mut symtab = Symtab::new();
        let function_name = symtab.intern(&function_text);
        let shared_state: SharedState<B64> = SharedState::empty(symtab);
        let instrs: Vec<Instr<Name, B64>> = Vec::new();
        let frame = LocalFrame::new(function_name, &[], &Ty::Unit, None, &instrs);
        let timeout = Arc::new(SmtTimeout {
            source_loc: SourceLoc::unknown(),
            operation: SmtOperation::CheckSat,
            query_purpose: "unclassified",
            limit: Duration::from_secs(1),
            operation_wall: Duration::from_secs(1),
            dump: Arc::new(TimeoutSmtDump::new(Arc::new(NamesDump))),
        });
        let query = |reason: &str| isla_lib::error::Z3QueryFailure {
            reason: reason.into(),
            source_loc: SourceLoc::unknown(),
            purpose: "terminal_value",
            wall: Duration::from_millis(1),
            limit: None,
        };
        for (error, reason, error_name) in [
            (
                SmtError::Z3Unknown(query("(incomplete quantifiers)")),
                "SpeculativeRejectReason::UnknownZ3",
                "SmtError::Z3Unknown",
            ),
            (
                SmtError::Z3ResourceExhausted(query("max. resource limit exceeded")),
                "SpeculativeRejectReason::Z3ResourceExhausted",
                "SmtError::Z3ResourceExhausted",
            ),
            (
                SmtError::Z3Timeout(Z3Timeout::Native(query("timeout"))),
                "SpeculativeRejectReason::Z3Timeout",
                "SmtError::Z3Timeout",
            ),
            (
                SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout)),
                "SpeculativeRejectReason::Z3Timeout",
                "SmtError::Z3Timeout",
            ),
        ] {
            assert_eq!(error.diagnostic()["reason"], error_name);
            assert!(error.to_string().starts_with(&format!("{error_name}:")));
            let is_timeout = matches!(error, SmtError::Z3Timeout(_));
            let collected = Mutex::new(SolveCollectorState::new());
            use isla_lib::config::PathFailureAction;
            let recorder = ErrorRecorder { collected: &collected, on_unknown: Some(PathFailureAction::Panic) };
            let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                recorder.terminal_path_is_sat(isla_lib::smt::SmtResult::Error(error.clone()), &frame, &shared_state);
            }))
            .unwrap_err();
            let message = panic.downcast_ref::<String>().unwrap();
            assert!(message.contains("function=test_function"), "{message}");
            assert!(message.contains(&format!("reason={reason}")), "{message}");
            let drop_start = shared_state.execution_stats.solver_path_drop_count();
            let recorder = ErrorRecorder { on_unknown: Some(PathFailureAction::Dead), ..recorder };
            assert!(!recorder.terminal_path_is_sat(isla_lib::smt::SmtResult::Error(error), &frame, &shared_state));
            let mut state = collected.into_inner().unwrap();
            let drops = shared_state.execution_stats.solver_path_drops_since(drop_start);
            assert_eq!(drops.count, 1);
            assert_eq!(drops.first_locations[0].reason, reason);
            state.summary.solver_path_drops = drops;
            assert!(state.cases.is_empty());
            assert_eq!(state.summary.errors, 1);
            assert_eq!(state.summary.smt_timeouts, usize::from(is_timeout));
            assert!(matches!(state.first_error, Some(ExecError::Smt(_))));
            assert_eq!(state.summary.status(), "partial");
            assert_eq!(state.diagnostics.len(), 1);
            assert_eq!(state.diagnostics[0]["reason"], reason);
            assert_eq!(state.summary.json()["valid"], false);
            assert_eq!(exploration_exit_code(1, &shared_state), 66);
        }
    }

    #[test]
    fn terminal_query_interruption_records_one_unfinished_path() {
        assert_terminal_query_stopped(isla_lib::smt::SmtResult::Error(SmtError::ProgramStopped));
    }

    fn assert_terminal_query_stopped(result: isla_lib::smt::SmtResult) {
        let mut symtab = Symtab::new();
        let function_name = symtab.intern("ztest_function");
        let shared_state: SharedState<B64> = SharedState::empty(symtab);
        let frame = LocalFrame::new(function_name, &[], &Ty::Unit, None, &[]);
        let collected = Mutex::new(SolveCollectorState::new());
        let recorder =
            ErrorRecorder { collected: &collected, on_unknown: Some(isla_lib::config::PathFailureAction::Panic) };
        assert!(!recorder.terminal_path_is_sat(result, &frame, &shared_state));
        let state = collected.into_inner().unwrap();
        assert_eq!(state.cases.len(), 0);
        assert_eq!(state.summary.unfinished_paths, 1);
        assert_eq!(state.summary.errors, 0);
        assert_eq!(state.summary.status(), "partial");
        assert!(state.first_error.is_none());
        assert!(state.diagnostics.is_empty());
    }

    #[test]
    fn terminal_query_deadline_publishes_one_incomplete_dag_path() {
        let name = std::thread::current();
        let args = ["--exact", name.name().unwrap(), "--nocapture"];
        if !std::env::args().skip(1).eq(args) {
            let child = std::process::Command::new(std::env::current_exe().unwrap()).args(args).output().unwrap();
            assert!(
                child.status.success(),
                "{}{}",
                String::from_utf8_lossy(&child.stdout),
                String::from_utf8_lossy(&child.stderr),
            );
            return;
        }
        check_encoding_fixture(EncodingFixture::TerminalDeadline);
        check_encoding_fixture(EncodingFixture::PrestateDeadline);
    }

    #[test]
    fn terminal_unknown_keeps_path_policy_after_deadline() {
        let thread = std::thread::current();
        let args = ["--exact", thread.name().unwrap(), "--nocapture"];
        if !std::env::args().skip(1).eq(args) {
            let child = std::process::Command::new(std::env::current_exe().unwrap()).args(args).output().unwrap();
            assert!(
                child.status.success(),
                "{}{}",
                String::from_utf8_lossy(&child.stdout),
                String::from_utf8_lossy(&child.stderr),
            );
            return;
        }
        use isla_lib::executor::program_control::{CheckScope, ProgramControl};
        let mut control = ProgramControl::install();
        let _checks = CheckScope::enter(true);
        let limit = Duration::from_secs(1);
        control.set_timeout(std::time::Instant::now() - limit, limit);
        terminal_query_solver_failures_follow_path_policy();
    }

    #[test]
    fn terminal_query_sat_and_unsat_do_not_record_errors() {
        let mut symtab = Symtab::new();
        let function_name = symtab.intern("ztest_function");
        let shared_state: SharedState<B64> = SharedState::empty(symtab);
        let instrs: Vec<Instr<Name, B64>> = Vec::new();
        let frame = LocalFrame::new(function_name, &[], &Ty::Unit, None, &instrs);
        let collected = Mutex::new(SolveCollectorState::new());
        let recorder = ErrorRecorder { collected: &collected, on_unknown: None };
        assert!(recorder.terminal_path_is_sat(isla_lib::smt::SmtResult::Sat, &frame, &shared_state));
        assert!(!recorder.terminal_path_is_sat(isla_lib::smt::SmtResult::Unsat, &frame, &shared_state));
        let state = collected.into_inner().unwrap();
        assert_eq!(state.summary.errors, 0);
        assert_eq!(state.summary.status(), "finished");
        assert!(state.diagnostics.is_empty());
    }

    #[test]
    fn unknown_taxonomy_counts_each_terminal_reason() {
        let loc = SourceLoc::unknown();
        let mut state = SolveCollectorState::new();
        let query = |reason: &str| isla_lib::error::Z3QueryFailure {
            source_loc: loc,
            purpose: "test",
            reason: reason.into(),
            wall: Duration::ZERO,
            limit: None,
        };
        for error in [
            ExecError::Smt(SmtError::FiniteDomain {
                source_loc: loc,
                symbol: Sym::from_u32(7),
                width: 64,
                candidates: None,
            }),
            ExecError::Smt(SmtError::Z3Unknown(query("(incomplete lambdas)"))),
            ExecError::Smt(SmtError::Z3ResourceExhausted(query("memout"))),
            ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Native(query("timeout")))),
            ExecError::Unproven(SmtError::DeferredQuery { source_loc: loc, purpose: "model_or_general" }),
            ExecError::Timeout,
        ] {
            state.record_error(&error);
        }
        let mut total = SolveSummary::default();
        total.merge(&state.summary);
        assert_eq!(
            total.json()["failure-reasons"],
            serde_json::json!({
                "SpeculativeRejectReason::UnknownFiniteDomain":1, "SpeculativeRejectReason::UnknownZ3":1, "SpeculativeRejectReason::UnknownDeferredMode":1, "SpeculativeRejectReason::PathTimeout":1,
                "SpeculativeRejectReason::Z3Timeout":1, "SpeculativeRejectReason::Z3ResourceExhausted":1
            })
        );
        let saved = serde_json::from_value(total.json()).unwrap();
        assert_eq!(super::super::path_cache::restored_summary(&saved).failure_reasons, total.failure_reasons);
        assert_eq!(total.errors, 6);
    }

    #[test]
    fn restored_failure_reasons_keep_all_three_name_formats() {
        let mut summary = SolveSummary::default().json();
        let reasons = serde_json::json!({
            "unknown_finite_domain": 2,
            "UnknownFiniteDomain": 3,
            "SpeculativeRejectReason::UnknownFiniteDomain": 1,
        });
        summary["failure-reasons"] = reasons.clone();
        let cached = serde_json::from_value(summary).unwrap();
        assert_eq!(super::super::path_cache::restored_summary(&cached).json()["failure-reasons"], reasons);

        for reason in ["unknown_finite_domain", "UnknownFiniteDomain"] {
            assert!(serde_json::from_value::<isla_lib::executor::SpeculativeRejectReason>(serde_json::json!(reason))
                .is_err());
        }
    }

    #[test]
    fn collector_preserves_first_error_including_non_smt() {
        let mut state = SolveCollectorState::new();
        state.record_error(&ExecError::AssertionFailure(None, SourceLoc::unknown()));
        state.record_error(&ExecError::Unproven(SmtError::DeferredQuery {
            source_loc: SourceLoc::unknown(),
            purpose: "test",
        }));
        assert!(matches!(state.first_error, Some(ExecError::AssertionFailure(_, _))));
        state.record_error(&ExecError::Timeout);
        assert!(matches!(state.first_error, Some(ExecError::AssertionFailure(_, _))));
    }

    #[derive(Clone, Copy)]
    enum EncodingFixture {
        Guard,
        Split,
        Compressed,
        Impossible,
        Assertion,
        PartialAssembly,
        ExecuteAs,
        RenamedContinuation,
        MergeExecuteAs,
        EntryGuard,
        ContradictoryPrestate,
        SailException,
        UnexplainedPoison,
        MixedModelExceptions,
        FilteredModelExceptionArm,
        EntryError,
        TerminalDeadline,
        PrestateDeadline,
        EmptyFixed,
        EmptyLimited,
        AllFiltered,
    }

    /// 内联 collector 夹具的译码器：原夹具只检查编码路径，这里补回环所需的
    /// 同一指令构造子。真实 IR 的保留编码拒绝由 encdec_guard_* 测试检查。
    fn add_fixture_decoders<B: BV>(
        symtab: &mut Symtab,
        defs: &mut Vec<Def<Name, B>>,
        instruction: Name,
        requested: Name,
    ) {
        let arg = symtab.intern("zfixture_decode_bits");
        for (function, width) in [("zext_decode", 32), ("zext_decode_compressed", 16)] {
            let name = symtab.intern(function);
            defs.push(Def::Val(name, vec![Ty::Bits(width)], Ty::Union(instruction)));
            defs.push(Def::Fn(
                name,
                vec![arg],
                vec![
                    Instr::Call(Loc::Id(RETURN), false, requested, vec![isla_lib::ir::Exp::Unit], SourceLoc::unknown()),
                    Instr::End,
                ],
            ));
        }
    }

    fn check_encoding_fixture(mode: EncodingFixture) {
        check_encoding_fixture_for_clause(mode, false);
    }

    fn check_encoding_fixture_for_clause(mode: EncodingFixture, store: bool) {
        check_encoding_fixture_with_filter(mode, store, &[]);
    }

    fn check_encoding_fixture_with_filter(mode: EncodingFixture, store: bool, filters: &[&str]) {
        check_encoding_fixture_with_inputs(mode, store, filters, None);
    }

    fn check_encoding_fixture_with_inputs(
        mode: EncodingFixture,
        store: bool,
        filters: &[&str],
        fixed: Option<FixedInstruction>,
    ) {
        use super::super::target::PreStateCtx;
        use isla_lib::executor::program_control::ProgramControl;
        use isla_lib::smt::{enable_native_check_count, native_check_count};
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::mpsc;

        struct EncodingTarget {
            pre_state: PreStateCtx<B64>,
            renamed: Option<(Name, Name)>,
            prestate_reads: AtomicUsize,
            prestate_timeout: Option<Mutex<ProgramControl>>,
            terminal_query_start: Option<mpsc::Sender<u64>>,
        }
        impl Target<B64> for EncodingTarget {
            fn instruction_union(&self) -> &'static str {
                "zTestInstruction"
            }
            fn assembly_function(&self) -> &'static str {
                "zTestAssembly"
            }
            fn instruction_codecs(&self) -> &'static [InstructionCodec] {
                INSTRUCTION_CODECS
            }
            fn arch_name(&self) -> &'static str {
                if self.renamed.is_some() {
                    "fixture"
                } else {
                    "riscv"
                }
            }
            fn execution_function(&self, symtab: &Symtab) -> Option<Name> {
                match self.renamed {
                    Some((entry, _)) => Some(entry),
                    None => super::super::target::riscv::execution::entry(symtab),
                }
            }
            fn execution_continuation<'a>(
                &self,
                result: &'a Val<B64>,
                symtab: &Symtab,
            ) -> Option<(Name, &'a Val<B64>)> {
                if let Some(query_start) = &self.terminal_query_start {
                    query_start.send(native_check_count()).unwrap();
                }
                let Some((entry, resume)) = self.renamed else {
                    return super::super::target::riscv::execution::continuation(result, symtab);
                };
                match result {
                    Val::Ctor(ctor, payload) if *ctor == resume => Some((entry, payload)),
                    _ => None,
                }
            }
            fn xlen_name(&self) -> &'static str {
                "rv64"
            }
            fn xlen(&self) -> &'static str {
                "64"
            }
            fn reg_list(&self) -> Vec<String> {
                vec![if self.renamed.is_some() { "device_status" } else { "mstatus" }.to_string()]
            }
            fn instruction_entry_registers(&self) -> Option<super::super::target::InstructionEntryRegisters> {
                Some(super::super::target::InstructionEntryRegisters {
                    pc: "PC",
                    next_pc: "nextPC",
                    reset_address: "pc_reset_address",
                    payload_addr: Some(0x80001000),
                })
            }
            fn witness_preference(&self, instruction: &str, symtab: &Symtab) -> Result<Option<Exp<Sym>>, ExecError> {
                if self.renamed.is_none() {
                    return Ok(None);
                }
                assert!(instruction.starts_with("zENCODING_GUARD_"));
                let Some(Val::Symbolic(status)) = self.pre_state.get_from_str("device_status", symtab) else {
                    panic!("测试寄存器必须有符号初态");
                };
                Ok(Some(Exp::Eq(
                    Box::new(Exp::Extract(3, 0, Box::new(Exp::Var(*status)))),
                    Box::new(smtlib::bits64(5, 4)),
                )))
            }
            fn pre_state(&self) -> &PreStateCtx<B64> {
                let first_read = self.prestate_reads.fetch_add(1, Ordering::Relaxed) == 0;
                if let Some(control) = self.prestate_timeout.as_ref().filter(|_| first_read) {
                    let limit = Duration::from_secs(1);
                    control.lock().unwrap().set_timeout(std::time::Instant::now() - limit, limit);
                }
                &self.pre_state
            }
            fn pre_state_mut(&mut self) -> &mut PreStateCtx<B64> {
                &mut self.pre_state
            }
        }
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let instruction = symtab.intern("zTestInstruction");
        let result_type = symtab.intern("zExecutionResult");
        let clause =
            if store { "zSTORE".to_string() } else { format!("zENCODING_GUARD_{}_{}", std::process::id(), mode as u8) };
        let requested = symtab.intern(&clause);
        let retire = symtab.intern("zRetire_Success");
        let renamed = matches!(mode, EncodingFixture::RenamedContinuation);
        let execute_as = symtab.intern(if renamed { "zResumeWith" } else { "zExecuteAs" });
        let payload = symtab.intern("zENCODING_PAYLOAD");
        let execute = symtab.intern(if renamed { "zdispatch_instruction" } else { "zexecute" });
        let assembly = symtab.intern("zTestAssembly");
        let normal = symtab.intern("zencdec_forwards");
        let compressed = symtab.intern("zencdec_compressed_forwards");
        let argument = symtab.intern("zargument");
        let register = if renamed { "device_status" } else { "mstatus" };
        let model_register = zencode::encode(register);
        let mstatus = symtab.intern(&model_register);
        let stage1 = matches!(mode, EncodingFixture::Compressed | EncodingFixture::ExecuteAs);
        let entry_registers = stage1.then(|| ["zPC", "znextPC", "zx1"].map(|name| symtab.intern(name)));
        let bit = symtab.intern("zbit");
        let condition = symtab.intern("zcondition");
        let model_error = symtab.intern("zModelError");
        let internal = symtab.intern("zError_internal_error");
        let reserved = symtab.intern("zError_reserved_behavior");
        let not_implemented = symtab.intern("zError_not_implemented");
        let source = SourceLoc::unknown();
        let bit_guard = |position| {
            vec![
                Instr::PrimopBinary(
                    Loc::Id(bit),
                    isla_lib::primop::binary_primops::<B64>()["vector_access"],
                    isla_lib::ir::Exp::Id(mstatus),
                    isla_lib::ir::Exp::I128(position),
                    source,
                ),
                Instr::PrimopUnary(
                    Loc::Id(condition),
                    isla_lib::primop::unary_primops::<B64>()["bit_to_bool"],
                    isla_lib::ir::Exp::Id(bit),
                    source,
                ),
            ]
        };
        let addi = if matches!(mode, EncodingFixture::Compressed) { 0x00108093 } else { 0x13 };
        let mut normal_body = bit_guard(9);
        normal_body.extend([
            Instr::Jump(isla_lib::ir::Exp::Id(condition), 5, source),
            Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::Bits(B64::new(addi, 32)), source),
            Instr::End,
        ]);
        if matches!(mode, EncodingFixture::Split | EncodingFixture::PartialAssembly) {
            normal_body.extend(bit_guard(10));
            normal_body.extend([
                Instr::Jump(isla_lib::ir::Exp::Id(condition), 10, source),
                Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::Bits(B64::new(addi, 32)), source),
                Instr::End,
                Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::Bits(B64::new(0x93, 32)), source),
                Instr::End,
            ]);
        } else {
            normal_body.extend([
                Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::Bits(B64::new(addi, 32)), source),
                Instr::End,
            ]);
        }
        // guard 为假跳到唯一默认拒绝；Split 的第二个分叉只属于 guard 为真的域。
        normal_body[2] = Instr::Jump(isla_lib::ir::Exp::Id(condition), 5, source);
        normal_body[3] = Instr::Goto(normal_body.len());
        normal_body.push(Instr::Exit(ExitCause::MatchFailure, source));
        normal_body.push(Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::Bits(B64::new(0, 32)), source));
        normal_body.push(Instr::End);
        if matches!(mode, EncodingFixture::Assertion) {
            normal_body = vec![Instr::Exit(ExitCause::AssertionFailure, source)];
        }
        if matches!(mode, EncodingFixture::EntryError) {
            use isla_lib::ir::Exp;
            normal_body = vec![
                Instr::Jump(Exp::Unwrap(requested, Box::new(Exp::Id(argument))), 3, source),
                Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x13, 32)), source),
                Instr::End,
                Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x93, 32)), source),
                Instr::End,
            ];
        }
        let mut compressed_body = Vec::new();
        if matches!(mode, EncodingFixture::Compressed) {
            compressed_body.extend(bit_guard(10));
            compressed_body.extend([
                Instr::Jump(isla_lib::ir::Exp::Id(condition), 5, source),
                Instr::Goto(7),
                Instr::End,
                Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::Bits(B64::new(0x0085, 16)), source),
                Instr::End,
            ]);
        }
        compressed_body.extend([
            Instr::Exit(ExitCause::MatchFailure, source),
            Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::Bits(B64::new(0, 16)), source),
            Instr::End,
        ]);
        if matches!(mode, EncodingFixture::ExecuteAs) {
            use isla_lib::ir::Exp;
            let [_, next_pc, _] = entry_registers.unwrap();
            let scratch = symtab.intern("zx2");
            normal_body = vec![
                Instr::Jump(Exp::Kind(requested, Box::new(Exp::Id(argument))), 2, source),
                Instr::Goto(4),
                Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x00108093, 32)), source),
                Instr::End,
                Instr::Exit(ExitCause::MatchFailure, source),
                Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0, 32)), source),
                Instr::End,
            ];
            compressed_body = vec![
                Instr::PrimopBinary(
                    Loc::Id(condition),
                    isla_lib::primop::binary_primops::<B64>()["eq_bits"],
                    Exp::Id(next_pc),
                    Exp::Bits(B64::new(0x80001002, 64)),
                    source,
                ),
                Instr::Jump(Exp::Id(condition), 3, source),
                Instr::Exit(ExitCause::MatchFailure, source),
                Instr::Copy(Loc::Id(scratch), Exp::Bits(B64::new(1, 64)), source),
                Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x0085, 16)), source),
                Instr::End,
            ];
        }
        for body in [&mut normal_body, &mut compressed_body] {
            for instruction in body.iter_mut() {
                match instruction {
                    Instr::Jump(_, target, _) | Instr::Goto(target) => *target += 2,
                    _ => (),
                }
            }
            body.splice(0..0, [Instr::Decl(bit, Ty::Bits(1), source), Instr::Decl(condition, Ty::Bool, source)]);
        }
        let assembly_body = if matches!(mode, EncodingFixture::PartialAssembly) {
            let mut body = bit_guard(10);
            body.extend([
                Instr::Jump(isla_lib::ir::Exp::Id(condition), 5, source),
                Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::String("guarded".to_string()), source),
                Instr::End,
                Instr::Exit(ExitCause::MatchFailure, source),
                Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::String(String::new()), source),
                Instr::End,
            ]);
            for instruction in &mut body {
                match instruction {
                    Instr::Jump(_, target, _) | Instr::Goto(target) => *target += 2,
                    _ => (),
                }
            }
            body.splice(0..0, [Instr::Decl(bit, Ty::Bits(1), source), Instr::Decl(condition, Ty::Bool, source)]);
            body
        } else {
            vec![Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::String("guarded".to_string()), source), Instr::End]
        };
        let mut execute_body = vec![
            Instr::PrimopBinary(
                Loc::Id(mstatus),
                isla_lib::primop::binary_primops::<B64>()["xor_bits"],
                isla_lib::ir::Exp::Id(mstatus),
                isla_lib::ir::Exp::Bits(B64::new(1 << 63, 64)),
                source,
            ),
            Instr::Call(Loc::Id(RETURN), false, retire, vec![isla_lib::ir::Exp::Id(mstatus)], source),
            Instr::End,
        ];
        if matches!(mode, EncodingFixture::TerminalDeadline) {
            let scratch = symtab.intern("zterminal_query_scratch");
            execute_body.splice(
                0..0,
                [
                    Instr::Decl(scratch, Ty::Unit, source),
                    Instr::PrimopUnary(
                        Loc::Id(scratch),
                        |_, solver, info| {
                            use smtlib::Exp::{Bits, Bvmul, Eq, Var, ZeroExtend};
                            let left = solver.declare_bitvector(64, info);
                            let right = solver.declare_bitvector(64, info);
                            let extend = |symbol| Box::new(ZeroExtend(64, Box::new(Var(symbol))));
                            // 两个 64 位因子无法构成梅森素数 2^127 - 1。
                            let mut prime = vec![true; 127];
                            prime.push(false);
                            solver.assert(Eq(Box::new(Bvmul(extend(left), extend(right))), Box::new(Bits(prime))));
                            Ok(Val::Unit)
                        },
                        isla_lib::ir::Exp::Unit,
                        source,
                    ),
                ],
            );
        }
        if matches!(
            mode,
            EncodingFixture::ExecuteAs | EncodingFixture::RenamedContinuation | EncodingFixture::MergeExecuteAs
        ) {
            // 原请求先写 bit63，再交给载荷写 bit62。若从初态重启，第一笔写会丢失。
            execute_body = vec![
                Instr::Jump(isla_lib::ir::Exp::Kind(requested, Box::new(isla_lib::ir::Exp::Id(argument))), 6, source),
                execute_body[0].clone(),
                Instr::Decl(bit, Ty::Union(instruction), source),
                Instr::Call(Loc::Id(bit), false, payload, vec![isla_lib::ir::Exp::Unit], source),
                Instr::Call(Loc::Id(RETURN), false, execute_as, vec![isla_lib::ir::Exp::Id(bit)], source),
                Instr::End,
                Instr::PrimopBinary(
                    Loc::Id(mstatus),
                    isla_lib::primop::binary_primops::<B64>()["xor_bits"],
                    isla_lib::ir::Exp::Id(mstatus),
                    isla_lib::ir::Exp::Bits(B64::new(1 << 62, 64)),
                    source,
                ),
                Instr::Call(Loc::Id(RETURN), false, retire, vec![isla_lib::ir::Exp::Id(mstatus)], source),
                Instr::End,
            ];
        }
        if matches!(mode, EncodingFixture::ExecuteAs) {
            let [_, next_pc, link] = entry_registers.unwrap();
            execute_body.insert(7, Instr::Copy(Loc::Id(link), isla_lib::ir::Exp::Id(next_pc), source));
        }
        if matches!(mode, EncodingFixture::MergeExecuteAs) {
            let merged = symtab.intern("zmerged");
            let mut prefix = vec![
                Instr::Decl(bit, Ty::Bits(1), source),
                Instr::Decl(condition, Ty::Bool, source),
                Instr::Decl(merged, Ty::Bits(1), source),
            ];
            prefix.extend(bit_guard(8));
            prefix.extend([
                Instr::Jump(isla_lib::ir::Exp::Id(condition), 8, source),
                Instr::Copy(Loc::Id(merged), isla_lib::ir::Exp::Bits(B64::new(0, 1)), source),
                Instr::Goto(9),
                Instr::Copy(Loc::Id(merged), isla_lib::ir::Exp::Bits(B64::new(1, 1)), source),
            ]);
            for instruction in &mut execute_body {
                match instruction {
                    Instr::Jump(_, target, _) | Instr::Goto(target) => *target += prefix.len(),
                    _ => (),
                }
            }
            prefix.extend(execute_body);
            execute_body = prefix;
        }
        if matches!(mode, EncodingFixture::EntryGuard) {
            let mut prefix = vec![Instr::Decl(bit, Ty::Bits(1), source), Instr::Decl(condition, Ty::Bool, source)];
            prefix.extend(bit_guard(9));
            prefix.extend([
                Instr::Jump(isla_lib::ir::Exp::Id(condition), 6, source),
                Instr::Exit(ExitCause::AssertionFailure, source),
            ]);
            prefix.extend(execute_body);
            execute_body = prefix;
        }
        if matches!(mode, EncodingFixture::SailException | EncodingFixture::UnexplainedPoison) {
            execute_body = if matches!(mode, EncodingFixture::SailException) {
                vec![
                    Instr::Copy(Loc::Id(isla_lib::ir::HAVE_EXCEPTION), isla_lib::ir::Exp::Bool(true), source),
                    Instr::Copy(
                        Loc::Id(isla_lib::ir::CURRENT_EXCEPTION),
                        isla_lib::ir::Exp::String("reserved".into()),
                        source,
                    ),
                    Instr::Copy(
                        Loc::Id(isla_lib::ir::THROW_LOCATION),
                        isla_lib::ir::Exp::String("fixture.sail:42".into()),
                        source,
                    ),
                    Instr::Arbitrary,
                ]
            } else {
                vec![Instr::Arbitrary]
            };
        }
        if matches!(mode, EncodingFixture::AllFiltered) {
            execute_body = vec![
                Instr::Call(
                    Loc::Id(isla_lib::ir::CURRENT_EXCEPTION),
                    false,
                    internal,
                    vec![isla_lib::ir::Exp::String("fixture".into())],
                    source,
                ),
                Instr::Copy(Loc::Id(isla_lib::ir::HAVE_EXCEPTION), isla_lib::ir::Exp::Bool(true), source),
                Instr::Copy(
                    Loc::Id(isla_lib::ir::THROW_LOCATION),
                    isla_lib::ir::Exp::String("fixture.sail:42".into()),
                    source,
                ),
                Instr::Arbitrary,
            ];
        }
        if matches!(mode, EncodingFixture::MixedModelExceptions) {
            execute_body = vec![Instr::Decl(bit, Ty::Bits(1), source), Instr::Decl(condition, Ty::Bool, source)];
            let mut exits = Vec::new();
            for (position, ctor, message) in [
                (10, internal, "fixture.sail:42: internal"),
                (11, reserved, "fixture.sail:57: reserved"),
                (12, not_implemented, "fixture.sail:61: missing"),
            ] {
                execute_body.extend(bit_guard(position));
                let next = execute_body.len() + 3;
                execute_body.push(Instr::Jump(isla_lib::ir::Exp::Id(condition), next, source));
                execute_body.push(Instr::Call(
                    Loc::Id(isla_lib::ir::CURRENT_EXCEPTION),
                    false,
                    ctor,
                    vec![isla_lib::ir::Exp::String(message.into())],
                    source,
                ));
                exits.push(execute_body.len());
                execute_body.push(Instr::Goto(0));
            }
            execute_body.extend(bit_guard(13));
            let normal = execute_body.len() + 2;
            execute_body.push(Instr::Jump(isla_lib::ir::Exp::Id(condition), normal, source));
            execute_body.push(Instr::Exit(ExitCause::AssertionFailure, source));
            execute_body.push(Instr::Call(
                Loc::Id(RETURN),
                false,
                retire,
                vec![isla_lib::ir::Exp::Id(mstatus)],
                source,
            ));
            execute_body.push(Instr::End);
            let exception_end = execute_body.len();
            for exit in exits {
                execute_body[exit] = Instr::Goto(exception_end);
            }
            execute_body.extend([
                Instr::Copy(Loc::Id(isla_lib::ir::HAVE_EXCEPTION), isla_lib::ir::Exp::Bool(true), source),
                Instr::Copy(
                    Loc::Id(isla_lib::ir::THROW_LOCATION),
                    isla_lib::ir::Exp::String("throw.sail:1".into()),
                    source,
                ),
                Instr::Arbitrary,
            ]);
        }
        if matches!(mode, EncodingFixture::FilteredModelExceptionArm) {
            execute_body = vec![Instr::Decl(bit, Ty::Bits(1), source), Instr::Decl(condition, Ty::Bool, source)];
            execute_body.extend(bit_guard(10));
            execute_body.extend([
                Instr::Jump(isla_lib::ir::Exp::Id(condition), 6, source),
                Instr::Goto(8),
                Instr::Call(
                    Loc::Id(isla_lib::ir::CURRENT_EXCEPTION),
                    false,
                    internal,
                    vec![isla_lib::ir::Exp::String("fixture.sail:42: internal".into())],
                    source,
                ),
                Instr::Copy(Loc::Id(isla_lib::ir::HAVE_EXCEPTION), isla_lib::ir::Exp::Bool(true), source),
                Instr::Jump(isla_lib::ir::Exp::Id(isla_lib::ir::HAVE_EXCEPTION), 11, source),
                Instr::Call(Loc::Id(RETURN), false, retire, vec![isla_lib::ir::Exp::Id(mstatus)], source),
                Instr::End,
                Instr::Arbitrary,
            ]);
        }
        let requested_payload = if matches!(mode, EncodingFixture::EntryError) {
            use isla_lib::ir::Exp;
            execute_body = vec![
                execute_body[0].clone(),
                Instr::Decl(bit, Ty::Bits(1), source),
                Instr::PrimopBinary(
                    Loc::Id(bit),
                    isla_lib::primop::binary_primops::<B64>()["vector_access"],
                    Exp::Bits(B64::new(0, 8)),
                    Exp::I128(8),
                    source,
                ),
                Instr::Call(Loc::Id(RETURN), false, retire, vec![Exp::Id(mstatus)], source),
                Instr::End,
            ];
            Ty::Bool
        } else {
            Ty::Unit
        };
        let mut defs = vec![
            Def::Register(mstatus, Ty::Bits(64), vec![]),
            Def::Union(
                model_error,
                vec![(internal, Ty::String), (reserved, Ty::String), (not_implemented, Ty::String)],
            ),
            Def::Union(instruction, vec![(requested, requested_payload), (payload, Ty::Unit)]),
            Def::Union(result_type, vec![(retire, Ty::Bits(64)), (execute_as, Ty::Union(instruction))]),
            Def::Val(execute, vec![Ty::Union(instruction)], Ty::Union(result_type)),
            Def::Fn(execute, vec![argument], execute_body),
            Def::Val(assembly, vec![Ty::Union(instruction)], Ty::String),
            Def::Fn(assembly, vec![argument], assembly_body),
            Def::Val(normal, vec![Ty::Union(instruction)], Ty::Bits(32)),
            Def::Fn(normal, vec![argument], normal_body),
            Def::Val(compressed, vec![Ty::Union(instruction)], Ty::Bits(16)),
            Def::Fn(compressed, vec![argument], compressed_body),
        ];
        if let Some(registers) = entry_registers {
            defs.extend(registers.map(|name| Def::Register(name, Ty::Bits(64), vec![])));
        }
        let scratch = matches!(mode, EncodingFixture::ExecuteAs).then(|| symtab.lookup("zx2"));
        if let Some(scratch) = scratch {
            defs.push(Def::Register(scratch, Ty::Bits(64), vec![]));
        }
        add_fixture_decoders(&mut symtab, &mut defs, instruction, requested);
        if matches!(mode, EncodingFixture::ExecuteAs) {
            use isla_lib::ir::Exp;
            let [_, next_pc, _] = entry_registers.unwrap();
            let Def::Fn(_, _, decoder) = defs.last_mut().unwrap() else { unreachable!() };
            decoder.splice(
                0..0,
                [
                    Instr::Decl(condition, Ty::Bool, source),
                    Instr::PrimopBinary(
                        Loc::Id(condition),
                        isla_lib::primop::binary_primops::<B64>()["eq_bits"],
                        Exp::Id(next_pc),
                        Exp::Bits(B64::new(0x80001002, 64)),
                        source,
                    ),
                    Instr::Jump(Exp::Id(condition), 4, source),
                    Instr::Exit(ExitCause::MatchFailure, source),
                ],
            );
        }
        let mut shared = SharedState::new(
            symtab,
            &defs,
            IRTypeInfo::new(&defs),
            HashSet::new(),
            HashSet::new(),
            HashSet::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let mut regs = RegisterBindings::new();
        regs.insert(mstatus, false, UVal::Init(Val::Bits(B64::zeros(64))));
        if let Some([pc, next_pc, link]) = entry_registers {
            regs.insert(pc, false, UVal::Init(Val::Bits(B64::new(0x80001000, 64))));
            regs.insert(next_pc, false, UVal::Init(Val::Bits(B64::new(0xff, 64))));
            regs.insert(link, false, UVal::Init(Val::Bits(B64::zeros(64))));
        }
        if let Some(scratch) = scratch {
            regs.insert(scratch, false, UVal::Init(Val::Bits(B64::zeros(64))));
        }
        // 配置约束必须先于编码域判空；矛盾初态与空编码域使用不同路径。
        let expression = match mode {
            EncodingFixture::ContradictoryPrestate => Some("false"),
            EncodingFixture::Impossible | EncodingFixture::EmptyFixed | EncodingFixture::EmptyLimited => {
                Some("= mstatus #x0000000000000000")
            }
            _ => None,
        };
        if let Some(expression) = expression {
            shared.initial_constraints.push(isla_lib::smt_parser::ExpParser::new().parse(expression).unwrap());
        }
        let (terminal_query_start, watcher) = if matches!(mode, EncodingFixture::TerminalDeadline) {
            let mut control = ProgramControl::install();
            enable_native_check_count();
            let (send, receive) = mpsc::channel();
            let watcher = std::thread::spawn(move || {
                let before = receive.recv().unwrap();
                loop {
                    if native_check_count() > before {
                        let limit = Duration::from_secs(1);
                        control.set_timeout(std::time::Instant::now() - limit, limit);
                        if receive.recv_timeout(Duration::from_secs(30)) != Err(mpsc::RecvTimeoutError::Disconnected) {
                            eprintln!("程序停止后终态收集器未能退出");
                            std::process::exit(1);
                        }
                        return (before, control);
                    }
                    assert_eq!(
                        receive.recv_timeout(Duration::from_millis(1)),
                        Err(mpsc::RecvTimeoutError::Timeout),
                        "终态收集必须发起原生查询"
                    );
                }
            });
            (Some(send), Some(watcher))
        } else {
            (None, None)
        };
        let mut target = EncodingTarget {
            pre_state: PreStateCtx::new(),
            renamed: renamed.then_some((execute, execute_as)),
            prestate_reads: AtomicUsize::new(0),
            prestate_timeout: matches!(mode, EncodingFixture::PrestateDeadline)
                .then(|| Mutex::new(ProgramControl::install())),
            terminal_query_start,
        };
        let mut limits = ExecutionOptions::default();
        if matches!(mode, EncodingFixture::MergeExecuteAs) {
            limits.path_merge.path_merging = true;
            limits.path_merge.merge_enumeration.enabled = true;
            limits.path_merge.merge_enumeration.class_cap = Some(1);
        }
        if matches!(mode, EncodingFixture::FilteredModelExceptionArm) {
            limits.filter_model_exceptions = filters.iter().map(|name| name.to_string()).collect::<Vec<_>>().into();
            limits = limits.with_path_merging(true).with_region_loop_analysis(true);
        }
        let cache_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(
            "output/terminal-collector-{}-{}-{store}-{}",
            std::process::id(),
            mode as u8,
            fixed.is_some(),
        ));
        let mut options = super::super::samples::SampleOptions::default();
        options.filter_model_exceptions = filters.iter().map(|name| name.to_string()).collect();
        let mut initial_lets = Bindings::default();
        if matches!(
            mode,
            EncodingFixture::SailException
                | EncodingFixture::UnexplainedPoison
                | EncodingFixture::MixedModelExceptions
                | EncodingFixture::AllFiltered
                | EncodingFixture::Impossible
                | EncodingFixture::EmptyFixed
                | EncodingFixture::EmptyLimited
                | EncodingFixture::FilteredModelExceptionArm
                | EncodingFixture::TerminalDeadline
                | EncodingFixture::PrestateDeadline
        ) {
            options.path_cache.write = Some(cache_dir.clone());
            options.path_cache.format =
                vec![super::super::path_cache::Encoding::Json, super::super::path_cache::Encoding::Bin];
            options.path_cache.dag_only = true;
            initial_lets.insert(isla_lib::ir::HAVE_EXCEPTION, UVal::Init(Val::Bool(false)));
            initial_lets.insert(isla_lib::ir::CURRENT_EXCEPTION, UVal::Init(Val::String(String::new())));
            initial_lets.insert(isla_lib::ir::THROW_LOCATION, UVal::Init(Val::String(String::new())));
        }
        if stage1 {
            options.path_cache.write = Some(cache_dir.clone());
            options.path_cache.format =
                vec![super::super::path_cache::Encoding::Json, super::super::path_cache::Encoding::Bin];
        }
        let sample_session = super::super::samples::SampleSession::new(&options, None).unwrap();
        let execution = run_symbolic_execute_with_target(
            &mut target,
            &clause,
            &shared,
            &regs,
            &initial_lets,
            None,
            1,
            None,
            None,
            &limits,
            None,
            &FixedSolveInputs {
                instruction: fixed,
                prestate: if matches!(mode, EncodingFixture::EmptyFixed) {
                    HashMap::from([(mstatus, Val::Bits(B64::zeros(64)))])
                } else {
                    HashMap::new()
                },
            },
            None,
            matches!(mode, EncodingFixture::EmptyLimited).then_some("测试切片"),
            matches!(mode, EncodingFixture::EmptyLimited).then_some(1),
            &sample_session,
        );
        drop(target.terminal_query_start.take());
        let _terminal_control = watcher.map(|watcher| {
            let (before, control) = watcher.join().unwrap();
            assert_eq!(native_check_count(), before + 1);
            assert_eq!(target.prestate_reads.load(Ordering::Relaxed), 1, "只有缓存发布阶段可以读取目标前态");
            control
        });
        if matches!(mode, EncodingFixture::ContradictoryPrestate) {
            assert!(matches!(execution, Err(ExecError::Unreachable(_))), "矛盾前态不得伪装成编码域不适用");
            return;
        }
        let execution = execution.unwrap();
        if matches!(mode, EncodingFixture::EntryError) {
            assert!(matches!(execution.error, Some(ExecError::OutOfBounds("vector_access"))));
            assert_eq!(execution.summary.errors, 2);
            let signatures: HashSet<_> =
                execution.diagnostics.iter().map(|diagnostic| diagnostic["path-signature"].as_u64().unwrap()).collect();
            assert_eq!(signatures, HashSet::from([0xe220_a839_7b1d_cdaf, 0x910a_2dec_8902_5cc1]));
            return;
        }
        let data = batch_json(&execution);
        if matches!(mode, EncodingFixture::TerminalDeadline | EncodingFixture::PrestateDeadline) {
            let manifest: serde_json::Value =
                serde_json::from_reader(std::fs::File::open(cache_dir.join("manifest.json")).unwrap()).unwrap();
            std::fs::remove_dir_all(cache_dir).unwrap();
            assert!(execution.error.is_none());
            assert_eq!(manifest["errors"]["stop_reason"], "program-timeout");
            assert_eq!(manifest["completeness"], "partial");
            assert_eq!(manifest["normal_paths"], 0);
            assert_eq!(manifest["errors"]["unfinished-paths"], 1);
            assert_eq!(manifest["execution_error_paths"], 0);
            assert_eq!(manifest["errors"]["errors"], 0);
            return;
        }
        if matches!(
            mode,
            EncodingFixture::Impossible
                | EncodingFixture::EmptyFixed
                | EncodingFixture::EmptyLimited
                | EncodingFixture::AllFiltered
        ) {
            use crate::isarch::path_cache::{load, Encoding, Options, Stages};
            assert!(execution.error.is_none());
            let expected = match mode {
                EncodingFixture::Impossible => (true, false, 0),
                EncodingFixture::AllFiltered => (true, true, 0),
                EncodingFixture::EmptyFixed | EncodingFixture::EmptyLimited => (false, false, 0),
                _ => unreachable!(),
            };
            for encoding in [Encoding::Json, Encoding::Bin] {
                let loaded = load(
                    &cache_dir,
                    &Options::test_read(encoding, true),
                    &shared,
                    &clause,
                    None,
                    &Stages::new(None, std::time::Instant::now()),
                );
                let coverage = loaded.clauses[&clause].coverage;
                assert_eq!(loaded.paths.len(), 0);
                assert_eq!((coverage.complete, coverage.filtered, coverage.path_count), expected);
            }
            std::fs::remove_dir_all(&cache_dir).unwrap();
            if !matches!(mode, EncodingFixture::Impossible) {
                return;
            }
        }
        if matches!(mode, EncodingFixture::FilteredModelExceptionArm) {
            assert!(execution.error.is_none());
            let manifest: serde_json::Value =
                serde_json::from_reader(std::fs::File::open(cache_dir.join("manifest.json")).unwrap()).unwrap();
            assert_eq!(manifest["normal_paths"], 1);
            assert_eq!(manifest["model_exception_paths"], 0);
            assert_eq!(manifest["schema_version"], super::super::path_cache::CACHE_SCHEMA_VERSION);
            assert_eq!(manifest["completeness"], "complete");
            for summary in [&manifest["errors"], &data["summary"]] {
                let fields = summary.as_object().unwrap();
                assert_eq!(fields.keys().filter(|key| key.starts_with("filtered-model-exception-")).count(), 0);
            }
            let mut loaded = super::super::path_cache::load::<B64>(
                &cache_dir,
                &super::super::path_cache::Options::test_read(super::super::path_cache::Encoding::Bin, true),
                &shared,
                &clause,
                None,
                &super::super::path_cache::Stages::new(None, std::time::Instant::now()),
            );
            let restored = loaded.filter_model_exceptions(&options.filter_model_exceptions, &shared);
            assert_eq!(restored.model_exception_paths, 0);
            assert_eq!(loaded.paths.len(), 1);
            std::fs::remove_dir_all(cache_dir).unwrap();
            return;
        }
        if matches!(mode, EncodingFixture::MixedModelExceptions) {
            let filtered = filters.len();
            assert!(execution.error.is_none());
            assert_eq!(execution.summary.model_exception_paths, 3 - filtered);
            assert_eq!(execution.summary.assertion_filtered_paths, 0);
            assert_eq!(execution.summary.unfinished_paths, 0);
            assert_eq!(execution.summary.status(), "finished");
            let loaded = super::super::path_cache::load::<B64>(
                &cache_dir,
                &super::super::path_cache::Options::test_read(super::super::path_cache::Encoding::Bin, true),
                &shared,
                &clause,
                None,
                &super::super::path_cache::Stages::new(None, std::time::Instant::now()),
            );
            assert_eq!(loaded.paths.len(), 4 - filtered);
            assert_eq!(loaded.manifest.normal_paths, 1);
            assert_eq!(loaded.manifest.model_exception_paths, (3 - filtered) as u64);
            assert_eq!(loaded.manifest.completeness, "complete");
            std::fs::remove_dir_all(cache_dir).unwrap();
            return;
        }
        if matches!(mode, EncodingFixture::SailException | EncodingFixture::UnexplainedPoison) {
            use isla_lib::executor::samples::Terminal;
            let exception = matches!(mode, EncodingFixture::SailException);
            assert_eq!(execution.summary.model_exception_paths, usize::from(exception));
            assert_eq!(execution.summary.unfinished_paths, usize::from(!exception));
            assert_eq!(execution.summary.status(), if exception { "finished" } else { "partial" });
            let loaded = super::super::path_cache::load::<B64>(
                &cache_dir,
                &super::super::path_cache::Options::test_read(super::super::path_cache::Encoding::Bin, true),
                &shared,
                &clause,
                None,
                &super::super::path_cache::Stages::new(None, std::time::Instant::now()),
            );
            assert_eq!(loaded.paths.len(), usize::from(exception));
            if exception {
                assert_eq!(
                    loaded.paths[0].path.terminal,
                    Terminal::SailException { throw_location: "fixture.sail:42".into() }
                );
                assert_eq!(loaded.paths[0].path.result, Val::String("reserved".into()));
                assert_eq!(loaded.manifest.completeness, "complete");
            } else {
                assert_eq!(loaded.manifest.completeness, "partial");
            }
            std::fs::remove_dir_all(cache_dir).unwrap();
            return;
        }

        if matches!(mode, EncodingFixture::EntryGuard) {
            assert_eq!(data["summary"]["assertion-filtered-paths"], 0, "编码守卫必须在执行前排除非法载荷");
        }
        if matches!(mode, EncodingFixture::Impossible | EncodingFixture::Assertion) {
            if matches!(mode, EncodingFixture::Impossible) {
                assert_eq!(target.pre_state.get(&mstatus), Some(&Val::Bits(B64::zeros(64))));
            }
            assert!(execution.error.is_none());
            assert_eq!(data["summary"]["status"], "not-applicable");
            assert_eq!(data["summary"]["reason"], "no-encoding-in-current-config");
            assert_eq!(data["gen"].as_array().unwrap().len(), 0);
            return;
        }
        assert!(execution.error.is_none());
        let cases = data["gen"].as_array().unwrap();
        assert_eq!(
            cases.len(),
            if matches!(
                mode,
                EncodingFixture::Guard
                    | EncodingFixture::EntryGuard
                    | EncodingFixture::PartialAssembly
                    | EncodingFixture::ExecuteAs
                    | EncodingFixture::RenamedContinuation
                    | EncodingFixture::MergeExecuteAs
            ) {
                1
            } else {
                2
            }
        );
        if stage1 {
            use super::super::path_cache::{self, Encoding, Stages};
            use serde_json::json;
            let context = Context::new(Config::new());
            for format in [Encoding::Json, Encoding::Bin] {
                let loaded = path_cache::load::<B64>(
                    &cache_dir,
                    &path_cache::Options::test_read(format, true),
                    &shared,
                    &clause,
                    None,
                    &Stages::new(None, std::time::Instant::now()),
                );
                let mut words = std::collections::BTreeSet::new();
                for path in loaded.paths {
                    let mut solver = Solver::from_checkpoint(&context, path.checkpoint);
                    assert!(solver.check_sat(source).is_sat().unwrap());
                    let mut model = Model::new(&solver);
                    let sample = path.path.materialize(&mut model, &shared, "fork", path.signature, None).unwrap();
                    let encoding = sample.pre_registers["$encoding"]["bits"].as_str().unwrap();
                    let (word, bytes) = match encoding {
                        "0000000010000101" => (0x0085u32, 2),
                        "00000000000100001000000010010011" => (0x00108093, 4),
                        _ => panic!("意外的入口编码 {encoding}"),
                    };
                    let concrete_bytes = word.to_le_bytes();
                    assert!(words.insert(concrete_bytes[..bytes].to_vec()));
                    let sequential = 0x80001000u64 + bytes as u64;
                    assert_eq!(sample.pre_registers["PC"], json!({"bits": format!("{:064b}", 0x80001000u64)}));
                    assert_eq!(sample.pre_registers["nextPC"], json!({"bits": format!("{sequential:064b}")}));
                    assert_eq!(sample.pre_registers["$instruction"]["ctor"], zencode::decode(&clause));
                    if matches!(mode, EncodingFixture::ExecuteAs) {
                        assert_eq!(
                            sample.post_registers["x1"],
                            json!({"bits": "0000000000000000000000000000000010000000000000000001000000000010"})
                        );
                        assert_eq!(sample.checks.written_registers, ["mstatus".into(), "x1".into()].into());
                        assert_eq!(
                            sample.checks.preserved_registers,
                            ["PC".into(), "nextPC".into(), "x2".into()].into()
                        );
                    } else {
                        assert!(sample.checks.preserved_registers.contains("PC"));
                    }
                }
                let expected = if matches!(mode, EncodingFixture::Compressed) {
                    [vec![0x85, 0x00], vec![0x93, 0x80, 0x10, 0x00]].into()
                } else {
                    [vec![0x85, 0x00]].into()
                };
                assert_eq!(words, expected);
            }
            std::fs::remove_dir_all(&cache_dir).unwrap();
        }
        let mut encodings = std::collections::BTreeSet::new();
        for case in cases {
            if matches!(mode, EncodingFixture::MergeExecuteAs) {
                assert_eq!(case["merge_enumeration"]["counted_paths"], 2, "续执行完成后必须在新收集流程中保留枚举结果");
                assert_eq!(
                    case["merge_enumeration"]["guard_records"].as_array().unwrap().len(),
                    2,
                    "续执行必须保留前后两段各自的合并历史"
                );
            }
            let bits = |field| {
                let text = case[field][register].as_str().unwrap();
                u64::from_str_radix(&text.split_once("'h").unwrap().1.replace('_', ""), 16).unwrap()
            };
            let pre = bits("isa-state-complete");
            let post = bits("isa-state-post");
            if renamed {
                assert_eq!(pre & 0xf, 5);
            }
            let written_bits = (1 << 63)
                | if matches!(
                    mode,
                    EncodingFixture::ExecuteAs | EncodingFixture::RenamedContinuation | EncodingFixture::MergeExecuteAs
                ) {
                    1 << 62
                } else {
                    0
                };
            assert_eq!(post, pre ^ written_bits, "前后态必须包含全部 ExecuteAs 阶段的状态修改");
            let expected_return = Val::<B64>::Ctor(retire, Box::new(Val::Bits(B64::new(post, 64))));
            assert_eq!(case["ret_val"], expected_return.to_str(&shared), "返回值必须与编码分支的后态使用同一模型");
            let encoding = case["test-ins-encdec"].as_str().unwrap();
            if !matches!(mode, EncodingFixture::ExecuteAs) {
                if encoding.starts_with("16'") {
                    assert_eq!(pre & 0x600, 0x400);
                } else {
                    assert_ne!(pre & 0x200, 0);
                }
            }
            encodings.insert(encoding.to_string());
        }
        assert_eq!(encodings.len(), cases.len());
        if matches!(mode, EncodingFixture::Split | EncodingFixture::Compressed) {
            let signatures = cases.iter().map(|case| case["path-signature"].as_u64().unwrap()).collect::<HashSet<_>>();
            assert_eq!(signatures.len(), cases.len(), "独立编码入口必须拥有不同路径签名");
        }
    }

    #[test]
    fn shared_entry_counts_every_deterministic_execution_error() {
        check_encoding_fixture(EncodingFixture::EntryError);
    }

    #[test]
    fn collector_rejects_unsatisfiable_prestate_instead_of_not_applicable() {
        check_encoding_fixture(EncodingFixture::ContradictoryPrestate);
    }

    #[test]
    fn collector_applies_encoding_guard_before_execute() {
        check_encoding_fixture(EncodingFixture::EntryGuard);
    }

    #[test]
    fn collector_filters_only_configured_model_exceptions() {
        for filters in [vec![], vec!["Error_internal_error", "Error_reserved_behavior"], vec!["Error_not_implemented"]]
        {
            check_encoding_fixture_with_filter(EncodingFixture::MixedModelExceptions, false, &filters);
        }
    }

    #[test]
    fn collector_keeps_only_the_normal_arm() {
        check_encoding_fixture_with_filter(
            EncodingFixture::FilteredModelExceptionArm,
            false,
            &["Error_internal_error"],
        );
    }

    #[test]
    fn collector_saves_sail_exception_as_complete_typed_terminal() {
        check_encoding_fixture(EncodingFixture::SailException);
    }

    #[test]
    fn ladder_store_collector_preserves_normal_poststate() {
        check_encoding_fixture_for_clause(EncodingFixture::Guard, true);
    }

    #[test]
    fn ladder_store_collector_saves_typed_exception() {
        check_encoding_fixture_for_clause(EncodingFixture::SailException, true);
    }

    #[test]
    fn ladder_store_collector_keeps_unexplained_poison_incomplete() {
        check_encoding_fixture_for_clause(EncodingFixture::UnexplainedPoison, true);
    }

    #[test]
    fn collector_keeps_unexplained_poison_as_incomplete_error() {
        check_encoding_fixture(EncodingFixture::UnexplainedPoison);
    }

    #[test]
    fn collector_keeps_enumeration_through_execute_as() {
        check_encoding_fixture(EncodingFixture::MergeExecuteAs);
    }

    #[test]
    fn collector_executes_execute_as_payload_without_resetting_state() {
        check_encoding_fixture(EncodingFixture::ExecuteAs);
    }

    #[test]
    fn collector_decodes_fixed_compressed_at_the_sequential_pc() {
        check_encoding_fixture_with_inputs(
            EncodingFixture::ExecuteAs,
            false,
            &[],
            Some(FixedInstruction { bits: 0x0085, width: 16 }),
        );
    }

    #[test]
    fn collector_executes_renamed_continuation_without_resetting_state() {
        check_encoding_fixture(EncodingFixture::RenamedContinuation);
    }

    #[test]
    fn collector_finds_encodable_alternative_pre_state() {
        check_encoding_fixture(EncodingFixture::Guard);
    }
    #[test]
    fn collector_preserves_multiple_symbolic_encodings() {
        check_encoding_fixture(EncodingFixture::Split);
    }
    #[test]
    fn collector_uses_compressed_only_in_normal_rejection_domain() {
        check_encoding_fixture(EncodingFixture::Compressed);
    }
    #[test]
    fn collector_keeps_other_encodings_after_assembly_rejection() {
        check_encoding_fixture(EncodingFixture::PartialAssembly);
    }

    #[test]
    fn collector_reports_empty_encoding_domain_as_not_applicable() {
        check_encoding_fixture(EncodingFixture::Impossible);
    }
    #[test]
    fn collector_empty_clause_records_restrictions_after_roundtrip() {
        check_encoding_fixture_with_filter(EncodingFixture::AllFiltered, false, &["Error_internal_error"]);
        check_encoding_fixture(EncodingFixture::EmptyFixed);
        check_encoding_fixture(EncodingFixture::EmptyLimited);
    }
    #[test]
    fn collector_reports_dead_encoder_domain_as_not_applicable() {
        check_encoding_fixture(EncodingFixture::Assertion);
    }

    #[test]
    fn collector_concretizes_wide_vector_pre_and_post_state() {
        use super::super::target::{PreStateCtx, Target};

        struct VectorTarget {
            pre_state: PreStateCtx<B129>,
        }
        impl Target<B129> for VectorTarget {
            fn instruction_union(&self) -> &'static str {
                "zTestInstruction"
            }
            fn assembly_function(&self) -> &'static str {
                "zTestAssembly"
            }
            fn instruction_codecs(&self) -> &'static [InstructionCodec] {
                INSTRUCTION_CODECS
            }
            fn execution_function(&self, symtab: &Symtab) -> Option<Name> {
                super::super::target::riscv::execution::entry(symtab)
            }
            fn arch_name(&self) -> &'static str {
                "riscv"
            }
            fn xlen_name(&self) -> &'static str {
                "rv64"
            }
            fn xlen(&self) -> &'static str {
                "64"
            }
            fn register_bit_width(&self, name: &str, lets: &Bindings<B129>, symtab: &Symtab) -> Option<u32> {
                assert_eq!(name, "vec_reg0");
                let value = &lets[&symtab.lookup("zslot_width")];
                let UVal::Init(Val::I64(width)) = value else { panic!("缺少槽位宽度") };
                Some(u32::try_from(*width).unwrap())
            }
            fn constrain_pre_state<'ir>(
                &mut self,
                lets: &Bindings<'ir, B129>,
                shared: &SharedState<'ir, B129>,
                solver: &mut Solver<B129>,
            ) -> Result<(), ExecError> {
                let width = self.register_bit_width("vec_reg0", lets, &shared.symtab).unwrap();
                let mut bits = vec![false; width as usize];
                bits[1] = true;
                bits[4] = true;
                bits[width as usize - 1] = true;
                let value = self.pre_state.get_from_str("vec_reg0", &shared.symtab).unwrap();
                solver.assert_eq(isla_lib::primop_util::smt_value(value, SourceLoc::unknown())?, Exp::Bits(bits));
                Ok(())
            }
            fn reg_list(&self) -> Vec<String> {
                vec!["vec_reg0".to_string()]
            }
            fn pre_state(&self) -> &PreStateCtx<B129> {
                &self.pre_state
            }
            fn pre_state_mut(&mut self) -> &mut PreStateCtx<B129> {
                &mut self.pre_state
            }
        }

        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        for (width, expected_pre, expected_post) in [
            (128, "128'h8000_0000_0000_0000_0000_0000_0000_0012", "128'h7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffed"),
            (129, "129'h1_0000_0000_0000_0000_0000_0000_0000_0012", "129'h0_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffed"),
            (256, "256'h8000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0012", "256'h7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffed"),
            (512, "512'h8000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0012", "512'h7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_ffed"),
        ] {
            let mut symtab = Symtab::new();
            let instruction = symtab.intern("zTestInstruction");
            let result = symtab.intern("zExecutionResult");
            let clause = format!("zWIDE_STATE_{}_{}", std::process::id(), width);
            let requested = symtab.intern(&clause);
            let retire = symtab.intern("zRetire_Success");
            let assembly = symtab.intern("zTestAssembly");
            let encoder = symtab.intern("zencdec_forwards");
            let execute = symtab.intern("zexecute");
            let argument = symtab.intern("zargument");
            let vector_reg = symtab.intern("zvec_reg0");
            let slot_width = symtab.intern("zslot_width");
            let info = SourceLoc::unknown();
            let mut defs = vec![
                Def::Register(vector_reg, Ty::AnyBits, vec![]),
                Def::Union(instruction, vec![(requested, Ty::Unit)]),
                Def::Union(result, vec![(retire, Ty::Unit)]),
                Def::Val(execute, vec![Ty::Union(instruction)], Ty::Union(result)),
                Def::Fn(
                    execute,
                    vec![argument],
                    vec![
                        Instr::PrimopUnary(
                            Loc::Id(vector_reg),
                            isla_lib::primop::unary_primops::<B129>()["not_bits"],
                            isla_lib::ir::Exp::Id(vector_reg),
                            info,
                        ),
                        Instr::Call(Loc::Id(RETURN), false, retire, vec![isla_lib::ir::Exp::Unit], info),
                        Instr::End,
                    ],
                ),
                Def::Val(assembly, vec![Ty::Union(instruction)], Ty::String),
                Def::Fn(
                    assembly,
                    vec![argument],
                    vec![Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::String("wide".to_string()), info), Instr::End],
                ),
                Def::Val(encoder, vec![Ty::Union(instruction)], Ty::Bits(32)),
                Def::Fn(
                    encoder,
                    vec![argument],
                    vec![Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::Bits(B64::new(0x13, 32)), info), Instr::End],
                ),
            ];
            add_fixture_decoders(&mut symtab, &mut defs, instruction, requested);
            let shared_state = SharedState::new(
                symtab,
                &defs,
                IRTypeInfo::new(&defs),
                HashSet::new(),
                HashSet::new(),
                HashSet::new(),
                vec![],
                vec![],
                vec![],
            );
            let mut regs = RegisterBindings::new();
            regs.insert(vector_reg, false, UVal::Uninit(&Ty::AnyBits));
            let mut lets = Bindings::default();
            lets.insert(slot_width, UVal::Init(Val::I64(i64::from(width))));
            let mut target = VectorTarget { pre_state: PreStateCtx::new() };
            let outcome = run_symbolic_execute_with_target(
                &mut target,
                &clause,
                &shared_state,
                &regs,
                &lets,
                None,
                1,
                None,
                None,
                &ExecutionOptions::default(),
                None,
                &FixedSolveInputs::default(),
                None,
                None,
                None,
                &super::super::samples::SampleSession::new(&Default::default(), None).unwrap(),
            )
            .unwrap();
            let json = batch_json(&outcome);
            assert_eq!(json["gen"].as_array().unwrap().len(), 1, "宽度{width}不能静默丢掉完成路径");
            assert_eq!(json["gen"][0]["isa-state-complete"], serde_json::json!({"vec_reg0": expected_pre}));
            assert_eq!(json["gen"][0]["isa-state-post"], serde_json::json!({"vec_reg0": expected_post}));
            assert_eq!(json["gen"][0]["test-ins-encdec"], "32'h0000_0013");
        }
    }

    #[test]
    fn collector_preserves_constrained_fs_vs_and_encoding_output() {
        use super::super::target::{PreStateCtx, Target};

        // 仅用于测试的目标：在真实 setup_pre_state 中约束 mstatus，走完整 collector。
        struct ConstrainedTarget {
            pre_state: PreStateCtx<B64>,
            expected: Option<B64>,
        }
        impl Target<B64> for ConstrainedTarget {
            fn instruction_union(&self) -> &'static str {
                "zTestInstruction"
            }
            fn assembly_function(&self) -> &'static str {
                "zTestAssembly"
            }
            fn instruction_codecs(&self) -> &'static [InstructionCodec] {
                INSTRUCTION_CODECS
            }
            fn witness_preference(&self, instruction: &str, symtab: &Symtab) -> Result<Option<Exp<Sym>>, ExecError> {
                super::super::target::riscv::execution::witness_preference(&self.pre_state, instruction, symtab)
            }
            fn execution_function(&self, symtab: &Symtab) -> Option<Name> {
                super::super::target::riscv::execution::entry(symtab)
            }
            fn arch_name(&self) -> &'static str {
                "riscv"
            }
            fn xlen_name(&self) -> &'static str {
                "rv64"
            }
            fn xlen(&self) -> &'static str {
                "64"
            }
            fn reg_list(&self) -> Vec<String> {
                vec!["mstatus".to_string()]
            }
            fn pre_state(&self) -> &PreStateCtx<B64> {
                &self.pre_state
            }
            fn pre_state_mut(&mut self) -> &mut PreStateCtx<B64> {
                &mut self.pre_state
            }
            fn constrain_pre_state<'ir>(
                &mut self,
                lets: &Bindings<'ir, B64>,
                shared_state: &SharedState<'ir, B64>,
                solver: &mut Solver<B64>,
            ) -> Result<(), ExecError> {
                let _ = lets;
                let Some(Val::Symbolic(bits)) = self.pre_state.get_from_str("mstatus", &shared_state.symtab) else {
                    panic!("测试初态必须是符号值");
                };
                if let Some(expected) = self.expected {
                    solver.assert_eq(smtlib::Exp::Var(*bits), smtlib::Exp::Bits64(expected));
                }
                Ok(())
            }
        }

        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let instruction = symtab.intern("zTestInstruction");
        let result = symtab.intern("zExecutionResult");
        // 官方浮点clause触发真实collector中的见证偏好，不直接调用生产helper。
        let clause = "zF_BIN_RM_TYPE_S".to_string();
        let requested = symtab.intern(&clause);
        let retire = symtab.intern("zRetire_Success");
        let assembly = symtab.intern("zTestAssembly");
        let encoder = symtab.intern("zencdec_forwards");
        let execute = symtab.intern("zexecute");
        let argument = symtab.intern("zargument");
        let mstatus = symtab.intern("zmstatus");
        let info = SourceLoc::unknown();
        let mut defs = vec![
            Def::Register(mstatus, Ty::Bits(64), vec![]),
            Def::Union(instruction, vec![(requested, Ty::Unit)]),
            Def::Union(result, vec![(retire, Ty::Unit)]),
            Def::Val(execute, vec![Ty::Union(instruction)], Ty::Union(result)),
            Def::Fn(
                execute,
                vec![argument],
                vec![Instr::Call(Loc::Id(RETURN), false, retire, vec![isla_lib::ir::Exp::Unit], info), Instr::End],
            ),
            Def::Val(assembly, vec![Ty::Union(instruction)], Ty::String),
            Def::Fn(
                assembly,
                vec![argument],
                vec![Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::String("test".to_string()), info), Instr::End],
            ),
            Def::Val(encoder, vec![Ty::Union(instruction)], Ty::Bits(32)),
            Def::Fn(
                encoder,
                vec![argument],
                vec![Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::Bits(B64::new(0x53, 32)), info), Instr::End],
            ),
        ];
        add_fixture_decoders(&mut symtab, &mut defs, instruction, requested);
        let shared_state = SharedState::new(
            symtab,
            &defs,
            IRTypeInfo::new(&defs),
            HashSet::new(),
            HashSet::new(),
            HashSet::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let mut regs = RegisterBindings::new();
        regs.insert(mstatus, false, UVal::Init(Val::Bits(B64::zeros(64))));
        let cases = (0..4_u64)
            .flat_map(|fs| (0..4_u64).map(move |vs| Some(B64::new((fs << 13) | (vs << 9) | 0x80, 64))))
            .chain(std::iter::once(None));
        for expected in cases {
            let mut target = ConstrainedTarget { pre_state: PreStateCtx::new(), expected };
            let outcome = run_symbolic_execute_with_target(
                &mut target,
                &clause,
                &shared_state,
                &regs,
                &Bindings::default(),
                None,
                1,
                None,
                None,
                &ExecutionOptions::default(),
                None,
                &FixedSolveInputs::default(),
                None,
                None,
                None,
                &super::super::samples::SampleSession::new(&Default::default(), None).unwrap(),
            )
            .unwrap_or_else(|error| panic!("mstatus={expected:?} 的已满足路径不能被具体化改坏: {error}"));
            let json = batch_json(&outcome);
            assert!(json["summary"]["model-coverage"] == "not-measured");
            assert!(json.get("terminals").is_none());
            assert_eq!(json["gen"].as_array().unwrap().len(), 1);
            if let Some(expected) = expected {
                assert_eq!(
                    json["gen"][0]["isa-state"]["mstatus"],
                    format!("64'h0000_0000_0000_{:04x}", expected.lower_u64())
                );
            } else {
                let value = json["gen"][0]["isa-state"]["mstatus"].as_str().unwrap();
                let bits = u64::from_str_radix(&value.split("'h").nth(1).unwrap().replace('_', ""), 16).unwrap();
                assert_eq!((bits >> 13) & 3, 3);
                assert_eq!((bits >> 9) & 3, 3);
            }
            assert_eq!(json["gen"][0]["test-ins-encdec"], "32'h0000_0053");
            assert!(json["gen"][0].get("case-id").is_none());
            assert!(json["gen"][0]["path-signature"].is_u64());
            assert_eq!(json["gen"][0]["isa-state-complete"]["mstatus"], json["gen"][0]["isa-state"]["mstatus"]);
            assert_eq!(json["gen"][0]["isa-state-post"], json["gen"][0]["isa-state-complete"]);
        }
    }

    #[test]
    fn collector_preserves_finished_results_and_concretization_failures() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        // 用最小 IR 经过真实 collector、具体化、JSON 和 trace；结果名称不能成为输入筛选条件。
        for (index, (result_name, fail_assembly, suppress, mode)) in [
            ("Retire_Success", false, false, "finished"),
            ("Illegal_Instruction", false, false, "finished"),
            ("Memory_Exception", false, false, "finished"),
            ("Enter_Wait", false, false, "finished"),
            ("Trap", false, false, "finished"),
            ("Virtual_Instruction", false, false, "finished"),
            ("Memory_Exception", true, false, "finished"),
            ("Enter_Wait", false, true, "finished"),
            ("Memory_Exception", false, false, "assertion"),
            ("Memory_Exception", false, false, "exit"),
            ("Memory_Exception", false, false, "sampled"),
        ]
        .into_iter()
        .enumerate()
        {
            let clause = format!("zCATALOG_RESULT_{}_{}", std::process::id(), index);
            let mut symtab = Symtab::new();
            let instruction = symtab.intern(super::super::target::RV64::<B64>::default().instruction_union());
            let result = symtab.intern("zExecutionResult");
            let requested = symtab.intern(&clause);
            let returned_name = zencode::encode(result_name);
            let returned = symtab.intern(&returned_name);
            let execute = symtab.intern("zexecute");
            let assembly = symtab.intern(super::super::target::RV64::<B64>::default().assembly_function());
            let encoder = symtab.intern("zencdec_forwards");
            let argument = symtab.intern("zargument");
            let fork = symtab.intern("zfork");
            let info = SourceLoc::unknown();
            let mut defs = vec![
                Def::Union(instruction, vec![(requested, Ty::Unit)]),
                Def::Union(result, vec![(returned, Ty::Unit)]),
                Def::Val(execute, vec![Ty::Union(instruction)], Ty::Union(result)),
                Def::Fn(
                    execute,
                    vec![argument],
                    vec![
                        Instr::Decl(fork, Ty::Bool, info),
                        Instr::Jump(isla_lib::ir::Exp::Id(fork), 2, info),
                        match mode {
                            "assertion" => Instr::Exit(ExitCause::AssertionFailure, info),
                            "exit" => Instr::Exit(ExitCause::Explicit, info),
                            _ => Instr::Call(Loc::Id(RETURN), false, returned, vec![isla_lib::ir::Exp::Unit], info),
                        },
                        Instr::End,
                    ],
                ),
                Def::Val(assembly, vec![Ty::Union(instruction)], Ty::String),
                Def::Fn(
                    assembly,
                    vec![argument],
                    if fail_assembly {
                        vec![Instr::Exit(ExitCause::AssertionFailure, info)]
                    } else {
                        vec![
                            Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::String("trace-test".to_string()), info),
                            Instr::End,
                        ]
                    },
                ),
                Def::Val(encoder, vec![Ty::Union(instruction)], Ty::Bits(32)),
                Def::Fn(
                    encoder,
                    vec![argument],
                    vec![Instr::Copy(Loc::Id(RETURN), isla_lib::ir::Exp::Bits(B64::new(0x13, 32)), info), Instr::End],
                ),
            ];
            add_fixture_decoders(&mut symtab, &mut defs, instruction, requested);
            let shared_state = SharedState::new(
                symtab,
                &defs,
                IRTypeInfo::new(&defs),
                HashSet::new(),
                HashSet::new(),
                HashSet::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            );
            let trace_path = std::env::temp_dir().join(format!("{clause}.trace"));
            #[cfg(feature = "tracetool")]
            {
                shared_state.trace.set_path(Some(trace_path.clone()));
                shared_state.trace.write_branch_sites(&shared_state);
            }
            let mut target = super::super::target::RV64::<B64>::default();
            let mut limits = ExecutionOptions::default();
            limits.limits.max_forks_per_branch = (mode == "sampled").then_some(0);
            limits.limits.on_limit_reached = Some(LimitBehavior::Concretize);
            let outcome = run_symbolic_execute_with_target(
                &mut target,
                &clause,
                &shared_state,
                &RegisterBindings::new(),
                &Bindings::default(),
                None,
                1,
                None,
                None,
                &limits,
                suppress.then(|| CaseQuota { per_class: BTreeMap::from([(result_name.to_string(), 0)]) }),
                &FixedSolveInputs::default(),
                None,
                None,
                None,
                &super::super::samples::SampleSession::new(&Default::default(), None).unwrap(),
            );
            let outcome = outcome.unwrap();
            let json = batch_json(&outcome);
            // 执行阶段的断言过滤和采样保持；mapping 错误必须成为求解失败。
            if fail_assembly {
                assert!(matches!(outcome.error, Some(ExecError::NoModel)), "{result_name}/{mode}");
            } else {
                assert!(outcome.error.is_none(), "{result_name}/{mode}");
            }
            assert_eq!(json["summary"]["assertion-filtered-paths"], 0, "{result_name}/{mode}");
            let total = if mode == "sampled" { 1 } else { 2 };
            if mode == "sampled" || suppress || fail_assembly {
                assert_eq!(json["summary"]["status"], "partial", "{result_name}/{mode}");
            }
            assert!(json["summary"]["model-coverage"] == "not-measured");
            assert!(json.get("terminals").is_none());
            let emitted = !fail_assembly && !suppress && matches!(mode, "finished" | "sampled");
            assert_eq!(json["gen"].as_array().unwrap().len(), total * usize::from(emitted));
            for item in json["gen"].as_array().unwrap() {
                assert_eq!(item["ret_val"], format!("{result_name}(())"));
                assert_eq!(item["test-ins-encdec"], "32'h0000_0013");
                assert!(item.get("case-id").is_none());
                assert!(item["path-signature"].is_u64());
            }
            #[cfg(feature = "tracetool")]
            {
                shared_state.trace.dump();
                let trace = std::fs::read_to_string(&trace_path).unwrap();
                if mode == "assertion" {
                    assert!(!trace.contains("path_signature:"), "保持原 Assertion 不提交路径 trace 的策略");
                } else {
                    assert_eq!(trace.matches("path_signature:").count(), total);
                    for item in json["gen"].as_array().unwrap() {
                        assert!(trace.contains(&format!("path_signature: {}", item["path-signature"])));
                    }
                }
                std::fs::remove_file(&trace_path).unwrap();
            }
            #[cfg(not(feature = "tracetool"))]
            drop(trace_path);
        }
    }

    #[test]
    fn collect_symbolic_vars_sorts_struct_fields_by_name() {
        let mut fields = StructFields::<B64>::with_capacity(3);
        fields.insert(Name::from_u32(3), Val::Symbolic(Sym::from_u32(30)));
        fields.insert(Name::from_u32(1), Val::Symbolic(Sym::from_u32(10)));
        fields.insert(Name::from_u32(2), Val::Symbolic(Sym::from_u32(20)));
        let value = Val::Struct(fields);
        let mut symbols = Vec::new();

        collect_symbolic_vars(&value, &mut symbols);

        assert_eq!(
            symbols,
            vec![Sym::from_u32(10), Sym::from_u32(20), Sym::from_u32(30)],
            "结构体字段的插入顺序不得影响有限域候选的序号"
        );
    }

    #[test]
    fn diversify_unconstrained_finite_domains_diversifies_bool_and_bitvectors() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let boolean = solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, SourceLoc::unknown());
        let bits = solver.declare_const(isla_lib::smt::smtlib::Ty::BitVec(5), SourceLoc::unknown());
        let args = [Val::Symbolic(boolean), Val::Symbolic(bits)];
        let shared_state = SharedState::empty(Symtab::new());
        let signature = 0x5a31_7c9d_f024_6be8;

        diversify_unconstrained_finite_domains(&args, signature, &shared_state, &mut solver)
            .expect("有限域候选必须能钉住未约束的布尔值和位向量");

        assert_eq!(solver.check_sat(SourceLoc::unknown()), isla_lib::smt::SmtResult::Sat);
        let mut model = Model::new(&solver);
        assert_eq!(
            model.get_var(boolean).unwrap().unwrap_exp(),
            isla_lib::smt::smtlib::Exp::Bool(splitmix64(signature) & 1 == 1)
        );
        assert_eq!(model.get_var(bits).unwrap().unwrap_exp(), bitvector_candidate(signature ^ 1, 5));
    }

    #[test]
    fn diversify_unconstrained_finite_domains_diversifies_wide_bitvectors() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B129>::new(&context);
        let bits = solver.declare_const(isla_lib::smt::smtlib::Ty::BitVec(65), SourceLoc::unknown());
        let args = [Val::Symbolic(bits)];
        let shared_state = SharedState::empty(Symtab::new());
        let signature = 0xf126_dab7_0c49_5e83;

        diversify_unconstrained_finite_domains(&args, signature, &shared_state, &mut solver)
            .expect("有限域候选必须支持超过 B64 的位向量");

        assert_eq!(solver.check_sat(SourceLoc::unknown()), isla_lib::smt::SmtResult::Sat);
        let mut model = Model::new(&solver);
        let candidate = bitvector_candidate(signature, 65);
        assert_eq!(model.get_var(bits).unwrap().unwrap_exp(), candidate);

        let isla_lib::smt::smtlib::Exp::Bits(candidate_bits) = &candidate else {
            panic!("65 位候选必须使用 isla_lib::ir::Exp::Bits 表示")
        };
        let mut expected = B129::zeros(65);
        for (index, bit) in candidate_bits.iter().copied().enumerate() {
            if bit {
                expected = expected.set_slice(index as u32, B129::BIT_ONE);
            }
        }
        assert_eq!(
            model.get_val(&args[0]).expect("可由 B129 表示的宽位候选必须能具体化为 Val::Bits"),
            Val::Bits(expected)
        );
    }

    #[test]
    fn diversify_unconstrained_finite_domains_skips_non_target_smt_types() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let floating = solver.declare_const(isla_lib::smt::smtlib::Ty::Float(8, 24), SourceLoc::unknown());
        let rounding = solver.declare_const(isla_lib::smt::smtlib::Ty::RoundingMode, SourceLoc::unknown());
        let args = [Val::Symbolic(floating), Val::Symbolic(rounding)];
        let shared_state = SharedState::empty(Symtab::new());

        diversify_unconstrained_finite_domains(&args, 0, &shared_state, &mut solver)
            .expect("Float 和 RoundingMode 不属于目标有限域，必须按声明类型跳过");

        assert_eq!(solver.check_sat(SourceLoc::unknown()), isla_lib::smt::SmtResult::Sat);
    }

    #[test]
    fn diversify_unconstrained_finite_domains_preserves_constrained_fields() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let bits = solver.declare_const(isla_lib::smt::smtlib::Ty::BitVec(4), SourceLoc::unknown());
        let constrained_value = B64::new(3, 4);
        solver.assert_eq(isla_lib::smt::smtlib::Exp::Var(bits), isla_lib::smt::smtlib::Exp::Bits64(constrained_value));
        let args = [Val::Symbolic(bits)];
        let shared_state = SharedState::empty(Symtab::new());
        let signature = (0..u64::MAX)
            .find(|signature| B64::new(splitmix64(*signature) & 0xf, 4) != constrained_value)
            .expect("必须存在不等于已约束值的候选");

        diversify_unconstrained_finite_domains(&args, signature, &shared_state, &mut solver)
            .expect("候选不可满足时必须保留已有约束");

        assert_eq!(solver.check_sat(SourceLoc::unknown()), isla_lib::smt::SmtResult::Sat);
        let mut model = Model::new(&solver);
        assert_eq!(model.get_var(bits).unwrap().unwrap_exp(), isla_lib::smt::smtlib::Exp::Bits64(constrained_value));
    }

    #[test]
    fn diversify_unconstrained_finite_domains_propagates_model_errors() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let shared_state = SharedState::empty(Symtab::new());
        let args = [Val::Symbolic(Sym::from_u32(999))];

        let error = diversify_unconstrained_finite_domains(&args, 0, &shared_state, &mut solver)
            .expect_err("读取枚举模型失败必须向调用方传播");

        assert!(matches!(error, ExecError::Type(_, _)));
    }

    #[test]
    fn solve_execution_options_enables_loop_analysis_only_with_path_merging() {
        let symtab = Symtab::new();
        assert!(!ExecutionOptions::default().with_path_merging(true).path_merge.region_loop_analysis);
        assert!(solve_execution_options(&symtab, &ExecutionConfig::default()).path_merge.region_loop_analysis);
        for enabled in [false, true] {
            let config = toml::from_str::<ExecutionConfig>(&format!("[path_merge]\nenabled = {enabled}")).unwrap();
            let limits = solve_execution_options(&symtab, &config);
            assert_eq!(limits.path_merge.region_loop_analysis, enabled);
            assert_eq!(limits.path_merge.path_merging, enabled);
        }
    }

    #[test]
    fn solve_execution_options_passes_through_inline_region_limits() {
        let symtab = vext_symtab();
        let config = inline_config(
            1,
            vec![
                RegionForkLimitConfig {
                    max_forks_per_region: 0,
                    sample_bias: None,
                    region: vext_arith_region((65, 36), (65, 57)),
                },
                RegionForkLimitConfig {
                    max_forks_per_region: 0,
                    sample_bias: Some((16, true)),
                    region: vext_arith_region((181, 6), (187, 7)),
                },
            ],
        );
        let limits = solve_execution_options(&symtab, &config);

        assert_eq!(limits.limits.max_forks_per_branch, Some(1));
        assert_eq!(limits.limits.on_limit_reached, Some(LimitBehavior::Concretize));
        // 不配 `regions`：per-scope 预算必须全局生效，否则选不中没有 Sail 源码位置的分支点。
        assert_eq!(limits.limits.regions, None);
        assert!(limits.limits.branch_region_limits.is_empty());
        assert_eq!(limits.limits.region_fork_limits.len(), 2);
        // 解析出的 region 坐标 + 偏置都按配置原样传递。
        let biased = limits
            .limits
            .region_fork_limits
            .iter()
            .find(|limit| limit.sample_bias.is_some())
            .expect("应该有一条带偏置的 region");
        assert_eq!(biased.sample_bias, Some(SampleBias { denominator: 16, direction: true }));
        assert!(biased.region.selects_ir_location(SourceLoc::new(0, 181, 6, 187, 7)));
    }

    /// `regions` 过滤器不开启时，没有 Sail 源码位置（`SourceLoc::unknown`）的分支点也必须
    /// 受 per-scope 预算约束——这是 `bool_bit_forwards` 那类 IR 内部编号 jump 能被压住的前提。
    #[test]
    fn solve_execution_options_keeps_branch_budget_when_regions_filter_is_absent() {
        let symtab = vext_symtab();
        let config = inline_config(1, Vec::new());
        let limits = solve_execution_options(&symtab, &config);

        assert_eq!(limits.limits.max_forks_per_branch, Some(1));
        assert!(limits.limits.regions.is_none());
        // 不应该因为某条 region 配置选不中 unknown 位置就 panic。
        assert!(limits
            .limits
            .region_fork_limits
            .iter()
            .all(|limit| !limit.region.selects_ir_location(SourceLoc::unknown())));
    }

    /// `region_fork_limits` 解析时按文件名匹配到运行时 file 编号；坐标在配置给的范围内才命中。
    /// 这条测试用一个内联配置覆盖"命中、不命中、文件不存在"三种情况。
    #[test]
    fn solve_execution_options_region_fork_limits_match_by_source_location() {
        let symtab = vext_symtab();
        let config = inline_config(
            1,
            vec![
                RegionForkLimitConfig {
                    max_forks_per_region: 0,
                    sample_bias: None,
                    region: vext_arith_region((181, 6), (187, 7)),
                },
                RegionForkLimitConfig {
                    max_forks_per_region: 0,
                    sample_bias: None,
                    // 故意写一个 symtab 里没有的文件，解析时应该整体落空、不 panic。
                    region: SourceRegionSpec::new("not/a/real/file.sail", (1, 1), (2, 2)),
                },
            ],
        );
        let limits = solve_execution_options(&symtab, &config);
        let budgeted =
            |location| limits.limits.region_fork_limits.iter().any(|limit| limit.region.selects_ir_location(location));

        // 文件名能匹配、坐标在区间内 => 命中。
        assert!(budgeted(SourceLoc::new(0, 181, 6, 187, 7)));
        assert!(budgeted(SourceLoc::new(0, 185, 10, 186, 20)));
        // 坐标在区间外 => 不命中。
        assert!(!budgeted(SourceLoc::new(0, 180, 1, 180, 5)));
        assert!(!budgeted(SourceLoc::new(0, 188, 1, 188, 5)));
        // 别的文件 => 不命中。
        assert!(!budgeted(SourceLoc::new(1, 181, 6, 187, 7)));
        // 配置里那条不存在的文件应该被滤掉，不进 region_fork_limits。
        assert_eq!(limits.limits.region_fork_limits.len(), 1);
    }

    #[test]
    fn solve_execution_options_uses_only_the_supplied_toml_config() {
        let mut symtab = Symtab::new();
        symtab.set_files(vec![
            "extensions/V/vext_arith_insts.sail",
            "extensions/V/vext_utils_insts.sail",
            "extensions/V/vext_control.sail",
        ]);
        let config = ExecutionConfig {
            execution_limits: isla_lib::config::ExecutionLimitsConfig {
                max_forks_per_branch: Some(7),
                max_forks_per_path: Some(11),
                call_context_depth: Some(3),
                on_limit_reached: Some(LimitBehaviorConfig::Truncate),
                ..Default::default()
            },
            ..Default::default()
        };

        let limits = solve_execution_options(&symtab, &config);

        assert_eq!(limits.limits.max_forks_per_branch, Some(7));
        assert_eq!(limits.limits.max_forks_per_path, Some(11));
        assert_eq!(limits.limits.call_context_depth, Some(3));
        assert_eq!(limits.limits.on_limit_reached, Some(LimitBehavior::Truncate));
        assert!(limits.limits.regions.is_none());
        assert!(limits.limits.branch_region_limits.is_empty());
    }

    #[test]
    fn solve_execution_options_can_be_disabled_by_toml() {
        let symtab = Symtab::new();
        let config = ExecutionConfig {
            execution_limits: isla_lib::config::ExecutionLimitsConfig { enabled: Some(false), ..Default::default() },
            ..Default::default()
        };

        let limits = solve_execution_options(&symtab, &config);

        assert_eq!(limits.limits.max_forks_per_branch, None);
        assert_eq!(limits.limits.max_forks_per_path, None);
        assert!(limits.limits.regions.is_none());
    }

    #[test]
    fn solve_execution_options_without_toml_has_adaptive_merge_and_no_budgets() {
        let symtab = Symtab::new();
        let limits = solve_execution_options(&symtab, &ExecutionConfig::default());

        assert!(limits.path_merge.path_merging);
        assert_eq!(
            limits.path_merge.merge_mode(Name::from_u32(0), SourceLoc::unknown(), None),
            isla_lib::config::MergeMode::Adaptive
        );

        assert_eq!(limits.limits.max_forks_per_branch, None);
        assert_eq!(limits.limits.max_forks_per_path, None);
        assert_eq!(limits.limits.max_backjumps_per_loop, None);
        assert_eq!(limits.limits.max_path_depth, None);
        assert_eq!(limits.limits.regions, None);
        assert!(limits.limits.branch_region_limits.is_empty());
    }

    /// region 预算配置里的文件名在 symtab 中找不到时，那条 region 整体落空、不 panic；
    /// per-scope 预算不受影响。
    #[test]
    fn solve_execution_options_drops_region_limits_whose_file_is_unknown() {
        let mut symtab = Symtab::new();
        symtab.set_files(vec!["core/types.sail"]);
        let config = inline_config(
            7,
            vec![RegionForkLimitConfig {
                max_forks_per_region: 0,
                sample_bias: None,
                region: SourceRegionSpec::new("extensions/V/vext_arith_insts.sail", (181, 6), (187, 7)),
            }],
        );
        let limits = solve_execution_options(&symtab, &config);

        // per-scope 预算照常生效。
        assert_eq!(limits.limits.max_forks_per_branch, Some(7));
        // region 预算因文件名解析不到而落空。
        assert!(limits.limits.region_fork_limits.is_empty());
    }

    #[test]
    fn solve_execution_options_missing_configured_region_keeps_path_limits_only() {
        let mut symtab = Symtab::new();
        symtab.set_files(vec!["core/types.sail"]);
        let config = ExecutionConfig {
            execution_limits: isla_lib::config::ExecutionLimitsConfig {
                max_forks_per_branch: Some(7),
                max_forks_per_path: Some(11),
                regions: Some(vec![isla_lib::config::LimitRegionConfig::LimitFilter(SourceRegionSpec::new(
                    "extensions/V/vext_arith_insts.sail",
                    (186, 6),
                    (192, 7),
                ))]),
                ..Default::default()
            },
            ..Default::default()
        };

        let limits = solve_execution_options(&symtab, &config);

        assert_eq!(limits.limits.max_forks_per_branch, Some(7));
        assert_eq!(limits.limits.max_forks_per_path, Some(11));
        assert_eq!(limits.limits.regions, Some(Vec::new()));
    }

    #[test]
    fn unfinished_path_collection_skips_dead_paths() {
        assert!(!should_collect_unfinished_path::<B64>(&Run::Dead));
        assert!(should_collect_unfinished_path::<B64>(&Run::Exit));
        assert!(should_collect_unfinished_path::<B64>(&Run::Suspended));
    }

    // ===== 访存事件执行顺序及前后态内存具体化 =====

    fn read_mem_event(address: u64, bytes: u32, value: u64) -> Event<B64> {
        Event::ReadMem {
            value: Val::Bits(B64::new(value, 8 * bytes)),
            read_kind: Val::Unit,
            address: Val::Bits(B64::new(address, 64)),
            bytes,
            tag_value: None,
            opts: ReadOpts::default(),
            region: "default",
        }
    }

    fn write_mem_event(address: u64, bytes: u32, data: u64) -> Event<B64> {
        Event::WriteMem {
            value: Sym::from_u32(4242),
            write_kind: Val::Unit,
            address: Val::Bits(B64::new(address, 64)),
            data: Val::Bits(B64::new(data, 8 * bytes)),
            bytes,
            tag_value: None,
            opts: WriteOpts::default(),
            region: "default",
        }
    }

    #[test]
    fn memory_witness_is_atomic_and_preserves_unobserved_write_first_prestate() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let write_result = solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, SourceLoc::unknown());
        let shared_state = SharedState::empty(Symtab::new());
        assert_eq!(solver.check_sat(SourceLoc::unknown()), isla_lib::smt::SmtResult::Sat);
        let mut model = Model::new(&solver);
        model.set_complete_model(true);
        let mut write = write_mem_event(0x100, 1, 0x12);
        if let Event::WriteMem { value, .. } = &mut write {
            *value = write_result;
        }
        let (events, pre, post) = materialize_memory_witness(
            &super::super::target::RV64::default(),
            &[(write, None)],
            &mut model,
            &shared_state,
        )
        .unwrap();
        assert_eq!(events.len(), 1);
        assert_eq!(pre.len(), 1);
        assert_eq!(pre[0].value, None);
        assert!(post[0].value.is_some());
        let mut invalid_read = read_mem_event(0x100, 1, 0x12);
        if let Event::ReadMem { address, .. } = &mut invalid_read {
            *address = Val::Symbolic(Sym::from_u32(999));
        }
        assert!(materialize_memory_witness(
            &super::super::target::RV64::default(),
            &[(invalid_read, None)],
            &mut model,
            &shared_state
        )
        .is_err());
    }

    /// 轨迹是逆时间序（smt.rs Trace::to_vec 先最新段、段内反向），
    /// 收集层必须整体反转恢复真实执行顺序；本用例跨两个轨迹段（中间夹 checkpoint）。
    #[test]
    fn memory_events_chronological_跨段恢复执行顺序() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        solver.add_event(read_mem_event(0x100, 4, 0xAABBCCDD));
        // 模拟一次 fork 产生的 checkpoint：当前 head 段化进 tail，轨迹跨两段
        let _ = isla_lib::smt::checkpoint(&mut solver);
        solver.add_event(write_mem_event(0x200, 4, 0x11223344));

        let events = memory_events_chronological(solver.trace());

        assert_eq!(events.len(), 2, "只应返回访存事件");
        assert!(matches!(events[0], Event::ReadMem { .. }), "先发生的读应排在最前");
        assert!(matches!(events[1], Event::WriteMem { .. }), "后发生的写应排在最后");
    }

    #[test]
    fn memory_events_chronological_段内恢复执行顺序() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        solver.add_event(read_mem_event(0x100, 4, 0xAABBCCDD));
        solver.add_event(write_mem_event(0x100, 4, 0x11223344));

        let events = memory_events_chronological(solver.trace());

        assert_eq!(events.len(), 2);
        assert!(matches!(events[0], Event::ReadMem { .. }), "同一 head 段内也要按发生顺序");
        assert!(matches!(events[1], Event::WriteMem { .. }));
    }

    #[test]
    fn 真实memory回调事件可物化普通假返回写的前后态() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        use isla_lib::memory::Memory;
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut memory = Memory::<B64>::new();
        isla_lib::memory::install_seq_memory(&mut memory, 64, &mut solver, true);
        let address = Val::Bits(B64::new(0x8000_1000, 64));
        let before =
            memory.read(Val::Unit, address.clone(), Val::I128(1), &mut solver, false, ReadOpts::default()).unwrap();
        let Val::Symbolic(before_sym) = before else { panic!("初始读应为符号值") };
        solver.assert_eq(Exp::Var(before_sym), Exp::Bits64(B64::new(0x11, 8)));
        let write = memory
            .write(Val::Unit, address.clone(), Val::Bits(B64::new(0xA5, 8)), &mut solver, None, WriteOpts::default())
            .unwrap();
        let Val::Symbolic(write_sym) = write else { panic!("写结果应为符号Bool") };
        solver.add(isla_lib::smt::smtlib::Def::Assert(Exp::Not(Box::new(Exp::Var(write_sym)))));
        let after = memory.read(Val::Unit, address, Val::I128(1), &mut solver, false, ReadOpts::default()).unwrap();
        assert_eq!(after, Val::Bits(B64::new(0xA5, 8)), "写后直接读到写入的具体字节");

        assert_eq!(solver.check_sat(SourceLoc::unknown()), isla_lib::smt::SmtResult::Sat);
        let trace = memory_events_chronological(solver.trace());
        assert_eq!(trace.len(), 3);
        assert!(matches!(trace[0], Event::ReadMem { .. }));
        assert!(matches!(trace[1], Event::WriteMem { .. }));
        assert!(matches!(trace[2], Event::ReadMem { value, .. } if value == &after));
        let mut model = Model::new(&solver);
        let accesses: Vec<_> = trace
            .into_iter()
            .map(|event| match event {
                Event::ReadMem { value, address, bytes, .. } => concretize_replay_access(
                    true,
                    false,
                    None,
                    value,
                    address,
                    *bytes,
                    &mut model,
                    MemoryByteOrder::Little,
                )
                .unwrap(),
                Event::WriteMem { address, data, bytes, opts, .. } => concretize_replay_access(
                    false,
                    opts.is_exclusive(),
                    None,
                    data,
                    address,
                    *bytes,
                    &mut model,
                    MemoryByteOrder::Little,
                )
                .unwrap(),
                other => panic!("非访存事件: {:?}", other),
            })
            .collect();
        let replay = replay_memory(64, &accesses);
        assert_eq!(replay.pre, BTreeMap::from([(0x8000_1000, Some(0x11))]));
        assert_eq!(replay.post, BTreeMap::from([(0x8000_1000, Some(0xA5))]));
        assert_eq!(replay.unknown_components, 0);
        let shared_state: SharedState<B64> = SharedState::empty(Symtab::new());
        let spans = memory_spans_json(&replay.post, &shared_state, 64, MemoryByteOrder::Little);
        assert_eq!(spans.len(), 1);
        assert_eq!(spans[0].value.as_deref(), Some("8'ha5"));
    }

    fn replay_access(is_read: bool, address: Option<u64>, bytes: u32, payload: Option<Vec<u8>>) -> ReplayAccess {
        ReplayAccess { is_read, is_exclusive: false, write_success: None, address, bytes, payload }
    }

    #[test]
    fn replay_memory_先读后写() {
        let replay = replay_memory(
            64,
            &[
                replay_access(true, Some(0x100), 4, Some(vec![0xDD, 0xCC, 0xBB, 0xAA])),
                replay_access(false, Some(0x100), 4, Some(vec![0x44, 0x33, 0x22, 0x11])),
            ],
        );

        // 首触是读：pre 取读值对应字节（小端拆分）
        assert_eq!(
            replay.pre,
            BTreeMap::from([(0x100, Some(0xDD)), (0x101, Some(0xCC)), (0x102, Some(0xBB)), (0x103, Some(0xAA))])
        );
        // 写覆盖后 post 取写数据字节
        assert_eq!(
            replay.post,
            BTreeMap::from([(0x100, Some(0x44)), (0x101, Some(0x33)), (0x102, Some(0x22)), (0x103, Some(0x11))])
        );
        assert_eq!(replay.unknown_components, 0);
    }

    #[test]
    fn replay_memory_写后再读同地址() {
        let replay = replay_memory(
            64,
            &[
                replay_access(false, Some(0x100), 4, Some(vec![0x44, 0x33, 0x22, 0x11])),
                replay_access(true, Some(0x100), 4, Some(vec![0x44, 0x33, 0x22, 0x11])),
            ],
        );

        // 首触是写：该字节初值自由，pre 输出 null，不拿写数据编造初值
        assert_eq!(replay.pre, BTreeMap::from([(0x100, None), (0x101, None), (0x102, None), (0x103, None)]));
        // 数组模型下写后读值等于写数据，post 为最后一次触碰（读）的字节
        assert_eq!(
            replay.post,
            BTreeMap::from([(0x100, Some(0x44)), (0x101, Some(0x33)), (0x102, Some(0x22)), (0x103, Some(0x11))])
        );
    }

    #[test]
    fn replay_memory_四字节写后读中间一字节() {
        let replay = replay_memory(
            64,
            &[
                replay_access(false, Some(0x100), 4, Some(vec![0xDD, 0xCC, 0xBB, 0xAA])),
                replay_access(true, Some(0x102), 1, Some(vec![0xBB])),
            ],
        );

        // 0x102 首触是写：pre 为 null；读回值等于写数据第 2 字节（小端）
        assert_eq!(replay.pre, BTreeMap::from([(0x100, None), (0x101, None), (0x102, None), (0x103, None)]));
        assert_eq!(
            replay.post,
            BTreeMap::from([(0x100, Some(0xDD)), (0x101, Some(0xCC)), (0x102, Some(0xBB)), (0x103, Some(0xAA))])
        );
    }

    #[test]
    fn replay_memory_独占失败写保留先前读取的字节() {
        let mut failed_write = replay_access(false, Some(0x100), 1, Some(vec![0xA5]));
        failed_write.is_exclusive = true;
        failed_write.write_success = Some(false);
        let replay = replay_memory(64, &[replay_access(true, Some(0x100), 1, Some(vec![0x11])), failed_write]);
        assert_eq!(replay.pre, BTreeMap::from([(0x100, Some(0x11))]));
        assert_eq!(replay.post, BTreeMap::from([(0x100, Some(0x11))]));
    }

    #[test]
    fn replay_memory_普通写返回假仍提交() {
        let mut ordinary_write = replay_access(false, Some(0x100), 1, Some(vec![0xA5]));
        ordinary_write.write_success = Some(false);
        let replay = replay_memory(64, &[replay_access(true, Some(0x100), 1, Some(vec![0x11])), ordinary_write]);
        assert_eq!(replay.pre, BTreeMap::from([(0x100, Some(0x11))]));
        assert_eq!(replay.post, BTreeMap::from([(0x100, Some(0xA5))]));
    }

    #[test]
    fn replay_memory_未知写结果不声称已提交() {
        let mut unknown_write = replay_access(false, Some(0x100), 1, Some(vec![0xA5]));
        unknown_write.is_exclusive = true;
        unknown_write.write_success = None;
        let replay = replay_memory(64, &[replay_access(true, Some(0x100), 1, Some(vec![0x11])), unknown_write]);
        assert_eq!(replay.pre, BTreeMap::from([(0x100, Some(0x11))]));
        assert_eq!(replay.post, BTreeMap::from([(0x100, None)]));
        assert_eq!(replay.unknown_components, 1);
    }

    #[test]
    fn replay_memory_未知分量计数() {
        let replay = replay_memory(
            64,
            &[replay_access(true, None, 4, Some(vec![0, 0, 0, 0])), replay_access(false, Some(0x100), 2, None)],
        );

        // 地址未知：整条事件无法定位字节；数据未知：字节计入触碰但内容为 null
        assert_eq!(replay.unknown_components, 2);
        assert_eq!(replay.pre, BTreeMap::from([(0x100, None), (0x101, None)]));
        assert_eq!(replay.post, BTreeMap::from([(0x100, None), (0x101, None)]));
    }

    #[test]
    fn replay_memory_无区域时地址按位向量回绕() {
        let replay = replay_memory(64, &[replay_access(true, Some(u64::MAX), 2, Some(vec![0x11, 0x22]))]);
        assert_eq!(replay.pre, BTreeMap::from([(0, Some(0x22)), (u64::MAX, Some(0x11))]));
        assert_eq!(replay.post, replay.pre);
    }

    #[test]
    fn memory_spans_合并连续字节并按已知性分段() {
        let shared_state: SharedState<B64> = SharedState::empty(Symtab::new());
        let mut bytes = BTreeMap::new();
        bytes.insert(0x100, Some(0x44));
        bytes.insert(0x101, Some(0x33));
        bytes.insert(0x102, None);
        bytes.insert(0x103, None);
        bytes.insert(0x110, Some(0xAB));

        let spans = memory_spans_json(&bytes, &shared_state, 64, MemoryByteOrder::Little);

        assert_eq!(spans.len(), 3, "已知/未知混排时按已知性切分连续段");
        assert_eq!(
            (spans[0].address.as_str(), spans[0].bytes, spans[0].value.as_deref()),
            ("64'h0000_0000_0000_0100", 2, Some("16'h3344"))
        );
        assert_eq!(
            (spans[1].address.as_str(), spans[1].bytes, spans[1].value.as_deref()),
            ("64'h0000_0000_0000_0102", 2, None)
        );
        assert_eq!(
            (spans[2].address.as_str(), spans[2].bytes, spans[2].value.as_deref()),
            ("64'h0000_0000_0000_0110", 1, Some("8'hab"))
        );
    }

    #[test]
    fn concretize_le_bytes_符号与具体值() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let sym = solver.declare_const(isla_lib::smt::smtlib::Ty::BitVec(32), SourceLoc::unknown());
        solver.assert_eq(
            isla_lib::smt::smtlib::Exp::Var(sym),
            isla_lib::smt::smtlib::Exp::Bits64(B64::new(0xAABBCCDD, 32)),
        );
        assert_eq!(solver.check_sat(SourceLoc::unknown()), isla_lib::smt::SmtResult::Sat);

        let mut model = Model::new(&solver);
        assert_eq!(
            concretize_le_bytes(&Val::Bits(B64::new(0x11223344, 32)), &mut model).unwrap(),
            vec![0x44, 0x33, 0x22, 0x11]
        );
        assert_eq!(concretize_le_bytes(&Val::Symbolic(sym), &mut model).unwrap(), vec![0xDD, 0xCC, 0xBB, 0xAA]);
    }

    #[test]
    fn 混合位串见证按目标字节序拆分() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), isla_lib::smt::SmtResult::Sat);
        let mut model = Model::new(&solver);
        let payload =
            Val::MixedBits(vec![BitsSegment::Concrete(B64::new(0x12, 8)), BitsSegment::Concrete(B64::new(0x34, 8))]);
        for (order, expected) in [(MemoryByteOrder::Big, [0x12, 0x34]), (MemoryByteOrder::Little, [0x34, 0x12])] {
            let access = concretize_replay_access(
                true,
                false,
                None,
                &payload,
                &Val::Bits(B64::new(0x1000, 64)),
                2,
                &mut model,
                order,
            )
            .unwrap();
            assert_eq!(access.payload.as_deref(), Some(expected.as_slice()));
        }
    }

    #[test]
    fn 大端直接读取具体区域的值与见证字节一致() {
        use super::super::input_plan_tests::TestTarget;
        use isla_lib::memory::Memory;
        use isla_lib::smt::{ReadOpts, SmtResult};
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut memory = Memory::new();
        memory.add_concrete_region(0x1000..0x1002, HashMap::from([(0x1000, 0x12), (0x1001, 0x34)]));
        let target = TestTarget::default();
        let memory = target.initialize_memory(Some(memory), &mut solver).unwrap();
        let address = Val::Bits(B64::new(0x1000, 32));
        let value =
            memory.read(Val::Unit, address.clone(), Val::I128(2), &mut solver, false, ReadOpts::ifetch()).unwrap();
        assert_eq!(value, Val::Bits(B64::new(0x1234, 16)));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let access = concretize_replay_access(
            true,
            false,
            None,
            &value,
            &address,
            2,
            &mut Model::new(&solver),
            target.memory_byte_order(),
        )
        .unwrap();
        assert_eq!(access.payload.as_deref(), Some([0x12, 0x34].as_slice()));
    }

    #[test]
    fn concretize_le_bytes_宽混合位串不截断高位() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        use isla_lib::bitvector::b129::B129;
        let context = Context::new(Config::new());
        let mut solver = Solver::<B129>::new(&context);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), isla_lib::smt::SmtResult::Sat);
        let mut model = Model::new(&solver);
        let value = Val::MixedBits(vec![BitsSegment::Concrete(B129::ones(80))]);
        assert_eq!(concretize_le_bytes(&value, &mut model).unwrap(), vec![0xff; 10]);
    }

    #[test]
    fn json_summary_marks_sampling_and_quota_as_partial() {
        let mut summary = SolveSummary::default();
        assert_eq!(summary.status(), "finished");
        summary.sampled_paths = 1;
        assert_eq!(summary.status(), "partial");
        let json = summary.json();
        assert_eq!(json["sampled-paths"], 1);
        assert_eq!(json["model-coverage"], "not-measured");
        summary.sampled_paths = 0;
        summary.omitted_cases = 1;
        assert_eq!(summary.status(), "partial");
    }

    fn collected_case(signature: u64, test_ins: &str, ret_val: &str) -> CollectedCase {
        CollectedCase {
            path_signature: signature,
            materialization_timed_out: false,
            item: AssemGenJsonItem {
                path_signature: signature,
                arch: BTreeMap::new(),
                instruction_representations: serde_json::Value::Null,
                test_ins: test_ins.to_string(),
                test_ins_encdec: "32'h0000_0000".to_string(),
                isa_state: BTreeMap::new(),
                ret_val: ret_val.to_string(),
                memory_events: Vec::new(),
                pre_memory: Vec::new(),
                post_memory: Vec::new(),
                value_hint: None,
                encoding_slice: None,
                merge_enumeration: None,
                witness_randomization: None,
                requested_instruction: String::new(),
                isa_state_complete: BTreeMap::new(),
                isa_state_post: BTreeMap::new(),
            },
        }
    }

    #[test]
    fn merge_enumeration_默认关闭时逐字节保持旧字段() {
        let mut item = collected_case(7, "mret", "Retire_Success(())").item;
        let expected = r#"{"path-signature":7,"arch":{},"test-ins":"mret","test-ins-encdec":"32'h0000_0000","instruction-representations":null,"isa-state":{},"ret_val":"Retire_Success(())","memory-events":[],"pre-memory":[],"post-memory":[],"requested-instruction":"","isa-state-complete":{},"isa-state-post":{}}"#;
        assert_eq!(serde_json::to_string(&item).unwrap(), expected);
        item.merge_enumeration = Some(serde_json::json!({"schema_version":1}));
        assert!(serde_json::to_string(&item).unwrap().contains("merge_enumeration"));
        let restored: AssemGenJsonItem = serde_json::from_str(expected).unwrap();
        assert!(restored.merge_enumeration.is_none());
    }

    #[test]
    fn finalize_cases_不输出无指令的完成路径空壳() {
        let cases =
            vec![collected_case(1, "", "Retire_Success(())"), collected_case(2, "sd x1, 0(x2)", "Retire_Success(())")];
        let finalized = finalize_cases(cases, &None);
        assert_eq!(finalized.len(), 1);
        assert_eq!(finalized[0].test_ins, "sd x1, 0(x2)");
    }

    /// 终值查询超时只保留诊断，不能当作已具体化的见证。
    #[test]
    fn finalize_cases_终值超时不能进入可重放gen() {
        let mut degraded = collected_case(1, "", "Retire_Success(())");
        degraded.materialization_timed_out = true;
        let cases = vec![degraded, collected_case(2, "sd x1, 0(x2)", "Retire_Success(())")];
        let finalized = finalize_cases(cases, &None);
        assert_eq!(finalized.len(), 1, "超时路径不能冒充可重放见证");
        assert_eq!(finalized[0].test_ins, "sd x1, 0(x2)");
    }

    #[test]
    fn finite_budgets_preserve_encoding_roots() {
        let limits = ExecutionOptions::default();
        assert!(can_share_entries(&limits, false));
        assert!(!can_share_entries(&limits, true));
        assert!(!can_share_entries(
            &limits.clone().with_limits(isla_lib::executor::ExecutionLimits::default().with_max_forks_per_path(1)),
            false
        ));
        assert!(!can_share_entries(
            &limits.with_limits(
                isla_lib::executor::ExecutionLimits::default().with_limit_behavior(LimitBehavior::Concretize)
            ),
            false
        ));
    }

    #[test]
    fn case_quota_zero_discards_every_case_in_the_bucket() {
        let quota = CaseQuota { per_class: BTreeMap::from([(String::from("Illegal_Instruction"), 0)]) };
        let cases = vec![
            collected_case(1, "vadd.vv v0, v1, v2", "Illegal_Instruction(())"),
            collected_case(2, "vadd.vv v0, v1, v2", "Illegal_Instruction(())"),
            collected_case(3, "vadd.vv v0, v1, v2", "Retire_Success(())"),
        ];

        let finalized = finalize_cases(cases, &Some(quota));

        assert_eq!(finalized.len(), 1);
        assert_eq!(finalized[0].ret_val, "Retire_Success(())");
    }

    #[test]
    fn case_quota_same_signature_uses_canonical_json_tie_breaker() {
        let quota = CaseQuota { per_class: BTreeMap::from([(String::from("Illegal_Instruction"), 1)]) };
        let first = vec![
            collected_case(9, "vadd.vv v0, v1, v2", "Illegal_Instruction(())"),
            collected_case(9, "vadd.vv v0, v1, v3", "Illegal_Instruction(())"),
        ];
        let second = first.iter().cloned().rev().collect();

        let first = serde_json::to_string(&finalize_cases(first, &Some(quota.clone()))).unwrap();
        let second = serde_json::to_string(&finalize_cases(second, &Some(quota))).unwrap();

        assert_eq!(first, second);
    }

    #[cfg(feature = "tracetool")]
    #[test]
    fn clause_trace_output_path_appends_clause_suffix() {
        let base = PathBuf::from("output/itrace.txt");
        let result = clause_trace_output_path(&base, "zadd");
        assert_eq!(result, PathBuf::from("output/itrace_zadd.txt"));
    }

    #[cfg(feature = "tracetool")]
    #[test]
    fn clause_trace_output_path_preserves_directory() {
        let base = PathBuf::from("/tmp/deep/dir/trace.log");
        let result = clause_trace_output_path(&base, "zlw");
        assert_eq!(result, PathBuf::from("/tmp/deep/dir/trace_zlw.log"));
    }

    #[cfg(feature = "tracetool")]
    #[test]
    fn clause_trace_output_path_handles_no_extension() {
        let base = PathBuf::from("output/itrace");
        let result = clause_trace_output_path(&base, "zsub");
        assert_eq!(result, PathBuf::from("output/itrace_zsub.txt"));
    }

    /// 译码回环夹具按操作码及功能位区分被测构造子，保留前态解析用的寄存器类型。
    /// 各用例独立初始化，策略用例可以替换译码函数并收集自己的执行统计。
    fn encdec_guard_env() -> (SharedState<'static, B129>, RegisterBindings<'static, B129>, Bindings<'static, B129>) {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let contents = include_str!("../../test/isarch/fixtures/encdec_guard.ir");
        let mut symtab = Symtab::new();
        let arch: &'static mut [Def<Name, B129>] = Box::leak(
            isla_lib::ir_parser::IrParser::new()
                .parse(&mut symtab, isla_lib::ir_lexer::new_ir_lexer(contents))
                .expect("解析译码回环 IR 夹具失败")
                .into_boxed_slice(),
        );
        let type_info = IRTypeInfo::new(&arch);
        let config_contents = include_str!("../../test/isarch/fixtures/encdec_guard.toml");
        let isa_config = isla_lib::config::ISAConfig::parse(config_contents, None, &symtab, &type_info)
            .expect("译码回环配置解析失败");
        let isla_lib::init::Initialized { regs, lets, shared_state } = isla_lib::init::initialize_architecture(
            arch,
            symtab,
            type_info,
            &isa_config,
            isla_lib::ir::AssertionMode::Pessimistic,
            false,
        );
        (shared_state, regs, lets)
    }

    #[test]
    fn encdec_guard_继承策略与固定前置权限() {
        let (mut shared, regs, lets) = encdec_guard_env();
        let fixed = parse_fixed_prestate(
            &super::super::target::RV64::default(),
            &[
                "cur_privilege=Supervisor".into(),
                "mstatus={bits=0x0000000a00040000}".into(),
                "menvcfg={bits=0x0000000000000000}".into(),
                "senvcfg={bits=0x0000000000000000}".into(),
                "mseccfg={bits=0x0000000000000000}".into(),
            ],
            &shared,
            &regs,
            &lets,
        )
        .unwrap();
        let decode_regs = decode_register_bindings(&regs, &fixed, &shared, &[]);
        assert_eq!(fixed.len(), 5);
        for (&register, value) in &fixed {
            assert_eq!(decode_regs.get_last_if_initialized(register), Some(value));
        }
        let privilege = shared.symtab.lookup("zcur_privilege");
        let supervisor = shared.symtab.lookup("zSupervisor");
        assert_eq!(
            decode_regs.get_last_if_initialized(privilege),
            Some(&Val::Enum(isla_lib::smt::EnumMember::from_name(supervisor, &shared))),
        );
        let load = shared.symtab.lookup("zLOAD");
        let bits = Val::Bits(B129::new(0x0000b103, 32));
        for merge in [false, true] {
            let limits = ExecutionOptions::default().with_path_merging(merge);
            assert!(encdec_guard_roundtrip_ok(INSTRUCTION_CODECS, load, &bits, &shared, &decode_regs, &lets, &limits)
                .unwrap());
        }
        // 用夹具构造子及最小译码体单独检验策略传递；未初始化 Bool 是
        // 新 solver 自己声明的值，不携带主 solver 的符号。
        shared.execution_stats = Arc::new(isla_lib::executor::stats::ExecutionStats::new(true));
        let gate = shared.symtab.intern("zf5_gate");
        shared.registers.insert(gate, Ty::Bool);
        let gate_ty = Box::leak(Box::new(Ty::Bool));
        let mut gate_regs = decode_regs.clone();
        gate_regs.insert(gate, false, UVal::Uninit(gate_ty));
        let illegal = shared.symtab.lookup("zILLEGAL");
        let decode = shared.symtab.lookup("zext_decode");
        let (args, ret_ty, _) = &shared.functions[&decode];
        let body = Box::leak(
            vec![
                Instr::Jump(isla_lib::ir::Exp::Id(gate), 3, SourceLoc::unknown()),
                Instr::Call(Loc::Id(RETURN), false, illegal, vec![isla_lib::ir::Exp::Unit], SourceLoc::unknown()),
                Instr::Goto(4),
                Instr::Call(Loc::Id(RETURN), false, illegal, vec![isla_lib::ir::Exp::Unit], SourceLoc::unknown()),
                Instr::End,
            ]
            .into_boxed_slice(),
        );
        shared.functions.insert(decode, (args.clone(), *ret_ty, body));
        for merge in [false, true] {
            shared.execution_stats.reset();
            let limits = ExecutionOptions::default().with_path_merging(merge);
            assert!(encdec_guard_roundtrip_ok(INSTRUCTION_CODECS, illegal, &bits, &shared, &gate_regs, &lets, &limits)
                .unwrap());
            assert_eq!(shared.execution_stats.fork_json(&shared.symtab)["total"], usize::from(!merge));
            assert_eq!(shared.execution_stats.merge_json()["successes"], usize::from(merge));
        }
    }

    /// P3：ldu 编码（funct3=111，RV64 非法变体——zencdec_forwards 在
    /// 物化环境越过 valid_load_encdec 守卫产出的形态）必须被译码回环拒绝：
    /// zext_decode 对它译出 ILLEGAL，与 zLOAD 构造子不一致。
    #[test]
    fn encdec_guard_回环拒绝ldu非法编码() {
        let (shared_state, regs, lets) = encdec_guard_env();
        let load_ctor = shared_state.symtab.lookup("zLOAD");
        // 32'h7e8e_7003：imm=0x7e8, rs1=x28, funct3=111, rd=x0, opcode=0000011
        let ldu_bits = Val::Bits(B129::new(0x7e8e_7003, 32));
        assert!(
            !encdec_guard_roundtrip_ok(
                INSTRUCTION_CODECS,
                load_ctor,
                &ldu_bits,
                &shared_state,
                &regs,
                &lets,
                &ExecutionOptions::default()
            )
            .unwrap(),
            "ldu 编码（funct3=111）应被 encdec 守卫回环拒绝"
        );
    }

    /// P3：AMO 的非法 op×width 组合（amoswap.q——RVA/Zabha 无 16 字节
    /// swap，decode 译出 ILLEGAL）也必须被回环拒绝。
    #[test]
    fn encdec_guard_回环拒绝amoswapq非法编码() {
        let (shared_state, regs, lets) = encdec_guard_env();
        let amo_ctor = shared_state.symtab.lookup("zAMO");
        // 32'h0900_402f：funct5=amoswap, funct3=100（16 字节 q），实跑产物形态
        let swap_q = Val::Bits(B129::new(0x0900_402f, 32));
        assert!(
            !encdec_guard_roundtrip_ok(
                INSTRUCTION_CODECS,
                amo_ctor,
                &swap_q,
                &shared_state,
                &regs,
                &lets,
                &ExecutionOptions::default()
            )
            .unwrap(),
            "amoswap.q 编码（无 16 字节 swap）应被回环拒绝"
        );
        // amoswap.h（Zabha）译回 zAMO，放行
        let swap_h = Val::Bits(B129::new(0x09ff_902f, 32));
        assert!(
            encdec_guard_roundtrip_ok(
                INSTRUCTION_CODECS,
                amo_ctor,
                &swap_h,
                &shared_state,
                &regs,
                &lets,
                &ExecutionOptions::default()
            )
            .unwrap(),
            "Zabha amoswap.h 编码应译回 zAMO 并通过回环"
        );
    }

    /// P3：向量段 store 构造子（zVSSEGTYPE）的合法编码（vse8.v，
    /// P2 验收产物 32'h0000_0027）译回同构造子放行；跨构造子（拿 zLOAD
    /// 校验）拒绝。VSSEG 全量求解超出本测时间盒，产物级扫描由验收战役
    /// 覆盖（见议题状态文档）。
    #[test]
    fn encdec_guard_向量段store编码回环() {
        let (shared_state, regs, lets) = encdec_guard_env();
        let vsseg_ctor = shared_state.symtab.lookup("zVSSEGTYPE");
        let vse8 = Val::Bits(B129::new(0x0000_0027, 32));
        assert!(
            encdec_guard_roundtrip_ok(
                INSTRUCTION_CODECS,
                vsseg_ctor,
                &vse8,
                &shared_state,
                &regs,
                &lets,
                &ExecutionOptions::default()
            )
            .unwrap(),
            "vse8.v 编码应译回 zVSSEGTYPE 并通过回环"
        );
        let load_ctor = shared_state.symtab.lookup("zLOAD");
        assert!(
            !encdec_guard_roundtrip_ok(
                INSTRUCTION_CODECS,
                load_ctor,
                &vse8,
                &shared_state,
                &regs,
                &lets,
                &ExecutionOptions::default()
            )
            .unwrap(),
            "向量 store 编码对 zLOAD 构造子应拒绝"
        );
    }

    /// P3：合法 load 编码（lb，funct3=000）译回仍是 zLOAD，回环放行。
    #[test]
    fn encdec_guard_回环放行合法load编码() {
        let (shared_state, regs, lets) = encdec_guard_env();
        let load_ctor = shared_state.symtab.lookup("zLOAD");
        // 32'h4000_0003：imm=0x400, rs1=x0, funct3=000, rd=x0, opcode=0000011（lb）
        let lb_bits = Val::Bits(B129::new(0x4000_0003, 32));
        assert!(
            encdec_guard_roundtrip_ok(
                INSTRUCTION_CODECS,
                load_ctor,
                &lb_bits,
                &shared_state,
                &regs,
                &lets,
                &ExecutionOptions::default()
            )
            .unwrap(),
            "合法 lb 编码应通过 encdec 守卫回环"
        );
    }

    /// P3：16 位压缩编码走 zext_decode_compressed 回环；c.nop（0x0001）
    /// 译回 zC_NOP。构造子不一致（拿 zLOAD 对 0x0001 校验）时拒绝。
    #[test]
    fn encdec_guard_压缩编码回环与构造子校验() {
        let (shared_state, regs, lets) = encdec_guard_env();
        let nop_bits = Val::Bits(B129::new(0x0001, 16));
        let c_nop_ctor = shared_state.symtab.lookup("zC_NOP");
        assert!(
            encdec_guard_roundtrip_ok(
                INSTRUCTION_CODECS,
                c_nop_ctor,
                &nop_bits,
                &shared_state,
                &regs,
                &lets,
                &ExecutionOptions::default()
            )
            .unwrap(),
            "c.nop 编码应译回 zC_NOP 并通过回环"
        );
        let load_ctor = shared_state.symtab.lookup("zLOAD");
        assert!(
            !encdec_guard_roundtrip_ok(
                INSTRUCTION_CODECS,
                load_ctor,
                &nop_bits,
                &shared_state,
                &regs,
                &lets,
                &ExecutionOptions::default()
            )
            .unwrap(),
            "编码译回的构造子与原指令不一致时应拒绝"
        );
    }

    /// P3：非位向量编码是内部不变量违反（防御式，不允许静默放行）。
    #[test]
    fn encdec_guard_非位向量编码报错() {
        let (shared_state, regs, lets) = encdec_guard_env();
        let load_ctor = shared_state.symtab.lookup("zLOAD");
        let err = encdec_guard_roundtrip_ok(
            INSTRUCTION_CODECS,
            load_ctor,
            &Val::Bool(true),
            &shared_state,
            &regs,
            &lets,
            &ExecutionOptions::default(),
        )
        .expect_err("非位向量编码必须报错");
        assert!(err.to_string().contains("非位向量"), "实际: {}", err);
    }

    /// 端到端回归：指令执行中分支命中 `Region::Excluded`（读/写）或
    /// `Region::SymbolicCode`（写）时，仅对应死分支静默判死（`Run::Dead`），
    /// 不计入 `summary.errors`、不标记 `partial`，合法分支正常完成且 `completeness == "complete"`。
    #[test]
    fn excluded_and_readonly_memory_dead_not_error() {
        use super::super::target::{PreStateCtx, Target};
        use isla_lib::ir::{Def, Exp, IRTypeInfo, Instr, Loc, SharedState, Symtab, Ty, UVal, Val, RETURN};
        use isla_lib::memory::Memory;
        use isla_lib::primop;

        struct MemDeadTarget {
            pre_state: PreStateCtx<B64>,
        }
        impl Target<B64> for MemDeadTarget {
            fn instruction_union(&self) -> &'static str {
                "zTestInstruction"
            }
            fn assembly_function(&self) -> &'static str {
                "zTestAssembly"
            }
            fn instruction_codecs(&self) -> &'static [InstructionCodec] {
                INSTRUCTION_CODECS
            }
            fn arch_name(&self) -> &'static str {
                "riscv"
            }
            fn execution_function(&self, symtab: &Symtab) -> Option<Name> {
                super::super::target::riscv::execution::entry(symtab)
            }
            fn xlen_name(&self) -> &'static str {
                "rv64"
            }
            fn xlen(&self) -> &'static str {
                "64"
            }
            fn reg_list(&self) -> Vec<String> {
                vec!["mstatus".to_string()]
            }
            fn pre_state(&self) -> &PreStateCtx<B64> {
                &self.pre_state
            }
            fn pre_state_mut(&mut self) -> &mut PreStateCtx<B64> {
                &mut self.pre_state
            }
        }

        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);

        for path_merging in [false, true] {
            let mut symtab = Symtab::new();
            let source = SourceLoc::unknown();
            let instruction = symtab.intern("zTestInstruction");
            let clause = "zTEST_MEM_DEAD";
            let requested = symtab.intern(clause);
            let result_type = symtab.intern("zExecutionResult");
            let retire = symtab.intern("zRetire_Success");
            let execute = symtab.intern("zexecute");
            let assembly = symtab.intern("zTestAssembly");
            let normal = symtab.intern("zencdec_forwards");
            let compressed = symtab.intern("zencdec_compressed_forwards");
            let argument = symtab.intern("zarg");
            let mstatus = symtab.intern("zmstatus");
            let branch_a = symtab.intern("zbranch_a");
            let branch_b = symtab.intern("zbranch_b");
            let tmp_read = symtab.intern("ztmp_read");
            let tmp_write = symtab.intern("ztmp_write");

            // 3 条分支：
            // - branch_a == true: 读 Excluded 区域 0x1000_0000 -> 判死 (Run::Dead)
            // - branch_a == false && branch_b == true: 写 SymbolicCode 区域 0x4000_0000 -> 判死 (Run::Dead)
            // - branch_a == false && branch_b == false: 读写合法 RAM 0x8000_0000 -> 正常完成
            let execute_body = vec![
                Instr::Decl(branch_a, Ty::Bool, source),
                Instr::Decl(branch_b, Ty::Bool, source),
                Instr::Decl(tmp_read, Ty::Bits(32), source),
                Instr::Decl(tmp_write, Ty::Bool, source),
                Instr::Jump(Exp::Id(branch_a), 9, source),
                Instr::Jump(Exp::Id(branch_b), 11, source),
                // 合法 RAM 读 + 写
                Instr::PrimopVariadic(
                    Loc::Id(tmp_read),
                    primop::variadic_primops::<B64>()["read_mem"],
                    vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(0x8000_0000, 64)), Exp::I128(4)],
                    source,
                ),
                Instr::PrimopVariadic(
                    Loc::Id(tmp_write),
                    primop::variadic_primops::<B64>()["write_mem"],
                    vec![
                        Exp::Unit,
                        Exp::I128(64),
                        Exp::Bits(B64::new(0x8000_0000, 64)),
                        Exp::I128(4),
                        Exp::Bits(B64::new(0x1234_5678, 32)),
                    ],
                    source,
                ),
                Instr::Goto(13),
                // Excluded 区域读 -> 判死
                Instr::PrimopVariadic(
                    Loc::Id(tmp_read),
                    primop::variadic_primops::<B64>()["read_mem"],
                    vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(0x1000_0000, 64)), Exp::I128(4)],
                    source,
                ),
                Instr::Goto(13),
                // SymbolicCode 区域写 -> 判死
                Instr::PrimopVariadic(
                    Loc::Id(tmp_write),
                    primop::variadic_primops::<B64>()["write_mem"],
                    vec![
                        Exp::Unit,
                        Exp::I128(64),
                        Exp::Bits(B64::new(0x4000_0000, 64)),
                        Exp::I128(4),
                        Exp::Bits(B64::new(0xdead_beef, 32)),
                    ],
                    source,
                ),
                Instr::Goto(13),
                Instr::Call(Loc::Id(RETURN), false, retire, vec![Exp::Bits(B64::new(0, 64))], source),
                Instr::End,
            ];
            let assembly_body =
                vec![Instr::Copy(Loc::Id(RETURN), Exp::String("test_mem_dead".to_string()), source), Instr::End];
            let normal_body =
                vec![Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x0000_0013, 32)), source), Instr::End];
            let compressed_body = vec![Instr::Exit(ExitCause::MatchFailure, source)];

            let mut defs = vec![
                Def::Register(mstatus, Ty::Bits(64), vec![]),
                Def::Union(instruction, vec![(requested, Ty::Unit)]),
                Def::Union(result_type, vec![(retire, Ty::Bits(64))]),
                Def::Val(execute, vec![Ty::Union(instruction)], Ty::Union(result_type)),
                Def::Fn(execute, vec![argument], execute_body),
                Def::Val(assembly, vec![Ty::Union(instruction)], Ty::String),
                Def::Fn(assembly, vec![argument], assembly_body),
                Def::Val(normal, vec![Ty::Union(instruction)], Ty::Bits(32)),
                Def::Fn(normal, vec![argument], normal_body),
                Def::Val(compressed, vec![Ty::Union(instruction)], Ty::Bits(16)),
                Def::Fn(compressed, vec![argument], compressed_body),
            ];
            add_fixture_decoders(&mut symtab, &mut defs, instruction, requested);

            let shared = SharedState::new(
                symtab,
                &defs,
                IRTypeInfo::new(&defs),
                HashSet::new(),
                HashSet::new(),
                HashSet::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            );
            let mut regs = RegisterBindings::new();
            regs.insert(mstatus, false, UVal::Init(Val::Bits(B64::zeros(64))));
            let lets = Bindings::default();

            let mut memory = Memory::<B64>::new();
            memory.add_excluded_region(0x1000_0000..0x2000_0000);
            memory.add_symbolic_code_region(0x4000_0000..0x4000_1000);
            memory.add_symbolic_region(0x8000_0000..0x9000_0000);

            let mut target = MemDeadTarget { pre_state: PreStateCtx::new() };
            let limits = ExecutionOptions::default().with_path_merging(path_merging);
            let cache_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join(format!(".tmp/excluded-dead-not-error-{}-{path_merging}", std::process::id(),));
            let mut options = super::super::samples::SampleOptions::default();
            options.path_cache.write = Some(cache_dir.clone());
            options.path_cache.format = vec![super::super::path_cache::Encoding::Bin];
            options.path_cache.dag_only = true;
            let sample_session = super::super::samples::SampleSession::new(&options, None).unwrap();

            let execution = run_symbolic_execute_with_target(
                &mut target,
                clause,
                &shared,
                &regs,
                &lets,
                Some(memory),
                1,
                None,
                None,
                &limits,
                None,
                &FixedSolveInputs::default(),
                None,
                None,
                None,
                &sample_session,
            )
            .unwrap();

            let manifest: serde_json::Value =
                serde_json::from_reader(std::fs::File::open(cache_dir.join("manifest.json")).unwrap()).unwrap();
            std::fs::remove_dir_all(&cache_dir).unwrap();

            assert!(execution.error.is_none(), "path_merging={path_merging} 不得产生执行错误: {:?}", execution.error);
            assert_eq!(execution.summary.errors, 0, "path_merging={path_merging} errors 必须为 0");
            assert_eq!(execution.summary.unfinished_paths, 0, "path_merging={path_merging} unfinished_paths 必须为 0");
            assert_eq!(execution.summary.status(), "finished");
            assert_eq!(manifest["completeness"], "complete");
            assert_eq!(manifest["normal_paths"], 1);
            assert_eq!(manifest["execution_error_paths"], 0);
            assert_eq!(manifest["errors"]["errors"], 0);
            assert_eq!(exploration_exit_code(0, &shared), 0);
        }
    }
}
