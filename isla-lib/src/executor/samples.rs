//! 路径终态的具体样本与增量成员检查；不依赖 ISA 字段名。

use crate::bitvector::{b64::B64, BV};
use crate::error::ExecError;
use crate::ir::{SharedState, Val};
use crate::primop::eq_anything;
use crate::primop_util::smt_value;
use crate::smt::smtlib::Exp;
use crate::smt::{Event, Model, SmtResult, Solver, Sym};
use crate::source_loc::SourceLoc;
use crate::zencode;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, Seek, SeekFrom, Write};
use std::os::unix::fs::FileExt;
use std::sync::Mutex;

#[path = "sample_dag.rs"]
mod dag;
#[path = "sample_fast.rs"]
pub mod fast;
#[cfg(test)]
#[path = "sample_memory_write_tests.rs"]
mod memory_write_tests;
#[path = "sample_mutation.rs"]
pub mod mutation;
#[path = "sample_outputs.rs"]
pub mod outputs;
#[path = "sample_profile.rs"]
pub mod profile;
#[cfg(test)]
#[path = "sample_fast_tests.rs"]
mod sample_fast_tests;
#[cfg(test)]
#[path = "sample_mutation_tests.rs"]
mod sample_mutation_tests;

fn concrete_bits<B: BV>(value: B) -> Value {
    json!({"bits": (0..value.len()).rev().map(|i| if value.slice(i,1).unwrap().lower_u64()==1 {'1'} else {'0'}).collect::<String>()})
}

/// 使用解码后的名字传递复合值，禁止把跨路径 SMT 变量编号当成输入。
pub fn encode_concrete_val<B: BV>(value: &Val<B>, shared: &SharedState<B>) -> Value {
    encode(value, shared)
}

fn encode<B: BV>(value: &Val<B>, shared: &SharedState<B>) -> Value {
    let name = |id| zencode::decode(shared.symtab.to_str(id));
    match value {
        Val::Unit => json!({"unit":true}),
        Val::Bool(value) => json!({"bool":value}),
        Val::Bits(value) => concrete_bits(*value),
        Val::I64(value) => json!({"i64":value.to_string()}),
        Val::I128(value) => json!({"i128":value.to_string()}),
        Val::String(value) => json!({"string":value}),
        Val::Enum(value) => json!({"enum":name(value.to_name(shared))}),
        Val::Ctor(id, value) => json!({"ctor":name(*id),"value":encode(value,shared)}),
        Val::Struct(fields) => {
            json!({"struct":fields.iter().map(|(id,value)|(name(*id),encode(value,shared))).collect::<BTreeMap<_,_>>()})
        }
        Val::Vector(values) => json!({"vector":values.iter().map(|v|encode(v,shared)).collect::<Vec<_>>()}),
        Val::List(values) => json!({"list":values.iter().map(|v|encode(v,shared)).collect::<Vec<_>>()}),
        value => panic!("样本必须是完整具体值：{value:?}"),
    }
}

/// 直接物化 SMT 位串，保留超过 BV 容量的向量寄存器；不收窄或截位。
fn materialized<B: BV>(value: &Val<B>, model: &mut Model<B>, shared: &SharedState<B>) -> Result<Value, ExecError> {
    match value {
        Val::Symbolic(_) | Val::MixedBits(_) => {
            let value = model.get_exp(&smt_value(value, SourceLoc::unknown())?)?.unwrap_exp();
            Ok(match value {
                Exp::Bits(ref bits) => {
                    json!({"bits":bits.iter().rev().map(|bit|if *bit {'1'} else {'0'}).collect::<String>()})
                }
                Exp::Bits64(bits) => concrete_bits(bits),
                Exp::Bool(value) => json!({"bool":value}),
                Exp::Enum(value) => encode(&Val::<B>::Enum(value), shared),
                value => panic!("样本标量必须具体：{value:?}"),
            })
        }
        Val::Struct(fields) => Ok(
            json!({"struct":fields.iter().map(|(name,value)|Ok((zencode::decode(shared.symtab.to_str(*name)),materialized(value,model,shared)?))).collect::<Result<BTreeMap<_,_>,ExecError>>()?}),
        ),
        Val::Ctor(name, value) => {
            Ok(json!({"ctor":zencode::decode(shared.symtab.to_str(*name)),"value":materialized(value,model,shared)?}))
        }
        Val::Vector(values) | Val::List(values) => {
            let values =
                values.iter().map(|value| materialized(value, model, shared)).collect::<Result<Vec<_>, _>>()?;
            Ok(if matches!(value, Val::Vector(_)) { json!({"vector":values}) } else { json!({"list":values}) })
        }
        Val::SymbolicCtor(..) | Val::SymBits { .. } | Val::VectorPrefix { .. } => {
            materialized(&model.get_val(value)?, model, shared)
        }
        Val::Guarded(guard, values) => {
            let selected = model.select_guarded(*guard, values)?;
            materialized(selected, model, shared)
        }
        Val::Poison => Err(ExecError::Type("样本包含活动的 Poison".into(), SourceLoc::unknown())),
        _ => Ok(encode(value, shared)),
    }
}

/// 尝试将样本 JSON 值反序列化为具体 `Val<B>`；遇到超出 `B::MAX_WIDTH` 的位串、
/// 当前符号表未知的名字或不支持的结构时返回 `None` 而不 panic。
pub fn try_decode_concrete_val<B: BV>(value: &Value, shared: &SharedState<B>) -> Option<Val<B>> {
    let object = value.as_object()?;
    if let Some(ctor_name) = object.get("ctor").and_then(Value::as_str) {
        let id = shared.symtab.get(&zencode::encode(ctor_name))?;
        let inner = try_decode_concrete_val(object.get("value")?, shared)?;
        return Some(Val::Ctor(id, Box::new(inner)));
    }
    let (kind, payload) = object.iter().next()?;
    match kind.as_str() {
        "unit" => payload.as_bool().filter(|&b| b).map(|_| Val::Unit),
        "bool" => payload.as_bool().map(Val::Bool),
        "bits" => {
            let text = payload.as_str()?;
            if text.len() > B::MAX_WIDTH as usize {
                return None;
            }
            if text.is_empty() {
                return Some(Val::Bits(B::zeros(0)));
            }
            let width = text.len() as u32;
            let mut bits = B::zeros(width);
            for byte in text.bytes() {
                let bit = match byte {
                    b'0' => 0u64,
                    b'1' => 1u64,
                    _ => return None,
                };
                bits = (bits << B::new(1, width)) | B::new(bit, width);
            }
            Some(Val::Bits(bits))
        }
        "i64" => payload.as_str()?.parse().ok().map(Val::I64),
        "i128" => payload.as_str()?.parse().ok().map(Val::I128),
        "string" => payload.as_str().map(|s| Val::String(s.into())),
        "enum" => {
            let member = shared.symtab.get(&zencode::encode(payload.as_str()?))?;
            let (index, _, id) = *shared.type_info.enum_members.get(&member)?;
            Some(Val::Enum(crate::smt::EnumMember { enum_id: crate::smt::EnumId::from_name(id), member: index }))
        }
        "struct" => payload
            .as_object()?
            .iter()
            .map(|(key, field_val)| {
                let field_id = shared.symtab.get(&zencode::encode(key))?;
                Some((field_id, try_decode_concrete_val(field_val, shared)?))
            })
            .collect::<Option<_>>()
            .map(Val::Struct),
        "vector" => payload
            .as_array()?
            .iter()
            .map(|v| try_decode_concrete_val(v, shared))
            .collect::<Option<Vec<_>>>()
            .map(Val::Vector),
        "list" => payload
            .as_array()?
            .iter()
            .map(|v| try_decode_concrete_val(v, shared))
            .collect::<Option<Vec<_>>>()
            .map(Val::List),
        _ => None,
    }
}

fn decode<B: BV>(value: &Value, shared: &SharedState<B>) -> Val<B> {
    let object = value.as_object().expect("样本值必须为对象");
    let name = |text: &Value| shared.symtab.lookup(&zencode::encode(text.as_str().unwrap()));
    let (kind, payload) = object.iter().next().expect("样本值不得为空");
    match kind.as_str() {
        "unit" => Val::Unit,
        "bool" => Val::Bool(payload.as_bool().unwrap()),
        "bits" => {
            let text = payload.as_str().unwrap();
            assert!(text.len() <= B::MAX_WIDTH as usize, "样本位宽超出执行器能力");
            if text.is_empty() {
                return Val::Bits(B::zeros(0));
            }
            Val::Bits(text.bytes().fold(B::zeros(text.len() as u32), |bits, bit| {
                assert!(bit == b'0' || bit == b'1');
                (bits << B::new(1, text.len() as u32)) | B::new(u64::from(bit == b'1'), text.len() as u32)
            }))
        }
        "i64" => Val::I64(payload.as_str().unwrap().parse().unwrap()),
        "i128" => Val::I128(payload.as_str().unwrap().parse().unwrap()),
        "string" => Val::String(payload.as_str().unwrap().into()),
        "enum" => {
            let member = name(payload);
            let (index, _, id) = shared.type_info.enum_members[&member];
            Val::Enum(crate::smt::EnumMember { enum_id: crate::smt::EnumId::from_name(id), member: index })
        }
        "ctor" => Val::Ctor(name(payload), Box::new(decode(&value["value"], shared))),
        "struct" => Val::Struct(
            payload
                .as_object()
                .unwrap()
                .iter()
                .map(|(key, value)| (name(&json!(key)), decode(value, shared)))
                .collect(),
        ),
        "vector" => Val::Vector(payload.as_array().unwrap().iter().map(|v| decode(v, shared)).collect()),
        "list" => Val::List(payload.as_array().unwrap().iter().map(|v| decode(v, shared)).collect()),
        kind => panic!("未知样本值类型：{kind}"),
    }
}

/// result 在正常终态中是返回值，在 SailException 中是异常值；两者不得互相认证。
/// 使用普通枚举编码，使 JSON 和 bincode 共用同一类型，无 deserialize_any。
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Terminal {
    #[default]
    Normal,
    SailException {
        throw_location: String,
    },
    /// 执行失败的候选叶子；只保存到达条件，不可导出为模型样本。
    ExecutionError {
        message: String,
        location: String,
    },
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct ExpectedStateChecks {
    pub written_registers: BTreeSet<String>,
    pub preserved_registers: BTreeSet<String>,
    pub written_memory: BTreeSet<u64>,
    /// 固定前态后仍有多个合法取值。写守卫照常认证，具体值只作见证。
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub nondeterministic_registers: BTreeSet<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShadowSpec {
    pub topology: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub chained_suffix: Vec<Vec<u8>>,
    /// 当前进程内逐步认证的提交字节。外部输入必须重新认证，不能自报中间状态。
    #[serde(skip)]
    pub step_writes: Vec<BTreeMap<u64, u8>>,
    #[serde(default, deserialize_with = "discard_certificate", skip_serializing_if = "std::ops::Not::not")]
    pub main_certified: bool,
    #[serde(default, deserialize_with = "discard_certificate", skip_serializing_if = "std::ops::Not::not")]
    pub chain_certified: bool,
    #[serde(default, deserialize_with = "discard_certificate", skip_serializing_if = "std::ops::Not::not")]
    pub actual_certified: bool,
    #[serde(default, deserialize_with = "discard_certificate", skip_serializing_if = "std::ops::Not::not")]
    pub installed: bool,

    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub prelude: Vec<Vec<u8>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fallthrough: Vec<Vec<u8>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub untaken_target: Vec<Vec<u8>>,
}

// 认证只在当前进程内有效。兼容带自报状态的旧文件，但不恢复其结论。
fn discard_certificate<'de, D: serde::Deserializer<'de>>(input: D) -> Result<bool, D::Error> {
    serde::de::IgnoredAny::deserialize(input)?;
    Ok(false)
}

impl ShadowSpec {
    pub fn is_chained(&self) -> bool {
        !self.chained_suffix.is_empty()
    }
    pub fn chain_len(&self) -> usize {
        1 + self.chained_suffix.len()
    }
    pub fn chain_is_certified(&self) -> bool {
        self.is_chained() && self.main_certified && self.chain_certified && self.actual_certified && self.installed
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Sample {
    // 旧样本只表示正常终态；异常输入必须显式携带类型，仍由当前路径重新认证。
    #[serde(default)]
    pub terminal: Terminal,
    pub schema_version: u32,
    pub sample_id: u64,
    pub mode: String,
    pub path_signature: u64,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub clause_id: String,
    pub class_id: Option<usize>,
    pub truncated: bool,
    pub pre_registers: BTreeMap<String, Value>,
    pub post_registers: BTreeMap<String, Value>,
    #[serde(default)]
    pub checks: ExpectedStateChecks,
    /// 与 isa-state 同源的展示值，检查使用上面的保类型值。
    pub isa_state: BTreeMap<String, String>,
    /// 按起始地址记录已知的初始标签。未提供的标签不能推定为零。
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub pre_tags: BTreeMap<u64, bool>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub post_tags: BTreeMap<u64, bool>,
    pub pre_memory: Vec<MemoryCell>,
    pub post_memory: Vec<MemoryCell>,
    pub result: Value,
    pub ret_val: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub shadow: Option<ShadowSpec>,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MemoryCell {
    pub address: u64,
    pub value: Option<u8>,
    pub bytes: u32,
}

impl Sample {
    pub fn committed_bytes(&self) -> BTreeMap<u64, u8> {
        self.post_memory
            .iter()
            .filter(|c| self.checks.written_memory.contains(&c.address))
            .map(|c| (c.address, c.value.expect("已提交写必须有后态字节")))
            .collect()
    }
}

/// 每条访问拆成小端字节；前后内存与 isarch 既有重放规则一致。
#[derive(Clone)]
pub struct SamplePath<B: BV> {
    pub terminal: Terminal,
    pub pre: BTreeMap<String, Val<B>>,
    pub post: BTreeMap<String, Val<B>>,
    pub result: Val<B>,
    pub memory: Vec<Event<B>>,
    /// 主迹访存序号对应的读写条件；主迹保留并集，导出/成员检查仅绑定实际臂。
    pub memory_guards: BTreeMap<usize, Exp<Sym>>,
    /// 每个受检查的寄存器对应至少一次写入发生的条件。
    pub register_write_guards: BTreeMap<String, Exp<Sym>>,
}

#[cfg(test)]
thread_local! {
    static TEST_SAT_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TEST_GUARD_UNIQUE_SMT_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn sat<B: BV>(solver: &mut Solver<B>) -> Result<bool, ExecError> {
    #[cfg(test)]
    TEST_SAT_CALLS.with(|c| c.set(c.get() + 1));
    solver.check_sat(SourceLoc::unknown()).is_sat()
}

fn conjunction(parts: impl IntoIterator<Item = Exp<Sym>>) -> Exp<Sym> {
    fn combine(parts: &mut [Exp<Sym>]) -> Exp<Sym> {
        match parts {
            [] => Exp::Bool(true),
            [only] => only.take(),
            _ => {
                let (left, right) = parts.split_at_mut(parts.len() / 2);
                Exp::And(Box::new(combine(left)), Box::new(combine(right)))
            }
        }
    }
    combine(&mut parts.into_iter().collect::<Vec<_>>()).eval()
}

fn json_single_str_field<'a>(value: &'a Value, key: &str) -> Option<&'a str> {
    let obj = value.as_object()?;
    (obj.len() == 1).then(|| obj.get(key)?.as_str()).flatten()
}

fn bits_eq_i64(bits: &str, int_str: &str) -> bool {
    bits.len() == 64
        && bits.bytes().all(|b| b == b'0' || b == b'1')
        && matches!(
            (u64::from_str_radix(bits, 2), int_str.parse::<i64>()),
            (Ok(raw), Ok(expected)) if (raw as i64) == expected
        )
}

fn bits_eq_i128(bits: &str, int_str: &str) -> bool {
    bits.len() == 128
        && bits.bytes().all(|b| b == b'0' || b == b'1')
        && matches!(
            (u128::from_str_radix(bits, 2), int_str.parse::<i128>()),
            (Ok(raw), Ok(expected)) if (raw as i128) == expected
        )
}

/// 比较两个具体编码的 JSON 样本值；与 `primop::concrete_scalar_eq` 一致，
/// 允许 64/128 位位串与同宽有符号十进制整数按二补数等价。
pub fn concrete_json_eq(lhs: &Value, rhs: &Value) -> bool {
    if lhs == rhs {
        return true;
    }
    if let (Some(bits), Some(int_str)) = (json_single_str_field(lhs, "bits"), json_single_str_field(rhs, "i64")) {
        return bits_eq_i64(bits, int_str);
    }
    if let (Some(int_str), Some(bits)) = (json_single_str_field(lhs, "i64"), json_single_str_field(rhs, "bits")) {
        return bits_eq_i64(bits, int_str);
    }
    if let (Some(bits), Some(int_str)) = (json_single_str_field(lhs, "bits"), json_single_str_field(rhs, "i128")) {
        return bits_eq_i128(bits, int_str);
    }
    if let (Some(int_str), Some(bits)) = (json_single_str_field(lhs, "i128"), json_single_str_field(rhs, "bits")) {
        return bits_eq_i128(bits, int_str);
    }
    match (lhs, rhs) {
        (Value::Object(l), Value::Object(r)) => {
            l.len() == r.len() && l.iter().all(|(k, lv)| r.get(k).is_some_and(|rv| concrete_json_eq(lv, rv)))
        }
        (Value::Array(l), Value::Array(r)) => {
            l.len() == r.len() && l.iter().zip(r).all(|(lv, rv)| concrete_json_eq(lv, rv))
        }
        _ => false,
    }
}

pub fn leaf_json_to_exp<B: BV>(
    ty: &crate::smt::smtlib::Ty,
    json_val: &Value,
    shared: &SharedState<B>,
) -> Option<Exp<Sym>> {
    use crate::smt::smtlib::Ty;
    match ty {
        Ty::BitVec(w) => {
            if let Some(bits_str) = json_val.get("bits").and_then(Value::as_str) {
                if bits_str.len() != *w as usize || *w == 0 {
                    return None;
                }
                return crate::smt::smtlib::smt_bits_from_str(&format!("#b{bits_str}"));
            }
            if *w == 64 {
                let n = json_val.get("i64")?.as_str()?.parse::<i64>().ok()?;
                return Some(Exp::Bits64(B64::new(n as u64, 64)));
            }
            if *w == 128 {
                let n = json_val.get("i128")?.as_str()?.parse::<i128>().ok()?;
                return Some(crate::primop_util::smt_i128(n));
            }
            None
        }
        Ty::Bool => Some(Exp::Bool(json_val.get("bool")?.as_bool()?)),
        Ty::Enum(enum_id) => {
            let member_str = json_val.get("enum")?.as_str()?;
            let sym_name = shared.symtab.get(&zencode::encode(member_str))?;
            let &(member_idx, _, enum_name) = shared.type_info.enum_members.get(&sym_name)?;
            (enum_id.to_name() == enum_name)
                .then_some(Exp::Enum(crate::smt::EnumMember { enum_id: *enum_id, member: member_idx }))
        }
        _ => None,
    }
}

pub fn equal<B: BV>(
    left: &Val<B>,
    right: &Value,
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
) -> Result<Exp<Sym>, ExecError> {
    if let Val::Guarded(guard, values) = left {
        return Ok(Exp::Ite(
            Box::new(Exp::Var(*guard)),
            Box::new(equal(&values.0, right, shared, solver)?),
            Box::new(equal(&values.1, right, shared, solver)?),
        )
        .eval());
    }
    if matches!(left, Val::Poison) {
        return Ok(Exp::Bool(false));
    }
    if let Some(bits) = right.get("bits") {
        if let Val::Bits(value) = left {
            return Ok(Exp::Bool(concrete_bits(*value) == *right));
        }
        let info = SourceLoc::unknown();
        let bits = bits.as_str().unwrap();
        if let Val::SymBits { data, len, cap } = left {
            if bits.len() > *cap as usize {
                return Ok(Exp::Bool(false));
            }
            let width = bits.len();
            let mut expected = if bits.is_empty() {
                Vec::new()
            } else {
                crate::bitvector::bit_vector_from_str(&format!("#b{bits}")).expect("样本位串无效")
            };
            expected.resize(*cap as usize, false);
            return Ok(Exp::And(
                Box::new(Exp::Eq(Box::new(Exp::Var(*len)), Box::new(crate::primop_util::smt_i128(width as i128)))),
                Box::new(Exp::Eq(Box::new(Exp::Var(*data)), Box::new(Exp::Bits(expected)))),
            ));
        }
        if crate::primop_util::merge_bit_width(left, solver, info)?.map(|width| width as usize) != Some(bits.len()) {
            return Ok(Exp::Bool(false));
        }
        if bits.is_empty() {
            return Ok(Exp::Bool(true));
        }
        let bits = crate::bitvector::bit_vector_from_str(&format!("#b{bits}")).expect("样本位串无效");
        return Ok(Exp::Eq(Box::new(smt_value(left, info)?), Box::new(Exp::Bits(bits))));
    }
    match left {
        Val::Struct(fields) if right.get("struct").is_some() => {
            let mut condition = Exp::Bool(true);
            let values = right["struct"].as_object().unwrap();
            assert_eq!(fields.len(), values.len(), "样本结构体字段必须完整");
            for (name, value) in fields {
                let key = zencode::decode(shared.symtab.to_str(*name));
                condition = Exp::And(Box::new(condition), Box::new(equal(value, &values[&key], shared, solver)?));
            }
            return Ok(condition);
        }
        Val::VectorPrefix { len, slots } => {
            let Some(values) = right.get("vector").and_then(serde_json::Value::as_array) else {
                return Ok(Exp::Bool(false));
            };
            if values.len() > slots.len() {
                return Ok(Exp::Bool(false));
            }
            let mut condition =
                Exp::Eq(Box::new(Exp::Var(*len)), Box::new(crate::primop_util::smt_i128(values.len() as i128)));
            for (slot, value) in slots.iter().zip(values) {
                condition = Exp::And(Box::new(condition), Box::new(equal(slot, value, shared, solver)?));
            }
            return Ok(condition);
        }
        Val::Vector(values) | Val::List(values) => {
            let key = if matches!(left, Val::Vector(_)) { "vector" } else { "list" };
            let right = right[key].as_array().unwrap();
            if values.len() != right.len() {
                return Ok(Exp::Bool(false));
            }
            let mut condition = Exp::Bool(true);
            for (left, right) in values.iter().zip(right) {
                condition = Exp::And(Box::new(condition), Box::new(equal(left, right, shared, solver)?));
            }
            return Ok(condition);
        }
        Val::Ctor(name, value) if right.get("ctor").is_some() => {
            if right["ctor"] != zencode::decode(shared.symtab.to_str(*name)) {
                return Ok(Exp::Bool(false));
            }
            return equal(value, &right["value"], shared, solver);
        }
        _ => (),
    }
    if let Val::String(value) = left {
        return Ok(Exp::Bool(right["string"].as_str().unwrap() == value));
    }
    let right = decode(right, shared);
    // eq_anything 沿用复合值、union 与混合位串的既有等式语义。
    if matches!((left, &right), (Val::Unit, Val::Unit)) {
        return Ok(Exp::Bool(true));
    }
    smt_value(&eq_anything(left.clone(), right, solver, SourceLoc::unknown())?, SourceLoc::unknown())
}

pub type MemoryAccess = (Exp<Sym>, Exp<Sym>, Exp<Sym>, bool);
fn bytes<B: BV>(event: &Event<B>) -> Result<Vec<MemoryAccess>, ExecError> {
    let info = SourceLoc::unknown();
    let (address, value, count, commit, read) = match event {
        Event::ReadMem { address, value, bytes, .. } => (address, value, *bytes, Exp::Bool(true), true),
        Event::WriteMem { address, data, bytes, value, opts, .. } => {
            (address, data, *bytes, if opts.is_exclusive() { Exp::Var(*value) } else { Exp::Bool(true) }, false)
        }
        _ => panic!("只允许访存事件"),
    };
    if count == 0 {
        return Ok(Vec::new());
    }
    let address = smt_value(address, info)?;
    let value = smt_value(value, info)?;
    (0..count)
        .map(|i| {
            if i % 32 == 0 && super::program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            Ok((
                Exp::Bvadd(Box::new(address.clone()), Box::new(Exp::Bits64(B64::new(i as u64, 64)))),
                Exp::Extract(8 * i + 7, 8 * i, Box::new(value.clone())),
                commit.clone(),
                read,
            ))
        })
        .collect()
}

impl<B: BV> SamplePath<B> {
    /// 在当前保存点导入一步。记录编号和访存下标仅在该步内有效。
    pub fn import_step(
        &self,
        solver: &mut Solver<B>,
        point: &crate::smt::Checkpoint<B>,
        records: &[super::RegionMergeRecord<B>],
    ) -> Result<(Self, Vec<super::RegionMergeRecord<B>>), ExecError> {
        let map = solver.import_checkpoint(point)?;
        let registers = |values: &BTreeMap<String, Val<B>>| {
            values.iter().map(|(key, value)| (key.clone(), value.remap_symbols(&map))).collect()
        };
        let path = Self {
            terminal: self.terminal.clone(),
            pre: registers(&self.pre),
            post: registers(&self.post),
            result: self.result.remap_symbols(&map),
            memory: self.memory.iter().map(|event| map.event(event)).collect(),
            memory_guards: self.memory_guards.iter().map(|(&i, guard)| (i, map.exp(guard))).collect(),
            register_write_guards: self
                .register_write_guards
                .iter()
                .map(|(reg, guard)| (reg.clone(), map.exp(guard)))
                .collect(),
        };
        Ok((path, records.iter().map(|record| record.remap_symbols(&map)).collect()))
    }

    /// 合成阶段新地址的初值自由，重复读取同一地址必须一致。后继只约束已知的入口单元。
    pub fn bind_step_memory(
        &self,
        solver: &mut Solver<B>,
        data: &BTreeMap<u64, u8>,
        tags: &BTreeMap<u64, bool>,
        successor: Option<&Sample>,
    ) -> Result<(), ExecError> {
        Self::bind_chain_memory(&[self], solver, data, tags, successor)
    }

    /// 各步独立展开本步守卫，共用按执行顺序更新的数据与标签历史。
    pub fn bind_chain_memory(
        steps: &[&Self],
        solver: &mut Solver<B>,
        data: &BTreeMap<u64, u8>,
        tags: &BTreeMap<u64, bool>,
        successor: Option<&Sample>,
    ) -> Result<(), ExecError> {
        use crate::smt::smtlib::bits64;
        let known_data = data.iter().map(|(&a, &v)| (a, u64::from(v))).collect::<Vec<_>>();
        let known_tags = tags.iter().map(|(&a, &v)| (a, u64::from(v))).collect::<Vec<_>>();
        let next_data = successor
            .into_iter()
            .flat_map(|s| &s.pre_memory)
            .filter_map(|c| c.value.map(|b| (c.address, u64::from(b))))
            .collect::<Vec<_>>();
        let next_tags =
            successor.into_iter().flat_map(|s| &s.pre_tags).map(|(&a, &v)| (a, u64::from(v))).collect::<Vec<_>>();
        let data_accesses = |step: &Self, solver: &mut Solver<B>| step.defined_accesses(solver);
        let tag_accesses = |step: &Self, _solver: &mut Solver<B>| step.tag_accesses();
        for (accesses, initial, next, width) in [
            (
                data_accesses as fn(&Self, &mut Solver<B>) -> Result<Vec<MemoryAccess>, ExecError>,
                known_data,
                next_data,
                8,
            ),
            (tag_accesses, known_tags, next_tags, 1),
        ] {
            let mut history = initial
                .into_iter()
                .map(|(a, v)| (bits64(a, 64), bits64(v, width), Exp::Bool(true)))
                .collect::<Vec<_>>();
            let bind = |solver: &mut Solver<B>,
                        addr: &Exp<Sym>,
                        value: &Exp<Sym>,
                        history: &[(Exp<Sym>, Exp<Sym>, Exp<Sym>)]|
             -> Result<_, ExecError> {
                let mut previous = Exp::Bool(true);
                for chunk in history.chunks(32) {
                    if super::program_control::stopping() {
                        return Err(ExecError::ProgramStopped);
                    }
                    for (a, v, active) in chunk {
                        let hit = conjunction([active.clone(), Exp::Eq(Box::new(addr.clone()), Box::new(a.clone()))]);
                        previous = Exp::Ite(
                            Box::new(hit),
                            Box::new(Exp::Eq(Box::new(value.clone()), Box::new(v.clone()))),
                            Box::new(previous),
                        );
                    }
                    previous = previous.eval();
                    if chunk.len() == 32 && !matches!(previous, Exp::Bool(_) | Exp::Var(_)) {
                        previous = Exp::Var(solver.define_const(previous, SourceLoc::unknown()));
                    }
                }
                Ok(previous)
            };
            for step in steps {
                for (a, v, c, read) in accesses(step, solver)? {
                    if super::program_control::stopping() {
                        return Err(ExecError::ProgramStopped);
                    }
                    if read {
                        let valid = bind(solver, &a, &v, &history)?;
                        solver.assert(Exp::Or(Box::new(Exp::Not(Box::new(c.clone()))), Box::new(valid)).eval());
                    }
                    history.push((a, v, c));
                }
            }
            for (a, v) in next {
                let condition = bind(solver, &bits64(a, 64), &bits64(v, width), &history)?;
                solver.assert(condition);
            }
        }
        Ok(())
    }

    pub fn bind_known_memory(&self, solver: &mut Solver<B>, known_mem: &BTreeMap<u64, u8>) -> Result<(), ExecError> {
        self.bind_step_memory(solver, known_mem, &BTreeMap::new(), None)
    }

    /// 纯标签访问占用起始地址。返回每个有效访存事件的 `(base_addr, commit_guard, bytes, is_write)`。
    pub fn active_memory_events(&self) -> Vec<(Exp<Sym>, Exp<Sym>, u32, bool)> {
        let info = SourceLoc::unknown();
        let mut out = Vec::new();
        for (index, event) in self.memory.iter().enumerate() {
            let (address, count, mut commit, is_write) = match event {
                Event::ReadMem { address, bytes, .. } => (address, *bytes, Exp::Bool(true), false),
                Event::WriteMem { address, bytes, value, opts, .. } => {
                    (address, *bytes, if opts.is_exclusive() { Exp::Var(*value) } else { Exp::Bool(true) }, true)
                }
                _ => continue,
            };
            let count = count.max(u32::from(matches!(
                event,
                Event::WriteMem { tag_value: Some(_), .. } | Event::ReadMem { tag_value: Some(_), .. }
            )));
            if count == 0 {
                continue;
            }
            if let Some(guard) = self.memory_guards.get(&index) {
                if *guard == Exp::Bool(false) {
                    continue;
                }
                commit = Exp::And(Box::new(guard.clone()), Box::new(commit));
            }
            if let Ok(addr_exp) = smt_value(address, info) {
                out.push((addr_exp, commit, count, is_write));
            }
        }
        out
    }

    /// 按执行顺序返回字节地址、值、提交守卫和读标记，供联合求解共享。
    pub fn accesses(&self) -> Result<Vec<MemoryAccess>, ExecError> {
        for index in self.memory_guards.keys() {
            assert!(self.memory.get(*index).expect("访存条件的序号必须存在").is_memory_read_or_write());
        }
        let mut accesses = Vec::new();
        for (index, event) in self.memory.iter().enumerate() {
            if index % 32 == 0 && super::program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            for (address, value, commit, read) in bytes(event)? {
                let commit = match self.memory_guards.get(&index) {
                    Some(guard) => Exp::And(Box::new(guard.clone()), Box::new(commit)),
                    None => commit,
                };
                accesses.push((address, value, commit, read));
            }
        }
        Ok(accesses)
    }

    /// 按执行顺序返回字节访存序列，但先将事件级复杂基址、数据与提交守卫单次缩写为独立原生符号（Tseitin 等式），
    /// 阻断 `DefineConst` 内联展开导致多级回放约束上对巨型合并守卫 DAG 反复触发 `Z3_simplify`。
    pub fn defined_accesses(&self, solver: &mut Solver<B>) -> Result<Vec<MemoryAccess>, ExecError> {
        use crate::smt::smtlib::Ty;
        let info = SourceLoc::unknown();
        for index in self.memory_guards.keys() {
            assert!(self.memory.get(*index).expect("访存条件的序号必须存在").is_memory_read_or_write());
        }
        let mut equalities = Vec::new();
        let mut intern = |solver: &mut Solver<B>, exp: Exp<Sym>, ty: Ty| -> Exp<Sym> {
            match exp.eval() {
                simple @ (Exp::Var(_) | Exp::Bool(_) | Exp::Bits64(_) | Exp::Bits(_)) => simple,
                complex => {
                    let sym = match ty {
                        Ty::BitVec(w) => solver.declare_bitvector(w, info),
                        other => solver.declare_const(other, info),
                    };
                    equalities.push(Exp::Eq(Box::new(Exp::Var(sym)), Box::new(complex)));
                    Exp::Var(sym)
                }
            }
        };
        let mut accesses = Vec::new();
        let mut defined_guards: Vec<(Exp<Sym>, Exp<Sym>)> = Vec::new();
        for (index, event) in self.memory.iter().enumerate() {
            if index % 32 == 0 && super::program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            let (address, value, count, mut commit, read) = match event {
                Event::ReadMem { address, value, bytes, .. } => (address, value, *bytes, Exp::Bool(true), true),
                Event::WriteMem { address, data, bytes, value, opts, .. } => {
                    (address, data, *bytes, if opts.is_exclusive() { Exp::Var(*value) } else { Exp::Bool(true) }, false)
                }
                _ => panic!("只允许访存事件"),
            };
            if count == 0 {
                continue;
            }
            if let Some(guard) = self.memory_guards.get(&index) {
                commit = Exp::And(Box::new(guard.clone()), Box::new(commit));
            }
            let commit = commit.eval();
            let commit = if let Some((_, cached)) = defined_guards.iter().find(|(raw, _)| *raw == commit) {
                cached.clone()
            } else {
                let sym_exp = intern(solver, commit.clone(), Ty::Bool);
                defined_guards.push((commit, sym_exp.clone()));
                sym_exp
            };
            let base_addr = intern(solver, smt_value(address, info)?, Ty::BitVec(64));
            let raw_val = smt_value(value, info)?;
            let sized_val = Exp::Extract(8 * count - 1, 0, Box::new(raw_val)).eval();
            let data_val = intern(solver, sized_val, Ty::BitVec(8 * count));
            for i in 0..count {
                if i % 32 == 0 && super::program_control::stopping() {
                    return Err(ExecError::ProgramStopped);
                }
                let byte_addr = if i == 0 {
                    base_addr.clone()
                } else {
                    Exp::Bvadd(Box::new(base_addr.clone()), Box::new(Exp::Bits64(B64::new(u64::from(i), 64))))
                };
                let byte_val = if count == 1 {
                    data_val.clone()
                } else {
                    Exp::Extract(8 * i + 7, 8 * i, Box::new(data_val.clone()))
                };
                accesses.push((byte_addr, byte_val, commit.clone(), read));
            }
        }
        if !equalities.is_empty() {
            solver.assert_batch(equalities)?;
        }
        Ok(accesses)
    }

    fn tag_accesses(&self) -> Result<Vec<MemoryAccess>, ExecError> {
        let mut tags = Vec::new();
        for (index, event) in self.memory.iter().enumerate() {
            if index % 32 == 0 && super::program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            let (address, tag, read, commit) = match event {
                Event::ReadMem { address, tag_value: Some(tag), .. } => (address, tag, true, Exp::Bool(true)),
                Event::WriteMem { address, tag_value: Some(tag), value, opts, .. } => {
                    (address, tag, false, if opts.is_exclusive() { Exp::Var(*value) } else { Exp::Bool(true) })
                }
                _ => continue,
            };
            let guard = self.memory_guards.get(&index).cloned().unwrap_or(Exp::Bool(true));
            let loc = SourceLoc::unknown();
            tags.push((smt_value(address, loc)?, smt_value(tag, loc)?, conjunction([guard, commit]), read));
        }
        Ok(tags)
    }

    /// 以实际提交条件查询标签写。前后标签相同也要按写访问检查平台权限。
    pub fn tag_writes_allowed(&self, model: &mut Model<B>, allowed: impl Fn(u64) -> bool) -> Result<bool, ExecError> {
        for (address, _, commit, read) in self.tag_accesses()? {
            if super::program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            if read || !model.concretize_guard(&commit)? {
                continue;
            }
            let Exp::Bits64(address) = model.get_exp(&address)?.unwrap_exp() else {
                panic!("标签写地址必须为 64 位位向量")
            };
            if !allowed(address.lower_u64()) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn sample_result(&self, model: &mut Model<B>, shared: &SharedState<B>) -> Result<(Value, String), ExecError> {
        // v1 同时发布结构化结果和可读文本。两者共享同一模型选出的实际位宽。
        let concrete;
        let result = if self.result.contains_sym_bits() {
            concrete = model.get_val(&self.result)?;
            &concrete
        } else {
            &self.result
        };
        Ok((materialized(result, model, shared)?, result.to_string(shared)))
    }

    fn concretize_register_checks(&self, model: &mut Model<B>) -> Result<ExpectedStateChecks, ExecError> {
        let mut checks = ExpectedStateChecks::default();
        for (name, guard) in &self.register_write_guards {
            let enabled = match guard {
                Exp::Bool(enabled) => *enabled,
                guard => model.concretize_guard(guard)?,
            };
            if enabled {
                checks.written_registers.insert(name.clone());
            } else if self.pre.contains_key(name) {
                checks.preserved_registers.insert(name.clone());
            }
        }
        Ok(checks)
    }

    pub fn materialize(
        &self,
        model: &mut Model<B>,
        shared: &SharedState<B>,
        mode: &str,
        signature: u64,
        class_id: Option<usize>,
    ) -> Result<Sample, ExecError> {
        if let Terminal::ExecutionError { message, location } = &self.terminal {
            return Err(ExecError::Type(
                format!("执行错误叶子不能导出样本：{message}（{location}）"),
                SourceLoc::unknown(),
            ));
        }
        model.set_complete_model(true);
        let mut registers = |values: &BTreeMap<String, Val<B>>| -> Result<BTreeMap<String, Value>, ExecError> {
            values.iter().map(|(name, value)| Ok((name.clone(), materialized(value, model, shared)?))).collect()
        };
        let pre_registers = registers(&self.pre)?;
        let mut checks = self.concretize_register_checks(model)?;
        // 未提交的写保留前态，不能将未选中分支的值发布为后态。
        let post_registers = self
            .post
            .iter()
            .filter(|(name, _)| {
                !self.register_write_guards.contains_key(*name)
                    || checks.written_registers.contains(*name)
                    || checks.preserved_registers.contains(*name)
            })
            .map(|(name, value)| {
                let value = if checks.preserved_registers.contains(name) || self.pre.get(name) == Some(value) {
                    pre_registers[name].clone()
                } else {
                    materialized(value, model, shared)?
                };
                Ok((name.clone(), value))
            })
            .collect::<Result<BTreeMap<_, _>, ExecError>>()?;
        let mut pre_tags = BTreeMap::new();
        let mut post_tags = BTreeMap::new();
        let mut pre = BTreeMap::new();
        let mut post = BTreeMap::new();
        for index in self.memory_guards.keys() {
            assert!(self.memory.get(*index).expect("访存条件的序号必须存在").is_memory_read_or_write());
        }
        // 每个事件一次取提交条件、基址、整段数据；不对每个字节重复查询模型。
        // 拆字节及地址回绕与 accesses 的 SMT Extract/Bvadd 完全一致。
        for (index, event) in self.memory.iter().enumerate() {
            let (address, data, count, mut commit, read) = match event {
                Event::ReadMem { address, value, bytes, .. } => (address, value, *bytes, Exp::Bool(true), true),
                Event::WriteMem { address, data, bytes, value, opts, .. } => {
                    (address, data, *bytes, if opts.is_exclusive() { Exp::Var(*value) } else { Exp::Bool(true) }, false)
                }
                _ => panic!("只允许访存事件"),
            };

            if let Some(guard) = self.memory_guards.get(&index) {
                commit = Exp::And(Box::new(guard.clone()), Box::new(commit));
            }
            if !matches!(model.get_exp(&commit)?.unwrap_exp(), Exp::Bool(true)) {
                continue;
            }
            let address = match model.get_exp(&smt_value(address, SourceLoc::unknown())?)?.unwrap_exp() {
                Exp::Bits64(value) => {
                    assert_eq!(value.len(), 64, "地址必须为64位");
                    value.lower_u64()
                }
                value => panic!("地址必须为64位：{value:?}"),
            };
            if let Event::ReadMem { tag_value: Some(tag), .. } | Event::WriteMem { tag_value: Some(tag), .. } = event {
                let Exp::Bits64(bit) = model.get_exp(&smt_value(tag, SourceLoc::unknown())?)?.unwrap_exp() else {
                    panic!("标签必须为一位位向量")
                };
                assert_eq!(bit.len(), 1);
                let bit = bit.lower_u64() != 0;
                if read && !post_tags.contains_key(&address) {
                    pre_tags.insert(address, bit);
                }
                post_tags.insert(address, bit);
            }
            if count == 0 {
                continue;
            }
            let data = model.get_exp(&smt_value(data, SourceLoc::unknown())?)?.unwrap_exp();
            for offset in 0..count {
                let value = match &data {
                    Exp::Bits64(value) => {
                        assert!(8 * (offset + 1) <= value.len(), "访存数据位宽不足");
                        (value.lower_u64() >> (8 * offset)) as u8
                    }
                    Exp::Bits(value) => value[8 * offset as usize..8 * (offset + 1) as usize]
                        .iter()
                        .enumerate()
                        .fold(0, |byte, (bit, value)| byte | (u8::from(*value) << bit)),
                    value => panic!("内存必须为位向量：{value:?}"),
                };
                let address = address.wrapping_add(u64::from(offset));
                pre.entry(address).or_insert(if read { Some(value) } else { None });
                post.insert(address, Some(value));
                if !read {
                    checks.written_memory.insert(address);
                }
            }
        }
        let cells = |map: BTreeMap<u64, Option<u8>>| {
            map.into_iter().map(|(address, value)| MemoryCell { address, value, bytes: 1 }).collect()
        };
        let (result, ret_val) = self.sample_result(model, shared)?;
        Ok(Sample {
            clause_id: String::new(),
            terminal: self.terminal.clone(),
            schema_version: 1,
            sample_id: 0,
            mode: mode.into(),
            path_signature: signature,
            class_id,
            truncated: false,
            pre_registers,
            post_registers,
            checks,
            isa_state: BTreeMap::new(),
            pre_tags,
            post_tags,
            pre_memory: cells(pre),
            post_memory: cells(post),
            result,
            ret_val,
            shadow: None,
        })
    }

    fn accepts_encoding_input(&self, sample: &Sample) -> bool {
        if sample.pre_registers.contains_key("$encoding") && !self.pre.contains_key("$encoding") {
            static WARN_LEGACY_ENCODING: std::sync::Once = std::sync::Once::new();
            WARN_LEGACY_ENCODING.call_once(|| {
                eprintln!("缓存路径缺少 $encoding，无法匹配显式提供的机器码，请重建缓存");
            });
            return false;
        }
        true
    }

    /// 已知读值与未提供输入分别建模。只有最近的已提交写可以覆盖入口。
    fn read_conditions(
        &self,
        solver: &mut Solver<B>,
        input: &Sample,
        define_accesses: bool,
    ) -> Result<(Exp<Sym>, Exp<Sym>), ExecError> {
        let mut constraints = Vec::new();
        let mut covered = Vec::new();
        let data = input
            .pre_memory
            .iter()
            .filter_map(|cell| cell.value.map(|v| (cell.address, u64::from(v))))
            .collect::<Vec<_>>();
        let tags = input.pre_tags.iter().map(|(&a, &v)| (a, u64::from(v))).collect::<Vec<_>>();
        let accesses = if define_accesses { self.defined_accesses(solver)? } else { self.accesses()? };
        for (events, initial, width) in [(accesses, data, 8), (self.tag_accesses()?, tags, 1)] {
            let mut writes = Vec::new();
            for (address, value, active, read) in events {
                if super::program_control::stopping() {
                    return Err(ExecError::ProgramStopped);
                }
                if !read {
                    writes.push((address, value, active));
                    continue;
                }
                let eq = |x: &Exp<Sym>, y| Exp::Eq(Box::new(x.clone()), Box::new(y)).eval();
                let mut misses = Vec::new();
                let mut matches = Vec::new();
                for (index, &(a, b)) in initial.iter().enumerate() {
                    if index % 32 == 0 && super::program_control::stopping() {
                        return Err(ExecError::ProgramStopped);
                    }
                    let miss = Exp::Not(Box::new(eq(&address, crate::smt::smtlib::bits64(a, 64))));
                    matches.push(Exp::Or(
                        Box::new(miss.clone()),
                        Box::new(eq(&value, crate::smt::smtlib::bits64(b, width))),
                    ));
                    misses.push(miss);
                }
                let mut valid = conjunction(matches);
                // 写后读只在完整认证的事务中出现，分段命名避免反复展开历史。
                for chunk in writes.chunks(32) {
                    if super::program_control::stopping() {
                        return Err(ExecError::ProgramStopped);
                    }
                    for (a, v, c) in chunk {
                        let hit = conjunction([c.clone(), eq(&address, a.clone())]);
                        misses.push(Exp::Not(Box::new(hit.clone())));
                        valid = Exp::Ite(Box::new(hit), Box::new(eq(&value, v.clone())), Box::new(valid));
                    }
                    if chunk.len() == 32 {
                        valid = Exp::Var(solver.define_const(valid, SourceLoc::unknown()));
                    }
                }
                let inactive = Exp::Not(Box::new(active));
                constraints.push(Exp::Or(Box::new(inactive.clone()), Box::new(valid)));
                covered.push(Exp::Or(Box::new(inactive), Box::new(Exp::Not(Box::new(conjunction(misses))))));
            }
        }
        Ok((conjunction(constraints), conjunction(covered)))
    }

    /// 在同一入口约束下检查是否可能发生跨步禁读，查询不污染随后进行的认证。
    pub fn permits_read(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        input: &Sample,
        read: Exp<Sym>,
    ) -> Result<bool, ExecError> {
        if read == Exp::Bool(false) {
            return Ok(false);
        }
        let tx = solver.start_transaction();
        solver.assert(read);
        let outcome = self.bind_input(solver, shared, input, true);
        solver.rollback_transaction(tx);
        Ok(outcome? != Some(false))
    }

    /// 在调用方的事务中绑定前态；与 J1 共用完全相同的读取绑定和可满足性检查。
    fn bind(&self, solver: &mut Solver<B>, shared: &SharedState<B>, sample: &Sample) -> Result<bool, ExecError> {
        Ok(self.bind_input(solver, shared, sample, false)? == Some(true))
    }

    fn bind_input(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        sample: &Sample,
        strict: bool,
    ) -> Result<Option<bool>, ExecError> {
        if !self.accepts_encoding_input(sample) {
            return Ok(Some(false));
        }
        for (name, value) in &sample.pre_registers {
            let Some(reg) = self.pre.get(name) else {
                continue;
            };
            let expr = equal(reg, value, shared, solver)?;
            match expr {
                Exp::Bool(true) => (),
                Exp::Bool(false) => return Ok(Some(false)),
                expr => solver.assert(expr),
            }
        }
        let (valid, covered) = self.read_conditions(solver, sample, true)?;
        if valid != Exp::Bool(true) {
            solver.assert(valid);
        }
        if covered != Exp::Bool(true) {
            if strict && solver.check_sat_with(&Exp::Not(Box::new(covered.clone())), SourceLoc::unknown()).is_sat()? {
                return Ok(None);
            }
            solver.assert(covered);
        }
        if !sat(solver)? {
            return Ok(Some(false));
        }
        // 先证明具体输入能到达，再报告真实错误；不可达叶子不参与接纳计数。
        if let Terminal::ExecutionError { message, location } = &self.terminal {
            return Err(ExecError::ReachableExecutionError { message: message.clone(), location: location.clone() });
        }
        Ok(Some(true))
    }

    /// 在已绑定 `input` 的同一事务中补齐 `judged` 物化出的增量前态约束，不再重跑 `sat`。
    fn bind_incremental(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        input: &Sample,
        judged: &Sample,
    ) -> Result<(), ExecError> {
        for (name, value) in &judged.pre_registers {
            if input.pre_registers.contains_key(name) {
                continue;
            }
            let Some(reg) = self.pre.get(name) else {
                continue;
            };
            match equal(reg, value, shared, solver)? {
                Exp::Bool(true) => (),
                Exp::Bool(false) => panic!("judge 具体化的前态寄存器 {name} 必须与当前路径模型一致"),
                expr => solver.assert(expr),
            }
        }
        Ok(())
    }

    fn concretize_judged(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        sample_id: u64,
        records: &[super::RegionMergeRecord<B>],
        signature: u64,
        mut consume: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> Result<(JudgedSample, Exp<Sym>), ExecError> {
        let timing = profile::Span::new("concretize");
        let order = super::merge_record::guard_order(records);
        let mut model = Model::new(solver);
        let mode = if records.is_empty() { "fork" } else { "merge" };
        let mut sample = self.materialize(&mut model, shared, mode, signature, None)?;
        sample.sample_id = sample_id;
        let mut guards = super::merge_record::model_guards(&mut model, records, &order)?;
        // 即使同值写没有改变最终标签，提交与否仍决定是否需要写权限。
        for (address, _, commit, read) in self.tag_accesses()? {
            if super::program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            if read {
                continue;
            }
            let changed = if model.concretize_guard(&commit)? {
                let actual = model.get_exp(&address)?.unwrap_exp();
                Exp::Not(Box::new(conjunction([commit, Exp::Eq(Box::new(address), Box::new(actual))])))
            } else {
                commit
            };
            guards.different = Exp::Or(Box::new(guards.different), Box::new(changed)).eval();
        }
        consume(&mut sample, &mut model)?;
        drop(model);
        drop(timing);
        Ok((
            JudgedSample {
                schema_version: 1,
                sample_id,
                path_signature: signature,
                guard_order: order.iter().map(|index| records[*index].record_id).collect(),
                guard_vector: guards.values.iter().map(|value| if *value { '1' } else { '0' }).collect(),
                guard_assignment: order
                    .iter()
                    .zip(&guards.values)
                    .map(|(index, value)| (records[*index].record_id.to_string(), *value))
                    .collect(),
                guard_unique: true,
                post_unique: true,
                sample,
            },
            guards.different,
        ))
    }

    fn inputs_bound(&self, input: &Sample) -> bool {
        self.pre.iter().all(|(name, value)| input.pre_registers.contains_key(name) || value.is_concrete())
    }

    /// 具体化时同址事件已折叠。有读取时必须在原始事件上重新建立逐字节绑定。
    pub fn certify_materialized_typed(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        sample: Sample,
        guard_vector: String,
        records: &[super::RegionMergeRecord<B>],
        signature: u64,
        facts: Option<&fast::FastFacts>,
        consume: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> CertifyResult<JudgedSample> {
        if !matches!(self.terminal, Terminal::ExecutionError { .. })
            && facts.is_some_and(fast::FastFacts::is_complete)
            && self.inputs_bound(&sample)
            && !self
                .memory
                .iter()
                .any(|event| matches!(event, Event::ReadMem { .. } | Event::WriteMem { tag_value: Some(_), .. }))
        {
            let order = super::merge_record::guard_order(records);
            assert_eq!(guard_vector.len(), order.len(), "原地认证守卫向量长度与路径记录不匹配");
            return Ok(CertifyOutcome::Accepted(JudgedSample {
                schema_version: 1,
                sample_id: sample.sample_id,
                path_signature: signature,
                guard_order: order.iter().map(|index| records[*index].record_id).collect(),
                guard_assignment: order
                    .iter()
                    .zip(guard_vector.bytes())
                    .map(|(index, b)| (records[*index].record_id.to_string(), b == b'1'))
                    .collect(),
                guard_vector,
                guard_unique: true,
                post_unique: true,
                sample,
            }));
        }
        match self.judge_typed(solver, shared, &sample, records, signature, facts, consume) {
            Ok(row) => Ok(row),
            Err(error) => CertifyOutcome::from_error(error),
        }
    }

    pub fn judge(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        input: &Sample,
        records: &[super::RegionMergeRecord<B>],
        signature: u64,
        consume: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> Result<Option<JudgedSample>, ExecError> {
        Self::legacy_row(self.judge_core(solver, shared, input, records, signature, false, consume)?)
    }

    fn legacy_row(outcome: CertifyOutcome<JudgedSample>) -> Result<Option<JudgedSample>, ExecError> {
        match outcome {
            CertifyOutcome::Accepted(row) => Ok(Some(row)),
            CertifyOutcome::Rejected(JudgeReject::NonUniqueGuard) => {
                Err(ExecError::Type("类不唯一：前态未确定活动守卫".into(), SourceLoc::unknown()))
            }
            CertifyOutcome::Rejected(JudgeReject::NonUniquePostState) => {
                Err(ExecError::Type("后态不唯一：同一前态存在不同结果或后态".into(), SourceLoc::unknown()))
            }
            CertifyOutcome::Rejected(JudgeReject::NoMatch) | CertifyOutcome::Unknown(UnknownReason::MissingInput) => {
                Ok(None)
            }
            _ => unreachable!("单路径判定结果无效"),
        }
    }

    pub fn judge_typed(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        input: &Sample,
        records: &[super::RegionMergeRecord<B>],
        signature: u64,
        facts: Option<&fast::FastFacts>,
        consume: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> Result<CertifyOutcome<JudgedSample>, ExecError> {
        if let Some(facts) = facts {
            return self.classify_core(solver, shared, input, records, signature, facts, true, consume);
        }
        self.judge_core(solver, shared, input, records, signature, true, consume)
    }

    /// 在 `bind_input` + `bind_incremental` 已证明可满足且所有入口确定后，沿路径定义与顺序访存做一次纯 Rust 惰性具体传播：
    /// 仅在 `different` 被严格求值为 `Some(false)` 时跳过 `guard_unique` 的 SMT 求解；遇重叠/未知活动写或未决子式一律返回 `false` 回退完整 SMT。
    fn refutes_different_ground(
        &self,
        solver: &Solver<B>,
        shared: &SharedState<B>,
        input: &Sample,
        judged: Option<&Sample>,
        different: &Exp<Sym>,
    ) -> Result<bool, ExecError> {
        fn bind_pre_val<B: BV>(
            reg: &Val<B>,
            val: &Value,
            solver: &Solver<B>,
            shared: &SharedState<B>,
            eval: &mut crate::smt::TraceGroundEvaluator<'_>,
        ) -> bool {
            match reg {
                Val::Symbolic(sym) => {
                    if let Some(ty) = solver.scalar_sort(*sym) {
                        if let Some(exp) = leaf_json_to_exp(&ty, val, shared) {
                            return eval.bind_constant_exp(*sym, &exp);
                        }
                    }
                    true
                }
                Val::MixedBits(segments) => {
                    let Some(bits_str) = val.get("bits").and_then(Value::as_str) else {
                        return true;
                    };
                    if !bits_str.bytes().all(|b| b == b'0' || b == b'1') {
                        return true;
                    }
                    let Some(total_width) = segments.iter().try_fold(0usize, |acc, seg| {
                        let w = match seg {
                            crate::ir::BitsSegment::Concrete(bv) => bv.len() as usize,
                            crate::ir::BitsSegment::Symbolic(sym) => solver.length(*sym)? as usize,
                        };
                        Some(acc + w)
                    }) else {
                        return true;
                    };
                    if bits_str.len() != total_width {
                        return true;
                    }
                    let mut offset = 0usize;
                    for seg in segments {
                        match seg {
                            crate::ir::BitsSegment::Concrete(bv) => {
                                offset += bv.len() as usize;
                            }
                            crate::ir::BitsSegment::Symbolic(sym) => {
                                let w = solver.length(*sym).unwrap() as usize;
                                let slice = &bits_str[offset..offset + w];
                                offset += w;
                                if (1..=129).contains(&w) {
                                    if let Some(exp) = crate::smt::smtlib::smt_bits_from_str(&format!("#b{slice}")) {
                                        if !eval.bind_constant_exp(*sym, &exp) {
                                            return false;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    true
                }
                Val::Struct(fields) => {
                    let Some(obj) = val.get("struct").and_then(Value::as_object) else {
                        return true;
                    };
                    if obj.len() != fields.len() {
                        return true;
                    }
                    for (field_name, field_val) in fields {
                        let key = zencode::decode(shared.symtab.to_str(*field_name));
                        if let Some(v) = obj.get(&key) {
                            if !bind_pre_val(field_val, v, solver, shared, eval) {
                                return false;
                            }
                        }
                    }
                    true
                }
                Val::Ctor(ctor_name, inner) => {
                    if val.get("ctor").and_then(Value::as_str)
                        == Some(&zencode::decode(shared.symtab.to_str(*ctor_name)))
                    {
                        if let Some(v) = val.get("value") {
                            return bind_pre_val(inner, v, solver, shared, eval);
                        }
                    }
                    true
                }
                Val::Vector(elems) | Val::List(elems) => {
                    let key = if matches!(reg, Val::Vector(_)) { "vector" } else { "list" };
                    let Some(arr) = val.get(key).and_then(Value::as_array) else {
                        return true;
                    };
                    if arr.len() != elems.len() {
                        return true;
                    }
                    for (elem, item) in elems.iter().zip(arr) {
                        if !bind_pre_val(elem, item, solver, shared, eval) {
                            return false;
                        }
                    }
                    true
                }
                _ => true,
            }
        }

        if *different == Exp::Bool(false) {
            return Ok(true);
        }
        if *different == Exp::Bool(true) {
            return Ok(false);
        }
        let Some(mut eval) = crate::smt::TraceGroundEvaluator::from_trace(solver.trace()).map_err(ExecError::Smt)?
        else {
            return Ok(false);
        };
        for (name, reg) in &self.pre {
            if let Some(val) = input.pre_registers.get(name).or_else(|| judged.and_then(|j| j.pre_registers.get(name)))
            {
                if !bind_pre_val(reg, val, solver, shared, &mut eval) {
                    return Ok(false);
                }
            }
        }
        let mut mem_bytes = ahash::AHashMap::with_capacity(input.pre_memory.len());
        let mut conflicted_bytes = ahash::AHashSet::new();
        for cell in &input.pre_memory {
            if let Some(byte) = cell.value {
                if cell.bytes != 1 {
                    return Ok(false);
                }
                if conflicted_bytes.contains(&cell.address) {
                    continue;
                }
                if let Some(prev) = mem_bytes.insert(cell.address, byte) {
                    if prev != byte {
                        mem_bytes.remove(&cell.address);
                        conflicted_bytes.insert(cell.address);
                    }
                }
            }
        }
        let mut tag_bits: ahash::AHashMap<u64, bool> = input.pre_tags.iter().map(|(&a, &b)| (a, b)).collect();
        let loc = SourceLoc::unknown();
        for (index, event) in self.memory.iter().enumerate() {
            if index % 32 == 0 && super::program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            match event {
                Event::ReadMem { address, value, bytes: count, tag_value, .. } => {
                    let active = match self.memory_guards.get(&index) {
                        Some(guard) => eval.eval(guard).map_err(ExecError::Smt)?.and_then(|v| v.boolean()),
                        None => Some(true),
                    };
                    if active != Some(true) {
                        continue;
                    }
                    let Ok(addr_exp) = smt_value(address, loc) else { continue };
                    let Some(base_addr) = eval.eval(&addr_exp).map_err(ExecError::Smt)?.and_then(|v| v.as_u64(64))
                    else {
                        continue;
                    };
                    if let Some(Val::Symbolic(tag_sym)) = tag_value {
                        if solver.length(*tag_sym) == Some(1) {
                            if let Some(&bit) = tag_bits.get(&base_addr) {
                                if !eval.bind_u64(*tag_sym, u64::from(bit), 1) {
                                    return Ok(false);
                                }
                            }
                        }
                    }
                    if let Val::Symbolic(val_sym) = value {
                        if (1..=16).contains(count) && solver.length(*val_sym) == Some(8 * *count) {
                            let mut buf = [0u8; 16];
                            let count_usize = *count as usize;
                            let all_known = (0..count_usize).all(|offset| {
                                if let Some(&b) = mem_bytes.get(&base_addr.wrapping_add(offset as u64)) {
                                    buf[offset] = b;
                                    true
                                } else {
                                    false
                                }
                            });
                            if all_known && !eval.bind_le_bytes(*val_sym, &buf[..count_usize]) {
                                return Ok(false);
                            }
                        }
                    }
                }
                Event::WriteMem { address, data, bytes: count, value, opts, tag_value, .. } => {
                    let mut commit_exp = if opts.is_exclusive() { Exp::Var(*value) } else { Exp::Bool(true) };
                    if let Some(guard) = self.memory_guards.get(&index) {
                        commit_exp = Exp::And(Box::new(guard.clone()), Box::new(commit_exp));
                    }
                    let commit = eval.eval(&commit_exp).map_err(ExecError::Smt)?.and_then(|v| v.boolean());
                    if commit == Some(false) {
                        continue;
                    }
                    let base_addr = match smt_value(address, loc) {
                        Ok(addr_exp) => eval.eval(&addr_exp).map_err(ExecError::Smt)?.and_then(|v| v.as_u64(64)),
                        Err(_) => None,
                    };
                    if let Some(tag) = tag_value {
                        match base_addr {
                            Some(addr) => {
                                let known_tag = if commit == Some(true) {
                                    match smt_value(tag, loc) {
                                        Ok(tag_exp) => eval
                                            .eval(&tag_exp)
                                            .map_err(ExecError::Smt)?
                                            .and_then(|v| v.as_u64(1))
                                            .map(|b| b != 0),
                                        Err(_) => None,
                                    }
                                } else {
                                    None
                                };
                                match known_tag {
                                    Some(bit) => {
                                        tag_bits.insert(addr, bit);
                                    }
                                    None => {
                                        tag_bits.remove(&addr);
                                    }
                                }
                            }
                            None => tag_bits.clear(),
                        }
                    }
                    if *count > 0 {
                        match base_addr {
                            Some(addr) => {
                                let known_data = if commit == Some(true) {
                                    match smt_value(data, loc) {
                                        Ok(data_exp) => eval.eval(&data_exp).map_err(ExecError::Smt)?,
                                        Err(_) => None,
                                    }
                                } else {
                                    None
                                };
                                for offset in 0..*count {
                                    let byte_addr = addr.wrapping_add(u64::from(offset));
                                    if let Some(byte) = known_data.and_then(|v| v.extract_byte(offset)) {
                                        mem_bytes.insert(byte_addr, byte);
                                    } else {
                                        mem_bytes.remove(&byte_addr);
                                    }
                                }
                            }
                            None => mem_bytes.clear(),
                        }
                    }
                }
                _ => (),
            }
        }
        Ok(eval.eval(different).map_err(ExecError::Smt)?.and_then(|v| v.boolean()) == Some(false))
    }

    fn judge_core(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        input: &Sample,
        records: &[super::RegionMergeRecord<B>],
        signature: u64,
        strict: bool,
        mut consume: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> Result<CertifyOutcome<JudgedSample>, ExecError> {
        assert_eq!(solver.transaction_depth(), 0, "judge 必须在路径结束后运行");
        let timing = profile::Span::new("savepoint");
        let tx = solver.start_transaction();
        drop(timing);
        let outcome = (|| {
            let accepted = {
                let timing = profile::Span::new("bind");
                let accepted = self.bind_input(solver, shared, input, strict)?;
                drop(timing);
                accepted
            };
            if accepted != Some(true) {
                return Ok(if accepted.is_none() {
                    CertifyOutcome::Unknown(UnknownReason::MissingInput)
                } else {
                    CertifyOutcome::Rejected(JudgeReject::NoMatch)
                });
            }
            let (mut judged, different) =
                self.concretize_judged(solver, shared, input.sample_id, records, signature, &mut consume)?;
            // 具体化得到的自由入口不能反过来证明自身唯一。先在原绑定下排除其他取值。
            if strict && !self.inputs_bound(input) {
                let mut missing = Vec::new();
                for (name, reg) in &self.pre {
                    if !input.pre_registers.contains_key(name) && !reg.is_concrete() {
                        missing.push(equal(reg, &judged.sample.pre_registers[name], shared, solver)?);
                    }
                }
                if solver.check_sat_with(&Exp::Not(Box::new(conjunction(missing))), SourceLoc::unknown()).is_sat()? {
                    return Ok(CertifyOutcome::Unknown(UnknownReason::MissingInput));
                }
            }
            if strict {
                // strict 模式下缺失输入已在上方证明唯一，可提前绑定以供 guard_unique 复用。
                self.bind_incremental(solver, shared, input, &judged.sample)?;
            }
            let timing = profile::Span::new("guard_unique");
            if !self.refutes_different_ground(solver, shared, input, strict.then_some(&judged.sample), &different)? {
                #[cfg(test)]
                TEST_GUARD_UNIQUE_SMT_CALLS.with(|c| c.set(c.get() + 1));
                match solver.check_sat_with(&different, SourceLoc::unknown()) {
                    SmtResult::Unsat => (),
                    SmtResult::Sat => return Ok(CertifyOutcome::Rejected(JudgeReject::NonUniqueGuard)),
                    SmtResult::Unproven(error) => return Err(ExecError::Unproven(error)),
                    SmtResult::Error(error) => return Err(ExecError::Smt(error)),
                }
            }
            drop(timing);
            if !strict {
                self.bind_incremental(solver, shared, input, &judged.sample)?;
            }
            let mut nondeterministic = BTreeSet::new();
            if !self.check_post_bound(solver, shared, &judged.sample, &mut nondeterministic, &BTreeMap::new())? {
                return Ok(CertifyOutcome::Rejected(JudgeReject::NonUniquePostState));
            }
            judged.sample.checks.nondeterministic_registers = nondeterministic;
            judged
                .sample
                .pre_tags
                .extend(input.pre_tags.iter().filter(|(a, _)| judged.sample.post_tags.contains_key(a)));
            Ok(CertifyOutcome::Accepted(judged))
        })();
        let timing = profile::Span::new("rollback");
        solver.rollback_transaction(tx);
        drop(timing);
        outcome
    }

    pub fn check(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        sample: &Sample,
    ) -> Result<Option<bool>, ExecError> {
        self.check_with_installation(solver, shared, sample, &BTreeMap::new())
    }

    fn check_with_installation(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        sample: &Sample,
        installed: &BTreeMap<u64, u8>,
    ) -> Result<Option<bool>, ExecError> {
        let mut nondeterministic = BTreeSet::new();
        let checked = self.check_post(solver, shared, sample, &mut nondeterministic, installed)?;
        if checked != Some(true) {
            return Ok(checked);
        }
        Ok(Some(
            nondeterministic == sample.checks.nondeterministic_registers
                && self.check_register_witness(solver, shared, sample)?,
        ))
    }

    /// 在独立事务中同时约束见证的所有寄存器。不能让见证约束参与后态唯一性证明。
    pub fn check_register_witness(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        sample: &Sample,
    ) -> Result<bool, ExecError> {
        let mut values = Vec::new();
        for name in &sample.checks.nondeterministic_registers {
            let (Some(reg), Some(value)) = (self.post.get(name), sample.post_registers.get(name)) else {
                return Ok(false);
            };
            values.push((reg, value));
        }
        self.check_witness_values(solver, shared, sample, &values)
    }

    /// 同一步产生的寄存器和部分写入后仍保留的字段必须共享一个求解模型。
    pub fn check_witness_values(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        sample: &Sample,
        values: &[(&Val<B>, &Value)],
    ) -> Result<bool, ExecError> {
        if values.is_empty() {
            return Ok(true);
        }
        assert_eq!(solver.transaction_depth(), 0, "见证复核必须在路径结束后运行");
        let tx = solver.start_transaction();
        let outcome = (|| {
            for &(reg, value) in values {
                let condition = equal(reg, value, shared, solver)?;
                solver.assert(condition);
            }
            // bind 加入同一前态及内存读约束，最后只查询一次可满足性。
            self.bind(solver, shared, sample)
        })();
        solver.rollback_transaction(tx);
        outcome
    }

    fn check_post(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        sample: &Sample,
        nondeterministic: &mut BTreeSet<String>,
        installed: &BTreeMap<u64, u8>,
    ) -> Result<Option<bool>, ExecError> {
        assert_eq!(solver.transaction_depth(), 0, "成员检查必须在路径结束后运行");
        let timing = profile::Span::new("savepoint");
        let tx = solver.start_transaction();
        drop(timing);
        let outcome = (|| {
            let timing = profile::Span::new("recheck_bind");
            let accepted = self.bind(solver, shared, sample)?;
            drop(timing);
            if !accepted {
                return Ok(None);
            }
            self.check_post_bound(solver, shared, sample, nondeterministic, installed).map(Some)
        })();
        let timing = profile::Span::new("rollback");
        solver.rollback_transaction(tx);
        drop(timing);
        outcome
    }

    fn check_post_bound(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        sample: &Sample,
        nondeterministic: &mut BTreeSet<String>,
        installed: &BTreeMap<u64, u8>,
    ) -> Result<bool, ExecError> {
        let timing = profile::Span::new("post_prepare");
        let accesses = self.defined_accesses(solver)?;
        let mut checks = Vec::new();
        checks.push((None, Exp::Bool(self.terminal == sample.terminal)));
        checks.push((None, equal(&self.result, &sample.result, shared, solver)?));
        let ExpectedStateChecks { written_registers, preserved_registers, .. } = &sample.checks;
        if written_registers
            .iter()
            .chain(preserved_registers)
            .any(|name| !self.register_write_guards.contains_key(name))
        {
            return Ok(false);
        }
        for (name, guard) in &self.register_write_guards {
            let written = written_registers.contains(name);
            if preserved_registers.contains(name) != (!written && self.pre.contains_key(name)) {
                return Ok(false);
            }
            checks.push((None, if written { guard.clone() } else { Exp::Not(Box::new(guard.clone())).eval() }));
        }
        for (name, value) in &sample.post_registers {
            if self.register_write_guards.contains_key(name) && !written_registers.contains(name) {
                if sample.pre_registers.get(name) != Some(value) {
                    return Ok(false);
                }
                continue;
            }
            if self.pre.get(name) == self.post.get(name) && sample.pre_registers.get(name) == Some(value) {
                continue;
            }
            let Some(reg) = self.post.get(name) else { return Ok(false) };
            let condition = equal(reg, value, shared, solver)?;
            checks.push((Some(name), condition));
        }
        let mut written_memory = sample.checks.written_memory.clone();
        for cell in &sample.post_memory {
            let byte = cell.value.expect("后置内存必须具体");
            let mut written = Exp::Bool(false);
            // 目标已核对的辅助安装字节可保持原值。实际访问和提交写仍逐项验证。
            let (mut seen, mut final_value) = match installed.get(&cell.address) {
                Some(value) => (Exp::Bool(true), Exp::Bits64(B64::new(u64::from(*value), 8))),
                None => (Exp::Bool(false), Exp::Bits64(B64::new(0, 8))),
            };
            for (index, (address, value, commit, read)) in accesses.iter().enumerate() {
                if index % 32 == 0 && super::program_control::stopping() {
                    return Err(ExecError::ProgramStopped);
                }
                let hit = Exp::And(
                    Box::new(commit.clone()),
                    Box::new(Exp::Eq(Box::new(address.clone()), Box::new(Exp::Bits64(B64::new(cell.address, 64))))),
                );
                if !read {
                    written = Exp::Or(Box::new(written), Box::new(hit.clone()));
                }
                seen = Exp::Or(Box::new(seen), Box::new(hit.clone()));
                final_value = Exp::Ite(Box::new(hit), Box::new(value.clone()), Box::new(final_value));
            }
            // 同值写入不会改变最终字节，仍须独立证明至少一次已提交写入的条件。
            let expected_write = written_memory.remove(&cell.address);
            checks.push((None, if expected_write { written } else { Exp::Not(Box::new(written)).eval() }));
            checks.push((
                None,
                Exp::And(
                    Box::new(seen),
                    Box::new(Exp::Eq(Box::new(final_value), Box::new(Exp::Bits64(B64::new(byte as u64, 8))))),
                ),
            ));
        }
        if !written_memory.is_empty() {
            return Ok(false);
        }
        // 后置足迹也必须相等；额外触碰样本之外的字节不能被漏报为一致。
        for (address, _, commit, _) in &accesses {
            if super::program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            let covered = sample.post_memory.iter().fold(Exp::Bool(false), |covered, cell| {
                Exp::Or(
                    Box::new(covered),
                    Box::new(Exp::Eq(Box::new(address.clone()), Box::new(Exp::Bits64(B64::new(cell.address, 64))))),
                )
            });
            checks.push((None, Exp::Or(Box::new(Exp::Not(Box::new(commit.clone()))), Box::new(covered))));
        }
        let tags = self.tag_accesses()?;
        for (&a, &bit) in &sample.post_tags {
            let mut seen = Exp::Bool(false);
            let mut last = Exp::Bool(false);
            for (index, (address, value, commit, _)) in tags.iter().enumerate() {
                if index % 32 == 0 && super::program_control::stopping() {
                    return Err(ExecError::ProgramStopped);
                }
                let hit = conjunction([
                    commit.clone(),
                    Exp::Eq(Box::new(address.clone()), Box::new(crate::smt::smtlib::bits64(a, 64))),
                ]);
                seen = Exp::Or(Box::new(seen), Box::new(hit.clone()));
                last = Exp::Ite(
                    Box::new(hit),
                    Box::new(Exp::Eq(Box::new(value.clone()), Box::new(crate::smt::smtlib::bits64(u64::from(bit), 1)))),
                    Box::new(last),
                );
            }
            checks.push((None, conjunction([seen, last])));
        }
        for (address, _, commit, _) in tags {
            if super::program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            let outside = conjunction(sample.post_tags.keys().map(|&a| {
                Exp::Not(Box::new(Exp::Eq(Box::new(address.clone()), Box::new(crate::smt::smtlib::bits64(a, 64)))))
            }));
            checks.push((None, Exp::Not(Box::new(conjunction([commit, outside]))).eval()));
        }
        if checks.iter().any(|(_, condition)| matches!(condition, Exp::Bool(false))) {
            return Ok(false);
        }
        checks.retain(|(_, condition)| !matches!(condition, Exp::Bool(true)));
        drop(timing);
        while !checks.is_empty() {
            let timing = profile::Span::new("post_unique");
            let same = conjunction(checks.iter().map(|(_, condition)| condition.clone()));
            if !solver.check_sat_with(&Exp::Not(Box::new(same)), SourceLoc::unknown()).is_sat()? {
                break;
            }
            let mut counterexample = Model::new(solver);
            let count = checks.len();
            let mut remaining = Vec::new();
            for (register, condition) in checks {
                if counterexample.concretize_guard(&condition)? {
                    remaining.push((register, condition));
                } else {
                    let Some(name) = register else { return Ok(false) };
                    nondeterministic.insert(name.clone());
                }
            }
            assert!(remaining.len() < count, "后态反例必须违反至少一个待证条件");
            checks = remaining;
            drop(timing);
        }
        Ok(true)
    }
    #[cfg(test)]
    fn materialize_per_byte(
        &self,
        model: &mut Model<B>,
        shared: &SharedState<B>,
        mode: &str,
        signature: u64,
        class_id: Option<usize>,
    ) -> Result<Sample, ExecError> {
        model.set_complete_model(true);
        let mut registers = |values: &BTreeMap<String, Val<B>>| -> Result<BTreeMap<String, Value>, ExecError> {
            values.iter().map(|(name, value)| Ok((name.clone(), materialized(value, model, shared)?))).collect()
        };
        let pre_registers = registers(&self.pre)?;
        let post_registers = registers(&self.post)?;
        let mut checks = self.concretize_register_checks(model)?;
        let mut pre = BTreeMap::new();
        let mut post = BTreeMap::new();
        for (address, value, commit, read) in self.accesses()? {
            if !matches!(model.get_exp(&commit)?.unwrap_exp(), Exp::Bool(true)) {
                continue;
            }
            let address = match model.get_exp(&address)?.unwrap_exp() {
                Exp::Bits64(value) => value.lower_u64(),
                value => panic!("地址必须为64位：{value:?}"),
            };
            let value = match model.get_exp(&value)?.unwrap_exp() {
                Exp::Bits64(value) => value.lower_u64() as u8,
                value => panic!("内存必须为字节：{value:?}"),
            };
            pre.entry(address).or_insert(if read { Some(value) } else { None });
            post.insert(address, Some(value));
            if !read {
                checks.written_memory.insert(address);
            }
        }
        let cells = |map: BTreeMap<u64, Option<u8>>| {
            map.into_iter().map(|(address, value)| MemoryCell { address, value, bytes: 1 }).collect()
        };
        let (result, ret_val) = self.sample_result(model, shared)?;
        Ok(Sample {
            clause_id: String::new(),
            terminal: self.terminal.clone(),
            schema_version: 1,
            sample_id: 0,
            mode: mode.into(),
            path_signature: signature,
            class_id,
            truncated: false,
            pre_registers,
            post_registers,
            checks,
            isa_state: BTreeMap::new(),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: cells(pre),
            post_memory: cells(post),
            result,
            ret_val,
            shadow: None,
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum JudgeReject {
    InvalidInput(String),
    NoMatch,
    NonUniquePostState,
    NonUniqueGuard,
    UninstallableLayout,
    AmbiguousCrossPath,
    PostStateMismatch,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum UnknownReason {
    Relocation,
    IncompleteCoverage,
    AddressConflict,
    StateConflict,
    MissingInput,
    SoftTimeout,
}

pub enum CertifyOutcome<T> {
    Accepted(T),
    Rejected(JudgeReject),
    Unknown(UnknownReason),
}

#[derive(Debug)]
pub enum CertifyFatal {
    InvalidCorpus(String),
    Stopped,
    Internal(ExecError),
}

impl<T> CertifyOutcome<T> {
    /// 区分求解未决、全局停止与内部错误。
    pub fn from_error(error: ExecError) -> CertifyResult<T> {
        match error {
            ExecError::ProgramStopped | ExecError::Smt(crate::error::SmtError::ProgramStopped) => {
                Err(CertifyFatal::Stopped)
            }
            ExecError::Unproven(_)
            | ExecError::Smt(
                crate::error::SmtError::Z3Timeout(_)
                | crate::error::SmtError::DeferredQuery { .. }
                | crate::error::SmtError::Z3ResourceExhausted(_)
                | crate::error::SmtError::Z3Unknown(_),
            ) => Ok(Self::Unknown(UnknownReason::SoftTimeout)),
            error => Err(CertifyFatal::Internal(error)),
        }
    }
}

pub type CertifyResult<T> = Result<CertifyOutcome<T>, CertifyFatal>;

/// 每个（输入样本，接纳路径）一行；类号由使用方按规范守卫向量反查。
#[derive(Clone, Serialize)]
pub struct JudgedSample {
    pub schema_version: u32,
    pub sample_id: u64,
    pub path_signature: u64,
    pub guard_order: Vec<usize>,
    pub guard_vector: String,
    pub guard_assignment: BTreeMap<String, bool>,
    pub guard_unique: bool,
    /// 除显式登记的非确定寄存器值外，所有待核对的后态均已证明唯一。
    pub post_unique: bool,
    pub sample: Sample,
}

pub struct SampleWriter {
    path: std::path::PathBuf,
    file: Mutex<(std::fs::File, u64)>,
    next: std::sync::atomic::AtomicU64,
}

/// 只保留固定宽度布尔值的文件位置，不保留完整样本。
pub struct SamplePosition(u64);

impl SampleWriter {
    pub fn open(path: &std::path::Path) -> Self {
        // 不能使用 O_APPEND：Linux 上它也会让 pwrite 忽略补写位置。
        let mut file = std::fs::OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(path)
            .expect("打开样本文件失败");
        let mut next = 0;
        for line in std::io::BufReader::new(file.try_clone().unwrap()).lines() {
            let sample: Sample = serde_json::from_str(&line.expect("读取已有样本失败")).expect("已有样本行损坏");
            next = next.max(sample.sample_id.checked_add(1).expect("样本编号溢出"));
        }
        let end = file.seek(SeekFrom::End(0)).unwrap();
        Self { path: path.to_path_buf(), file: Mutex::new((file, end)), next: std::sync::atomic::AtomicU64::new(next) }
    }
    pub fn append(&self, mut sample: Sample) -> SamplePosition {
        sample.sample_id = self.next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        self.append_assigned(&sample)
    }

    fn append_assigned(&self, sample: &Sample) -> SamplePosition {
        let mut line = serde_json::to_vec(&sample).expect("样本序列化失败");
        // Sample 的字段顺序保证这个键先于所有用户数据；false 和 true+空格均占五字节。
        let key = b"\"truncated\":";
        let position = line.windows(key.len()).position(|bytes| bytes == key).unwrap() + key.len();
        if sample.truncated {
            line.insert(position + 4, b' ');
        }
        line.push(b'\n');
        let mut file = self.file.lock().unwrap();
        let position = SamplePosition(file.1.checked_add(position as u64).unwrap());
        file.0.write_all(&line).expect("追加样本失败");
        file.1 = file.1.checked_add(line.len() as u64).unwrap();
        position
    }

    /// 枚举收尾后补齐原 v1 字段，不追加非样本记录，也不移动其他行。
    pub fn set_truncated(&self, position: SamplePosition, truncated: bool) {
        let file = self.file.lock().unwrap();
        file.0.write_all_at(if truncated { b"true " } else { b"false" }, position.0).expect("补写样本截断标志失败");
    }
}

pub struct SampleChecker {
    pub samples: Vec<Sample>,
    counts: Mutex<Vec<(usize, usize, usize)>>,
    inconsistent: Mutex<Vec<(u64, u64)>>,
    execution_errors: Mutex<Vec<(u64, u64, String, String)>>,
    judge_output: Option<Mutex<std::fs::File>>,
}
impl SampleChecker {
    pub fn new(samples: Vec<Sample>) -> Self {
        Self {
            counts: Mutex::new(vec![(0, 0, 0); samples.len()]),
            samples,
            inconsistent: Mutex::new(Vec::new()),
            execution_errors: Mutex::new(Vec::new()),
            judge_output: None,
        }
    }
    pub fn with_judge_output(mut self, path: &std::path::Path) -> Result<Self, String> {
        self.judge_output =
            Some(Mutex::new(std::fs::File::create(path).map_err(|error| format!("创建 judge 输出失败：{error}"))?));
        Ok(self)
    }
    pub fn load(path: &std::path::Path, limit: Option<usize>) -> Result<Self, String> {
        Self::load_mode(path, limit, false)
    }
    /// 常驻原型允许输入省略期望后态；J1 的严格加载保持不变。
    pub fn load_judge_inputs(path: &std::path::Path) -> Result<Self, String> {
        profile::reset();
        let timing = profile::Span::new("json_read");
        let result = Self::load_mode(path, None, true);
        drop(timing);
        eprintln!("[JUDGE_RESIDENT_INPUT] {}", serde_json::to_string(&profile::take()).unwrap());
        result
    }
    fn load_mode(path: &std::path::Path, limit: Option<usize>, judge_only: bool) -> Result<Self, String> {
        let file = std::fs::File::open(path).map_err(|error| format!("读取样本失败：{error}"))?;
        let lines = std::io::BufReader::new(file).lines();
        let parse = |(line, text): (usize, std::io::Result<String>)| {
            let text = text.map_err(|error| error.to_string())?;
            let sample: Sample = if judge_only {
                let mut input: Value =
                    serde_json::from_str(&text).map_err(|error| format!("样本第{}行：{error}", line + 1))?;
                let fields = input.as_object_mut().ok_or("输入必须是 JSON 对象")?;
                for (name, value) in [
                    ("post_registers", json!({})),
                    ("post_memory", json!([])),
                    ("result", Value::Null),
                    ("ret_val", json!("")),
                ] {
                    fields.insert(name.into(), value);
                }
                serde_json::from_value(input)
            } else {
                serde_json::from_str(&text)
            }
            .map_err(|error| format!("样本第{}行：{error}", line + 1))?;
            if sample.schema_version != 1 {
                return Err("不支持的样本版本".into());
            }
            Ok(sample)
        };
        let samples = match limit {
            Some(limit) => lines.take(limit).enumerate().map(parse).collect::<Result<Vec<_>, String>>()?,
            None => lines.enumerate().map(parse).collect::<Result<Vec<_>, String>>()?,
        };
        let mut ids = std::collections::HashSet::new();
        for sample in &samples {
            if !ids.insert(sample.sample_id) {
                return Err(format!("重复样本 id：{}", sample.sample_id));
            }
        }
        Ok(Self::new(samples))
    }
    /// 只按前态判定一个输入，不读取输入期望；全体路径共用计数以拒绝重复接纳。
    pub fn judge_only<B: BV>(
        &self,
        index: usize,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        signature: u64,
        records: &[super::RegionMergeRecord<B>],
        consume: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
        restore: impl Fn(&Sample, &mut Sample),
    ) -> Result<Option<JudgedSample>, ExecError> {
        let mut judged = self.record_execution_error(
            index,
            signature,
            path.judge(solver, shared, &self.samples[index], records, signature, consume),
        )?;
        self.record_judged(index, judged.as_mut(), false, restore)?;
        Ok(judged)
    }

    pub fn classify_only<B: BV>(
        &self,
        index: usize,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        signature: u64,
        records: &[super::RegionMergeRecord<B>],
        facts: &fast::FastFacts,
        consume: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
        restore: impl Fn(&Sample, &mut Sample),
    ) -> Result<Option<JudgedSample>, ExecError> {
        let mut judged = self.record_execution_error(
            index,
            signature,
            path.classify(solver, shared, &self.samples[index], records, signature, facts, consume),
        )?;
        self.record_judged(index, judged.as_mut(), true, restore)?;
        Ok(judged)
    }

    fn record_execution_error<T>(
        &self,
        index: usize,
        signature: u64,
        result: Result<Option<T>, ExecError>,
    ) -> Result<Option<T>, ExecError> {
        match result {
            Err(ExecError::ReachableExecutionError { message, location }) => {
                let sample_id = self.samples[index].sample_id;
                self.execution_errors.lock().unwrap().push((sample_id, signature, message, location));
                Ok(None)
            }
            result => result,
        }
    }

    fn record_judged(
        &self,
        index: usize,
        judged: Option<&mut JudgedSample>,
        buffered: bool,
        restore: impl Fn(&Sample, &mut Sample),
    ) -> Result<(), ExecError> {
        if let Some(judged) = judged {
            restore(&self.samples[index], &mut judged.sample);
            let timing = profile::Span::new("json_write");
            let line = (buffered && self.judge_output.is_some()).then(|| {
                let mut line = serde_json::to_vec(judged).expect("judge 输出序列化失败");
                line.push(b'\n');
                line
            });
            let mut counts = self.counts.lock().unwrap();
            if counts[index].0 != 0 {
                return Err(ExecError::Type(format!("多条路径接纳输入：{}", judged.sample_id), SourceLoc::unknown()));
            }
            counts[index].0 += 1;
            if buffered {
                drop(counts);
            }
            if let Some(output) = &self.judge_output {
                let mut output = output.lock().unwrap();
                if let Some(line) = &line {
                    output.write_all(line).expect("写入 judge 输出失败");
                } else {
                    serde_json::to_writer(&mut *output, &*judged).expect("judge 输出序列化失败");
                    output.write_all(b"\n").expect("写入 judge 输出失败");
                }
            }
            drop(timing);
        }
        Ok(())
    }

    pub fn check_path<B: BV>(
        &self,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        signature: u64,
    ) -> Result<(), ExecError> {
        assert!(self.judge_output.is_none(), "judge 输出必须提供合并记录和 ISA 状态回调");
        self.check_path_with_judge(path, solver, shared, signature, &[], |_, _| Ok(()))
    }
    pub fn check_path_with_judge<B: BV>(
        &self,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        signature: u64,
        records: &[super::RegionMergeRecord<B>],
        consume: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> Result<(), ExecError> {
        self.check_path_with_installation(path, solver, shared, signature, records, consume, |_, _| {})
    }

    pub fn check_path_with_installation<B: BV>(
        &self,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        signature: u64,
        records: &[super::RegionMergeRecord<B>],
        mut consume: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
        restore: impl Fn(&Sample, &mut Sample),
    ) -> Result<(), ExecError> {
        for (index, sample) in self.samples.iter().enumerate() {
            let mut installed = BTreeMap::new();
            if !sample.pre_memory.is_empty() {
                let mut extra = sample.clone();
                extra.pre_memory.clear();
                restore(sample, &mut extra);
                installed.extend(extra.pre_memory.iter().filter_map(|c| c.value.map(|b| (c.address, b))));
            }
            if let Some(consistent) = self.record_execution_error(
                index,
                signature,
                path.check_with_installation(solver, shared, sample, &installed),
            )? {
                if let Some(output) = &self.judge_output {
                    let mut judged = path
                        .judge(solver, shared, sample, records, signature, &mut consume)?
                        .expect("J1 接纳的输入必须可被 judge 接纳");
                    restore(sample, &mut judged.sample);
                    let mut output = output.lock().unwrap();
                    serde_json::to_writer(&mut *output, &judged).expect("judge 输出序列化失败");
                    output.write_all(b"\n").expect("写入 judge 输出失败");
                }
                let mut counts = self.counts.lock().unwrap();
                counts[index].0 += 1;
                if consistent {
                    counts[index].1 += 1;
                } else {
                    counts[index].2 += 1;
                    self.inconsistent.lock().unwrap().push((sample.sample_id, signature));
                }
            }
        }
        Ok(())
    }
    pub fn report(&self) -> Value {
        let counts = self.counts.lock().unwrap();
        let mut inconsistent = self.inconsistent.lock().unwrap().clone();
        inconsistent.sort();
        let mut errors = self.execution_errors.lock().unwrap().clone();
        errors.sort_unstable();
        let mut report = json!({"schema_version":1,"sample_total":self.samples.len(),"samples":self.samples.iter().zip(counts.iter()).map(|(sample,(accepted,consistent,inconsistent))|json!({"sample_id":sample.sample_id,"accepted_paths":accepted,"consistent_paths":consistent,"inconsistent_paths":inconsistent})).collect::<Vec<_>>(),"unaccepted_sample_ids":self.samples.iter().zip(counts.iter()).filter(|(_,count)|count.0==0).map(|(sample,_)|sample.sample_id).collect::<Vec<_>>(),"inconsistent":inconsistent});
        if !errors.is_empty() {
            report["execution_errors"] = json!(errors
                .into_iter()
                .map(|(sample_id, signature, message, location)| {
                    json!({"sample_id":sample_id,"path_signature":signature,"message":message,"location":location})
                })
                .collect::<Vec<_>>());
        }
        report
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn unknown_z3_acceptance_is_an_error() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = crate::smt::Context::new(crate::smt::Config::new());
        let mut solver = Solver::<crate::bitvector::b64::B64>::new(&context);
        let result = crate::smt::test_queries::with_results([Some(z3_sys::Z3_L_UNDEF)], || super::sat(&mut solver));
        assert!(matches!(result, Err(ExecError::Smt(crate::error::SmtError::Z3Unknown(_)))));
    }

    use super::*;
    use crate::bitvector::b64::B64;
    use crate::smt::{Config, Context};

    #[test]
    fn sail_exception_sample_rejects_only_the_selected_poison_arm() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let guard = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
        let shared = SharedState::empty(crate::ir::Symtab::new());
        let terminal = Terminal::SailException { throw_location: "fixture:1".into() };
        let path = SamplePath {
            terminal: terminal.clone(),
            pre: BTreeMap::new(),
            post: BTreeMap::from([("x".into(), Val::Guarded(guard, Box::new((Val::Poison, Val::Bool(true)))))]),
            result: Val::Bool(false),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::from([("x".into(), Exp::Bool(true))]),
        };
        let checkpoint = crate::smt::checkpoint(&mut solver);
        solver.assert(Exp::Not(Box::new(Exp::Var(guard))));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), crate::smt::SmtResult::Sat);
        let sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
        assert_eq!(sample.terminal, terminal);
        assert_eq!(sample.post_registers, BTreeMap::from([("x".into(), json!({"bool": true}))]));

        let mut solver = Solver::from_checkpoint(&context, checkpoint);
        solver.assert(Exp::Var(guard));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), crate::smt::SmtResult::Sat);
        assert!(matches!(path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None),
            Err(ExecError::Type(reason, _)) if reason == "样本包含活动的 Poison"
        ));
    }

    #[test]
    fn arm_error_leaf_judge_ignores_unsat_and_never_accepts_sat() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let input = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
        let mut path = SamplePath {
            terminal: Terminal::Normal,
            pre: BTreeMap::from([("x".into(), Val::Symbolic(input))]),
            post: BTreeMap::new(),
            result: Val::Unit,
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        let shared = SharedState::empty(crate::ir::Symtab::new());
        assert!(sat(&mut solver).unwrap());
        let mut sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
        sample.pre_registers.insert("x".into(), json!({"bool":false}));
        let checker = SampleChecker::new(vec![sample]);
        path.terminal =
            Terminal::ExecutionError { message: "臂内类型错误".into(), location: "test.sail:4".into() };
        solver.assert(Exp::Var(input));
        assert!(checker
            .judge_only(0, &path, &mut solver, &shared, 1, &[], |_, _| panic!("失败叶子不得具体化"), |_, _| {})
            .unwrap()
            .is_none());
        assert!(path.check(&mut solver, &shared, &checker.samples[0]).unwrap().is_none());
        let mut reachable = checker.samples[0].clone();
        reachable.pre_registers.insert("x".into(), json!({"bool":true}));
        let error =
            path.judge(&mut solver, &shared, &reachable, &[], 1, |_, _| panic!("失败叶子不得具体化")).err().unwrap();
        assert!(error.to_string().contains("可达执行错误叶子"));
        assert!(matches!(path.check(&mut solver, &shared, &reachable),
            Err(ExecError::ReachableExecutionError {message, location}) if message == "臂内类型错误" && location == "test.sail:4"
        ));
        reachable.sample_id = 7;
        let both = SampleChecker::new(vec![checker.samples[0].clone(), reachable.clone()]);
        assert!(both
            .judge_only(1, &path, &mut solver, &shared, 17, &[], |_, _| panic!("失败叶子不得具体化"), |_, _| {})
            .unwrap()
            .is_none());
        assert_eq!(both.report()["samples"][1]["accepted_paths"], 0);
        assert_eq!(
            both.report()["execution_errors"][0],
            json!({
                "sample_id":7, "path_signature":17, "message":"臂内类型错误", "location":"test.sail:4"
            })
        );
        assert_eq!(solver.transaction_depth(), 0);
        assert_eq!(checker.report()["samples"][0]["accepted_paths"], 0);
        let facts: fast::FastFacts = crate::executor::path_cache::Facts {
            proof_version: Some(2),
            guard_unique: true,
            post_unique: true,
            simple_pre: true,
        }
        .into();
        assert!(path
            .classify(&mut solver, &shared, &checker.samples[0], &[], 1, &facts, |_, _| panic!("失败叶子不得具体化"))
            .unwrap()
            .is_none());
        assert!(matches!(
            path.classify(&mut solver, &shared, &reachable, &[], 1, &facts, |_, _| panic!("失败叶子不得具体化")),
            Err(ExecError::ReachableExecutionError {message, location}) if message == "臂内类型错误" && location == "test.sail:4"
        ));
        assert_eq!(path.export_dag(&solver, &shared, &[], 1)["certification"], "uncertified");
        assert!(sat(&mut solver).unwrap());
        assert!(matches!(path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None),
            Err(ExecError::Type(reason, _)) if reason == "执行错误叶子不能导出样本：臂内类型错误（test.sail:4）"
        ));
    }

    #[test]
    fn sample_return_text_concretizes_nested_sym_bits() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let data = solver.define_bitvector(crate::smt::smtlib::bits64(3, 4), info);
        let len = solver.define_const(crate::primop_util::smt_i128(2), info);
        let shared = SharedState::empty(crate::ir::Symtab::new());
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::new(),
            post: BTreeMap::new(),
            result: Val::Vector(vec![Val::SymBits { data, len, cap: 4 }]),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        assert!(sat(&mut solver).unwrap());
        let sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
        assert_eq!(sample.result, json!({"vector":[{"bits":"11"}]}));
        assert_eq!(sample.ret_val, Val::Vector(vec![Val::Bits(B64::new(3, 2))]).to_string(&shared));
    }

    #[test]
    fn samples_流式写出后原位补齐截断且不改变编号和文件长度() {
        let file = std::env::temp_dir().join(format!("sample-patch-{}.jsonl", std::process::id()));
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::new(),
            post: BTreeMap::new(),
            result: Val::Unit,
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        let shared = SharedState::empty(crate::ir::Symtab::new());
        assert!(sat(&mut solver).unwrap());
        let sample = path.materialize(&mut Model::new(&solver), &shared, "merge", 17, Some(0)).unwrap();
        let writer = SampleWriter::open(&file);
        let first = writer.append(sample.clone());
        assert_eq!(SampleChecker::load(&file, None).unwrap().samples.len(), 1, "回调返回前必须可见");
        let mut second = sample.clone();
        second.class_id = Some(1);
        second.truncated = true;
        let second = writer.append(second);
        let length = std::fs::metadata(&file).unwrap().len();
        writer.set_truncated(first, true);
        writer.set_truncated(second, false);
        assert_eq!(std::fs::metadata(&file).unwrap().len(), length, "补写不得移动后续行");
        let samples = SampleChecker::load(&file, None).unwrap().samples;
        assert!(samples[0].truncated);
        assert!(!samples[1].truncated);
        assert_eq!((samples[0].sample_id, samples[1].sample_id), (0, 1));
        drop(writer);
        SampleWriter::open(&file).append(sample);
        assert_eq!(SampleChecker::load(&file, None).unwrap().samples[2].sample_id, 2);
        std::fs::remove_file(file).unwrap();
    }

    pub(super) fn judge_record(id: usize, condition: Sym) -> super::super::RegionMergeRecord<B64> {
        super::super::RegionMergeRecord {
            record_id: id,
            parent_record: None,
            arm: "root",
            function: crate::ir::TOP_LEVEL_LET,
            branch_pc: 0,
            join: crate::ir::regions::RegionPoint::FunctionExit,
            condition,
            source_loc: SourceLoc::unknown(),
            depth: 1,
            outcome: crate::executor::RegionRecordOutcome::Merged,
            value_symbols: Default::default(),
            input_symbols: Default::default(),
            single_arm_reads: Vec::new().into(),
            memory_reads: Vec::new().into(),
        }
    }

    #[test]
    fn idle_preference_preserves_both_guard_classes() {
        use crate::executor::{ExecutionOptions, MergeEnumeration, TaskState};
        use crate::smt::smtlib::{bits64, Exp::*};
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let shared = SharedState::empty(crate::ir::Symtab::new());
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let loc = SourceLoc::unknown();
        let r = solver.declare_bitvector(8, loc);
        let guard = solver.define_const(Eq(Box::new(Extract(0, 0, Box::new(Var(r)))), Box::new(bits64(1, 1))), loc);
        let preference = Eq(Box::new(Var(r)), Box::new(bits64(9, 8)));
        let mut limits = ExecutionOptions::default();
        limits.path_merge.merge_enumeration.enabled = true;
        limits.path_merge.merge_enumeration.class_cap = Some(1);
        limits.path_merge.merge_enumeration.enumeration_threads = 2;
        let state = TaskState::new().with_execution_options(limits);
        for seed in [None, Some(13)] {
            let values = std::sync::Mutex::new(Vec::new());
            MergeEnumeration { records: &[judge_record(0, guard)], pure_definitions: &[], signature: 1 }
                .enumerate_merges_with_preference(
                    &mut solver,
                    &state,
                    &shared,
                    &Val::Unit,
                    &|_, _, _, _, model| {
                        let Bits64(value) = model.get_var(r)?.unwrap_exp() else { unreachable!() };
                        values.lock().unwrap().push(value.lower_u64());
                        Ok(())
                    },
                    None,
                    false,
                    seed,
                    Some(&preference),
                )
                .unwrap()
                .unwrap();
            let values = values.into_inner().unwrap();
            assert_eq!(values.len(), 2);
            assert!(values.contains(&9));
            assert!(values.iter().any(|v| v & 1 == 0));
        }
    }

    #[test]
    fn samples_judge_仅标记自由寄存器并严格核对其余后态() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let shared = SharedState::empty(crate::ir::Symtab::new());
        let loc = SourceLoc::unknown();
        let free = solver.declare_bitvector(8, loc);
        let written = solver.declare_const(crate::smt::smtlib::Ty::Bool, loc);
        let mut path = SamplePath {
            terminal: Terminal::Normal,
            pre: BTreeMap::new(),
            post: BTreeMap::from([("a".into(), Val::Symbolic(free)), ("b".into(), Val::Bits(B64::new(42, 8)))]),
            result: Val::Unit,
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::from([("a".into(), Exp::Bool(true)), ("b".into(), Exp::Bool(true))]),
        };
        assert!(sat(&mut solver).unwrap());
        let input = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
        assert!(serde_json::to_value(&input.checks).unwrap().get("nondeterministic_registers").is_none());
        let judged = path.judge(&mut solver, &shared, &input, &[], 1, |_, _| Ok(())).unwrap().unwrap();
        assert!(judged.guard_unique && judged.post_unique);
        let sample = judged.sample;
        assert_eq!(serde_json::to_value(&sample.checks).unwrap()["nondeterministic_registers"], json!(["a"]));
        assert_eq!(sample.checks.written_registers, ["a".into(), "b".into()].into());
        assert_eq!(sample.post_registers["b"], json!({"bits":"00101010"}));
        assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(true));
        let mut wrong = sample.clone();
        wrong.post_registers.insert("b".into(), json!({"bits":"00101011"}));
        assert_eq!(path.check(&mut solver, &shared, &wrong).unwrap(), Some(false));
        wrong.checks.nondeterministic_registers.insert("b".into());
        assert_eq!(path.check(&mut solver, &shared, &wrong).unwrap(), Some(false));
        let mut wrong = sample;
        wrong.terminal = Terminal::SailException { throw_location: "fixture:1".into() };
        assert_eq!(path.check(&mut solver, &shared, &wrong).unwrap(), Some(false));

        path.result = Val::Symbolic(free);
        assert!(matches!(
            path.judge(&mut solver, &shared, &input, &[], 1, |_, _| Ok(())),
            Err(ExecError::Type(reason, _)) if reason == "后态不唯一：同一前态存在不同结果或后态"
        ));
        path.result = Val::Unit;
        path.memory.push(Event::WriteMem {
            value: written,
            write_kind: Val::Unit,
            address: Val::Bits(B64::new(4096, 64)),
            data: Val::Symbolic(free),
            bytes: 1,
            tag_value: None,
            opts: Default::default(),
            region: "ram",
        });
        assert!(matches!(
            path.judge(&mut solver, &shared, &input, &[], 1, |_, _| Ok(())),
            Err(ExecError::Type(reason, _)) if reason == "后态不唯一：同一前态存在不同结果或后态"
        ));
        path.memory_guards.insert(0, Exp::Var(written));
        if let Event::WriteMem { data, .. } = &mut path.memory[0] {
            *data = Val::Bits(B64::new(42, 8));
        }
        assert!(matches!(
            path.judge(&mut solver, &shared, &input, &[], 1, |_, _| Ok(())),
            Err(ExecError::Type(reason, _)) if reason == "后态不唯一：同一前态存在不同结果或后态"
        ));
        assert_eq!(solver.transaction_depth(), 0);
    }

    #[test]
    fn samples_非确定寄存器的见证必须联合可达() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let shared = SharedState::empty(crate::ir::Symtab::new());
        let free = solver.declare_bitvector(2, SourceLoc::unknown());
        solver.assert(Exp::Bvult(Box::new(Exp::Var(free)), Box::new(crate::smt::smtlib::bits64(2, 2))));
        let path = SamplePath {
            terminal: Terminal::Normal,
            pre: BTreeMap::new(),
            post: BTreeMap::from([("a".into(), Val::Symbolic(free)), ("b".into(), Val::Symbolic(free))]),
            result: Val::Unit,
            memory: vec![],
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        assert!(sat(&mut solver).unwrap());
        let mut sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
        sample.checks.nondeterministic_registers = ["a".into(), "b".into()].into();
        for (a, b, valid) in [("00", "00", true), ("01", "01", true), ("10", "00", false), ("00", "01", false)] {
            sample.post_registers.insert("a".into(), json!({"bits":a}));
            sample.post_registers.insert("b".into(), json!({"bits":b}));
            assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(valid), "{a}, {b}");
            assert_eq!(solver.transaction_depth(), 0);
        }
    }

    #[test]
    fn samples_固定寄存器和写守卫仅需一次后态查询() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let shared = SharedState::empty(crate::ir::Symtab::new());
        let loc = SourceLoc::unknown();
        let input = solver.declare_bitvector(8, loc);
        let written = solver.declare_const(crate::smt::smtlib::Ty::Bool, loc);
        solver.assert(Exp::Var(written));
        let path = SamplePath {
            terminal: Terminal::Normal,
            pre: BTreeMap::from([("input".into(), Val::Symbolic(input))]),
            post: (0..32).map(|index| (format!("r{index}"), Val::Symbolic(input))).collect(),
            result: Val::Symbolic(input),
            memory: vec![],
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::from([("r0".into(), Exp::Var(written))]),
        };
        assert!(sat(&mut solver).unwrap());
        let mut sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
        sample.pre_registers.insert("input".into(), json!({"bits":"00101010"}));
        profile::reset();
        let judged = path.judge(&mut solver, &shared, &sample, &[], 1, |_, _| Ok(())).unwrap().unwrap();
        let timings = profile::take();
        assert_eq!(timings["post_unique"].calls, 1);
        assert!(judged.post_unique && judged.sample.checks.nondeterministic_registers.is_empty());
        assert_eq!(judged.sample.post_registers.len(), 32);
        assert!(judged.sample.post_registers.values().all(|value| value == &json!({"bits":"00101010"})));
        assert_eq!(judged.sample.checks.written_registers, ["r0".into()].into());
        assert_eq!(solver.transaction_depth(), 0);
    }

    #[test]
    fn samples_互斥反例必须找全非确定寄存器() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let shared = SharedState::empty(crate::ir::Symtab::new());
        let loc = SourceLoc::unknown();
        let choice = solver.declare_bitvector(2, loc);
        let path = SamplePath {
            terminal: Terminal::Normal,
            pre: BTreeMap::new(),
            post: (0..4)
                .map(|index| {
                    let matches = Exp::Eq(Box::new(Exp::Var(choice)), Box::new(crate::smt::smtlib::bits64(index, 2)));
                    (format!("r{index}"), Val::Symbolic(solver.define_const(matches, loc)))
                })
                .collect(),
            result: Val::Unit,
            memory: vec![],
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        assert!(sat(&mut solver).unwrap());
        let sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
        let judged = path.judge(&mut solver, &shared, &sample, &[], 1, |_, _| Ok(())).unwrap().unwrap();
        assert_eq!(judged.sample.checks.nondeterministic_registers, ["r0", "r1", "r2", "r3"].map(String::from).into());
        assert_eq!(path.check(&mut solver, &shared, &judged.sample).unwrap(), Some(true));
        assert_eq!(solver.transaction_depth(), 0);
    }

    #[test]
    fn samples_judge_profile_separates_proofs_and_recheck() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let shared = SharedState::empty(crate::ir::Symtab::new());
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::new(),
            post: BTreeMap::new(),
            result: Val::Bool(true),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        assert!(sat(&mut solver).unwrap());
        let mut model = Model::new(&solver);
        let input = path.materialize(&mut model, &shared, "fork", 1, None).unwrap();
        drop(model);
        profile::reset();
        {
            let judged = path
                .judge(&mut solver, &shared, &input, &[], 1, |_, _| Ok(()))
                .unwrap()
                .expect("空前态必须通过 J1 判定");
            assert_eq!(judged.sample.result, serde_json::json!({"bool": true}), "J1 输出的具体布尔返回值");
        };
        let timings = profile::take();
        assert_eq!(timings["bind"].calls, 1);
        assert!(!timings.contains_key("recheck_bind"));
        assert_eq!(timings["concretize"].calls, 1);
        assert_eq!(timings["guard_unique"].calls, 1);
        assert_eq!(timings["post_prepare"].calls, 1);
        assert_eq!(timings["savepoint"].calls, 1);
        assert_eq!(timings["rollback"].calls, 1);
        assert_eq!(solver.transaction_depth(), 0);
    }

    #[test]
    fn samples_judge_distinguishes_classes_and_preserves_j1() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let input = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("x".into(), Val::Symbolic(input))]),
            post: BTreeMap::from([("x".into(), Val::Symbolic(input))]),
            result: Val::Symbolic(input),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        let shared = SharedState::empty(crate::ir::Symtab::new());
        assert!(sat(&mut solver).unwrap());
        let mut sample = path.materialize(&mut Model::new(&mut solver), &shared, "merge", 7, Some(99)).unwrap();
        let records = vec![judge_record(12, input)];
        let mut vectors = Vec::new();
        for value in [false, true] {
            sample.pre_registers.insert("x".into(), json!({"bool":value}));
            sample.post_registers.insert("x".into(), json!({"bool":value}));
            sample.result = json!({"bool":value});
            assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(true));
            let before = solver.trace().to_vec().len();
            let judged = path
                .judge(&mut solver, &shared, &sample, &records, 8, |sample, _| {
                    sample.isa_state.insert("callback".into(), "ok".into());
                    Ok(())
                })
                .unwrap()
                .unwrap();
            assert_eq!(judged.guard_assignment["12"], value);
            assert_eq!(judged.guard_order, vec![12]);
            assert!(judged.guard_unique && judged.post_unique);
            assert_eq!(judged.sample.class_id, None);
            assert_eq!(judged.sample.path_signature, 8);
            assert_eq!(judged.sample.isa_state["callback"], "ok");
            assert_eq!(path.check(&mut solver, &shared, &judged.sample).unwrap(), Some(true));
            assert_eq!(solver.transaction_depth(), 0);
            assert_eq!(solver.trace().to_vec().len(), before);
            let mut wrong = sample.clone();
            wrong.result = json!({"bool":!value});
            assert_eq!(path.check(&mut solver, &shared, &wrong).unwrap(), Some(false));
            vectors.push(judged.guard_vector);
        }
        assert_eq!(vectors, vec!["0", "1"]);
    }

    #[test]
    fn samples_judge_rejects_free_active_guard_but_ignores_inactive_guard() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let root = solver.define_const(Exp::Bool(false), SourceLoc::unknown());
        let free = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::new(),
            post: BTreeMap::new(),
            result: Val::Unit,
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        let shared = SharedState::empty(crate::ir::Symtab::new());
        assert!(sat(&mut solver).unwrap());
        let sample = path.materialize(&mut Model::new(&mut solver), &shared, "merge", 1, None).unwrap();
        let error =
            path.judge(&mut solver, &shared, &sample, &[judge_record(12, free)], 1, |_, _| Ok(())).err().unwrap();
        assert!(error.to_string().contains("类不唯一"));
        assert_eq!(solver.transaction_depth(), 0);
        let mut child = judge_record(13, free);
        child.parent_record = Some(12);
        child.arm = "then";
        // 提交顺序子在前，输出仍按父链顺序，非活动自由守卫不能导致误报。
        let judged = path
            .judge(&mut solver, &shared, &sample, &[child, judge_record(12, root)], 1, |_, _| Ok(()))
            .unwrap()
            .unwrap();
        assert_eq!(judged.guard_order, vec![12, 13]);
        assert_eq!(judged.guard_vector, "00");
    }

    #[test]
    fn samples_judge_completes_missing_pre_register_from_path_constraints() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let input = solver.declare_bitvector(8, SourceLoc::unknown());
        solver.assert(Exp::Bvult(Box::new(Exp::Var(input)), Box::new(Exp::Bits64(B64::new(4, 8)))));
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("x".into(), Val::Symbolic(input))]),
            post: BTreeMap::new(),
            result: Val::Symbolic(input),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        let shared = SharedState::empty(crate::ir::Symtab::new());
        assert!(sat(&mut solver).unwrap());
        let mut sample = path.materialize(&mut Model::new(&mut solver), &shared, "fork", 1, None).unwrap();
        sample.pre_registers.clear();
        let judged = path.judge(&mut solver, &shared, &sample, &[], 1, |_, _| Ok(())).unwrap().unwrap();
        let value = u8::from_str_radix(judged.sample.pre_registers["x"]["bits"].as_str().unwrap(), 2).unwrap();
        assert!(value < 4, "完整见证必须满足路径的 x < 4 约束");
        assert_eq!(solver.transaction_depth(), 0);

        let mut conflicting = sample;
        conflicting.pre_registers.insert("x".into(), json!({"bits":"11111111"}));
        assert!(path.judge(&mut solver, &shared, &conflicting, &[], 1, |_, _| Ok(())).unwrap().is_none());
        assert_eq!(solver.transaction_depth(), 0);
    }

    #[test]
    fn samples_judge_only_classes_rejection_and_overlap() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let input = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("x".into(), Val::Symbolic(input))]),
            post: BTreeMap::new(),
            result: Val::Symbolic(input),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        let shared = SharedState::empty(crate::ir::Symtab::new());
        assert!(sat(&mut solver).unwrap());
        let mut sample = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
        sample.pre_registers.insert("x".into(), json!({"bool":false}));
        sample.result = Value::Null;
        let mut second = sample.clone();
        second.sample_id = 1;
        second.pre_registers.insert("x".into(), json!({"bool":true}));
        let checker = SampleChecker::new(vec![sample, second]);
        let records = vec![judge_record(12, input)];
        let checkpoint = crate::smt::checkpoint(&mut solver);
        let restored_context = Context::new(Config::new());
        let mut restored = Solver::from_checkpoint(&restored_context, checkpoint);
        for (index, vector) in ["0", "1"].iter().enumerate() {
            let judged = checker
                .judge_only(index, &path, &mut restored, &shared, 9, &records, |_, _| Ok(()), |_, _| {})
                .unwrap()
                .unwrap();
            assert_eq!(&judged.guard_vector, vector);
            assert_eq!(judged.sample.result, json!({"bool":index == 1}));
        }
        let error =
            checker.judge_only(0, &path, &mut restored, &shared, 10, &records, |_, _| Ok(()), |_, _| {}).err().unwrap();
        assert!(error.to_string().contains("多条路径接纳"));
        let rejected = SampleChecker::new(vec![checker.samples[0].clone()]);
        restored.assert(Exp::Var(input));
        assert!(rejected
            .judge_only(0, &path, &mut restored, &shared, 9, &records, |_, _| Ok(()), |_, _| {})
            .unwrap()
            .is_none());
        assert_eq!(rejected.report()["samples"][0]["accepted_paths"], 0);
    }

    #[test]
    fn samples_membership_and_wrong_result() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let input = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
        solver.assert(Exp::Var(input));
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("x".into(), Val::Symbolic(input))]),
            post: BTreeMap::new(),
            result: Val::Symbolic(input),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        let shared = crate::ir::SharedState::empty(crate::ir::Symtab::new());
        assert!(sat(&mut solver).unwrap());
        let mut model = Model::new(&mut solver);
        let good = path.materialize(&mut model, &shared, "fork", 1, None).unwrap();
        drop(model);
        assert_eq!(path.check(&mut solver, &shared, &good).unwrap(), Some(true));
        let mut bad = good.clone();
        bad.sample_id = 1;
        bad.pre_registers.insert("x".into(), serde_json::json!({"bool":false}));
        assert_eq!(path.check(&mut solver, &shared, &bad).unwrap(), None);
        let mut wrong = good.clone();
        wrong.sample_id = 2;
        wrong.result = serde_json::json!({"bool":false});
        assert_eq!(path.check(&mut solver, &shared, &wrong).unwrap(), Some(false));
        let checker = SampleChecker::new(vec![good.clone(), bad.clone(), wrong.clone()]);
        checker.check_path(&path, &mut solver, &shared, 9).unwrap();
        let report = checker.report();
        assert_eq!(report["unaccepted_sample_ids"], serde_json::json!([1]));
        assert_eq!(report["inconsistent"].as_array().unwrap().len(), 1);
        let output = std::env::temp_dir().join(format!("judge-j1-regression-{}.jsonl", std::process::id()));
        let judged_checker = SampleChecker::new(vec![good, bad, wrong]).with_judge_output(&output).unwrap();
        judged_checker
            .check_path_with_judge(&path, &mut solver, &shared, 9, &[judge_record(12, input)], |sample, _| {
                sample.isa_state.insert("callback".into(), "ok".into());
                Ok(())
            })
            .unwrap();
        assert_eq!(judged_checker.report(), report, "开启 judge 不得改变输入期望的 J1 核对结果");
        let rows: Vec<Value> =
            std::fs::read_to_string(&output).unwrap().lines().map(|line| serde_json::from_str(line).unwrap()).collect();
        assert_eq!(rows.len(), 2, "只写接纳输入，不丢弃期望错误的接纳输入");
        assert_eq!(rows[1]["sample_id"], 2);
        for row in rows {
            assert_eq!(row["sample"]["result"], json!({"bool":true}), "后态必须由模型计算");
            let sample = serde_json::from_value(row["sample"].clone()).unwrap();
            assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(true));
        }
        std::fs::remove_file(output).unwrap();
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
    }
    #[test]
    fn samples_memory_membership_post_and_multithread_jsonl() {
        use std::sync::Arc;
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let value = solver.declare_const(crate::smt::smtlib::Ty::BitVec(16), SourceLoc::unknown());
        let write = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::new(),
            post: BTreeMap::new(),
            result: Val::Unit,
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
            memory: vec![
                Event::ReadMem {
                    value: Val::Symbolic(value),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(4096, 64)),
                    bytes: 2,
                    tag_value: None,
                    opts: Default::default(),
                    region: "mem",
                },
                Event::WriteMem {
                    value: write,
                    write_kind: Val::Unit,
                    address: Val::Bits(B64::new(4097, 64)),
                    data: Val::Bits(B64::new(7, 8)),
                    bytes: 1,
                    tag_value: None,
                    opts: Default::default(),
                    region: "mem",
                },
            ],
        };
        let shared = SharedState::empty(crate::ir::Symtab::new());
        assert!(sat(&mut solver).unwrap());
        let sample = path.materialize(&mut Model::new(&mut solver), &shared, "fork", 1, None).unwrap();
        let reference = path.materialize_per_byte(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
        assert_eq!(serde_json::to_vec(&sample).unwrap(), serde_json::to_vec(&reference).unwrap());
        assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(true));
        let mut wrong = sample.clone();
        wrong.post_memory[1].value = Some(8);
        assert_eq!(path.check(&mut solver, &shared, &wrong).unwrap(), Some(false));
        let mut absent = sample.clone();
        absent.pre_memory.clear();
        assert_eq!(path.check(&mut solver, &shared, &absent).unwrap(), None);
        let file = std::env::temp_dir().join(format!("sample-lines-{}.jsonl", std::process::id()));
        if file.exists() {
            std::fs::remove_file(&file).unwrap();
        }
        let writer = Arc::new(SampleWriter::open(&file));
        std::thread::scope(|scope| {
            for _ in 0..8 {
                let writer = writer.clone();
                let sample = sample.clone();
                scope.spawn(move || {
                    for index in 0..32 {
                        let position = writer.append(sample.clone());
                        writer.set_truncated(position, index % 2 == 0);
                    }
                });
            }
        });
        drop(writer);
        let samples = SampleChecker::load(&file, None).unwrap().samples;
        assert_eq!(samples.len(), 256);
        assert_eq!(samples.iter().filter(|sample| sample.truncated).count(), 128);
        assert_eq!(SampleChecker::load(&file, Some(10)).unwrap().samples.len(), 10);
        SampleWriter::open(&file).append(sample);
        assert_eq!(SampleChecker::load(&file, None).unwrap().samples.len(), 257, "续写编号不得重复");
        std::fs::remove_file(file).unwrap();
    }

    #[test]
    fn samples_reads_after_changed_write_use_written_byte() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let written = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
        let read = |value| Event::ReadMem {
            value: Val::Bits(B64::new(value, 8)),
            read_kind: Val::Unit,
            address: Val::Bits(B64::new(4096, 64)),
            bytes: 1,
            tag_value: None,
            opts: Default::default(),
            region: "mem",
        };
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::new(),
            post: BTreeMap::new(),
            result: Val::Unit,
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
            memory: vec![
                read(0),
                Event::WriteMem {
                    value: written,
                    write_kind: Val::Unit,
                    address: Val::Bits(B64::new(4096, 64)),
                    data: Val::Bits(B64::new(1, 8)),
                    bytes: 1,
                    tag_value: None,
                    opts: Default::default(),
                    region: "mem",
                },
                read(1),
            ],
        };
        let shared = SharedState::empty(crate::ir::Symtab::new());
        assert!(sat(&mut solver).unwrap());
        let sample = path.materialize(&mut Model::new(&mut solver), &shared, "fork", 0, None).unwrap();
        assert_eq!(sample.pre_memory[0].value, Some(0));
        assert_eq!(sample.post_memory[0].value, Some(1));
        assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(true));
    }

    #[test]
    fn samples_整段内存与逐字节导出完全一致() {
        use crate::bitvector::b129::B129;
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B129>::new(&context);
        let address = solver.declare_bitvector(64, SourceLoc::unknown());
        let data = solver.declare_bitvector(128, SourceLoc::unknown());
        solver.assert(Exp::Eq(Box::new(Exp::Var(address)), Box::new(Exp::Bits64(B64::new(u64::MAX - 7, 64)))));
        solver
            .assert(Exp::Eq(Box::new(Exp::Var(data)), Box::new(Exp::Bits((0..128).map(|bit| bit % 3 == 0).collect()))));
        let shared = SharedState::empty(crate::ir::Symtab::new());
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("wide".into(), Val::Symbolic(data))]),
            post: BTreeMap::from([("wide".into(), Val::Symbolic(data))]),
            result: Val::Symbolic(data),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
            memory: vec![Event::ReadMem {
                value: Val::Symbolic(data),
                read_kind: Val::Unit,
                address: Val::Symbolic(address),
                bytes: 16,
                tag_value: None,
                opts: Default::default(),
                region: "mem",
            }],
        };
        assert!(sat(&mut solver).unwrap());
        assert!(sat(&mut solver).unwrap());
        let mut model = Model::new(&solver);
        let reference = path.materialize_per_byte(&mut model, &shared, "merge", 1, Some(0)).unwrap();
        let actual = path.materialize(&mut model, &shared, "merge", 1, Some(0)).unwrap();
        assert_eq!(serde_json::to_vec(&actual).unwrap(), serde_json::to_vec(&reference).unwrap());
    }

    #[test]
    fn samples_未提交写只保留前态且不能篡改保留值() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let shared = SharedState::empty(crate::ir::Symtab::new());
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("r".into(), Val::Bool(false))]),
            post: BTreeMap::from([("r".into(), Val::Bool(true))]),
            register_write_guards: BTreeMap::from([("r".into(), Exp::Bool(false))]),
            result: Val::Unit,
            memory: vec![],
            memory_guards: Default::default(),
        };
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let mut sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
        assert_eq!(sample.post_registers["r"], json!({"bool":false}));
        assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(true));
        sample.post_registers.insert("r".into(), json!({"bool":true}));
        assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(false));
    }

    #[test]
    fn samples_静态分析传播标签表达式错误() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let path = SamplePath {
            terminal: Default::default(),
            pre: Default::default(),
            post: Default::default(),
            register_write_guards: Default::default(),
            result: Val::Unit,
            memory: vec![Event::ReadMem {
                address: Val::Bits(B64::new(0, 64)),
                value: Val::Unit,
                read_kind: Val::Unit,
                bytes: 0,
                tag_value: Some(Val::Unit),
                opts: Default::default(),
                region: "mem",
            }],
            memory_guards: Default::default(),
        };
        assert!(matches!(fast::FastFacts::analyze(&path,&mut solver,&[]),
            Err(ExecError::Type(message,_)) if message=="smt_value Unit"));
        assert_eq!(solver.transaction_depth(), 0);
    }

    #[test]
    fn samples_symbolic_alias_binding_is_interruptible() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let addr = solver.declare_bitvector(64, SourceLoc::unknown());
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::new(),
            post: BTreeMap::new(),
            result: Val::Unit,
            memory: vec![Event::ReadMem {
                address: Val::Symbolic(addr),
                value: Val::Bits(B64::new(1, 8)),
                read_kind: Val::Unit,
                bytes: 1,
                tag_value: None,
                opts: Default::default(),
                region: "mem",
            }],
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        let bytes = (0..2048).map(|a| (a, 0)).collect();
        let aborted =
            crate::executor::program_control::stop_after_checks(4, || path.bind_known_memory(&mut solver, &bytes));
        assert!(matches!(aborted, Err(ExecError::ProgramStopped)));
        path.bind_known_memory(&mut solver, &bytes).unwrap();
        solver.assert_eq(Exp::Var(addr), crate::smt::smtlib::bits64(2047, 64));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Unsat);
    }

    #[test]
    fn samples_in_place_reads_share_one_initial_memory() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let shared = crate::ir::SharedState::empty(crate::ir::Symtab::new());
        for (bytes, offset, symbolic, exclusive) in
            [(1, 0, false, false), (2, 1, false, false), (1, 0, true, false), (1, 0, false, true)]
        {
            let mut solver = Solver::<B64>::new(&context);
            let info = SourceLoc::unknown();
            let addr = solver.declare_bitvector(64, info);
            solver.assert_eq(Exp::Var(addr), crate::smt::smtlib::bits64(0x1000, 64));
            let guard = solver.declare_const(crate::smt::smtlib::Ty::Bool, info);
            let read = |address, bytes, data| Event::ReadMem {
                value: Val::Bits(B64::new(data, bytes * 8)),
                read_kind: Val::Unit,
                address,
                bytes,
                tag_value: None,
                opts: Default::default(),
                region: "mem",
            };
            let path = SamplePath {
                terminal: Default::default(),
                pre: BTreeMap::from([("a".into(), Val::Symbolic(addr)), ("g".into(), Val::Symbolic(guard))]),
                post: BTreeMap::new(),
                result: Val::Unit,
                memory: vec![
                    read(Val::Bits(B64::new(0x1000, 64)), bytes, if bytes == 2 { 0x1111 } else { 0x11 }),
                    read(
                        if symbolic { Val::Symbolic(addr) } else { Val::Bits(B64::new(0x1000 + offset, 64)) },
                        1,
                        0x22,
                    ),
                ],
                memory_guards: if exclusive {
                    BTreeMap::from([(0, Exp::Var(guard)), (1, Exp::Not(Box::new(Exp::Var(guard))))])
                } else {
                    BTreeMap::new()
                },
                register_write_guards: BTreeMap::new(),
            };
            let facts = fast::FastFacts::analyze(&path, &mut solver, &[]).unwrap();
            assert!(facts.is_complete());
            assert!(sat(&mut solver).unwrap());
            let input = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
            let result = path.certify_materialized_typed(
                &mut solver,
                &shared,
                input,
                String::new(),
                &[],
                1,
                Some(&facts),
                |_, _| Ok(()),
            );
            if exclusive {
                assert!(matches!(result, Ok(CertifyOutcome::Accepted(_))));
            } else {
                assert!(matches!(result, Ok(CertifyOutcome::Rejected(JudgeReject::NoMatch))));
            }
            assert_eq!(solver.transaction_depth(), 0);
        }
    }

    #[test]
    fn samples_guarded_memory_reads_bind_only_active_arm() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let guard = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
        let read = |address, value| Event::ReadMem {
            value: Val::Bits(B64::new(value, 8)),
            read_kind: Val::Unit,
            address: Val::Bits(B64::new(address, 64)),
            bytes: 1,
            tag_value: None,
            opts: Default::default(),
            region: "mem",
        };
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("g".into(), Val::Symbolic(guard)), ("same".into(), Val::Bool(false))]),
            post: BTreeMap::from([("same".into(), Val::Bool(false))]),
            result: Val::Bool(true),
            memory: vec![read(0x1000, 7), read(0x1008, 9)],
            memory_guards: BTreeMap::from([(0, Exp::Var(guard)), (1, Exp::Not(Box::new(Exp::Var(guard))))]),
            register_write_guards: BTreeMap::from([("same".into(), Exp::Var(guard))]),
        };
        let shared = crate::ir::SharedState::empty(crate::ir::Symtab::new());
        for direction in [false, true] {
            let tx = solver.start_transaction_with_guard(Some(Exp::Bool(true)));
            solver.assert(Exp::Eq(Box::new(Exp::Var(guard)), Box::new(Exp::Bool(direction))));
            assert!(sat(&mut solver).unwrap());
            let mut model = Model::new(&mut solver);
            let before = crate::smt::path_smt_stats().solver_checks;
            let sample = path.materialize(&mut model, &shared, "merge", 1, None).unwrap();
            assert_eq!(crate::smt::path_smt_stats().solver_checks - before, 0);
            assert_eq!(
                sample.checks.written_registers,
                if direction { ["same".into()].into() } else { BTreeSet::new() }
            );
            assert_eq!(
                sample.checks.preserved_registers,
                if direction { BTreeSet::new() } else { ["same".into()].into() }
            );
            let reference = path.materialize_per_byte(&mut model, &shared, "merge", 1, None).unwrap();
            assert_eq!(serde_json::to_vec(&sample).unwrap(), serde_json::to_vec(&reference).unwrap());
            drop(model);
            assert_eq!(sample.pre_memory.len(), 1);
            assert_eq!(sample.pre_memory[0].address, if direction { 0x1000 } else { 0x1008 });
            let timing = profile::Span::new("rollback");
            solver.rollback_transaction(tx);
            drop(timing);
            assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(true));
        }
    }

    #[test]
    fn samples_judge_single_tx_incremental_bind_and_exact_checks() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let shared = SharedState::empty(crate::ir::Symtab::new());

        // 1. 输入缺失前态寄存器 y 与多余前态内存单元：增量绑定补齐且不再二次 bind sat。
        {
            let mut solver = Solver::<B64>::new(&context);
            let x = solver.declare_bitvector(8, SourceLoc::unknown());
            let y = solver.declare_bitvector(8, SourceLoc::unknown());
            let out =
                solver.define_const(Exp::Bvadd(Box::new(Exp::Var(x)), Box::new(Exp::Var(y))), SourceLoc::unknown());
            // 固定无关输出，唯一反例只能来自两个不同的读取结果。
            let nondet = solver.declare_bitvector(8, SourceLoc::unknown());
            solver.assert_eq(Exp::Var(nondet), crate::smt::smtlib::bits64(0, 8));
            let addr = solver.declare_bitvector(64, SourceLoc::unknown());
            let mem_val = solver.declare_bitvector(8, SourceLoc::unknown());
            let guard = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
            solver.assert(Exp::Eq(
                Box::new(Exp::Var(guard)),
                Box::new(Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(3, 8))))),
            ));
            let path = SamplePath {
                terminal: Default::default(),
                pre: BTreeMap::from([("x".into(), Val::Symbolic(x)), ("y".into(), Val::Symbolic(y))]),
                post: BTreeMap::from([
                    ("x".into(), Val::Symbolic(x)),
                    ("y".into(), Val::Symbolic(y)),
                    ("out".into(), Val::Symbolic(out)),
                    ("nd".into(), Val::Symbolic(nondet)),
                ]),
                result: Val::Symbolic(mem_val),
                memory: vec![Event::ReadMem {
                    value: Val::Symbolic(mem_val),
                    read_kind: Val::Unit,
                    address: Val::Symbolic(addr),
                    bytes: 1,
                    tag_value: None,
                    opts: Default::default(),
                    region: "mem",
                }],
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("out".into(), Exp::Bool(true)),
                    ("nd".into(), Exp::Bool(true)),
                ]),
            };
            let record = judge_record(1, guard);
            // 输入只提供 x，缺失 y，且携带 2 个候选内存单元（模型只会读其中 1 个）。
            let input = Sample {
                clause_id: String::new(),
                terminal: Default::default(),
                schema_version: 1,
                sample_id: 7,
                mode: "merge".into(),
                path_signature: 11,
                class_id: None,
                truncated: false,
                pre_registers: BTreeMap::from([("x".into(), json!({"bits": "00000011"}))]),
                post_registers: BTreeMap::new(),
                checks: Default::default(),
                isa_state: BTreeMap::new(),
                pre_tags: Default::default(),
                post_tags: Default::default(),
                pre_memory: vec![
                    MemoryCell { address: 0x1000, value: Some(0x11), bytes: 1 },
                    MemoryCell { address: 0x2000, value: Some(0x22), bytes: 1 },
                ],
                post_memory: Vec::new(),
                result: json!({"bits": "00000000"}),
                ret_val: String::new(),
                shadow: None,
            };
            profile::reset();
            TEST_SAT_CALLS.with(|c| c.set(0));
            let result = path.judge_typed(&mut solver, &shared, &input, &[record], 11, None, |_, _| Ok(()));
            assert!(matches!(result, Ok(CertifyOutcome::Unknown(UnknownReason::MissingInput))));
            assert_eq!(solver.transaction_depth(), 0);
            let timings = profile::take();
            assert_eq!(timings["bind"].calls, 1);
            assert_eq!(timings["rollback"].calls, 1);
            assert!(!timings.contains_key("post_unique"));
            // 在完整的两字节输入域内，返回值仍然不唯一。
            TEST_SAT_CALLS.with(|c| c.set(0));
            profile::reset();
            let result = path.judge(&mut solver, &shared, &input, &[judge_record(1, guard)], 11, |_, _| Ok(()));
            assert!(matches!(result,Err(ExecError::Type(msg,_)) if msg.contains("后态不唯一")));
            // judge 内 bind 阶段的 sat() 仅调用 1 次（消除双重 bind 后不再有第 2 次 sat()）。
            assert_eq!(TEST_SAT_CALLS.with(|c| c.get()), 1);
            let timings = profile::take();
            assert_eq!(timings["bind"].calls, 1);
            assert!(!timings.contains_key("recheck_bind"));
            assert_eq!(timings["guard_unique"].calls, 1);
            assert_eq!(timings["post_unique"].calls, 1);
            assert_eq!(timings["savepoint"].calls, 1);
            assert_eq!(timings["rollback"].calls, 1);
            assert_eq!(solver.transaction_depth(), 0);
        }

        // 2. guard_unique 与 post_unique 失败时，均返回 Err 且事务深度归零。
        {
            let mut solver = Solver::<B64>::new(&context);
            let free_guard = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
            let free_result = solver.declare_const(crate::smt::smtlib::Ty::Bool, SourceLoc::unknown());
            let path = SamplePath {
                terminal: Default::default(),
                pre: BTreeMap::new(),
                post: BTreeMap::new(),
                result: Val::Symbolic(free_result),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
            };
            let record = judge_record(1, free_guard);
            let empty_input = Sample {
                clause_id: String::new(),
                terminal: Default::default(),
                schema_version: 1,
                sample_id: 8,
                mode: "merge".into(),
                path_signature: 12,
                class_id: None,
                truncated: false,
                pre_registers: BTreeMap::new(),
                post_registers: BTreeMap::new(),
                checks: Default::default(),
                isa_state: BTreeMap::new(),
                pre_tags: Default::default(),
                post_tags: Default::default(),
                pre_memory: Vec::new(),
                post_memory: Vec::new(),
                result: json!({"bool": true}),
                ret_val: String::new(),
                shadow: None,
            };
            let Err(err) = path.judge(&mut solver, &shared, &empty_input, &[record], 12, |_, _| Ok(())) else {
                panic!("活动守卫不唯一时 judge 必须返回错误");
            };
            assert!(matches!(err, ExecError::Type(msg, _) if msg.contains("类不唯一")));
            assert_eq!(solver.transaction_depth(), 0);

            let Err(err) = path.judge(&mut solver, &shared, &empty_input, &[], 12, |_, _| Ok(())) else {
                panic!("后态不唯一时 judge 必须返回错误");
            };
            assert!(matches!(err, ExecError::Type(msg, _) if msg.contains("后态不唯一")));
            assert_eq!(solver.transaction_depth(), 0);
        }
    }

    #[test]
    fn try_decode_concrete_val_covers_struct_enum_ctor_and_wide_bits() {
        let mut symtab = crate::ir::Symtab::new();
        let mode_ty = symtab.intern("zMode");
        let mode_m = symtab.intern("zMachine");
        let mode_u = symtab.intern("zUser");
        let field_bits = symtab.intern("zbits");
        let field_mode = symtab.intern("zmode");
        let ctor_load = symtab.intern("zLOAD");
        let mut shared = SharedState::<B64>::empty(symtab);
        shared.type_info.enums.insert(mode_ty, vec![mode_m, mode_u]);
        shared.type_info.enum_members.insert(mode_m, (0, 2, mode_ty));
        shared.type_info.enum_members.insert(mode_u, (1, 2, mode_ty));

        // 1. enum
        let enum_json = json!({"enum": "User"});
        let expected_enum =
            Val::Enum(crate::smt::EnumMember { enum_id: crate::smt::EnumId::from_name(mode_ty), member: 1 });
        assert_eq!(try_decode_concrete_val(&enum_json, &shared), Some(expected_enum.clone()));
        assert_eq!(encode_concrete_val(&expected_enum, &shared), enum_json);
        assert_eq!(try_decode_concrete_val(&json!({"enum": "UnknownMode"}), &shared), None);

        // 2. struct
        let struct_json = json!({"struct": {"bits": {"bits": "1010"}, "mode": {"enum": "Machine"}}});
        let expected_struct = Val::Struct(
            [
                (field_bits, Val::Bits(B64::new(0b1010, 4))),
                (
                    field_mode,
                    Val::Enum(crate::smt::EnumMember { enum_id: crate::smt::EnumId::from_name(mode_ty), member: 0 }),
                ),
            ]
            .into_iter()
            .collect(),
        );
        assert_eq!(try_decode_concrete_val(&struct_json, &shared), Some(expected_struct.clone()));
        assert_eq!(encode_concrete_val(&expected_struct, &shared), struct_json);
        assert_eq!(try_decode_concrete_val(&json!({"struct": {"unknown_field": {"bits": "1"}}}), &shared), None);

        // 3. ctor
        let ctor_json = json!({"ctor": "LOAD", "value": struct_json});
        let expected_ctor = Val::Ctor(ctor_load, Box::new(expected_struct));
        assert_eq!(try_decode_concrete_val(&ctor_json, &shared), Some(expected_ctor.clone()));
        assert_eq!(encode_concrete_val(&expected_ctor, &shared), ctor_json);
        assert_eq!(try_decode_concrete_val(&json!({"ctor": "NO_SUCH_CTOR", "value": {"unit": true}}), &shared), None);

        // 4. bits：0 位、64 位合法；超宽 65 位（>64 位）或非法位字符返回 None。
        assert_eq!(try_decode_concrete_val(&json!({"bits": ""}), &shared), Some(Val::Bits(B64::zeros(0))));
        let bits64 = "1".repeat(64);
        assert_eq!(try_decode_concrete_val(&json!({"bits": bits64}), &shared), Some(Val::Bits(B64::new(u64::MAX, 64))));
        let bits65 = "1".repeat(65);
        assert_eq!(try_decode_concrete_val(&json!({"bits": bits65}), &shared), None);
        assert_eq!(try_decode_concrete_val(&json!({"bits": "01x0"}), &shared), None);
    }

    #[test]
    fn concrete_json_eq_and_leaf_json_to_exp_match_signed_int_and_bits() {
        use crate::smt::smtlib::Ty;

        let b64_4 = json!({"bits": format!("{:064b}", 4u64)});
        let b64_8 = json!({"bits": format!("{:064b}", 8u64)});
        let b64_neg1 = json!({"bits": "1".repeat(64)});
        let b32_4 = json!({"bits": format!("{:032b}", 4u32)});
        let i64_4 = json!({"i64": "4"});
        let i64_neg1 = json!({"i64": "-1"});

        // bits(64) <-> i64 双向二补数等价
        assert!(concrete_json_eq(&b64_4, &i64_4));
        assert!(concrete_json_eq(&i64_4, &b64_4));
        assert!(concrete_json_eq(&b64_neg1, &i64_neg1));
        assert!(concrete_json_eq(&i64_neg1, &b64_neg1));
        assert!(!concrete_json_eq(&b64_8, &i64_4));
        assert!(!concrete_json_eq(&i64_4, &b64_8));
        assert!(!concrete_json_eq(&b32_4, &i64_4));
        assert!(!concrete_json_eq(&i64_4, &b32_4));

        // bits(128) <-> i128 双向二补数等价
        let b128_4 = json!({"bits": format!("{:0128b}", 4u128)});
        let b128_8 = json!({"bits": format!("{:0128b}", 8u128)});
        let b128_neg1 = json!({"bits": "1".repeat(128)});
        let b128_neg2 = json!({"bits": format!("{:0128b}", (-2i128) as u128)});
        let i128_4 = json!({"i128": "4"});
        let i128_neg1 = json!({"i128": "-1"});
        let i128_neg2 = json!({"i128": "-2"});

        assert!(concrete_json_eq(&b128_4, &i128_4));
        assert!(concrete_json_eq(&i128_4, &b128_4));
        assert!(concrete_json_eq(&b128_neg1, &i128_neg1));
        assert!(concrete_json_eq(&i128_neg1, &b128_neg1));
        assert!(!concrete_json_eq(&b128_8, &i128_4));
        assert!(!concrete_json_eq(&i128_4, &b128_8));
        assert!(!concrete_json_eq(&b64_4, &i128_4));
        assert!(!concrete_json_eq(&i64_4, &i128_4));

        // 嵌套 ctor / struct / vector 递归比较
        let lhs_nested = json!({
            "ctor": "LOAD",
            "value": {
                "struct": {
                    "word_width": b64_4,
                    "offsets": {"vector": [b64_neg1, b128_neg1]},
                    "flags": {"list": [{"bool": true}]}
                }
            }
        });
        let rhs_nested = json!({
            "ctor": "LOAD",
            "value": {
                "struct": {
                    "word_width": i64_4,
                    "offsets": {"vector": [i64_neg1, i128_neg1]},
                    "flags": {"list": [{"bool": true}]}
                }
            }
        });
        let rhs_nested_mismatch = json!({
            "ctor": "LOAD",
            "value": {
                "struct": {
                    "word_width": b64_8,
                    "offsets": {"vector": [i64_neg1, i128_neg1]},
                    "flags": {"list": [{"bool": true}]}
                }
            }
        });
        let rhs_nested_short_vec = json!({
            "ctor": "LOAD",
            "value": {
                "struct": {
                    "word_width": i64_4,
                    "offsets": {"vector": [i64_neg1]},
                    "flags": {"list": [{"bool": true}]}
                }
            }
        });
        assert!(concrete_json_eq(&lhs_nested, &rhs_nested));
        assert!(concrete_json_eq(&rhs_nested, &lhs_nested));
        assert!(!concrete_json_eq(&lhs_nested, &rhs_nested_mismatch));
        assert!(!concrete_json_eq(&lhs_nested, &rhs_nested_short_vec));

        // leaf_json_to_exp 对 BitVec(64) <- i64 与 BitVec(128) <- i128 产生与 bits 完全一致的 Exp
        let shared = SharedState::<B64>::empty(crate::ir::Symtab::new());
        assert_eq!(leaf_json_to_exp(&Ty::BitVec(64), &i64_4, &shared), Some(Exp::Bits64(B64::new(4, 64))));
        assert_eq!(
            leaf_json_to_exp(&Ty::BitVec(64), &i64_neg1, &shared),
            leaf_json_to_exp(&Ty::BitVec(64), &b64_neg1, &shared)
        );
        assert_eq!(leaf_json_to_exp(&Ty::BitVec(32), &i64_4, &shared), None);
        assert_eq!(
            leaf_json_to_exp(&Ty::BitVec(128), &i128_4, &shared),
            leaf_json_to_exp(&Ty::BitVec(128), &b128_4, &shared)
        );
        assert_eq!(
            leaf_json_to_exp(&Ty::BitVec(128), &i128_neg2, &shared),
            leaf_json_to_exp(&Ty::BitVec(128), &b128_neg2, &shared)
        );
        assert_eq!(leaf_json_to_exp(&Ty::BitVec(64), &i128_4, &shared), None);
    }

    #[test]
    fn samples_judge_core_ground_refutes_unique_guard_and_falls_back_on_overlap_or_free_guard() {
        use crate::smt::{smtlib::Ty, WriteOpts};
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let shared = SharedState::empty(crate::ir::Symtab::new());
        let loc = SourceLoc::unknown();

        // 1. 多级顺序页表读 (pte -> data) + 缺失但路径唯一确定的前态寄存器 y (bind_incremental 补齐)
        //    + 复杂守卫/地址 (defined_accesses 单次命名且事务回滚零残留) + 失活写不误清空字节表：
        //    ground 惰性传播将 different 严格求值为 false，跳过 guard_unique 的 SMT 查询。
        {
            let mut solver = Solver::<B64>::new(&context);
            let base = solver.declare_bitvector(64, loc);
            let y = solver.declare_bitvector(8, loc);
            // y 未在 input.pre_registers 中显式给出，但由路径约束 base[7:0] == y 唯一决定。
            solver.assert_eq(Exp::Var(y), Exp::Extract(7, 0, Box::new(Exp::Var(base))));
            let pte = solver.declare_bitvector(64, loc);
            let data = solver.declare_bitvector(8, loc);
            let inactive_guard =
                solver.define_const(Exp::Eq(Box::new(Exp::Var(y)), Box::new(Exp::Bits64(B64::new(0xff, 8)))), loc);
            let active_guard = solver.define_const(
                Exp::And(
                    Box::new(Exp::Eq(Box::new(Exp::Var(y)), Box::new(Exp::Bits64(B64::new(0x00, 8))))),
                    Box::new(Exp::Eq(Box::new(Exp::Var(data)), Box::new(Exp::Bits64(B64::new(0x5a, 8))))),
                ),
                loc,
            );
            let unknown_addr = solver.declare_bitvector(64, loc);
            let path = SamplePath {
                terminal: Default::default(),
                pre: BTreeMap::from([("base".into(), Val::Symbolic(base)), ("y".into(), Val::Symbolic(y))]),
                post: BTreeMap::from([("base".into(), Val::Symbolic(base)), ("y".into(), Val::Symbolic(y))]),
                result: Val::Symbolic(data),
                memory: vec![
                    // 事件 0：从 base 读出 64 位二级地址 pte = 0x2000。
                    Event::ReadMem {
                        value: Val::Symbolic(pte),
                        read_kind: Val::Unit,
                        address: Val::Symbolic(base),
                        bytes: 8,
                        tag_value: None,
                        opts: Default::default(),
                        region: "mem",
                    },
                    // 事件 1：失活符号地址写（守卫恒为 false，不得误清空字节表）。
                    Event::WriteMem {
                        value: solver.declare_const(Ty::Bool, loc),
                        write_kind: Val::Unit,
                        address: Val::Symbolic(unknown_addr),
                        data: Val::Bits(B64::new(0xee, 8)),
                        bytes: 1,
                        tag_value: None,
                        opts: WriteOpts::default(),
                        region: "mem",
                    },
                    // 事件 2：不重叠活动写 (pte + 8 = 0x2008)，验证复杂地址/守卫走 defined_accesses。
                    Event::WriteMem {
                        value: solver.declare_const(Ty::Bool, loc),
                        write_kind: Val::Unit,
                        address: Val::Symbolic(solver.define_const(
                            Exp::Bvadd(Box::new(Exp::Var(pte)), Box::new(Exp::Bits64(B64::new(8, 64)))),
                            loc,
                        )),
                        data: Val::Bits(B64::new(0x77, 8)),
                        bytes: 1,
                        tag_value: None,
                        opts: WriteOpts::default(),
                        region: "mem",
                    },
                    // 事件 3：从 pte (0x2000) 读出字节 data = 0x5a，决定合并守卫 active_guard = true。
                    Event::ReadMem {
                        value: Val::Symbolic(data),
                        read_kind: Val::Unit,
                        address: Val::Symbolic(pte),
                        bytes: 1,
                        tag_value: None,
                        opts: Default::default(),
                        region: "mem",
                    },
                ],
                memory_guards: BTreeMap::from([
                    (1, Exp::Var(inactive_guard)),
                    (2, Exp::Eq(Box::new(Exp::Var(pte)), Box::new(Exp::Bits64(B64::new(0x2000, 64))))),
                ]),
                register_write_guards: BTreeMap::new(),
            };
            let mut pre_memory = (0..8u64)
                .map(|i| MemoryCell {
                    address: 0x1000 + i,
                    value: Some(((0x2000u64 >> (8 * i)) & 0xff) as u8),
                    bytes: 1,
                })
                .collect::<Vec<_>>();
            pre_memory.push(MemoryCell { address: 0x2000, value: Some(0x5a), bytes: 1 });
            let input = Sample {
                clause_id: String::new(),
                terminal: Default::default(),
                schema_version: 1,
                sample_id: 21,
                mode: "merge".into(),
                path_signature: 33,
                class_id: None,
                truncated: false,
                pre_registers: BTreeMap::from([("base".into(), json!({"bits": format!("{:064b}", 0x1000u64)}))]),
                post_registers: BTreeMap::new(),
                checks: Default::default(),
                isa_state: BTreeMap::new(),
                pre_tags: Default::default(),
                post_tags: Default::default(),
                pre_memory,
                post_memory: Vec::new(),
                result: Value::Null,
                ret_val: String::new(),
                shadow: None,
            };
            let records = [judge_record(1, active_guard)];
            let trace_before = solver.trace().to_vec().len();
            TEST_GUARD_UNIQUE_SMT_CALLS.with(|c| c.set(0));
            let outcome = path.judge_typed(&mut solver, &shared, &input, &records, 33, None, |_, _| Ok(())).unwrap();
            let CertifyOutcome::Accepted(judged) = outcome else {
                panic!("多级读确定守卫且缺失前态寄存器唯一确定时必须 Accepted");
            };
            assert_eq!(judged.guard_vector, "1");
            assert_eq!(judged.sample.pre_registers["y"], json!({"bits": "00000000"}));
            assert_eq!(judged.sample.checks.written_memory, BTreeSet::from([0x2008]));
            assert_eq!(solver.transaction_depth(), 0);
            assert_eq!(solver.trace().to_vec().len(), trace_before);
            // ground 将 different 严格求值为 false，guard_unique 阶段发起的 SMT 查询次数精确为 0。
            assert_eq!(TEST_GUARD_UNIQUE_SMT_CALLS.with(|c| c.get()), 0);
        }

        // 2. 活动写地址可能与后续 ReadMem 重叠（符号写地址由路径不等式约束，ground 无法静态排除重叠）：
        //    ground 清空字节表并返回 false，必须无损回退到完整 SMT 求解器完成唯一性认证。
        {
            let mut solver = Solver::<B64>::new(&context);
            let waddr = solver.declare_bitvector(64, loc);
            // 路径不等式约束 waddr == 0x3000（不在 self.pre 中，也非字面量等式，ground 视 waddr 为未知地址）。
            solver.assert(Exp::Bvuge(Box::new(Exp::Var(waddr)), Box::new(Exp::Bits64(B64::new(0x3000, 64)))));
            solver.assert(Exp::Bvule(Box::new(Exp::Var(waddr)), Box::new(Exp::Bits64(B64::new(0x3000, 64)))));
            let data = solver.declare_bitvector(8, loc);
            let guard =
                solver.define_const(Exp::Eq(Box::new(Exp::Var(data)), Box::new(Exp::Bits64(B64::new(0x42, 8)))), loc);
            let path = SamplePath {
                terminal: Default::default(),
                pre: BTreeMap::new(),
                post: BTreeMap::new(),
                result: Val::Symbolic(data),
                memory: vec![
                    Event::WriteMem {
                        value: solver.declare_const(Ty::Bool, loc),
                        write_kind: Val::Unit,
                        address: Val::Symbolic(waddr),
                        data: Val::Bits(B64::new(0x99, 8)),
                        bytes: 1,
                        tag_value: None,
                        opts: WriteOpts::default(),
                        region: "mem",
                    },
                    Event::ReadMem {
                        value: Val::Symbolic(data),
                        read_kind: Val::Unit,
                        address: Val::Bits(B64::new(0x2000, 64)),
                        bytes: 1,
                        tag_value: None,
                        opts: Default::default(),
                        region: "mem",
                    },
                ],
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
            };
            let input = Sample {
                clause_id: String::new(),
                terminal: Default::default(),
                schema_version: 1,
                sample_id: 22,
                mode: "merge".into(),
                path_signature: 34,
                class_id: None,
                truncated: false,
                pre_registers: BTreeMap::new(),
                post_registers: BTreeMap::new(),
                checks: Default::default(),
                isa_state: BTreeMap::new(),
                pre_tags: Default::default(),
                post_tags: Default::default(),
                pre_memory: vec![MemoryCell { address: 0x2000, value: Some(0x42), bytes: 1 }],
                post_memory: Vec::new(),
                result: Value::Null,
                ret_val: String::new(),
                shadow: None,
            };
            let records = [judge_record(1, guard)];
            TEST_GUARD_UNIQUE_SMT_CALLS.with(|c| c.set(0));
            let outcome = path.judge_typed(&mut solver, &shared, &input, &records, 34, None, |_, _| Ok(())).unwrap();
            let CertifyOutcome::Accepted(judged) = outcome else {
                panic!("回退完整 SMT 后必须证明 waddr=0x3000 不覆盖 0x2000 并 Accepted");
            };
            assert_eq!(judged.guard_vector, "1");
            assert_eq!(TEST_GUARD_UNIQUE_SMT_CALLS.with(|c| c.get()), 1);

            // 若重叠写的数据真实覆盖 0x2000 或其他地址（未知），回退 SMT 必须精确发起 1 次查询并拒绝 NonUniqueGuard。
            let mut solver_ambig = Solver::<B64>::new(&context);
            let free_waddr = solver_ambig.declare_bitvector(64, loc);
            solver_ambig.assert(Exp::Or(
                Box::new(Exp::Eq(Box::new(Exp::Var(free_waddr)), Box::new(Exp::Bits64(B64::new(0x2000, 64))))),
                Box::new(Exp::Eq(Box::new(Exp::Var(free_waddr)), Box::new(Exp::Bits64(B64::new(0x3000, 64))))),
            ));
            let ambig_data = solver_ambig.declare_bitvector(8, loc);
            let ambig_guard = solver_ambig
                .define_const(Exp::Eq(Box::new(Exp::Var(ambig_data)), Box::new(Exp::Bits64(B64::new(0x42, 8)))), loc);
            let ambig_path = SamplePath {
                terminal: Default::default(),
                pre: BTreeMap::new(),
                post: BTreeMap::new(),
                result: Val::Unit,
                memory: vec![
                    Event::WriteMem {
                        value: solver_ambig.declare_const(Ty::Bool, loc),
                        write_kind: Val::Unit,
                        address: Val::Symbolic(free_waddr),
                        data: Val::Bits(B64::new(0x99, 8)),
                        bytes: 1,
                        tag_value: None,
                        opts: WriteOpts::default(),
                        region: "mem",
                    },
                    Event::ReadMem {
                        value: Val::Symbolic(ambig_data),
                        read_kind: Val::Unit,
                        address: Val::Bits(B64::new(0x2000, 64)),
                        bytes: 1,
                        tag_value: None,
                        opts: Default::default(),
                        region: "mem",
                    },
                ],
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
            };
            TEST_GUARD_UNIQUE_SMT_CALLS.with(|c| c.set(0));
            let ambig_outcome = ambig_path
                .judge_typed(&mut solver_ambig, &shared, &input, &[judge_record(1, ambig_guard)], 35, None, |_, _| {
                    Ok(())
                })
                .unwrap();
            assert!(matches!(ambig_outcome, CertifyOutcome::Rejected(JudgeReject::NonUniqueGuard)));
            assert_eq!(TEST_GUARD_UNIQUE_SMT_CALLS.with(|c| c.get()), 1);
            assert_eq!(solver_ambig.transaction_depth(), 0);
        }

        // strict == false（SamplePath::judge）遇到缺失自由前态寄存器 x 且守卫依赖 x 时，
        // 绝不能提前 bind_incremental / 读取 judged.pre_registers 掩盖 NonUniqueGuard。
        {
            let mut solver = Solver::<B64>::new(&context);
            let x_sym = solver.declare_bitvector(64, loc);
            let g_sym = solver
                .define_const(Exp::Eq(Box::new(Exp::Var(x_sym)), Box::new(Exp::Bits64(B64::new(0x1234, 64)))), loc);
            let mut pre = BTreeMap::new();
            pre.insert("x".into(), Val::Symbolic(x_sym));
            let path = SamplePath {
                terminal: Default::default(),
                pre,
                post: BTreeMap::new(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
            };
            let input = Sample {
                terminal: Default::default(),
                schema_version: 1,
                sample_id: 36,
                mode: "test".into(),
                path_signature: 0,
                clause_id: "test".into(),
                class_id: None,
                truncated: false,
                pre_registers: BTreeMap::new(),
                post_registers: BTreeMap::new(),
                checks: Default::default(),
                isa_state: BTreeMap::new(),
                pre_tags: Default::default(),
                post_tags: Default::default(),
                pre_memory: Vec::new(),
                post_memory: Vec::new(),
                result: Value::Null,
                ret_val: String::new(),
                shadow: None,
            };
            let err = path
                .judge(&mut solver, &shared, &input, &[judge_record(1, g_sym)], 36, |_, _| Ok(()))
                .err()
                .expect("strict == false 遇到缺失自由寄存器依赖守卫必须报错");
            assert!(matches!(err, ExecError::Type(ref msg, _) if msg.contains("类不唯一")), "实际错误: {err:?}");
            assert_eq!(solver.transaction_depth(), 0);
        }
    }
}
