//! corpus 的有效性由当前模型重新认证；类号只是兼容输出中的目录名次。
use super::io::write_json;
use crate::isarch::isa::Isa;
use isla_lib::{
    bitvector::BV,
    executor::samples::Sample,
    ir::{SharedState, Val},
    zencode,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};
use std::path::Path;

pub(super) fn incompatible(detail: impl std::fmt::Display) -> String {
    format!("语料与当前 IR 不兼容，请使用当前 IR 重新导出 corpus：{detail}")
}

/// 仅用于本机快档和认证档各自求解得到的见证。外部语料必须先复核原值。
pub(super) fn align_nondeterministic_registers(sample: &mut Value, certified: &Value) -> bool {
    let names = &certified["checks"]["nondeterministic_registers"];
    if sample["checks"]["nondeterministic_registers"] != *names {
        return false;
    }
    if let Some(names) = names.as_array() {
        for name in names {
            let name = name.as_str().expect("认证的寄存器名必须是字符串");
            let Some(value) = sample["post_registers"].get_mut(name) else { return false };
            value.clone_from(certified["post_registers"].get(name).expect("认证的非确定寄存器必须有后态"));
        }
    }
    true
}

// 样本 v1 的寄存器值是 JSON，外层反序列化无法校验 IR 内的结构体字段。
pub(super) fn value_shape<B: BV>(value: &Value, current: Option<&Val<B>>, shared: &SharedState<B>) -> bool {
    if let Some(Val::Guarded(_, choices)) = current {
        return value_shape(value, Some(&choices.0), shared) && value_shape(value, Some(&choices.1), shared);
    }
    let Some(object) = value.as_object() else { return false };
    let Some((tag, payload)) = object.iter().find(|(key, _)| *key != "value") else { return false };
    if object.len() != if tag == "ctor" { 2 } else { 1 } {
        return false;
    }
    match current {
        Some(Val::Struct(fields)) => {
            return tag == "struct"
                && payload.as_object().is_some_and(|values| {
                    fields.len() == values.len()
                        && fields.iter().all(|(name, field)| {
                            values
                                .get(&zencode::decode(shared.symtab.to_str(*name)))
                                .is_some_and(|value| value_shape(value, Some(field), shared))
                        })
                });
        }
        Some(Val::Vector(values) | Val::List(values) | Val::VectorPrefix { slots: values, .. }) => {
            let expected = if matches!(current, Some(Val::List(_))) { "list" } else { "vector" };
            return tag == expected
                && payload.as_array().is_some_and(|items| {
                    items.iter().zip(values).all(|(item, field)| value_shape(item, Some(field), shared))
                });
        }
        Some(Val::Ctor(name, field)) if tag == "ctor" => {
            return payload.as_str().is_some_and(|ctor| {
                // 与其他构造器的值直接判为不匹配，不会读取载荷。
                ctor != zencode::decode(shared.symtab.to_str(*name))
                    || value_shape(&value["value"], Some(field), shared)
            });
        }
        Some(Val::String(_)) if tag != "bits" => return tag == "string" && payload.is_string(),
        _ => (),
    }
    match tag.as_str() {
        "unit" => payload == true,
        "bool" => payload.is_boolean(),
        "bits" => payload.as_str().is_some_and(|bits| bits.bytes().all(|bit| matches!(bit, b'0' | b'1'))),
        "i64" => payload.as_str().is_some_and(|x| x.parse::<i64>().is_ok()),
        "i128" => payload.as_str().is_some_and(|x| x.parse::<i128>().is_ok()),
        "string" => payload.is_string(),
        "enum" => payload.as_str().is_some_and(|name| shared.enum_member_from_str(name).is_some()),
        "ctor" => payload.as_str().is_some_and(|name| {
            shared.symtab.get(&zencode::encode(name)).is_some() && value_shape(&value["value"], None, shared)
        }),
        "struct" => payload.as_object().is_some_and(|fields| {
            fields.iter().all(|(name, field)| {
                shared.symtab.get(&zencode::encode(name)).is_some() && value_shape(field, None, shared)
            })
        }),
        "vector" | "list" => {
            payload.as_array().is_some_and(|items| items.iter().all(|item| value_shape(item, None, shared)))
        }
        _ => false,
    }
}

pub(super) fn validate_sample_prelude(
    sample: &Sample,
    #[allow(unused_variables)] isa: Option<&dyn Isa>,
    #[allow(unused_variables)] allow_prelude: bool,
) -> Result<(), String> {
    if let Some(spec) = sample.shadow.as_ref().filter(|s| s.is_chained()) {
        if !cfg!(feature = "fuzz-shadow")
            || !spec.prelude.is_empty()
            || !(1..=5).contains(&spec.chained_suffix.len())
            || !isa.is_some_and(|isa| spec.chained_suffix.iter().all(|bytes| isa.chain_encoding_allowed(sample, bytes)))
        {
            return Err(incompatible(format!("样本 {} 链式序列不合法", sample.sample_id)));
        }
    }
    let Some(prelude) = sample.shadow.as_ref().map(|s| s.prelude.as_slice()).filter(|p| !p.is_empty()) else {
        return Ok(());
    };
    #[cfg(not(feature = "fuzz-prelude"))]
    {
        let _ = prelude;
        return Err(incompatible(format!("样本 {} 携带外部前导，但当前构建未启用 fuzz-prelude", sample.sample_id)));
    }
    #[cfg(feature = "fuzz-prelude")]
    {
        if !allow_prelude {
            return Err(incompatible(format!("样本 {} 携带外部前导，但运行时已禁用前导功能", sample.sample_id)));
        }
        let Some(isa) = isa else {
            return Err(incompatible(format!(
                "样本 {} 携带外部前导，但当前目标缺少 ISA 前导校验能力",
                sample.sample_id
            )));
        };
        isa.validate_prelude(sample, prelude)
            .map_err(|error| incompatible(format!("样本 {} 前导校验失败：{error}", sample.sample_id)))
    }
}

pub(super) fn validate_input<B: BV>(
    sample: &Sample,
    pre: &BTreeMap<String, Val<B>>,
    shared: &SharedState<B>,
    isa: Option<&dyn Isa>,
    allow_prelude: bool,
) -> Result<(), String> {
    validate_sample_prelude(sample, isa, allow_prelude)?;
    for name in isa.into_iter().flat_map(|isa| isa.corpus_fixed_lists()) {
        if let Some(Val::List(items)) = pre.get(*name) {
            let count = sample.pre_registers.get(*name).and_then(|value| value["list"].as_array()).map(Vec::len);
            if count != Some(items.len()) {
                return Err(incompatible(format!(
                    "样本 {} 的 pre_registers.{name} 应有 {} 项，实际为 {}",
                    sample.sample_id,
                    items.len(),
                    count.map_or_else(|| "缺失或格式错误".into(), |n| n.to_string())
                )));
            }
        }
    }
    for (name, value) in &sample.pre_registers {
        if let Some(current) = pre.get(name) {
            if !value_shape(value, Some(current), shared) {
                return Err(incompatible(format!(
                    "样本 {} 的 pre_registers.{name} 结构与当前 IR 不同",
                    sample.sample_id
                )));
            }
        }
    }
    Ok(())
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
pub struct ClassIdentity {
    pub scenario_config_id: String,
    #[serde(default)]
    pub clause_id: String,
    pub path_signature: u64,
    pub guard_vector: String,
}
impl ClassIdentity {
    pub fn path_key(&self) -> (&str, u64) {
        (&self.clause_id, self.path_signature)
    }
}

pub struct Directory {
    pub classes: BTreeMap<ClassIdentity, (usize, u64)>,
    pub entries: BTreeMap<u64, ClassIdentity>,
}
impl Directory {
    pub fn local_class_id(&self, sample_id: u64) -> usize {
        self.classes[&self.entries[&sample_id]].0
    }

    pub fn entry_identity(&self, sample_id: u64) -> &ClassIdentity {
        &self.entries[&sample_id]
    }

    pub fn identity(&self, scenario: &str, row: &Value) -> ClassIdentity {
        ClassIdentity {
            scenario_config_id: scenario.into(),
            clause_id: row["clause_id"].as_str().unwrap_or_default().into(),
            path_signature: row["path_signature"].as_u64().unwrap(),
            guard_vector: row["guard_vector"].as_str().unwrap().into(),
        }
    }
    pub(super) fn checked_identity(
        scenario: &str,
        input: &Sample,
        row: &Option<Value>,
        isa: Option<&dyn Isa>,
    ) -> Result<(ClassIdentity, usize), String> {
        let invalid = |reason: &str| incompatible(format!("样本 {} {reason}", input.sample_id));
        let row = row.as_ref().ok_or_else(|| invalid("未被任何路径接纳"))?;
        if row["path_signature"] != json!(input.path_signature) {
            return Err(invalid("的路径签名改变"));
        }
        let clause = row["clause_id"].as_str().unwrap_or_default();
        if !input.clause_id.is_empty() && input.clause_id != clause {
            return Err(invalid("的子句改变"));
        }
        if row["guard_unique"] != true || row["post_unique"] != true {
            return Err(invalid("的守卫或后态不唯一"));
        }
        let expected = serde_json::to_value(input).unwrap();
        for field in [
            "terminal",
            "result",
            "checks",
            "pre_registers",
            "post_registers",
            "pre_memory",
            "post_memory",
            "pre_tags",
            "post_tags",
            "ret_val",
            "isa_state",
        ] {
            let mut row_val = row["sample"][field].clone();
            let mut exp_val = expected[field].clone();
            if field.ends_with("_registers") {
                for name in isa.into_iter().flat_map(|isa| isa.corpus_ignored_registers()) {
                    row_val.as_object_mut().unwrap().remove(*name);
                    exp_val.as_object_mut().unwrap().remove(*name);
                }
            }
            if row_val != exp_val {
                return Err(invalid(&format!("的 {field} 改变")));
            }
        }
        let identity = ClassIdentity {
            scenario_config_id: scenario.into(),
            clause_id: clause.into(),
            path_signature: input.path_signature,
            guard_vector: row["guard_vector"].as_str().unwrap().into(),
        };
        let source_class_id = input.class_id.ok_or_else(|| invalid("缺少类号"))?;
        Ok((identity, source_class_id))
    }

    pub fn reconfirm(
        scenario: &str,
        corpus: &[Sample],
        judged: &[Option<Value>],
        output: &Path,
        isa: Option<&dyn Isa>,
    ) -> Result<Self, String> {
        assert_eq!(corpus.len(), judged.len());
        let mut imported_classes = BTreeMap::new();
        let mut source_classes = BTreeMap::new();
        let mut entries = BTreeMap::new();
        let mut rows = Vec::new();
        for (input, row) in corpus.iter().zip(judged) {
            let (identity, source_class_id) = Self::checked_identity(scenario, input, row, isa)?;
            let source = source_classes
                .entry((identity.clause_id.clone(), input.path_signature, source_class_id))
                .or_insert_with(|| identity.clone());
            if *source != identity {
                return Err(incompatible(format!("样本 {} 的源类号重复", input.sample_id)));
            }
            imported_classes.entry(identity.clone()).or_insert((source_class_id, input.sample_id));
            assert!(entries.insert(input.sample_id, identity.clone()).is_none());
            rows.push((
                identity,
                source_class_id,
                json!({"sample_id": input.sample_id,"accepted_paths":1,"path_same":true,"state_same":true,
                    "guard_unique":true,"post_unique":true}),
            ));
        }
        let mut classes = BTreeMap::new();
        let mut path = None;
        let mut rank = 0;
        // 按路径和源类号恢复注册顺序。完整语料保留类号，导入子集时仍压紧空缺。
        for identity in source_classes.values() {
            if classes.contains_key(identity) {
                continue;
            }
            let sample_id = imported_classes[identity].1;
            if path != Some(identity.path_key()) {
                path = Some(identity.path_key());
                rank = 0;
            }
            classes.insert(identity.clone(), (rank, sample_id));
            rank += 1;
        }
        for (identity, source_class_id, row) in &mut rows {
            row["class_rank_same"] = json!(*source_class_id == classes[identity].0);
            row["source_class_id"] = json!(*source_class_id);
        }
        write_json(
            &output.join("reconfirm.json"),
            &json!({"certified":true,"corpus_entries":rows.len(),"entries":rows.iter().map(|(_, _, row)| row).collect::<Vec<_>>() }),
        );
        let catalog: Vec<_> = classes
            .iter()
            .map(|(identity, (class_id, sample_id))| {
                json!({
                    "scene":scenario,"identity":identity,"path_signature":identity.path_signature,
                    "guard_vector":identity.guard_vector,"class_id":class_id,
                    "source_class_id":imported_classes[identity].0,"corpus_sample_id":sample_id
                })
            })
            .collect();
        write_json(&output.join("seed-map.json"), &catalog);
        Ok(Self { classes, entries })
    }
}

/// 已认证前态的轻量键。样本编号、类号和可重新判定的后态不参与去重。
pub fn input_key(sample: &Sample) -> u128 {
    input_key_on_path(sample, sample.path_signature)
}

pub(super) fn input_key_on_path(sample: &Sample, signature: u64) -> u128 {
    fn hash_value(value: &Value, hash: &mut impl Hasher) {
        std::mem::discriminant(value).hash(hash);
        match value {
            Value::Null => (),
            Value::Bool(value) => value.hash(hash),
            Value::Number(value) => value.hash(hash),
            Value::String(value) => value.hash(hash),
            Value::Array(items) => {
                items.len().hash(hash);
                for item in items {
                    hash_value(item, hash);
                }
            }
            Value::Object(fields) => {
                fields.len().hash(hash);
                // 对象的字段次序并不属于样本语义。
                let mut fields: Vec<_> = fields.iter().collect();
                fields.sort_unstable_by_key(|(name, _)| *name);
                for (name, value) in fields {
                    name.hash(hash);
                    hash_value(value, hash);
                }
            }
        }
    }

    let state = ahash::RandomState::with_seeds(23, 43, 61, 83);
    let other = ahash::RandomState::with_seeds(29, 47, 67, 89);
    let digest = |state: ahash::RandomState| {
        use std::hash::BuildHasher;
        let mut hash = state.build_hasher();
        sample.clause_id.hash(&mut hash);
        signature.hash(&mut hash);
        for (name, value) in &sample.pre_registers {
            name.hash(&mut hash);
            hash_value(value, &mut hash);
        }
        sample.pre_tags.hash(&mut hash);
        for cell in &sample.pre_memory {
            (cell.address, cell.bytes, cell.value).hash(&mut hash);
        }
        if let Some(shadow) = sample.shadow.as_ref().filter(|s| {
            s.is_chained() || !s.prelude.is_empty() || !s.fallthrough.is_empty() || !s.untaken_target.is_empty()
        }) {
            true.hash(&mut hash);
            shadow.chained_suffix.hash(&mut hash);
            shadow.prelude.hash(&mut hash);
            shadow.fallthrough.hash(&mut hash);
            shadow.untaken_target.hash(&mut hash);
        } else {
            false.hash(&mut hash);
        }
        hash.finish()
    };
    (u128::from(digest(state)) << 64) | u128::from(digest(other))
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::executor::samples::MemoryCell;
    use serde_json::json;

    #[test]
    fn input_key_on_path_invariance_and_sensitivity() {
        let mut base = super::super::tests::example_sample();
        base.pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", 0x0000_0001u64)}));
        base.pre_memory.push(MemoryCell { address: 0x8000_0008, bytes: 1, value: Some(0x55) });
        let k_base = input_key_on_path(&base, 777);

        // 1. 元数据（sample_id / class_id / ret_val / mode）变化绝不改变输入键
        let mut meta_changed = base.clone();
        meta_changed.sample_id = 9999;
        meta_changed.class_id = Some(42);
        meta_changed.ret_val = "changed".into();
        meta_changed.mode = "other".into();
        assert_eq!(input_key_on_path(&meta_changed, 777), k_base);

        // 2. 后态（post_registers / post_memory）变化绝不改变输入键
        let mut post_changed = base.clone();
        post_changed.post_registers.insert("x2".into(), json!({"bits": format!("{:064b}", 0xdead_beefu64)}));
        post_changed.post_memory.push(MemoryCell { address: 0x8000_0000, bytes: 1, value: Some(0xaa) });
        assert_eq!(input_key_on_path(&post_changed, 777), k_base);

        // 3. 前态寄存器保持键集结构不变、仅修改已有值，必须改变输入键
        let mut pre_reg_changed = base.clone();
        pre_reg_changed.pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", 0x1234_5678u64)}));
        assert_eq!(pre_reg_changed.pre_registers.len(), base.pre_registers.len());
        assert_ne!(input_key_on_path(&pre_reg_changed, 777), k_base);

        // 4. 前态内存保持长度与地址结构不变、仅修改已有字节值，必须改变输入键
        let mut pre_mem_changed = base.clone();
        pre_mem_changed.pre_memory[0].value = Some(0x56);
        assert_eq!(pre_mem_changed.pre_memory.len(), base.pre_memory.len());
        assert_ne!(input_key_on_path(&pre_mem_changed, 777), k_base);

        // 5. 路径签名不同必须改变输入键
        assert_ne!(input_key_on_path(&base, 778), k_base);
    }
}
