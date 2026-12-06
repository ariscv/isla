//! corpus 的有效性由当前模型重新认证；类号只是兼容输出中的目录名次。
use super::io::write_json;
use isla_lib::{
    bitvector::BV,
    executor::samples::Sample,
    ir::{SharedState, Val},
    zencode,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

pub(super) fn incompatible(detail: impl std::fmt::Display) -> String {
    format!("语料与当前 IR 不兼容，请使用当前 IR 重新导出 corpus：{detail}")
}

// 样本 v1 的寄存器值是 JSON，外层反序列化无法校验 IR 内的结构体字段。
fn value_shape<B: BV>(value: &Value, current: Option<&Val<B>>, shared: &SharedState<B>) -> bool {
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

pub(super) fn validate_input<B: BV>(
    sample: &Sample,
    pre: &BTreeMap<String, Val<B>>,
    shared: &SharedState<B>,
) -> Result<(), String> {
    if let Some(Val::List(regions)) = pre.get("pma_regions") {
        let count = sample.pre_registers.get("pma_regions").and_then(|value| value["list"].as_array()).map(Vec::len);
        if count != Some(regions.len()) {
            return Err(incompatible(format!(
                "样本 {} 的 pre_registers.pma_regions 应有 {} 项，实际为 {}",
                sample.sample_id,
                regions.len(),
                count.map_or_else(|| "缺失或格式错误".into(), |n| n.to_string())
            )));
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
    pub path_signature: u64,
    pub guard_vector: String,
}
pub struct Directory {
    pub classes: BTreeMap<ClassIdentity, (usize, u64)>,
}
impl Directory {
    pub fn local_class_id(&self, sample_id: u64) -> usize {
        self.classes
            .values()
            .find_map(|(class_id, corpus_sample_id)| (*corpus_sample_id == sample_id).then_some(*class_id))
            .expect("已认证初始样本必须属于本地守卫类")
    }

    pub fn identity(&self, scenario: &str, row: &Value) -> ClassIdentity {
        ClassIdentity {
            scenario_config_id: scenario.into(),
            path_signature: row["path_signature"].as_u64().unwrap(),
            guard_vector: row["guard_vector"].as_str().unwrap().into(),
        }
    }
    pub fn reconfirm(
        scenario: &str,
        corpus: &[Sample],
        judged: &[Option<Value>],
        output: &Path,
    ) -> Result<Self, String> {
        assert_eq!(corpus.len(), judged.len());
        let mut imported_classes = BTreeMap::new();
        let mut source_classes = BTreeMap::new();
        let mut rows = Vec::new();
        for (input, row) in corpus.iter().zip(judged) {
            let invalid = |reason: &str| incompatible(format!("样本 {} {reason}", input.sample_id));
            let row = row.as_ref().ok_or_else(|| invalid("未被任何路径接纳"))?;
            if row["path_signature"] != json!(input.path_signature) {
                return Err(invalid("的路径签名改变"));
            }
            if row["guard_unique"] != true || row["post_unique"] != true {
                return Err(invalid("的守卫或后态不唯一"));
            }
            let expected = serde_json::to_value(input).unwrap();
            for field in [
                "terminal",
                "result",
                "pre_registers",
                "post_registers",
                "pre_memory",
                "post_memory",
                "ret_val",
                "isa_state",
            ] {
                let mut row_val = row["sample"][field].clone();
                let mut exp_val = expected[field].clone();
                if field.ends_with("_registers") {
                    if let Some(obj) = row_val.as_object_mut() {
                        obj.remove("x0");
                    }
                    if let Some(obj) = exp_val.as_object_mut() {
                        obj.remove("x0");
                    }
                }
                if row_val != exp_val {
                    return Err(invalid(&format!("的 {field} 改变")));
                }
            }
            let identity = ClassIdentity {
                scenario_config_id: scenario.into(),
                path_signature: input.path_signature,
                guard_vector: row["guard_vector"].as_str().unwrap().into(),
            };
            let source_class_id = input.class_id.ok_or_else(|| invalid("缺少类号"))?;
            if source_classes.insert((input.path_signature, source_class_id), input.sample_id).is_some() {
                return Err(invalid("的源类号重复"));
            }
            if imported_classes.insert(identity.clone(), (source_class_id, input.sample_id)).is_some() {
                return Err(invalid("的类重复"));
            }
            rows.push((
                identity,
                json!({"sample_id": input.sample_id,"accepted_paths":1,"path_same":true,"state_same":true,
                    "guard_unique":true,"post_unique":true}),
            ));
        }
        let mut classes = BTreeMap::new();
        let mut path = None;
        let mut rank = 0;
        for (identity, (source_class_id, sample_id)) in &imported_classes {
            if path != Some(identity.path_signature) {
                path = Some(identity.path_signature);
                rank = 0;
            }
            classes.insert(identity.clone(), (rank, *sample_id));
            rows.iter_mut()
                .find(|(row_identity, _)| row_identity == identity)
                .expect("已认证样本必须存在复核记录")
                .1
                .as_object_mut()
                .unwrap()
                .extend([
                    ("class_rank_same".into(), json!(*source_class_id == rank)),
                    ("source_class_id".into(), json!(*source_class_id)),
                ]);
            rank += 1;
        }
        write_json(
            &output.join("reconfirm.json"),
            &json!({"certified":true,"corpus_entries":rows.len(),"entries":rows.iter().map(|(_, row)| row).collect::<Vec<_>>() }),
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
        Ok(Self { classes })
    }
}
