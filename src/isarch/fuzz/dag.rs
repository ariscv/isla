//! 每路径一个文件，写出后立即重读，核对路径身份、定义序列及守卫数量。
use super::io::write_json;
use crate::isarch::resident::ResidentPath;
use isla_lib::{bitvector::BV, ir::SharedState, smt::ManagedContext};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

pub fn export<B: BV>(
    paths: &[ResidentPath<B>],
    context: &mut ManagedContext,
    shared: &SharedState<B>,
    output: &Path,
) -> f64 {
    let directory = output.join("dag");
    std::fs::create_dir_all(&directory).unwrap();
    let mut manifest = Vec::new();
    let mut guards = 0;
    let mut replay_seconds = 0.0;
    let mut signatures = BTreeMap::<u64, usize>::new();
    for path in paths {
        *signatures.entry(path.signature).or_default() += 1;
    }
    for (index, path) in paths.iter().enumerate() {
        let started = std::time::Instant::now();
        let mut value = context.with_solver(&path.checkpoint, |solver| {
            replay_seconds += started.elapsed().as_secs_f64();
            path.path.export_dag(solver, shared, &path.records, path.signature)
        });
        // 与 judged 的守卫坐标一致；进程内编号不进入确定性数据接口。
        value["schema_version"] = json!(3);
        value["clause_id"] = json!(path.clause_id);
        for guard in value["guards"].as_array_mut().unwrap() {
            guard["record_id"] = guard["coordinate"].clone();
        }
        let name = if signatures[&path.signature] == 1 {
            format!("path-{}.json", path.signature)
        } else {
            format!("path-{}-{index}.json", path.signature)
        };
        write_json(&directory.join(&name), &value);
        let reread: Value =
            serde_json::from_reader(std::fs::File::open(directory.join(&name)).unwrap()).expect("DAG 重读失败");
        assert_eq!(reread, value, "DAG 重读改变内容");
        assert_eq!(reread["path_signature"], json!(path.signature));
        assert_eq!(reread["guards"].as_array().unwrap().len(), path.records.len());
        guards += path.records.len();
        manifest.push(json!({"file":format!("dag/{name}"),"clause_id":path.clause_id,"path_signature":path.signature,"guards":path.records.len(),"definitions":reread["definitions"].as_array().unwrap().len()}));
    }
    assert_eq!(manifest.len(), paths.len());
    write_json(
        &output.join("dag-manifest.json"),
        &json!({"schema_version":3,"paths":paths.len(),"guards":guards,"reread_consistent":true,"entries":manifest}),
    );
    replay_seconds
}
