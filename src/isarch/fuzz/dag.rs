//! 每路径一个文件，并行导出路径身份、定义序列及守卫数量。
use super::io::write_json;
use crate::isarch::resident::ResidentPath;
use isla_lib::{
    bitvector::BV,
    ir::SharedState,
    smt::{Config, ManagedContext},
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

pub fn export<B: BV>(paths: &[ResidentPath<B>], shared: &SharedState<B>, output: &Path, threads: usize) -> f64 {
    let directory = output.join("dag");
    std::fs::create_dir_all(&directory).unwrap();
    let mut signatures = BTreeMap::<u64, usize>::new();
    for path in paths {
        *signatures.entry(path.signature).or_default() += 1;
    }
    let workers = threads.max(1).min(paths.len().max(1));
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<(Value, usize, f64)>>> = Mutex::new(vec![None; paths.len()]);
    std::thread::scope(|scope| {
        let signatures = &signatures;
        let directory = &directory;
        let next = &next;
        let results = &results;
        for _ in 0..workers {
            scope.spawn(move || {
                let mut context = ManagedContext::new(Config::for_model());
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    if index >= paths.len() {
                        break;
                    }
                    let path = &paths[index];
                    let started = std::time::Instant::now();
                    let mut replay_secs = 0.0;
                    let mut value = context.with_solver(&path.checkpoint, |solver| {
                        replay_secs = started.elapsed().as_secs_f64();
                        path.path.export_dag(solver, shared, &path.records, path.signature)
                    });
                    // 与 judged 的守卫坐标一致；进程内编号不进入确定性数据接口。
                    value["schema_version"] = json!(3);
                    value["clause_id"] = json!(path.clause_id);
                    for guard in value["guards"].as_array_mut().unwrap() {
                        guard["record_id"] = guard["coordinate"].clone();
                    }
                    assert_eq!(value["path_signature"], json!(path.signature));
                    assert_eq!(value["guards"].as_array().unwrap().len(), path.records.len());
                    let defs_len = value["definitions"].as_array().unwrap().len();
                    let name = if signatures[&path.signature] == 1 {
                        format!("path-{}.json", path.signature)
                    } else {
                        format!("path-{}-{index}.json", path.signature)
                    };
                    write_json(&directory.join(&name), &value);
                    let entry = json!({"file":format!("dag/{name}"),"clause_id":path.clause_id,"path_signature":path.signature,"guards":path.records.len(),"definitions":defs_len});
                    results.lock().unwrap()[index] = Some((entry, path.records.len(), replay_secs));
                }
            });
        }
    });
    let mut manifest = Vec::with_capacity(paths.len());
    let mut guards = 0;
    let mut replay_seconds = 0.0;
    for item in results.into_inner().unwrap() {
        let (entry, g, secs) = item.expect("每条路径必须完成 DAG 导出");
        manifest.push(entry);
        guards += g;
        replay_seconds += secs;
    }
    assert_eq!(manifest.len(), paths.len());
    write_json(
        &output.join("dag-manifest.json"),
        &json!({"schema_version":3,"paths":paths.len(),"guards":guards,"reread_consistent":true,"entries":manifest}),
    );
    replay_seconds
}
