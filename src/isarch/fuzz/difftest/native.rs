//! Rust 原生差分链：L1 构建、宿主执行、日志分类和三方判定，不经过 Python 或样本 JSON 往返。
use super::super::{io, options::EmuHost, testcase};
use super::{classify::classify_log, failure_result, host, observe::finish_result, Config, CANCELLED};
use isla_lib::executor::samples::Sample;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    path::Path,
    sync::atomic::{AtomicBool, Ordering},
};

fn digest(bytes: &[u8]) -> String {
    let mut hash = Sha256::new();
    hash.input(bytes);
    format!("{:x}", hash.result())
}
fn read_json(path: &Path) -> Value {
    serde_json::from_reader(std::fs::File::open(path).expect("无法读取差分配置")).expect("差分配置 JSON 损坏")
}
fn verify_profile(profile: &Value, lock: &Value) {
    let version = lock["schema_version"].as_u64().expect("平台锁缺少版本");
    assert!(matches!(version, 1 | 2), "不支持的平台锁版本");
    let mut generation = serde_json::Map::new();
    for name in ["regions", "harness", "isa", "csr_init", "ir", "isla"] {
        generation.insert(name.into(), profile.get(name).expect("平台缺少生成配置").clone());
    }
    if version == 2 {
        generation["isla"].as_object_mut().unwrap().remove("isarch_sha256");
    }
    assert_eq!(
        digest(io::canonical_json(&Value::Object(generation)).as_bytes()),
        lock["platform_gen_sha256"],
        "平台描述与生成锁不符"
    );
    assert_eq!(
        digest(io::canonical_json(profile.get("env").expect("平台缺少环境记录")).as_bytes()),
        lock["platform_env_sha256"],
        "平台描述与环境锁不符"
    );
}

pub(super) fn run(config: &Config, host: &EmuHost, index: usize, sample: &Sample, stop: &AtomicBool) -> Value {
    let directory = config.output.join(format!("input-{index:06}"));
    std::fs::create_dir_all(&config.output).unwrap();
    std::fs::create_dir(&directory).expect("差分输入目录必须全新，禁止覆盖既有证据");
    let directory = std::fs::canonicalize(directory).unwrap();
    let execute = || -> Result<Value, String> {
        if stop.load(Ordering::SeqCst) || CANCELLED.load(Ordering::SeqCst) {
            return Ok(failure_result(sample.sample_id, "cancelled", "批次已取消".into()));
        }
        let profile = read_json(&config.profile);
        let lock = read_json(&config.lock);
        let files = read_json(&config.files);
        verify_profile(&profile, &lock);
        let platform: testcase::Platform = serde_json::from_value(profile.clone()).expect("平台描述协议错误");
        let generated = testcase::generate(sample, &platform, config.testcase.entry_mode)?;
        let built = testcase::build(&generated, &config.testcase, &directory)?;
        let expected_hash = digest(&std::fs::read(&built.elf).map_err(|e| e.to_string())?);
        let source = json!({"sample_id":sample.sample_id,"certification":"调用方已通过当前 Isla 认证档","lock_schema_version":lock["schema_version"]});
        io::write_json(
            &directory.join("case.json"),
            &json!({"sample":sample,"expected":generated.expected,"instruction":generated.instruction,
            "writes":generated.writes,"pte_addresses":generated.pte_addresses,"symbols":built.symbols,"elf":built.elf,
            "elf_sha256":expected_hash,"build_command":built.build_command,"source":source,"host":host,"entry_mode":match config.testcase.entry_mode{testcase::EntryMode::Mprv=>"mprv",testcase::EntryMode::S=>"s"}}),
        );
        let probe = host::run(host, config, &built, &files, &directory, stop)?;
        if probe.outcome.cancelled {
            return Ok(failure_result(sample.sample_id, "cancelled", "批次已取消，已清理进程树".into()));
        }
        let actual_hash = digest(&std::fs::read(&built.elf).map_err(|e| e.to_string())?);
        let log = String::from_utf8_lossy(&std::fs::read(directory.join("difftest.log")).map_err(|e| e.to_string())?)
            .into_owned();
        let classified =
            classify_log(&log, probe.outcome.code, &built.symbols, Some(&actual_hash), Some(&expected_hash));
        let trace_path = directory.join("native-nemu-trace.jsonl");
        let trace = if trace_path.exists() {
            std::fs::read_to_string(&trace_path)
                .map_err(|e| e.to_string())?
                .lines()
                .map(|line| serde_json::from_str(line).expect("独立 NEMU 追踪 JSON 损坏"))
                .collect::<Vec<Value>>()
        } else {
            vec![]
        };
        let id = format!("input-{index:06}");
        let mut result = finish_result(sample, &generated, &platform, &built.symbols, classified, &trace, &log, &id);
        let metadata = json!({"id":id,"command":probe.command,"returncode":probe.outcome.code,"elapsed":(probe.elapsed*1000.0).round()/1000.0,
            "log":directory.join("difftest.log"),"elf_sha256":actual_hash,"expected_elf_sha256":expected_hash,"source":source,
            "phase":"execute","lock_schema_version":lock["schema_version"],"backend":"rust","host":host});
        result.as_object_mut().unwrap().extend(metadata.as_object().unwrap().clone());
        Ok(result)
    };
    let result = match execute() {
        Ok(result) => result,
        Err(reason) => {
            let cancelled = stop.load(Ordering::SeqCst) || CANCELLED.load(Ordering::SeqCst);
            failure_result(sample.sample_id, if cancelled { "cancelled" } else { "worker-error" }, reason)
        }
    };
    io::write_json(&directory.join("result.json"), &result);
    result
}
