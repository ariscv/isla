//! Rust 原生差分链：测试程序构建、宿主执行、日志分类和三方判定，不经过 Python 或样本 JSON 往返。
use super::super::{io, options::EmuHost, testcase};
use super::{cancelled_requested, classify::classify_log, failure_result, host, observe::finish_result, Config};
use isla_lib::executor::samples::Sample;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    path::Path,
    sync::atomic::{AtomicBool, Ordering},
};

pub(super) struct CachedProfile {
    pub platform: testcase::Platform,
    pub lock_schema_version: u64,
    pub files: Value,
}

fn digest(bytes: &[u8]) -> String {
    let mut hash = Sha256::new();
    hash.input(bytes);
    format!("{:x}", hash.result())
}
fn read_json(path: &Path) -> Value {
    serde_json::from_reader(std::fs::File::open(path).expect("无法读取差分配置")).expect("差分配置 JSON 损坏")
}
fn verify_profile(profile: &Value, lock: &Value) -> u64 {
    let version = lock["schema_version"].as_u64().expect("平台锁缺少版本");
    assert!(matches!(version, 1..=3), "不支持的平台锁版本");
    let mut generation = serde_json::Map::new();
    for name in ["regions", "harness", "isa", "csr_init", "ir", "isla"] {
        generation.insert(name.into(), profile.get(name).expect("平台缺少生成配置").clone());
    }
    if version >= 3 {
        generation.insert("pmp".into(), profile.get("pmp").cloned().unwrap_or(Value::Null));
    }
    if version >= 2 {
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
    version
}

#[cfg(test)]
mod tests {
    use super::*;

    fn profile(pmp_grain: u64) -> Value {
        json!({
            "regions": [], "harness": {"a": 1}, "pmp": {"grain": pmp_grain}, "isa": {"a": 1},
            "csr_init": {"a": 1}, "ir": {"a": 1}, "isla": {"isarch_sha256": "old", "x": 1},
            "env": {"name": "test"}
        })
    }

    #[test]
    fn profile_lock_v1_v2_exclude_pmp_but_v3_binds_it() {
        const ENV: &str = "7d9fd2051fc32b32feab10946fab6bb91426ab7e39aa5439289ed892864aa91d";
        let v1 = json!({"schema_version": 1, "platform_gen_sha256": "b48b5c11c0d58a3a1ce6e65654189c05c19197f6e50f29849c081d954232c667", "platform_env_sha256": ENV});
        let v2 = json!({"schema_version": 2, "platform_gen_sha256": "1fbb06424ea18b285274e5aa95ae4758c954205ec7516ab36020f51bcdc7a20b", "platform_env_sha256": ENV});
        let v3 = json!({"schema_version": 3, "platform_gen_sha256": "e97326e534e5e22b40bc038cbb62190558c6187c1b9d664823af0e43d1fc879d", "platform_env_sha256": ENV});

        assert_eq!(verify_profile(&profile(99), &v1), 1);
        assert_eq!(verify_profile(&profile(99), &v2), 2);
        assert_eq!(verify_profile(&profile(4), &v3), 3);
        assert!(std::panic::catch_unwind(|| verify_profile(&profile(99), &v3)).is_err());
    }
}

pub(super) fn load_cached_profile(config: &Config, host: &EmuHost) -> CachedProfile {
    let profile = read_json(&config.profile);
    let lock = read_json(&config.lock);
    let files = if matches!(host, EmuHost::Local) { read_json(&config.files) } else { Value::Null };
    let lock_schema_version = verify_profile(&profile, &lock);
    let platform = serde_json::from_value(profile).expect("平台描述协议错误");
    CachedProfile { platform, lock_schema_version, files }
}

pub(super) fn run(
    config: &Config,
    host: &EmuHost,
    cached: &CachedProfile,
    index: usize,
    sample: &Sample,
    stop: &AtomicBool,
) -> Value {
    let directory = config.output.join(format!("input-{index:06}"));
    std::fs::create_dir_all(&config.output).unwrap();
    std::fs::create_dir(&directory).expect("差分输入目录必须全新，禁止覆盖既有证据");
    let directory = std::fs::canonicalize(directory).unwrap();
    let mut evidence = serde_json::Map::new();
    let mut execute = || -> Result<Value, String> {
        if stop.load(Ordering::SeqCst) || cancelled_requested() {
            return Ok(failure_result(sample.sample_id, "cancelled", "批次已取消".into()));
        }
        let generated = match testcase::generate_for_difftest(sample, &cached.platform, config.testcase.entry_mode) {
            Ok(generated) => generated,
            Err(error @ testcase::GenerateError::OutsideCommonRam(_)) => {
                return Ok(failure_result(sample.sample_id, "outside-common-ram", error.to_string()));
            }
            Err(error) => return Err(error.to_string()),
        };
        let built = testcase::build(&generated, &config.testcase, &directory)?;
        let expected_hash = digest(&std::fs::read(&built.elf).map_err(|e| e.to_string())?);
        let source = json!({"sample_id":sample.sample_id,"certification":"调用方已通过当前 Isla 认证档","lock_schema_version":cached.lock_schema_version});
        io::write_json(
            &directory.join("case.json"),
            &json!({"sample":sample,"expected":generated.expected,"instruction":generated.instruction,
            "writes":generated.writes,"pte_addresses":generated.pte_addresses,"symbols":built.symbols,"elf":built.elf,
            "elf_sha256":expected_hash,"build_command":built.build_command,"source":source,"host":host,"entry_mode":match config.testcase.entry_mode{testcase::EntryMode::Mprv=>"mprv",testcase::EntryMode::S=>"s"}}),
        );
        let probe = host::run(host, config, &built, &cached.files, &directory, stop)?;
        evidence.extend(probe.outcome.evidence().as_object().unwrap().clone());
        evidence.extend(json!({"command":probe.command,"returncode":probe.outcome.code(),"elapsed":(probe.elapsed*1000.0).round()/1000.0,
            "log":directory.join("difftest.log"),"expected_elf_sha256":expected_hash,"source":source,
            "phase":"execute","lock_schema_version":cached.lock_schema_version,"backend":"rust","host":host}).as_object().unwrap().clone());
        if let Some(paths) = &probe.paths {
            evidence.extend(serde_json::to_value(paths).unwrap().as_object().unwrap().clone());
        }
        if let Some(error) = probe.collection_error {
            return Err(error);
        }
        let log_path = directory.join("difftest.log");
        let log = if probe.outcome.cancelled && probe.paths.is_none() && probe.outcome.status.is_none() {
            None
        } else {
            let bytes = std::fs::read(&log_path).map_err(|e| format!("读取完整差分日志失败：{e}"))?;
            evidence.insert("log_complete".into(), json!(true));
            Some(String::from_utf8_lossy(&bytes).into_owned())
        };
        if probe.outcome.cancelled {
            return Ok(failure_result(sample.sample_id, "cancelled", "批次已取消，已清理进程树".into()));
        }
        let actual_hash = digest(&std::fs::read(&built.elf).map_err(|e| e.to_string())?);
        evidence.insert("elf_sha256".into(), json!(actual_hash));
        let log = log.expect("已执行差分必须有完整日志");
        let classified =
            classify_log(&log, probe.outcome.code(), &built.symbols, Some(&actual_hash), Some(&expected_hash));
        let trace_path = directory.join("native-nemu-trace.jsonl");
        let trace = if super::classify::requires_observation(&classified) {
            std::fs::read_to_string(&trace_path)
                .map_err(|e| format!("读取独立 NEMU 追踪失败：{e}"))?
                .lines()
                .map(|line| serde_json::from_str(line).expect("独立 NEMU 追踪 JSON 损坏"))
                .collect::<Vec<Value>>()
        } else {
            vec![]
        };
        let id = format!("input-{index:06}");
        let mut result = finish_result(
            sample,
            &generated,
            &cached.platform,
            &built.symbols,
            classified,
            &trace,
            &log,
            &id,
            config.allowed_mismatches.as_deref(),
            config.known_bugs.as_deref(),
            config.known_bug_policy,
        );
        result["id"] = json!(id);
        Ok(result)
    };
    let mut result = match execute() {
        Ok(result) => result,
        Err(reason) => failure_result(sample.sample_id, "worker-error", reason),
    };
    result.as_object_mut().unwrap().extend(evidence);
    io::write_json(&directory.join("result.json"), &result);
    result
}
