//! 验证已导出的测试用例，并用原 ELF 执行硬件观察。
use super::{
    artifact_integrity, check_program_layout, generate, parse_symbols, read_json, Built, EntryMode, Generated, Platform,
};
use crate::isarch::fuzz::{
    ablation::{emu, observe, Runtime, STOP},
    io,
    options::TestcaseRunOptions,
};
use isla_lib::executor::samples::{Sample, Terminal};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path},
    sync::atomic::Ordering,
};

#[derive(Deserialize)]
struct Manifest {
    cases: Vec<Case>,
}

#[derive(Deserialize)]
struct Case {
    case: String,
    sample_id: Option<u64>,
}

pub(super) fn load_case(
    directory: &Path,
    platform: &Platform,
    platform_path: &Path,
    sample_id: Option<u64>,
) -> Result<(Sample, Generated, Built), String> {
    let metadata: Value = read_json(&directory.join("metadata.json"))?;
    let sample: Sample = read_json(&directory.join("sample.json"))?;
    let digests = artifact_integrity(directory, platform_path)?;
    if metadata["sample"] != "sample.json"
        || metadata["entry_mode"] != "mprv"
        || sample_id != Some(sample.sample_id)
        || metadata["sample_id"] != sample.sample_id
        || !matches!(sample.terminal, Terminal::Normal)
    {
        return Err("sample.json、导出清单及元数据的样本标识或执行模式不一致".into());
    }
    for (name, digest) in digests {
        if metadata["integrity"][name] != digest {
            return Err(if name == "platform" {
                "运行配置的平台与导出记录不一致".into()
            } else {
                format!("{name} 与导出记录不一致")
            });
        }
    }
    let generated = generate(&sample, platform, EntryMode::Mprv)
        .map_err(|error| format!("依据 sample.json 重建生成记录失败：{error}"))?;
    let read = |name: &str| fs::read_to_string(directory.join(name)).map_err(|e| format!("读取 {name} 失败：{e}"));
    for (name, expected) in [("program.S", &generated.assembly), ("xiangshan.ld", &generated.linker)] {
        if read(name)? != *expected {
            return Err(format!("{name} 与 sample.json 重新生成的内容不一致"));
        }
    }
    let symbols = parse_symbols(&read("symbols.txt")?)?;
    for name in ["_start", "payload_ins"] {
        if !symbols.contains_key(name) {
            return Err(format!("symbols.txt 缺少符号 {name}"));
        }
    }
    check_program_layout(&read("objdump.txt")?, &symbols)?;
    Ok((sample, generated, Built { elf: directory.join("program.elf"), symbols, build_command: Vec::new() }))
}

fn execute_case(
    case: &Case,
    source: &Path,
    directory: &Path,
    prepared: &Result<(Sample, Generated, Built), String>,
    runtime: &Runtime,
    platform: &Result<Platform, String>,
    baseline: bool,
) -> Value {
    let mut result = match prepared {
        Ok((sample, generated, built)) => {
            let platform = platform.as_ref().expect("通过核对的测试用例需要平台");
            emu::probe(runtime, sample, platform, generated, built, directory, baseline, &[]).0
        }
        Err(error) => {
            fs::create_dir_all(directory).unwrap();
            json!({
                "error":error,"bucket":"invalid-testcase","command":null,"exit_code":null,"timed_out":false,
                "good_exit":false,"agree":false,"infrastructure":true,"elapsed_seconds":0.0,"logs":null
            })
        }
    };
    let outcome = if result["direct_difftest"] == true {
        if result["good_exit"] == true && result["agree"] == true {
            "agreement"
        } else if result["timed_out"] == false && result["exit_code"].is_i64() {
            "mismatch"
        } else {
            "infrastructure_failure"
        }
    } else if result["timed_out"] == true
        || result["exit_code"].as_i64().is_none_or(|code| code < 0)
        || !observe::complete_probe(&result)
    {
        result["agree"] = json!(false);
        result["infrastructure"] = json!(true);
        "infrastructure_failure"
    } else if result["agree"] == true {
        "agreement"
    } else {
        "mismatch"
    };
    result["case"] = json!(case.case);
    result["sample_id"] = json!(case.sample_id);
    result["elf"] = json!(source.join("program.elf"));
    result["difftest"] = json!(outcome);
    io::write_json(&directory.join("result.json"), &result);
    result
}

pub(in crate::isarch::fuzz) fn execute(options: &TestcaseRunOptions) -> Result<i32, String> {
    let runtime = Runtime::try_read(&options.runtime)?;
    if options.baseline && runtime.unpatched.is_none() {
        return Err("--fuzz-testcase-baseline 需要运行配置中的 unpatched".into());
    }
    if runtime.timeout_seconds == 0 {
        return Err("运行配置的 timeout_seconds 必须大于零".into());
    }
    let platform = read_json(&runtime.platform);
    let cases =
        fs::canonicalize(&options.cases).map_err(|e| format!("定位导出目录 {} 失败：{e}", options.cases.display()))?;
    let manifest: Manifest = read_json(&cases.join("summary.json"))?;
    let mut names = BTreeSet::new();
    for case in &manifest.cases {
        let mut components = Path::new(&case.case).components();
        if !case.case.starts_with("case-")
            || components.next() != Some(Component::Normal(case.case.as_ref()))
            || components.next().is_some()
            || !names.insert(&case.case)
        {
            return Err(format!("导出清单中的测试用例目录无效或重复：{}", case.case));
        }
    }
    fs::create_dir(&options.output).map_err(|e| format!("创建新输出目录 {} 失败：{e}", options.output.display()))?;
    let output = fs::canonicalize(&options.output).map_err(|e| e.to_string())?;
    let mut rows = Vec::new();
    let mut fixed_counts = BTreeMap::<String, usize>::new();
    let mut baseline_counts = BTreeMap::<String, usize>::new();
    let mut success = !manifest.cases.is_empty();
    for case in &manifest.cases {
        let source = cases.join(&case.case);
        let directory = output.join(&case.case);
        let prepared = if STOP.load(Ordering::SeqCst) {
            Err("运行已中断".into())
        } else {
            platform
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|platform| load_case(&source, platform, &runtime.platform, case.sample_id))
        };
        let fixed = execute_case(case, &source, &directory.join("fixed"), &prepared, &runtime, &platform, false);
        let outcome = fixed["difftest"].as_str().expect("用例必须有运行结果");
        *fixed_counts.entry(outcome.into()).or_default() += 1;
        success &= outcome == "agreement";
        let baseline = options.baseline.then(|| {
            let result =
                execute_case(case, &source, &directory.join("unpatched"), &prepared, &runtime, &platform, true);
            let outcome = result["difftest"].as_str().expect("对照必须有运行结果");
            *baseline_counts.entry(outcome.into()).or_default() += 1;
            success &= outcome == "agreement";
            result
        });
        rows.push(json!({"case":case.case,"sample_id":case.sample_id,"fixed":fixed,"baseline":baseline}));
    }
    io::write_lines(&output.join("run-results.jsonl"), &rows);
    io::write_json(
        &output.join("run-summary.json"),
        &json!({
            "schema_version":1,"source":cases,"runtime":options.runtime,"total":rows.len(),"baseline":options.baseline,
            "fixed_counts":fixed_counts,"baseline_counts":baseline_counts,"cases":rows
        }),
    );
    eprintln!("运行 {} 个测试用例，汇总 {}", rows.len(), output.join("run-summary.json").display());
    Ok(i32::from(!success))
}
