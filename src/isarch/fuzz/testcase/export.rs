//! 将已具体化的 corpus entry 导出为可独立编译的 MPRV 测试用例。
use super::{
    build_command, build_program, generate_with_record, Access, EntryMode, Generated, Platform, StopReason,
    TestcaseOptions, FAILURE_REASONS,
};
use crate::isarch::fuzz::{ablation::input_domain::InputDomain, io, options::TestcaseExportOptions};
use isla_lib::executor::samples::{Sample, Terminal};
use serde::{de::DeserializeOwned, Deserialize};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    fs,
    io::{BufRead, BufReader},
    path::{Path, PathBuf},
    process::Command,
};

// 读取 runtime 中 L1 所需的字段。相对路径沿用 runtime 所在目录。
#[derive(Deserialize)]
struct Runtime {
    platform: PathBuf,
    compiler: Option<PathBuf>,
    input_domain: Option<InputDomain>,
}

fn read_json<T: DeserializeOwned>(path: &Path) -> Result<T, String> {
    fs::File::open(path)
        .map_err(|e| format!("读取 {} 失败：{e}", path.display()))
        .and_then(|file| serde_json::from_reader(file).map_err(|e| format!("解析 {} 失败：{e}", path.display())))
}

fn construct(sample: &Sample, platform: &Platform, domain: &InputDomain) -> Result<Generated, Value> {
    if !matches!(sample.terminal, Terminal::Normal) {
        return Err(json!({"code":"unsupported_terminal","detail":"要求正常完成的模型样本"}));
    }
    let generated = generate_with_record(sample, platform, EntryMode::Mprv)
        .map_err(|error| json!({"code":"construction","detail":error.detail,"construction":error.construction}))?;
    let instruction = &generated.instruction;
    let privilege = sample.pre_registers["cur_privilege"]["enum"].as_str().expect("构造已检查特权级");
    if generated.virtual_address % instruction.width != 0
        || (!domain.privileges.is_empty() && !domain.privileges.iter().any(|p| p == privilege))
        || (!domain.instruction_widths.is_empty() && !domain.instruction_widths.contains(&instruction.width))
    {
        return Err(json!({"code":"access_outside_domain","detail":"访存对齐、宽度或特权级不满足输入域"}));
    }
    if instruction.register != 0
        && (instruction.access == Access::Store || generated.expected.cause != 0)
        && !generated.registers.contains_key(&format!("x{}", instruction.register))
    {
        return Err(json!({"code":"missing_register","detail":"样本缺少 STORE 源寄存器或异常 LOAD 目的寄存器的前态"}));
    }
    for slot in &generated.construction.walk {
        let Some(value) = slot.pte_value else {
            return Err(json!({
                "code":"unavailable_pte","address":slot.slot_pa,"construction":generated.construction
            }));
        };
        let index = generated
            .writes
            .binary_search_by_key(&slot.slot_pa, |word| word.address)
            .expect("原 PTE 必须存在于初始化写入清单");
        assert_eq!(generated.writes[index].value, value, "初始化写入必须保留原 PTE");
    }
    for word in &generated.writes {
        assert_eq!(word.address % 8, 0, "初始化写入必须按整字对齐");
        let end = word.address.checked_add(8).expect("DRAM 整字末地址溢出");
        let allowed = domain.allowed_ranges.is_empty()
            || domain.allowed_ranges.iter().any(|[low, high]| *low <= word.address && end <= *high);
        let reserved = std::iter::once(&platform.harness.reserved)
            .chain(&domain.reserved_ranges)
            .any(|[low, high]| word.address < *high && *low < end);
        if reserved || !allowed {
            return Err(json!({
                "code":"word_outside_domain","address":word.address,"end":end,
                "detail":if reserved {"整字与保留区相交"} else {"整字超出允许区间"},
                "construction":generated.construction
            }));
        }
    }
    if generated.expected.cause == 0
        && (!matches!(generated.construction.stop, StopReason::Leaf { .. })
            || generated.construction.data.as_ref().is_some_and(|data| data.expected_bytes_match == Some(false)))
    {
        return Err(json!({
            "code":"inconsistent_success","detail":"页表停止原因或数据字节与成功访存预期矛盾",
            "construction":generated.construction
        }));
    }
    Ok(generated)
}

pub(in crate::isarch::fuzz) fn emit(options: &TestcaseExportOptions) -> Result<i32, String> {
    let runtime_path = fs::canonicalize(&options.runtime)
        .map_err(|e| format!("定位运行配置 {} 失败：{e}", options.runtime.display()))?;
    let runtime: Runtime = read_json(&runtime_path)?;
    let base = runtime_path.parent().expect("运行配置必须有所在目录");
    let platform_path = fs::canonicalize(base.join(runtime.platform)).map_err(|e| format!("定位平台文件失败：{e}"))?;
    let platform: Platform = read_json(&platform_path)?;
    let domain = runtime.input_domain.unwrap_or_default();
    if domain.allowed_ranges.iter().chain(&domain.reserved_ranges).any(|[low, high]| low >= high) {
        return Err("输入域半开区间要求起点小于终点".into());
    }
    if domain.slot_width.is_some_and(|width| width != 8) || (domain.check_whole_slot && domain.slot_width.is_none()) {
        return Err("测试用例使用 8 字节槽，启用 check_whole_slot 时须声明 slot_width=8".into());
    }
    let mut testcase_options = TestcaseOptions::default();
    if let Some(compiler) = runtime.compiler {
        testcase_options.compiler = base.join(compiler);
    }
    let relative_paths = Path::new("");
    let command = build_command(&testcase_options, relative_paths)?;
    let corpus_path =
        fs::canonicalize(&options.corpus).map_err(|e| format!("定位 corpus {} 失败：{e}", options.corpus.display()))?;
    let corpus =
        fs::File::open(&corpus_path).map_err(|e| format!("读取 corpus {} 失败：{e}", corpus_path.display()))?;
    fs::create_dir(&options.output).map_err(|e| format!("创建新输出目录 {} 失败：{e}", options.output.display()))?;
    let output = fs::canonicalize(&options.output).map_err(|e| e.to_string())?;
    let source = json!({
        "corpus":corpus_path,"runtime":runtime_path,"platform":platform_path,
        "isarch_version":env!("CARGO_PKG_VERSION")
    });
    // 仅在得到可构造样本后启动编译器，整批共用同一版本记录。
    let mut compiler_version = None;
    let mut cases = Vec::new();
    let mut rejected = Vec::new();
    let mut generated_count = 0;
    let mut compiled = 0;
    for (index, row) in BufReader::new(corpus).split(b'\n').enumerate() {
        let line = index + 1;
        let bytes = row.map_err(|e| format!("读取 corpus 第 {line} 行失败：{e}"))?;
        let parsed = serde_json::from_slice::<Value>(&bytes);
        let input = parsed.as_ref().ok().map(|value| value.get("sample").unwrap_or(value));
        let id = input.and_then(|value| value["sample_id"].as_u64());
        let case_name = format!("case-{line:06}-{}", id.map_or_else(|| "invalid".into(), |id| id.to_string()));
        let directory = output.join(&case_name);
        fs::create_dir(&directory).map_err(|e| format!("创建 {case_name} 失败：{e}"))?;

        let sample = parsed
            .and_then(|mut value| {
                let payload = value.get_mut("sample").map(Value::take).unwrap_or(value);
                serde_json::from_value::<Sample>(payload)
            })
            .map_err(|e| json!({"code":"invalid_sample","detail":e.to_string()}));
        let generation =
            sample.and_then(|sample| construct(&sample, &platform, &domain).map(|generated| (sample, generated)));
        let status = match generation {
            Err(mut record) => {
                record["line"] = json!(line);
                record["case"] = json!(case_name);
                record["sample_id"] = json!(id);
                io::write_json(&directory.join("reject.json"), &record);
                rejected.push(record);
                "rejected"
            }
            Ok((sample, generated)) => {
                generated_count += 1;
                let version = compiler_version.get_or_insert_with(|| {
                    Command::new(&command[0])
                        .arg("--version")
                        .env("LC_ALL", "C")
                        .output()
                        .ok()
                        .filter(|version| version.status.success())
                        .and_then(|version| String::from_utf8_lossy(&version.stdout).lines().next().map(str::to_owned))
                });
                let (symbols, error, elf) = match build_program(&generated, command.clone(), &directory, relative_paths)
                {
                    Ok(built) => {
                        compiled += 1;
                        (built.symbols, None, Some("program.elf"))
                    }
                    Err(error) => {
                        match fs::remove_file(directory.join("program.elf")) {
                            Ok(()) => (),
                            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                            Err(e) => panic!("移除未通过 L1 检查的 ELF 失败：{e}"),
                        }
                        (BTreeMap::new(), Some(error), None)
                    }
                };
                let symbol = |name: &str| json!({"symbol":name,"address":symbols.get(name)});
                let failures = FAILURE_REASONS
                    .iter()
                    .map(|reason| (*reason, symbol(&format!("fail_{reason}_trap"))))
                    .collect::<BTreeMap<_, _>>();
                let physical_address = generated
                    .construction
                    .data
                    .as_ref()
                    .filter(|data| data.expected_bytes_match == Some(true))
                    .map(|data| data.leaf_pa);
                io::write_json(
                    &directory.join("metadata.json"),
                    &json!({
                        "schema_version":1,"case":case_name,"line":line,"source":source,
                        "sample_id":sample.sample_id,"sample_schema_version":sample.schema_version,
                        "path_signature":sample.path_signature,"class_id":sample.class_id,
                        "entry_mode":"mprv","satp":generated.satp,"harness_mstatus":generated.status,
                        "sample_mstatus":sample.pre_registers["mstatus"]["struct"]["bits"]["bits"],
                        "entry":symbol("_start"),"payload":symbol("payload_ins"),
                        "exit":{"good":symbol("good_trap_ins"),"failures":failures},
                        "instruction":generated.instruction,"expected":generated.expected,
                        "expected_virtual_address":generated.virtual_address,"expected_physical_address":physical_address,
                        "writes":generated.writes,"pte_addresses":generated.pte_addresses,"construction":generated.construction,
                        "build":{"command":command,"cwd":".","compiler_version":version,"elf":elf,"error":error}
                    }),
                );
                if error.is_none() {
                    "compiled"
                } else {
                    "build_failed"
                }
            }
        };
        let mut files = fs::read_dir(&directory)
            .and_then(|entries| {
                entries
                    .map(|entry| entry.map(|entry| entry.file_name().into_string().expect("产物名必须为 UTF-8")))
                    .collect::<Result<Vec<_>, _>>()
            })
            .map_err(|e| format!("列出 {case_name} 产物失败：{e}"))?;
        files.sort();
        cases.push(json!({"case":case_name,"line":line,"sample_id":id,"status":status,"files":files}));
    }
    io::write_lines(&output.join("rejected.jsonl"), &rejected);
    let build_failed = generated_count - compiled;
    io::write_json(
        &output.join("summary.json"),
        &json!({
            "schema_version":1,"source":source,"total":cases.len(),"generated":generated_count,
            "compiled":compiled,"build_failed":build_failed,"rejected":rejected.len(),"cases":cases,
            "is_model_certification":false
        }),
    );
    eprintln!(
        "导出 {} 条，生成 {generated_count} 条，编译 {compiled} 条，编译失败 {build_failed} 条，拒绝 {} 条。汇总 {}",
        cases.len(),
        rejected.len(),
        output.join("summary.json").display()
    );
    Ok(i32::from(cases.is_empty() || !rejected.is_empty() || build_failed != 0))
}
