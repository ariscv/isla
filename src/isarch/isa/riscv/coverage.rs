//! 按实际页表遍历或指令操作数、结局提取 RISC-V 覆盖桶。
use super::{
    sample::{
        bits, csr_value, decode_trap, effective_data_privilege, instruction_csr, instruction_encoding, is_canonical,
        memory, privilege, pte_address, pte_ppn, read_word, register_index, scalar_access, EncodingError, ScalarAccess,
        CSR_REGISTERS,
    },
    Privilege, RiscvPte, RiscvReplayConfig, ValueCoverage,
};
use isla_lib::executor::samples::Sample;
use std::collections::BTreeSet;

fn ppn_bucket(
    entries: &[WalkedPte],
    root: u64,
    ppn: u64,
    platform: Option<&RiscvReplayConfig>,
) -> (&'static str, usize) {
    let address = ppn << 12;
    let root_table = address == root;
    let page_tables = entries.iter().any(|entry| entry.table == address);
    let buckets: &[(&str, bool)] = if let Some(platform) = platform {
        &[
            ("ge_platform_leaf_ppn", ppn >= 1 << platform.harness.leaf_ppn_bits()),
            ("root_table", root_table),
            ("page_tables", page_tables),
            ("harness", (platform.harness.reserved[0]..platform.harness.reserved[1]).contains(&address)),
            (
                "ram",
                platform.regions.iter().any(|region| {
                    region.is_ram()
                        && region.base <= address
                        && u128::from(address) < u128::from(region.base) + u128::from(region.size)
                }),
            ),
            ("outside_ram", true),
        ]
    } else {
        &[("root_table", root_table), ("page_tables", page_tables), ("zero", ppn == 0), ("other", true)]
    };
    (buckets.iter().find(|(_, matches)| *matches).unwrap().0, buckets.len())
}

fn integer_bucket(value: u64, width: usize) -> &'static str {
    let sign = 1u64 << (width - 1);
    match value {
        0 => "zero",
        1 => "one",
        v if v == u64::MAX >> (64 - width) => "ones",
        v if v == sign => "min",
        v if v == sign - 1 => "max",
        v if v.is_power_of_two() => "pow2",
        v if v & sign != 0 => "negative",
        _ => "positive",
    }
}

#[cfg(test)]
#[test]
fn ecall_decodes_ctl_trap_and_records_semantic_coverage() {
    use serde_json::json;
    for xlen in [32, 64] {
        for (privilege, exception, cause, bucket) in [
            ("User", "E_U_EnvCall", 8, "cause:8"),
            ("Supervisor", "E_S_EnvCall", 9, "cause:9"),
            ("Machine", "E_M_EnvCall", 11, "cause:11"),
        ] {
            let prefix = format!("tuple#%enum zPrivilege_%union zctl_result_%bv{xlen}");
            let sample: Sample = serde_json::from_value(json!({
                "schema_version":1,"sample_id":0,"mode":"merge","path_signature":0,"truncated":false,
                "pre_registers":{"cur_privilege":{"enum":privilege},"$encoding":{"bits":"00000000000000000000000001110011"}},
                "post_registers":{},"isa_state":{},"pre_memory":[],"post_memory":[],"ret_val":"",
                "result":{"ctor":"Trap","value":{"struct":{
                    (format!("{prefix}0")):{"enum":privilege},
                    (format!("{prefix}1")):{"ctor":"CTL_TRAP","value":{"struct":{
                        "excinfo":{"ctor":"None<b>","value":{"unit":true}},
                        "ext":{"ctor":"None<u>","value":{"unit":true}},
                        "trap":{"ctor":exception,"value":{"unit":true}}
                    }}},
                    (format!("{prefix}2")):{"bits":format!("{:0xlen$b}",0x80001000u64)}
                }}}
            })).unwrap();
            assert_eq!(decode_trap(&sample.result, xlen).unwrap(), Some((cause, Some(0))));
            let coverage = extract(&sample, None, xlen);
            assert!(coverage.buckets.contains("outcome:Trap"));
            assert!(coverage.buckets.contains(bucket));
            assert!(coverage.buckets.contains(&format!("privilege:{privilege}")));
        }
    }
}

fn populate_context(sample: &Sample, context: &mut crate::isarch::isa::ContextBucketKey) {
    use isla_lib::executor::samples::Terminal;
    if let Some(privilege) = sample.pre_registers.get("cur_privilege") {
        context.privilege = Some(privilege["enum"].as_str().expect("特权级必须为具体枚举值").to_owned());
    }
    context.outcome = match (&sample.terminal, sample.result["ctor"].as_str()) {
        (Terminal::ExecutionError { .. }, _) => panic!("执行错误不能成为认证样本"),
        (Terminal::SailException { .. }, _) => Some("sail_exception".to_owned()),
        (Terminal::Normal, None) => Some("normal".to_owned()),
        (Terminal::Normal, Some(outcome)) => Some(outcome.to_owned()),
    };
}

fn semantic_coverage(
    sample: &Sample,
    xlen: usize,
    encoding: Option<&[u8]>,
    access: Option<ScalarAccess>,
) -> ValueCoverage {
    use isla_lib::executor::samples::Terminal;
    let mut feature = ValueCoverage::default();
    populate_context(sample, &mut feature.context);
    let mut add = |bucket: String, domain: usize| {
        feature.buckets.insert(bucket);
        feature.potential += domain;
    };
    let pre = &sample.pre_registers;
    if let Some(privilege) = pre.get("cur_privilege") {
        add(format!("privilege:{}", privilege["enum"].as_str().expect("特权级必须为具体枚举值")), 3);
    }
    match (&sample.terminal, sample.result["ctor"].as_str()) {
        (Terminal::ExecutionError { .. }, _) => panic!("执行错误不能成为认证样本"),
        (Terminal::SailException { .. }, _) => add("terminal:sail_exception".into(), 2),
        (Terminal::Normal, None) => add("terminal:normal".into(), 2),
        // 正常返回、等待、四种陷入请求、四种扩展检查失败和 Sail 异常。
        (Terminal::Normal, Some(outcome)) => add(format!("outcome:{outcome}"), 11),
    }
    if let Some((cause, _)) = decode_trap(&sample.result, xlen).expect("认证样本异常码无效") {
        add(format!("cause:{cause}"), 24);
    }
    if let Some((csr, _)) = encoding.and_then(instruction_csr) {
        add(format!("csr:{csr:#05x}"), 4096);
    }
    if let (Some(pc), Some(next), Some(bytes)) = (pre.get("PC"), sample.post_registers.get("nextPC"), encoding) {
        if !sample.checks.nondeterministic_registers.contains("nextPC") {
            let delta = bits(next, xlen).unwrap().wrapping_sub(bits(pc, xlen).unwrap()) & (u64::MAX >> (64 - xlen));
            let direction = match delta {
                0 => "self",
                n if n == bytes.len() as u64 => "sequential",
                n if n >> (xlen - 1) != 0 => "backward",
                _ => "forward",
            };
            add(format!("pc:{direction}"), 4);
        }
    }
    // 从模型实际提供的操作数取值，跳过未写回或无确定值的后态。
    for (phase, registers) in [("pre", pre), ("post", &sample.post_registers)] {
        for (name, value) in registers {
            if phase == "post"
                && (sample.checks.nondeterministic_registers.contains(name)
                    || sample.checks.preserved_registers.contains(name))
            {
                continue;
            }
            let numbered = |prefix| register_index(name, prefix).is_some();
            match name.as_str() {
                "vl" | "vstart" => {
                    add(format!("{phase}.{name}:{}", integer_bucket(csr_value(value).unwrap(), xlen)), 8)
                }
                "vtype" => {
                    let vtype = csr_value(value).unwrap();
                    add(format!("{phase}.sew:{}", 8 << ((vtype >> 3) & 7)), 8);
                    add(format!("{phase}.lmul:{}", vtype & 7), 8);
                }
                "fcsr" => {
                    let fcsr = csr_value(value).unwrap();
                    add(format!("{phase}.frm:{}", (fcsr >> 5) & 7), 8);
                    add(format!("{phase}.fflags:{}", fcsr & 31), 32);
                }
                "frm" | "fflags" => {
                    add(format!("{phase}.{name}:{}", csr_value(value).unwrap()), if name == "frm" { 8 } else { 32 })
                }
                _ if numbered("x") => {
                    add(format!("{phase}.{name}:{}", integer_bucket(bits(value, xlen).unwrap(), xlen)), 8)
                }
                _ if numbered("f") => {
                    let raw = csr_value(value).unwrap();
                    let class = if value["bits"].as_str().unwrap().len() == 32 || raw >> 32 == 0xffff_ffff {
                        f32::from_bits(raw as u32).classify()
                    } else {
                        f64::from_bits(raw).classify()
                    };
                    add(format!("{phase}.{name}:{class:?}").to_ascii_lowercase(), 5);
                }
                _ if numbered("v") || numbered("vr") => {
                    let text = value["bits"].as_str().expect("向量寄存器必须为具体位串");
                    let ones = text.bytes().filter(|b| *b == b'1').count();
                    let density = match ones {
                        0 => "zero",
                        1 => "one_hot",
                        n if n == text.len() => "ones",
                        n if n * 2 < text.len() => "sparse",
                        _ => "dense",
                    };
                    add(format!("{phase}.{name}:{density}"), 5);
                }
                _ if CSR_REGISTERS.iter().any(|(csr, _)| name == csr) => {
                    let raw = csr_value(value).unwrap();
                    add(format!("{phase}.{name}:{}", integer_bucket(raw, xlen)), 8);
                    if name == "mstatus" {
                        add(format!("{phase}.mpp:{}", (raw >> 11) & 3), 4);
                        add(format!("{phase}.mprv:{}", (raw >> 17) & 1), 2);
                    }
                }
                _ => (),
            }
        }
    }
    if let Some(fields) = pre.get("$instruction").and_then(|v| v["value"]["struct"].as_object()) {
        for (name, field) in fields {
            if let Some(text) = field["bits"].as_str().filter(|s| (1..=64).contains(&s.len())) {
                let width = text.len();
                add(
                    format!("operand.{name}:{}", integer_bucket(bits(field, width).unwrap(), width)),
                    1usize << width.min(3),
                );
            }
        }
    }
    if let Some(access) = access {
        let alignment = if access.page_segments(true).nth(1).is_some() {
            "cross_page"
        } else if access.va % access.width == 0 {
            "aligned"
        } else {
            "unaligned"
        };
        add(format!("access:{alignment}"), 3);
        add(format!("address:{}", integer_bucket(access.va, xlen)), 8);
    }
    if !sample.pre_memory.is_empty() {
        feature.potential += 8;
        let mut seen = BTreeSet::new();
        for byte in sample.pre_memory.iter().filter_map(|cell| cell.value) {
            if seen.insert(integer_bucket(byte.into(), 8)) && seen.len() == 8 {
                break;
            }
        }
        feature.buckets.extend(seen.into_iter().map(|bucket| format!("memory:{bucket}")));
    }
    feature
}

pub(super) fn extract(sample: &Sample, platform: Option<&RiscvReplayConfig>, xlen: usize) -> ValueCoverage {
    const FIELDS: [(&str, u32, u32); 13] = [
        ("V", 0, 1),
        ("R", 1, 1),
        ("W", 2, 1),
        ("X", 3, 1),
        ("U", 4, 1),
        ("G", 5, 1),
        ("A", 6, 1),
        ("D", 7, 1),
        ("RSW", 8, 2),
        ("reserved", 54, 5),
        ("RSW_60t59b", 59, 2),
        ("PBMT", 61, 2),
        ("N", 63, 1),
    ];
    let mut feature = ValueCoverage::default();
    let pre = &sample.pre_registers;
    let encoding = pre.get("$encoding").and_then(|_| match instruction_encoding(sample) {
        Ok(bytes) => Some(bytes),
        // 明确允许非法指令编码长度标记不匹配（如全零 32 位编码 0x00000000），其余格式/位宽损坏继续报错。
        Err(EncodingError::LengthTagMismatch) => None,
        Err(err) => panic!("认证样本的 $encoding 格式无效: {err}"),
    });
    let access =
        encoding.as_deref().and_then(|bytes| scalar_access(bytes, pre, xlen).expect("认证样本的标量访存前态不完整"));
    let is_chained = sample.shadow.as_ref().is_some_and(|shadow| shadow.is_chained());
    let entries = if xlen == 64 && (access.is_some() || is_chained) {
        walked_ptes(sample, platform, access).expect("认证样本的页表足迹无效")
    } else {
        Vec::new()
    };
    let Some(first) = entries.first() else {
        return semantic_coverage(sample, xlen, encoding.as_deref(), access);
    };
    populate_context(sample, &mut feature.context);
    let root = first.table;
    let mut potential_levels = BTreeSet::new();
    for &WalkedPte { level, value, ppn, .. } in &entries {
        for (field, shift, width) in FIELDS {
            let bucket = (value >> shift) & ((1 << width) - 1);
            feature.buckets.insert(format!(r#"[{level},"{field}",{bucket}]"#));
        }
        let (bucket, ppn_potential) = ppn_bucket(&entries, root, ppn, platform);
        feature.buckets.insert(format!(r#"[{level},"PPN","{bucket}"]"#));
        if potential_levels.insert(level) {
            feature.potential += FIELDS.iter().map(|&(_, _, width)| 1 << width).sum::<usize>() + ppn_potential;
        }
    }
    feature
}

#[derive(Clone, Copy)]
pub(super) struct WalkedPte {
    pub(super) level: usize,
    table: u64,
    pub(super) address: u64,
    pub(super) value: u64,
    pub(super) page_va: u64,
    ppn: u64,
}

pub(super) fn walked_ptes(
    sample: &Sample,
    platform: Option<&RiscvReplayConfig>,
    access: Option<ScalarAccess>,
) -> Result<Vec<WalkedPte>, String> {
    let pre = &sample.pre_registers;
    let menvcfg = match pre.get("menvcfg") {
        Some(menvcfg) => bits(&menvcfg["struct"]["bits"], 64).expect("menvcfg 必须为具体 64 位值"),
        None => 0,
    };
    let is_chained = sample.shadow.as_ref().is_some_and(|shadow| shadow.is_chained());
    if sample.pre_memory.is_empty() || (!is_chained && access.is_none()) {
        return Ok(Vec::new());
    }
    let Some(satp) = pre.get("satp") else { return Ok(Vec::new()) };
    let satp = bits(satp, 64)?;
    let levels = match satp >> 60 {
        0 => 0,
        8 => 3,
        9 => 4,
        10 => 5,
        // 保留编码不具备可归类的分页层级；样本仍由完整认证档判定，反馈仅不记覆盖桶。
        _ => return Ok(Vec::new()),
    };
    let status = bits(&pre["mstatus"]["struct"]["bits"], 64).unwrap();
    let first_machine = effective_data_privilege(privilege(&pre["cur_privilege"])?, status) == Privilege::Machine;
    let end_priv = if sample.checks.written_registers.contains("cur_privilege") {
        &sample.post_registers["cur_privilege"]
    } else {
        &pre["cur_privilege"]
    };
    let end_status = if sample.checks.written_registers.contains("mstatus") {
        csr_value(&sample.post_registers["mstatus"])?
    } else {
        status
    };
    let machine = first_machine
        && (!is_chained || effective_data_privilege(privilege(end_priv)?, end_status) == Privilege::Machine);
    if levels == 0 || machine {
        return Ok(Vec::new());
    }
    if !is_chained && !is_canonical(access.unwrap().va, 12 + 9 * levels) {
        return Ok(Vec::new());
    }

    let root = (satp & ((1 << 44) - 1)) << 12;
    let memory = memory(&sample.pre_memory).unwrap();
    let regions = pre.get("pma_regions").map(|pma| pma["list"].as_array().expect("PMA 区域必须为列表"));
    let mut entries = Vec::with_capacity(levels * 2);
    let trap = decode_trap(&sample.result, 64)?;
    let cause = trap.map(|(cause, _)| cause);
    let fault_tval = trap.and_then(|(_, tval)| tval);
    if let Some(access) = access.filter(|access| !first_machine && is_canonical(access.va, 12 + 9 * levels)) {
        for (page_va, width) in access.page_segments(true) {
            let stop_after_page = fault_tval.is_some_and(|tval| tval.wrapping_sub(page_va) < width);
            if !is_canonical(page_va, 12 + 9 * levels) {
                if stop_after_page {
                    break;
                }
                continue;
            }
            let mut table = root;
            for level in (0..levels).rev() {
                let address = pte_address(table, page_va, level);
                let no_bytes = || (0..8).all(|offset| !memory.contains_key(&(address + offset)));
                if let Some(regions) = regions {
                    let readable = regions
                        .iter()
                        .find_map(|value| {
                            let region = &value["struct"];
                            let base = bits(&region["base"], 64).unwrap();
                            let end = u128::from(base) + u128::from(bits(&region["size"], 64).unwrap());
                            (base <= address && u128::from(address) + 8 <= end && end <= 1 << 64).then(|| {
                                region["attributes"]["struct"]["readable"]["bool"]
                                    .as_bool()
                                    .expect("PMA readable 必须为布尔值")
                            })
                        })
                        .unwrap_or(false);
                    assert!(readable || no_bytes(), "PMA 拒绝读取的 PTE 地址出现在 pre_memory：{address:#x}");
                }
                let non_ram_device = platform.is_some_and(|p| !p.ram(address));
                let value = match read_word(&memory, address) {
                    Ok(value) => value,
                    // 页表遍历可能在读取本级 PTE 前终止（陷入样本被 PMP/PMA/更早异常拦截），或 PTE 地址落在
                    // 平台非 RAM 设备区（如 CLINT MMIO 0x3800bff8，Sail 走 mmio_read 不写入 pre_memory）。
                    // 仅当 8 字节全部缺失且满足陷入或非 RAM 设备区时正常终止本页遍历；正常退休缺 RAM PTE
                    // 或任意样本仅缺部分字节均按格式损坏报错。
                    Err(_) if no_bytes() && (cause.is_some() || non_ram_device) => break,
                    Err(error) => return Err(format!("无法读取 {level} 级 PTE：{error}")),
                };
                let pte = RiscvPte { bits: value };
                let follow = if let Some(paging) = platform.and_then(|platform| platform.paging.as_ref()) {
                    let (invalid, nonleaf) = paging.pte_kind(&pte, level, menvcfg);
                    !invalid && nonleaf
                } else {
                    // V=1 且 R/W/X=0 表示指向下一级页表。非叶 PTE 的 N 和 PBMT 必须为零。
                    pte.is_valid() && !(pte.has_read() || pte.has_write() || pte.has_execute()) && value >> 61 == 0
                };
                let ppn = pte_ppn(&pte);
                entries.push(WalkedPte { level, table, address, value, ppn, page_va });
                if !follow {
                    break;
                }
                table = ppn << 12;
            }
            if stop_after_page {
                break;
            }
        }
    }

    // 多指令链（chained_suffix）下后续指令可能修改基址寄存器（RAW 依赖）或访问独立虚拟页：
    // 从 satp 根页表沿 pre_memory 中实际出现并可读的非叶 PTE 树遍历补齐全部被访问 PTE。
    if is_chained {
        let mut seen_ptes: BTreeSet<(usize, u64)> = entries.iter().map(|entry| (entry.level, entry.address)).collect();
        let mut visited_tables: BTreeSet<(usize, u64)> = BTreeSet::new();
        let mut queue: std::collections::VecDeque<(usize, u64, u64)> = std::collections::VecDeque::new();
        queue.push_back((levels - 1, root, 0));
        let va_bits = 12 + 9 * levels;
        while let Some((level, table, va_prefix)) = queue.pop_front() {
            if !visited_tables.insert((level, table)) {
                continue;
            }
            let table_end = table.saturating_add(4096);
            let mut slot_addrs: BTreeSet<u64> = BTreeSet::new();
            for (&byte_addr, _) in memory.range(table..table_end) {
                slot_addrs.insert(byte_addr & !7);
            }
            for address in slot_addrs {
                let Ok(value) = read_word(&memory, address) else {
                    continue;
                };
                let index = (address - table) / 8;
                let shift = 12 + 9 * level;
                let raw_va = va_prefix | (index << shift);
                let page_va = (((raw_va << (64 - va_bits)) as i64) >> (64 - va_bits)) as u64;
                let pte = RiscvPte { bits: value };
                let follow = if let Some(paging) = platform.and_then(|platform| platform.paging.as_ref()) {
                    let (invalid, nonleaf) = paging.pte_kind(&pte, level, menvcfg);
                    !invalid && nonleaf
                } else {
                    pte.is_valid() && !(pte.has_read() || pte.has_write() || pte.has_execute()) && value >> 61 == 0
                };
                let ppn = pte_ppn(&pte);
                if seen_ptes.insert((level, address)) {
                    entries.push(WalkedPte { level, table, address, value, ppn, page_va });
                }
                if follow && level > 0 {
                    queue.push_back((level - 1, ppn << 12, raw_va));
                }
            }
        }
    }

    Ok(entries)
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::executor::samples::{ExpectedStateChecks, Sample};
    use serde_json::json;
    use std::collections::BTreeMap;

    #[test]
    fn illegal_zero_encoding_does_not_panic_in_coverage_extract() {
        let mut pre_registers = BTreeMap::new();
        // 32-bit all-zero encoding (low 2 bits 00 != 11), as solved for zILLEGAL
        pre_registers.insert("$encoding".into(), json!({"bits": "0".repeat(32)}));
        pre_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
        let sample = Sample {
            terminal: Default::default(),
            schema_version: 1,
            sample_id: 1,
            mode: "fuzz".into(),
            clause_id: "zILLEGAL".into(),
            path_signature: 1,
            class_id: Some(0),
            truncated: false,
            pre_registers,
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: Vec::new(),
            post_registers: BTreeMap::new(),
            post_memory: Vec::new(),
            result: json!({"ctor": "RETIRE_FAIL"}),
            ret_val: "RETIRE_FAIL".into(),
            isa_state: BTreeMap::new(),
            checks: ExpectedStateChecks::default(),
            shadow: None,
        };
        let cov = extract(&sample, None, 64);
        assert!(cov.potential > 0);
        assert!(!cov.buckets.is_empty());
    }

    fn sv48_load_sample(
        satp_ppn: u64,
        va: u64,
        pre_memory: Vec<isla_lib::executor::samples::MemoryCell>,
        exception_ctor: &str,
    ) -> Sample {
        let mut pre_registers = BTreeMap::new();
        // ld x1, 0(x2): opcode=0x03, rd=1, funct3=3, rs1=2, imm=0 -> 0x00013083
        pre_registers.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x0001_3083u32)}));
        pre_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
        pre_registers.insert("x2".into(), json!({"bits": format!("{:064b}", va)}));
        pre_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
        pre_registers.insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
        let satp = (9u64 << 60) | satp_ppn;
        pre_registers.insert("satp".into(), json!({"bits": format!("{:064b}", satp)}));
        Sample {
            terminal: Default::default(),
            schema_version: 1,
            sample_id: 1,
            mode: "merge".into(),
            clause_id: "zLOAD".into(),
            path_signature: 1,
            class_id: Some(0),
            truncated: false,
            pre_registers,
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory,
            post_registers: BTreeMap::new(),
            post_memory: Vec::new(),
            result: json!({
                "ctor": "Memory_Exception",
                "value": {
                    "struct": {
                        "tuple#%bv64_%union zExceptionType0": {"bits": format!("{:064b}", va)},
                        "tuple#%bv64_%union zExceptionType1": {"ctor": exception_ctor, "value": {"unit": true}},
                    }
                }
            }),
            ret_val: "Memory_Exception".into(),
            isa_state: BTreeMap::new(),
            checks: ExpectedStateChecks::default(),
            shadow: None,
        }
    }

    #[test]
    fn sv48_level3_pte_blocked_by_pmp_or_mmio_terminates_without_panic() {
        use isla_lib::executor::samples::MemoryCell;
        // satp_ppn = 0x3800b, va = 0xffff_ffff_ffff_fff8 -> level 3 PTE 地址为 0x3800bff8。
        // pre_memory 中仅有无关地址 0x8000_2000，确保进入 walked_ptes 且 0x3800bff8 的 8 字节全部缺失。
        let unrelated = vec![MemoryCell { address: 0x8000_2000, bytes: 1, value: Some(0x11) }];
        let va = 0xffff_ffff_ffff_fff8u64;
        for (ctor, expected_cause) in [("E_Load_Access_Fault", "cause:5"), ("E_Load_Page_Fault", "cause:13")] {
            let sample = sv48_load_sample(0x3800b, va, unrelated.clone(), ctor);
            let access = scalar_access(&0x0001_3083u32.to_le_bytes(), &sample.pre_registers, 64).unwrap();
            let walked = walked_ptes(&sample, None, access).unwrap();
            assert_eq!(walked.len(), 0);
            let cov = extract(&sample, None, 64);
            assert!(cov.buckets.contains("outcome:Memory_Exception"));
            assert!(cov.buckets.contains(expected_cause));
            assert!(cov.buckets.contains("privilege:Supervisor"));
        }
    }

    #[test]
    fn sv48_level2_pte_missing_returns_walked_level3_and_partial_bytes_still_error() {
        use isla_lib::executor::samples::MemoryCell;
        let va = 0xffff_ffff_ffff_fff8u64;
        // 3 级 PTE 位于 0x8000_2ff8，指向下一级页表 PPN = 0x3800b（2 级 PTE 地址为 0x3800bff8，缺失）。
        let level3_pte = (0x3800bu64 << 10) | 1u64;
        let mut pre_memory: Vec<MemoryCell> = level3_pte
            .to_le_bytes()
            .into_iter()
            .enumerate()
            .map(|(i, b)| MemoryCell { address: 0x8000_2ff8 + i as u64, bytes: 1, value: Some(b) })
            .collect();
        let sample = sv48_load_sample(0x80002, va, pre_memory.clone(), "E_Load_Page_Fault");
        let access = scalar_access(&0x0001_3083u32.to_le_bytes(), &sample.pre_registers, 64).unwrap();
        let walked = walked_ptes(&sample, None, access).unwrap();
        assert_eq!(walked.len(), 1);
        assert_eq!(walked[0].level, 3);
        assert_eq!(walked[0].address, 0x8000_2ff8);
        assert_eq!(walked[0].value, level3_pte);
        let cov = extract(&sample, None, 64);
        assert!(cov.buckets.contains(r#"[3,"V",1]"#));
        assert!(cov.buckets.contains(r#"[3,"PPN","other"]"#));
        assert!(!cov.buckets.iter().any(|b| b.starts_with("[2,")));
        assert_eq!(cov.context.privilege.as_deref(), Some("Supervisor"));
        assert_eq!(cov.context.outcome.as_deref(), Some("Memory_Exception"));
        assert_eq!(cov.context.entry_mode, None);

        // 若 2 级 PTE 仅有部分字节存在，则属于样本损坏，必须继续返回 Err。
        pre_memory.push(MemoryCell { address: 0x3800_bff8, bytes: 1, value: Some(0x01) });
        let corrupt = sv48_load_sample(0x80002, va, pre_memory, "E_Load_Page_Fault");
        let err = walked_ptes(&corrupt, None, access).err().expect("部分字节缺失的 PTE 必须报错");
        assert!(err.contains("无法读取 2 级 PTE"));
    }

    #[test]
    fn sv48_retired_load_with_level3_pte_in_non_ram_mmio_terminates_without_panic() {
        use isla_lib::executor::samples::MemoryCell;
        let va = 0xffff_ffff_ffff_fff8u64;
        // 模拟 Sail 从 CLINT MMIO 0x3800bff8（非 RAM）读取 3 级叶 PTE 后正常退休，仅数据 RAM 字节在 pre_memory 中。
        let mut sample = sv48_load_sample(
            0x3800b,
            va,
            vec![MemoryCell { address: 0x8000_2000, bytes: 1, value: Some(0x55) }],
            "E_Load_Page_Fault",
        );
        sample.result = json!({"ctor": "Retire_Success", "value": {"unit": true}});
        sample.ret_val = "Retire_Success".into();
        let platform = RiscvReplayConfig {
            xlen: 64,
            harness: super::super::sample::Harness {
                reserved: [0x8000_0000, 0x8010_0000],
                payload_addr: Some(0x8000_1000),
                leaf_ppn_bits: Some(36),
                vlen_bits: None,
                medeleg_mask: None,
                mideleg_mask: None,
                mie_mask: None,
                cbo_flush_initial_memory: false,
            },
            regions: vec![
                super::super::sample::Region {
                    base: 0x3800_0000,
                    size: 0x1_0000,
                    attributes: super::super::pma::PmaAttributes {
                        cacheable: false,
                        coherent: false,
                        executable: false,
                        readable: true,
                        writable: true,
                        read_idempotent: false,
                        write_idempotent: false,
                        misaligned_fault: super::super::pma::PmaMisalignedFault::AccessFault,
                        atomic_support: super::super::pma::PmaAtomicSupport::None,
                        reservability: super::super::pma::PmaReservability::None,
                        supports_cbo_zzero: false,
                        include_in_device_tree: true,
                    },
                    backing: None,
                    forbidden: false,
                },
                super::super::sample::Region {
                    base: 0x8000_0000,
                    size: 0x8000_0000,
                    attributes: super::super::pma::PmaAttributes {
                        cacheable: true,
                        coherent: true,
                        executable: true,
                        readable: true,
                        writable: true,
                        read_idempotent: true,
                        write_idempotent: true,
                        misaligned_fault: super::super::pma::PmaMisalignedFault::NoFault,
                        atomic_support: super::super::pma::PmaAtomicSupport::CasQ,
                        reservability: super::super::pma::PmaReservability::Eventual,
                        supports_cbo_zzero: true,
                        include_in_device_tree: true,
                    },
                    backing: None,
                    forbidden: false,
                },
            ],
            pmp: None,
            paging: None,
            csr_init: Default::default(),
            writable_misa_mask: 0,
            mstatus_clear_mask: 0,
            m_trap_mstatus_set_mask: 0,
            misaligned_access: true,
            menvcfg_reset_zero: false,
            zifencei: true,
            zmmul: true,
        };
        let access = scalar_access(&0x0001_3083u32.to_le_bytes(), &sample.pre_registers, 64).unwrap();
        let walked = walked_ptes(&sample, Some(&platform), access).unwrap();
        assert_eq!(walked.len(), 0);
        let cov = extract(&sample, Some(&platform), 64);
        assert!(cov.buckets.contains("outcome:Retire_Success"));
        assert!(cov.buckets.contains("privilege:Supervisor"));
    }

    #[test]
    fn m_mode_unpaged_load_then_sret_to_u_retired_with_nonzero_satp_does_not_panic() {
        use isla_lib::executor::samples::{MemoryCell, ShadowSpec};
        let data_pa = 0x8000_2000u64;
        let data_cells: Vec<MemoryCell> =
            (0..8).map(|i| MemoryCell { address: data_pa + i, bytes: 1, value: Some(0x42) }).collect();
        let mut pre_registers = BTreeMap::new();
        // 第 0 步：M 态 ld x1, 0(x2)（MPRV=0，物理直访 0x8000_2000，不读取页表）。
        pre_registers.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x0001_3083u32)}));
        pre_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
        pre_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
        pre_registers.insert("x2".into(), json!({"bits": format!("{data_pa:064b}")}));
        pre_registers.insert("cur_privilege".into(), json!({"enum": "Machine"}));
        pre_registers.insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
        pre_registers.insert("satp".into(), json!({"bits": format!("{:064b}", (8u64 << 60) | 0x80003u64)}));

        let mut post_registers = BTreeMap::new();
        post_registers.insert("cur_privilege".into(), json!({"enum": "User"}));
        post_registers.insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0x20u64)}}}));
        post_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1008u64)}));
        post_registers.insert("x1".into(), json!({"bits": format!("{:064b}", 0x4242_4242_4242_4242u64)}));

        let mut checks = ExpectedStateChecks::default();
        checks.written_registers.extend(["cur_privilege".into(), "mstatus".into(), "nextPC".into(), "x1".into()]);

        let sample = Sample {
            terminal: Default::default(),
            schema_version: 1,
            sample_id: 1,
            mode: "fork".into(),
            clause_id: "zLOAD".into(),
            path_signature: 1,
            class_id: Some(0),
            truncated: false,
            pre_registers,
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: data_cells.clone(),
            post_registers,
            post_memory: data_cells,
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: "Retire_Success".into(),
            isa_state: BTreeMap::new(),
            checks,
            shadow: Some(ShadowSpec {
                topology: "chained_suffix".into(),
                // 后继步：sret(SPP=0) -> U 态 addi x1, x1, 1 正常退休，pre_memory 不含第 0 步地址的 PTE。
                chained_suffix: vec![0x1020_0073u32.to_le_bytes().to_vec(), 0x0010_8093u32.to_le_bytes().to_vec()],
                ..Default::default()
            }),
        };

        let access = scalar_access(&0x0001_3083u32.to_le_bytes(), &sample.pre_registers, 64).unwrap();
        let walked = walked_ptes(&sample, None, access).unwrap();
        assert_eq!(walked.len(), 0);
        let cov = extract(&sample, None, 64);
        assert_eq!(cov.context.outcome.as_deref(), Some("Retire_Success"));
        assert_eq!(cov.context.privilege.as_deref(), Some("Machine"));
        assert_eq!(cov.buckets.contains("outcome:Retire_Success"), true);
        assert_eq!(cov.buckets.contains("privilege:Machine"), true);
        assert_eq!(cov.buckets.contains("access:aligned"), true);

        // 链中途在 M 态改写 mstatus.MPRV=1, MPP=1（cur_privilege 仍为 Machine）后执行分页访存时，
        // end_status 必须从 post_registers["mstatus"] 识别末态有效数据特权级并由根页表 BFS 提取 PTE。
        let mut mprv_sample = sample;
        mprv_sample.pre_registers.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x3000_9073u32)}));
        mprv_sample.post_registers.insert("cur_privilege".into(), json!({"enum": "Machine"}));
        mprv_sample
            .post_registers
            .insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0x20800u64)}}}));
        mprv_sample.checks.written_registers.remove("cur_privilege");
        let leaf_pte = (0x80000u64 << 10) | 0xcfu64;
        mprv_sample.pre_memory = leaf_pte
            .to_le_bytes()
            .into_iter()
            .enumerate()
            .map(|(i, b)| MemoryCell { address: 0x8000_3010 + i as u64, bytes: 1, value: Some(b) })
            .collect();
        mprv_sample.post_memory = mprv_sample.pre_memory.clone();
        mprv_sample.shadow = Some(ShadowSpec {
            topology: "chained_suffix".into(),
            chained_suffix: vec![0x0001_3083u32.to_le_bytes().to_vec()],
            ..Default::default()
        });
        let mprv_walked = walked_ptes(&mprv_sample, None, None).unwrap();
        assert_eq!(mprv_walked.len(), 1);
        assert_eq!(mprv_walked[0].level, 2);
        assert_eq!(mprv_walked[0].address, 0x8000_3010);
        assert_eq!(mprv_walked[0].value, leaf_pte);
    }
}
