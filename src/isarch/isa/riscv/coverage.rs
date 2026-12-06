//! 按实际页表遍历提取 RISC-V 覆盖桶。
use super::{
    memory_cause,
    sample::{bits, instruction, is_canonical, memory, pte_address, pte_ppn, read_word},
    Access, PagingExtension, PagingIsa, RiscvPte, RiscvReplayConfig, ValueCoverage,
};
use isla_lib::executor::samples::Sample;
use std::collections::BTreeSet;

fn default_isa() -> PagingIsa {
    PagingIsa {
        standard_paging: true,
        svrsw60t59b: false,
        nonleaf_reserved: None,
        svnapot: None,
        svpbmt: Some(PagingExtension { platform: true, model: true }),
        svadu: false,
    }
}

fn ppn_bucket(
    entries: &[(usize, u64, u64, u64)],
    root: u64,
    ppn: u64,
    platform: Option<&RiscvReplayConfig>,
) -> &'static str {
    let address = ppn << 12;
    if let Some(platform) = platform {
        if address >= 1 << (12 + platform.harness.leaf_ppn_bits()) {
            "ge_platform_leaf_ppn"
        } else if address == root {
            "root_table"
        } else if entries.iter().any(|&(_, table, _, _)| table == address) {
            "page_tables"
        } else if (platform.harness.reserved[0]..platform.harness.reserved[1]).contains(&address) {
            "harness"
        } else if platform.regions.iter().any(|region| {
            region.kind == "ram"
                && region.base <= address
                && u128::from(address) < u128::from(region.base) + u128::from(region.size)
        }) {
            "ram"
        } else {
            "outside_ram"
        }
    } else {
        match address {
            a if a >= 1 << 48 => "ge_2p48",
            a if a >= 1 << 43 => "ge_2p43",
            a if a == root => "root_table",
            a if entries.iter().any(|&(_, table, _, _)| table == a) => "page_tables",
            0..0x80000000 => "below_dram",
            0x80000000..0x80100000 => "harness",
            a if a >= (1 << 43) - (1 << 20) => "dram_top",
            a if a < 1 << 32 => "dram_low",
            _ => "dram_middle",
        }
    }
}

pub(super) fn extract(sample: &Sample, platform: Option<&RiscvReplayConfig>) -> ValueCoverage {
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
    let fallback_isa = default_isa();
    let isa = platform.map_or(&fallback_isa, |platform| &platform.isa);
    let pre = &sample.pre_registers;
    let menvcfg = match pre.get("menvcfg") {
        Some(menvcfg) => bits(&menvcfg["struct"]["bits"], 64).expect("menvcfg 必须为具体 64 位值"),
        None => 0,
    };
    let instruction = instruction(sample).unwrap();
    let va = instruction.effective_address(pre).unwrap();
    let satp = bits(&pre["satp"], 64).unwrap();
    let levels = match satp >> 60 {
        0 => 0,
        8 => 3,
        9 => 4,
        10 => 5,
        // 保留编码不具备可归类的分页层级；样本仍由完整认证档判定，反馈仅不记覆盖桶。
        _ => return feature,
    };
    let status = bits(&pre["mstatus"]["struct"]["bits"], 64).unwrap();
    let machine = if status & (1 << 17) != 0 {
        match (status >> 11) & 3 {
            0 | 1 => false,
            3 => true,
            _ => panic!("mstatus.MPP 为保留值"),
        }
    } else {
        match pre["cur_privilege"]["enum"].as_str().unwrap() {
            "User" | "Supervisor" => false,
            "Machine" => true,
            privilege => panic!("不支持的特权级：{privilege}"),
        }
    };
    if levels == 0 || machine || !is_canonical(va, 12 + 9 * levels) {
        return feature;
    }

    let root = (satp & ((1 << 44) - 1)) << 12;
    let memory = memory(&sample.pre_memory).unwrap();
    let regions = pre.get("pma_regions").map(|pma| pma["list"].as_array().expect("PMA 区域必须为列表"));
    let access_fault = match instruction.access {
        Access::Load => 5,
        Access::Store => 7,
        Access::Vector => unreachable!("标量访存覆盖不处理向量指令"),
    };
    let mut entries = Vec::with_capacity(levels * 2);
    let mut page_vas = vec![va];
    if (va & 0xfff) + instruction.width > 4096 {
        page_vas.push(va.wrapping_add(4096 - (va & 0xfff)));
    }
    let fault_tval = memory_cause(&sample.result).filter(|&cause| cause != 0).map(|_| {
        bits(&sample.result["value"]["struct"]["tuple#%bv64_%union zExceptionType0"], 64)
            .expect("访存异常地址必须为具体 64 位值")
    });
    for page_va in page_vas {
        let stop_after_page = fault_tval == Some(page_va);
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
            let readable = regions.map_or_else(
                || !no_bytes(),
                |regions| {
                    regions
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
                        .unwrap_or(false)
                },
            );
            if !readable {
                assert!(no_bytes(), "PMA 拒绝读取的 PTE 地址出现在 pre_memory：{address:#x}");
                break;
            }
            let value = match read_word(&memory, address) {
                Ok(value) => value,
                // 访问异常可以在实际读取之前结束遍历，例如 PTE 位于不能用于页表的设备区域。
                Err(_)
                    if no_bytes()
                        && matches!(memory_cause(&sample.result), Some(cause) if cause == access_fault || cause == 4 || cause == 6) =>
                {
                    break
                }
                Err(error) => panic!("无法读取 {level} 级 PTE：{error}"),
            };
            let pte = RiscvPte { bits: value };
            let (invalid, nonleaf) = isa.pte_kind(&pte, level, menvcfg);
            let ppn = pte_ppn(&pte);
            entries.push((level, table, value, ppn));
            if invalid || !nonleaf {
                break;
            }
            table = ppn << 12;
        }
        if stop_after_page {
            break;
        }
    }

    let ppn_potential = if platform.is_some() { 6 } else { 9 };
    let mut potential_levels = BTreeSet::new();
    for &(level, _, value, ppn) in &entries {
        for (field, shift, width) in FIELDS {
            let bucket = (value >> shift) & ((1 << width) - 1);
            feature.buckets.insert(format!(r#"[{level},"{field}",{bucket}]"#));
        }
        let bucket = ppn_bucket(&entries, root, ppn, platform);
        feature.buckets.insert(format!(r#"[{level},"PPN","{bucket}"]"#));
        if potential_levels.insert(level) {
            feature.potential += FIELDS.iter().map(|&(_, _, width)| 1 << width).sum::<usize>() + ppn_potential;
        }
    }
    feature
}
