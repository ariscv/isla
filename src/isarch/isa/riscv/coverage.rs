//! 按实际页表遍历提取 RISC-V 覆盖桶。
use super::{
    sample::{
        bits, decode_trap, instruction_encoding, is_canonical, memory, pte_address, pte_ppn, read_word, scalar_access,
        ScalarAccess,
    },
    RiscvPte, RiscvReplayConfig, ValueCoverage,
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
    let Ok(bytes) = instruction_encoding(sample) else { return feature };
    let access = scalar_access(&bytes, &sample.pre_registers).expect("认证样本的标量访存前态不完整");
    let entries = walked_ptes(sample, platform, access).expect("认证样本的页表足迹无效");
    let Some(first) = entries.first() else { return feature };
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
    value: u64,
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
    let Some(access) = access.filter(|_| !sample.pre_memory.is_empty()) else { return Ok(Vec::new()) };
    let va = access.va;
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
        return Ok(Vec::new());
    }

    let root = (satp & ((1 << 44) - 1)) << 12;
    let memory = memory(&sample.pre_memory).unwrap();
    let regions = pre.get("pma_regions").map(|pma| pma["list"].as_array().expect("PMA 区域必须为列表"));
    let access_fault = if access.store { 7 } else { 5 };
    let mut entries = Vec::with_capacity(levels * 2);
    let mut page_vas = vec![va];
    if (va & 0xfff) + access.width > 4096 {
        page_vas.push(va.wrapping_add(4096 - (va & 0xfff)));
    }
    let trap = decode_trap(&sample.result)?;
    let cause = trap.map(|(cause, _)| cause);
    let fault_tval = trap.and_then(|(_, tval)| tval);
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
            let value = match read_word(&memory, address) {
                Ok(value) => value,
                // 访问异常可以在实际读取之前结束遍历，例如 PTE 位于不能用于页表的设备区域。
                Err(_)
                    if no_bytes()
                        && matches!(cause, Some(cause) if cause == access_fault || cause == 4 || cause == 6) =>
                {
                    break
                }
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
            entries.push(WalkedPte { level, table, address, value, ppn });
            if !follow {
                break;
            }
            table = ppn << 12;
        }
        if stop_after_page {
            break;
        }
    }

    Ok(entries)
}
