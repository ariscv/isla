use super::*;
use crate::isarch::isa::riscv::{Access, EntryMode, PagingExtension, PagingIsa, RiscvReplayConfig as Platform};
use crate::isarch::isa::riscv::{Riscv64Isa, RiscvPte};
use isla_lib::executor::samples::MemoryCell;

fn bits(value: u64, width: usize) -> Value {
    json!({"bits":format!("{value:0width$b}")})
}

fn word(address: u64, value: u64) -> impl Iterator<Item = MemoryCell> {
    value.to_le_bytes().into_iter().enumerate().map(move |(offset, byte)| MemoryCell {
        address: address + offset as u64,
        bytes: 1,
        value: Some(byte),
    })
}

fn sample(mode: u64, va: u64, ptes_and_data: &[(u64, u64)], exception: Option<&str>) -> Sample {
    let attributes = json!({"struct":{
        "atomic_support":{"enum":"AMOCASQ"}, "cacheable":{"bool":true},
        "coherent":{"bool":true}, "executable":{"bool":true}, "misaligned_fault":{"enum":"NoFault"},
        "read_idempotent":{"bool":true}, "readable":{"bool":true}, "reservability":{"enum":"RsrvEventual"},
        "supports_cbo_zero":{"bool":true}, "writable":{"bool":true}, "write_idempotent":{"bool":true}
    }});
    let result = match exception {
        Some(cause) => json!({"ctor":"Memory_Exception","value":{"struct":{
            "tuple#%bv64_%union zExceptionType0":bits(va, 64),
            "tuple#%bv64_%union zExceptionType1":{"ctor":cause,"value":{"unit":true}}
        }}}),
        None => json!({"ctor":"Retire_Success","value":{"unit":true}}),
    };
    Sample {
        clause_id: String::new(),
        terminal: Default::default(),
        schema_version: 1,
        sample_id: 0,
        mode: "merge".into(),
        path_signature: 1,
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            (
                "$instruction".into(),
                json!({"ctor":"LOAD","value":{"struct":{
                    "tuple#%bv12_%bv5_%bv5_%bool_%i640":bits(0xff8, 12),
                    "tuple#%bv12_%bv5_%bv5_%bool_%i641":bits(1, 5),
                    "tuple#%bv12_%bv5_%bv5_%bool_%i642":bits(2, 5),
                    "tuple#%bv12_%bv5_%bv5_%bool_%i643":{"bool":false},
                    "tuple#%bv12_%bv5_%bv5_%bool_%i644":{"i64":"8"}
                }}}),
            ),
            ("x1".into(), bits(va.wrapping_add(8), 64)),
            ("satp".into(), bits((mode << 60) | 0x80200, 64)),
            ("cur_privilege".into(), json!({"enum":"User"})),
            ("mstatus".into(), json!({"struct":{"bits":bits(0, 64)}})),
            (
                "pma_regions".into(),
                json!({"list":[{"struct":{
                    "base":bits(0x80000000, 64), "size":bits((1 << 43) - 0x80000000, 64),
                    "attributes":attributes, "include_in_device_tree":{"bool":true}
                }}]}),
            ),
        ]),
        post_registers: BTreeMap::new(),
        checks: Default::default(),
        isa_state: BTreeMap::new(),
        pre_memory: ptes_and_data.iter().flat_map(|&(address, value)| word(address, value)).collect(),
        post_memory: Vec::new(),
        result,
        ret_val: String::new(),
    }
}

fn platform() -> Platform {
    serde_json::from_value(json!({
        "regions":[{"base":0x100000_u64,"size":0x20000_u64,"kind":"ram"}],
        "harness":{"reserved":[0x100000_u64,0x101000_u64],"leaf_ppn_bits":36},
        "isa":{
            "standard_paging":true,"svrsw60t59b":true,"nonleaf_reserved":null,
            "svnapot":null,"svpbmt":null,"svadu":false
        },
        "csr_init":{},"isla":{}
    }))
    .unwrap()
}

#[test]
fn extract_sv39_sv48_with_eleven_pma_attributes() {
    let sv39 = sample(8, 0x80000000, &[(0x80200010, 0x9)], Some("E_Load_Page_Fault"));
    let va = 0xffffff8040000008;
    let sv48 = sample(9, va, &[(0x80200ff8, 0x20080401), (0x80201008, 0x200000d3), (0x80000008, u64::MAX)], None);
    let mut denied = sv48.clone();
    denied.pre_registers.get_mut("pma_regions").unwrap()["list"][0]["struct"]["size"] = bits(0x201000, 64);
    denied.pre_memory.truncate(8);
    denied.result = sample(9, va, &[], Some("E_Load_Access_Fault")).result;
    let mut access_fault = denied.clone();
    access_fault.pre_registers.insert("pma_regions".into(), sv48.pre_registers["pma_regions"].clone());
    let mut access_fault_without_pma = access_fault.clone();
    access_fault_without_pma.pre_registers.remove("pma_regions");
    let sv48_first_level = r#"
        [3,"V",1] [3,"R",0] [3,"W",0] [3,"X",0] [3,"U",0] [3,"G",0] [3,"A",0] [3,"D",0]
        [3,"N",0] [3,"RSW",0] [3,"RSW_60t59b",0] [3,"PBMT",0] [3,"reserved",0]
    "#;
    let stopped = format!(r#"{sv48_first_level} [3,"PPN","other"]"#);
    let expected = [
        (
            66,
            r#"
            [2,"V",1] [2,"R",0] [2,"W",0] [2,"X",1] [2,"U",0] [2,"G",0] [2,"A",0] [2,"D",0]
            [2,"N",0] [2,"RSW",0] [2,"RSW_60t59b",0] [2,"PBMT",0] [2,"reserved",0] [2,"PPN","zero"]
        "#
            .into(),
        ),
        (
            132,
            format!(
                r#"
            {sv48_first_level} [3,"PPN","page_tables"]
            [2,"V",1] [2,"R",1] [2,"W",0] [2,"X",0] [2,"U",1] [2,"G",0] [2,"A",1] [2,"D",1]
            [2,"N",0] [2,"RSW",0] [2,"RSW_60t59b",0] [2,"PBMT",0] [2,"reserved",0] [2,"PPN","other"]
        "#
            ),
        ),
        (66, stopped.clone()),
        (66, stopped.clone()),
        (66, stopped),
    ];
    let identities = ["0", "1", "2", "3", "4"].map(|guards| Feature::example(guards, "").identity);
    for ((sample, identity), (potential, buckets)) in
        [sv39, sv48, denied, access_fault, access_fault_without_pma].into_iter().zip(identities).zip(expected)
    {
        let feature = extract(&sample, &identity, &Riscv64Isa::new());
        assert_eq!(feature.identity, identity);
        assert_eq!(feature.potential, potential);
        assert_eq!(feature.buckets, buckets.split_whitespace().map(str::to_owned).collect());
    }
}

#[test]
#[should_panic(expected = "无法读取 1 级 PTE：缺少已知的内存字节：0x80300000")]
fn extract_rejects_success_without_required_pte_or_platform() {
    let identity = Feature::example("missing-pte", "").identity;
    let mut sample = sample(8, 0x8000_0000, &[(0x8020_0010, (0x8030_0000 >> 2) | 1)], None);
    sample.pre_registers.remove("pma_regions");
    extract(&sample, &identity, &Riscv64Isa::new());
}

#[test]
fn extract_generic_ppn_buckets_and_extended_bits() {
    let identity = Feature::example("0", "").identity;
    for (address, bucket) in [
        (0, "zero"),
        (0x1000, "other"),
        (0x8000_0000, "other"),
        (0x8020_0000, "root_table"),
        (0x0080_0000_0000_0000, "other"),
        (0x00ff_ffff_ffff_f000, "other"),
    ] {
        let value = 0xd980000000000200 | (address >> 2);
        let sample = sample(8, 0x80000000, &[(0x80200010, value)], Some("E_Load_Page_Fault"));
        let feature = extract(&sample, &identity, &Riscv64Isa::new());
        assert_eq!(feature.potential, 66);
        assert_eq!(feature.buckets.len(), 14);
        assert!(feature.buckets.contains(&format!(r#"[2,"PPN","{bucket}"]"#)), "{address:#x}");
        for field in
            [r#"[2,"N",1]"#, r#"[2,"PBMT",2]"#, r#"[2,"RSW_60t59b",3]"#, r#"[2,"reserved",6]"#, r#"[2,"RSW",2]"#]
        {
            assert!(feature.buckets.contains(field), "{field}");
        }
    }
}

#[test]
fn extract_uses_the_sample_menvcfg_when_classifying_pbmt_pte() {
    const PBMTE: u64 = 1 << 62;
    const ISA: PagingIsa = PagingIsa {
        standard_paging: true,
        svrsw60t59b: false,
        nonleaf_reserved: None,
        svnapot: None,
        svpbmt: Some(PagingExtension { platform: true, model: true }),
        svadu: false,
    };
    let identity = Feature::example("pbmte", "").identity;
    let va = 0xffffff8040000008;
    let mut sample =
        sample(9, va, &[(0x80200ff8, 0x20080401), (0x80201008, 0x200000d3 | (1 << 61)), (0x80000008, u64::MAX)], None);
    sample.pre_registers.insert("menvcfg".into(), json!({"struct":{"bits":bits(PBMTE, 64)}}));
    let enabled = extract(&sample, &identity, &Riscv64Isa::new());
    assert_eq!(enabled.potential, 132);
    assert!(enabled.buckets.contains(r#"[2,"PBMT",1]"#));

    sample.pre_registers.remove("menvcfg");
    let disabled = extract(&sample, &identity, &Riscv64Isa::new());
    // 已遇到的叶 PTE 均应计入字段桶；PBMTE 只改变该叶的有效性，不能让缺省 menvcfg 丢掉观察证据。
    assert_eq!(disabled.potential, 132);
    assert!(disabled.buckets.contains(r#"[2,"PBMT",1]"#));
    let leaf = RiscvPte { bits: 0x200000d3 | (1 << 61) };
    assert_eq!(ISA.pte_kind(&leaf, 2, PBMTE), (false, false));
    assert_eq!(ISA.pte_kind(&leaf, 2, 0), (true, false));
}

#[test]
fn extract_accepts_load_width_serialized_as_bitvector() {
    let identity = Feature::example("load-width-bits", "").identity;
    let mut sample = sample(8, 0x8000_0000, &[(0x8020_0010, 0x9)], Some("E_Load_Page_Fault"));
    sample.pre_registers.get_mut("$instruction").unwrap()["value"]["struct"]["tuple#%bv12_%bv5_%bv5_%bool_%i644"] =
        bits(4, 64);

    let feature = extract(&sample, &identity, &Riscv64Isa::new());

    assert_eq!(feature.potential, 66);
    assert!(feature.buckets.contains(r#"[2,"V",1]"#));
}

#[test]
fn extract_skips_reserved_satp_mode() {
    let identity = Feature::example("reserved-satp", "").identity;
    let sample = sample(1, 0x8000_0000, &[(0x8020_0010, 0x9)], Some("E_Load_Page_Fault"));

    let feature = extract(&sample, &identity, &Riscv64Isa::new());

    assert_eq!(feature.potential, 0);
    assert!(feature.buckets.is_empty());
}

fn set_scalar_instruction(sample: &mut Sample, access: Access, width: u64) {
    let (ctor, fields) = match access {
        Access::Load => (
            "LOAD",
            json!({
                "tuple#%bv12_%bv5_%bv5_%bool_%i640":bits(0xff8, 12),
                "tuple#%bv12_%bv5_%bv5_%bool_%i641":bits(1, 5),
                "tuple#%bv12_%bv5_%bv5_%bool_%i642":bits(2, 5),
                "tuple#%bv12_%bv5_%bv5_%bool_%i643":{"bool":false},
                "tuple#%bv12_%bv5_%bv5_%bool_%i644":{"i64":width.to_string()},
            }),
        ),
        Access::Store => (
            "STORE",
            json!({
                "tuple#%bv12_%bv5_%bv5_%i640":bits(0xff8, 12),
                "tuple#%bv12_%bv5_%bv5_%i641":bits(2, 5),
                "tuple#%bv12_%bv5_%bv5_%i642":bits(1, 5),
                "tuple#%bv12_%bv5_%bv5_%i643":{"i64":width.to_string()},
            }),
        ),
        Access::Vector => unreachable!("此夹具仅构造标量访存样本"),
    };
    sample.pre_registers.insert("$instruction".into(), json!({"ctor":ctor,"value":{"struct":fields}}));
}

#[test]
fn extract_keeps_pte_buckets_for_naturally_aligned_lw_and_sw() {
    let identity = Feature::example("natural", "").identity;
    for access in [Access::Load, Access::Store] {
        let mut sample = sample(8, 0x8000_0004, &[(0x8020_0010, 0x9)], Some("E_Load_Page_Fault"));
        set_scalar_instruction(&mut sample, access, 4);
        let feature = extract(&sample, &identity, &Riscv64Isa::new());
        assert_eq!(feature.potential, 66, "{access:?}");
        assert!(feature.buckets.contains(r#"[2,"V",1]"#), "{access:?}");
    }
}

#[test]
fn extract_keeps_pte_buckets_for_unaligned_lw() {
    let identity = Feature::example("unaligned", "").identity;
    let mut sample = sample(8, 0x8000_0006, &[(0x8020_0010, 0x9)], Some("E_Load_Page_Fault"));
    set_scalar_instruction(&mut sample, Access::Load, 4);
    let feature = extract(&sample, &identity, &Riscv64Isa::new());
    assert_eq!(feature.potential, 66);
    assert!(feature.buckets.contains(r#"[2,"V",1]"#));
}

#[test]
fn extract_misaligned_fault_without_root_pte_is_empty() {
    let identity = Feature::example("misaligned", "").identity;
    for (access, exception) in [(Access::Load, "E_Load_Addr_Align"), (Access::Store, "E_SAMO_Addr_Align")] {
        let mut sample = sample(8, 0x8000_0000, &[], Some(exception));
        set_scalar_instruction(&mut sample, access, 4);
        let feature = extract(&sample, &identity, &Riscv64Isa::new());
        assert_eq!(feature.potential, 0, "{access:?}");
        assert!(feature.buckets.is_empty(), "{access:?}");
    }
}

#[test]
fn extract_uses_platform_isa_ram_and_reserved_window() {
    let identity = Feature::example("platform", "").identity;
    let platform = platform();
    let mut sample = sample(
        8,
        0x8000_0000,
        &[(0x0010_2010, (0x0010_3000 >> 2) | 1 | (1 << 59)), (0x0010_3000, (0x0010_0000 >> 2) | 0x9)],
        Some("E_Load_Page_Fault"),
    );
    sample.pre_registers.insert("satp".into(), bits((8 << 60) | 0x102, 64));
    sample.pre_registers.remove("pma_regions");

    let reserved = extract(&sample, &identity, &Riscv64Isa::with_replay(platform.clone(), EntryMode::Mprv));
    assert_eq!(reserved.potential, 136);
    assert!(reserved.buckets.contains(r#"[1,"PPN","harness"]"#));

    sample.pre_memory.truncate(8);
    sample.pre_memory.extend(word(0x0010_3000, (0x0010_4000 >> 2) | 0x9));
    let ram = extract(&sample, &identity, &Riscv64Isa::with_replay(platform.clone(), EntryMode::Mprv));
    assert_eq!(ram.potential, 136);
    assert!(ram.buckets.contains(r#"[1,"PPN","ram"]"#));
}

#[test]
fn extract_records_tail_page_pte_buckets_for_cross_page_access() {
    let identity = Feature::example("tail", "").identity;
    let mut sample = sample(
        8,
        0x8000_0fff,
        &[
            (0x8020_0010, (0x8030_0000 >> 2) | 1),
            (0x8030_0000, (0x8040_0000 >> 2) | 1),
            (0x8040_0000, 0x9),
            (0x8040_0008, 0xb),
        ],
        Some("E_Load_Page_Fault"),
    );
    set_scalar_instruction(&mut sample, Access::Load, 4);
    sample.result["value"]["struct"]["tuple#%bv64_%union zExceptionType0"] = bits(0x8000_1000, 64);

    let feature = extract(&sample, &identity, &Riscv64Isa::new());

    assert_eq!(feature.potential, 198);
    assert!(feature.buckets.contains(r#"[0,"R",0]"#));
    assert!(feature.buckets.contains(r#"[0,"R",1]"#));
}

#[test]
fn extract_stops_before_tail_page_when_first_page_faults() {
    let identity = Feature::example("first-fault", "").identity;
    let mut sample = sample(
        8,
        0x8000_0fff,
        &[
            (0x8020_0010, (0x8030_0000 >> 2) | 1),
            (0x8030_0000, (0x8040_0000 >> 2) | 1),
            (0x8040_0000, 0),
            (0x8040_0008, 0xb),
        ],
        Some("E_Load_Page_Fault"),
    );
    set_scalar_instruction(&mut sample, Access::Load, 4);

    let feature = extract(&sample, &identity, &Riscv64Isa::new());

    assert_eq!(feature.potential, 198);
    assert!(feature.buckets.contains(r#"[0,"R",0]"#));
    assert!(!feature.buckets.contains(r#"[0,"R",1]"#));
}

#[test]
fn extract_wraps_tail_page_after_highest_virtual_address() {
    let identity = Feature::example("highest-page", "").identity;
    let mut sample = sample(10, u64::MAX, &[(0x8020_0ff8, 0x9), (0x8020_0000, 0xb)], Some("E_Load_Page_Fault"));
    set_scalar_instruction(&mut sample, Access::Load, 4);
    sample.result["value"]["struct"]["tuple#%bv64_%union zExceptionType0"] = bits(0, 64);

    let feature = extract(&sample, &identity, &Riscv64Isa::new());

    assert_eq!(feature.potential, 66);
    assert!(feature.buckets.contains(r#"[4,"R",0]"#));
    assert!(feature.buckets.contains(r#"[4,"R",1]"#));
}

#[test]
fn unified_selection_counts_only_new_coverage() {
    let mut off = FeedbackState::new(&FeedbackSelection::None);
    let feature = Feature::example("0", "bucket");
    let hits = BTreeMap::from([("point".into(), 5)]);
    let perf = BTreeMap::from([("cycles".into(), 3)]);
    assert!(off.model.is_none() && off.verilator.is_none() && off.dut_perf.is_none());
    assert_eq!(off.record(Some(&feature), Some(&hits), Some(&perf)), 0);
    let mut state = FeedbackState::new(&"model_semantic,verilator_cov".parse().unwrap());
    assert!(state.model.is_some() && state.verilator.is_some() && state.dut_perf.is_none());
    assert_eq!(state.record(None, Some(&hits), None), 1);
    assert_eq!(state.record(None, Some(&BTreeMap::from([("point".into(), 1)])), None), 0);
    assert_eq!(state.verilator.unwrap().hits["point"], 6);
    let mut metrics = PerfMetrics::default();
    assert_eq!(metrics.record(&perf), 0);
    assert_eq!(metrics.snapshot()["counters"]["cycles"], 3);
}
