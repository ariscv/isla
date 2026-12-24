use super::*;
use crate::isarch::isa::riscv::{PagingExtension, PagingIsa, Riscv64Isa, RiscvPte, RiscvReplayConfig as Platform};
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

pub(in crate::isarch::fuzz) fn sample(
    mode: u64,
    va: u64,
    ptes_and_data: &[(u64, u64)],
    exception: Option<&str>,
) -> Sample {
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
            ("$encoding".into(), bits(0xff80b103, 32)),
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
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: ptes_and_data.iter().flat_map(|&(address, value)| word(address, value)).collect(),
        post_memory: Vec::new(),
        result,
        ret_val: String::new(),
        shadow: None,
    }
}

fn platform() -> Platform {
    let architecture: toml::Value = toml::from_str(
        r#"
[const_primops]
sys_pmp_count = 0
sys_pmp_grain = 0
plat_enable_misaligned_access = true

[[pma_regions]]
name = "ram"
base = "0x100000"
size = "0x20000"
attr = "ram"
"#,
    )
    .unwrap();
    let harness = toml::from_str(
        r#"
reserved = ["0x100000", "0x101000"]
leaf_ppn_bits = 36
[paging]
standard_paging = true
svrsw60t59b = true
"#,
    )
    .unwrap();
    Riscv64Isa::replay_config(&architecture, &harness).unwrap()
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
        asid_bits: 0,
        sv48: true,
        standard_paging: true,
        svrsw60t59b: PagingExtension { platform: false, model: false },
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
fn extract_reserved_satp_records_only_non_paging_semantics() {
    let identity = Feature::example("reserved-satp", "").identity;
    let sample = sample(1, 0x8000_0000, &[(0x8020_0010, 0x9)], Some("E_Load_Page_Fault"));

    let feature = extract(&sample, &identity, &Riscv64Isa::new());

    assert!(feature.buckets.contains("cause:13"));
    assert!(feature.buckets.contains("access:aligned"));
}

fn set_scalar_instruction(sample: &mut Sample, store: bool) {
    // sw x2, -8(x1) 或 lw x2, -8(x1)。
    let encoding = if store { 0xfe20ac23 } else { 0xff80a103 };
    sample.pre_registers.insert("$encoding".into(), bits(encoding, 32));
}

#[test]
fn extract_keeps_pte_buckets_for_naturally_aligned_lw_and_sw() {
    let identity = Feature::example("natural", "").identity;
    for access in [false, true] {
        let mut sample = sample(8, 0x8000_0004, &[(0x8020_0010, 0x9)], Some("E_Load_Page_Fault"));
        set_scalar_instruction(&mut sample, access);
        let feature = extract(&sample, &identity, &Riscv64Isa::new());
        assert_eq!(feature.potential, 66, "{access:?}");
        assert!(feature.buckets.contains(r#"[2,"V",1]"#), "{access:?}");
    }
}

#[test]
fn extract_keeps_pte_buckets_for_unaligned_lw() {
    let identity = Feature::example("unaligned", "").identity;
    let mut sample = sample(8, 0x8000_0006, &[(0x8020_0010, 0x9)], Some("E_Load_Page_Fault"));
    set_scalar_instruction(&mut sample, false);
    let feature = extract(&sample, &identity, &Riscv64Isa::new());
    assert_eq!(feature.potential, 66);
    assert!(feature.buckets.contains(r#"[2,"V",1]"#));
}

#[test]
fn extract_misaligned_fault_without_root_pte_records_cause() {
    let identity = Feature::example("misaligned", "").identity;
    for (access, exception) in [(false, "E_Load_Addr_Align"), (true, "E_SAMO_Addr_Align")] {
        let mut sample = sample(8, 0x8000_0000, &[], Some(exception));
        set_scalar_instruction(&mut sample, access);
        let feature = extract(&sample, &identity, &Riscv64Isa::new());
        assert!(feature.buckets.contains(if access { "cause:6" } else { "cause:4" }));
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

    let reserved = extract(&sample, &identity, &Riscv64Isa::with_replay(platform.clone()));
    assert_eq!(reserved.potential, 136);
    assert!(reserved.buckets.contains(r#"[1,"PPN","harness"]"#));

    sample.pre_memory.truncate(8);
    sample.pre_memory.extend(word(0x0010_3000, (0x0010_4000 >> 2) | 0x9));
    let ram = extract(&sample, &identity, &Riscv64Isa::with_replay(platform.clone()));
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
    set_scalar_instruction(&mut sample, false);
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
    set_scalar_instruction(&mut sample, false);

    let feature = extract(&sample, &identity, &Riscv64Isa::new());

    assert_eq!(feature.potential, 198);
    assert!(feature.buckets.contains(r#"[0,"R",0]"#));
    assert!(!feature.buckets.contains(r#"[0,"R",1]"#));
}

#[test]
fn extract_wraps_tail_page_after_highest_virtual_address() {
    let identity = Feature::example("highest-page", "").identity;
    let mut sample = sample(10, u64::MAX, &[(0x8020_0ff8, 0x9), (0x8020_0000, 0xb)], Some("E_Load_Page_Fault"));
    set_scalar_instruction(&mut sample, false);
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

#[test]
fn semantic_integer_boundaries_drive_novelty_and_score() {
    use crate::isarch::isa::riscv::Riscv32Isa;
    let mut input = sample(0, 0, &[], None);
    input.pre_registers = BTreeMap::from([
        ("$encoding".into(), bits(0x00108113, 32)),
        ("x1".into(), bits(0, 32)),
        ("cur_privilege".into(), json!({"enum":"Machine"})),
    ]);
    input.post_registers.insert("x2".into(), bits(1, 32));
    let identity = Feature::example("rv32", "").identity;
    let mut model = ModelCoverage::default();
    let isa = Riscv32Isa::new();
    let initial = extract(&input, &identity, &isa);
    assert_eq!(initial.potential, 30);
    assert_eq!(model.record(&initial), 5); // 4 value buckets + 1 context tuple
    assert_eq!(model.score(&identity, false, false), 4.466666666666667);
    for (value, bucket) in [
        (0xffffffff, "ones"),
        (0x80000000, "min"),
        (0x7fffffff, "max"),
        (8, "pow2"),
        (7, "positive"),
        (0xfffffffd, "negative"),
    ] {
        input.pre_registers.insert("x1".into(), bits(value, 32));
        let feature = extract(&input, &identity, &isa);
        assert!(feature.buckets.contains(&format!("pre.x1:{bucket}")));
        assert_eq!(model.record(&feature), 1);
        assert_eq!(model.record(&feature), 0);
    }
    assert_eq!(model.score(&identity, false, false), 3.6666666666666665);
}

#[test]
fn semantic_float_vector_csr_and_control_flow() {
    let mut input = sample(0, 0, &[], None);
    input.pre_registers = BTreeMap::from([
        ("$encoding".into(), bits(0x300110f3, 32)),
        ("PC".into(), bits(0x1000, 64)),
        ("f1".into(), bits(0x7ff8000000000000, 64)),
        ("f2".into(), bits(0xffff_ffff_7f80_0000, 64)),
        ("fcsr".into(), bits(0x61, 32)),
        ("vtype".into(), bits(0x12, 64)),
        ("vstart".into(), bits(1, 64)),
        ("vl".into(), bits(4, 64)),
    ]);
    input.post_registers.insert("nextPC".into(), bits(0xffc, 64));
    input.post_registers.insert("f3".into(), bits(1, 64));
    let feature = Riscv64Isa::new().extract_coverage(&input);
    for bucket in [
        "csr:0x300",
        "pc:backward",
        "pre.f1:nan",
        "pre.f2:infinite",
        "post.f3:subnormal",
        "pre.frm:3",
        "pre.fflags:1",
        "pre.sew:32",
        "pre.lmul:2",
        "pre.vstart:one",
        "pre.vl:pow2",
    ] {
        assert!(feature.buckets.contains(bucket), "{bucket}");
    }
}

#[test]
fn bare_and_machine_access_without_walk_have_address_feedback() {
    for (mode, privilege) in [(0, "User"), (8, "Machine")] {
        let mut input = sample(mode, 0x80000fff, &[(0x80000fff, 0)], None);
        input.pre_registers.insert("cur_privilege".into(), json!({"enum":privilege}));
        let feature = Riscv64Isa::new().extract_coverage(&input);
        assert!(feature.buckets.contains("access:cross_page"));
        assert!(feature.buckets.contains("address:positive"));
        assert!(feature.buckets.contains("memory:zero"));
    }
}

#[test]
fn uarch_subspace_classifies_verilator_hierarchies_and_perf_keys() {
    let aplic_point =
        "\x01f\x02/rtl/AXI4APLIC.sv\x01l\x02339\x01page\x02v_line/AXI4APLIC\x01h\x02TOP.SimTop.cpu.l_soc.socMisc.aplic";
    assert_eq!(UarchSubspace::classify(aplic_point), UarchSubspace::UncoreIgnored);
    assert_eq!(UarchSubspace::classify("AXI4APLIC"), UarchSubspace::UncoreIgnored);
    assert_eq!(
        UarchSubspace::classify("\x01page\x02v_line/LogPerfEndpoint\x01h\x02TOP.SimTop.logEndpoint"),
        UarchSubspace::UncoreIgnored
    );
    assert_eq!(
        UarchSubspace::classify("TOP.TestHarness.chiptop0.system.tile_prci_domain.prci_ctrl"),
        UarchSubspace::UncoreIgnored
    );
    assert_eq!(
        UarchSubspace::classify(
            "TOP.TestHarness.chiptop0.system.tile_prci_domain.element_reset_domain_boom_tile.core.ptw"
        ),
        UarchSubspace::MmuPtwPmp
    );
    assert_eq!(UarchSubspace::classify("ALUUnit"), UarchSubspace::ExuArithFpVec);
    assert_eq!(UarchSubspace::classify("ctrlBlock.dispatch.LoadVioReplayStall"), UarchSubspace::LsuMemQueue);
    assert_eq!(UarchSubspace::classify("ctrlBlock.dispatch.FlushedInsts"), UarchSubspace::RenameDispatchRob);
    assert_eq!(UarchSubspace::classify("PTW"), UarchSubspace::MmuPtwPmp);
    assert_eq!(
        UarchSubspace::classify("TOP.SimTop.cpu.l_soc.core_with_l2.core.frontend.inner_icache.mainPipe"),
        UarchSubspace::FrontendBp
    );
    assert_eq!(
        UarchSubspace::classify("TOP.SimTop.cpu.l_soc.core_with_l2.core.memBlock.inner.dcache.dcache.missQueue"),
        UarchSubspace::CacheMshr
    );
    assert_eq!(
        UarchSubspace::classify(
            "TOP.SimTop.cpu.l_soc.core_with_l2.core.backend.inner_intExuBlock.exus_7.csr.csrMod.mtvec"
        ),
        UarchSubspace::DecodeCtrlCsr
    );
}

#[test]
fn perf_metrics_vector_filters_noise_and_rewards_hazard_tiers_pairs_and_stall_jumps() {
    let mut state = FeedbackState::with_mode(&"dut_native_perf".parse().unwrap(), FeedbackMode::VectorUarch);

    let noise_only = BTreeMap::from([
        ("SimTop.core.backend.cpu_cycle".into(), 100),
        ("hardware_cycles".into(), 100),
        ("instrCnt".into(), 24),
        ("SimTop.core.ctrlBlock.decode.in_fire_range_0_1".into(), 95),
        ("SimTop.core.ctrlBlock.decode.in_fire_range_sampled".into(), 100),
        ("SimTop.core.ctrlBlock.decode.in_valid_range_mean".into(), 1),
        ("SimTop.core.fpScheduler.issue_hist_futype_fdiv_0_1".into(), 100),
        ("SimTop.socMisc.axi4deint.stall".into(), 50),
    ]);
    // Baseline observation on path ("zDIV", 77) sets min_cycles = 100 without claiming novelty.
    let out0 = state.record_observation(None, Some(("zDIV", 77)), None, Some(&noise_only));
    assert_eq!(out0.admission_novelty, 0);
    assert_eq!(out0.weighted_energy, 0.0);

    // Small cycle jitter (+5 < 8) still yields zero novelty.
    let mut jitter = noise_only.clone();
    jitter.insert("hardware_cycles".into(), 105);
    let out_jitter = state.record_observation(None, Some(("zDIV", 77)), None, Some(&jitter));
    assert_eq!(out_jitter.admission_novelty, 0);

    // Real per-path excess-stall jump (+40 cycles => excess=5 => stall_tier=2) yields novelty on RenameDispatchRob.
    let mut stalled = noise_only.clone();
    stalled.insert("hardware_cycles".into(), 140);
    let out_stall = state.record_observation(None, Some(("zDIV", 77)), None, Some(&stalled));
    assert_eq!(out_stall.admission_novelty, 1);
    assert_eq!(out_stall.strict_subspace_novelty[UarchSubspace::RenameDispatchRob as usize], 1);
    let out_stall_dup = state.record_observation(None, Some(("zDIV", 77)), None, Some(&stalled));
    assert_eq!(out_stall_dup.admission_novelty, 0);

    // Log2 hazard intensity tiers on LoadVioReplayStall: 1 (tier 1), repeat 1 (0), 3 (tier 2), 2 (dup tier 2 -> 0), 8 (tier 4).
    for (val, expected_novel) in [(1, 1), (1, 0), (3, 1), (2, 0), (8, 1)] {
        let perf = BTreeMap::from([("ctrlBlock.dispatch.LoadVioReplayStall".into(), val)]);
        let out = state.record_observation(None, None, None, Some(&perf));
        assert_eq!(out.admission_novelty, expected_novel, "val={val}");
    }

    // Concurrent active hazard pair across distinct subspaces (RenameDispatchRob + MmuPtwPmp, both tier >= 2).
    let pair_perf =
        BTreeMap::from([("core.ctrlBlock.rob.flush_num".into(), 4), ("core.memBlock.ptw.tlb_miss".into(), 6)]);
    let out_pair = state.record_observation(None, None, None, Some(&pair_perf));
    // 1 new hazard tier in rob + 1 new hazard tier in ptw + 2 (1 per dimension) from new concurrent pair = 4.
    assert_eq!(out_pair.admission_novelty, 4);
    let snap = state.snapshot();
    assert_eq!(snap["vector_uarch"]["concurrent_hazard_pairs"], 1);
    assert_eq!(snap["vector_uarch"]["stall_tiers_discovered"], 1);
    assert_eq!(snap["vector_uarch"]["hazard_tiers_discovered"], 5);

    // Repeating the exact same concurrent pair at the same tiers yields 0 novelty.
    let out_pair_dup = state.record_observation(None, None, None, Some(&pair_perf));
    assert_eq!(out_pair_dup.admission_novelty, 0);
}

#[test]
fn vector_anti_masking_weights_rare_subspaces_and_ignores_uncore_admission() {
    let mut state = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::VectorUarch);

    // Uncore-only Verilator points are tracked in hits and uncore_filtered_points, but NEVER admit or add energy.
    let uncore = BTreeMap::from([
        ("\x01page\x02v_line/AXI4APLIC\x01h\x02TOP.SimTop.cpu.l_soc.socMisc.aplic".into(), 5),
        ("\x01page\x02v_line/AXI4UART\x01h\x02TOP.SimTop.cpu.l_simMMIO.uart16550".into(), 2),
        ("TOP.SimTop.timer.tick".into(), 10),
    ]);
    let uncore_out = state.record_observation(None, None, Some(&uncore), None);
    assert_eq!(uncore_out.admission_novelty, 0);
    assert_eq!(uncore_out.weighted_energy, 0.0);
    assert_eq!(state.snapshot()["vector_uarch"]["uncore_filtered_points"], 3);

    // Saturate ExuArithFpVec with 64 distinct ALU points (dim_weight drops to 1 / (1 + sqrt(64)) = 1/9).
    let mut exu_batch = BTreeMap::new();
    for i in 0..64 {
        exu_batch.insert(format!("TOP.SimTop.core.exu.ALUUnit.line_{i}"), 1);
    }
    let batch_out = state.record_observation(None, None, Some(&exu_batch), None);
    assert_eq!(batch_out.admission_novelty, 64);

    // Compare 1 new Exu point vs 1 new MmuPtwPmp point: MmuPtwPmp receives 9x higher weighted energy.
    let next_exu = BTreeMap::from([("TOP.SimTop.core.exu.ALUUnit.line_64".into(), 1)]);
    let exu_out = state.record_observation(None, None, Some(&next_exu), None);
    let first_ptw = BTreeMap::from([("TOP.SimTop.core.memBlock.PTW.walk_state_1".into(), 1)]);
    let ptw_out = state.record_observation(None, None, Some(&first_ptw), None);

    assert_eq!(exu_out.admission_novelty, 1);
    assert_eq!(ptw_out.admission_novelty, 1);
    assert_eq!((exu_out.weighted_energy, ptw_out.weighted_energy), (1.0 / 9.0, 1.0));

    // Default Scalar mode remains 100% backwards-compatible (admits uncore points and returns 0 for perf).
    let mut scalar = FeedbackState::new(&FeedbackSelection::All);
    assert_eq!(scalar.record(None, Some(&uncore), Some(&BTreeMap::from([("core.rob.flush_num".into(), 4)]))), 3);
    assert!(scalar.snapshot().get("vector_uarch").is_none());
}

#[test]
fn fcov_isa_mode_rewards_unseen_combinatorial_signatures_even_when_1d_buckets_saturate() {
    let id = ClassIdentity {
        scenario_config_id: "scen".into(),
        clause_id: "zLOAD".into(),
        path_signature: 42,
        guard_vector: "101".into(),
    };
    let f1 = Feature {
        identity: id.clone(),
        buckets: ["pre.x1:zero".into(), "access:aligned".into()].into_iter().collect(),
        potential: 16,
        context: Default::default(),
    };
    let f2 = Feature {
        identity: id.clone(),
        buckets: ["pre.x1:ones".into(), "access:cross_page".into()].into_iter().collect(),
        potential: 16,
        context: Default::default(),
    };
    // f3 recombines already-seen 1-D buckets ("pre.x1:zero" from f1 + "access:cross_page" from f2):
    // 1-D scalar ModelCoverage treats f3 as 0 novelty, whereas fcov_isa rewards the unseen combination!
    let f3 = Feature {
        identity: id,
        buckets: ["pre.x1:zero".into(), "access:cross_page".into()].into_iter().collect(),
        potential: 16,
        context: Default::default(),
    };

    let mut scalar = FeedbackState::with_mode(&"model_semantic".parse().unwrap(), FeedbackMode::Scalar);
    assert_eq!(scalar.record(Some(&f1), None, None), 2);
    assert_eq!(scalar.record(Some(&f2), None, None), 2);
    assert_eq!(scalar.record(Some(&f3), None, None), 0);

    let mut fcov = FeedbackState::with_mode(&"model_semantic".parse().unwrap(), FeedbackMode::FcovIsa);
    let o1 = fcov.record_observation(Some(&f1), None, None, None);
    let o2 = fcov.record_observation(Some(&f2), None, None, None);
    assert_eq!((o1.admission_novelty, o2.admission_novelty), (5, 4));
    assert!(fcov.is_model_novel(&f3));
    let o3 = fcov.record_observation(Some(&f3), None, None, None);
    // f3 has 1 unseen full signature (1.0) + 1 unseen cross-category pair ("pre.x1:zero", "access:cross_page") (0.25) = 1.25!
    assert_eq!(o3.admission_novelty, 2);
    let gain_sum: f64 = o3.vector_gain.iter().sum();
    assert_eq!(gain_sum, 1.25);
    // Exact duplicate of f3 produces 0 novelty and 0.0 gain.
    let o3_dup = fcov.record_observation(Some(&f3), None, None, None);
    assert_eq!(o3_dup.admission_novelty, 0);
    assert_eq!(fcov.snapshot()["fcov_isa"]["unique_signatures"], 3);
}

#[test]
fn 主维度只取决于语义事件() {
    let mut feature = Feature::example("1", "pc:forward");
    feature.identity.clause_id = "opaque".into();
    assert_eq!(FcovIsaTracker::clause_primary_dim(&feature), UarchSubspace::FrontendBp as usize);
    feature.buckets = ["cause:8".to_owned()].into();
    assert_eq!(FcovIsaTracker::clause_primary_dim(&feature), UarchSubspace::DecodeCtrlCsr as usize);
}

#[test]
fn fcov_isa_with_dut_native_perf_rewards_delta_cycle_stall_tiers_on_duplicate_isa_feature() {
    let f = Feature::example("101", "pre.x1:zero");
    let baseline_perf = BTreeMap::from([("simulation_cycles".to_owned(), 2500u64)]);
    let jitter_perf = BTreeMap::from([("simulation_cycles".to_owned(), 2505u64)]);
    let stalled_perf = BTreeMap::from([("simulation_cycles".to_owned(), 2560u64)]);

    // Without dut_native_perf, a duplicate ISA feature (e.g. LivePrefix on same path) gets 0 novelty.
    let mut no_perf = FeedbackState::with_mode(&"model_semantic".parse().unwrap(), FeedbackMode::FcovIsa);
    assert_eq!(no_perf.record_observation(Some(&f), None, None, Some(&baseline_perf)).admission_novelty, 3);
    assert_eq!(no_perf.record_observation(Some(&f), None, None, Some(&stalled_perf)).admission_novelty, 0);

    // With dut_native_perf, Δcycle >= 8 triggers a new stall tier -> admission_novelty > 0 (drives window growth).
    let mut with_perf =
        FeedbackState::with_mode(&"model_semantic,dut_native_perf".parse().unwrap(), FeedbackMode::FcovIsa);
    assert_eq!(with_perf.record_observation(Some(&f), None, None, Some(&baseline_perf)).admission_novelty, 3);
    // Small jitter (+5 cycles) is filtered out.
    assert_eq!(with_perf.record_observation(Some(&f), None, None, Some(&jitter_perf)).admission_novelty, 0);
    // Meaningful stall (+60 cycles) triggers stall_tier -> novelty == 1.
    let stall_out = with_perf.record_observation(Some(&f), None, None, Some(&stalled_perf));
    assert_eq!(stall_out.admission_novelty, 1);
    assert_eq!(stall_out.strict_subspace_novelty[UarchSubspace::RenameDispatchRob as usize], 1);
    assert_eq!(with_perf.snapshot()["fcov_isa"]["stall_tiers_discovered"], 1);
    // Repeated same stall tier does not re-trigger.
    assert_eq!(with_perf.record_observation(Some(&f), None, None, Some(&stalled_perf)).admission_novelty, 0);
}

#[test]
fn data_diversity_breaks_fcov_isa_self_referential_loop_within_same_class() {
    use super::super::data_diversity::DataObservation;

    let id = ClassIdentity {
        scenario_config_id: "scen".into(),
        clause_id: "zOP".into(),
        path_signature: 99,
        guard_vector: "1101".into(),
    };
    // All three samples share the EXACT SAME (clause_id, path_signature, guard_vector) AND identical Feature buckets!
    let shared_feature = Feature {
        identity: id,
        buckets: ["pre.x1:positive".into(), "post.x2:positive".into()].into_iter().collect(),
        potential: 16,
        context: Default::default(),
    };

    let make_sample = |x1: u64, x2_post: u64, f1_post: u64| {
        let mut s = sample(0, 0, &[], None);
        s.clause_id = "zOP".into();
        s.path_signature = 99;
        s.pre_registers = BTreeMap::from([("x1".into(), bits(x1, 64)), ("x2".into(), bits(0, 64))]);
        s.post_registers = BTreeMap::from([("x2".into(), bits(x2_post, 64)), ("f1".into(), bits(f1_post, 64))]);
        s
    };

    let s1 = make_sample(0x0003, 0x0005, 0x3ff0_0000_0000_0000);
    let s2 = make_sample(0x7fff_ffff_ffff_ffff, 1u64 << 63, 0x7ff0_0000_0000_0000); // INT_MAX -> sign_bit + IEEE +Inf
    let s3 = make_sample(0x0000_0000_0000_0001, u64::MAX, 0x7ff8_0000_0000_0000); // 1 -> all_ones + IEEE qNaN

    let d1 = DataObservation::from_sample(&s1);
    let d2 = DataObservation::from_sample(&s2);
    let d3 = DataObservation::from_sample(&s3);

    // 1. fcov_isa only: s1 is novel, s2 & s3 yield ZERO novelty (self-referential DAG loop!).
    let mut fcov_only = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::FcovIsa);
    assert!(fcov_only.data_diversity.is_none());
    let f_o1 = fcov_only.record_observation_with_data(Some(&shared_feature), Some(&d1), None, None, None);
    let f_o2 = fcov_only.record_observation_with_data(Some(&shared_feature), Some(&d2), None, None, None);
    let f_o3 = fcov_only.record_observation_with_data(Some(&shared_feature), Some(&d3), None, None, None);
    assert_eq!(f_o1.admission_novelty, 4);
    assert_eq!(f_o2.admission_novelty, 0);
    assert_eq!(f_o3.admission_novelty, 0);
    assert_eq!((f_o2.weighted_energy, f_o3.weighted_energy), (0.0, 0.0));

    // 2. data_diversity only: awards novelty on s1, s2, s3 within the exact same class, and 0 on duplicate s2!
    let mut data_only = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::DataDiversity);
    assert!(data_only.fcov_isa.is_none());
    assert!(data_only.data_diversity.is_some());
    assert!(data_only.is_data_novel(&d1));
    let d_o1 = data_only.record_observation_with_data(Some(&shared_feature), Some(&d1), None, None, None);
    assert_eq!(d_o1.admission_novelty, 8);
    assert_eq!(d_o1.weighted_energy, 4.5);
    assert!(data_only.is_data_novel(&d2));
    let d_o2 = data_only.record_observation_with_data(Some(&shared_feature), Some(&d2), None, None, None);
    assert_eq!(d_o2.admission_novelty, 9);
    assert_eq!(d_o2.weighted_energy, 5.0 / (1.0 + 8.0_f64.sqrt()));
    assert!(data_only.is_data_novel(&d3));
    let d_o3 = data_only.record_observation_with_data(Some(&shared_feature), Some(&d3), None, None, None);
    assert_eq!(d_o3.admission_novelty, 9);
    assert!(!data_only.is_data_novel(&d2));
    let d_o2_dup = data_only.record_observation_with_data(Some(&shared_feature), Some(&d2), None, None, None);
    assert_eq!(d_o2_dup.admission_novelty, 0);
    assert_eq!(d_o2_dup.weighted_energy, 0.0);
    assert_eq!(data_only.snapshot()["data_diversity"]["unique_state_fingerprints"], 3);

    // 3. fcov_data (fcov_isa + data_diversity, zero-instrumentation Full default):
    //    awards combined novelty on s1, and continues awarding concrete data novelty on s2 & s3 after fcov_isa saturates!
    let mut full = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::FcovData);
    assert!(full.fcov_isa.is_some());
    assert!(full.data_diversity.is_some());
    let full_o1 = full.record_observation_with_data(Some(&shared_feature), Some(&d1), None, None, None);
    assert_eq!(full_o1.admission_novelty, f_o1.admission_novelty + d_o1.admission_novelty);
    let full_o2 = full.record_observation_with_data(Some(&shared_feature), Some(&d2), None, None, None);
    assert_eq!(full_o2.admission_novelty, d_o2.admission_novelty);
    let full_o3 = full.record_observation_with_data(Some(&shared_feature), Some(&d3), None, None, None);
    assert_eq!(full_o3.admission_novelty, d_o3.admission_novelty);
    let full_o3_dup = full.record_observation_with_data(Some(&shared_feature), Some(&d3), None, None, None);
    assert_eq!(full_o3_dup.admission_novelty, 0);
    let snap = full.snapshot();
    assert_eq!(snap["fcov_isa"]["mode"], "fcov_data");
    assert_eq!(snap["fcov_isa"]["unique_signatures"], 1);
    assert_eq!(snap["data_diversity"]["unique_state_fingerprints"], 3);
}

#[test]
fn fcov_data_mode_awards_cycle_delta_stall_novelty_without_verilator_cov() {
    use super::super::data_diversity::DataObservation;

    let sel: FeedbackSelection = "model_semantic,data_diversity,dut_native_perf".parse().unwrap();
    let mut state = FeedbackState::with_mode(&sel, FeedbackMode::FcovData);
    assert!(state.verilator.is_none());
    assert!(state.dut_perf.is_some());

    let id = ClassIdentity {
        scenario_config_id: "scen".into(),
        clause_id: "zDIV".into(),
        path_signature: 77,
        guard_vector: "10".into(),
    };
    let feat = Feature {
        identity: id,
        buckets: ["pre.x1:positive".into()].into_iter().collect(),
        potential: 8,
        context: Default::default(),
    };
    let mut s = sample(0, 0, &[], None);
    s.clause_id = "zDIV".into();
    s.path_signature = 77;
    s.pre_registers = BTreeMap::from([("x1".into(), bits(3, 64))]);
    s.post_registers = BTreeMap::from([("x2".into(), bits(5, 64))]);
    let d_obs = DataObservation::from_sample(&s);

    // Observation 1: establishes baseline cycles=100 (no Δcycle stall yet), saturates fcov_isa & data_diversity.
    // Also includes an RTL [PERF] hazard counter which FcovData must NOT score (zero-RTL-instrumentation).
    let perf_base =
        BTreeMap::from([("hardware_cycles".into(), 100), ("ctrlBlock.dispatch.LoadVioReplayStall".into(), 4)]);
    let o1 = state.record_observation_with_data(Some(&feat), Some(&d_obs), None, None, Some(&perf_base));
    assert_eq!(o1.strict_subspace_novelty[UarchSubspace::RenameDispatchRob as usize], 1); // guard obligation only
    assert_eq!(state.snapshot()["fcov_isa"]["stall_tiers_discovered"], 0);

    // Observation 2: identical feature & data_obs (0 fcov + 0 data novelty), but cycles jump 100 -> 140
    // (excess = (140 - 100) / 8 = 5 => stall_tier = 2). Must award exact Δcycle novelty=1, gain=0.75 on RenameDispatchRob!
    let perf_stalled =
        BTreeMap::from([("hardware_cycles".into(), 140), ("ctrlBlock.dispatch.LoadVioReplayStall".into(), 16)]);
    let o2 = state.record_observation_with_data(Some(&feat), Some(&d_obs), None, None, Some(&perf_stalled));
    assert_eq!(o2.admission_novelty, 1);
    assert_eq!(o2.strict_subspace_novelty[UarchSubspace::RenameDispatchRob as usize], 1);
    assert_eq!(o2.vector_gain[UarchSubspace::RenameDispatchRob as usize], 0.75);
    assert_eq!(o2.weighted_energy, 0.75 / (1.0 + 1.0_f64.sqrt()));
    assert_eq!(state.snapshot()["fcov_isa"]["stall_tiers_discovered"], 1);

    // Observation 3: duplicate stall tier yields exact 0 novelty and 0.0 energy.
    let o3 = state.record_observation_with_data(Some(&feat), Some(&d_obs), None, None, Some(&perf_stalled));
    assert_eq!(o3.admission_novelty, 0);
    assert_eq!(o3.strict_subspace_novelty, [0; CORE_SUBSPACE_COUNT]);
    assert_eq!(o3.vector_gain, [0.0; CORE_SUBSPACE_COUNT]);
    assert_eq!(o3.weighted_energy, 0.0);
}

#[test]
fn vector_uarch_exact_full_gain_vector_uncore_zero_and_repeat_reward() {
    let sel = FeedbackSelection::All;
    let mut state = FeedbackState::with_mode(&sel, FeedbackMode::VectorUarch);

    // 1. 纯 uncore / 噪声覆盖点必须返回全零向量与零能量。
    let noise_cov =
        BTreeMap::from([("TOP.soc.uncore.plic.irq0".into(), 5u64), ("TOP.soc.debug.jtag_dtm.state".into(), 3u64)]);
    let o_noise = state.record_observation_with_data(None, None, None, Some(&noise_cov), None);
    assert_eq!(o_noise.strict_subspace_novelty, [0; CORE_SUBSPACE_COUNT]);
    assert_eq!(o_noise.vector_gain, [0.0; CORE_SUBSPACE_COUNT]);
    assert_eq!(o_noise.weighted_energy, 0.0);
    assert_eq!(o_noise.admission_novelty, 0);

    // 2. 精确核对单子空间（LsuMemQueue）首次发现与重复（桶提升）的完整增益向量，确保不串扰其他子空间。
    let lsu_cov_1 = BTreeMap::from([("TOP.core.memBlock.lsq.loadQueue.enq".into(), 1u64)]);
    let o_first = state.record_observation_with_data(None, None, None, Some(&lsu_cov_1), None);
    let mut exp_strict = [0usize; CORE_SUBSPACE_COUNT];
    let mut exp_gain = [0.0f64; CORE_SUBSPACE_COUNT];
    exp_strict[UarchSubspace::LsuMemQueue as usize] = 1;
    exp_gain[UarchSubspace::LsuMemQueue as usize] = 1.0;
    assert_eq!(o_first.strict_subspace_novelty, exp_strict);
    assert_eq!(o_first.vector_gain, exp_gain);
    assert_eq!(o_first.admission_novelty, 1);

    // 同一点计数不变 -> 全零
    let o_dup = state.record_observation_with_data(None, None, None, Some(&lsu_cov_1), None);
    assert_eq!(o_dup.strict_subspace_novelty, [0; CORE_SUBSPACE_COUNT]);
    assert_eq!(o_dup.vector_gain, [0.0; CORE_SUBSPACE_COUNT]);
    assert_eq!(o_dup.admission_novelty, 0);

    // 另一独立子空间（MmuPtwPmp）只点亮 MmuPtwPmp，不影响 LsuMemQueue
    let mmu_cov = BTreeMap::from([("TOP.core.memBlock.ptw.tlb_miss".into(), 1u64)]);
    let o_mmu = state.record_observation_with_data(None, None, None, Some(&mmu_cov), None);
    let mut exp_mmu_strict = [0usize; CORE_SUBSPACE_COUNT];
    let mut exp_mmu_gain = [0.0f64; CORE_SUBSPACE_COUNT];
    exp_mmu_strict[UarchSubspace::MmuPtwPmp as usize] = 1;
    exp_mmu_gain[UarchSubspace::MmuPtwPmp as usize] = 1.0;
    assert_eq!(o_mmu.strict_subspace_novelty, exp_mmu_strict);
    assert_eq!(o_mmu.vector_gain, exp_mmu_gain);
}

#[test]
fn passive_cycle_delta_refreshes_min_baseline_and_tiers() {
    let sel: FeedbackSelection = "dut_native_perf".parse().unwrap();
    let mut state = FeedbackState::with_mode(&sel, FeedbackMode::FcovData);
    let path_key = Some(("zDIV", 99u64));

    // 序列 [100, 80, 100, 102, 140]：
    // 100 -> 建基线 min=100, novelty=0
    //  80 -> 刷新更低基线 min=80, novelty=0
    // 100 -> excess=(100-80)/8=2 -> tier=1 新档位, novelty=1
    // 102 -> excess=(102-80)/8=2 -> tier=1 重复档位, novelty=0
    // 140 -> excess=(140-80)/8=7 -> tier=floor(log2(1+7))=3 新档位, novelty=1
    let mut actual_novelties = Vec::new();
    for cycles in [100u64, 80, 100, 102, 140] {
        let perf = BTreeMap::from([("hardware_cycles".into(), cycles)]);
        let out = state.record_observation_with_data(None, None, path_key, None, Some(&perf));
        actual_novelties.push(out.admission_novelty);
    }
    assert_eq!(actual_novelties, vec![0, 0, 1, 0, 1]);
}

#[test]
fn context_bucket_distinguishes_entry_mode_and_priv_outcome_on_same_path() {
    use crate::isarch::isa::ContextBucketKey;

    let id = ClassIdentity {
        scenario_config_id: "scen".into(),
        clause_id: "op_mem".into(),
        path_signature: 77,
        guard_vector: "101".into(),
    };
    let make_feat = |em: &str, priv_lvl: &str, out: &str| Feature {
        identity: id.clone(),
        buckets: ["b:shared".into()].into_iter().collect(),
        potential: 8,
        context: ContextBucketKey {
            entry_mode: Some(em.into()),
            privilege: Some(priv_lvl.into()),
            outcome: Some(out.into()),
        },
    };

    let f_proxy_err = make_feat("mode_proxy", "lvl_u", "out_err");
    let f_direct_err = make_feat("mode_direct", "lvl_u", "out_err");
    let f_proxy_u_ok = make_feat("mode_proxy", "lvl_u", "out_ok");
    let f_proxy_s_ok = make_feat("mode_proxy", "lvl_s", "out_ok");

    // 1. Scalar ModelCoverage: identical class & buckets, differentiated purely by opaque context.
    let mut scalar = FeedbackState::with_mode(&"model_semantic".parse().unwrap(), FeedbackMode::Scalar);
    assert!(scalar.is_model_novel(&f_proxy_err));
    assert_eq!(scalar.record(Some(&f_proxy_err), None, None), 2); // 1 bucket + 1 context tuple
    assert!(!scalar.is_model_novel(&f_proxy_err));
    assert_eq!(scalar.record(Some(&f_proxy_err), None, None), 0);
    assert_eq!(scalar.record(Some(&f_proxy_err), None, None), 0);
    assert_eq!(scalar.record(Some(&f_proxy_err), None, None), 0); // total for f_proxy_err = 4

    assert!(scalar.is_model_novel(&f_direct_err));
    assert_eq!(scalar.record(Some(&f_direct_err), None, None), 1);
    assert!(!scalar.is_model_novel(&f_direct_err));
    assert_eq!(scalar.record(Some(&f_direct_err), None, None), 0);

    assert!(scalar.is_model_novel(&f_proxy_u_ok));
    assert_eq!(scalar.record(Some(&f_proxy_u_ok), None, None), 1);
    assert!(scalar.is_model_novel(&f_proxy_s_ok));
    assert_eq!(scalar.record(Some(&f_proxy_s_ok), None, None), 1);
    assert!(!scalar.is_model_novel(&f_proxy_s_ok));
    assert_eq!(scalar.record(Some(&f_proxy_s_ok), None, None), 0);

    // Exact rarity multipliers from counts:
    // path_ctx: proxy_err=4, direct_err=2, proxy_u_ok=1, proxy_s_ok=2
    // entry_mode: mode_proxy=7, mode_direct=2
    // priv_outcome: lvl_u|out_err=6, lvl_u|out_ok=1, lvl_s|out_ok=2
    let model = scalar.model.as_ref().unwrap();
    let pk = id.path_key();
    let expected_proxy_err = (1.0 + 1.0 / 4.0_f64.sqrt()) * (1.0 + 1.0 / 7.0_f64.sqrt()) * (1.0 + 1.0 / 6.0_f64.sqrt());
    let expected_direct_err =
        (1.0 + 1.0 / 2.0_f64.sqrt()) * (1.0 + 1.0 / 2.0_f64.sqrt()) * (1.0 + 1.0 / 6.0_f64.sqrt());
    let expected_proxy_u_ok =
        (1.0 + 1.0 / 1.0_f64.sqrt()) * (1.0 + 1.0 / 7.0_f64.sqrt()) * (1.0 + 1.0 / 1.0_f64.sqrt());
    let expected_proxy_s_ok =
        (1.0 + 1.0 / 2.0_f64.sqrt()) * (1.0 + 1.0 / 7.0_f64.sqrt()) * (1.0 + 1.0 / 2.0_f64.sqrt());
    assert_eq!(model.context_rarity_boost(pk, &f_proxy_err.context), expected_proxy_err);
    assert_eq!(model.context_rarity_boost(pk, &f_direct_err.context), expected_direct_err);
    assert_eq!(model.context_rarity_boost(pk, &f_proxy_u_ok.context), expected_proxy_u_ok);
    assert_eq!(model.context_rarity_boost(pk, &f_proxy_s_ok.context), expected_proxy_s_ok);

    let snap = scalar.snapshot();
    assert_eq!(snap["model_semantic"]["context_buckets"], 4);
    assert_eq!(snap["model_semantic"]["entry_mode_counts"]["mode_proxy"], 7);
    assert_eq!(snap["model_semantic"]["entry_mode_counts"]["mode_direct"], 2);
    assert_eq!(
        snap["model_semantic"]["priv_outcome_counts"],
        json!([
            {"privilege": "lvl_s", "outcome": "out_ok", "count": 2},
            {"privilege": "lvl_u", "outcome": "out_err", "count": 6},
            {"privilege": "lvl_u", "outcome": "out_ok", "count": 1},
        ])
    );

    // 2. Empty context snapshot omits context fields for legacy compatibility.
    let mut empty_ctx = FeedbackState::with_mode(&"model_semantic".parse().unwrap(), FeedbackMode::Scalar);
    empty_ctx.record(Some(&Feature::example("0", "b:only")), None, None);
    let empty_snap = empty_ctx.snapshot();
    assert!(empty_snap["model_semantic"].get("context_buckets").is_none());
    assert!(empty_snap["model_semantic"].get("entry_mode_counts").is_none());
    assert!(empty_snap["model_semantic"].get("priv_outcome_counts").is_none());

    // 3. FcovIsa mode: duplicate context gives 0 novelty; each new context tuple adds 1 sig + 1 ctx obl (gain 1.25).
    let mut fcov = FeedbackState::with_mode(&"model_semantic".parse().unwrap(), FeedbackMode::FcovIsa);
    let o1 = fcov.record_observation(Some(&f_proxy_err), None, None, None);
    assert_eq!(o1.admission_novelty, 4); // full_sig + guard + obl1("b:shared") + ctx
    let o1_dup = fcov.record_observation(Some(&f_proxy_err), None, None, None);
    assert_eq!(o1_dup.admission_novelty, 0);
    assert_eq!(o1_dup.vector_gain.iter().sum::<f64>(), 0.0);

    let o_direct = fcov.record_observation(Some(&f_direct_err), None, None, None);
    assert_eq!(o_direct.admission_novelty, 2);
    assert_eq!(o_direct.vector_gain.iter().sum::<f64>(), 1.25);

    let o_u_ok = fcov.record_observation(Some(&f_proxy_u_ok), None, None, None);
    assert_eq!(o_u_ok.admission_novelty, 2);
    assert_eq!(o_u_ok.vector_gain.iter().sum::<f64>(), 1.25);

    let o_s_ok = fcov.record_observation(Some(&f_proxy_s_ok), None, None, None);
    assert_eq!(o_s_ok.admission_novelty, 2);
    assert_eq!(o_s_ok.vector_gain.iter().sum::<f64>(), 1.25);

    let o_s_ok_dup = fcov.record_observation(Some(&f_proxy_s_ok), None, None, None);
    assert_eq!(o_s_ok_dup.admission_novelty, 0);
    assert_eq!(fcov.snapshot()["fcov_isa"]["unique_signatures"], 4);

    // 4. Missing vs empty entry_mode are distinct in FcovIsa even when all other fields match.
    let f_none_em = Feature {
        identity: id.clone(),
        buckets: ["b:shared".into()].into_iter().collect(),
        potential: 8,
        context: ContextBucketKey { entry_mode: None, privilege: Some("lvl_u".into()), outcome: Some("out_ok".into()) },
    };
    let f_empty_em = Feature {
        identity: id.clone(),
        buckets: ["b:shared".into()].into_iter().collect(),
        potential: 8,
        context: ContextBucketKey {
            entry_mode: Some(String::new()),
            privilege: Some("lvl_u".into()),
            outcome: Some("out_ok".into()),
        },
    };
    let o_none_em = fcov.record_observation(Some(&f_none_em), None, None, None);
    let o_empty_em = fcov.record_observation(Some(&f_empty_em), None, None, None);
    assert_eq!(o_none_em.admission_novelty, 2);
    assert_eq!(o_empty_em.admission_novelty, 2);
    assert_eq!(fcov.snapshot()["fcov_isa"]["unique_signatures"], 6);

    // 5. Delimiter chars in opaque labels do not collide in structured priv_outcome_counts snapshots.
    let f_delim_a = Feature {
        identity: id.clone(),
        buckets: ["b:shared".into()].into_iter().collect(),
        potential: 8,
        context: ContextBucketKey {
            entry_mode: Some("mode_proxy".into()),
            privilege: Some("a|b".into()),
            outcome: Some("c".into()),
        },
    };
    let f_delim_b = Feature {
        identity: id,
        buckets: ["b:shared".into()].into_iter().collect(),
        potential: 8,
        context: ContextBucketKey {
            entry_mode: Some("mode_proxy".into()),
            privilege: Some("a".into()),
            outcome: Some("b|c".into()),
        },
    };
    scalar.record(Some(&f_delim_a), None, None);
    scalar.record(Some(&f_delim_b), None, None);
    assert_eq!(
        scalar.snapshot()["model_semantic"]["priv_outcome_counts"],
        json!([
            {"privilege": "a", "outcome": "b|c", "count": 1},
            {"privilege": "a|b", "outcome": "c", "count": 1},
            {"privilege": "lvl_s", "outcome": "out_ok", "count": 2},
            {"privilege": "lvl_u", "outcome": "out_err", "count": 6},
            {"privilege": "lvl_u", "outcome": "out_ok", "count": 1},
        ])
    );
}

#[test]
fn record_cycle_delta_全零与混零输入状态等价() {
    let mut with_zeros = PerfMetrics::default();
    let mut filtered_nonzero = PerfMetrics::default();
    let path_key = Some(("zDIV", 99u64));

    let zero_strict = [0usize; CORE_SUBSPACE_COUNT];
    let zero_gain = [0.0f64; CORE_SUBSPACE_COUNT];
    let mut stall_strict = [0usize; CORE_SUBSPACE_COUNT];
    let mut stall_gain = [0.0f64; CORE_SUBSPACE_COUNT];
    stall_strict[UarchSubspace::RenameDispatchRob as usize] = 1;
    stall_gain[UarchSubspace::RenameDispatchRob as usize] = 0.75;

    let steps: Vec<(BTreeMap<String, u64>, [usize; CORE_SUBSPACE_COUNT], [f64; CORE_SUBSPACE_COUNT], u64, u64)> = vec![
        // 1. 全零输入不增加观测次数、不建立基线
        (
            BTreeMap::from([("hardware_cycles".into(), 0), ("simulation_cycles".into(), 0), ("zero_a".into(), 0)]),
            zero_strict,
            zero_gain,
            0,
            0,
        ),
        // 2. 混零基线输入：hardware_cycles=100 建立基线，零值键被忽略
        (
            BTreeMap::from([("hardware_cycles".into(), 100), ("simulation_cycles".into(), 0), ("zero_a".into(), 0)]),
            zero_strict,
            zero_gain,
            1,
            0,
        ),
        // 3. 中途插入全零输入：观测次数与档位保持不变
        (BTreeMap::from([("simulation_cycles".into(), 0), ("zero_b".into(), 0)]), zero_strict, zero_gain, 1, 0),
        // 4. 混零跃升输入：hardware_cycles=0 回退到 simulation_cycles=140（excess=5 -> tier=2）
        (
            BTreeMap::from([("hardware_cycles".into(), 0), ("simulation_cycles".into(), 140), ("zero_c".into(), 0)]),
            stall_strict,
            stall_gain,
            2,
            1,
        ),
        // 5. 混零重复档位输入：仅累加非零计数，不重复产生新颖度
        (BTreeMap::from([("hardware_cycles".into(), 140), ("zero_d".into(), 0)]), zero_strict, zero_gain, 3, 1),
    ];

    for (raw, expected_strict, expected_gain, expected_obs, expected_stalls) in steps {
        let stripped: BTreeMap<String, u64> =
            raw.iter().filter(|(_, &v)| v != 0).map(|(k, &v)| (k.clone(), v)).collect();
        let out_raw = with_zeros.record_cycle_delta(&raw, path_key);
        let out_stripped = filtered_nonzero.record_cycle_delta(&stripped, path_key);
        assert_eq!(out_raw, (expected_strict, expected_gain));
        assert_eq!(out_stripped, (expected_strict, expected_gain));
        assert_eq!(with_zeros.total_observations, expected_obs);
        assert_eq!(filtered_nonzero.total_observations, expected_obs);
        assert_eq!(with_zeros.stall_tiers_discovered, expected_stalls);
        assert_eq!(filtered_nonzero.stall_tiers_discovered, expected_stalls);
    }

    let expected_snapshot = json!({"counters": {"hardware_cycles": 240, "simulation_cycles": 140}});
    assert_eq!(with_zeros.snapshot(), expected_snapshot);
    assert_eq!(filtered_nonzero.snapshot(), expected_snapshot);
}
