//! 金标准来自真实 certified.jsonl 与旧 platform_case/paging_assembly。
//! 比较寄存器初值、指令编码、cause/tval/rd、完整内存检查集合和出口布局。
use super::*;
use crate::isarch::fuzz::TestcaseOptions;
use isla_lib::bitvector::BV;
use serde_json::{json, Value};

fn fixtures() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/testcase_fixtures")
}

fn load(name: &str) -> (Sample, Platform, Value) {
    let root = fixtures();
    let sample: Sample = serde_json::from_slice(&std::fs::read(root.join(name).join("sample.json")).unwrap()).unwrap();
    let fields: Vec<_> = name.split('-').collect();
    let platform =
        serde_json::from_slice(&std::fs::read(root.join(format!("{}-{}-profile.json", fields[0], fields[1]))).unwrap())
            .unwrap();
    let golden = serde_json::from_slice(&std::fs::read(root.join(name).join("golden.json")).unwrap()).unwrap();
    (sample, platform, golden)
}

fn names() -> Vec<String> {
    let rows: Vec<Value> = serde_json::from_slice(&std::fs::read(fixtures().join("manifest.json")).unwrap()).unwrap();
    assert_eq!(rows.len(), 20);
    rows.iter().map(|row| row["name"].as_str().unwrap().to_owned()).collect()
}

fn set_menvcfg(sample: &mut Sample, value: u64) {
    sample.pre_registers.get_mut("menvcfg").unwrap()["struct"]["bits"] = json!({"bits": format!("{value:064b}")});
}

fn set_pmp_entry(sample: &mut Sample, index: usize, cfg: u8, address: u64) {
    if !sample.pre_registers.contains_key("pmpcfg_n") {
        sample
            .pre_registers
            .insert("pmpcfg_n".into(), json!({"vector": vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 64]}));
        sample.pre_registers.insert(
            "pmpaddr_n".into(),
            json!({"vector": vec![json!({"bits": "0000000000000000000000000000000000000000000000000000000000000000"}); 64]}),
        );
    }
    sample.pre_registers.get_mut("pmpcfg_n").unwrap()["vector"][index]["struct"]["bits"] =
        json!({"bits": format!("{cfg:08b}")});
    sample.pre_registers.get_mut("pmpaddr_n").unwrap()["vector"][index] = json!({"bits": format!("{address:064b}")});
}

fn clear_pmp(sample: &mut Sample) {
    sample
        .pre_registers
        .insert("pmpcfg_n".into(), json!({"vector": vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 64]}));
    sample.pre_registers.insert(
        "pmpaddr_n".into(),
        json!({"vector": vec![json!({"bits": "0000000000000000000000000000000000000000000000000000000000000000"}); 64]}),
    );
}

#[test]
fn replays_pmp_slots_concretized_by_initial_constraints() {
    use crate::isarch::{samples, target::RV64};
    use isla_lib::bitvector::b64::B64;
    use isla_lib::executor::LocalFrame;
    use isla_lib::ir::{Bindings, SharedState, Symtab, Ty, UVal, TOP_LEVEL_LET};
    use isla_lib::register::RegisterBindings;
    use isla_lib::smt::{Config, Context, Model, SmtResult, Solver};
    use isla_lib::source_loc::SourceLoc;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let (mut sample, mut platform, _) = load("sv39-load-0");
    platform.pmp.grain = 0;
    let mut symtab = Symtab::new();
    let cfg = symtab.intern("zpmpcfg_n");
    let addr = symtab.intern("zpmpaddr_n");
    let entry = symtab.intern("zPmpEntry");
    let bits = symtab.intern("zbits");
    let mut shared = SharedState::<B64>::empty(symtab);
    shared.type_info.structs.insert(entry, [(bits, Ty::Bits(8))].into_iter().collect());
    shared.registers.insert(cfg, Ty::FixedVector(2, Box::new(Ty::Struct(entry))));
    shared.registers.insert(addr, Ty::FixedVector(2, Box::new(Ty::Bits(64))));
    let mut regs = RegisterBindings::new();
    for (&name, ty) in &shared.registers {
        regs.insert(name, false, UVal::Uninit(ty));
    }
    let rules = [
        "= pmpcfg_n[0].bits #x18",
        "= pmpaddr_n[0] #x0000000020000000",
        "= pmpcfg_n[1].bits #x1f",
        "= pmpaddr_n[1] #x000000003fffffff",
    ]
    .map(|rule| isla_lib::smt_parser::ExpParser::new().parse(rule).unwrap());
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let info = SourceLoc::unknown();
    regs.apply_constraints(&rules, &Bindings::default(), &shared, &mut solver, info).unwrap();

    let mut frame = LocalFrame::new(TOP_LEVEL_LET, &[], &Ty::Unit, None, &[]);
    frame.add_regs(&regs);
    let path = samples::path(
        &RV64::default(),
        &regs,
        &frame,
        0,
        &shared,
        &isla_lib::ir::Val::Unit,
        &isla_lib::ir::Val::Bits(isla_lib::bitvector::b64::B64::new(0x00003003, 32)),
        &isla_lib::ir::Val::Unit,
        &mut solver,
    );
    assert!(path.pre.values().all(isla_lib::ir::Val::is_concrete));
    assert_eq!(solver.check_sat(info), SmtResult::Sat);
    let concrete = path.materialize(&mut Model::new(&solver), &shared, "regression", 0, None).unwrap();
    for name in ["pmpcfg_n", "pmpaddr_n"] {
        sample.pre_registers.insert(name.into(), concrete.pre_registers[name].clone());
    }
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.riscv().pmp_entries[0].cfg, 0x18);
    assert_eq!(generated.riscv().pmp_entries[1].cfg, 0x1f);
    assert!(generated.assembly.contains("    li t0, 0x20000000\n    csrw pmpaddr0, t0\n"));
    assert!(generated.assembly.contains("    li t0, 0x1f18\n    csrw pmpcfg0, t0\n"));
}

#[test]
fn replays_nontrivial_pmp_entries_with_rv64_packing() {
    let (mut sample, mut platform, _) = load("sv39-load-0");
    platform.pmp.grain = 0;
    clear_pmp(&mut sample);
    set_pmp_entry(&mut sample, 0, 0x18, 0x2000_0000);
    set_pmp_entry(&mut sample, 1, 0x1f, 0x3fff_ffff);

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    let clear = "    li t0, 0x0\n    csrw pmpcfg0, t0\n";
    let address0 = "    li t0, 0x20000000\n    csrw pmpaddr0, t0\n";
    let address1 = "    li t0, 0x3fffffff\n    csrw pmpaddr1, t0\n";
    let packed = "    li t0, 0x1f18\n    csrw pmpcfg0, t0\n";
    assert!(generated.assembly.contains(clear));
    assert!(generated.assembly.contains(address0));
    assert!(generated.assembly.contains(address1));
    assert!(generated.assembly.contains(packed));
    assert!(generated.assembly.find(clear).unwrap() < generated.assembly.find(address0).unwrap());
    assert!(generated.assembly.find(address1).unwrap() < generated.assembly.rfind(packed).unwrap());
    let output = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/testcase-pmp/nontrivial");
    let built = build(&generated, &TestcaseOptions::default(), &output).unwrap();
    assert!(built.elf.is_file());
}

#[test]
fn pmp_preserves_locked_entries_for_hardware_replay() {
    let (mut sample, platform, _) = load("sv39-load-0");
    clear_pmp(&mut sample);
    set_pmp_entry(&mut sample, 0, 0x9f, 0);
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.riscv().pmp_entries[0].cfg, 0x9f);
}

#[test]
fn pmp_replays_warl_encodings_and_ignores_entries_beyond_hardware_limit() {
    let (mut sample, platform, _) = load("sv39-load-0");
    clear_pmp(&mut sample);
    set_pmp_entry(&mut sample, 0, 0x7a, 1 << 46);
    set_pmp_entry(&mut sample, 16, 0x1f, u64::MAX);
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.riscv().pmp_entries.len(), 16);
    assert_eq!(generated.riscv().pmp_entries[0].cfg, 0x7a);
    assert_eq!(generated.riscv().pmp_entries[0].address, 1 << 46);
}

#[test]
fn legacy_e2_full_pmp_vector_uses_open_first_entry() {
    let (sample, platform, _) = load("sv39-load-0");
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert!(generated.assembly.contains("    li t0, 0xffffffffffffffff\n    csrw pmpaddr0, t0\n"));
    assert!(generated.assembly.contains("    li t0, 0x1f\n    csrw pmpcfg0, t0\n"));
}

#[test]
fn pmp_missing_side_and_empty_vectors_default_to_zero() {
    let (mut sample, platform, _) = load("sv39-load-0");
    sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector": []}));
    sample.pre_registers.insert("pmpaddr_n".into(), json!({"vector": []}));
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert!(generated.riscv().pmp_entries.iter().all(|entry| entry.cfg == 0 && entry.address == 0));

    let (mut sample, platform, _) = load("sv39-load-0");
    clear_pmp(&mut sample);
    set_pmp_entry(&mut sample, 0, 0x13, 0x1234);
    sample.pre_registers.remove("pmpaddr_n");
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.riscv().pmp_entries[0].cfg, 0x13);
    assert_eq!(generated.riscv().pmp_entries[0].address, 0);
}

#[test]
fn sail_exception_sample_uses_unknown_isla_outcome() {
    let (mut sample, platform, _) = load("sv39-load-0");
    sample.terminal = isla_lib::executor::samples::Terminal::SailException { throw_location: "fixture.sail:42".into() };

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.isla_cause, None);
    let output = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/testcase-sail-exception");
    assert!(build(&generated, &TestcaseOptions::default(), &output).unwrap().elf.is_file());
}

#[test]
fn unsupported_satp_modes_are_rejected() {
    let (mut sample, mut platform) = load_with_leaf_mapping(0x8240_0000, 0, 0x43, None);
    sample.pre_registers.insert("x1".into(), json!({"bits":format!("{:064b}", 0x8240_0000u64)}));
    sample.post_registers.insert("x1".into(), json!({"bits":format!("{:064b}", 0x8240_0000u64)}));
    platform.isla["scenario"].as_object_mut().unwrap().remove("va");
    platform.isla["scenario"].as_object_mut().unwrap().remove("satp_modes");

    for (mode, error) in
        [(1u64, "不支持的 satp 模式：1"), (10, "不支持的 satp 模式：10"), (15, "不支持的 satp 模式：15")]
    {
        sample.pre_registers.insert("satp".into(), json!({"bits":format!("{:064b}", mode << 60)}));
        assert_eq!(generate(&sample, &platform, EntryMode::Mprv).unwrap_err().to_string(), error);
    }
}

#[test]
fn pmp_setup_is_after_initialization_and_clears_both_cfg_groups_before_checks() {
    let (mut sample, platform, _) = load("sv39-load-0");
    clear_pmp(&mut sample);
    set_pmp_entry(&mut sample, 0, 0x1f, (1 << 46) - 1);
    set_pmp_entry(&mut sample, 8, 0x1f, (1 << 46) - 1);
    let assembly = generate(&sample, &platform, EntryMode::Mprv).unwrap().assembly;
    let initialized = assembly.find("    fence rw, rw\n").unwrap();
    let payload = assembly.find("payload_ins:").unwrap();
    let enabled = initialized + assembly[initialized..payload].rfind("    csrw pmpcfg2, t0\n").unwrap();
    let checks = assembly.find("check_result:\n").unwrap();
    assert!(initialized < enabled && enabled < payload);
    let after_checks = &assembly[checks..];
    assert!(after_checks
        .starts_with("check_result:\n    li t0, 0x0\n    csrw pmpcfg0, t0\n    li t0, 0x0\n    csrw pmpcfg2, t0\n"));
    let trap = &assembly[assembly.find("trap_handler:\n").unwrap()..checks];
    assert!(
        trap.starts_with("trap_handler:\n    li t0, 0x0\n    csrw pmpcfg0, t0\n    li t0, 0x0\n    csrw pmpcfg2, t0\n")
    );
}

#[test]
fn exit_layout_accepts_empty_memory_check_block() {
    let mut symbols =
        BTreeMap::from([("check_memory".into(), 0x10), ("good_trap".into(), 0x10), ("good_trap_ins".into(), 0x14)]);
    // 空检查块前是清 PMP 的 CSR 写，不是内存比较的条件分支。
    let mut disassembly = String::from(
        "0000000c: 3a001073 csrw pmpcfg0,zero\n00000010: 00000513 addi a0,zero,0\n00000014: 0005006b .word 0x0005006b\n",
    );
    for (index, reason) in FAILURE_REASONS.iter().enumerate() {
        let address = 0x20 + index as u64 * 8;
        symbols.insert(format!("fail_{reason}"), address);
        symbols.insert(format!("fail_{reason}_trap"), address + 4);
        disassembly.push_str(&format!(
            "{address:08x}: 00100513 addi a0,zero,1\n{:08x}: 0005006b .word 0x0005006b\n",
            address + 4
        ));
    }

    assert!(check_exit_layout(&disassembly, &symbols).is_ok());
}

#[test]
fn exit_layout_rejects_direct_jump_to_good_from_empty_memory_check_block() {
    let mut symbols =
        BTreeMap::from([("check_memory".into(), 0x10), ("good_trap".into(), 0x10), ("good_trap_ins".into(), 0x14)]);
    let mut disassembly = String::from(
        "0000000c: 0040006f j 0x10\n00000010: 00000513 addi a0,zero,0\n00000014: 0005006b .word 0x0005006b\n",
    );
    for (index, reason) in FAILURE_REASONS.iter().enumerate() {
        let address = 0x20 + index as u64 * 8;
        symbols.insert(format!("fail_{reason}"), address);
        symbols.insert(format!("fail_{reason}_trap"), address + 4);
        disassembly.push_str(&format!(
            "{address:08x}: 00100513 addi a0,zero,1\n{:08x}: 0005006b .word 0x0005006b\n",
            address + 4
        ));
    }

    assert!(check_exit_layout(&disassembly, &symbols).unwrap_err().contains("绕过内存检查"));
}

#[test]
fn trap_handler_only_saves_load_rd_for_expected_load_exceptions() {
    let (mut sample, mut platform, _) = load("sv39-load-1");
    let fields = &mut sample.pre_registers.get_mut("$instruction").unwrap()["value"]["struct"];
    fields["tuple#%bv12_%bv5_%bv5_%bool_%i642"] = json!({"bits":"00101"});
    sample.post_registers.insert("x5".into(), sample.post_registers["x2"].clone());
    platform.isla["scenario"].as_object_mut().unwrap().remove("instructions");

    let successful = generate(&sample, &platform, EntryMode::S).unwrap();
    let successful_trap = &successful.assembly[successful.assembly.find("trap_handler:\n").unwrap()..];
    assert!(!successful_trap.starts_with("trap_handler:\n    mv x31, x5\n"));
    assert!(successful.assembly.contains(&format!(
        "payload_ins:\n    .4byte {:#010x}\n    mv x31, x5\ns_return:\n    ecall",
        successful.riscv().instruction.word
    )));

    sample.result = json!({"ctor":"Memory_Exception","value":{"struct":{
        "tuple#%bv64_%union zExceptionType0":json!({"bits":format!("{:064b}", successful.riscv().instruction.effective_address(&sample.pre_registers).unwrap())}),
        "tuple#%bv64_%union zExceptionType1":{"ctor":"E_Load_Page_Fault","value":{"unit":true}}
    }}});
    sample.post_registers.insert("x5".into(), sample.pre_registers["x5"].clone());
    let exceptional = generate(&sample, &platform, EntryMode::S).unwrap();
    let exceptional_trap = &exceptional.assembly[exceptional.assembly.find("trap_handler:\n").unwrap()..];
    assert!(exceptional_trap.starts_with("trap_handler:\n    mv x31, x5\n    li t0, 0x0\n"));
}

#[test]
fn machine_mode_sv39_load_uses_physical_address_without_ptes() {
    use isla_lib::executor::samples::MemoryCell;

    const PA: u64 = 0x8240_0000;
    const VALUE: u64 = 0x8877_6655_4433_2211;
    let (mut sample, mut platform) = load_with_leaf_mapping(PA, 0, 0x43, None);
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum":"Machine"}));
    sample.pre_registers.insert("x1".into(), json!({"bits":format!("{:064b}", PA)}));
    sample.post_registers.insert("x1".into(), json!({"bits":format!("{:064b}", PA)}));
    sample.post_registers.insert("x2".into(), json!({"bits":format!("{:064b}", VALUE)}));
    platform.isla["scenario"].as_object_mut().unwrap().remove("privilege_domain");
    platform.isla["scenario"]["va"] = json!(PA);
    platform.isla["scenario"]["satp_modes"] = json!([8]);
    for memory in [&mut sample.pre_memory, &mut sample.post_memory] {
        memory.clear();
        memory.extend(VALUE.to_le_bytes().into_iter().enumerate().map(|(offset, value)| MemoryCell {
            address: PA + offset as u64,
            value: Some(value),
            bytes: 1,
        }));
    }

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert!(generated.riscv().pte_addresses.is_empty());
    assert_eq!(generated.expected.rd, Some(VALUE));
}

#[test]
fn bare_narrow_load_fills_its_word_and_empty_successful_store_is_rejected() {
    use isla_lib::executor::samples::MemoryCell;

    const PA: u64 = 0x8240_0000;
    let (mut load, mut platform) = load_with_leaf_mapping(PA, 0, 0x43, None);
    load.pre_registers.insert("satp".into(), json!({"bits":format!("{:064b}", 0)}));
    load.pre_registers.insert("x1".into(), json!({"bits":format!("{:064b}", PA)}));
    load.post_registers.insert("x1".into(), json!({"bits":format!("{:064b}", PA)}));
    load.post_registers.insert("x2".into(), json!({"bits":format!("{:064b}", 0x44u64)}));
    platform.isla["scenario"].as_object_mut().unwrap().remove("satp_modes");
    platform.isla["scenario"]["va"] = json!(PA);
    set_scalar_instruction(&mut load, Access::Load, 1, false);
    platform.isla["scenario"]["instructions"] = json!([sample::instruction(&load).unwrap().word]);
    for memory in [&mut load.pre_memory, &mut load.post_memory] {
        memory.clear();
        memory.push(MemoryCell { address: PA, value: Some(0x44), bytes: 1 });
    }
    let generated = generate(&load, &platform, EntryMode::Mprv).unwrap();
    assert!(generated.riscv().pte_addresses.is_empty());
    assert!(generated.memory_writes.iter().any(|word| word.address == PA && word.value & 0xff == 0x44));

    let mut store = load;
    set_scalar_instruction(&mut store, Access::Store, 8, false);
    store.pre_memory.clear();
    store.post_memory.clear();
    store.pre_registers.insert("x2".into(), json!({"bits":format!("{:064b}", 0xdead_beefu64)}));
    platform.isla["scenario"]["instructions"] = json!([sample::instruction(&store).unwrap().word]);
    assert!(generate(&store, &platform, EntryMode::Mprv).unwrap_err().contains("目标访存字节足迹不完整"));
}

#[test]
fn bare_machine_and_unconstrained_scenarios_generate_replayable_loads() {
    let (mut bare, mut bare_platform) = load_with_leaf_mapping(0x8240_0000, 0, 0x43, None);
    bare.pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", 0x8240_0000u64)}));
    bare.post_registers.insert("x1".into(), json!({"bits": format!("{:064b}", 0x8240_0000u64)}));
    bare.pre_registers.insert("satp".into(), json!({"bits": format!("{:064b}", 0)}));
    bare_platform.isla["scenario"].as_object_mut().unwrap().remove("va");
    bare_platform.isla["scenario"].as_object_mut().unwrap().remove("satp_modes");
    let generated = generate(&bare, &bare_platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.riscv().satp >> 60, 0);
    assert!(generated.riscv().pte_addresses.is_empty());

    let (mut machine, mut machine_platform, _) = load("sv39-load-0");
    machine.pre_registers.insert("cur_privilege".into(), json!({"enum":"Machine"}));
    machine_platform.isla["scenario"].as_object_mut().unwrap().remove("privilege_domain");
    assert!(generate(&machine, &machine_platform, EntryMode::Mprv).unwrap_err().contains("不在两侧共同 RAM 区域"));

    let (sample, mut unconstrained_platform, _) = load("sv39-load-0");
    unconstrained_platform.isla.as_object_mut().unwrap().remove("scenario");
    assert!(generate(&sample, &unconstrained_platform, EntryMode::Mprv).is_ok());
}

#[test]
fn bare_access_skips_cold_tlb_validation() {
    const PA: u64 = 0x8240_0000;
    let (mut sample, mut platform) = load_with_leaf_mapping(PA, 0, 0x43, None);
    sample.pre_registers.insert("satp".into(), json!({"bits": format!("{:064b}", 0)}));
    sample.pre_registers.insert("x1".into(), json!({"bits": format!("{PA:064b}")}));
    sample.post_registers.insert("x1".into(), json!({"bits": format!("{PA:064b}")}));
    sample.pre_registers.get_mut("tlb").unwrap()["vector"][0] = json!({"ctor":"Occupied"});
    platform.isla["scenario"].as_object_mut().unwrap().remove("satp_modes");
    platform.isla["scenario"]["va"] = json!(PA);

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert!(generated.riscv().pte_addresses.is_empty());
    assert_eq!(generated.expected.cause, 0);
}

#[test]
fn mprv_machine_prestate_uses_mpp_for_translated_access() {
    const MPRV: u64 = 1 << 17;
    const MPP_SUPERVISOR: u64 = 1 << 11;

    let (mut sample, mut platform) = load_with_leaf_mapping(0x8240_0000, 0, 0x43, None);
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum":"Machine"}));
    sample.pre_registers.get_mut("mstatus").unwrap()["struct"]["bits"] =
        json!({"bits": format!("{:064b}", MPRV | MPP_SUPERVISOR)});
    platform.isla["scenario"].as_object_mut().unwrap().remove("privilege_domain");
    platform.csr_init["mstatus_mask"] = json!(0);
    platform.csr_init["mstatus_value"] = json!(0);
    platform.isla["scenario"]["mstatus_mask"] = json!(0);
    platform.isla["scenario"]["mstatus_value"] = json!(0);

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.riscv().status, MPRV | MPP_SUPERVISOR);
    assert_eq!(generated.riscv().pte_addresses.len(), 3);
}

#[test]
fn mprv_supervisor_prestate_checks_scenario_against_current_privilege() {
    const MPRV: u64 = 1 << 17;

    let (mut sample, mut platform) = load_with_leaf_mapping(0x8240_0000, 0, 0x43, None);
    sample.pre_registers.get_mut("mstatus").unwrap()["struct"]["bits"] = json!({"bits": format!("{:064b}", MPRV)});
    platform.isla["scenario"]["privilege_domain"] = json!(["User"]);
    platform.csr_init["mstatus_mask"] = json!(0);
    platform.csr_init["mstatus_value"] = json!(0);
    platform.isla["scenario"]["mstatus_mask"] = json!(0);
    platform.isla["scenario"]["mstatus_value"] = json!(0);

    assert!(generate(&sample, &platform, EntryMode::Mprv).unwrap_err().contains("特权级不满足场景约束"));
}

#[test]
fn s_entry_rejects_mprv_that_mret_cannot_replay() {
    const MPRV: u64 = 1 << 17;

    let (mut sample, mut platform) = load_with_leaf_mapping(0x8240_0000, 0, 0x43, None);
    sample.pre_registers.get_mut("mstatus").unwrap()["struct"]["bits"] = json!({"bits": format!("{MPRV:064b}")});
    platform.csr_init["mstatus_mask"] = json!(0);
    platform.csr_init["mstatus_value"] = json!(0);
    platform.isla["scenario"]["mstatus_mask"] = json!(0);
    platform.isla["scenario"]["mstatus_value"] = json!(0);

    assert!(generate(&sample, &platform, EntryMode::S).unwrap_err().contains("MPRV"));
}

#[test]
fn machine_exception_skips_medeleg_checks() {
    let (mut sample, mut platform) = load_with_leaf_mapping(0x8240_0000, 0, 0x43, Some("E_Load_Access_Fault"));
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum":"Machine"}));
    sample.pre_registers.insert("medeleg".into(), json!({"bits": format!("{:064b}", 1u64 << 5)}));
    platform.csr_init["medeleg"] = json!(1u64 << 5);
    platform.isla["scenario"].as_object_mut().unwrap().remove("privilege_domain");

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.expected.cause, 5);
}

#[test]
fn unrelated_delegation_bits_do_not_reject_machine_trap_exit() {
    let (mut sample, platform, _) = load("sv39-load-0");
    sample.pre_registers.insert("medeleg".into(), json!({"bits": format!("{:064b}", 1u64 << 20)}));
    sample.pre_registers.insert("mideleg".into(), json!({"bits": format!("{:064b}", 1u64 << 7)}));

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.expected.cause, 0);
    assert_eq!(generated.expected.tval, 0);
}

#[test]
fn s_entry_accepts_bare_supervisor_samples_without_fetch_page_tables() {
    const PA: u64 = 0x8240_0000;
    let (mut sample, mut platform) = load_with_leaf_mapping(PA, 0, 0x43, None);
    sample.pre_registers.insert("satp".into(), json!({"bits": format!("{:064b}", 0)}));
    sample.pre_registers.insert("x1".into(), json!({"bits": format!("{PA:064b}")}));
    sample.post_registers.insert("x1".into(), json!({"bits": format!("{PA:064b}")}));
    platform.isla["scenario"].as_object_mut().unwrap().remove("satp_modes");
    platform.isla["scenario"]["va"] = json!(PA);

    let generated = generate(&sample, &platform, EntryMode::S).unwrap();
    assert_eq!(generated.riscv().satp, 0);
    assert!(generated.riscv().pte_addresses.is_empty());
    assert_eq!((generated.riscv().status >> 11) & 3, 1);
    assert!(generated.assembly.contains("    mret\ns_entry:"));
}

#[test]
fn access_fault_without_memory_writes_generates_an_empty_initialization_table() {
    let (mut sample, platform, _) = load("sv39-load-2");
    clear_pmp(&mut sample);
    sample.pre_memory.clear();
    sample.post_memory.clear();
    let va = sample::instruction(&sample).unwrap().effective_address(&sample.pre_registers).unwrap();
    sample.result = json!({"ctor":"Memory_Exception","value":{"struct":{
        "tuple#%bv64_%union zExceptionType0":{"bits":format!("{va:064b}")},
        "tuple#%bv64_%union zExceptionType1":{"ctor":"E_Load_Access_Fault","value":{"unit":true}}
    }}});
    sample.post_registers.insert("x2".into(), sample.pre_registers["x2"].clone());

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert!(generated.memory_writes.is_empty());
    assert!(generated
        .assembly
        .contains("initial_memory_loop:\n    bgeu t0, t3, initial_memory_done\n    ld t1, 0(t0)\n"));
}

#[test]
fn s_fetch_rejects_unmatched_and_page_table_read_without_pmp_permissions() {
    let (mut sample, platform, _) = load("sv39-load-1");
    clear_pmp(&mut sample);
    set_pmp_entry(&mut sample, 0, 0x19, (1 << 46) - 1);
    assert!(generate(&sample, &platform, EntryMode::S).unwrap_err().contains("代码窗口未被 PMP 允许执行"));

    let (mut sample, platform, _) = load("sv39-load-1");
    clear_pmp(&mut sample);
    set_pmp_entry(&mut sample, 0, 0x1c, (1 << 46) - 1);
    assert!(generate(&sample, &platform, EntryMode::S).unwrap_err().contains("页表未被 PMP 允许读取"));
}

#[test]
fn menvcfg_allows_absent_or_null_symbolic_prestate_and_emits_it_to_assembly() {
    const PBMTE: u64 = 1 << 62;
    for initial_value in [None, Some(Value::Null)] {
        let (mut sample, mut platform, _) = load("sv39-load-0");
        set_menvcfg(&mut sample, PBMTE);
        let csr_init = platform.csr_init.as_object_mut().unwrap();
        csr_init.remove("menvcfg");
        if let Some(initial_value) = initial_value {
            csr_init.insert("menvcfg".into(), initial_value);
        }

        let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
        assert_eq!(generated.riscv().menvcfg, PBMTE);
        assert!(generated.assembly.contains("    li t0, 0x4000000000000000\n    csrw 0x30a, t0\n"));
    }
}

#[test]
fn menvcfg_mask_allows_symbolic_prestate_and_preserves_fixed_bits() {
    const PBMTE: u64 = 1 << 62;
    let (mut sample, mut platform, _) = load("sv39-load-0");
    set_menvcfg(&mut sample, PBMTE);
    let csr_init = platform.csr_init.as_object_mut().unwrap();
    csr_init.remove("menvcfg");
    csr_init.insert("menvcfg_mask".into(), json!(PBMTE));
    csr_init.insert("menvcfg_value".into(), json!(PBMTE));

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.riscv().menvcfg, PBMTE);
    assert!(generated.assembly.contains("    li t0, 0x4000000000000000\n    csrw 0x30a, t0\n"));
}

#[test]
fn menvcfg_mask_rejects_fixed_bit_mismatch() {
    const PBMTE: u64 = 1 << 62;
    let (mut sample, mut platform, _) = load("sv39-load-0");
    set_menvcfg(&mut sample, PBMTE);
    let csr_init = platform.csr_init.as_object_mut().unwrap();
    csr_init.remove("menvcfg");
    csr_init.insert("menvcfg_mask".into(), json!(PBMTE));
    csr_init.insert("menvcfg_value".into(), json!(0));

    assert!(generate(&sample, &platform, EntryMode::Mprv).unwrap_err().contains("menvcfg 不满足配置约束"));
}

#[test]
fn menvcfg_mask_allows_writable_bits_outside_the_mask() {
    const PBMTE: u64 = 1 << 62;
    let (mut sample, mut platform, _) = load("sv39-load-0");
    set_menvcfg(&mut sample, PBMTE);
    let csr_init = platform.csr_init.as_object_mut().unwrap();
    csr_init.remove("menvcfg");
    csr_init.insert("menvcfg_mask".into(), json!(1));
    csr_init.insert("menvcfg_value".into(), json!(0));

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.riscv().menvcfg, PBMTE);
    assert!(generated.assembly.contains("    li t0, 0x4000000000000000\n    csrw 0x30a, t0\n"));
}

#[test]
fn menvcfg_mask_and_value_must_be_paired() {
    for (mask, value) in [
        (Some(json!(1)), None),
        (None, Some(json!(0))),
        (Some(Value::Null), Some(json!(0))),
        (Some(json!(1)), Some(Value::Null)),
    ] {
        let (sample, mut platform, _) = load("sv39-load-0");
        let csr_init = platform.csr_init.as_object_mut().unwrap();
        csr_init.remove("menvcfg");
        if let Some(mask) = mask {
            csr_init.insert("menvcfg_mask".into(), mask);
        }
        if let Some(value) = value {
            csr_init.insert("menvcfg_value".into(), value);
        }

        assert!(generate(&sample, &platform, EntryMode::Mprv)
            .unwrap_err()
            .contains("menvcfg_mask 与 menvcfg_value 必须成对"));
    }
}

#[test]
fn menvcfg_replays_bits_not_jointly_supported_by_model_and_platform() {
    const ADUE: u64 = 1 << 61;
    const PBMTE: u64 = 1 << 62;

    let (mut sample, mut platform, _) = load("sv39-load-0");
    platform.csr_init.as_object_mut().unwrap().remove("menvcfg");
    platform.isa.svpbmt = None;
    platform.isa.svadu = true;

    for value in [PBMTE, ADUE, 0x2, PBMTE | ADUE | 0x2] {
        set_menvcfg(&mut sample, value);
        let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
        assert_eq!(generated.riscv().menvcfg, value);
        assert!(generated.assembly.contains(&format!("    li t0, {value:#x}\n    csrw 0x30a, t0\n")));
    }
}

#[test]
fn menvcfg_exact_value_remains_backward_compatible() {
    const PBMTE: u64 = 1 << 62;
    let (mut sample, platform, _) = load("sv39-load-0");
    set_menvcfg(&mut sample, PBMTE);
    assert!(generate(&sample, &platform, EntryMode::Mprv).unwrap_err().contains("menvcfg 与平台配置"));
}

#[test]
fn golden_semantics_for_twenty_real_samples() {
    let mut counts = BTreeMap::new();
    for name in names() {
        let (sample, platform, golden) = load(&name);
        let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
        let old = std::fs::read_to_string(fixtures().join(&name).join("old.S")).unwrap();
        assert_eq!(serde_json::to_value(&generated.registers).unwrap(), golden["registers"], "{name}");
        assert_eq!(generated.riscv().satp, golden["satp"].as_u64().unwrap(), "{name}");
        assert_eq!(serde_json::to_value(&generated.riscv().instruction).unwrap(), golden["instruction"], "{name}");
        assert_eq!(serde_json::to_value(&generated.expected).unwrap(), golden["expected"], "{name}");
        assert_eq!(serde_json::to_value(&generated.riscv().pte_addresses).unwrap(), golden["pte_addresses"], "{name}");
        let expected_words: Vec<Word> = serde_json::from_value(golden["writes"].clone()).unwrap();
        let expected_words: Vec<_> =
            expected_words.into_iter().filter(|word| word.value != 0xa55a_a55a_a55a_a55a).collect();
        assert_eq!(generated.memory_writes, expected_words, "{name}");
        // 逐项核对冻结旧汇编的真实操作数，而不是只比较两份元数据。
        for (register, value) in &generated.registers {
            assert!(old.contains(&format!("    li {register}, {value:#x}\n")));
        }
        let table =
            generated.assembly.split("initial_registers:\n").nth(1).unwrap().split("initial_memory:\n").next().unwrap();
        let table: Vec<u64> = table
            .lines()
            .map(|line| u64::from_str_radix(line.trim().strip_prefix(".dword 0x").unwrap(), 16).unwrap())
            .collect();
        let prologue = generated
            .assembly
            .split("    la t0, initial_registers\n")
            .nth(1)
            .unwrap()
            .split("payload_ins:\n")
            .next()
            .unwrap();
        for line in prologue.lines().filter(|line| line.trim_start().starts_with("ld ")) {
            let (register, offset) = line.trim().strip_prefix("ld ").unwrap().split_once(", ").unwrap();
            let index: usize = offset.strip_suffix("(t0)").unwrap().parse().unwrap();
            assert_eq!(index % 8, 0);
            let register = if register == "t0" { "x5" } else { register };
            assert_eq!(table[index / 8], generated.registers[register], "{name}: {register}");
        }
        assert_eq!(
            prologue.lines().filter(|line| line.trim_start().starts_with("ld ")).count(),
            generated.registers.len()
        );
        let set_status = prologue.find("    csrw mstatus, t0").unwrap();
        assert!(!prologue[set_status..].contains("    ld "), "MPRV 启用后不读取寄存器表");
        assert!(old.contains(&format!("payload_ins:\n    {}\n", generated.riscv().instruction.assembly)));
        assert!(generated.assembly.contains(&format!("    .4byte {:#010x}\n", generated.riscv().instruction.word)));
        for word in &generated.memory_writes {
            assert!(old.contains(&format!(
                "    li t0, {:#x}\n    ld t2, 0(t0)\n    li t1, {:#x}\n    bne t2, t1, fail_memory",
                word.address, word.expected_value
            )));
            assert!(generated.assembly.contains(&format!("    .dword {:#x}\n", word.value)));
            assert!(generated
                .assembly
                .contains(&format!("    .dword {:#x}\n    .dword {:#x}\n", word.address, word.value)));
        }
        // 相邻 PTE 诱饵已删除；其余检查及出口骨架须与旧版逐行相同。
        let old_tail = old.split("check_result:\n").nth(1).unwrap();
        let new_tail = generated
            .assembly
            .split("check_result:\n")
            .nth(1)
            .unwrap()
            .strip_prefix("    li t0, 0x0\n    csrw pmpcfg0, t0\n    li t0, 0x0\n    csrw pmpcfg2, t0\n")
            .unwrap()
            .split(".section .rodata")
            .next()
            .unwrap();
        assert_eq!(
            new_tail.split("good_trap:\n").nth(1).unwrap(),
            old_tail.split("good_trap:\n").nth(1).unwrap(),
            "{name}"
        );
        *counts
            .entry((generated.riscv().instruction.access, generated.riscv().satp >> 60, generated.expected.cause == 0))
            .or_insert(0) += 1;
    }
    assert_eq!(counts.len(), 8, "LOAD/STORE、Sv39/Sv48、正常/页异常均须覆盖");
}

#[test]
fn memory_initialization_uses_one_table_loop_for_high_and_low_addresses() {
    let (sample, platform, _) = load("sv39-load-0");
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert!(generated.memory_writes.iter().any(|word| word.address == 0x501e4000000));
    assert!(!generated.linker.contains(".sample"));
    assert!(generated.assembly.contains(
        "initial_memory_loop:\n    bgeu t0, t3, initial_memory_done\n    ld t1, 0(t0)\n    ld t2, 8(t0)\n    sd t2, 0(t1)\n    addi t0, t0, 16\n    bne t0, t3, initial_memory_loop\ninitial_memory_done:\n"
    ));
    let table =
        generated.assembly.split("initial_memory:\n").nth(1).unwrap().split("initial_memory_end:").next().unwrap();
    let table: Vec<u64> = table
        .lines()
        .map(|line| u64::from_str_radix(line.trim().strip_prefix(".dword 0x").unwrap(), 16).unwrap())
        .collect();
    assert_eq!(table.len(), generated.memory_writes.len() * 2);
    for (pair, word) in table.chunks_exact(2).zip(&generated.memory_writes) {
        assert_eq!(pair, [word.address, word.value]);
    }
}

#[test]
fn builds_twenty_elfs_and_checks_exit_layout() {
    let output = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/testcase-l1");
    for name in names() {
        let (sample, platform, _) = load(&name);
        let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
        let built = build(&generated, &TestcaseOptions::default(), &output.join(&name)).unwrap();
        assert!(built.elf.is_file());
        assert_eq!(built.symbols["trap_handler"] % 4, 0);
    }
}

#[test]
fn rejects_jump_that_bypasses_memory_checks() {
    let (sample, platform, _) = load("sv39-load-0");
    let mut generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    generated.assembly = generated.assembly.replace("    j check_result", "    j good_trap");
    let output = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/testcase-l1/bad-jump");
    assert!(build(&generated, &TestcaseOptions::default(), &output).unwrap_err().contains("绕过内存检查"));
}

#[test]
fn rejects_failure_stub_with_good_status() {
    let (sample, platform, _) = load("sv39-store-0");
    let mut generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    generated.assembly = generated.assembly.replace("fail_memory:\n    li a0, 1", "fail_memory:\n    li a0, 0");
    let output = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/testcase-l1/bad-stub");
    assert!(build(&generated, &TestcaseOptions::default(), &output).unwrap_err().contains("失败桩编码"));
}

#[test]
fn s_entry_maps_fetch_without_overwriting_sample() {
    let output = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/testcase-l1/s-entry");
    for name in names() {
        let (sample, platform, _) = load(&name);
        if sample.pre_registers["cur_privilege"]["enum"] != "Supervisor" {
            continue;
        }
        let generated = generate(&sample, &platform, EntryMode::S).unwrap();
        assert_eq!(generated.riscv().status & (1 << 17), 0);
        assert!(generated.assembly.contains("    mret\ns_entry:"));
        assert!(generated.assembly.contains("s_return:\n    ecall"));
        let root = (generated.riscv().satp & ((1 << 44) - 1)) << 12;
        let fetch_table = if generated.riscv().satp >> 60 == 8 {
            root
        } else {
            let root_word = generated.memory_writes.iter().find(|word| word.address == root).unwrap();
            ((root_word.value >> 10) & ((1 << 44) - 1)) << 12
        };
        assert!(generated.memory_writes.iter().any(|word| word.address == fetch_table + 16));
        build(&generated, &TestcaseOptions::default(), &output.join(name)).unwrap();
    }
    let (mut sample, platform, _) = load("sv39-load-0");
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum":"User"}));
    assert!(generate(&sample, &platform, EntryMode::S).unwrap_err().contains("S 态入口"));
}

#[test]
fn rejects_corrupt_constructor_instead_of_using_display_text() {
    let (mut sample, platform, _) = load("sv39-load-0");
    sample.pre_registers.get_mut("$instruction").unwrap()["ctor"] = json!("STORE_BROKEN");
    assert!(generate(&sample, &platform, EntryMode::Mprv).is_err());
}

#[test]
fn binds_historical_assembly_with_or_without_space_after_comma() {
    for (name, mnemonic) in [("sv39-load-1", "ld"), ("sv39-store-1", "sd")] {
        for separator in [",", ", ", ",\t"] {
            let (mut sample, platform, golden) = load(name);
            sample.pre_registers.remove("$instruction");
            sample.isa_state.insert("$instruction".into(), format!("{mnemonic} x2{separator}0(x1)"));
            let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
            assert_eq!(serde_json::to_value(&generated.riscv().instruction).unwrap(), golden["instruction"]);
        }
    }
}

#[test]
fn unknown_store_bytes_are_complements_of_expected_bytes() {
    let (mut sample, platform, golden) = load("sv48-store-0");
    // 这批认证输出已补全初值；把真正的数据字节改成协议允许的 null，单独检验填充。
    let ptes: Vec<u64> = serde_json::from_value(golden["pte_addresses"].clone()).unwrap();
    for cell in &mut sample.pre_memory {
        if !ptes.contains(&(cell.address & !7)) {
            cell.value = None;
        }
    }
    assert!(sample.pre_memory.iter().any(|cell| cell.value.is_none()));
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    for cell in sample.pre_memory.iter().filter(|cell| cell.value.is_none()) {
        let word = generated.memory_writes.iter().find(|word| word.address == cell.address & !7).unwrap();
        let shift = 8 * (cell.address & 7);
        assert_eq!(((word.value >> shift) as u8) ^ 255, (word.expected_value >> shift) as u8);
    }
}

#[test]
fn encodes_signed_immediates_and_preserves_scratch_destination_registers() {
    for name in ["sv39-load-1", "sv39-store-1"] {
        for offset in [-2048i16, -1, 0, 2047] {
            for register in [0u8, 5, 8, 9, 18, 30, 31] {
                let (mut sample, mut platform, _) = load(name);
                let load = name.contains("load");
                let prefix = if load { "tuple#%bv12_%bv5_%bv5_%bool_%i64" } else { "tuple#%bv12_%bv5_%bv5_%i64" };
                let fields = &mut sample.pre_registers.get_mut("$instruction").unwrap()["value"]["struct"];
                fields[format!("{prefix}0")] = json!({"bits":format!("{:012b}", offset as u16 & 4095)});
                fields[format!("{prefix}1")] = json!({"bits":format!("{:05b}", if load { 1 } else { register })});
                fields[format!("{prefix}2")] = json!({"bits":format!("{:05b}", if load { register } else { 1 })});
                sample
                    .pre_registers
                    .insert("x1".into(), json!({"bits":format!("{:064b}", 0x20000000u64.wrapping_sub(offset as u64))}));
                let immediate = u32::from(offset as u16) & 4095;
                let word = if load {
                    (immediate << 20) | 0xb003 | (u32::from(register) << 7)
                } else {
                    ((immediate >> 5) << 25) | (u32::from(register) << 20) | ((immediate & 31) << 7) | 0xb023
                };
                platform.isla["scenario"]["instructions"] = json!([word]);
                let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
                assert_eq!(generated.riscv().instruction.word, word);
                assert_eq!(generated.riscv().instruction.offset, offset);
                if load {
                    let saved = if register == 31 { "x30" } else { "x31" };
                    assert!(generated.assembly.contains(&format!("    mv {saved}, x{register}\n")));
                    if register == 0 {
                        assert_eq!(generated.expected.rd, Some(0));
                    }
                }
            }
        }
    }
}

#[test]
fn omitted_or_null_instruction_domain_accepts_all_scalar_memory_encodings() {
    let cases = [
        (Access::Load, 1, false, -2048i16, 5u8, 5u8, 1u64),
        (Access::Load, 1, true, -1, 31, 0, 0),
        (Access::Load, 2, false, 0, 30, 31, 1),
        (Access::Load, 2, true, 1, 5, 30, 1),
        (Access::Load, 4, false, 7, 31, 5, 0x2004_0001),
        (Access::Load, 4, true, 1023, 30, 30, 0x2004_0001),
        (Access::Load, 8, false, 2047, 5, 31, 0x2004_0001),
        (Access::Store, 1, false, -2048, 5, 0, 0),
        (Access::Store, 2, false, -1, 31, 5, 0),
        (Access::Store, 4, false, 1, 30, 31, 0),
        (Access::Store, 8, false, 2047, 5, 5, 0x1fff_f801),
    ];

    for instructions in [None, Some(Value::Null)] {
        for (access, width, unsigned, offset, base, register, expected_value) in cases {
            let name = if access == Access::Load { "sv39-load-1" } else { "sv39-store-1" };
            let (mut sample, mut platform, _) = load(name);
            let prefix =
                if access == Access::Load { "tuple#%bv12_%bv5_%bv5_%bool_%i64" } else { "tuple#%bv12_%bv5_%bv5_%i64" };
            let fields = &mut sample.pre_registers.get_mut("$instruction").unwrap()["value"]["struct"];
            fields[format!("{prefix}0")] = json!({"bits":format!("{:012b}", offset as u16 & 4095)});
            fields[format!("{prefix}1")] =
                json!({"bits":format!("{:05b}", if access == Access::Load { base } else { register })});
            fields[format!("{prefix}2")] =
                json!({"bits":format!("{:05b}", if access == Access::Load { register } else { base })});
            if access == Access::Load {
                fields[format!("{prefix}3")] = json!({"bool":unsigned});
            }
            let width_index = if access == Access::Load { 4 } else { 3 };
            fields[format!("{prefix}{width_index}")] = json!({"i64":width.to_string()});
            sample.pre_registers.insert(
                format!("x{base}"),
                json!({"bits":format!("{:064b}", 0x2000_0000u64.wrapping_sub(offset as u64))}),
            );
            if access == Access::Load {
                sample.post_registers.insert(format!("x{register}"), json!({"bits":format!("{expected_value:064b}")}));
            } else if register != base {
                let source = sample.pre_registers["x2"].clone();
                sample.pre_registers.insert(format!("x{register}"), source);
            }
            let target_address = if access == Access::Store {
                let target_address = sample.pre_memory.iter().find(|cell| cell.value.is_none()).unwrap().address & !7;
                for (pre, post) in sample.pre_memory.iter_mut().zip(&mut sample.post_memory) {
                    assert_eq!(pre.address, post.address);
                    if pre.value.is_none() {
                        assert_eq!(pre.address & !7, target_address);
                        let byte = (pre.address & 7) as usize;
                        pre.value = Some(0);
                        post.value = Some(if byte < width as usize { expected_value.to_le_bytes()[byte] } else { 0 });
                    }
                }
                Some(target_address)
            } else {
                None
            };
            match &instructions {
                Some(value) => platform.isla["scenario"]["instructions"] = value.clone(),
                None => {
                    platform.isla["scenario"].as_object_mut().unwrap().remove("instructions");
                }
            }

            let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
            assert_eq!(generated.riscv().instruction.access, access);
            assert_eq!(generated.riscv().instruction.width, width);
            assert_eq!(generated.riscv().instruction.unsigned, unsigned);
            assert_eq!(generated.riscv().instruction.offset, offset);
            assert_eq!(generated.riscv().instruction.base, base);
            assert_eq!(generated.riscv().instruction.register, register);
            let funct3 = match (width, unsigned) {
                (1, false) => 0,
                (1, true) => 4,
                (2, false) => 1,
                (2, true) => 5,
                (4, false) => 2,
                (4, true) => 6,
                (8, false) => 3,
                _ => panic!("测试用例含有不支持的标量访存宽度"),
            };
            let immediate = u32::from(offset as u16) & 4095;
            let word = if access == Access::Load {
                (immediate << 20) | (u32::from(base) << 15) | (funct3 << 12) | (u32::from(register) << 7) | 3
            } else {
                ((immediate >> 5) << 25)
                    | (u32::from(register) << 20)
                    | (u32::from(base) << 15)
                    | (funct3 << 12)
                    | ((immediate & 31) << 7)
                    | 0x23
            };
            assert_eq!(generated.riscv().instruction.word, word);
            if access == Access::Load {
                assert_eq!(generated.expected.rd, Some(expected_value));
            } else {
                let target =
                    generated.memory_writes.iter().find(|word| word.address == target_address.unwrap()).unwrap();
                assert_eq!(target.expected_value, expected_value);
            }
        }
    }
}

#[test]
fn explicit_instruction_domain_and_invalid_scalar_encoding_remain_rejected() {
    let (mut sample, mut platform, _) = load("sv39-load-1");
    platform.isla["scenario"]["instructions"] = json!([0x0000_a103]);
    assert!(generate(&sample, &platform, EntryMode::Mprv).unwrap_err().contains("instructions 不满足场景约束"));

    for instructions in [json!([]), json!(123), json!([0x0000_a103, "bad"])] {
        platform.isla["scenario"]["instructions"] = instructions;
        assert!(generate(&sample, &platform, EntryMode::Mprv).is_err());
    }

    platform.isla["scenario"].as_object_mut().unwrap().remove("instructions");
    sample.pre_registers.get_mut("$instruction").unwrap()["value"]["struct"]["tuple#%bv12_%bv5_%bv5_%bool_%i644"] =
        json!({"i64":"16"});
    assert!(generate(&sample, &platform, EntryMode::Mprv).unwrap_err().contains("LOAD 仅支持"));
}

#[test]
fn x0_base_register_has_zero_effective_address() {
    let (mut sample, _, _) = load("sv39-load-1");
    let fields = &mut sample.pre_registers.get_mut("$instruction").unwrap()["value"]["struct"];
    fields["tuple#%bv12_%bv5_%bv5_%bool_%i640"] = json!({"bits":"000000000000"});
    fields["tuple#%bv12_%bv5_%bv5_%bool_%i641"] = json!({"bits":"00000"});
    fields["tuple#%bv12_%bv5_%bv5_%bool_%i642"] = json!({"bits":"00101"});
    fields["tuple#%bv12_%bv5_%bv5_%bool_%i643"] = json!({"bool":false});
    fields["tuple#%bv12_%bv5_%bv5_%bool_%i644"] = json!({"i64":"1"});
    let instruction = sample::instruction(&sample).unwrap();
    assert_eq!(instruction.word, 0x0000_0283);
    assert_eq!(instruction.base, 0);
    assert_eq!(instruction.effective_address(&BTreeMap::new()).unwrap(), 0);
}

#[test]
fn compiler_and_entry_mode_options_can_be_overridden() {
    let mut options = getopts::Options::new();
    options.optopt("", "testcase-compiler", "编译器", "路径");
    options.optopt("", "testcase-entry-mode", "入口模式", "模式");
    let matches = options
        .parse(["--testcase-compiler", "/usr/bin/riscv64-unknown-elf-gcc", "--testcase-entry-mode", "s"])
        .unwrap();
    let parsed = TestcaseOptions::parse(&matches).unwrap();
    assert_eq!(parsed.entry_mode, EntryMode::S);
    let (sample, platform, _) = load("sv39-load-1");
    let output = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/testcase-l1/option-override");
    let built = build_case(&sample, &platform, &parsed, &output).unwrap();
    assert_eq!(built.build_command[0], "/usr/bin/riscv64-unknown-elf-gcc");
    assert!(built.symbols.contains_key("s_entry"));
    assert!(TestcaseOptions::parse(&options.parse(["--testcase-entry-mode", "bad"]).unwrap()).is_err());
}

#[test]
fn rejects_s_fetch_mapping_that_overwrites_sample_memory() {
    let (mut sample, platform, _) = load("sv39-load-1");
    let satp = sample::bits(&sample.pre_registers["satp"], 64).unwrap();
    let address = ((satp & ((1 << 44) - 1)) << 12) + 16;
    for offset in 0..8 {
        let cell = isla_lib::executor::samples::MemoryCell { address: address + offset, value: Some(0), bytes: 1 };
        sample.pre_memory.push(cell.clone());
        sample.post_memory.push(cell);
    }
    assert!(generate(&sample, &platform, EntryMode::S).unwrap_err().contains("取指映射与样本或诱饵重叠"));
}

#[test]
fn rejects_store_without_concrete_source_and_honors_platform_window() {
    let (mut sample, mut platform, _) = load("sv39-store-1");
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    let source = format!("x{}", generated.riscv().instruction.register);
    assert_ne!(source, "x0");
    let value = sample.pre_registers.remove(&source).unwrap();
    assert!(generate(&sample, &platform, EntryMode::Mprv).is_err());
    sample.pre_registers.insert(source, value);
    platform.harness.reserved[1] = 0x8008_0000;
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert!(generated.linker.contains("0x80080000"));
}

#[test]
fn distinguishes_memory_outside_common_ram_from_other_invalid_samples() {
    let (mut sample, platform, _) = load("sv39-store-1");
    sample.pre_memory[0].address = 0x800_0000_0000;
    assert!(matches!(
        Riscv64Isa::with_replay(platform.clone(), EntryMode::Mprv).lower(&sample),
        Err(crate::isarch::isa::LowerError::OutsideCommonRam(0x800_0000_0000))
    ));
    assert_eq!(
        generate(&sample, &platform, EntryMode::Mprv).unwrap_err(),
        "访存地址 0x80000000000 不在两侧共同 RAM 区域"
    );
}

#[test]
fn rejects_nonleaf_pte_that_points_to_device_memory() {
    use crate::isarch::target::RiscvPte;

    let (mut sample, platform, _) = load("sv39-load-1");
    let root = sample::bits(&sample.pre_registers["satp"], 64).unwrap() & ((1 << 44) - 1);
    let root = root << 12;
    let nonleaf = RiscvPte::new(0x0200_0000 >> 12, 1).bits;
    for memory in [&mut sample.pre_memory, &mut sample.post_memory] {
        for (offset, byte) in nonleaf.to_le_bytes().into_iter().enumerate() {
            let cell = memory.iter_mut().find(|cell| cell.address == root + offset as u64).unwrap();
            cell.value = Some(byte);
        }
    }

    let Err(error) = Riscv64Isa::with_replay(platform.clone(), EntryMode::Mprv).lower(&sample) else {
        panic!("非叶 PTE 指向 device 区仍能生成用例");
    };
    assert!(matches!(error, crate::isarch::isa::LowerError::OutsideCommonRam(0x0200_0800)));
}

fn load_with_leaf_mapping(pa: u64, level: usize, flags: u64, exception: Option<&str>) -> (Sample, Platform) {
    use crate::isarch::target::RiscvPte;
    use isla_lib::executor::samples::MemoryCell;

    let (mut sample, mut platform, _) = load("sv39-load-1");
    let page_mask = (1u64 << (12 + 9 * level)) - 1;
    let va = 0x2000_0000 | (pa & page_mask);
    let va_bits = json!({"bits": format!("{va:064b}")});
    sample.pre_registers.insert("x1".into(), va_bits.clone());
    sample.post_registers.insert("x1".into(), va_bits.clone());
    platform.isla["scenario"]["va"] = json!(va);
    if let Some(exception) = exception {
        sample.result = json!({"ctor": "Memory_Exception", "value": {"struct": {
            "tuple#%bv64_%union zExceptionType0": va_bits,
            "tuple#%bv64_%union zExceptionType1": {"ctor": exception, "value": {"unit": true}},
        }}});
        sample.post_registers.insert("x2".into(), sample.pre_registers["x2"].clone());
    }

    let leaf = RiscvPte::new((pa & !page_mask) >> 12, flags).bits;
    let middle_table = 0x8010_0000;
    let bottom_table = 0x8010_1000;
    let middle_address = sample::pte_address(middle_table, va, 1);
    for memory in [&mut sample.pre_memory, &mut sample.post_memory] {
        // 保留根页表项和 RAM 正常用例的数据字。设备和空洞地址只由页表译址得到。
        memory.retain(|cell| cell.address & !7 == 0x8020_0000 || cell.address & !7 == pa);
        let mut ptes = vec![(middle_address, leaf)];
        if level == 0 {
            ptes[0].1 = RiscvPte::new(bottom_table >> 12, 1).bits;
            ptes.push((sample::pte_address(bottom_table, va, 0), leaf));
        }
        for (address, pte) in ptes {
            for (offset, byte) in pte.to_le_bytes().into_iter().enumerate() {
                memory.push(MemoryCell { address: address + offset as u64, value: Some(byte), bytes: 1 });
            }
        }
    }
    (sample, platform)
}

#[test]
fn pmp_denied_first_page_table_entry_accepts_access_fault_without_pte_bytes() {
    let (mut sample, platform) = load_with_leaf_mapping(0x8240_0000, 0, 0x43, Some("E_Load_Access_Fault"));
    clear_pmp(&mut sample);
    let root = sample::bits(&sample.pre_registers["satp"], 64).unwrap() & ((1 << 44) - 1);
    let root = root << 12;
    for memory in [&mut sample.pre_memory, &mut sample.post_memory] {
        memory.retain(|cell| !(root..root + 8).contains(&cell.address));
    }

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.expected.cause, 5);
    assert!(generated.riscv().pte_addresses.is_empty());
}

#[test]
fn rejects_translated_device_addresses_without_memory_records() {
    for (pa, level, exception) in
        [(0x0200_0000, 0, None), (0x0200_1000, 0, Some("E_Load_Access_Fault")), (0x0200_4000, 1, None)]
    {
        let (sample, platform) = load_with_leaf_mapping(pa, level, 0x43, exception);
        assert!(platform.contains("device", pa));
        assert!(sample
            .pre_memory
            .iter()
            .chain(&sample.post_memory)
            .all(|cell| platform.contains("ram", cell.address & !7)));
        let Err(error) = Riscv64Isa::with_replay(platform.clone(), EntryMode::Mprv).lower(&sample) else {
            panic!("设备地址 {pa:#x} 仍能生成用例");
        };
        assert!(
            matches!(error, crate::isarch::isa::LowerError::OutsideCommonRam(address) if address == pa),
            "{pa:#x}: {error:?}"
        );
        assert_eq!(
            generate(&sample, &platform, EntryMode::Mprv).unwrap_err(),
            format!("访存地址 {pa:#x} 不在两侧共同 RAM 区域")
        );
    }
}

#[test]
fn accepts_translated_ram_holes_and_device_permission_faults() {
    for (pa, flags, exception, cause) in [
        (0x8240_0000, 0x43, None, 0),
        (0x3900_2000, 0x43, Some("E_Load_Access_Fault"), 5),
        (0x800_0000_0000, 0x43, Some("E_Load_Access_Fault"), 5),
        (0x0200_1000, 0x49, Some("E_Load_Page_Fault"), 13),
    ] {
        let (sample, platform) = load_with_leaf_mapping(pa, 0, flags, exception);
        let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
        assert_eq!(generated.expected.cause, cause, "{pa:#x}");
        assert_eq!(generated.riscv().pte_addresses.len(), 3, "{pa:#x}");
    }
}

#[test]
fn svnapot_64k_lw_uses_the_virtual_subpage_offset() {
    use crate::isarch::target::RiscvPte;
    use isla_lib::executor::samples::MemoryCell;

    const VA: u64 = 0x2000_3004;
    const PA_BASE: u64 = 0x8020_0000;
    const PA_SLOT: u64 = PA_BASE + 0x3000;
    const VALUE: u32 = 0x1122_3344;

    let (mut sample, mut platform, _) = load("sv39-load-1");
    set_scalar_instruction(&mut sample, Access::Load, 4, false);
    let va_bits = json!({"bits": format!("{VA:064b}")});
    sample.pre_registers.insert("x1".into(), va_bits.clone());
    sample.post_registers.insert("x1".into(), va_bits);
    sample.post_registers.insert("x2".into(), json!({"bits": format!("{:064b}", u64::from(VALUE))}));
    platform.isla["scenario"]["va"] = json!(VA);
    platform.isla["scenario"]["instructions"] = json!([0x0000_a103]);

    let middle_table = 0x8010_0000;
    let bottom_table = 0x8010_1000;
    let middle = RiscvPte::new(bottom_table >> 12, 1).bits;
    let leaf = RiscvPte::new((PA_BASE >> 12) + 8, 0x43).bits | (1 << 63);
    for memory in [&mut sample.pre_memory, &mut sample.post_memory] {
        memory.retain(|cell| cell.address & !7 == 0x8020_0000);
        for (address, pte) in
            [(sample::pte_address(middle_table, VA, 1), middle), (sample::pte_address(bottom_table, VA, 0), leaf)]
        {
            memory.extend(pte.to_le_bytes().into_iter().enumerate().map(|(offset, value)| MemoryCell {
                address: address + offset as u64,
                value: Some(value),
                bytes: 1,
            }));
        }
        memory.extend(VALUE.to_le_bytes().into_iter().enumerate().map(|(offset, value)| MemoryCell {
            address: PA_SLOT + 4 + offset as u64,
            value: Some(value),
            bytes: 1,
        }));
    }

    let word = generate(&sample, &platform, EntryMode::Mprv)
        .unwrap()
        .lowered
        .memory_writes
        .into_iter()
        .find(|word| word.address == PA_SLOT)
        .unwrap();
    assert_eq!(word.value, 0x1122_3344_5a5a_5a5a);
    assert_eq!(word.expected_value, 0x1122_3344_5a5a_5a5a);
}

fn set_scalar_instruction(sample: &mut Sample, access: Access, width: u64, unsigned: bool) {
    let (ctor, fields) = match access {
        Access::Load => (
            "LOAD",
            json!({
                "tuple#%bv12_%bv5_%bv5_%bool_%i640": {"bits":"000000000000"},
                "tuple#%bv12_%bv5_%bv5_%bool_%i641": {"bits":"00001"},
                "tuple#%bv12_%bv5_%bv5_%bool_%i642": {"bits":"00010"},
                "tuple#%bv12_%bv5_%bv5_%bool_%i643": {"bool":unsigned},
                "tuple#%bv12_%bv5_%bv5_%bool_%i644": {"i64":width.to_string()},
            }),
        ),
        Access::Store => (
            "STORE",
            json!({
                "tuple#%bv12_%bv5_%bv5_%i640": {"bits":"000000000000"},
                "tuple#%bv12_%bv5_%bv5_%i641": {"bits":"00010"},
                "tuple#%bv12_%bv5_%bv5_%i642": {"bits":"00001"},
                "tuple#%bv12_%bv5_%bv5_%i643": {"i64":width.to_string()},
            }),
        ),
        Access::Vector => unreachable!("此夹具仅构造标量访存样本"),
    };
    sample.pre_registers.insert("$instruction".into(), json!({"ctor":ctor,"value":{"struct":fields}}));
}

#[test]
fn parses_and_encodes_all_natural_scalar_memory_instructions() {
    for (mnemonic, access, width, unsigned, funct3) in [
        ("lb", Access::Load, 1, false, 0),
        ("lbu", Access::Load, 1, true, 4),
        ("lh", Access::Load, 2, false, 1),
        ("lhu", Access::Load, 2, true, 5),
        ("lw", Access::Load, 4, false, 2),
        ("lwu", Access::Load, 4, true, 6),
        ("ld", Access::Load, 8, false, 3),
        ("sb", Access::Store, 1, false, 0),
        ("sh", Access::Store, 2, false, 1),
        ("sw", Access::Store, 4, false, 2),
        ("sd", Access::Store, 8, false, 3),
    ] {
        let (mut sample, _, _) = load("sv39-load-1");
        set_scalar_instruction(&mut sample, access, width, unsigned);
        let instruction = sample::instruction(&sample).unwrap();
        assert_eq!(instruction.access, access, "{mnemonic}");
        assert_eq!(instruction.width, width, "{mnemonic}");
        assert_eq!(instruction.unsigned, unsigned, "{mnemonic}");
        assert_eq!(
            instruction.word,
            if access == Access::Load {
                ((funct3 as u32) << 12) | (1 << 15) | (2 << 7) | 3
            } else {
                ((funct3 as u32) << 12) | (1 << 15) | (2 << 20) | 0x23
            }
        );
        assert_eq!(instruction.assembly, format!("{mnemonic} x2, 0(x1)"));

        sample.pre_registers.remove("$instruction");
        sample.isa_state.insert("$instruction".into(), format!("{mnemonic} x2, 0(x1)"));
        let display = sample::instruction(&sample).unwrap();
        assert_eq!(display.word, instruction.word, "{mnemonic}");
        assert_eq!(display.width, width, "{mnemonic}");
        assert_eq!(display.unsigned, unsigned, "{mnemonic}");
    }
}

#[test]
fn natural_lw_and_sw_fill_the_rest_of_their_eight_byte_slots() {
    use isla_lib::executor::samples::MemoryCell;

    const VA: u64 = 0x2000_0004;
    const LOAD_PA_SLOT: u64 = 0x8240_0000;
    const STORE_PA_SLOT: u64 = 0x4671_2e00_000;
    let bytes = |slot: u64, value: u32| {
        value.to_le_bytes().into_iter().enumerate().map(move |(offset, value)| MemoryCell {
            address: slot + 4 + offset as u64,
            value: Some(value),
            bytes: 1,
        })
    };

    let (mut load_sample, mut load_platform, _) = load("sv39-load-1");
    set_scalar_instruction(&mut load_sample, Access::Load, 4, false);
    load_sample.pre_registers.insert("x1".into(), json!({"bits":format!("{VA:064b}")}));
    load_sample.post_registers.insert("x1".into(), json!({"bits":format!("{VA:064b}")}));
    load_sample.post_registers.insert("x2".into(), json!({"bits":format!("{:064b}", 0x1122_3344u64)}));
    load_platform.isla["scenario"]["va"] = json!(VA);
    load_platform.isla["scenario"]["instructions"] = json!([0x0000_a103]);
    for memory in [&mut load_sample.pre_memory, &mut load_sample.post_memory] {
        memory.retain(|cell| cell.address & !7 != LOAD_PA_SLOT);
        memory.extend(bytes(LOAD_PA_SLOT, 0x1122_3344));
    }
    let load_word = generate(&load_sample, &load_platform, EntryMode::Mprv)
        .unwrap()
        .lowered
        .memory_writes
        .into_iter()
        .find(|word| word.address == LOAD_PA_SLOT)
        .unwrap();
    assert_eq!(load_word.value, 0x1122_3344_5a5a_5a5a);
    assert_eq!(load_word.expected_value, 0x1122_3344_5a5a_5a5a);

    let (mut store_sample, mut store_platform, _) = load("sv39-store-1");
    set_scalar_instruction(&mut store_sample, Access::Store, 4, false);
    store_sample.pre_registers.insert("x1".into(), json!({"bits":format!("{VA:064b}")}));
    store_sample.post_registers.insert("x1".into(), json!({"bits":format!("{VA:064b}")}));
    store_sample.pre_registers.insert("x2".into(), json!({"bits":format!("{:064b}", 0xdead_beefu64)}));
    store_platform.isla["scenario"]["va"] = json!(VA);
    store_platform.isla["scenario"]["instructions"] = json!([0x0020_a023]);
    for memory in [&mut store_sample.pre_memory, &mut store_sample.post_memory] {
        memory.retain(|cell| cell.address & !7 != STORE_PA_SLOT);
    }
    store_sample.pre_memory.extend(bytes(STORE_PA_SLOT, 0xdead_beef).map(|mut cell| {
        cell.value = None;
        cell
    }));
    store_sample.post_memory.extend(bytes(STORE_PA_SLOT, 0xdead_beef));
    let store_word = generate(&store_sample, &store_platform, EntryMode::Mprv)
        .unwrap()
        .lowered
        .memory_writes
        .into_iter()
        .find(|word| word.address == STORE_PA_SLOT)
        .unwrap();
    assert_eq!(store_word.value, 0x2152_4110_5a5a_5a5a);
    assert_eq!(store_word.expected_value, 0xdead_beef_5a5a_5a5a);
}

#[test]
fn unaligned_lw_and_sw_fill_every_crossed_eight_byte_slot() {
    use isla_lib::executor::samples::MemoryCell;

    const PA: u64 = 0x8240_0006;
    let memory_cell = |address, value| MemoryCell { address, value: Some(value), bytes: 1 };

    let (mut load_sample, mut load_platform) = load_with_leaf_mapping(PA, 0, 0x43, None);
    set_scalar_instruction(&mut load_sample, Access::Load, 4, false);
    load_sample.post_registers.insert("x2".into(), json!({"bits":format!("{:064b}", 0x4433_2211u64)}));
    load_platform.isla["scenario"]["instructions"] = json!([0x0000_a103]);
    for memory in [&mut load_sample.pre_memory, &mut load_sample.post_memory] {
        memory.extend(
            [0x11, 0x22, 0x33, 0x44]
                .into_iter()
                .enumerate()
                .map(|(offset, value)| memory_cell(PA + offset as u64, value)),
        );
    }
    let load = generate(&load_sample, &load_platform, EntryMode::Mprv).unwrap();
    assert_eq!(load.expected.cause, 0);
    assert!(load.memory_writes.contains(&Word {
        address: PA & !7,
        value: 0x2211_5a5a_5a5a_5a5a,
        expected_value: 0x2211_5a5a_5a5a_5a5a,
    }));
    assert!(load.memory_writes.contains(&Word {
        address: (PA & !7) + 8,
        value: 0x5a5a_5a5a_5a5a_4433,
        expected_value: 0x5a5a_5a5a_5a5a_4433,
    }));

    let (mut store_sample, mut store_platform) = load_with_leaf_mapping(PA, 0, 0x43, None);
    set_scalar_instruction(&mut store_sample, Access::Store, 4, false);
    store_sample.pre_registers.insert("x2".into(), json!({"bits":format!("{:064b}", 0xdead_beefu64)}));
    store_platform.isla["scenario"]["instructions"] = json!([0x0020_a023]);
    for (memory, known) in [(&mut store_sample.pre_memory, false), (&mut store_sample.post_memory, true)] {
        memory.extend(0xdead_beefu32.to_le_bytes().into_iter().enumerate().map(|(offset, value)| MemoryCell {
            address: PA + offset as u64,
            value: known.then_some(value),
            bytes: 1,
        }));
    }
    let store = generate(&store_sample, &store_platform, EntryMode::Mprv).unwrap();
    assert_eq!(store.expected.cause, 0);
    assert!(store.memory_writes.contains(&Word {
        address: PA & !7,
        value: 0x4110_5a5a_5a5a_5a5a,
        expected_value: 0xbeef_5a5a_5a5a_5a5a,
    }));
    assert!(store.memory_writes.contains(&Word {
        address: (PA & !7) + 8,
        value: 0x5a5a_5a5a_5a5a_2152,
        expected_value: 0x5a5a_5a5a_5a5a_dead,
    }));
}

#[test]
fn unaligned_lw_accepts_address_access_and_page_fault_samples() {
    const PA: u64 = 0x8240_0006;
    for (exception, cause) in [("E_Load_Addr_Align", 4), ("E_Load_Access_Fault", 5), ("E_Load_Page_Fault", 13)] {
        let (mut sample, mut platform) = load_with_leaf_mapping(PA, 0, 0x43, Some(exception));
        set_scalar_instruction(&mut sample, Access::Load, 4, false);
        platform.isla["scenario"]["instructions"] = json!([0x0000_a103]);
        let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
        assert_eq!(generated.expected.cause, cause, "{exception}");
    }
}

#[test]
fn alignment_fault_needs_no_pte_bytes_and_accepts_subaccess_tval() {
    let (mut sample, mut platform) = load_with_leaf_mapping(0x8240_0002, 0, 0x43, Some("E_Load_Addr_Align"));
    set_scalar_instruction(&mut sample, Access::Load, 4, false);
    platform.isla["scenario"]["instructions"] = json!([0x0000_a103]);
    let tval = 0x2000_0003u64;
    sample.result["value"]["struct"]["tuple#%bv64_%union zExceptionType0"] = json!({"bits": format!("{tval:064b}")});
    sample.pre_memory.clear();
    sample.post_memory.clear();

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.expected.cause, 4);
    assert_eq!(generated.expected.tval, tval);
    assert!(generated.riscv().pte_addresses.is_empty());
    assert!(generated.memory_writes.is_empty());
}

#[test]
fn natural_alignment_fault_requires_the_effective_address_as_tval() {
    let (mut sample, mut platform) = load_with_leaf_mapping(0x8240_0000, 0, 0x43, Some("E_Load_Addr_Align"));
    set_scalar_instruction(&mut sample, Access::Load, 4, false);
    platform.isla["scenario"]["instructions"] = json!([0x0000_a103]);
    let va = sample::instruction(&sample).unwrap().effective_address(&sample.pre_registers).unwrap();
    sample.result["value"]["struct"]["tuple#%bv64_%union zExceptionType0"] =
        json!({"bits": format!("{:064b}", va + 1)});

    assert!(generate(&sample, &platform, EntryMode::Mprv).unwrap_err().contains("异常地址"));
}

#[test]
fn unaligned_alignment_fault_accepts_wrapped_subaccess_tval() {
    let (mut sample, mut platform) = load_with_leaf_mapping(0x8240_0000, 0, 0x43, Some("E_Load_Addr_Align"));
    set_scalar_instruction(&mut sample, Access::Load, 2, false);
    sample.pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", u64::MAX)}));
    sample.post_registers.insert("x1".into(), json!({"bits": format!("{:064b}", u64::MAX)}));
    sample.pre_memory.clear();
    sample.post_memory.clear();
    platform.isla["scenario"]["va"] = json!(u64::MAX);
    platform.isla["scenario"]["instructions"] = json!([0x0000_9103]);
    sample.result["value"]["struct"]["tuple#%bv64_%union zExceptionType0"] = json!({"bits": format!("{:064b}", 0)});

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.expected.tval, 0);
}

#[test]
fn exceptional_store_accepts_unknown_prewrite_bytes() {
    let (mut sample, mut platform, golden) = load("sv48-store-0");
    let va = sample::instruction(&sample).unwrap().effective_address(&sample.pre_registers).unwrap();
    sample.result = json!({"ctor":"Memory_Exception","value":{"struct":{
        "tuple#%bv64_%union zExceptionType0":{"bits":format!("{va:064b}")},
        "tuple#%bv64_%union zExceptionType1":{"ctor":"E_SAMO_Access_Fault","value":{"unit":true}}
    }}});
    let ptes: Vec<u64> = serde_json::from_value(golden["pte_addresses"].clone()).unwrap();
    for cell in &mut sample.pre_memory {
        if !ptes.contains(&(cell.address & !7)) {
            cell.value = None;
        }
    }
    assert!(sample.pre_memory.iter().any(|cell| cell.value.is_none()));
    platform.isla["scenario"].as_object_mut().unwrap().remove("instructions");

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.expected.cause, 7);
    assert!(generated.memory_writes.contains(&Word { address: 0x8010_0000, value: u64::MAX, expected_value: 0 }));
}

#[test]
fn exceptional_cross_page_store_fills_the_rest_of_a_partially_written_slot() {
    use isla_lib::executor::samples::MemoryCell;

    const VA: u64 = 0x2000_0ffc;
    const PA: u64 = 0x8240_0ffc;
    let (mut sample, mut platform) = load_with_leaf_mapping(PA, 0, 0x43, Some("E_SAMO_Access_Fault"));
    set_scalar_instruction(&mut sample, Access::Store, 8, false);
    sample.pre_registers.insert("x2".into(), json!({"bits": format!("{:064b}", 0x2211u64)}));
    platform.isla["scenario"]["instructions"] = json!([0x0020_b023]);
    for (memory, known) in [(&mut sample.pre_memory, false), (&mut sample.post_memory, true)] {
        memory.retain(|cell| cell.address & !7 != PA & !7);
        memory.extend([0x11, 0x22].into_iter().enumerate().map(|(offset, value)| MemoryCell {
            address: PA + offset as u64,
            value: known.then_some(value),
            bytes: 1,
        }));
    }

    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.expected.tval, VA);
    assert!(generated.memory_writes.contains(&Word {
        address: PA & !7,
        value: 0x5a5a_ddee_5a5a_5a5a,
        expected_value: 0x5a5a_2211_5a5a_5a5a,
    }));
}

#[test]
fn page_walk_does_not_initialize_an_adjacent_pte_decoy_slot() {
    let (sample, platform, _) = load("sv39-load-1");
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();

    for &address in &generated.riscv().pte_addresses {
        let adjacent = address + 8;
        assert!(
            !generated.memory_writes.iter().any(|word| word.address == adjacent && word.value == 0xa55a_a55a_a55a_a55a),
            "页表项 {address:#x} 的相邻槽不应被注入诱饵"
        );
    }
}

#[test]
fn unaligned_cross_page_access_recovers_both_page_table_paths_and_rejects_device_page() {
    use crate::isarch::target::RiscvPte;
    use isla_lib::executor::samples::MemoryCell;

    const VA: u64 = 0x2000_0ffc;
    const FIRST_PA: u64 = 0x8240_0ffc;
    const SECOND_PA: u64 = 0x8240_1000;
    const BOTTOM_TABLE: u64 = 0x8010_1000;
    let memory_cell = |address, value| MemoryCell { address, value: Some(value), bytes: 1 };
    let add_leaf = |memory: &mut Vec<MemoryCell>, va: u64, pa: u64| {
        let leaf = RiscvPte::new((pa & !0xfff) >> 12, 0x43).bits;
        memory.extend(leaf.to_le_bytes().into_iter().enumerate().map(|(offset, value)| MemoryCell {
            address: sample::pte_address(BOTTOM_TABLE, va, 0) + offset as u64,
            value: Some(value),
            bytes: 1,
        }));
    };

    let (mut load_sample, mut load_platform) = load_with_leaf_mapping(FIRST_PA, 0, 0x43, None);
    set_scalar_instruction(&mut load_sample, Access::Load, 8, false);
    load_sample.post_registers.insert("x2".into(), json!({"bits":format!("{:064b}", 0x8877_6655_4433_2211u64)}));
    load_platform.isla["scenario"]["instructions"] = json!([0x0000_b103]);
    for memory in [&mut load_sample.pre_memory, &mut load_sample.post_memory] {
        add_leaf(memory, VA + 4, SECOND_PA);
        memory.extend(
            [0x11, 0x22, 0x33, 0x44]
                .into_iter()
                .enumerate()
                .map(|(offset, value)| memory_cell(FIRST_PA + offset as u64, value)),
        );
        memory.extend(
            [0x55, 0x66, 0x77, 0x88]
                .into_iter()
                .enumerate()
                .map(|(offset, value)| memory_cell(SECOND_PA + offset as u64, value)),
        );
    }
    let load = generate(&load_sample, &load_platform, EntryMode::Mprv).unwrap();
    assert_eq!(load.expected.cause, 0);
    assert!(load.riscv().pte_addresses.contains(&sample::pte_address(BOTTOM_TABLE, VA, 0)));
    assert!(load.riscv().pte_addresses.contains(&sample::pte_address(BOTTOM_TABLE, VA + 4, 0)));

    let (mut store_sample, mut store_platform) = load_with_leaf_mapping(FIRST_PA, 0, 0x43, None);
    set_scalar_instruction(&mut store_sample, Access::Store, 8, false);
    store_sample.pre_registers.insert("x2".into(), json!({"bits":format!("{:064b}", 0x8877_6655_4433_2211u64)}));
    store_platform.isla["scenario"]["instructions"] = json!([0x0020_b023]);
    for memory in [&mut store_sample.pre_memory, &mut store_sample.post_memory] {
        add_leaf(memory, VA + 4, 0x0200_1000);
    }
    assert!(matches!(
        Riscv64Isa::with_replay(store_platform.clone(), EntryMode::Mprv).lower(&store_sample),
        Err(crate::isarch::isa::LowerError::OutsideCommonRam(0x0200_1000))
    ));
}

#[test]
fn cross_page_faults_stop_at_the_faulting_segment_and_deduplicate_shared_ptes() {
    use crate::isarch::target::RiscvPte;

    const VA: u64 = 0x2000_0ffc;
    const FIRST_PA: u64 = 0x8240_0ffc;
    const BOTTOM_TABLE: u64 = 0x8010_1000;
    let set_pte = |memory: &mut Vec<isla_lib::executor::samples::MemoryCell>, address: u64, value: u64| {
        for (offset, byte) in value.to_le_bytes().into_iter().enumerate() {
            memory.iter_mut().find(|cell| cell.address == address + offset as u64).unwrap().value = Some(byte);
        }
    };
    let add_leaf = |memory: &mut Vec<isla_lib::executor::samples::MemoryCell>, va: u64, pa: u64| {
        let value = RiscvPte::new((pa & !0xfff) >> 12, 0x43).bits;
        memory.extend(value.to_le_bytes().into_iter().enumerate().map(|(offset, byte)| {
            isla_lib::executor::samples::MemoryCell {
                address: sample::pte_address(BOTTOM_TABLE, va, 0) + offset as u64,
                value: Some(byte),
                bytes: 1,
            }
        }));
    };
    let page_fault = |tval| {
        json!({"ctor":"Memory_Exception","value":{"struct":{
            "tuple#%bv64_%union zExceptionType0":{"bits":format!("{tval:064b}")},
            "tuple#%bv64_%union zExceptionType1":{"ctor":"E_Load_Page_Fault","value":{"unit":true}}
        }}})
    };

    // 首叶无效时，尾页恰好映射到 device 也不应影响样本接受。
    let (mut first_fault, first_platform) = load_with_leaf_mapping(FIRST_PA, 0, 0x43, Some("E_Load_Page_Fault"));
    set_scalar_instruction(&mut first_fault, Access::Load, 8, false);
    first_fault.result = page_fault(VA);
    for memory in [&mut first_fault.pre_memory, &mut first_fault.post_memory] {
        add_leaf(memory, VA + 4, 0x0200_1000);
        set_pte(memory, sample::pte_address(BOTTOM_TABLE, VA, 0), 0);
    }
    let generated = generate(&first_fault, &first_platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.expected.tval, VA);
    assert!(!generated.riscv().pte_addresses.contains(&sample::pte_address(BOTTOM_TABLE, VA + 4, 0)));

    // 第一页中的子访问地址同样必须停止遍历，不能索取尾页的设备映射。
    let (mut first_subaccess_fault, first_subaccess_platform) =
        load_with_leaf_mapping(FIRST_PA, 0, 0x43, Some("E_Load_Page_Fault"));
    set_scalar_instruction(&mut first_subaccess_fault, Access::Load, 8, false);
    first_subaccess_fault.result = page_fault(VA + 1);
    for memory in [&mut first_subaccess_fault.pre_memory, &mut first_subaccess_fault.post_memory] {
        add_leaf(memory, VA + 4, 0x0200_1000);
        set_pte(memory, sample::pte_address(BOTTOM_TABLE, VA, 0), 0);
    }
    let generated = generate(&first_subaccess_fault, &first_subaccess_platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.expected.tval, VA + 1);
    assert!(!generated.riscv().pte_addresses.contains(&sample::pte_address(BOTTOM_TABLE, VA + 4, 0)));

    // 尾页故障的 tval 是尾页起始地址，且两页共用的上层 PTE 只保留一次。
    let (mut second_fault, second_platform) = load_with_leaf_mapping(FIRST_PA, 0, 0x43, Some("E_Load_Page_Fault"));
    set_scalar_instruction(&mut second_fault, Access::Load, 8, false);
    second_fault.result = page_fault(VA + 4);
    for memory in [&mut second_fault.pre_memory, &mut second_fault.post_memory] {
        add_leaf(memory, VA + 4, 0x8240_1000);
        set_pte(memory, sample::pte_address(BOTTOM_TABLE, VA + 4, 0), 0);
    }
    let generated = generate(&second_fault, &second_platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.expected.tval, VA + 4);
    assert_eq!(generated.riscv().pte_addresses.len(), 4);
    assert_eq!(
        generated
            .riscv()
            .pte_addresses
            .iter()
            .filter(|&&address| address == generated.riscv().pte_addresses[0])
            .count(),
        1
    );
    assert_eq!(
        generated
            .riscv()
            .pte_addresses
            .iter()
            .filter(|&&address| address == generated.riscv().pte_addresses[1])
            .count(),
        1
    );
}

#[test]
fn rejects_locked_pmp_entry_wrapping_harness_after_address_bits_mask() {
    let (mut sample, mut platform, _) = load("sv39-load-1");
    platform.pmp.entries = 16;
    platform.pmp.address_bits = 46;
    platform.pmp.grain = 10;
    let mut cfgs = vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 16];
    let mut addrs = vec![json!({"bits": format!("{:064b}", 0u64)}); 16];
    // L=1, A=NAPOT, R/W/X=0；低 46 位叠加 grain=10 后全为 1，硬件截断后覆盖整个物理地址空间。
    cfgs[0] = json!({"struct": {"bits": {"bits": format!("{:08b}", 0x98u8)}}});
    addrs[0] = json!({"bits": format!("{:064b}", 0x3dff_ffff_ffff_ff54u64)});
    sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector": cfgs}));
    sample.pre_registers.insert("pmpaddr_n".into(), json!({"vector": addrs}));
    let err = generate(&sample, &platform, EntryMode::Mprv).unwrap_err();
    assert_eq!(
        err.to_string(),
        "锁定(L=1)的 PMP 条目禁止 M 态测试桩取指或读初值表（原因：L=1 对 M 态同样生效，缺少 R/X 会在进入 payload 前锁死测试桩并制造假差分失败）"
    );

    // L=1, A=NAPOT, X=1 但 R=0：即使允许取指，也会拦截测试桩读取 initial_registers，必须拒绝。
    cfgs[0] = json!({"struct": {"bits": {"bits": format!("{:08b}", 0x9cu8)}}});
    sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector": cfgs}));
    let err = generate(&sample, &platform, EntryMode::Mprv).unwrap_err();
    assert_eq!(
        err.to_string(),
        "锁定(L=1)的 PMP 条目禁止 M 态测试桩取指或读初值表（原因：L=1 对 M 态同样生效，缺少 R/X 会在进入 payload 前锁死测试桩并制造假差分失败）"
    );
}

#[test]
fn clears_unmodeled_mstatus_mdt_and_sdt_bits_on_replay() {
    let (mut sample, mut platform, _) = load("sv39-load-1");
    let raw_status = (1u64 << 42) | (1u64 << 24) | (1u64 << 19) | (1u64 << 18);
    sample.pre_registers.get_mut("mstatus").unwrap()["struct"]["bits"] = json!({"bits": format!("{raw_status:064b}")});
    platform.csr_init["mstatus_mask"] = json!(0);
    platform.csr_init["mstatus_value"] = json!(0);
    platform.isla["scenario"]["mstatus_mask"] = json!(0);
    platform.isla["scenario"]["mstatus_value"] = json!(0);
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    assert_eq!(generated.riscv().status & ((1u64 << 42) | (1u64 << 24)), 0);
    assert_eq!(generated.riscv().status & ((1u64 << 19) | (1u64 << 18)), (1u64 << 19) | (1u64 << 18));
}

#[test]
fn rejects_locked_pmp_entry_exposed_after_clearing_unlocked_entry() {
    let (mut sample, mut platform, _) = load("sv39-load-1");
    platform.pmp.entries = 16;
    platform.pmp.address_bits = 46;
    platform.pmp.grain = 10;
    let mut cfgs = vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 16];
    let mut addrs = vec![json!({"bits": format!("{:064b}", 0u64)}); 16];
    // pmp8: L=0, A=NAPOT 全空间 R/W/X（payload 时遮住 pmp9，但 trap_handler pmp_clear 会将其清零）；
    // pmp9: L=1, A=NAPOT 全空间 RWX=0（pmp_clear 后暴露并锁死 trap_handler 代码页）。
    cfgs[8] = json!({"struct": {"bits": {"bits": format!("{:08b}", 0x1fu8)}}});
    addrs[8] = json!({"bits": format!("{:064b}", 0x3fff_ffff_ffffu64)});
    cfgs[9] = json!({"struct": {"bits": {"bits": format!("{:08b}", 0x98u8)}}});
    addrs[9] = json!({"bits": format!("{:064b}", 0x3fff_ffff_ffffu64)});
    sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector": cfgs}));
    sample.pre_registers.insert("pmpaddr_n".into(), json!({"vector": addrs}));
    let err = generate(&sample, &platform, EntryMode::Mprv).unwrap_err();
    assert_eq!(
        err.to_string(),
        "锁定(L=1)的 PMP 条目禁止 M 态测试桩取指或读初值表（原因：L=1 对 M 态同样生效，缺少 R/X 会在进入 payload 前锁死测试桩并制造假差分失败）"
    );
}
