//! 香山测试用例、差分报告和配置的黄金回归。
use super::platform::{
    runners::{build_elf, xiangshan::XiangShanRunner, BuildTools, PlatformRunner},
    CliOverrides, PlatformConfig,
};
use crate::isarch::isa::{riscv::Riscv64Isa, ExpectedOutcome, SampleCodec};
use isla_lib::executor::samples::Sample;
use serde::{de::DeserializeOwned, Deserialize};
use serde_json::{json, Value};
use std::{
    fs::File,
    path::{Path, PathBuf},
    sync::Arc,
};

mod reports;

#[derive(Deserialize)]
struct Fixture {
    name: String,
}

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/testcase_fixtures")
}

fn read_json<T: DeserializeOwned>(path: &Path) -> T {
    serde_json::from_reader(File::open(path).unwrap_or_else(|error| panic!("打开 {} 失败：{error}", path.display())))
        .unwrap_or_else(|error| panic!("解析 {} 失败：{error}", path.display()))
}

pub(super) fn certify_fixture(sample: &mut Sample, word: u32) {
    complete_fixture(sample, word);
    // 正向用例显式提供覆盖 DRAM 的 TOR 上下界，原始历史输入另行验证拒绝。
    let mut addresses = vec![json!({"bits":"0".repeat(64)}); 64];
    let mut configs = vec![json!({"struct":{"bits":{"bits":"00000000"}}}); 64];
    addresses[0]["bits"] = json!(format!("{:064b}", 0x8000_0000u64 >> 2));
    addresses[1]["bits"] = json!(format!("{:064b}", 0x800_0000_0000u64 >> 2));
    configs[1]["struct"]["bits"]["bits"] = json!("00001111");
    sample.pre_registers.insert("pmpaddr_n".into(), json!({"vector":addresses}));
    sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector":configs}));
}

fn complete_fixture(sample: &mut Sample, word: u32) {
    let bits = |value: u64| json!({"bits":format!("{value:064b}")});
    // 历史夹具记录了经核对的机器码及后态。按新版样本协议补齐边界和检查清单。
    sample.pre_registers.insert("$encoding".into(), json!({"bits":format!("{word:032b}")}));
    sample.pre_registers.insert("PC".into(), bits(0x80001000));
    sample.pre_registers.insert("nextPC".into(), bits(0x80001004));
    sample.post_registers.insert("nextPC".into(), bits(0x80001004));
    sample.post_registers.insert("cur_privilege".into(), sample.pre_registers["cur_privilege"].clone());
    for (pre, post) in sample.pre_memory.iter().zip(&sample.post_memory) {
        assert_eq!(pre.address, post.address);
        if pre.value != post.value {
            sample.checks.written_memory.insert(pre.address);
        }
    }
}

#[test]
fn golden_codegen_matches_all_20_fixtures() {
    let manifest: Vec<Fixture> = read_json(&fixtures().join("manifest.json"));
    let golden: Vec<Value> = read_json(&fixtures().join("golden_codegen.json"));
    assert_eq!((manifest.len(), golden.len()), (20, 20));
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
    let config = Arc::new(PlatformConfig::load(&path, None).unwrap().unwrap());
    let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let isa = Riscv64Isa::with_replay(replay);
    let runner = XiangShanRunner::new(config, &CliOverrides::default()).unwrap();
    for (fixture, expected) in manifest.iter().zip(golden) {
        let name = &fixture.name;
        let mut sample: Sample = read_json(&fixtures().join(name).join("sample.json"));
        let word = expected["instruction"]["word"].as_u64().unwrap() as u32;
        complete_fixture(&mut sample, word);
        assert_eq!(isa.generate_case(&sample).unwrap_err().to_string(), "pmpaddr0 超出 46 位");
        certify_fixture(&mut sample, word);
        if expected["expected"]["rd"].is_u64() {
            if expected["expected"]["cause"] == 0 {
                sample.checks.written_registers.insert("x2".into());
            } else {
                sample.checks.preserved_registers.insert("x2".into());
            }
        }
        let case = isa.generate_case(&sample).unwrap_or_else(|error| panic!("生成 {name} 失败：{error}"));
        assert_eq!(case.instruction_bytes, word.to_le_bytes(), "{name} 机器码");
        assert_eq!(case.riscv().satp, expected["satp"].as_u64().unwrap(), "{name} satp");
        assert_eq!(case.riscv().menvcfg, expected["menvcfg"].as_u64().unwrap(), "{name} menvcfg");
        assert_eq!(json!(case.memory_writes), expected["writes"], "{name} 内存");
        assert_eq!(json!(case.riscv().pte_addresses), expected["pte_addresses"], "{name} PTE 地址");
        let actual = match case.expected {
            ExpectedOutcome::Retired { next_pc, post_privilege, .. } => {
                assert_eq!(next_pc, 0x80001004);
                assert_eq!(json!(post_privilege), sample.pre_registers["cur_privilege"]["enum"]);
                (0, 0)
            }
            ExpectedOutcome::SyncTrap { cause, tval: Some(tval), .. } => (cause, tval),
            ref outcome => panic!("{name} 意外结局 {outcome:?}"),
        };
        assert_eq!(json!(actual), json!([expected["expected"]["cause"], expected["expected"]["tval"]]), "{name}");
        let prepared = runner.emit_case(&case).unwrap();
        let line = format!("payload_ins:\n    .4byte {word:#010x} # {}\nafter_test:", case.display_comment);
        assert!(prepared.assembly.contains(&line), "{name} 载荷");
        if let Some(rd) = expected["expected"]["rd"].as_u64() {
            assert!(prepared
                .assembly
                .contains(&format!("    ld t1, 16(t0)\n    li t2, {rd:#x}\n    bne t1, t2, fail_rd")));
        }
    }
}

fn load_config(name: &str) -> isla_lib::config::LoadedConfig<isla_lib::bitvector::b64::B64> {
    use isla_lib::{
        bitvector::b64::B64,
        ir::{IRTypeInfo, Symtab},
        zencode,
    };
    use sha2::{Digest, Sha256};

    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs").join(name);
    let merged = isla_lib::config::read_merged_config(&path).unwrap();
    // 用最小符号表走 -C 的加载入口，涵盖缺省寄存器和符号寄存器声明。
    let symbols: Vec<_> = ["PC", "bits", "sail_barrier", "Machine", "Supervisor", "User"]
        .into_iter()
        .chain(merged["registers"]["defaults"].as_table().unwrap().keys().map(String::as_str))
        .chain(
            merged
                .get("symbolic_registers")
                .and_then(toml::Value::as_table)
                .into_iter()
                .flat_map(|table| table.keys().map(String::as_str)),
        )
        .map(zencode::encode)
        .collect();
    let mut symtab = Symtab::new();
    for symbol in &symbols {
        symtab.intern(symbol);
    }
    let types = IRTypeInfo::new::<B64>(&[]);
    let loaded = crate::model_config::load(&mut Sha256::new(), path, None, &symtab, &types, &[]).unwrap();
    assert_eq!(loaded.merged, merged, "{name} 的合并配置");
    loaded
}

#[test]
fn fuzz_platform_configs_set_a_concrete_64_bit_pc() {
    use isla_lib::{bitvector::BV, ir::Val};

    for name in ["riscv64_xiangshan.toml", "riscv64_ara.toml"] {
        let loaded = load_config(name);
        let harness = &loaded.merged["platform"]["harness"];
        assert_eq!(harness["payload_addr"].as_str(), Some("0x80001000"), "{name}");
        assert_eq!(loaded.merged["registers"]["defaults"]["PC"].as_str(), Some("0x0000000080001000"), "{name}");
        assert!(
            matches!(
                loaded.isa.default_registers.get(&loaded.isa.pc),
                Some(Val::Bits(bits)) if bits.len() == 64 && bits.lower_u64() == 0x8000_1000
            ),
            "{name} 的 PC 必须加载为 64 位位向量"
        );
    }
}

#[test]
fn golden_legacy_platform_configs_parse_without_platform_section() {
    use crate::isarch::target::riscv::{pma::PmaSize, RiscvPlatformConfig};

    let fullsym = load_config("riscv64_xiangshan_fullsym.toml");
    assert!(fullsym.merged.get("platform").is_none());
    let raw_regions = fullsym.merged["pma_regions"].as_array().unwrap();
    assert_eq!(raw_regions.len(), 9);
    assert_eq!(raw_regions[0]["base"].as_str(), Some("0x0000000000000000"));
    assert_eq!(raw_regions[0]["size"].as_str(), Some("0x0000000010000000"));
    assert_eq!(raw_regions[8]["base"].as_str(), Some("0x0000080000000000"));
    assert_eq!(raw_regions[8]["size"].as_str(), Some("0x0000f80000000000"));

    let platform = RiscvPlatformConfig::from_merged_toml(&fullsym.merged).unwrap();
    let regions = platform.pma_regions.unwrap();
    assert_eq!(regions.len(), 9);
    // 平台解析后按基址降序排列。
    assert_eq!(
        (regions[0].name.as_str(), regions[0].base, regions[0].size),
        ("xiangshan_8", 0x0800_0000_0000, PmaSize::Concrete(0xf800_0000_0000))
    );
    assert_eq!(
        (regions[8].name.as_str(), regions[8].base, regions[8].size),
        ("xiangshan_0", 0, PmaSize::Concrete(0x1000_0000))
    );

    let primops = &fullsym.merged["const_primops"];
    for (key, value) in [
        ("sys_pmp_count", "64 : %i64"),
        ("sys_pmp_usable_count", "32 : %i64"),
        ("sys_pmp_grain", "10 : %i64"),
        ("sys_reservation_set_size", "64 : %i64"),
        ("plat_clint_base", "0x0000000038000000"),
        ("plat_clint_size", "0x0000000000010000"),
    ] {
        assert_eq!(primops[key].as_str(), Some(value), "{key}");
    }
    for (key, value) in
        [("plat_enable_pmp", true), ("plat_enable_dirty_update", false), ("plat_enable_misaligned_access", true)]
    {
        assert_eq!(primops[key].as_bool(), Some(value), "{key}");
    }

    let generic = load_config("riscv64.toml");
    assert!(generic.merged.get("platform").is_none());
    let platform = RiscvPlatformConfig::from_merged_toml(&generic.merged).unwrap();
    assert_eq!(platform.pma_regions, None);
    let generic_primops = &generic.merged["const_primops"];
    assert_eq!(generic_primops["sys_pmp_count"].as_str(), Some("0 : %i64"));
    assert_eq!(generic_primops["plat_enable_pmp"].as_bool(), Some(false));
    assert_eq!(generic_primops["plat_ram_base"].as_str(), Some("0x0000000080000000"));
    assert_eq!(generic_primops["plat_ram_size"].as_str(), Some("0x0000000004000000"));

    for (config, count, index, assembler, march) in [
        (&fullsym, 1, 0, "riscv64-linux-gnu-as -march=rv64imafdcv", "-march=rv64imafdcv"),
        (&generic, 2, 1, "riscv64-linux-gnu-as -march=rv64imac", "-march=rv64imac"),
    ] {
        let tools = config.merged["toolchain"].as_array().unwrap();
        assert_eq!(tools.len(), count);
        for (key, command) in [
            ("name", "default"),
            ("assembler", assembler),
            ("objdump", "riscv64-linux-gnu-objdump"),
            ("linker", "riscv64-linux-gnu-ld"),
            ("nm", "riscv64-linux-gnu-nm"),
        ] {
            assert_eq!(tools[index][key].as_str(), Some(command), "默认工具链的 {key}");
        }
        assert_eq!(config.isa.assembler.executable.as_deref(), Some(Path::new("riscv64-linux-gnu-as")));
        assert_eq!(config.isa.assembler.options, [march]);
    }
    let macos = &generic.merged["toolchain"][0];
    assert_eq!(macos["name"].as_str(), Some("macos-riscv64"));
    assert_eq!(macos["os"].as_str(), Some("macos"));
    assert_eq!(macos["arch"].as_str(), Some("aarch64"));
    assert_eq!(macos["assembler"].as_str(), Some("riscv64-elf-as"));
}

#[test]
fn unified_platform_configuration_reuses_architecture_settings() {
    use super::platform::{CliOverrides, Platform, PlatformConfig};
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let assets = root.join(".tmp/assets");
    for file in ["riscv64.toml", "riscv64_xiangshan_fullsym.toml"] {
        assert!(PlatformConfig::load(&root.join("configs").join(file), None).unwrap().is_none());
    }
    let config = PlatformConfig::load(&root.join("configs/riscv64_xiangshan.toml"), Some(&assets)).unwrap().unwrap();
    assert_eq!(config.isa, "riscv64");
    assert_eq!(config.runner, "xiangshan");
    assert_eq!(config.dut.executable, assets.join("emu"));
    assert_eq!(config.reference.name, "NEMU");
    assert_eq!(config.architecture["const_primops"]["sys_pmp_count"].as_str(), Some("64 : %i64"));
    assert_eq!(config.architecture["pma_regions"].as_array().unwrap().len(), 9);
    assert_eq!(config.rules.known_bugs[0]["rule_id"], "R-XS-001");
    let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
    assert_eq!(platform.config().dut.name, "XiangShan");
}

#[test]
fn paged_access_rejects_missing_physical_footprint() {
    let mut sample: Sample = read_json(&fixtures().join("sv39-load-0/sample.json"));
    certify_fixture(&mut sample, 0x0000b103);
    let config =
        PlatformConfig::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml"), None)
            .unwrap()
            .unwrap();
    let isa = Riscv64Isa::with_replay(Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap());
    let case = isa.generate_case(&sample).unwrap();
    let leaf = *case.riscv().pte_addresses.last().unwrap();
    let pte = case.memory_writes.iter().find(|word| word.address == leaf).unwrap();
    let physical = ((pte.value >> 10) & ((1 << 44) - 1)) << 12;
    sample.pre_memory.retain(|cell| cell.address & !0xfff != physical);
    sample.post_memory.retain(|cell| cell.address & !0xfff != physical);
    assert!(isa.generate_case(&sample).unwrap_err().to_string().contains("缺少内存足迹"));
}

#[test]
fn golden_supervisor_entry_with_pmp_keeps_payload_and_exit_distinct() {
    use crate::isarch::isa::{CaseGenerationError, Privilege};

    let mut sample: Sample = read_json(&fixtures().join("sv39-load-0/sample.json"));
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum":"Supervisor"}));
    sample.pre_registers.get_mut("mstatus").unwrap()["struct"]["bits"] =
        json!({"bits":format!("{:064b}", 0xa000c0000u64)});
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
    let config = Arc::new(PlatformConfig::load(&path, None).unwrap().unwrap());
    let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let slots = replay.pmp.as_ref().unwrap().entries;
    let mut configs = vec![json!({"struct":{"bits":{"bits":"00000000"}}}); slots];
    let mut addresses = vec![json!({"bits":"0".repeat(64)}); slots];
    configs[0]["struct"]["bits"]["bits"] = json!("00011111");
    addresses[0]["bits"] = json!(format!("{:064b}", 0x3fff_ffff_ffffu64));
    for (i, b) in 0x200000cbu64.to_le_bytes().into_iter().enumerate() {
        let cell = isla_lib::executor::samples::MemoryCell { address: 0x80200010 + i as u64, value: Some(b), bytes: 1 };
        sample.pre_memory.push(cell.clone());
        sample.post_memory.push(cell);
    }
    sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector":configs}));
    sample.pre_registers.insert("pmpaddr_n".into(), json!({"vector":addresses}));
    complete_fixture(&mut sample, 0x0000b103);
    sample.checks.written_registers.insert("x2".into());
    let isa = Riscv64Isa::with_replay(replay);
    let overrides = CliOverrides { runner_entry_mode: Some("s".into()), ..Default::default() };
    let runner = XiangShanRunner::new(config, &overrides).unwrap();
    let case = isa.generate_case(&sample).unwrap();
    assert!(matches!(case.expected, ExpectedOutcome::Retired { post_privilege: Privilege::Supervisor, .. }));
    let prepared = runner.emit_case(&case).unwrap();
    let assembly = &prepared.assembly;
    assert!(assembly.contains("    li t0, 0x1f\n    csrw pmpcfg0, t0\n"));
    assert!(assembly.contains(".dword 0x80200010, 0x200000cb"));
    assert!(assembly.contains("    la t0, payload_ins\n    csrw mepc, t0\n"));
    assert!(assembly.contains("    mret\n.section .text.payload"));
    assert!(assembly.contains("    ld t1, 16(t0)\n    li t2, 0x7149e5d8b7f22d74\n    bne t1, t2, fail_rd"));
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let directory = std::env::temp_dir().join(format!("golden-supervisor-{}-{nonce}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    let built = build_elf(&prepared, &BuildTools::Gcc("riscv64-unknown-elf-gcc".into()), &directory, None).unwrap();
    runner.verify_elf(&built, &case).unwrap();
    assert_eq!(built.symbols["payload_ins"], 0x8000_1000);
    assert_eq!(built.symbols["s_return"], 0x8000_1004);
    let mut payload_ecall = case;
    payload_ecall.instruction_bytes = 0x00000073u32.to_le_bytes().to_vec();
    payload_ecall.expected = ExpectedOutcome::SyncTrap {
        cause: 9,
        tval: Some(0),
        source_privilege: Privilege::Supervisor,
        partial_checks: Default::default(),
    };
    payload_ecall.riscv_mut().scalar_access = None;
    payload_ecall.riscv_mut().any_scalar_access = false;
    let prepared = runner.emit_case(&payload_ecall).unwrap();
    let built = build_elf(&prepared, &BuildTools::Gcc("riscv64-unknown-elf-gcc".into()), &directory, None).unwrap();
    runner.verify_elf(&built, &payload_ecall).unwrap();
    assert_eq!(built.symbols["s_return"] - built.symbols["payload_ins"], 4);
    std::fs::remove_dir_all(directory).unwrap();

    // 锁定只读、可执行条目允许取指和载入，但会拦截测试桩写快照。
    sample.pre_registers.get_mut("pmpcfg_n").unwrap()["vector"][0]["struct"]["bits"]["bits"] = json!("10011101");
    let locked = isa.generate_case(&sample).unwrap();
    assert_eq!(
        runner.emit_case(&locked).err(),
        Some(CaseGenerationError::UnobservableState("PMP 阻止测试桩取指或写入快照".into(),))
    );
}

#[test]
fn cross_page_access_certifies_both_physical_footprints_and_deduplicates_shared_ptes() {
    use crate::isarch::isa::{riscv::RiscvPte, CaseGenerationError};
    use isla_lib::executor::samples::MemoryCell;

    let mut sample: Sample = read_json(&fixtures().join("sv39-load-1/sample.json"));
    certify_fixture(&mut sample, 0x0000b103);
    let va = 0x2000_0ffcu64;
    sample.pre_registers.insert("x1".into(), json!({"bits":format!("{va:064b}")}));
    let ptes = [0x8020_0000, 0x8010_0800, 0x8010_1000, 0x8010_1008];
    let physical = [0x8240_0ffc, 0x8240_2000];
    let add = |memory: &mut Vec<MemoryCell>, address: u64, bytes: &[u8]| {
        memory.extend(bytes.iter().enumerate().map(|(offset, &byte)| MemoryCell {
            address: address + offset as u64,
            value: Some(byte),
            bytes: 1,
        }));
    };
    let replace = |sample: &mut Sample, target: u64, with_data: bool| {
        for memory in [&mut sample.pre_memory, &mut sample.post_memory] {
            memory.clear();
            for (address, word) in ptes.into_iter().zip([
                RiscvPte::new(0x80100, 1).bits,
                RiscvPte::new(0x80101, 1).bits,
                RiscvPte::new(physical[0] >> 12, 0xc3).bits,
                RiscvPte::new(target >> 12, 0xc3).bits,
            ]) {
                add(memory, address, &word.to_le_bytes());
            }
            add(memory, physical[0], &[0x11, 0x22, 0x33, 0x44]);
            if with_data {
                add(memory, target, &[0x55, 0x66, 0x77, 0x88]);
            }
        }
    };
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
    let config = PlatformConfig::load(&path, None).unwrap().unwrap();
    let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let isa = Riscv64Isa::with_replay(replay.clone());
    replace(&mut sample, physical[1], true);
    let case = isa.generate_case(&sample).unwrap();
    assert_eq!(case.riscv().pte_addresses, ptes);
    assert_eq!(case.riscv().pte_levels, [2, 1, 0, 0]);
    assert_eq!(case.memory_writes.len(), 6);
    assert_eq!(case.memory_writes.last().unwrap().value, 0x5a5a_5a5a_8877_6655);

    let mut no_misaligned = replay;
    no_misaligned
        .regions
        .iter_mut()
        .find(|region| region.base <= physical[1] && physical[1] - region.base < region.size)
        .unwrap()
        .attributes
        .misaligned_fault = crate::isarch::isa::riscv::pma::PmaMisalignedFault::AccessFault;
    assert!(matches!(Riscv64Isa::with_replay(no_misaligned).generate_case(&sample),
        Err(CaseGenerationError::UnobservableState(ref reason)) if reason == "PMA 非对齐访存能力"));

    replace(&mut sample, physical[1], false);
    assert!(isa.generate_case(&sample).unwrap_err().to_string().contains("缺少内存足迹"));
    replace(&mut sample, 0x0200_1000, false);
    assert!(matches!(isa.generate_case(&sample), Err(CaseGenerationError::OutsideCommonRam(0x0200_1000))));
}

#[test]
fn translated_amo_requires_the_pma_level_of_its_actual_operation() {
    use crate::isarch::isa::{riscv::pma::PmaAtomicSupport, CaseGenerationError};
    let mut sample: Sample = read_json(&fixtures().join("sv39-load-1/sample.json"));
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
    let config = PlatformConfig::load(&path, None).unwrap().unwrap();
    let mut replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let pa = 0x8240_0000;
    let region = replay.regions.iter_mut().find(|region| region.base <= pa && pa - region.base < region.size).unwrap();
    region.attributes.atomic_support = PmaAtomicSupport::Swap;
    let isa = Riscv64Isa::with_replay(replay);
    certify_fixture(&mut sample, 0x0820_b1af); // amoswap.d x3, x2, (x1)
    assert!(isa.generate_case(&sample).is_ok());
    certify_fixture(&mut sample, 0x0020_b1af); // amoadd.d x3, x2, (x1)
    assert!(matches!(isa.generate_case(&sample),
        Err(CaseGenerationError::UnobservableState(ref reason)) if reason == "PMA 原子能力"));
}
