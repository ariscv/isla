//! 香山测试用例、差分报告和配置的黄金回归。
use super::testcase::{self, EntryMode, Generated, Platform};
use isla_lib::executor::samples::Sample;
use serde::{de::DeserializeOwned, Deserialize};
use serde_json::{json, Value};
use std::fs::File;
use std::path::{Path, PathBuf};

mod reports;

#[derive(Deserialize)]
struct Fixture {
    name: String,
    profile: String,
}

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/testcase_fixtures")
}

fn read_json<T: DeserializeOwned>(path: &Path) -> T {
    serde_json::from_reader(File::open(path).unwrap_or_else(|error| panic!("打开 {} 失败：{error}", path.display())))
        .unwrap_or_else(|error| panic!("解析 {} 失败：{error}", path.display()))
}

fn load_fixture(name: &str, profile: &str) -> (Sample, Platform) {
    let root = fixtures();
    (read_json(&root.join(name).join("sample.json")), read_json(&root.join(profile)))
}

fn codegen_fields(name: &str, generated: &Generated) -> Value {
    let instruction = &generated.riscv().instruction;
    json!({
        "name": name,
        "satp": generated.riscv().satp,
        "menvcfg": generated.riscv().menvcfg,
        "status": generated.riscv().status,
        "registers": generated.registers,
        "instruction": {
            "access": instruction.access,
            "width": instruction.width,
            "unsigned": instruction.unsigned,
            "offset": instruction.offset,
            "base": instruction.base,
            "register": instruction.register,
            "word": instruction.word,
            "assembly": instruction.assembly,
        },
        "expected": generated.expected,
        "writes": generated.memory_writes,
        "pte_addresses": generated.riscv().pte_addresses,
        "assembly": generated.assembly,
        "linker": generated.linker,
    })
}

#[test]
fn golden_codegen_matches_all_20_fixtures() {
    let manifest: Vec<Fixture> = read_json(&fixtures().join("manifest.json"));
    assert_eq!(manifest.len(), 20);
    let golden: Vec<Value> = read_json(&fixtures().join("golden_codegen.json"));
    assert_eq!(golden.len(), 20);

    for (fixture, expected) in manifest.iter().zip(golden) {
        let name = &fixture.name;
        let (sample, platform) = load_fixture(name, &fixture.profile);
        let generated = testcase::generate(&sample, &platform, EntryMode::Mprv)
            .unwrap_or_else(|error| panic!("生成 {name} 失败：{error}"));
        let actual = codegen_fields(name, &generated);
        let actual = actual.as_object().unwrap();
        let expected = expected.as_object().unwrap();
        assert_eq!(actual.len(), expected.len(), "{name} 的金标准字段数");
        for (field, value) in actual {
            assert_eq!(Some(value), expected.get(field), "{name} 的 {field}");
        }
    }
}

#[test]
fn golden_codegen_pmp_and_s_mode_exact() {
    let (mut sample, platform) = load_fixture("sv39-load-0", "sv39-load-profile.json");
    // 原样本在 U 态访问用户页。改用 S 态入口时打开 SUM，保留同一访存结果。
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    sample.pre_registers.get_mut("mstatus").unwrap()["struct"]["bits"] =
        json!({"bits": format!("{:064b}", 0xa000c0000u64)});
    sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector": [{"struct": {"bits": {"bits": "00011111"}}}]}));
    sample
        .pre_registers
        .insert("pmpaddr_n".into(), json!({"vector": [{"bits": format!("{:064b}", 0x3fff_ffff_ffffu64)}]}));
    let generated = testcase::generate(&sample, &platform, EntryMode::S).unwrap();
    let (_, entry) = generated.assembly.split_once("initial_memory_done:\n").unwrap();
    let (pmp_head, entry) = entry.split_once("    li t0, 0x0\n    csrw pmpaddr1, t0\n").unwrap();
    assert_eq!(pmp_head, "    fence rw, rw\n    li t0, 0x0\n    csrw pmpcfg0, t0\n    li t0, 0x0\n    csrw pmpcfg2, t0\n    li t0, 0x3fffffffffff\n    csrw pmpaddr0, t0\n");
    let (_, entry) = entry.split_once("    csrw pmpaddr15, t0\n").unwrap();
    let (pmp_enable, entry) = entry.split_once("    la t0, initial_registers\n").unwrap();
    assert_eq!(
        pmp_enable,
        r"    li t0, 0x1f
    csrw pmpcfg0, t0
    li t0, 0x0
    csrw 0x30a, t0
    li t0, 0x8000000000080200
    csrw satp, t0
    sfence.vma x0, x0
    li t0, 0xa000c0800
    csrw mscratch, t0
    la t0, s_entry
    csrw mepc, t0
"
    );
    let (_, entry) = entry.split_once("    ld t0, 208(t0)\n").unwrap();
    let (entry_and_trap, _) = entry.split_once("check_memory:\n").unwrap();
    assert_eq!(
        entry_and_trap,
        r"    csrrw t0, mscratch, t0
    csrw mstatus, t0
    csrrw t0, mscratch, t0
    mret
s_entry:
payload_ins:
    .4byte 0x0000b103
    mv x31, x2
s_return:
    ecall
    j fail_missing_trap
    j check_result
.balign 4
trap_handler:
    li t0, 0x0
    csrw pmpcfg0, t0
    li t0, 0x0
    csrw pmpcfg2, t0
    li t0, 0x20000
    csrc mstatus, t0
    csrr s0, mcause
    csrr s1, mtval
    csrr s2, mepc
    la t0, s_return
    bne s2, t0, fail_unexpected_trap
    li t0, 9
    bne s0, t0, fail_cause
    bnez s1, fail_tval
    j check_result
check_result:
    li t0, 0x0
    csrw pmpcfg0, t0
    li t0, 0x0
    csrw pmpcfg2, t0
    li t0, 0x7149e5d8b7f22d74
    bne x31, t0, fail_rd
"
    );

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let config =
        super::platform::PlatformConfig::load(&root.join("configs/riscv64_xiangshan.toml"), None).unwrap().unwrap();
    let (replay, _) =
        crate::isarch::isa::riscv::Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let fixed = testcase::generate(&sample, &replay, EntryMode::S).unwrap();
    assert!(fixed.assembly.contains("    la t0, payload_ins\n    csrw mepc, t0\n"));
    assert!(fixed.assembly.contains(concat!(
        "    mret\n.section .text.payload, \"ax\"\n.globl payload_ins\npayload_ins:\n",
        "    .4byte 0x0000b103\n    mv x31, x2\ns_return:\n    ecall\n",
    )));
    assert!(!fixed.assembly.contains("s_entry"));
    let output = root.join("output/testcase-l1/fixed-payload-s-mode");
    let options = super::TestcaseOptions { entry_mode: EntryMode::S, ..Default::default() };
    let built = testcase::build(&fixed, &options, &output).unwrap();
    assert_eq!(built.symbols["payload_ins"], 0x8000_1000);
    assert_eq!(built.symbols["s_return"], 0x8000_1008);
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
    assert_eq!(config.architecture["const_primops"]["sys_pmp_count"].as_str(), Some("32 : %i64"));
    assert_eq!(config.architecture["pma_regions"].as_array().unwrap().len(), 9);
    assert_eq!(config.rules.known_bugs[0]["rule_id"], "R-XS-001");
    let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
    assert_eq!(platform.config().dut.name, "XiangShan");
}
