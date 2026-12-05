use super::*;
use isla_lib::bitvector::b64::B64;
use isla_lib::ir::Val;
use isla_lib::ir_lexer::new_ir_lexer;
use isla_lib::ir_parser::IrParser;
use isla_lib::smt::Event;

const BASE: &str = include_str!("../../test/linearize/base.toml");

#[test]
fn pmp_and_clint_are_checked_and_applied_by_the_riscv_target() {
    use crate::isarch::target::{Target, RISCV, RV64};
    use std::collections::HashMap;

    let mut symtab = Symtab::new();
    symtab.intern("zpc");
    let address = symtab.intern("zpmpaddr3");
    let config = symtab.intern("zpmpcfg0");
    let types = IRTypeInfo::new::<B64>(&[]);
    let mut defaults = HashMap::new();
    let mut target = RV64::<B64>::default();
    assert!(target.clint_enabled());
    let valid = r#"
clint_enabled = false
[[pmp.rules]]
index = 3
mode = "napot"
base = "0x80000000"
size = "0x1000"
permissions = "rx"
locked = true
"#;
    target.configure_model(&valid.parse().unwrap(), &symtab, &types, &mut defaults).unwrap();
    assert_eq!(defaults, HashMap::from([(address, Val::I64(0x200001ff)), (config, Val::I64(0x9d000000))]));
    assert!(!target.clint_enabled());
    assert!(!target.pmp_symbolic());

    for (key, message) in [("pmp", "pmp should be a table"), ("clint_enabled", "clint_enabled should be a boolean")] {
        let text = format!("{key} = 'invalid'\n{BASE}");
        assert!(ISAConfig::<B64>::parse(&text, None, &symtab, &types).is_ok());
        assert_eq!(target.configure_model(&text.parse().unwrap(), &symtab, &types, &mut defaults), Err(message.into()));
    }
}

#[test]
fn legacy_rvv_extern_gets_registered_and_explicit_empty_list_overrides_it() {
    let mut symtab = Symtab::new();
    let defs = IrParser::new()
        .parse(
            &mut symtab,
            new_ir_lexer(
                r#"
        register zpc : %bv64
        val zpack = "isla_pack_vreg" : (%i, %i, %vec(%bv)) -> %vec(%bv)
    "#,
            ),
        )
        .unwrap();
    let info = IRTypeInfo::new(&defs);
    let parser = |config: &str| {
        let loaded = LoadedConfig {
            isa: ISAConfig::<B64>::parse(config, None, &symtab, &info).unwrap(),
            merged: config.parse().unwrap(),
        };
        configure(loaded, &symtab, &defs).unwrap().isa
    };
    assert_eq!(parser(BASE).model_primops["isla_pack_vreg"].retry_operands, &[0, 1]);
    assert_eq!(parser(&format!("model_primops = []\n{BASE}")).model_primops.len(), 0);
    assert_eq!(parser(&format!("model_primops = ['riscv_vector']\n{BASE}")).model_primops.len(), 7);
}

#[test]
fn legacy_arm_main_and_footprint_configs_produce_the_same_data_edge() {
    use isla_axiomatic::footprint_analysis::{data_dep, footprint_analysis};
    use isla_lib::init::{initialize_architecture, InitArchWithConfig};
    use isla_lib::ir::AssertionMode;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let model = r#"
        register zpc : %bv64
        register zreg : %bv8
        val zcycle = "cycle_count" : (%unit) -> %unit
        val zread = "platform_read_mem" : (%unit, %unit, %bv64, %i) -> %bv8
        abstract zsail_system_register_write = "model_sys_write" : (%bv8) -> %unit
        val zisla_footprint : (%bv8) -> %bool
        fn zisla_footprint(zop) {
            zu : %unit;
            zu = zcycle(());
            jump @eq(zop, 0x01) goto 6;
            zu = zsail_system_register_write(zreg);
            return = true;
            end;
            zreg = zread((), (), 0x0000000000001000, 1);
            return = true;
            end;
        }
    "#;
    let load = B64::new(1, 8);
    let write = B64::new(2, 8);
    // 主配置显式声明，独立足迹配置沿用旧格式，显式空声明用于确认依赖来源。
    for (decl, expected) in [
        ("system_register_write_events = ['sail_system_register_write']\n", true),
        ("", true),
        ("system_register_write_events = []\n", false),
    ] {
        let mut symtab = Symtab::new();
        let mut defs = IrParser::new().parse(&mut symtab, new_ir_lexer(model)).unwrap();
        let info = IRTypeInfo::new(&defs);
        let text = format!("{decl}{BASE}");
        let loaded = LoadedConfig {
            isa: ISAConfig::<B64>::parse(&text, None, &symtab, &info).unwrap(),
            merged: text.parse().unwrap(),
        };
        let cfg = configure(loaded, &symtab, &defs).unwrap().isa;
        let arch = initialize_architecture(&mut defs, symtab, info, &cfg, AssertionMode::Optimistic, false);
        let footprints = footprint_analysis(
            1,
            &[vec![vec![Event::Instr(Val::Bits(load)), Event::Instr(Val::Bits(write))]]],
            &InitArchWithConfig::from_initialized(&arch, &cfg),
            None,
        )
        .unwrap();
        let opcodes = [Some(load), Some(write)];
        assert_eq!(footprints[&write].is_system_register_write, expected);
        assert_eq!(data_dep(0, 1, &opcodes, &footprints), expected);
        assert!(!data_dep(1, 0, &opcodes, &footprints));
    }
}
