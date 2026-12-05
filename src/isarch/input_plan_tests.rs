use super::encoding_slices::{plan_slice_batches, EncodingField, EncodingFieldKind, EncodingLayout};
use super::target::{PreStateCtx, Target, ARM};
use super::value_hints::{plan_solve_batches, ValueHintRegisters};
use isla_lib::bitvector::{b64::B64, BV};
use isla_lib::config::{EncodingSliceConfig, MemoryRegionConfig, MemoryRegionType, ValueHintConfig, ValueHintTarget};
use isla_lib::ir::*;
use isla_lib::register::RegisterBindings;
use isla_lib::source_loc::SourceLoc;
use std::collections::{BTreeMap, HashMap};

struct TestTarget(PreStateCtx<B64>);

impl Target<B64> for TestTarget {
    fn arch_name(&self) -> &'static str {
        "test"
    }
    fn xlen_name(&self) -> &'static str {
        "test64"
    }
    fn xlen(&self) -> &'static str {
        "64"
    }
    fn reg_list(&self) -> Vec<String> {
        vec!["base_a".into(), "base_b".into()]
    }
    fn pre_state(&self) -> &PreStateCtx<B64> {
        &self.0
    }
    fn pre_state_mut(&mut self) -> &mut PreStateCtx<B64> {
        &mut self.0
    }
    fn encoding_slice_layout(&self, clause: &str) -> Option<EncodingLayout> {
        const FIELDS: &[EncodingField] = &[
            EncodingField { name: "lane", kind: EncodingFieldKind::Bits(2), values: Some(&[1, 3]), default: None },
            EncodingField {
                name: "mode",
                kind: EncodingFieldKind::Enum("zMode"),
                values: Some(&[4, 9]),
                default: Some(9),
            },
        ];
        (clause == "zPACK").then_some(EncodingLayout {
            instruction_union: "zPacket",
            encoder: "zEncodePacket",
            fields: FIELDS,
        })
    }
    fn value_hint_registers(&self, dimension: ValueHintTarget) -> Option<ValueHintRegisters> {
        (dimension == ValueHintTarget::Base).then(|| ValueHintRegisters::Uniform(self.reg_list()))
    }
    fn value_hint_regions(&self) -> Vec<(u64, u64)> {
        vec![(0x2000, 0x3000)]
    }
}

#[test]
fn 共享规划只使用目标声明的字段和寄存器() {
    let mut symtab = Symtab::new();
    let instruction = symtab.intern("zPacket");
    let pack = symtab.intern("zPACK");
    let payload = symtab.intern("zPayload");
    let lane = symtab.intern("zLane");
    let mode = symtab.intern("zMode");
    let mode_field = symtab.intern("zModeField");
    let modes = vec![symtab.intern("zModeA"), symtab.intern("zModeB")];
    let encoder = symtab.intern("zEncodePacket");
    let arg = symtab.intern("zarg");
    let base_a = symtab.intern("zbase_a");
    let base_b = symtab.intern("zbase_b");
    let defs = [
        Def::Enum(mode, modes),
        Def::Struct(payload, vec![(lane, Ty::Bits(2)), (mode_field, Ty::Enum(mode))]),
        Def::Register(base_a, Ty::Bits(64), Vec::new()),
        Def::Register(base_b, Ty::Bits(64), Vec::new()),
        Def::Val(encoder, vec![Ty::Unit], Ty::Bits(32)),
        Def::Fn(
            encoder,
            vec![arg],
            vec![Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0xabc0, 32)), SourceLoc::unknown()), Instr::End],
        ),
    ];
    let mut type_info = IRTypeInfo::new(&defs);
    type_info.unions.insert(instruction, vec![(pack, Ty::Struct(payload))]);
    let shared = SharedState::new(
        symtab,
        &defs,
        type_info,
        Default::default(),
        Default::default(),
        Default::default(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let target = TestTarget(PreStateCtx::new());
    let unsupported = ARM { pre_state: PreStateCtx::new() };
    let regs = RegisterBindings::new();
    let lets = Bindings::default();
    let prestate = HashMap::new();
    let slice = EncodingSliceConfig {
        clause: "PACK".into(),
        enumerate: vec!["lane".into()],
        dimensions: BTreeMap::new(),
        operand_defaults: BTreeMap::new(),
        prestate: BTreeMap::new(),
        case_limit: None,
        timebox_s: None,
    };
    let slices = [slice];
    let batches =
        plan_slice_batches(&target, &slices, "zPACK", &shared, &regs, &lets, &prestate, None).unwrap().unwrap();
    assert_eq!(batches.len(), 3);
    assert_eq!(batches[0].label, None);
    assert_eq!(batches[1].label.as_deref(), Some("enc-slice:lane=1,mode=9"));
    assert_eq!(batches[2].label.as_deref(), Some("enc-slice:lane=3,mode=9"));
    assert_eq!(batches[2].instruction.unwrap().bits, 0xabc0);
    for clause in ["zPACK", "zVSSEGTYPE"] {
        let slices = [EncodingSliceConfig { clause: clause.into(), ..slices[0].clone() }];
        let error =
            plan_slice_batches(&unsupported, &slices, clause, &shared, &regs, &lets, &prestate, None).err().unwrap();
        assert!(error.contains("无内置维度表"), "{error}");
    }

    let hints =
        [ValueHintConfig { target: ValueHintTarget::Base, patterns: Vec::new(), values: vec![42], clauses: None }];
    let batches = plan_solve_batches(&target, &hints, "zPACK", None, &shared, &regs, &lets, &prestate).unwrap();
    assert_eq!(batches.len(), 2);
    assert!(batches[0].prestate.is_empty());
    assert_eq!(batches[1].label.as_deref(), Some("Base/explicit:0x2a"));
    assert_eq!(
        batches[1].prestate,
        HashMap::from([(base_a, Val::Bits(B64::new(42, 64))), (base_b, Val::Bits(B64::new(42, 64)))])
    );
    let memory = [MemoryRegionConfig {
        name: "code".into(),
        base: 0x1000,
        size: 0x1000,
        region_type: MemoryRegionType::Concrete,
    }];
    let error = plan_solve_batches(&unsupported, &hints, "zPACK", Some(&memory), &shared, &regs, &lets, &prestate)
        .err()
        .unwrap();
    assert!(error.contains("不支持值域 hint"), "{error}");
}
