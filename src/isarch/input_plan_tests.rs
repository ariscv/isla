use super::encoding_slices::{
    plan_slice_batches, validate_layout_against_ir, EncodingField, EncodingFieldKind, EncodingLayout,
};
use super::exec::{run_symbolic_execute_with_target, FixedSolveInputs, TimeoutReportConfig, TimeoutSmtOutput};
use super::samples::SampleSession;
use super::target::{InstructionCodec, PreStateCtx, Target, ARM};
use super::timeout_report::TimeoutReporter;
use super::value_hints::{plan_solve_batches, ValueHintRegisters};
use isla_lib::bitvector::{b64::B64, BV};
use isla_lib::config::{
    EncodingSliceConfig, MemoryRegionConfig, MemoryRegionType, ValueHintConfig, ValueHintTarget, ValuePattern,
};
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
    fn instruction_codecs(&self) -> &'static [InstructionCodec] {
        const CODECS: &[InstructionCodec] =
            &[InstructionCodec { width: 32, encoder: "zEncodePacket", decoder: "zDecodePacket" }];
        CODECS
    }
    fn execution_function(&self, symtab: &Symtab) -> Option<Name> {
        symtab.get("zRunPacket")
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
        (clause == "zPACK").then_some(EncodingLayout { instruction_union: "zPacket", width: 32, fields: FIELDS })
    }
    fn value_hint_registers(&self, dimension: ValueHintTarget) -> Option<ValueHintRegisters> {
        match dimension {
            ValueHintTarget::Base => Some(ValueHintRegisters::Distinct(self.reg_list())),
            ValueHintTarget::Data => Some(ValueHintRegisters::Distinct(vec!["data_word".into()])),
            ValueHintTarget::VectorCtx => None,
        }
    }
    fn value_hint_regions(&self) -> Vec<(u64, u64)> {
        vec![(0x2000, 0x3000)]
    }
}

#[test]
fn 共享规划只使用目标声明的字段和寄存器() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let instruction = symtab.intern("zPacket");
    let pack = symtab.intern("zPACK");
    symtab.intern("zOutsidePacket");
    let payload = symtab.intern("zPayload");
    let lane = symtab.intern("zLane");
    let mode = symtab.intern("zMode");
    let mode_field = symtab.intern("zModeField");
    let mode_a = symtab.intern("zModeA");
    let mode_b = symtab.intern("zModeB");
    let encoder = symtab.intern("zEncodePacket");
    let decoder = symtab.intern("zDecodePacket");
    let execute = symtab.intern("zRunPacket");
    let assembly = symtab.intern("zassembly_forwards");
    let result = symtab.intern("zExecutionResult");
    let retire = symtab.intern("zRetire_Success");
    let arg = symtab.intern("zarg");
    let base_a = symtab.intern("zbase_a");
    let base_b = symtab.intern("zbase_b");
    let data_word = symtab.intern("zdata_word");
    let loc = SourceLoc::unknown();
    let defs = [
        Def::Enum(mode, vec![mode_a, mode_b]),
        Def::Struct(payload, vec![(lane, Ty::Bits(2)), (mode_field, Ty::Enum(mode))]),
        Def::Union(instruction, vec![(pack, Ty::Struct(payload))]),
        Def::Union(result, vec![(retire, Ty::Unit)]),
        Def::Register(base_a, Ty::Bits(64), Vec::new()),
        Def::Register(base_b, Ty::Bits(64), Vec::new()),
        Def::Register(data_word, Ty::Bits(64), Vec::new()),
        Def::Val(encoder, vec![Ty::Union(instruction)], Ty::Bits(32)),
        Def::Fn(
            encoder,
            vec![arg],
            vec![Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0xabc0, 32)), loc), Instr::End],
        ),
        Def::Val(decoder, vec![Ty::Bits(32)], Ty::Union(instruction)),
        Def::Fn(
            decoder,
            vec![arg],
            vec![
                Instr::Call(
                    Loc::Id(RETURN),
                    false,
                    pack,
                    vec![Exp::Struct(payload, vec![(lane, Exp::Bits(B64::new(3, 2))), (mode_field, Exp::Id(mode_b))])],
                    loc,
                ),
                Instr::End,
            ],
        ),
        Def::Val(execute, vec![Ty::Union(instruction)], Ty::Union(result)),
        Def::Fn(
            execute,
            vec![arg],
            vec![
                Instr::Copy(Loc::Id(base_a), Exp::Bits(B64::new(42, 64)), loc),
                Instr::Call(Loc::Id(RETURN), false, retire, vec![Exp::Unit], loc),
                Instr::End,
            ],
        ),
        Def::Val(assembly, vec![Ty::Union(instruction)], Ty::String),
        Def::Fn(assembly, vec![arg], vec![Instr::Copy(Loc::Id(RETURN), Exp::String("pack".into()), loc), Instr::End]),
    ];
    let shared = SharedState::new(
        symtab,
        &defs,
        IRTypeInfo::new(&defs),
        Default::default(),
        Default::default(),
        Default::default(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let mut target = TestTarget(PreStateCtx::new());
    let layout = target.encoding_slice_layout("zPACK").unwrap();
    assert_eq!(
        validate_layout_against_ir("zOutsidePacket", layout, &shared).unwrap_err(),
        "编码分片：OutsidePacket 不在 zPacket 联合类型载荷中"
    );
    let unsupported = ARM { pre_state: PreStateCtx::new() };
    let mut regs = RegisterBindings::new();
    for register in [base_a, base_b, data_word] {
        regs.insert(register, false, UVal::Init(Val::Bits(B64::zeros(64))));
    }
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
    for (batch, label) in [(&batches[0], None), (&batches[2], Some("enc-slice:lane=3,mode=9"))] {
        let outcome = run_symbolic_execute_with_target(
            &mut target,
            "zPACK",
            &shared,
            &regs,
            &lets,
            None,
            1,
            None,
            None,
            &Default::default(),
            &TimeoutReporter::new(TimeoutReportConfig {
                output: TimeoutSmtOutput::new(false, false, true),
                directory: Default::default(),
            }),
            None,
            &FixedSolveInputs { instruction: batch.instruction, prestate: batch.prestate.clone() },
            None,
            batch.label.as_deref(),
            batch.case_limit,
            &SampleSession::new(&Default::default(), None).unwrap(),
        )
        .unwrap();
        let items = outcome.json_items();
        let items = items.as_array().unwrap();
        assert_eq!(items.len(), 1);
        assert_eq!(items[0]["test-ins"], "pack");
        assert_eq!(items[0]["test-ins-encdec"], "32'h0000_abc0");
        if let Some(label) = label {
            assert_eq!(items[0]["encoding-slice"], label);
        } else {
            assert!(items[0].get("encoding-slice").is_none());
        }
        assert_eq!(items[0]["isa-state-post"]["base_a"], "64'h0000_0000_0000_002a");
    }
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
    let overlapping = [ValueHintTarget::Base, ValueHintTarget::Data, ValueHintTarget::Base].map(|target| {
        ValueHintConfig { target, patterns: vec![ValuePattern::NonzeroPattern], values: Vec::new(), clauses: None }
    });
    let batches = plan_solve_batches(&target, &overlapping, "zPACK", None, &shared, &regs, &lets, &prestate).unwrap();
    assert_eq!(batches.len(), 7);
    assert_eq!(
        batches[1].prestate,
        HashMap::from([
            (base_a, Val::Bits(B64::new(0xa5a5_a5a5_a5a5_a5a5, 64))),
            (base_b, Val::Bits(B64::new(0xa5a5_a5a5_a5a5_a5a4, 64))),
        ])
    );
    assert_eq!(batches[4].prestate, HashMap::from([(data_word, Val::Bits(B64::new(0xa5a5_a5a5_a5a5_a5a5, 64)))]));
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
