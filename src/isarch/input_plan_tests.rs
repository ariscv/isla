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

#[derive(Default)]
pub(super) struct TestTarget {
    pre_state: PreStateCtx<B64>,
    pub(super) bindings: Vec<(String, isla_lib::smt::Sym)>,
    symbolic_registers: Vec<isla_lib::config::SymbolicRegisterConfig>,
}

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
        &self.pre_state
    }
    fn pre_state_mut(&mut self) -> &mut PreStateCtx<B64> {
        &mut self.pre_state
    }
    fn symbolic_csrs(&self) -> &[isla_lib::config::SymbolicRegisterConfig] {
        &self.symbolic_registers
    }
    fn model_bindings(&self) -> &[(String, isla_lib::smt::Sym)] {
        &self.bindings
    }
    fn restore_model_bindings(&mut self, bindings: &[(String, isla_lib::smt::Sym)]) -> Result<(), String> {
        self.bindings = bindings.to_vec();
        Ok(())
    }
    fn instruction_union(&self) -> &'static str {
        "zPacket"
    }
    fn assembly_function(&self) -> &'static str {
        "zFormatPacket"
    }
    fn memory_address_width(&self) -> u32 {
        24
    }
    fn memory_byte_order(&self) -> isla_lib::memory::MemoryByteOrder {
        isla_lib::memory::MemoryByteOrder::Big
    }
    fn install_memory_callbacks(
        &self,
        memory: Option<isla_lib::memory::Memory<B64>>,
        solver: &mut isla_lib::smt::Solver<B64>,
    ) -> Option<isla_lib::memory::Memory<B64>> {
        memory.map(|mut memory| {
            isla_lib::memory::install_seq_memory_with_order(
                &mut memory,
                self.memory_address_width(),
                self.memory_byte_order(),
                solver,
                false,
            );
            memory
        })
    }
    fn instruction_codecs(&self) -> &'static [InstructionCodec] {
        const CODECS: &[InstructionCodec] = &[
            InstructionCodec { width: 32, encoder: "zEncodePacket", decoder: "zDecodePacket" },
            InstructionCodec { width: 24, encoder: "zEncodePacketCompact", decoder: "zDecodePacketCompact" },
        ];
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
    let assembly = symtab.intern("zFormatPacket");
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
    let mut target = TestTarget::default();
    assert_eq!(super::get_all_clause_names(&target, &shared), vec!["zPACK"]);
    assert_eq!(
        super::exec::parse_fixed_instruction_bits("0x001234", &target),
        Ok(super::exec::FixedInstruction { bits: 0x1234, width: 24 }),
    );
    assert!(super::exec::parse_fixed_instruction_bits("0x1234", &target).is_err());
    assert_eq!(
        super::list_instructions(&target, &shared, &RegisterBindings::new(), &Bindings::default()),
        vec![("PACK".to_string(), vec!["pack".to_string()])],
    );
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
    let batches = plan_solve_batches(&target, &hints, "zPACK", None, &shared, &regs, &prestate).unwrap();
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
    let batches = plan_solve_batches(&target, &overlapping, "zPACK", None, &shared, &regs, &prestate).unwrap();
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
    let error =
        plan_solve_batches(&unsupported, &hints, "zPACK", Some(&memory), &shared, &regs, &prestate).err().unwrap();
    assert!(error.contains("不支持值域 hint"), "{error}");
}

#[test]
fn 目标内存使用大端字节序和声明的索引位宽() {
    use isla_lib::memory::Memory;
    use isla_lib::primop_util::smt_value;
    use isla_lib::smt::{
        smtlib::{bits64, Exp},
        Config, Context, ReadOpts, SmtResult, Solver, WriteOpts,
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut memory = Memory::new();
    memory.add_concrete_region(0x1000..0x1002, HashMap::from([(0x1000, 0x12), (0x1001, 0x34)]));
    let target = TestTarget::default();
    let mut memory = target.initialize_memory(Some(memory), &mut solver).unwrap();
    let loc = SourceLoc::unknown();
    let addr = |value| Val::Bits(B64::new(value, 32));
    let read = |memory: &Memory<B64>, addr, size, solver: &mut Solver<B64>| {
        let value = memory.read(Val::Unit, addr, Val::I128(size), solver, false, ReadOpts::default()).unwrap();
        smt_value(&value, loc).unwrap()
    };
    let initial = read(&memory, addr(0x1000), 2, &mut solver);
    assert_eq!(
        solver.check_sat_with(&Exp::Neq(Box::new(initial), Box::new(bits64(0x1234, 16))), loc),
        SmtResult::Unsat
    );
    let alias = addr(0x1001000);
    memory.write(Val::Unit, alias, Val::Bits(B64::new(0xabcd, 16)), &mut solver, None, WriteOpts::default()).unwrap();
    let high = read(&memory, addr(0x1000), 1, &mut solver);
    assert_eq!(solver.check_sat_with(&Exp::Neq(Box::new(high), Box::new(bits64(0xab, 8))), loc), SmtResult::Unsat);
    let result = memory
        .write(Val::Unit, addr(0x1001), Val::Bits(B64::new(0xef, 8)), &mut solver, None, WriteOpts::exclusive())
        .unwrap();
    solver.assert_eq(smt_value(&result, loc).unwrap(), Exp::Bool(false));
    let final_value = read(&memory, addr(0x1000), 2, &mut solver);
    assert_eq!(solver.check_sat(loc), SmtResult::Sat);
    assert_eq!(
        solver.check_sat_with(&Exp::Neq(Box::new(final_value), Box::new(bits64(0xabcd, 16))), loc),
        SmtResult::Unsat
    );
}

#[test]
fn 窄地址原址与别名的区域分派相同且事件保留原始地址() {
    use isla_lib::memory::Memory;
    use isla_lib::smt::{smtlib::bits64, Config, Context, Event, ReadOpts, Solver, WriteOpts};
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut memory = Memory::new();
    memory.add_concrete_region(0x1000..0x1001, HashMap::from([(0x1000, 0x12)]));
    memory.add_excluded_region(0x1001000..0x1001001);
    let mut memory = TestTarget::default().initialize_memory(Some(memory), &mut solver).unwrap();
    let loc = SourceLoc::unknown();
    let original = Val::Bits(B64::new(0x1000, 32));
    let alias = Val::Bits(B64::new(0x1001000, 32));
    let symbolic_alias = Val::Symbolic(solver.define_const(bits64(0x1001000, 32), loc));
    let expected = Val::Bits(B64::new(0x12, 8));
    for address in [original, alias, symbolic_alias] {
        assert_eq!(
            memory.read(Val::Unit, address.clone(), Val::I128(1), &mut solver, false, ReadOpts::ifetch()).unwrap(),
            expected
        );
        memory.read(Val::Unit, address.clone(), Val::I128(1), &mut solver, false, ReadOpts::default()).unwrap();
        assert!(matches!(
            solver.trace().events_with_guards_rev().next(),
            Some((Event::ReadMem { address: event_address, region: "concrete", .. }, _)) if event_address == &address
        ));
        memory.write(Val::Unit, address.clone(), expected.clone(), &mut solver, None, WriteOpts::default()).unwrap();
        assert!(solver.trace().events_with_guards_rev().any(
            |(event, _)| matches!(event, Event::WriteMem { address: event_address, .. } if event_address == &address)
        ));
    }
}

#[test]
fn 宽符号寄存器按实际结构字段和位宽施加约束() {
    use isla_lib::config::{DerivedBitConfig, SymbolicRegisterConfig};
    use isla_lib::smt::{
        smtlib::{bits64, Exp},
        Config, Context, SmtResult, Solver,
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let register = symtab.intern("zpacket_state");
    let outer = symtab.intern("zPacketState");
    let inner = symtab.intern("zPayload");
    let payload = symtab.intern("zpayload");
    let lanes = symtab.intern("zlanes");
    let tag = symtab.intern("ztag");
    let enabled = symtab.intern("zenabled");
    let defs = vec![
        Def::Struct(outer, vec![(payload, Ty::Struct(inner)), (tag, Ty::Bits(8)), (enabled, Ty::Bits(8))]),
        Def::Struct(inner, vec![(lanes, Ty::Bits(128))]),
        Def::Register(register, Ty::Struct(outer), vec![]),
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
    let mut regs = RegisterBindings::new();
    regs.insert(
        register,
        false,
        UVal::Init(Val::Struct(
            [
                (payload, Val::Struct([(lanes, Val::Poison)].into_iter().collect())),
                (tag, Val::Bits(B64::new(0x3a, 8))),
                (enabled, Val::Bits(B64::new(0, 8))),
            ]
            .into_iter()
            .collect(),
        )),
    );
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut target = TestTarget {
        symbolic_registers: vec![
            SymbolicRegisterConfig {
                name: "packet_state.payload.lanes".into(),
                pin_mask: ((1u128 << 127) | 1).into(),
                pin_value: (1u128 << 127).into(),
                nonzero_groups: vec![vec![65, 66]],
                derive_bit: Some(DerivedBitConfig { bit: 126, groups: vec![vec![100, 101]] }),
                allowed: None,
            },
            SymbolicRegisterConfig {
                name: "packet_state.enabled".into(),
                pin_mask: 0xffu64.into(),
                pin_value: 0xa3u64.into(),
                nonzero_groups: Vec::new(),
                derive_bit: None,
                allowed: None,
            },
        ],
        ..Default::default()
    };
    let loc = SourceLoc::unknown();
    let lets = Bindings::default();
    target.apply_symbolic_csrs_to_registers(&mut regs, &shared, &lets, &mut solver).unwrap();
    let state = target.pre_state().get(&register).unwrap();
    assert_eq!(regs.get_last_if_initialized(register), Some(state));
    let Val::Struct(fields) = state else { panic!("缺少初态结构") };
    assert_eq!(fields[&tag], Val::Bits(B64::new(0x3a, 8)));
    let Val::Symbolic(enabled) = fields[&enabled] else { panic!("第二个字段未符号化") };
    assert_eq!(
        solver.check_sat_with(&Exp::Neq(Box::new(Exp::Var(enabled)), Box::new(bits64(0xa3, 8))), loc),
        SmtResult::Unsat,
    );
    let Val::Struct(payload) = &fields[&payload] else { panic!("缺少嵌套字段") };
    let Val::Symbolic(symbol) = payload[&lanes] else { panic!("字段未符号化") };
    assert_eq!(solver.length(symbol), Some(128));
    let bit = |index, value| {
        Exp::Eq(Box::new(Exp::Extract(index, index, Box::new(Exp::Var(symbol)))), Box::new(bits64(value, 1)))
    };
    for forbidden in [bit(127, 0), bit(0, 1), Exp::And(Box::new(bit(65, 0)), Box::new(bit(66, 0)))] {
        assert_eq!(solver.check_sat_with(&forbidden, loc), SmtResult::Unsat);
    }
    let all_source_bits = Exp::And(Box::new(bit(100, 1)), Box::new(bit(101, 1)));
    assert_eq!(
        solver.check_sat_with(&Exp::And(Box::new(all_source_bits), Box::new(bit(126, 0))), loc),
        SmtResult::Unsat,
    );
    assert_eq!(solver.check_sat_with(&Exp::And(Box::new(bit(100, 0)), Box::new(bit(126, 1))), loc), SmtResult::Unsat,);
    assert_eq!(solver.check_sat(loc), SmtResult::Sat);
    target.symbolic_registers[0].name = "packet_state.payload.tag".into();
    let error = target.apply_symbolic_csrs_to_registers(&mut regs, &shared, &lets, &mut solver).unwrap_err();
    assert!(error.to_string().contains("IR 中没有字段 tag"));
}
