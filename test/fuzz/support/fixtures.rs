//! 最小真实 `ResidentPath<B64>`、`SharedState<B64>` 与 `Sample` 夹具构造器。
//! 所有路径均带真实 Sail 风格符号状态、可求解守卫和可回放 RISC-V 编码，直接驱动生产 `fuzz::run`。
use isla::isarch::resident::ResidentPath;
use isla_lib::{
    bitvector::{b64::B64, BV},
    executor::{
        samples::{Sample, SamplePath, Terminal},
        RegionMergeRecord, RegionRecordOutcome,
    },
    ir::{regions::RegionPoint, Name, SharedState, Symtab, Val},
    smt::{
        checkpoint,
        smtlib::{bits64, Exp, Ty},
        Config, Context, EnumId, EnumMember, Solver, Sym,
    },
    source_loc::SourceLoc,
    zencode,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    sync::Arc,
};

pub struct FixtureSymbols {
    pub ctor_rtype: Name,
    pub ctor_retire: Name,
    pub f_rs1: Name,
    pub f_rs2: Name,
    pub f_rd: Name,
    pub names: HashMap<String, Name>,
    pub enums: HashMap<String, EnumMember>,
}

fn intern_raw(symtab: &mut Symtab<'static>, names: &mut HashMap<String, Name>, raw: &str) -> Name {
    if let Some(&id) = names.get(raw) {
        return id;
    }
    let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
    let id = symtab.intern(encoded);
    names.insert(raw.to_owned(), id);
    id
}

pub fn make_shared_state() -> (SharedState<'static, B64>, FixtureSymbols) {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let mut names = HashMap::new();

    let ctor_rtype = intern_raw(&mut symtab, &mut names, "RTYPE");
    let ctor_retire = intern_raw(&mut symtab, &mut names, "Retire_Success");
    let f_rs1 = intern_raw(&mut symtab, &mut names, "rs1");
    let f_rs2 = intern_raw(&mut symtab, &mut names, "rs2");
    let f_rd = intern_raw(&mut symtab, &mut names, "rd");

    // 预登记可回放 RISC-V 样本所需的构造器与字段名。
    for raw in [
        "LOAD",
        "Memory_Exception",
        "E_Load_Page_Fault",
        "tuple#%bv64_%union zExceptionType0",
        "tuple#%bv64_%union zExceptionType1",
        "tuple#%bv12_%bv5_%bv5_%bool_%i640",
        "tuple#%bv12_%bv5_%bv5_%bool_%i641",
        "tuple#%bv12_%bv5_%bv5_%bool_%i642",
        "tuple#%bv12_%bv5_%bv5_%bool_%i643",
        "tuple#%bv12_%bv5_%bv5_%bool_%i644",
        "bits",
        "base",
        "size",
        "attributes",
        "include_in_device_tree",
        "atomic_support",
        "cacheable",
        "coherent",
        "executable",
        "misaligned_fault",
        "read_idempotent",
        "readable",
        "reservability",
        "supports_cbo_zero",
        "writable",
        "write_idempotent",
    ] {
        intern_raw(&mut symtab, &mut names, raw);
    }

    // 注册枚举类型及成员，保证 SharedState::type_info 与 Val::Enum 编码/解码 100% 一致。
    let enum_groups: &[(&str, &[&str])] = &[
        ("Privilege", &["User", "Supervisor", "Machine"]),
        ("AtomicSupport", &["AMONone", "AMOSwap", "AMOLogical", "AMOArithmetic", "AMOCASW", "AMOCASD", "AMOCASQ"]),
        ("MisalignedFault", &["NoFault", "AccessFault", "AlignmentFault"]),
        ("Reservability", &["RsrvNone", "RsrvNonEventual", "RsrvEventual"]),
    ];

    let mut enum_defs: Vec<(Name, Vec<Name>)> = Vec::new();
    let mut enums_map: HashMap<String, EnumMember> = HashMap::new();
    for (enum_name, members) in enum_groups {
        let enum_id_name = intern_raw(&mut symtab, &mut names, enum_name);
        let mut member_ids = Vec::with_capacity(members.len());
        for (idx, m) in members.iter().enumerate() {
            let m_id = intern_raw(&mut symtab, &mut names, m);
            member_ids.push(m_id);
            enums_map.insert((*m).to_owned(), EnumMember { enum_id: EnumId::from_name(enum_id_name), member: idx });
        }
        enum_defs.push((enum_id_name, member_ids));
    }

    let mut shared = SharedState::<B64>::empty(symtab);
    for (enum_id_name, member_ids) in enum_defs {
        let count = member_ids.len();
        for (idx, &m_id) in member_ids.iter().enumerate() {
            shared.type_info.enum_members.insert(m_id, (idx, count, enum_id_name));
        }
        shared.type_info.enums.insert(enum_id_name, member_ids);
    }

    let syms = FixtureSymbols { ctor_rtype, ctor_retire, f_rs1, f_rs2, f_rd, names, enums: enums_map };
    (shared, syms)
}

fn json_to_val(value: &Value, syms: &FixtureSymbols) -> Val<B64> {
    let obj = value.as_object().expect("Val JSON 必须是对象");
    if obj.contains_key("unit") {
        Val::Unit
    } else if let Some(b) = obj.get("bool").and_then(Value::as_bool) {
        Val::Bool(b)
    } else if let Some(s) = obj.get("i64").and_then(Value::as_str) {
        Val::I64(s.parse().unwrap())
    } else if let Some(s) = obj.get("i128").and_then(Value::as_str) {
        Val::I128(s.parse().unwrap())
    } else if let Some(s) = obj.get("string").and_then(Value::as_str) {
        Val::String(s.to_owned())
    } else if let Some(bits) = obj.get("bits").and_then(Value::as_str) {
        let v = if bits.is_empty() { 0 } else { u64::from_str_radix(bits, 2).unwrap() };
        Val::Bits(B64::new(v, bits.len() as u32))
    } else if let Some(name) = obj.get("enum").and_then(Value::as_str) {
        Val::Enum(syms.enums[name])
    } else if let Some(ctor) = obj.get("ctor").and_then(Value::as_str) {
        Val::Ctor(syms.names[ctor], Box::new(json_to_val(&obj["value"], syms)))
    } else if let Some(fields) = obj.get("struct").and_then(Value::as_object) {
        Val::Struct(fields.iter().map(|(k, v)| (syms.names[k], json_to_val(v, syms))).collect())
    } else if let Some(items) = obj.get("list").and_then(Value::as_array) {
        Val::List(items.iter().map(|v| json_to_val(v, syms)).collect())
    } else if let Some(items) = obj.get("vector").and_then(Value::as_array) {
        Val::Vector(items.iter().map(|v| json_to_val(v, syms)).collect())
    } else {
        panic!("不支持的 Val JSON 形态：{value}")
    }
}

pub fn mk_record(record_id: usize, condition: Sym) -> RegionMergeRecord<B64> {
    RegionMergeRecord {
        record_id,
        parent_record: None,
        arm: "root",
        function: Name::from_u32(0),
        branch_pc: record_id,
        join: RegionPoint::Instruction(record_id + 1),
        condition,
        source_loc: SourceLoc::unknown(),
        depth: 0,
        outcome: RegionRecordOutcome::Merged,
        value_symbols: Arc::new(HashSet::new()),
        input_symbols: Arc::new(HashSet::new()),
        single_arm_reads: Arc::from([]),
        memory_reads: Arc::from([]),
    }
}

/// 构造最小可求解 `ResidentPath<B64>`（纯模型/DAG 跳转/目标范围测试）。
/// `selector_val` 唯一区分该路径，防止跨路径认证冲突；`num_guards` 个守卫位可被 SMT 独立翻转。
pub fn build_symbolic_path(
    clause_id: &str,
    signature: u64,
    selector_val: u64,
    terminal: Terminal,
    num_guards: usize,
) -> ResidentPath<B64> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let selector = solver.declare_bitvector(8, SourceLoc::unknown());
    let flags_width = num_guards.max(1) as u32;
    let flags = solver.declare_bitvector(flags_width, SourceLoc::unknown());
    let operand = solver.declare_bitvector(6, SourceLoc::unknown());
    let satp = solver.declare_bitvector(64, SourceLoc::unknown());
    solver.assert_eq(Exp::Var(selector), bits64(selector_val, 8));

    let mut recs = Vec::with_capacity(num_guards);
    for b in 0..num_guards {
        let g = solver.define_const(
            Exp::Eq(
                Box::new(Exp::Extract(b as u32, b as u32, Box::new(Exp::Var(flags)))),
                Box::new(bits64(1, 1)),
            ),
            SourceLoc::unknown(),
        );
        recs.push(mk_record(b, g));
    }

    let path = SamplePath {
        terminal,
        pre: BTreeMap::from([
            ("selector".into(), Val::Symbolic(selector)),
            ("flags".into(), Val::Symbolic(flags)),
            ("x1".into(), Val::Symbolic(operand)),
            ("satp".into(), Val::Symbolic(satp)),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
        ]),
        post: BTreeMap::from([
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x2".into(), Val::Symbolic(operand)),
        ]),
        result: Val::Unit,
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    ResidentPath {
        coverage: Default::default(),
        clause_id: clause_id.to_owned(),
        signature,
        checkpoint: checkpoint(&mut solver),
        path,
        records: recs.into(),
        pure_definitions: Vec::new(),
    }
}

/// 构造匹配 `build_symbolic_path` 的初始 `Sample`。
pub fn make_symbolic_seed(
    sample_id: u64,
    clause_id: &str,
    signature: u64,
    selector_val: u64,
    num_guards: usize,
    flags_val: u64,
    x1_val: u64,
) -> Sample {
    let flags_width = num_guards.max(1);
    Sample {
        clause_id: clause_id.to_owned(),
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id,
        mode: "merge".into(),
        path_signature: signature,
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("selector".into(), json!({"bits": format!("{selector_val:08b}")})),
            ("flags".into(), json!({"bits": format!("{flags_val:0width$b}", width = flags_width)})),
            ("x1".into(), json!({"bits": format!("{:06b}", x1_val & 0x3f)})),
            ("satp".into(), json!({"bits": format!("{:064b}", 0x8000_0000_0008_0200u64)})),
            ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
        ]),
        post_registers: BTreeMap::from([
            ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ("x2".into(), json!({"bits": format!("{:06b}", x1_val & 0x3f)})),
        ]),
        checks: Default::default(),
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"unit": true}),
        ret_val: "(_ unit)".into(),
        shadow: None,
    }
}

/// 构造可被 `Riscv64Isa::generate_case` 完整回放的最小 RISC-V 64 样本（带 `Memory_Exception` cause=13 以便同步触发已知缺陷规则与 Shadow 槽位）。
pub fn make_replayable_riscv_seed(sample_id: u64, clause_id: &str, signature: u64, word: u32) -> Sample {
    let bits = |value: u64, width: usize| json!({"bits": format!("{value:0width$b}")});
    let attributes = json!({"struct": {
        "atomic_support": {"enum": "AMONone"},
        "cacheable": {"bool": true},
        "coherent": {"bool": true},
        "executable": {"bool": true},
        "misaligned_fault": {"enum": "NoFault"},
        "read_idempotent": {"bool": true},
        "readable": {"bool": true},
        "reservability": {"enum": "RsrvEventual"},
        "supports_cbo_zero": {"bool": true},
        "writable": {"bool": true},
        "write_idempotent": {"bool": true}
    }});
    let result = json!({"ctor": "Memory_Exception", "value": {"struct": {
        "tuple#%bv64_%union zExceptionType0": bits(0x2000_0000, 64),
        "tuple#%bv64_%union zExceptionType1": {"ctor": "E_Load_Page_Fault", "value": {"unit": true}}
    }}});
    let ret_val = "(|Memory_Exception| (_ struct (|tuple#%bv64_%union zExceptionType0| #x0000000020000000) (|tuple#%bv64_%union zExceptionType1| (|E_Load_Page_Fault| (_ unit)))))".to_owned();
    let instruction = json!({"ctor": "LOAD", "value": {"struct": {
        "tuple#%bv12_%bv5_%bv5_%bool_%i640": bits(0, 12),
        "tuple#%bv12_%bv5_%bv5_%bool_%i641": bits(1, 5),
        "tuple#%bv12_%bv5_%bv5_%bool_%i642": bits(2, 5),
        "tuple#%bv12_%bv5_%bv5_%bool_%i643": {"bool": false},
        "tuple#%bv12_%bv5_%bv5_%bool_%i644": {"i64": "8"}
    }}});
    Sample {
        clause_id: clause_id.to_owned(),
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id,
        mode: "merge".into(),
        path_signature: signature,
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), bits(word as u64, 32)),
            ("$instruction".into(), instruction),
            ("PC".into(), bits(0x8000_1000, 64)),
            ("nextPC".into(), bits(0x8000_1004, 64)),
            ("x1".into(), bits(0x2000_0000, 64)),
            ("x2".into(), bits(0, 64)),
            ("satp".into(), bits(0, 64)),
            ("cur_privilege".into(), json!({"enum": "User"})),
            ("mstatus".into(), json!({"struct": {"bits": bits(0, 64)}})),
            (
                "pma_regions".into(),
                json!({"list": [{"struct": {
                    "base": bits(0x8000_0000, 64),
                    "size": bits(0x1000_0000, 64),
                    "attributes": attributes,
                    "include_in_device_tree": {"bool": true}
                }}]}),
            ),
        ]),
        post_registers: BTreeMap::from([
            ("nextPC".into(), bits(0x8000_1004, 64)),
            ("cur_privilege".into(), json!({"enum": "User"})),
        ]),
        checks: Default::default(),
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result,
        ret_val,
        shadow: None,
    }
}

/// 构造一条与 `seed` 100% 认证兼容、可被 `Riscv64Isa::generate_case` 完整回放、且可被 `fuzz::run` 变异的最小 `ResidentPath<B64>`。
pub fn build_replayable_path_from_seed(
    seed: &Sample,
    syms: &FixtureSymbols,
    clause_id: &str,
    signature: u64,
    selector_val: u64,
    num_guards: usize,
) -> (ResidentPath<B64>, Sample) {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);

    let selector = solver.declare_bitvector(8, SourceLoc::unknown());
    solver.assert_eq(Exp::Var(selector), bits64(selector_val, 8));
    let flags_width = num_guards.max(1) as u32;
    let flags = solver.declare_bitvector(flags_width, SourceLoc::unknown());
    let x3 = solver.declare_bitvector(64, SourceLoc::unknown());
    let x4 = solver.declare_bitvector(64, SourceLoc::unknown());
    let x5 = solver.declare_bitvector(64, SourceLoc::unknown());

    let mut recs = Vec::with_capacity(num_guards);
    for b in 0..num_guards {
        let g = solver.define_const(
            Exp::Eq(
                Box::new(Exp::Extract(b as u32, b as u32, Box::new(Exp::Var(flags)))),
                Box::new(bits64(1, 1)),
            ),
            SourceLoc::unknown(),
        );
        recs.push(mk_record(b, g));
    }

    let mut s = seed.clone();
    s.clause_id = clause_id.to_owned();
    s.path_signature = signature;
    s.pre_registers.insert("selector".into(), json!({"bits": format!("{selector_val:08b}")}));
    s.pre_registers.insert("flags".into(), json!({"bits": format!("{:0width$b}", 0u64, width = flags_width as usize)}));
    s.pre_registers.insert("x3".into(), json!({"bits": format!("{:064b}", 1u64)}));
    s.pre_registers.insert("x4".into(), json!({"bits": format!("{:064b}", 2u64)}));
    s.pre_registers.insert("x5".into(), json!({"bits": format!("{:064b}", 3u64)}));
    s.post_registers.insert("x6".into(), json!({"bits": format!("{:064b}", 1u64)}));
    s.post_registers.insert("x7".into(), json!({"bits": format!("{:064b}", 2u64)}));
    s.post_registers.insert("x8".into(), json!({"bits": format!("{:064b}", 3u64)}));

    let mut pre: BTreeMap<String, Val<B64>> =
        seed.pre_registers.iter().map(|(k, v)| (k.clone(), json_to_val(v, syms))).collect();
    pre.insert("selector".into(), Val::Symbolic(selector));
    pre.insert("flags".into(), Val::Symbolic(flags));
    pre.insert("x3".into(), Val::Symbolic(x3));
    pre.insert("x4".into(), Val::Symbolic(x4));
    pre.insert("x5".into(), Val::Symbolic(x5));

    let mut post: BTreeMap<String, Val<B64>> =
        seed.post_registers.iter().map(|(k, v)| (k.clone(), json_to_val(v, syms))).collect();
    post.insert("x6".into(), Val::Symbolic(x3));
    post.insert("x7".into(), Val::Symbolic(x4));
    post.insert("x8".into(), Val::Symbolic(x5));

    let result_val = json_to_val(&seed.result, syms);

    let path = SamplePath {
        terminal: Terminal::Normal,
        pre,
        post,
        result: result_val,
        memory: Vec::new(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };

    let resident = ResidentPath {
        coverage: Default::default(),
        clause_id: clause_id.to_owned(),
        signature,
        checkpoint: checkpoint(&mut solver),
        path,
        records: recs.into(),
        pure_definitions: Vec::new(),
    };
    (resident, s)
}

/// 构造具备真实 32-bit RISC-V `RTYPE ADD` 编码、`$instruction`、GPR `reads`/`writes` 语义与 `Retire_Success` 的辅助路径，
/// 供 `#[cfg(feature = "fuzz-shadow")]` 下真实调用 `ShadowCatalog::from_paths` 与 Shadow 合成逻辑。
pub fn build_shadow_capable_rtype_add_path(
    syms: &FixtureSymbols,
    clause_id: &str,
    signature: u64,
) -> ResidentPath<B64> {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);

    let gprs: BTreeMap<String, (Sym, Val<B64>)> = (1..32u8)
        .map(|i| {
            let s = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
            (format!("x{i}"), (s, Val::Symbolic(s)))
        })
        .collect();

    let mk_rx_mux = |solver: &mut Solver<B64>, idx_exp: Exp<Sym>| -> Sym {
        let mut mux = Exp::Bits64(B64::new(0, 64));
        for i in 1..32u8 {
            let (pre_sym, _) = gprs[&format!("x{i}")];
            mux = Exp::Ite(
                Box::new(Exp::Eq(Box::new(idx_exp.clone()), Box::new(Exp::Bits64(B64::new(i as u64, 5))))),
                Box::new(Exp::Var(pre_sym)),
                Box::new(mux),
            );
        }
        solver.define_const(mux, SourceLoc::unknown())
    };

    let rs1 = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
    let rs2 = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
    let rd = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
    // 32-bit RTYPE ADD: [7'b0, rs2(5), rs1(5), 3'b0, rd(5), 7'b0110011]
    let expected_enc = Exp::Concat(
        Box::new(Exp::Bits64(B64::new(0, 7))),
        Box::new(Exp::Concat(
            Box::new(Exp::Var(rs2)),
            Box::new(Exp::Concat(
                Box::new(Exp::Var(rs1)),
                Box::new(Exp::Concat(
                    Box::new(Exp::Bits64(B64::new(0, 3))),
                    Box::new(Exp::Concat(Box::new(Exp::Var(rd)), Box::new(Exp::Bits64(B64::new(0x33, 7))))),
                )),
            )),
        )),
    );
    let enc = solver.define_const(expected_enc, SourceLoc::unknown());
    let v1 = mk_rx_mux(&mut solver, Exp::Var(rs1));
    let v2 = mk_rx_mux(&mut solver, Exp::Var(rs2));
    let sum = solver.define_const(Exp::Bvadd(Box::new(Exp::Var(v1)), Box::new(Exp::Var(v2))), SourceLoc::unknown());

    let mut pre = BTreeMap::new();
    let mut post = BTreeMap::new();
    let mut guards = BTreeMap::new();
    for i in 1..32u8 {
        let name = format!("x{i}");
        let (pre_s, pre_v) = gprs[&name].clone();
        let g_sym = solver.define_const(
            Exp::Eq(Box::new(Exp::Var(rd)), Box::new(Exp::Bits64(B64::new(i as u64, 5)))),
            SourceLoc::unknown(),
        );
        pre.insert(name.clone(), pre_v);
        post.insert(name.clone(), Val::Guarded(g_sym, Box::new((Val::Symbolic(sum), Val::Symbolic(pre_s)))));
        guards.insert(name, Exp::Var(g_sym));
    }
    guards.insert("fcsr".into(), Exp::Bool(false));
    guards.insert("vtype".into(), Exp::Bool(false));
    guards.insert("vl".into(), Exp::Bool(false));

    let inst = Val::Ctor(
        syms.ctor_rtype,
        Box::new(Val::Struct(
            [(syms.f_rs1, Val::Symbolic(rs1)), (syms.f_rs2, Val::Symbolic(rs2)), (syms.f_rd, Val::Symbolic(rd))]
                .into_iter()
                .collect(),
        )),
    );
    pre.insert("$instruction".into(), inst);
    pre.insert("$encoding".into(), Val::Symbolic(enc));

    ResidentPath {
        coverage: Default::default(),
        clause_id: clause_id.to_owned(),
        signature,
        checkpoint: checkpoint(&mut solver),
        path: SamplePath {
            terminal: Terminal::Normal,
            pre,
            post,
            result: Val::Ctor(syms.ctor_retire, Box::new(Val::Unit)),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: guards,
        },
        records: Vec::new().into(),
        pure_definitions: Vec::new(),
    }
}
