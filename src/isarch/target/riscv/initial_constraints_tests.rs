//! 初态约束的等价证明；旧规则只作为测试参照保留。
use super::*;
use isla_lib::bitvector::b64::B64;
use isla_lib::ir::Def;
use isla_lib::smt::{Config, Context, Event, SmtResult};

struct LegacyDomain {
    supports_s: bool,
    supports_u: bool,
    supports_h: bool,
}
impl LegacyDomain {
    fn mpp_values(&self) -> Vec<u64> {
        vec![0, 1, 3]
    }
}

fn legacy_constraints(
    target: &mut RV64<B64>,
    lets: &Bindings<B64>,
    shared_state: &SharedState<B64>,
    solver: &mut Solver<B64>,
) -> Result<(), ExecError> {
    let symtab = &shared_state.symtab;
    let privilege = target.pre_state.get_from_str("cur_privilege", symtab);
    let mstatus = target.pre_state.get_from_str("mstatus", symtab);
    match (privilege, mstatus) {
        (Some(_), Some(_)) => {
            if integer_let_from_lets(lets, symtab, "xlen") != 64 {
                panic!("防御性编程：RV64 pre-state 的 let xlen 不是 64");
            }
            let domain = LegacyDomain { supports_s: true, supports_u: true, supports_h: false };

            let privilege_exp = smt_value(privilege.unwrap(), SourceLoc::unknown())?;
            let mut allowed = vec!["zMachine"];
            if domain.supports_s {
                allowed.push("zSupervisor");
            }
            if domain.supports_u {
                allowed.push("zUser");
            }
            if domain.supports_h && domain.supports_s {
                allowed.push("zVirtualSupervisor");
            }
            if domain.supports_h && domain.supports_u {
                allowed.push("zVirtualUser");
            }
            let allowed_exp = allowed
                .into_iter()
                .map(|member_name| {
                    let member = EnumMember::from_name(symtab.lookup(member_name), shared_state);
                    smtlib::Exp::Eq(Box::new(privilege_exp.clone()), Box::new(smtlib::Exp::Enum(member)))
                })
                .reduce(|lhs, rhs| smtlib::Exp::Or(Box::new(lhs), Box::new(rhs)))
                .unwrap();
            solver.assert(allowed_exp);

            let mut bits = mstatus.unwrap();
            let mstatus_exp = loop {
                match bits {
                    Val::Struct(fields) => {
                        if fields.len() != 1 {
                            panic!("防御性编程：mstatus 不是单字段 bitfield struct");
                        }
                        bits = fields.values().next().unwrap();
                    }
                    _ => break smt_value(bits, SourceLoc::unknown())?,
                }
            };
            for (high, low, enabled) in [(35, 34, domain.supports_s), (33, 32, domain.supports_u)] {
                solver.assert_eq(
                    smtlib::Exp::Extract(high, low, Box::new(mstatus_exp.clone())),
                    smtlib::bits64(if enabled { 2 } else { 0 }, 2),
                );
            }
            // 排除保留编码与未实现的 S 模式，同时保留现行 Sail 的 MPP=0 reset 初态。
            let mpp_exp = smtlib::Exp::Extract(12, 11, Box::new(mstatus_exp));
            let allowed_mpp = domain
                .mpp_values()
                .into_iter()
                .map(|value| smtlib::Exp::Eq(Box::new(mpp_exp.clone()), Box::new(smtlib::bits64(value, 2))))
                .reduce(|lhs, rhs| smtlib::Exp::Or(Box::new(lhs), Box::new(rhs)))
                .unwrap();
            solver.assert(allowed_mpp);
        }
        (None, None) => (),
        _ => panic!("防御性编程：RV64 cur_privilege 与 mstatus 必须同时存在于 pre-state"),
    }

    // RV64 的向量状态要求 vtype 与 vl 成对合法，因此从已符号化的 pre-state 中取出二者。
    let pre_state = target.pre_state();
    let (Some(vtype), Some(vl)) = (pre_state.get_from_str("vtype", symtab), pre_state.get_from_str("vl", symtab))
    else {
        return Ok(());
    };

    // Sail 可能用单字段结构包装寄存器值；逐层取出实际位向量后再构造 SMT 表达式。
    let mut vtype_value = vtype;
    let vtype_exp = loop {
        match vtype_value {
            Val::Struct(fields) => {
                if fields.len() != 1 {
                    panic!("防御性编程：向量上下文寄存器 vtype 的结构字段数为 {}，无法提取位向量", fields.len());
                }
                vtype_value = fields.values().next().expect("防御性编程：非空结构缺少字段值");
            }
            _ => break smt_value(vtype_value, SourceLoc::unknown())?,
        }
    };
    let mut vl_value = vl;
    let vl_exp = loop {
        match vl_value {
            Val::Struct(fields) => {
                if fields.len() != 1 {
                    panic!("防御性编程：向量上下文寄存器 vl 的结构字段数为 {}，无法提取位向量", fields.len());
                }
                vl_value = fields.values().next().expect("防御性编程：非空结构缺少字段值");
            }
            _ => break smt_value(vl_value, SourceLoc::unknown())?,
        }
    };

    // 枚举 RVV 允许的 SEW/LMUL 编码，先按 ELEN 排除会进入 vill 的组合，再根据 VLEN 计算 VLMAX。
    let vlen_bits = u64::from(
        u32::try_from(integer_let_from_lets(lets, symtab, "vlen"))
            .unwrap_or_else(|err| panic!("防御性编程：let vlen 不能作为 bitvector 宽度: {}", err)),
    );
    let elen_bits = u64::try_from(integer_let_from_lets(lets, symtab, "elen"))
        .unwrap_or_else(|err| panic!("防御性编程：let elen 不是有效的位宽: {}", err));
    let mut bounds = Vec::new();
    for vsew in 0_u64..=3 {
        let sew = 1_u64 << (vsew + 3);
        for vlmul in [0_u64, 1, 2, 3, 5, 6, 7] {
            let (lmul_numerator, lmul_denominator) = match vlmul {
                0..=3 => (1_u64 << vlmul, 1),
                5 => (1, 8),
                6 => (1, 4),
                7 => (1, 2),
                _ => panic!("防御性编程：非法的 LMUL 编码 {}", vlmul),
            };
            // Sail/RVV 要求 SEW <= LMUL * ELEN；交叉相乘以精确处理分数 LMUL。
            let sew_scaled = u128::from(sew) * u128::from(lmul_denominator);
            let elen_scaled = u128::from(elen_bits) * u128::from(lmul_numerator);
            if sew_scaled > elen_scaled {
                continue;
            }
            let numerator = vlen_bits * lmul_numerator;
            let denominator = sew * lmul_denominator;
            if numerator >= denominator {
                bounds.push(((vsew << 3) | vlmul, numerator / denominator));
            }
        }
    }

    // 普通状态要求 vtype 编码合法且 vl 不超过对应 VLMAX。
    let legal_vtype = bounds
        .into_iter()
        .map(|(vtype_low_bits, vlmax)| {
            smtlib::Exp::And(
                Box::new(smtlib::Exp::Eq(
                    Box::new(smtlib::Exp::Bvand(Box::new(vtype_exp.clone()), Box::new(smtlib::bits64(0x3f, 64)))),
                    Box::new(smtlib::bits64(vtype_low_bits, 64)),
                )),
                Box::new(smtlib::Exp::Bvule(Box::new(vl_exp.clone()), Box::new(smtlib::bits64(vlmax, 64)))),
            )
        })
        .reduce(|lhs, rhs| smtlib::Exp::Or(Box::new(lhs), Box::new(rhs)))
        .expect("防御性编程：当前 VLEN 不支持任何合法的 SEW/LMUL 组合");
    let legal_context = smtlib::Exp::And(
        Box::new(smtlib::Exp::Bvule(Box::new(vtype_exp.clone()), Box::new(smtlib::bits64(0xff, 64)))),
        Box::new(legal_vtype),
    );
    // vill 状态只允许 vill 位置位，其余位为零，并要求 vl 同时为零。
    let vill_context = smtlib::Exp::And(
        Box::new(smtlib::Exp::Eq(Box::new(vtype_exp), Box::new(smtlib::bits64(1_u64 << 63, 64)))),
        Box::new(smtlib::Exp::Eq(Box::new(vl_exp), Box::new(smtlib::bits64(0, 64)))),
    );
    // 将两类合法状态的并集加入求解器，排除当前执行路径上的非法向量 pre-state。
    solver.assert(smtlib::Exp::Or(Box::new(legal_context), Box::new(vill_context)));

    Ok(())
}

fn prove_equivalence(vector: bool) {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let defs: Vec<Def<Name, B64>> = isla_lib::ir_parser::IrParser::new()
        .parse(
            &mut symtab,
            isla_lib::ir_lexer::new_ir_lexer(
                r#"
enum zPrivilege { zUser, zVirtualUser, zSupervisor, zVirtualSupervisor, zMachine }
struct zMstatus { zbits: %bv64 }
struct zVtype { zbits: %bv64 }
register zcur_privilege : %enum zPrivilege
register zmstatus : %struct zMstatus
register zvtype : %struct zVtype
register zvl : %bv64
"#,
            ),
        )
        .unwrap();
    let xlen = symtab.intern("zxlen");
    let vlen = symtab.intern("zvlen");
    let elen = symtab.intern("zelen");
    let pc = symtab.intern("zPC");
    let types = IRTypeInfo::new(&defs);
    let mut shared = SharedState::empty(symtab);
    shared.type_info = types;
    for def in &defs {
        if let Def::Register(name, ty, _) = def {
            shared.registers.insert(*name, ty.clone());
        }
    }
    let mut lets = Bindings::default();
    for (name, value) in [(xlen, 64), (vlen, 128), (elen, 64)] {
        lets.insert(name, UVal::Init(Val::I64(value)));
    }
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut target = RV64::default();
    let mut regs = RegisterBindings::new();
    let names = if vector { vec!["vtype", "vl"] } else { vec!["cur_privilege", "mstatus"] };
    for text in names {
        let name = shared.symtab.lookup(&zencode::encode(text));
        let value = symbolic(&shared.registers[&name], &shared, &mut solver, SourceLoc::unknown()).unwrap();
        target.pre_state.insert(name, value.clone());
        regs.insert(name, false, UVal::Init(value));
    }
    let cp = isla_lib::smt::checkpoint(&mut solver);
    legacy_constraints(&mut target, &lets, &shared, &mut solver).unwrap();
    let old = solver
        .trace()
        .to_vec()
        .into_iter()
        .filter_map(|event| match event {
            Event::Smt(smtlib::Def::Assert(exp), _, _) => Some(exp.clone()),
            _ => None,
        })
        .reduce(|a, b| smtlib::Exp::And(Box::new(a), Box::new(b)))
        .unwrap();
    // 同一组符号、两台求解器；分别检查新且非旧、旧且非新。
    let mut configured = Solver::from_checkpoint(&context, cp.clone());
    let source: toml::Value = include_str!("../../../../configs/riscv64_difftest.toml").parse().unwrap();
    let mut selected_config: toml::Value = r#"pc = "PC"
assembler = "as"
objdump = "objdump"
nm = "nm"
linker = "ld"
[mmu]
page_table_base = "0"
page_size = "4096"
s2_page_table_base = "0"
s2_page_size = "4096"
[threads]
base = "0"
top = "4096"
stride = "4096"
[symbolic_addrs]
base = "4096"
top = "8192"
stride = "16"
"#
    .parse()
    .unwrap();
    for section in ["constraints", "symbolic_registers"] {
        selected_config.as_table_mut().unwrap().insert(section.into(), source[section].clone());
    }
    assert_eq!(shared.symtab.to_str(pc), "zPC");
    let config = isla_lib::config::ISAConfig::<B64>::parse(
        &selected_config.to_string(),
        None,
        &shared.symtab,
        &shared.type_info,
    )
    .unwrap();
    if !vector {
        target.symbolic_csrs = config.symbolic_registers.clone();
        target.apply_symbolic_csrs_to_registers(&mut regs, &shared, &Bindings::default(), &mut configured).unwrap();
    }
    let selected: Vec<_> = config
        .initial_constraints
        .into_iter()
        .filter(|exp| {
            let mut has_vector = false;
            let mut has_vstart = false;
            exp.map_var(&mut |loc| {
                if loc.id() == zencode::encode("vtype") {
                    has_vector = true;
                }
                if loc.id() == zencode::encode("vstart") {
                    has_vstart = true;
                }
                Ok::<_, String>(smtlib::Exp::<Sym>::Bool(true))
            })
            .unwrap();
            // 历史规则没有 vstart 域；这里只证明原有域的等价，新增域由配置全值测试覆盖。
            !has_vstart && has_vector == vector
        })
        .collect();
    regs.apply_constraints(&selected, &lets, &shared, &mut configured, SourceLoc::unknown()).unwrap();
    let new = configured
        .trace()
        .to_vec()
        .into_iter()
        .filter_map(|event| match event {
            Event::Smt(smtlib::Def::Assert(exp), _, _) => Some(exp.clone()),
            _ => None,
        })
        .reduce(|a, b| smtlib::Exp::And(Box::new(a), Box::new(b)))
        .unwrap();
    assert_eq!(
        configured.check_sat_with(&smtlib::Exp::Not(Box::new(old)), SourceLoc::unknown()),
        SmtResult::Unsat,
        "新约束必须蕴含旧规则"
    );
    assert_eq!(
        solver.check_sat_with(&smtlib::Exp::Not(Box::new(new)), SourceLoc::unknown()),
        SmtResult::Unsat,
        "旧规则必须蕴含新约束"
    );
}

#[test]
fn configured_domain_equivalent_to_legacy_rules() {
    prove_equivalence(false);
}
#[test]
fn configured_rvv_equivalent_to_legacy_rules() {
    prove_equivalence(true);
}

#[test]
fn pmp_initial_domain_preserves_only_supported_address_modes() {
    use isla_lib::executor::{execute_ir_function_with_checkpoint_and_limits, ExecutionOptions, TaskState};
    use isla_lib::ir::{ExitCause, Exp, Instr, Loc, RETURN};
    use isla_lib::smt::checkpoint;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let function = symtab.intern("zmatch_address_mode");
    let selected = symtab.intern("zselected");
    let grain_ok = symtab.intern("zgrain_ok");
    let grain_name = symtab.intern("zsys_pmp_grain");
    let register = symtab.intern("zpmpcfg_n");
    let entry = symtab.intern("zPmpcfg_ent");
    let bits = symtab.intern("zbits");
    let info = SourceLoc::unknown();
    let defs = vec![
        Def::Struct(entry, vec![(bits, Ty::Bits(8))]),
        Def::Register(register, Ty::FixedVector(64, Box::new(Ty::Struct(entry))), vec![]),
        Def::Val(function, vec![Ty::Bool, Ty::Bool], Ty::Bool),
        Def::Fn(
            function,
            vec![selected, grain_ok],
            vec![
                Instr::Jump(Exp::Id(selected), 3, info),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info),
                Instr::Goto(7),
                Instr::Jump(Exp::Id(grain_ok), 5, info),
                Instr::Exit(ExitCause::AssertionFailure, info),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info),
                Instr::Goto(7),
                Instr::End,
            ],
        ),
    ];
    let shared = SharedState::new(
        symtab,
        &defs,
        IRTypeInfo::new(&defs),
        HashSet::new(),
        HashSet::new(),
        HashSet::new(),
        vec![],
        vec![],
        vec![],
    );
    let config: toml::Value = include_str!("../../../../configs/riscv64_xiangshan_fullsym.toml").parse().unwrap();
    let constraints: Vec<_> = config["constraints"]["initial"]
        .as_array()
        .unwrap()
        .iter()
        .map(|rule| rule.as_str().unwrap())
        .filter(|rule| rule.contains("pmpcfg_n"))
        .map(|rule| isla_lib::smt_parser::ExpParser::new().parse(rule).unwrap())
        .collect();

    for grain in [0, 10] {
        let mut lets = Bindings::default();
        lets.insert(grain_name, UVal::Init(Val::I64(grain)));
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut regs = RegisterBindings::new();
        regs.insert(register, false, UVal::Uninit(&shared.registers[&register]));
        regs.apply_constraints(&constraints, &lets, &shared, &mut solver, info).unwrap();
        let Val::Vector(entries) = regs.get(register, &shared, &mut solver, info).unwrap().unwrap() else { panic!() };
        let fields = entries
            .iter()
            .map(|entry| {
                let Val::Struct(fields) = entry else { panic!() };
                let value = smt_value(&fields[&bits], info).unwrap();
                smtlib::Exp::Extract(4, 3, Box::new(value))
            })
            .collect::<Vec<_>>();
        let mode_is =
            |index: usize, mode| smtlib::Exp::Eq(Box::new(fields[index].clone()), Box::new(smtlib::bits64(mode, 2)));
        // 用同一组符号模拟匹配编码后的 NA4 分支，保留断言失败的正常观察入口。
        let selected = solver.define_const(mode_is(0, 2), info);
        let initial = checkpoint(&mut solver);
        let results = std::cell::RefCell::new(Vec::new());
        execute_ir_function_with_checkpoint_and_limits(
            "zmatch_address_mode",
            &[Val::Symbolic(selected), Val::Bool(grain == 0)],
            &shared,
            &regs,
            &lets,
            &results,
            &|_, _, outcome, _, _, results| {
                use isla_lib::executor::Run;
                match outcome {
                    Ok((Run::Finished(Val::Bool(value)), _)) => results.borrow_mut().push(Ok(value)),
                    Err((error, _)) => results.borrow_mut().push(Err(error)),
                    Ok((Run::Dead, _)) => (),
                    _ => panic!("出现意外终态"),
                }
            },
            initial,
            None,
            TaskState::new().with_execution_options(ExecutionOptions::default()).with_region_observations(false, true),
        );
        let mut results = results.into_inner().into_iter().collect::<Result<Vec<_>, _>>().unwrap();
        results.sort_unstable();
        assert_eq!(results, if grain == 0 { vec![false, true] } else { vec![false] }, "G={grain}");

        for index in 0..fields.len() {
            for mode in 0..4 {
                assert_eq!(
                    solver.check_sat_with(&mode_is(index, mode), info),
                    if grain >= 1 && mode == 2 { SmtResult::Unsat } else { SmtResult::Sat },
                    "G={grain}，PMP 项 {index}，A={mode}"
                );
            }
        }
    }
}

#[test]
fn setup_pre_state_resolves_vector_anybits_from_vlen() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut symtab = Symtab::new();
    let vr0_text = zencode::encode("vr0");
    let vlen_text = zencode::encode("vlen");
    let vr0_name = symtab.intern(&vr0_text);
    let vlen_name = symtab.intern(&vlen_text);
    let mut shared_state = SharedState::empty(symtab);
    shared_state.registers.insert(vr0_name, Ty::AnyBits);
    let mut regs = RegisterBindings::new();
    let vr0_ty = Ty::AnyBits;
    regs.insert(vr0_name, false, UVal::Uninit(&vr0_ty));
    let mut lets = Bindings::default();
    lets.insert(vlen_name, UVal::Init(Val::I64(128)));
    let mut target = RV64::default();

    target.setup_pre_state(&mut regs, &lets, &shared_state, &mut solver, &HashMap::new()).unwrap();

    let vr0 = match target.pre_state().get(&vr0_name).unwrap() {
        Val::Symbolic(sym) => *sym,
        value => panic!("防御性编程：vr0 未被符号化: {:?}", value),
    };
    assert_eq!(solver.length(vr0), Some(128));
}

#[test]
fn ibex_initial_mstatus_allows_only_implemented_fields_and_privileges() {
    use isla_lib::{
        config::{read_merged_config, ISAConfig},
        init::initialize_architecture,
        ir::AssertionMode,
    };
    use std::path::Path;
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let merged = read_merged_config(&Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv32_ibex.toml")).unwrap();
    let mut symtab = Symtab::new();
    let source = r#"
enum zPrivilege { zUser, zSupervisor, zMachine }
struct zMstatus { zbits: %bv64 }
struct zMisa { zbits: %bv32 }
register zcur_privilege : %enum zPrivilege
register zmstatus : %struct zMstatus
register zmisa : %struct zMisa
register zmepc : %bv32
"#;
    let mut defs: Vec<Def<Name, B64>> =
        isla_lib::ir_parser::IrParser::new().parse(&mut symtab, isla_lib::ir_lexer::new_ir_lexer(source)).unwrap();
    symtab.intern("zpc");
    let types = IRTypeInfo::new(&defs);
    let mut selected: toml::Value = include_str!("../../../../test/linearize/base.toml").parse().unwrap();
    for section in ["symbolic_registers", "constraints"] {
        if let Some(value) = merged.get(section) {
            selected.as_table_mut().unwrap().insert(section.into(), value.clone());
        }
    }
    let config = ISAConfig::parse(&selected.to_string(), None, &symtab, &types).unwrap();
    let arch = initialize_architecture(&mut defs, symtab, types, &config, AssertionMode::Optimistic, false);
    let shared = &arch.shared_state;
    let mut target = RV32::default();
    target.symbolic_csrs = config.symbolic_registers;
    let info = SourceLoc::unknown();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let mut regs = arch.regs;
    target.setup_pre_state(&mut regs, &arch.lets, shared, &mut solver, &HashMap::new()).unwrap();
    target.apply_symbolic_csrs_to_registers(&mut regs, shared, &arch.lets, &mut solver).unwrap();
    regs.apply_constraints(&shared.initial_constraints, &arch.lets, shared, &mut solver, info).unwrap();
    let Val::Struct(fields) = regs.get_last_if_initialized(shared.symtab.lookup("zmstatus")).unwrap() else { panic!() };
    let bits = smt_value(&fields[&shared.symtab.lookup("zbits")], info).unwrap();
    for (status, expected) in [
        (0x1000, SmtResult::Unsat),
        (0x0800, SmtResult::Unsat),
        (0x0001, SmtResult::Unsat),
        (0, SmtResult::Sat),
        (0x1800, SmtResult::Sat),
        (0x22_0088, SmtResult::Sat),
        (0x22_1888, SmtResult::Sat),
    ] {
        let eq = smtlib::Exp::Eq(Box::new(bits.clone()), Box::new(smtlib::bits64(status, 64)));
        assert_eq!(solver.check_sat_with(&eq, info), expected, "mstatus={status:#x}");
    }
    let reserved_bits = smtlib::Exp::Bvand(Box::new(bits), Box::new(smtlib::bits64(!0x22_1888, 64)));
    let reserved_set =
        smtlib::Exp::Not(Box::new(smtlib::Exp::Eq(Box::new(reserved_bits), Box::new(smtlib::bits64(0, 64)))));
    assert_eq!(solver.check_sat_with(&reserved_set, info), SmtResult::Unsat);
}

#[test]
fn platform_initial_epc_bit_zero_is_read_only() {
    use isla_lib::config::{read_merged_config, ISAConfig};
    use std::path::Path;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    for (file, width, registers) in [
        ("riscv32_ibex.toml", 32, &["zmepc"][..]),
        ("riscv32_vexriscv.toml", 32, &["zmepc"][..]),
        ("riscv64_boom.toml", 64, &["zmepc", "zsepc"][..]),
        ("riscv64_rocket.toml", 64, &["zmepc", "zsepc"][..]),
        ("riscv64_cva6.toml", 64, &["zmepc", "zsepc"][..]),
        ("riscv64_cva6_rva20s64.toml", 64, &["zmepc", "zsepc"][..]),
        ("riscv64_vexiiriscv.toml", 64, &["zmepc", "zsepc"][..]),
        ("riscv64_ara.toml", 64, &["zmepc", "zsepc"][..]),
        ("riscv64_xiangshan.toml", 64, &["zmepc", "zsepc"][..]),
    ] {
        let config_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs");
        let merged = read_merged_config(&config_dir.join(file)).unwrap();
        let mut symtab = Symtab::new();
        symtab.intern("zpc");
        let names: Vec<_> = registers.iter().map(|name| symtab.intern(name)).collect();
        let mut shared = SharedState::<B64>::empty(symtab);
        shared.registers.extend(names.iter().map(|&name| (name, Ty::Bits(width))));
        let mut selected: toml::Value = include_str!("../../../../test/linearize/base.toml").parse().unwrap();
        if let Some(constraints) = merged.get("constraints") {
            selected.as_table_mut().unwrap().insert("constraints".into(), constraints.clone());
        }
        let config = ISAConfig::<B64>::parse(&selected.to_string(), None, &shared.symtab, &shared.type_info).unwrap();
        // 其余平台约束由对应的前态测试覆盖；这里仅构造 EPC 寄存器。
        let constraints: Vec<_> = config
            .initial_constraints
            .into_iter()
            .filter(|exp| {
                exp.subexpressions().any(|term| {
                    matches!(term, smtlib::Exp::Var(reference) if shared.symtab.get_loc(reference).is_some_and(|loc| names.contains(&loc.id())))
                })
            })
            .collect();
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        let mut regs = RegisterBindings::new();
        let info = SourceLoc::unknown();
        for &name in &names {
            regs.insert(name, false, UVal::Uninit(&shared.registers[&name]));
        }
        regs.apply_constraints(&constraints, &Bindings::default(), &shared, &mut solver, info).unwrap();
        for name in names {
            let epc = smt_value(regs.get(name, &shared, &mut solver, info).unwrap().unwrap(), info).unwrap();
            let low = smtlib::Exp::Extract(1, 0, Box::new(epc));
            for (bits, expected) in
                [(0b00, SmtResult::Sat), (0b01, SmtResult::Unsat), (0b10, SmtResult::Sat), (0b11, SmtResult::Unsat)]
            {
                let eq = smtlib::Exp::Eq(Box::new(low.clone()), Box::new(smtlib::bits64(bits, 2)));
                assert_eq!(
                    solver.check_sat_with(&eq, info),
                    expected,
                    "{file} {} {bits:02b}",
                    shared.symtab.to_str(name)
                );
            }
        }
    }
}

#[test]
fn cva6_profiles_constrain_hart_supports_and_initial_csrs() {
    use crate::isarch::exec::concrete_function_result;
    use isla_lib::{
        config::{read_merged_config, ISAConfig},
        init::initialize_architecture,
        ir::AssertionMode,
    };
    use std::path::Path;
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    for (file, original) in [("riscv64_cva6.toml", true), ("riscv64_cva6_rva20s64.toml", false)] {
        let merged = read_merged_config(&Path::new(env!("CARGO_MANIFEST_DIR")).join("configs").join(file)).unwrap();
        let mut symtab = Symtab::new();
        let source = r#"
enum zPrivilege { zUser, zSupervisor, zMachine }
enum zextension { zExt_M, zExt_Svnapot, zExt_B, zExt_Zba, zExt_Zbb, zExt_Zbc, zExt_Zbs,
    zExt_Zbkb, zExt_Zbkc, zExt_Zbkx, zExt_Zknd, zExt_Zkne, zExt_Zknh, zExt_Zicbom,
    zExt_Svpbmt, zExt_Svrsw60t59b, zExt_Sv48, zExt_Sv57, zExt_Zicbozz }
struct zCsr { zbits: %bv64 }
struct zPmpcfg_ent { zbits: %bv8 }
register zcur_privilege : %enum zPrivilege
register zmstatus : %struct zCsr
register zmisa : %struct zCsr
register zmenvcfg : %struct zCsr
register zsenvcfg : %struct zCsr
register zsatp : %bv64
register zmepc : %bv64
register zsepc : %bv64
register zpmpcfg_n : %fvec(64, %struct zPmpcfg_ent)
register zpmpaddr_n : %fvec(64, %bv64)
val zhartSupports : (%enum zextension) -> %bool
fn zhartSupports(zext) {
  return = true;
  end;
}
"#;
        let mut defs: Vec<Def<Name, B64>> =
            isla_lib::ir_parser::IrParser::new().parse(&mut symtab, isla_lib::ir_lexer::new_ir_lexer(source)).unwrap();
        symtab.intern("zpc");
        let types = IRTypeInfo::new(&defs);
        let mut selected: toml::Value = include_str!("../../../../test/linearize/base.toml").parse().unwrap();
        for section in ["symbolic_registers", "constraints"] {
            selected.as_table_mut().unwrap().insert(section.into(), merged[section].clone());
        }
        let mut config = ISAConfig::parse(&selected.to_string(), None, &symtab, &types).unwrap();
        cva6::configure(&merged, &symtab, &mut defs, &mut config).unwrap();
        let arch = initialize_architecture(&mut defs, symtab, types, &config, AssertionMode::Optimistic, false);
        let shared = &arch.shared_state;
        for (name, supported) in [
            ("zExt_Svnapot", original),
            ("zExt_Zbc", original),
            ("zExt_Zicbom", !original),
            ("zExt_Svpbmt", false),
            ("zExt_M", true),
        ] {
            let ext = Val::Enum(EnumMember::from_name(shared.symtab.lookup(name), shared));
            assert_eq!(
                concrete_function_result("zhartSupports", ext, shared, &arch.regs, &arch.lets).unwrap(),
                Val::Bool(supported),
                "{name}"
            );
        }
        let mut target = RV64::default();
        target.symbolic_csrs = config.symbolic_registers;
        let info = SourceLoc::unknown();
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        let mut regs = arch.regs;
        target.apply_symbolic_csrs_to_registers(&mut regs, shared, &arch.lets, &mut solver).unwrap();
        regs.apply_constraints(&shared.initial_constraints, &arch.lets, shared, &mut solver, info).unwrap();
        let reg = |name| regs.get_last_if_initialized(shared.symtab.lookup(name)).unwrap();
        let bits = |value: &Val<B64>| {
            let Val::Struct(fields) = value else { panic!() };
            smt_value(&fields[&shared.symtab.lookup("zbits")], info).unwrap()
        };
        let eq = |exp, value, width| smtlib::Exp::Eq(Box::new(exp), Box::new(smtlib::bits64(value, width)));
        for (status, legal) in [
            (0xa00000000, true),
            (0xa00002000, true),
            (0xa00004000, true),
            (0x8000000a00006000, true),
            (0xa00006000, false),
            (0xa00008000, false),
            (0xa00001000, false),
            (0xa00000040, false),
            (0x3a00000040, original),
        ] {
            assert_eq!(
                solver.check_sat_with(&eq(bits(reg("zmstatus")), status, 64), info),
                if legal { SmtResult::Sat } else { SmtResult::Unsat },
                "{file} / {status:#x}"
            );
        }
        let different = smtlib::Exp::Not(Box::new(smtlib::Exp::Eq(
            Box::new(bits(reg("zmenvcfg"))),
            Box::new(bits(reg("zsenvcfg"))),
        )));
        assert_eq!(solver.check_sat_with(&different, info), if original { SmtResult::Unsat } else { SmtResult::Sat });
        for name in ["zmenvcfg", "zsenvcfg"] {
            assert_eq!(solver.check_sat_with(&eq(bits(reg(name)), 2, 64), info), SmtResult::Unsat);
            assert_eq!(solver.check_sat_with(&eq(bits(reg(name)), 1, 64), info), SmtResult::Sat);
        }
        let Val::Vector(cfg) = reg("zpmpcfg_n") else { panic!() };
        let Val::Vector(addr) = reg("zpmpaddr_n") else { panic!() };
        assert_eq!(solver.check_sat_with(&eq(bits(&cfg[7]), 0x1f, 8), info), SmtResult::Sat);
        assert_eq!(solver.check_sat_with(&eq(bits(&cfg[7]), 0x17, 8), info), SmtResult::Unsat);
        assert_eq!(solver.check_sat_with(&eq(bits(&cfg[8]), 0x1f, 8), info), SmtResult::Unsat);
        assert_eq!(solver.check_sat_with(&eq(smt_value(&addr[63], info).unwrap(), 1, 64), info), SmtResult::Unsat);
    }
}

#[test]
fn chipyard_initial_fs_and_misa_domains() {
    use isla_lib::{
        config::{read_merged_config, ISAConfig},
        init::initialize_architecture,
        ir::AssertionMode,
    };
    use std::path::Path;
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    for (file, intermediate_fs) in [("riscv64_rocket.toml", SmtResult::Unsat), ("riscv64_boom.toml", SmtResult::Sat)] {
        let merged = read_merged_config(&Path::new(env!("CARGO_MANIFEST_DIR")).join("configs").join(file)).unwrap();
        let mut symtab = Symtab::new();
        let source = r#"
enum zPrivilege { zUser, zSupervisor, zMachine }
struct zCsr { zbits: %bv64 }
struct zPmpcfg_ent { zbits: %bv8 }
register zcur_privilege : %enum zPrivilege
register zmstatus : %struct zCsr
register zmisa : %struct zCsr
register zsatp : %bv64
register zmepc : %bv64
register zsepc : %bv64
register zpmpcfg_n : %fvec(64, %struct zPmpcfg_ent)
register zpmpaddr_n : %fvec(64, %bv64)
"#;
        let mut defs: Vec<Def<Name, B64>> =
            isla_lib::ir_parser::IrParser::new().parse(&mut symtab, isla_lib::ir_lexer::new_ir_lexer(source)).unwrap();
        symtab.intern("zpc");
        let types = IRTypeInfo::new(&defs);
        let mut selected: toml::Value = include_str!("../../../../test/linearize/base.toml").parse().unwrap();
        for section in ["symbolic_registers", "constraints"] {
            selected.as_table_mut().unwrap().insert(section.into(), merged[section].clone());
        }
        let config = ISAConfig::parse(&selected.to_string(), None, &symtab, &types).unwrap();
        let arch = initialize_architecture(&mut defs, symtab, types, &config, AssertionMode::Optimistic, false);
        let shared = &arch.shared_state;
        let mut target = RV64::default();
        target.symbolic_csrs = config.symbolic_registers;
        let info = SourceLoc::unknown();
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        let mut regs = arch.regs;
        target.apply_symbolic_csrs_to_registers(&mut regs, shared, &arch.lets, &mut solver).unwrap();
        regs.apply_constraints(&shared.initial_constraints, &arch.lets, shared, &mut solver, info).unwrap();
        let mut check = |name, value, expected| {
            let Val::Struct(fields) = regs.get_last_if_initialized(shared.symtab.lookup(name)).unwrap() else {
                panic!()
            };
            let bits = smt_value(&fields[&shared.symtab.lookup("zbits")], info).unwrap();
            let eq = smtlib::Exp::Eq(Box::new(bits), Box::new(smtlib::bits64(value, 64)));
            assert_eq!(solver.check_sat_with(&eq, info), expected, "{file} {name} {value:#x}");
        };
        check("zmstatus", 0x0000_000a_0000_0000, SmtResult::Sat);
        check("zmstatus", 0x0000_000a_0000_2000, intermediate_fs.clone());
        check("zmstatus", 0x0000_000a_0000_4000, intermediate_fs);
        check("zmstatus", 0x8000_000a_0000_6000, SmtResult::Sat);
        check("zmstatus", 0x0000_000a_0000_6000, SmtResult::Unsat);
        check("zmstatus", 0x0000_000a_0000_1000, SmtResult::Unsat); // 仍应用共享 MPP 约束
        if file == "riscv64_rocket.toml" {
            check("zmisa", 0x8000_0000_0094_1105, SmtResult::Sat);
            check("zmisa", 0x8000_0000_0094_110d, SmtResult::Unsat);
            check("zmisa", 0x8000_0000_0094_1125, SmtResult::Sat);
            check("zmisa", 0x8000_0000_0094_112d, SmtResult::Sat);
        }
    }
}

#[test]
fn chipyard_pmp_initial_domain_keeps_writable_bits_symbolic() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let addr = symtab.intern("zpmpaddr_n");
    let cfg = symtab.intern("zpmpcfg_n");
    let entry = symtab.intern("zPmpcfg_ent");
    let bits = symtab.intern("zbits");
    let defs = vec![
        Def::Struct(entry, vec![(bits, Ty::Bits(8))]),
        Def::Register(cfg, Ty::FixedVector(64, Box::new(Ty::Struct(entry))), vec![]),
        Def::Register(addr, Ty::FixedVector(64, Box::new(Ty::Bits(64))), vec![]),
    ];
    let shared = SharedState::new(
        symtab,
        &defs,
        IRTypeInfo::new(&defs),
        HashSet::new(),
        HashSet::new(),
        HashSet::new(),
        vec![],
        vec![],
        vec![],
    );
    let config: toml::Value = include_str!("../../../../configs/riscv64_chipyard.toml").parse().unwrap();
    let constraints: Vec<_> = config["constraints"]["initial"]
        .as_array()
        .unwrap()
        .iter()
        .map(|rule| rule.as_str().unwrap())
        .filter(|rule| rule.contains("pmp"))
        .map(|rule| isla_lib::smt_parser::ExpParser::new().parse(rule).unwrap())
        .collect();
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut regs = RegisterBindings::new();
    let info = SourceLoc::unknown();
    for name in [addr, cfg] {
        regs.insert(name, false, UVal::Uninit(&shared.registers[&name]));
    }
    regs.apply_constraints(&constraints, &Bindings::default(), &shared, &mut solver, info).unwrap();
    for (name, width) in [(addr, 64), (cfg, 8)] {
        let Val::Vector(entries) = regs.get(name, &shared, &mut solver, info).unwrap().unwrap() else { panic!() };
        for (index, entry) in entries.iter().enumerate() {
            let field = if let Val::Struct(fields) = entry { &fields[&bits] } else { entry };
            let value = smt_value(field, info).unwrap();
            let mut check = |constant, expected| {
                let constraint = smtlib::Exp::Eq(Box::new(value.clone()), Box::new(smtlib::bits64(constant, width)));
                assert_eq!(
                    solver.check_sat_with(&constraint, info),
                    expected,
                    "第 {index} 项，位宽 {width}，取值 {constant:#x}"
                );
            };
            check(0, SmtResult::Sat);
            if index >= 8 {
                check(1, SmtResult::Unsat);
            } else if name == addr {
                check(0x3fff_ffff, SmtResult::Sat);
                check(0x4000_0000, SmtResult::Unsat);
                check(1 << 63, SmtResult::Unsat);
            } else {
                check(0x9f, SmtResult::Sat);
                check(0x20, SmtResult::Unsat);
                check(2, SmtResult::Unsat);
            }
        }
    }
}

#[test]
fn xiangshan_disabled_extensions_override_hart_supports_and_reject_invalid_entries() {
    use super::configure_disabled_extensions;
    use crate::isarch::exec::concrete_function_result;
    use isla_lib::{
        config::{read_merged_config, ISAConfig},
        init::initialize_architecture,
        ir::AssertionMode,
    };
    use std::path::Path;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let merged =
        read_merged_config(&Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml")).unwrap();
    let mut symtab = Symtab::new();
    let source = r#"
enum zextension {
    zExt_M, zExt_F, zExt_V,
    zExt_Zfbfmin, zExt_Zvfbfmin, zExt_Zvfbfwma,
    zExt_Zvbb, zExt_Zvbc, zExt_Zvkb, zExt_Zvkg,
    zExt_Zvkned, zExt_Zvknha, zExt_Zvknhb, zExt_Zvksed, zExt_Zvksh
}
val zhartSupports : (%enum zextension) -> %bool
fn zhartSupports(zext) {
  return = true;
  end;
}
"#;
    let mut defs: Vec<Def<Name, B64>> =
        isla_lib::ir_parser::IrParser::new().parse(&mut symtab, isla_lib::ir_lexer::new_ir_lexer(source)).unwrap();
    symtab.intern("zpc");
    let types = IRTypeInfo::new(&defs);
    let config =
        ISAConfig::parse(&include_str!("../../../../test/linearize/base.toml"), None, &symtab, &types).unwrap();
    configure_disabled_extensions(&merged, &symtab, &mut defs).unwrap();
    let arch = initialize_architecture(&mut defs, symtab, types, &config, AssertionMode::Optimistic, false);
    let shared = &arch.shared_state;
    for (name, supported) in [
        ("zExt_M", true),
        ("zExt_F", true),
        ("zExt_V", true),
        ("zExt_Zfbfmin", false),
        ("zExt_Zvfbfmin", false),
        ("zExt_Zvfbfwma", false),
        ("zExt_Zvbb", false),
        ("zExt_Zvbc", false),
        ("zExt_Zvkb", false),
        ("zExt_Zvkg", false),
        ("zExt_Zvkned", false),
        ("zExt_Zvknha", false),
        ("zExt_Zvknhb", false),
        ("zExt_Zvksed", false),
        ("zExt_Zvksh", false),
    ] {
        let ext = Val::Enum(EnumMember::from_name(shared.symtab.lookup(name), shared));
        assert_eq!(
            concrete_function_result("zhartSupports", ext, shared, &arch.regs, &arch.lets).unwrap(),
            Val::Bool(supported),
            "{name}"
        );
    }

    let mut invalid = merged.clone();
    invalid["platform"]["harness"]["disabled_extensions"] = toml::Value::Array(vec!["NoSuchExt".into()]);
    let mut defs_err: Vec<Def<Name, B64>> = isla_lib::ir_parser::IrParser::new()
        .parse(&mut Symtab::new(), isla_lib::ir_lexer::new_ir_lexer(source))
        .unwrap();
    let err = configure_disabled_extensions(&invalid, &shared.symtab, &mut defs_err).unwrap_err();
    assert!(err.contains("Ext_NoSuchExt"), "{err}");

    invalid["platform"]["harness"]["disabled_extensions"] = toml::Value::Array(vec!["Zvbb".into(), "Zvbb".into()]);
    let err = configure_disabled_extensions(&invalid, &shared.symtab, &mut defs_err).unwrap_err();
    assert!(err.contains("重复扩展"), "{err}");
}
