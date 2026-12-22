use super::*;
use isla_lib::{
    bitvector::b64::B64,
    smt::{Config, Context, Model},
};
use std::path::Path;

const PC: u64 = 0x8000_1000;
const SATP: u64 = 0x8000_0000_0008_0100;
const PMP: [(u8, u64); 2] = [(0x1d, 0x2001_ffff), (0x19, 0x2004_01ff)];

#[test]
fn 有效数据特权级遵循非取指的代理位() {
    for p in [Privilege::Supervisor, Privilege::User] {
        assert_eq!(sample::effective_data_privilege(p, 0xa00021800), Privilege::Machine);
        assert_eq!(sample::effective_data_privilege(p, 0xa00001800), p);
    }
}

fn config() -> RiscvReplayConfig {
    let mut arch = isla_lib::config::read_merged_config(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml"),
    )
    .unwrap();
    arch["const_primops"]["sys_pmp_usable_count"] = "2 : %i64".into();
    Riscv64Isa::replay_config(&arch, &arch["platform"]["harness"]).unwrap()
}

fn solve(
    privilege: u64,
    status: u64,
    satp: Option<u64>,
    entries: Option<[(u8, u64); 2]>,
    pte: Option<u64>,
    proxy: bool,
) -> bool {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::<B64>::new(&ctx);
    let cfg = config();
    assert_eq!(cfg.pmp.as_ref().unwrap().usable_entries, 2);
    let mut free = |width| Exp::Var(solver.declare_bitvector(width, SourceLoc::unknown()));
    let root = satp.map(word).unwrap_or_else(|| free(64));
    let pmp = (0..2)
        .map(|i| match entries {
            Some(e) => (bits64(e[i].0 as u64, 8), word(e[i].1)),
            None => (free(8), free(64)),
        })
        .collect::<Vec<_>>();
    let state = State {
        privilege: bits64(privilege, 2),
        status: word(status),
        satp: root.clone(),
        menvcfg: word(0),
        pmp: pmp.clone(),
    };
    let accesses = pte
        .into_iter()
        .flat_map(|value| {
            value
                .to_le_bytes()
                .into_iter()
                .enumerate()
                .map(|(i, b)| (word(0x80100010 + i as u64), bits64(b as u64, 8), Exp::Bool(true), true))
        })
        .collect::<Vec<_>>();
    let plan = state.constrain(
        &cfg,
        &mut solver,
        &accesses,
        Exp::Bool(proxy),
        &[(word(PC), 4, 0)],
        bits64(privilege, 2),
        Exp::Bool(true),
        word(PC + 4),
    );
    if !solver.check_sat_for_witness(None).unwrap() {
        return false;
    }
    let mut model = Model::new(&solver);
    model.set_complete_model(true);
    let mut read = |e: &Expr| match &model.get_exp(e).unwrap().unwrap_exp() {
        Exp::Bits64(v) => v.lower_u64(),
        _ => panic!("要求位向量"),
    };
    let satp_value = read(&root);
    if let Some(expected) = satp {
        assert_eq!(satp_value, expected);
    }
    let actual = pmp.iter().map(|(c, a)| PmpEntry { cfg: read(c) as u8, address: read(a) }).collect::<Vec<_>>();
    let mut writes = plan.words(&mut model).unwrap();
    if let Some(value) = pte {
        assert_eq!(writes.iter().find(|(a, _)| *a == 0x80100010), Some(&(0x80100010, value)));
    }
    let p = match privilege {
        0 => Privilege::User,
        1 => Privilege::Supervisor,
        3 => Privilege::Machine,
        _ => unreachable!(),
    };
    let mut memory = writes
        .drain(..)
        .map(|(address, value)| MemoryWrite { address, value, expected_value: value })
        .collect::<Vec<_>>();
    validate_state(&cfg, satp_value, status, &actual).unwrap();
    validate_fetch(&cfg, &actual, satp_value, 0, if proxy { Privilege::Machine } else { p }, PC, 4, &memory, false)
        .unwrap();
    if pte.is_some() {
        memory.clear();
        assert!(validate_fetch(&cfg, &actual, satp_value, 0, p, PC, 4, &memory, false).is_err());
    }
    true
}

#[test]
fn 用户分页保留固定根页表和真实权限() {
    assert!(solve(0, 0, Some(SATP), Some(PMP), Some(0x200000db), false));
    for bad in [0x200000cb, 0x2000009b, 0x200000d3, 0x200004db, 0] {
        assert!(!solve(0, 0, Some(SATP), Some(PMP), Some(bad), false));
    }
}
#[test]
fn 零根零权限不可回放而解锁后可求出合法见证() {
    assert!(!solve(0, 0, Some(8 << 60), Some([(0, 0); 2]), None, false));
    assert!(solve(0, 0, None, None, None, false));
    assert!(solve(0, 0, Some(SATP), Some(PMP), None, false));
}
#[test]
fn 固定不可写前态无解() {
    assert!(!solve(3, 0, Some(0), Some([(0, 0), (0, 1 << 63)]), None, false));
    assert!(!solve(3, 0, Some(0x800000c04ad00000), Some(PMP), None, false));
    assert!(!solve(3, 0, Some(10 << 60), Some(PMP), None, false));
    for cfg in [0x10, 0x60, 0x1a] {
        assert!(!solve(3, 0, Some(0), Some([(cfg, 0), (0, 0)]), None, false));
    }
    for p in [0, 1] {
        for proxy in [true, false] {
            assert!(!solve(p, 0xa00021800, Some(0), Some(PMP), None, proxy));
        }
    }
}
#[test]
fn 分段权限只覆盖载荷页和根页即可() {
    let entries = [(0x1c, 0x200005ff), PMP[1]];
    assert!(solve(0, 0, Some(SATP), Some(entries), Some(0x200000db), false));
    assert!(!solve(0, 0, Some(SATP), Some([entries[0], (0, 0)]), Some(0x200000db), false));
}

#[test]
fn 目标导出和复认证保留联合模型中的安装输入() {
    use crate::isarch::{isa::FuzzIsa, samples::bind_export, target::RV64};
    use isla_lib::{
        ir::Symtab,
        smt::{EnumId, EnumMember},
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symbols = Symtab::new();
    let id = symbols.intern("zPrivilege");
    let members = vec![symbols.intern("zUser"), symbols.intern("zSupervisor"), symbols.intern("zMachine")];
    let retire = symbols.intern("zRetire_Success");
    let bits = symbols.intern("zbits");
    let mut shared = SharedState::empty(symbols);
    for (i, m) in members.iter().enumerate() {
        shared.type_info.enum_members.insert(*m, (i, members.len(), id));
    }
    shared.type_info.enums.insert(id, members);
    let user = Val::Enum(EnumMember { enum_id: EnumId::from_name(id), member: 0 });
    let bv = |n| Val::Bits(B64::new(n, 64));
    let context = Context::new(Config::for_model());
    let mut solver = Solver::new(&context);
    let mut cfg = vec![0; 64];
    cfg[0] = 0x1d;
    cfg[1] = 0x19;
    let cfg = Val::Vector(
        cfg.into_iter().map(|v| Val::Struct([(bits, Val::Bits(B64::new(v, 8)))].into_iter().collect())).collect(),
    );
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([
            ("PC".into(), bv(PC)),
            ("nextPC".into(), bv(PC + 4)),
            ("cur_privilege".into(), user.clone()),
            ("mstatus".into(), bv(0xa00000000)),
            ("satp".into(), bv(SATP)),
            ("pmpcfg_n".into(), cfg),
            ("$encoding".into(), Val::Bits(B64::new(0x13, 32))),
        ]),
        post: BTreeMap::from([("nextPC".into(), bv(PC + 4)), ("cur_privilege".into(), user)]),
        result: Val::Ctor(retire, Box::new(Val::Unit)),
        memory: vec![],
        memory_guards: Default::default(),
        register_write_guards: Default::default(),
    };
    let mut target = RV64::default();
    target.isa = Riscv64Isa::with_replay(config());
    let plan = bind_export(&path, &target, &shared, &mut solver).unwrap().unwrap();
    let mut model = Model::new(&solver);
    let mut sample = path.materialize(&mut model, &shared, "fork", 1, None).unwrap();
    let mut judged = sample.clone();
    plan.concretize(&mut sample, &mut model).unwrap();
    assert_eq!(sample.pre_registers["cur_privilege"]["enum"], "User");
    assert_eq!(sample::csr_value(&sample.pre_registers["satp"]).unwrap(), SATP);
    assert!(sample.pre_memory.iter().any(|cell| cell.address == 0x80100010));
    target.isa.restore_replay_inputs(&sample, &mut judged);
    assert_eq!(sample::memory(&judged.pre_memory).unwrap(), sample::memory(&sample.pre_memory).unwrap());
    assert_eq!(sample::memory(&judged.post_memory).unwrap(), sample::memory(&sample.post_memory).unwrap());
    assert_eq!(judged.pre_registers, sample.pre_registers);
    let mut foreign = sample.clone();
    foreign.pre_memory.push(isla_lib::executor::samples::MemoryCell { address: 0x80110000, bytes: 1, value: Some(42) });
    target.isa.restore_replay_inputs(&foreign, &mut judged);
    assert_eq!(sample::memory(&judged.pre_memory).unwrap(), sample::memory(&sample.pre_memory).unwrap());
    let case = target.isa.generate_case(&judged).unwrap();
    validate_fetch(
        &case.riscv().replay,
        &case.riscv().pmp_entries,
        SATP,
        0,
        Privilege::User,
        PC,
        4,
        &case.memory_writes,
        false,
    )
    .unwrap();
}

#[test]
fn 支持的模式与地址空间标识符按平台限宽() {
    let mut config = config();
    assert!(validate_state(&config, 9 << 60 | 0xffff << 44, 0, &[]).is_ok());
    let paging = config.paging.as_mut().unwrap();
    paging.asid_bits = 4;
    paging.sv48 = false;
    assert!(validate_state(&config, 9 << 60, 0, &[]).is_err());
    assert!(validate_state(&config, 8 << 60 | 15 << 44, 0, &[]).is_ok());
    assert!(validate_state(&config, 8 << 60 | 16 << 44, 0, &[]).is_err());
    assert!(solve(3, 0, Some(8 << 60), Some([(0, 0); 2]), None, false));
    assert!(solve(0, 0, Some(9 << 60 | 0x80100), Some([(0x1d, 0x2fffffff), (0, 0)]), None, false));
}

#[test]
fn 额外槽必须关闭且退出取指使用提交后的页表() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let cfg = config();
    for (extra, commit, expected) in [(0x1d, false, false), (0, true, false), (0, false, true)] {
        let mut solver = Solver::<B64>::new(&ctx);
        let mut pmp = PMP.map(|(c, a)| (bits64(c.into(), 8), word(a))).to_vec();
        pmp.push((bits64(extra, 8), word(0)));
        let state = State { privilege: bits64(0, 2), status: word(0), satp: word(SATP), menvcfg: word(0), pmp };
        let a = word(0x80100010);
        let accesses =
            [(a.clone(), bits64(0xdb, 8), Exp::Bool(true), true), (a, bits64(0, 8), Exp::Bool(commit), false)];
        state.constrain(
            &cfg,
            &mut solver,
            &accesses,
            Exp::Bool(false),
            &[(word(PC), 4, 0)],
            bits64(0, 2),
            Exp::Bool(true),
            word(PC + 4),
        );
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), expected);
    }
}

#[test]
fn 实际访问仅允许安装到对应权限的内存槽() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let mut cfg = config();
    let region = cfg.regions.iter_mut().find(|r| r.is_ram() && r.base <= PC && PC < r.base + r.size).unwrap();
    let mut readonly = region.clone();
    readonly.base = 0x4000_0000;
    readonly.size = 4096;
    readonly.attributes.writable = false;
    cfg.regions.insert(0, readonly);
    let state = State { privilege: bits64(3, 2), status: word(0), satp: word(0), menvcfg: word(0), pmp: vec![] };
    for (address, read, active, expected) in [
        (0x4000_0000, true, true, true),
        (0x4000_0000, false, true, false),
        (0x8010_0000, false, true, true),
        (u64::MAX, true, true, false),
        (u64::MAX, true, false, true),
    ] {
        let mut solver = Solver::<B64>::new(&ctx);
        state.constrain(
            &cfg,
            &mut solver,
            &[(word(address), bits64(0, 8), Exp::Bool(active), read)],
            Exp::Bool(false),
            &[(word(PC), 4, 0)],
            bits64(3, 2),
            Exp::Bool(true),
            word(PC + 4),
        );
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), expected);
    }
}
