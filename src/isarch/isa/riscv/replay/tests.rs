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
        hardware_only: Exp::Bool(false),
        misa_reads: [Exp::Bool(false), Exp::Bool(false)],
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
    let plan = state
        .constrain(
            &cfg,
            &mut solver,
            &accesses,
            Exp::Bool(proxy),
            &[(word(PC), 4, 0, bits64(privilege, 2))],
            bits64(privilege, 2),
            Exp::Bool(true),
            word(PC + 4),
        )
        .unwrap();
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
    validate_fetch(
        &cfg,
        &actual,
        satp_value,
        0,
        if proxy { Privilege::Machine } else { p },
        PC,
        4,
        &memory,
        FetchStage::Payload,
    )
    .unwrap();
    if pte.is_some() {
        memory.clear();
        assert!(validate_fetch(&cfg, &actual, satp_value, 0, p, PC, 4, &memory, FetchStage::Payload).is_err());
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

fn user_path() -> (SharedState<'static, B64>, SamplePath<B64>) {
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
    (shared, path)
}

#[test]
fn 目标导出和复认证保留联合模型中的安装输入() {
    use crate::isarch::{isa::FuzzIsa, samples::bind_export, target::RV64};
    let (shared, path) = user_path();
    let context = Context::new(Config::for_model());
    let mut solver = Solver::new(&context);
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
        FetchStage::Payload,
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
fn bind_replay放行m态写satp并施加平台warl约束() {
    use crate::isarch::{
        samples::bind_export,
        target::{Target, RV64},
    };
    use isla_lib::smt::EnumMember;

    let (mut shared, base_path) = user_path();
    let priv_id = shared.symtab.lookup("zPrivilege");
    let illegal = shared.symtab.intern("zIllegal_Instruction");
    let enum_val = |member| Val::Enum(EnumMember { enum_id: isla_lib::smt::EnumId::from_name(priv_id), member });

    // 构造 0-bit ASID、20-bit PPN、Sv39-only 平台配置（对齐 VexiiRiscv WARL 规格）。
    let mut cfg = config();
    cfg.harness.leaf_ppn_bits = Some(20);
    let paging = cfg.paging.as_mut().unwrap();
    paging.sv48 = false;
    paging.asid_bits = 0;

    let run = |priv_member: usize, writes_satp: bool, retired: bool, post_satp: u64| -> bool {
        let context = Context::new(Config::for_model());
        let mut solver = Solver::<B64>::new(&context);
        let mut target = RV64::default();
        target.isa = Riscv64Isa::with_replay(cfg.clone());
        let mut path = base_path.clone();
        let priv_val = enum_val(priv_member);
        path.pre.insert("cur_privilege".into(), priv_val.clone());
        path.pre.insert("satp".into(), Val::Bits(B64::new(0, 64)));
        path.pre.insert("$encoding".into(), Val::Bits(B64::new(0x1800_9073, 32)));
        path.post.insert("cur_privilege".into(), priv_val);
        path.register_write_guards.insert("satp".into(), Exp::Bool(writes_satp));
        if writes_satp {
            let sym = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
            solver.assert_eq(Exp::Var(sym), word(post_satp));
            path.post.insert("satp".into(), Val::Symbolic(sym));
        }
        if !retired {
            path.result = Val::Ctor(illegal, Box::new(Val::Unit));
        }
        bind_export(&path, &target, &shared, &mut solver).unwrap().is_some()
    };

    // 1. M 态退休写可实现的 Sv39 satp：SAT。
    assert_eq!(run(2, true, true, (8u64 << 60) | 0x80200), true);
    // 2. M 态退休写不可实现的 satp（非零 ASID / 越界 PPN / Sv48）：UNSAT。
    assert_eq!(run(2, true, true, (8u64 << 60) | (1u64 << 44) | 0x80200), false);
    assert_eq!(run(2, true, true, (8u64 << 60) | (1u64 << 20)), false);
    assert_eq!(run(2, true, true, (9u64 << 60) | 0x80200), false);
    // 3. S 态退休写 satp（退出仍需 S 态取指）：UNSAT。
    assert_eq!(run(1, true, true, (8u64 << 60) | 0x80200), false);
    // 4. S 态 / U 态陷入（未写 satp）：SAT。
    assert_eq!(run(1, false, false, 0), true);
    assert_eq!(run(0, false, false, 0), true);

    // 5. 固定前缀含已提交写 satp 时，bind_replay 必须拒绝追加后缀指令（UNSAT）。
    let run_with_prefix_satp_write = |prefix_writes_satp: bool| -> bool {
        let context = Context::new(Config::for_model());
        let mut solver = Solver::<B64>::new(&context);
        let mut target = RV64::default();
        target.isa = Riscv64Isa::with_replay(cfg.clone());

        let mut prefix: isla_lib::executor::samples::Sample = serde_json::from_value(serde_json::json!({
            "schema_version": 1,
            "sample_id": 1,
            "mode": "test",
            "path_signature": 0,
            "class_id": null,
            "truncated": false,
            "pre_registers": {
                "$encoding": {"bits": format!("{:032b}", if prefix_writes_satp { 0x1800_9073u32 } else { 0x0000_0013u32 })},
                "PC": {"bits": format!("{PC:064b}")},
                "nextPC": {"bits": format!("{:064b}", PC + 4)},
                "cur_privilege": {"enum": "Machine"},
                "mstatus": {"struct": {"bits": {"bits": format!("{:064b}", 0xa00000000u64)}}},
                "satp": {"bits": "0".repeat(64)}
            },
            "post_registers": {
                "nextPC": {"bits": format!("{:064b}", PC + 4)},
                "cur_privilege": {"enum": "Machine"}
            },
            "checks": {"written_registers": if prefix_writes_satp { vec!["satp"] } else { vec![] }},
            "isa_state": {},
            "pre_memory": [],
            "post_memory": [],
            "result": {"ctor": "Retire_Success", "value": {"unit": true}},
            "ret_val": ""
        }))
        .unwrap();
        if prefix_writes_satp {
            prefix
                .post_registers
                .insert("satp".into(), serde_json::json!({"bits": format!("{:064b}", (8u64 << 60) | 0x80200)}));
        }

        let mut suffix_path = base_path.clone();
        let machine = enum_val(2);
        suffix_path.pre.insert("PC".into(), Val::Bits(B64::new(PC + 4, 64)));
        suffix_path.pre.insert("nextPC".into(), Val::Bits(B64::new(PC + 8, 64)));
        suffix_path.pre.insert("cur_privilege".into(), machine.clone());
        suffix_path.pre.insert("satp".into(), Val::Bits(B64::new(0, 64)));
        suffix_path.post.insert("nextPC".into(), Val::Bits(B64::new(PC + 8, 64)));
        suffix_path.post.insert("cur_privilege".into(), machine);

        target
            .bind_replay(
                &[&suffix_path],
                crate::isarch::samples::ReplayContext { prefix: Some(&prefix), suffix: None },
                &shared,
                &mut solver,
            )
            .unwrap();
        solver.check_sat_for_witness(None).unwrap()
    };
    assert_eq!(run_with_prefix_satp_write(false), true);
    assert_eq!(run_with_prefix_satp_write(true), false);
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
        let state = State {
            hardware_only: Exp::Bool(false),
            misa_reads: [Exp::Bool(false), Exp::Bool(false)],
            privilege: bits64(0, 2),
            status: word(0),
            satp: word(SATP),
            menvcfg: word(0),
            pmp,
        };
        let a = word(0x80100010);
        let accesses =
            [(a.clone(), bits64(0xdb, 8), Exp::Bool(true), true), (a, bits64(0, 8), Exp::Bool(commit), false)];
        state
            .constrain(
                &cfg,
                &mut solver,
                &accesses,
                Exp::Bool(false),
                &[(word(PC), 4, 0, bits64(0, 2))],
                bits64(0, 2),
                Exp::Bool(true),
                word(PC + 4),
            )
            .unwrap();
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
    let state = State {
        hardware_only: Exp::Bool(false),
        misa_reads: [Exp::Bool(false), Exp::Bool(false)],
        privilege: bits64(3, 2),
        status: word(0),
        satp: word(0),
        menvcfg: word(0),
        pmp: vec![],
    };
    for (address, read, active, expected) in [
        (0x4000_0000, true, true, false),
        (0x4000_0000, false, true, false),
        (0x8010_0000, true, true, true),
        (0x8010_0000, false, true, true),
        (u64::MAX, true, true, false),
        (u64::MAX, true, false, true),
    ] {
        let mut solver = Solver::<B64>::new(&ctx);
        state
            .constrain(
                &cfg,
                &mut solver,
                &[(word(address), bits64(0, 8), Exp::Bool(active), read)],
                Exp::Bool(false),
                &[(word(PC), 4, 0, bits64(3, 2))],
                bits64(3, 2),
                Exp::Bool(true),
                word(PC + 4),
            )
            .unwrap();
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), expected);
    }
}

#[test]
fn 入口必须原值安装双重陷入位() {
    for (status, expected) in [(1 << 42, false), (1 << 24, false), (0, true)] {
        assert_eq!(solve(3, status, Some(0), Some(PMP), None, false), expected);
        assert_eq!(validate_state(&config(), 0, status, &[]).is_ok(), expected);
    }
}

const ROOT: u64 = 0x8010_0010;

fn cells(address: u64, value: u64) -> Vec<isla_lib::executor::samples::MemoryCell> {
    value
        .to_le_bytes()
        .into_iter()
        .enumerate()
        .map(|(i, b)| isla_lib::executor::samples::MemoryCell { address: address + i as u64, bytes: 1, value: Some(b) })
        .collect()
}

fn recertify(next: u64, store: Option<(u8, bool)>, resident: Option<bool>) -> Sample {
    use crate::isarch::{
        isa::FuzzIsa,
        resident::{self, ResidentPath},
        target::RV64,
    };
    use isla_lib::{
        executor::samples::SampleChecker,
        smt::{checkpoint, Event},
    };
    let (shared, mut path) = user_path();
    let mut target = RV64::default();
    target.isa = Riscv64Isa::with_replay(config());
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::new(&ctx);
    let mut addresses = vec![Val::Bits(B64::new(0, 64)); 64];
    for (i, (_, addr)) in PMP.into_iter().enumerate() {
        addresses[i] = Val::Bits(B64::new(addr, 64));
    }
    path.pre.insert("pmpaddr_n".into(), Val::Vector(addresses));
    path.post.insert("nextPC".into(), Val::Bits(B64::new(next, 64)));
    if next != PC + 4 {
        path.pre.insert("$encoding".into(), Val::Bits(B64::new(0x8067, 32)));
    }
    if let Some((byte, active)) = store {
        path.pre.insert("$encoding".into(), Val::Bits(B64::new(0x208023, 32)));
        path.memory.push(Event::WriteMem {
            value: Sym::from_u32(0),
            write_kind: Val::Unit,
            address: Val::Bits(B64::new(ROOT, 64)),
            data: Val::Bits(B64::new(byte.into(), 8)),
            bytes: 1,
            tag_value: None,
            opts: Default::default(),
            region: "ram",
        });
        path.memory_guards.insert(0, Exp::Bool(active));
    }
    assert!(solver.check_sat_for_witness(None).unwrap());
    let mut input = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
    input.pre_memory = cells(ROOT, 0x200000db);
    if next != PC + 4 {
        input.pre_memory.extend(cells(ROOT + 8, 0x300000db));
    }
    input.post_memory = input.pre_memory.clone();
    if let Some((byte, true)) = store {
        input.post_memory[0].value = Some(byte);
    }
    let name = format!("复认证-{}-{:?}.jsonl", std::process::id(), std::thread::current().id());
    let output = std::env::temp_dir().join(name);
    let checker = SampleChecker::new(vec![input]).with_judge_output(&output).unwrap();
    if let Some(fast) = resident {
        let saved = ResidentPath {
            coverage: Default::default(),
            clause_id: String::new(),
            checkpoint: checkpoint(&mut solver),
            path,
            records: Default::default(),
            signature: 1,
            pure_definitions: vec![],
        };
        resident::run(vec![saved], &checker, &shared, &target, 1, 0., fast, None);
    } else {
        checker
            .check_path_with_installation(
                &path,
                &mut solver,
                &shared,
                1,
                &[],
                |_, _| Ok(()),
                |input, judged| target.isa.restore_replay_inputs(input, judged),
            )
            .unwrap();
        assert_eq!(checker.report()["samples"][0]["consistent_paths"], 1);
    }
    let row: Value = serde_json::from_slice(&std::fs::read(&output).unwrap()).unwrap();
    std::fs::remove_file(output).unwrap();
    serde_json::from_value(row["sample"].clone()).unwrap()
}

#[test]
fn 复认证保留首次写入的取指页表初值和提交记录() {
    for (byte, active, expected) in [(0xdb, true, 0x200000db), (0xdf, true, 0x200000df), (0, false, 0x200000db)] {
        let row = recertify(PC + 4, Some((byte, active)), None);
        assert_eq!(sample::memory(&row.pre_memory).unwrap(), sample::memory(&cells(ROOT, 0x200000db)).unwrap());
        assert_eq!(sample::memory(&row.post_memory).unwrap(), sample::memory(&cells(ROOT, expected)).unwrap());
        assert_eq!(row.checks.written_memory, if active { [ROOT].into() } else { Default::default() });
    }
}

#[test]
fn 复认证保留预期访问异常落点的独立根槽() {
    let entries = PMP.map(|(cfg, address)| PmpEntry { cfg, address });
    let writes = [MemoryWrite { address: ROOT + 8, value: 0x300000db, expected_value: 0x300000db }];
    assert_eq!(
        validate_fetch(&config(), &entries, SATP, 0, Privilege::User, 0xc0000000, 4, &writes, FetchStage::Landing)
            .unwrap(),
        (FetchOutcome::Fault(1), vec![ROOT + 8])
    );
    let row = recertify(0xc0000000, None, None);
    let mut expected = cells(ROOT, 0x200000db);
    expected.extend(cells(ROOT + 8, 0x300000db));
    for memory in [row.pre_memory, row.post_memory] {
        assert_eq!(sample::memory(&memory).unwrap(), sample::memory(&expected).unwrap());
    }
}

#[test]
fn 常驻普通及快速判定均保留辅助页表() {
    for mode in [None, Some(false), Some(true)] {
        let row = recertify(PC + 4, None, mode);
        for memory in [row.pre_memory, row.post_memory] {
            assert_eq!(sample::memory(&memory).unwrap(), sample::memory(&cells(ROOT, 0x200000db)).unwrap(), "{mode:?}");
        }
    }
}

#[test]
fn 未来单字节写不能豁免目录页避让() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let mut cfg = config();
    cfg.pmp = None;
    cfg.paging.as_mut().unwrap().sv48 = false;
    let mut short = cfg.regions.iter().find(|r| r.is_ram()).unwrap().clone();
    short.base = 0x40000000;
    short.size = 8;
    cfg.regions.insert(0, short);
    let state = State {
        hardware_only: Exp::Bool(false),
        misa_reads: [Exp::Bool(false), Exp::Bool(false)],
        privilege: bits64(0, 2),
        status: word(0),
        satp: word(SATP),
        menvcfg: word(0),
        pmp: vec![],
    };
    for (page, expected) in [(0x40000000, false), (0x80100000, false), (0x80200000, false), (0x80300000, true)] {
        let mut solver = Solver::<B64>::new(&ctx);
        let accesses = [
            (word(ROOT), bits64(1, 8), Exp::Bool(true), false),
            (word(0x80200080), bits64(0, 8), Exp::Bool(true), true),
        ];
        let plan = state
            .constrain(
                &cfg,
                &mut solver,
                &accesses,
                Exp::Bool(false),
                &[(word(PC), 4, 0, bits64(0, 2))],
                bits64(0, 2),
                Exp::Bool(true),
                word(PC + 4),
            )
            .unwrap();
        solver.assert_eq(plan.slots[0].2.clone(), word((page >> 2) | 1));
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), expected, "{page:#x}");
    }
}

#[test]
fn 锁定检查页禁止执行时联合求解无解() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let arch =
        isla_lib::config::read_merged_config(&Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_boom.toml"))
            .unwrap();
    let cfg = Riscv64Isa::replay_config(&arch, &arch["platform"]["harness"]).unwrap();
    for (addr, perm, hardware, expected) in [
        (0x200009ff, 0x99, false, false),
        (0x200009ff, 0x9c, false, true),
        (0x2003f400, 0x98, false, true),
        (0x2003f000, 0x98, false, true),
        (0x2003f000, 0x98, true, false),
        (0x2003f000, 0x99, true, true),
        (0x2003e020, 0x99, true, false),
    ] {
        let state = State {
            hardware_only: Exp::Bool(hardware),
            misa_reads: [Exp::Bool(false), Exp::Bool(false)],
            privilege: bits64(3, 2),
            status: word(0xa00000000),
            satp: word(0),
            menvcfg: word(0),
            pmp: vec![(bits64(perm, 8), word(addr))],
        };
        let mut solver = Solver::<B64>::new(&ctx);
        state
            .constrain(
                &cfg,
                &mut solver,
                &[],
                Exp::Bool(false),
                &[(word(PC), 4, 0, bits64(3, 2))],
                bits64(3, 2),
                Exp::Bool(true),
                word(PC + 4),
            )
            .unwrap();
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), expected);
    }
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn 具体子链先破坏后恢复取指页表或缺少时序时拒绝() {
    use crate::isarch::isa::SampleCodec;
    for (first, expected) in [(None, false), (Some(0), false), (Some(0xff), true)] {
        let mut prefix = recertify(PC + 4, None, None);
        prefix.shadow = Some(isla_lib::executor::samples::ShadowSpec {
            chained_suffix: vec![0x308023u32.to_le_bytes().to_vec()],
            ..Default::default()
        });
        prefix.pre_registers.insert("$encoding".into(), serde_json::json!({"bits":format!("{:032b}",0x208023)}));
        prefix.pre_registers.insert(
            "mstatus".into(),
            serde_json::json!({"struct":{"bits":{"bits":format!("{:064b}",0xa00000000u64)}}}),
        );
        prefix.pre_registers.insert("x1".into(), serde_json::json!({"bits":format!("{ROOT:064b}")}));
        prefix.pre_registers.get_mut("pmpcfg_n").unwrap()["vector"][1]["struct"]["bits"]["bits"] =
            serde_json::json!("00011011");
        prefix.pre_memory = cells(ROOT, 0x200000df);
        prefix.post_memory = prefix.pre_memory.clone();
        prefix.pre_registers.insert("x2".into(), serde_json::json!({"bits":format!("{:064b}",first.unwrap_or(0))}));
        prefix.pre_registers.insert("x3".into(), serde_json::json!({"bits":format!("{:064b}",0xdf)}));
        prefix.checks.written_memory.insert(ROOT);
        if let Some(byte) = first {
            prefix.shadow.as_mut().unwrap().step_writes =
                vec![BTreeMap::from([(ROOT, byte)]), BTreeMap::from([(ROOT, 0xdf)])];
        }
        prefix.post_registers.insert("nextPC".into(), serde_json::json!({"bits":format!("{:064b}",PC+8)}));
        let (shared, mut path) = user_path();
        path.pre.remove("pmpcfg_n");
        path.pre.insert("$encoding".into(), Val::Bits(B64::new(0x63, 32)));
        path.post.insert("nextPC".into(), Val::Bits(B64::new(PC + 12, 64)));
        let ctx = Context::new(Config::for_model());
        let mut solver = Solver::new(&ctx);
        let isa = Riscv64Isa::with_replay(config());
        isa.bind_replay(
            &[&path],
            ReplayContext { prefix: Some(&prefix), suffix: None },
            EntryMode::Mprv,
            &shared,
            &mut solver,
        )
        .unwrap();
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), expected);
        let shadow = prefix.shadow.as_mut().unwrap();
        shadow.main_certified = true;
        shadow.chain_certified = true;
        shadow.actual_certified = true;
        shadow.installed = true;
        // 末尾条件分支使整链按原特权级取指，不能使用访存代理。
        shadow.chained_suffix.push(0x63u32.to_le_bytes().to_vec());
        if first.is_some() {
            shadow.step_writes.push(BTreeMap::new());
        }
        prefix.post_registers.insert("nextPC".into(), serde_json::json!({"bits":format!("{:064b}",PC+12)}));
        let generated = isa.generate_case(&prefix);
        assert_eq!(generated.is_ok(), expected, "{:?}", generated.err());
    }
}

#[test]
fn 香山短载荷的检查代码不占用下一页() {
    assert!(solve(3, 0, Some(0), Some([(0x98, 0x200009ff), (0, 0)]), None, false));
}

#[test]
fn 纯mret模式拒绝空白pmp零根页表和mprv置位并允许合法分页() {
    use isla_lib::smt::EnumMember;
    let bv = |n| Val::Bits(B64::new(n, 64));
    let pmp_cfg = |first: u8, second: u8, symbols: &mut isla_lib::ir::Symtab| {
        let bits = symbols.intern("zbits");
        let mut cfg = vec![0; 64];
        cfg[0] = first;
        cfg[1] = second;
        Val::Vector(
            cfg.into_iter()
                .map(|v| Val::Struct([(bits, Val::Bits(B64::new(u64::from(v), 8)))].into_iter().collect()))
                .collect(),
        )
    };
    let check_enc = |mode: EntryMode, enc: u32, member: usize, status: u64, satp: u64, pmp: (u8, u8)| {
        let (mut shared, mut path) = user_path();
        let priv_id = shared.symtab.intern("zPrivilege");
        let priv_val = Val::Enum(EnumMember { enum_id: isla_lib::smt::EnumId::from_name(priv_id), member });
        let cfg = pmp_cfg(pmp.0, pmp.1, &mut shared.symtab);
        path.pre.insert("$encoding".into(), Val::Bits(B64::new(u64::from(enc), 32)));
        path.pre.insert("cur_privilege".into(), priv_val.clone());
        path.post.insert("cur_privilege".into(), priv_val);
        path.pre.insert("mstatus".into(), bv(status));
        path.pre.insert("satp".into(), bv(satp));
        path.pre.insert("pmpcfg_n".into(), cfg);
        let ctx = Context::new(Config::for_model());
        let mut solver = Solver::new(&ctx);
        let isa = Riscv64Isa::with_replay(config());
        isa.bind_replay(&[&path], ReplayContext::default(), mode, &shared, &mut solver).unwrap();
        solver.check_sat_for_witness(None).unwrap()
    };
    let check = |member, status, satp, pmp| check_enc(EntryMode::Mret, 0x13, member, status, satp, pmp);
    // 空白 PMP：U/S 均必须 UNSAT。
    assert_eq!(check(0, 0xa00000000, SATP, (0, 0)), false);
    assert_eq!(check(1, 0xa00000000, SATP, (0, 0)), false);
    // 可代理 LD 指令 (0x0000b103) + 空白 PMP：Mprv 下走代理可 SAT，Mret 下严禁代理必须 UNSAT。
    assert_eq!(check_enc(EntryMode::Mprv, 0x0000_b103, 0, 0xa00000000, SATP, (0, 0)), true);
    assert_eq!(check_enc(EntryMode::Mret, 0x0000_b103, 0, 0xa00000000, SATP, (0, 0)), false);
    assert_eq!(check_enc(EntryMode::Mprv, 0x0000_b103, 1, 0xa00000800, SATP, (0, 0)), true);
    assert_eq!(check_enc(EntryMode::Mret, 0x0000_b103, 1, 0xa00000800, SATP, (0, 0)), false);
    // 零根页表 (Sv39 MODE=8, PPN=0)：U/S 均必须 UNSAT。
    assert_eq!(check(0, 0xa00000000, 8 << 60, (0x1d, 0x19)), false);
    assert_eq!(check(1, 0xa00000000, 8 << 60, (0x1d, 0x19)), false);
    // MPRV=1：真实 mret 进入 S/U 会清零 MPRV，U/S 均必须 UNSAT；Machine 下 MPRV=0/1 仍合法。
    assert_eq!(check(0, 0xa00020000, SATP, (0x1d, 0x19)), false);
    assert_eq!(check(1, 0xa00020800, SATP, (0x1d, 0x19)), false);
    assert_eq!(check(2, 0xa00000000, 0, (0, 0)), true);
    assert_eq!(check(2, 0xa00021800, 0, (0, 0)), true);
    // 保留 MPP=2 必须 UNSAT。
    assert_eq!(check(2, 0xa00001000, 0, (0, 0)), false);
    // 合法 U/S Sv39 分页 + 非零 PMP + MPRV=0：均必须 SAT。
    assert_eq!(check(0, 0xa00000000, SATP, (0x1d, 0x19)), true);
    assert_eq!(check(1, 0xa00000800, SATP, (0x1d, 0x19)), true);
}

#[test]
fn 回放按同一守卫绑定页表字节与取指权限() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let cfg = config();
    let mut solver = Solver::<B64>::new(&ctx);
    let guard = Exp::Var(solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, SourceLoc::unknown()));
    let permit = Exp::Var(solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, SourceLoc::unknown()));
    let state = State {
        hardware_only: Exp::Bool(false),
        misa_reads: [Exp::Bool(false), Exp::Bool(false)],
        privilege: bits64(0, 2),
        status: word(0),
        satp: word(SATP),
        menvcfg: word(0),
        pmp: vec![
            (ite(permit.clone(), bits64(0x1d, 8), bits64(0x19, 8)), word(PMP[0].1)),
            (bits64(0x19, 8), word(PMP[1].1)),
        ],
    };
    // 根页表首字节缺少 X。只有未提交这次读时，才可另选可执行页表项。
    let accesses = [(word(ROOT), bits64(0xd3, 8), guard.clone(), true)];
    state
        .constrain(
            &cfg,
            &mut solver,
            &accesses,
            Exp::Bool(false),
            &[(word(PC), 4, 0, bits64(0, 2))],
            bits64(0, 2),
            Exp::Bool(true),
            word(PC + 4),
        )
        .unwrap();
    for (read, execute, sat) in [(false, true, true), (true, true, false), (false, false, false), (true, false, false)]
    {
        let inputs = and(eq(guard.clone(), Exp::Bool(read)), eq(permit.clone(), Exp::Bool(execute)));
        assert_eq!(solver.check_sat_with(&inputs, SourceLoc::unknown()).is_sat().unwrap(), sat, "{read} {execute}");
    }
}

#[test]
fn 回放构建到期返回未决() {
    let (shared, path) = user_path();
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::new(&ctx);
    let isa = Riscv64Isa::with_replay(config());
    let result = isla_lib::smt::with_interruptible_query(std::time::Duration::ZERO, || {
        isa.bind_replay(&[&path], ReplayContext::default(), EntryMode::Mret, &shared, &mut solver).map(Some)
    })
    .unwrap();
    assert!(result.is_none(), "超时不能返回可用的回放计划");
}

#[test]
fn 非叶页表项高物理页号不视为保留位且按落点与载荷区分() {
    use crate::isarch::isa::riscv::RiscvPte;
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let arch = isla_lib::config::read_merged_config(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_vexiiriscv.toml"),
    )
    .unwrap();
    let cfg = Riscv64Isa::replay_config(&arch, &arch["platform"]["harness"]).unwrap();
    assert_eq!(cfg.harness.leaf_ppn_bits(), 20);

    // 1. validate_fetch: 非叶 PTE PPN = 0x10_0000 (>= 2^20) 在 Landing 触发取指访问异常 (cause=1)，
    //    在 Payload / Exit 仍因下一级页表不在 RAM 而被拒绝。
    let satp = (8u64 << 60) | 0x80200;
    let l2_slot = 0x8020_0000;
    let nonleaf_high = RiscvPte::new(0x10_0000, 0x01).bits;
    let writes = [MemoryWrite { address: l2_slot, value: nonleaf_high, expected_value: nonleaf_high }];
    assert_eq!(
        validate_fetch(&cfg, &[], satp, 0, Privilege::Supervisor, 0x2000_3000, 4, &writes, FetchStage::Landing)
            .unwrap(),
        (FetchOutcome::Fault(1), vec![l2_slot])
    );
    for stage in [FetchStage::Payload, FetchStage::Exit] {
        assert_eq!(
            validate_fetch(&cfg, &[], satp, 0, Privilege::Supervisor, 0x2000_3000, 4, &writes, stage),
            Err(CaseGenerationError::UnobservableState("S 态测试桩取指映射".into()))
        );
    }

    // 叶 PTE PPN = 0x10_0000 在 Landing 先检查权限/A 位再检查物理地址宽度。
    let leaf_no_x = RiscvPte::new(0x10_0000, 0x43).bits;
    let writes_no_x = [MemoryWrite { address: l2_slot, value: leaf_no_x, expected_value: leaf_no_x }];
    assert_eq!(
        validate_fetch(&cfg, &[], satp, 0, Privilege::Supervisor, 0x2000_3000, 4, &writes_no_x, FetchStage::Landing)
            .unwrap(),
        (FetchOutcome::Fault(12), vec![l2_slot])
    );
    let leaf_exec = RiscvPte::new(0x10_0000, 0x49).bits;
    let writes_exec = [MemoryWrite { address: l2_slot, value: leaf_exec, expected_value: leaf_exec }];
    assert_eq!(
        validate_fetch(&cfg, &[], satp, 0, Privilege::Supervisor, 0x2000_3000, 4, &writes_exec, FetchStage::Landing)
            .unwrap(),
        (FetchOutcome::Fault(1), vec![l2_slot])
    );

    // 2. State::fetch: reserved 不再包含 PPN[43:leaf_ppn_bits]，仅靠 installation_range(is_ram) 约束目录页位置。
    //    首先在无高位 RAM 的配置下，强制使用 PPN=0x10_0000 的非叶目录走 Payload 取指应无解。
    let ctx = Context::new(Config::for_model());
    let l2_pc_slot = sample::pte_address(0x8020_0000, PC, 2);
    let check_state_fetch = |cfg: &RiscvReplayConfig, extra_access: Option<(u64, u64)>| {
        let mut solver = Solver::<B64>::new(&ctx);
        let state = State {
            hardware_only: Exp::Bool(false),
            misa_reads: [Exp::Bool(false), Exp::Bool(false)],
            privilege: bits64(1, 2),
            status: word(0),
            satp: word(satp),
            menvcfg: word(0),
            pmp: vec![],
        };
        let mut accesses: Vec<MemoryAccess> = nonleaf_high
            .to_le_bytes()
            .into_iter()
            .enumerate()
            .map(|(i, b)| (word(l2_pc_slot + i as u64), bits64(b as u64, 8), Exp::Bool(true), true))
            .collect();
        if let Some((addr, val)) = extra_access {
            accesses.extend(
                val.to_le_bytes()
                    .into_iter()
                    .enumerate()
                    .map(|(i, b)| (word(addr + i as u64), bits64(b as u64, 8), Exp::Bool(true), true)),
            );
        }
        state
            .constrain(
                cfg,
                &mut solver,
                &accesses,
                Exp::Bool(false),
                &[(word(PC), 4, 0, bits64(1, 2))],
                bits64(1, 2),
                Exp::Bool(true),
                word(PC + 4),
            )
            .unwrap();
        solver.check_sat_for_witness(None).unwrap()
    };
    assert!(!check_state_fetch(&cfg, None));

    // 若平台存在 >= 2^(12+leaf_ppn_bits) 的合法 RAM 区，State::fetch 不因 leaf_ppn_bits 将高 PPN 判作保留位，
    // 且 pointer 使用完整 44 位 PPN 匹配已有目录页。
    let mut extended_ram_cfg = cfg.clone();
    let mut high_ram = extended_ram_cfg.regions.iter().find(|r| r.is_ram()).unwrap().clone();
    high_ram.base = 0x1_0000_0000;
    high_ram.size = 0x0020_0000;
    extended_ram_cfg.regions.push(high_ram);
    let l1_high_slot = sample::pte_address(0x1_0000_0000, PC, 1);
    let leaf_pc = RiscvPte::new((PC & !((1 << 21) - 1)) >> 12, 0xc9).bits;
    assert!(check_state_fetch(&extended_ram_cfg, Some((l1_high_slot, leaf_pc))));
}

#[test]
fn 多符号访存检查表按静态上界线性约束且不二次膨胀() {
    use isla_lib::smt::{smtlib::Def, Event};
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = config();
    let measure = |count: usize| {
        let ctx = Context::new(Config::for_model());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let state = State {
            hardware_only: Exp::Bool(false),
            misa_reads: [Exp::Bool(false), Exp::Bool(false)],
            privilege: bits64(3, 2),
            status: word(0),
            satp: word(0),
            menvcfg: word(0),
            pmp: PMP.map(|(c, a)| (bits64(c.into(), 8), word(a))).to_vec(),
        };
        let accesses: Vec<MemoryAccess> = (0..count)
            .map(|_| {
                let addr = Exp::Var(solver.declare_bitvector(64, info));
                let val = Exp::Var(solver.declare_bitvector(8, info));
                let guard = Exp::Var(solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, info));
                (addr, val, guard, true)
            })
            .collect();
        state
            .constrain(
                &cfg,
                &mut solver,
                &accesses,
                Exp::Bool(false),
                &[(word(PC), 4, 0, bits64(3, 2))],
                bits64(3, 2),
                Exp::Bool(true),
                word(PC + 4),
            )
            .unwrap();
        let trace = solver.trace().to_vec();
        let declares = trace.iter().filter(|e| matches!(e, Event::Smt(Def::DeclareConst(..), ..))).count();
        let defines = trace.iter().filter(|e| matches!(e, Event::Smt(Def::DefineConst(..), ..))).count();
        let asserts = trace.iter().filter(|e| matches!(e, Event::Smt(Def::Assert(..), ..))).count();
        assert!(solver.check_sat_for_witness(None).unwrap());
        (declares, defines, asserts)
    };
    let (declares_4, defines_4, asserts_4) = measure(4);
    let (declares_16, defines_16, asserts_16) = measure(16);
    let (declares_32, defines_32, asserts_32) = measure(32);
    // 检查表按常量区间一次性约束，不再随访存数二次膨胀；replay 缩写全部走 Tseitin 声明+等式，无 DefineConst 内联，总声明数与断言数随 M 严格线性增长。
    assert_eq!((declares_4, defines_4, asserts_4), (336, 0, 851));
    assert_eq!((declares_16, defines_16, asserts_16), (852, 0, 1835));
    assert_eq!((declares_32, defines_32, asserts_32), (1540, 0, 3147));
}

#[test]
fn 检查表静态上界超限时拒绝且硬件取证多字仍守卫证据区() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let arch =
        isla_lib::config::read_merged_config(&Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_boom.toml"))
            .unwrap();
    let cfg = Riscv64Isa::replay_config(&arch, &arch["platform"]["harness"]).unwrap();

    // 1. 静态上界 expected + 16 * max_words > limit 时直接 UNSAT。
    let mut tight = cfg.clone();
    tight.paging = None;
    let layout = tight.harness_layout(4).unwrap();
    // 使 evidence() = reserved[1] - 0x8000 == expected + 16，容许 1 字、拒绝 2 字。
    tight.harness.reserved[1] = layout.expected + 0x8010;
    let state = State {
        hardware_only: Exp::Bool(false),
        misa_reads: [Exp::Bool(false), Exp::Bool(false)],
        privilege: bits64(3, 2),
        status: word(0xa00000000),
        satp: word(0),
        menvcfg: word(0),
        pmp: vec![(bits64(0x9c, 8), word(0x2000_09ff))],
    };
    for (words, expected) in [(0usize, true), (1usize, true), (2usize, false)] {
        let mut solver = Solver::<B64>::new(&ctx);
        let accesses: Vec<MemoryAccess> =
            (0..words).map(|i| (word(0x8020_0000 + i as u64 * 8), bits64(0, 8), Exp::Bool(true), true)).collect();
        state
            .constrain(
                &tight,
                &mut solver,
                &accesses,
                Exp::Bool(false),
                &[(word(PC), 4, 0, bits64(3, 2))],
                bits64(3, 2),
                Exp::Bool(true),
                word(PC + 4),
            )
            .unwrap();
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), expected, "words={words}");
    }

    // 2. Mailbox::Tsi(putchar=false) + hardware_only=true + 多字访存时，
    //    锁定 max_request + 8 处禁止写仍必须 UNSAT，放开写后 SAT。
    let layout = cfg.harness_layout(4).unwrap();
    let max_words = 4usize;
    let max_request = layout.evidence() + (HarnessLayout::retired_words(false, max_words) as u64 + 2) * 8;
    let blocked_napot = (max_request + 8) >> 2;
    for (perm, expected) in [(0x99u64, false), (0x9bu64, true)] {
        let mut solver = Solver::<B64>::new(&ctx);
        let state = State {
            hardware_only: Exp::Bool(true),
            misa_reads: [Exp::Bool(false), Exp::Bool(false)],
            privilege: bits64(3, 2),
            status: word(0xa00000000),
            satp: word(0),
            menvcfg: word(0),
            pmp: vec![(bits64(perm, 8), word(blocked_napot))],
        };
        let accesses: Vec<MemoryAccess> =
            (0..max_words).map(|i| (word(0x8020_0000 + i as u64 * 8), bits64(0, 8), Exp::Bool(true), true)).collect();
        state
            .constrain(
                &cfg,
                &mut solver,
                &accesses,
                Exp::Bool(false),
                &[(word(PC), 4, 0, bits64(3, 2))],
                bits64(3, 2),
                Exp::Bool(true),
                word(PC + 4),
            )
            .unwrap();
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), expected, "perm={perm:#x}");
    }

    // 3. grain=0 下用锁定 NA4（cfg=0x93, L|NA4|R|W）仅覆盖 [max_request+8, max_request+12) 时，
    //    8 字节写跨 NA4 边界必须返回 UNSAT（不得误用 width=1 放行）。
    let mut cfg_g0 = cfg.clone();
    cfg_g0.pmp.as_mut().unwrap().grain = 0;
    let mut solver = Solver::<B64>::new(&ctx);
    let na4_state = State {
        hardware_only: Exp::Bool(true),
        misa_reads: [Exp::Bool(false), Exp::Bool(false)],
        privilege: bits64(3, 2),
        status: word(0xa00000000),
        satp: word(0),
        menvcfg: word(0),
        pmp: vec![(bits64(0x93, 8), word((max_request + 8) >> 2))],
    };
    let accesses: Vec<MemoryAccess> =
        (0..max_words).map(|i| (word(0x8020_0000 + i as u64 * 8), bits64(0, 8), Exp::Bool(true), true)).collect();
    na4_state
        .constrain(
            &cfg_g0,
            &mut solver,
            &accesses,
            Exp::Bool(false),
            &[(word(PC), 4, 0, bits64(3, 2))],
            bits64(3, 2),
            Exp::Bool(true),
            word(PC + 4),
        )
        .unwrap();
    assert_eq!(solver.check_sat_for_witness(None).unwrap(), false, "grain=0 NA4 跨边界 8 字节写必须 UNSAT");
}

#[test]
fn 前缀链中途sret降权后继步按降权后特权级约束取指() {
    use serde_json::json;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let isa = Riscv64Isa::with_replay(config());
    let (shared, mut path) = user_path();
    path.pre.insert("PC".into(), Val::Bits(B64::new(PC + 4, 64)));
    path.pre.insert("nextPC".into(), Val::Bits(B64::new(PC + 8, 64)));
    path.post.insert("nextPC".into(), Val::Bits(B64::new(PC + 8, 64)));

    let make_prefix = |grant_pmp: bool| -> Sample {
        let mut pmpaddr = vec![json!({"bits": "0".repeat(64)}); 64];
        let mut pmpcfg = vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 64];
        if grant_pmp {
            pmpaddr[0] = json!({"bits": format!("{:064b}", PMP[0].1)});
            pmpaddr[1] = json!({"bits": format!("{:064b}", PMP[1].1)});
            pmpcfg[0] = json!({"struct": {"bits": {"bits": format!("{:08b}", PMP[0].0)}}});
            pmpcfg[1] = json!({"struct": {"bits": {"bits": format!("{:08b}", PMP[1].0)}}});
        }
        let mut pre = BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x1020_0073u32)})),
            ("PC".into(), json!({"bits": format!("{PC:064b}")})),
            ("nextPC".into(), json!({"bits": format!("{:064b}", PC + 4)})),
            ("cur_privilege".into(), json!({"enum": "Machine"})),
            ("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0xa00000000u64)}}})),
            ("satp".into(), json!({"bits": format!("{:064b}", 0u64)})),
            ("pmpaddr_n".into(), json!({"vector": pmpaddr})),
            ("pmpcfg_n".into(), json!({"vector": pmpcfg})),
        ]);
        let mut post = pre.clone();
        post.insert("cur_privilege".into(), json!({"enum": "User"}));
        post.insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0xa00000020u64)}}}));
        pre.insert("sepc".into(), json!({"bits": format!("{:064b}", PC + 4)}));
        let mut checks = isla_lib::executor::samples::ExpectedStateChecks::default();
        checks.written_registers.extend(["cur_privilege".into(), "mstatus".into(), "nextPC".into()]);
        Sample {
            terminal: Default::default(),
            schema_version: 1,
            sample_id: 1,
            mode: "fork".into(),
            path_signature: 0,
            clause_id: "zSRET".into(),
            class_id: None,
            truncated: false,
            pre_registers: pre,
            post_registers: post,
            checks,
            isa_state: Default::default(),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: Vec::new(),
            post_memory: Vec::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: String::new(),
            shadow: None,
        }
    };

    let ctx = Context::new(Config::for_model());
    // 前缀 M 态 sret(SPP=0) 降权到 U 态后，若 PMP 全零阻止 0x80001004 U 态取指，bind_replay 必须 UNSAT。
    let blocked_prefix = make_prefix(false);
    let mut solver = Solver::new(&ctx);
    isa.bind_replay(
        &[&path],
        ReplayContext { prefix: Some(&blocked_prefix), suffix: None },
        EntryMode::Mprv,
        &shared,
        &mut solver,
    )
    .unwrap();
    assert_eq!(solver.check_sat_for_witness(None).unwrap(), false);

    // PMP 授权可执行窗口后，同一前缀 + U 态后继步必须 SAT。
    let allowed_prefix = make_prefix(true);
    let mut solver = Solver::new(&ctx);
    isa.bind_replay(
        &[&path],
        ReplayContext { prefix: Some(&allowed_prefix), suffix: None },
        EntryMode::Mprv,
        &shared,
        &mut solver,
    )
    .unwrap();
    assert_eq!(solver.check_sat_for_witness(None).unwrap(), true);
}

#[test]
fn 显式写sstatus或mstatus后接xret被generate_case与bind_replay一致拒绝() {
    use crate::isarch::isa::SampleCodec;
    use isla_lib::smt::EnumMember;
    use serde_json::json;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let isa = Riscv64Isa::with_replay(config());
    let ctx = Context::new(Config::for_model());

    let make_chain = |first_enc: u32, second_enc: u32, cur_priv: &str, post_priv: &str| -> Sample {
        let mut pmpaddr = vec![json!({"bits": "0".repeat(64)}); 64];
        let mut pmpcfg = vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 64];
        pmpaddr[0] = json!({"bits": format!("{:064b}", PMP[0].1)});
        pmpaddr[1] = json!({"bits": format!("{:064b}", PMP[1].1)});
        pmpcfg[0] = json!({"struct": {"bits": {"bits": format!("{:08b}", PMP[0].0)}}});
        pmpcfg[1] = json!({"struct": {"bits": {"bits": format!("{:08b}", PMP[1].0)}}});
        let pre = BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{first_enc:032b}")})),
            ("PC".into(), json!({"bits": format!("{PC:064b}")})),
            ("nextPC".into(), json!({"bits": format!("{:064b}", PC + 4)})),
            ("cur_privilege".into(), json!({"enum": cur_priv})),
            ("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0xa00000800u64)}}})),
            ("satp".into(), json!({"bits": format!("{:064b}", 0u64)})),
            ("x1".into(), json!({"bits": format!("{:064b}", 0xa00000000u64)})),
            ("mepc".into(), json!({"bits": format!("{:064b}", PC + 8)})),
            ("sepc".into(), json!({"bits": format!("{:064b}", PC + 8)})),
            ("pmpaddr_n".into(), json!({"vector": pmpaddr})),
            ("pmpcfg_n".into(), json!({"vector": pmpcfg})),
        ]);
        let mut post = pre.clone();
        post.insert("cur_privilege".into(), json!({"enum": post_priv}));
        post.insert("nextPC".into(), json!({"bits": format!("{:064b}", PC + 8)}));
        let mut checks = isla_lib::executor::samples::ExpectedStateChecks::default();
        checks.written_registers.extend(["cur_privilege".into(), "mstatus".into(), "nextPC".into()]);
        Sample {
            terminal: Default::default(),
            schema_version: 1,
            sample_id: 1,
            mode: "fork".into(),
            path_signature: 0,
            clause_id: "zCSR".into(),
            class_id: None,
            truncated: false,
            pre_registers: pre,
            post_registers: post,
            checks,
            isa_state: Default::default(),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: Vec::new(),
            post_memory: Vec::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: String::new(),
            shadow: Some(isla_lib::executor::samples::ShadowSpec {
                topology: "chained_suffix".into(),
                chained_suffix: vec![second_enc.to_le_bytes().to_vec()],
                main_certified: true,
                chain_certified: true,
                actual_certified: true,
                installed: true,
                ..Default::default()
            }),
        }
    };

    // 1) csrrw sstatus(0x100) -> sret、csrrw mstatus(0x300) -> mret/sret、以及 M 态 csrrw mstatus(0x300) -> ld
    for (csr_write, second, cur_priv, post_priv, member) in [
        (0x1000_9073u32, 0x1020_0073u32, "Supervisor", "User", 1usize),
        (0x3000_9073u32, 0x3020_0073u32, "Machine", "User", 3usize),
        (0x3000_9073u32, 0x1020_0073u32, "Machine", "User", 3usize),
        (0x3000_9073u32, 0x0001_b103u32, "Machine", "Machine", 3usize),
    ] {
        let mut chained = make_chain(csr_write, second, cur_priv, post_priv);
        if second == 0x0001_b103 {
            chained.pre_registers.insert("x3".into(), json!({"bits": format!("{:064b}", 0x8020_0000u64)}));
            chained.pre_memory = cells(0x8020_0000, 0x1122_3344_5566_7788);
            chained.post_memory = chained.pre_memory.clone();
        }
        assert_eq!(isa.generate_case(&chained).err(), Some(CaseGenerationError::UnobservableState("mstatus".into())));

        // bind_replay 形式 A：单步 CSR 写作为 prefix，后继指令作为当前求解路径 -> 返回 Ok 且 UNSAT。
        let mut single_prefix = chained.clone();
        single_prefix.shadow = None;
        single_prefix.pre_memory.clear();
        single_prefix.post_memory.clear();
        single_prefix.post_registers.insert("cur_privilege".into(), json!({"enum": cur_priv}));
        single_prefix.post_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", PC + 4)}));
        let (mut shared, mut next_path) = user_path();
        let priv_id = shared.symtab.intern("zPrivilege");
        let priv_val = Val::Enum(EnumMember { enum_id: isla_lib::smt::EnumId::from_name(priv_id), member });
        next_path.pre.remove("pmpcfg_n");
        next_path.pre.insert("cur_privilege".into(), priv_val);
        next_path.pre.insert("$encoding".into(), Val::Bits(B64::new(u64::from(second), 32)));
        next_path.pre.insert("PC".into(), Val::Bits(B64::new(PC + 4, 64)));
        next_path.pre.insert("nextPC".into(), Val::Bits(B64::new(PC + 8, 64)));
        next_path.post.insert("nextPC".into(), Val::Bits(B64::new(PC + 8, 64)));
        let mut solver = Solver::new(&ctx);
        isa.bind_replay(
            &[&next_path],
            ReplayContext { prefix: Some(&single_prefix), suffix: None },
            EntryMode::Mprv,
            &shared,
            &mut solver,
        )
        .unwrap();
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), false);

        // bind_replay 形式 B：两步污染链作为 prefix，后接普通指令 -> 同样返回 Ok 且 UNSAT。
        let (shared, mut tail_path) = user_path();
        tail_path.pre.remove("pmpcfg_n");
        tail_path.pre.insert("PC".into(), Val::Bits(B64::new(PC + 8, 64)));
        tail_path.pre.insert("nextPC".into(), Val::Bits(B64::new(PC + 12, 64)));
        tail_path.post.insert("nextPC".into(), Val::Bits(B64::new(PC + 12, 64)));
        let mut solver = Solver::new(&ctx);
        isa.bind_replay(
            &[&tail_path],
            ReplayContext { prefix: Some(&chained), suffix: None },
            EntryMode::Mprv,
            &shared,
            &mut solver,
        )
        .unwrap();
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), false);
    }

    // 2) 对照：写 sstatus(0x100) 后接无 sret 的普通指令（addi x2, x2, 1 = 0x00110113）保持放行。
    let valid_sstatus_chain = make_chain(0x1000_9073, 0x0011_0113, "Supervisor", "Supervisor");
    assert_eq!(isa.generate_case(&valid_sstatus_chain).is_ok(), true);
}

#[test]
fn s态sret降权至u态的无内存写链在sv39_pte_u为0时被generate_case拒绝() {
    use crate::isarch::isa::SampleCodec;
    use serde_json::json;

    let isa = Riscv64Isa::with_replay(config());
    let mut pmpaddr = vec![json!({"bits": "0".repeat(64)}); 64];
    let mut pmpcfg = vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 64];
    pmpaddr[0] = json!({"bits": format!("{:064b}", PMP[0].1)});
    pmpaddr[1] = json!({"bits": format!("{:064b}", PMP[1].1)});
    pmpcfg[0] = json!({"struct": {"bits": {"bits": format!("{:08b}", PMP[0].0)}}});
    pmpcfg[1] = json!({"struct": {"bits": {"bits": format!("{:08b}", PMP[1].0)}}});

    // Sv39 1GiB 恒等叶 PTE = 0x2000_00cb（V|R|X|A|D，PTE.U=0）：S 态取指合法，U 态后继取指页异常。
    let s_only_pte = cells(ROOT, 0x2000_00cb);
    let pre = BTreeMap::from([
        ("$encoding".into(), json!({"bits": format!("{:032b}", 0x1020_0073u32)})),
        ("PC".into(), json!({"bits": format!("{PC:064b}")})),
        ("nextPC".into(), json!({"bits": format!("{:064b}", PC + 4)})),
        ("cur_privilege".into(), json!({"enum": "Supervisor"})),
        ("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0xa00000000u64)}}})),
        ("satp".into(), json!({"bits": format!("{SATP:064b}")})),
        ("sepc".into(), json!({"bits": format!("{:064b}", PC + 4)})),
        ("pmpaddr_n".into(), json!({"vector": pmpaddr})),
        ("pmpcfg_n".into(), json!({"vector": pmpcfg})),
    ]);
    let mut post = pre.clone();
    post.insert("cur_privilege".into(), json!({"enum": "User"}));
    post.insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0xa00000020u64)}}}));
    post.insert("nextPC".into(), json!({"bits": format!("{:064b}", PC + 8)}));
    let mut checks = isla_lib::executor::samples::ExpectedStateChecks::default();
    checks.written_registers.extend(["cur_privilege".into(), "mstatus".into(), "nextPC".into()]);

    let sample = Sample {
        terminal: Default::default(),
        schema_version: 1,
        sample_id: 1,
        mode: "fork".into(),
        path_signature: 0,
        clause_id: "zSRET".into(),
        class_id: None,
        truncated: false,
        pre_registers: pre,
        post_registers: post,
        checks,
        isa_state: Default::default(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: s_only_pte.clone(),
        post_memory: s_only_pte,
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: String::new(),
        shadow: Some(isla_lib::executor::samples::ShadowSpec {
            topology: "chained_suffix".into(),
            chained_suffix: vec![0x0010_8093u32.to_le_bytes().to_vec()],
            main_certified: true,
            chain_certified: true,
            actual_certified: true,
            installed: true,
            ..Default::default()
        }),
    };

    assert_eq!(
        isa.generate_case(&sample).err(),
        Some(CaseGenerationError::UnobservableState("U 态测试桩取指映射".into()))
    );
}

#[test]
fn 分页跳转落点支持非恒等虚拟地址并对齐落点校验() {
    use crate::isarch::isa::SampleCodec;
    use isla_lib::smt::EnumMember;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = config();
    let isa = Riscv64Isa::with_replay(cfg.clone());
    let ctx = Context::new(Config::for_model());

    // 覆盖 U 态高半区规范地址、S 态高半区规范地址与低虚拟地址，均经 Sv39 1GiB 超级页映射到可执行 RAM (VA != PA)。
    for (member, priv_enum, status, target_va, leaf_flags, expected_pa) in [
        (0usize, Privilege::User, 0xa00000000u64, 0xffff_ffc0_0020_2002u64, 0xdbu64, 0x8020_2002u64),
        (1usize, Privilege::Supervisor, 0xa00000800u64, 0xffff_ffc0_0020_2004u64, 0xcbu64, 0x8020_2004u64),
        (0usize, Privilege::User, 0xa00000000u64, 0x0000_0000_0020_2004u64, 0xdbu64, 0x8020_2004u64),
    ] {
        let (mut shared, mut path) = user_path();
        let priv_id = shared.symtab.intern("zPrivilege");
        let priv_val = Val::Enum(EnumMember { enum_id: isla_lib::smt::EnumId::from_name(priv_id), member });
        path.pre.insert("cur_privilege".into(), priv_val.clone());
        path.post.insert("cur_privilege".into(), priv_val);
        path.pre.insert("mstatus".into(), Val::Bits(B64::new(status, 64)));
        path.pre.insert("$encoding".into(), Val::Bits(B64::new(0x0000_8067, 32)));
        path.post.insert("nextPC".into(), Val::Bits(B64::new(target_va, 64)));
        let mut addrs = vec![Val::Bits(B64::new(0, 64)); 64];
        // NAPOT 0x2007_ffff 覆盖 0x8000_0000..0x8040_0000 (R|X)，同时覆盖载荷与 0x8020_2002/0x8020_2004 物理落点。
        addrs[0] = Val::Bits(B64::new(0x2007_ffff, 64));
        addrs[1] = Val::Bits(B64::new(PMP[1].1, 64));
        path.pre.insert("pmpaddr_n".into(), Val::Vector(addrs));

        let mut solver = Solver::new(&ctx);
        let plan = isa.bind_replay(&[&path], ReplayContext::default(), EntryMode::Mret, &shared, &mut solver).unwrap();
        // 锁定目标 VA 对应的根槽为 1GiB 超级页（基址 0x8000_0000），使 VA != PA 且精确落到 expected_pa。
        let target_root_slot = sample::pte_address(0x8010_0000, target_va, 2);
        let target_pte = RiscvPte::new(0x80000, leaf_flags).bits;
        for (active, addr, val) in &plan.slots {
            solver.assert(or(
                not(and(active.clone(), eq(addr.clone(), word(target_root_slot)))),
                eq(val.clone(), word(target_pte)),
            ));
        }
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), true);

        let mut model = Model::new(&solver);
        model.set_complete_model(true);
        let mut sample = path.materialize(&mut model, &shared, "fork", 1, None).unwrap();
        plan.concretize(&mut sample, &mut model).unwrap();
        let case = isa.generate_case(&sample).unwrap();
        let (outcome, visited) = validate_fetch(
            &cfg,
            &case.riscv().pmp_entries,
            SATP,
            0,
            priv_enum,
            target_va,
            4,
            &case.memory_writes,
            FetchStage::Landing,
        )
        .unwrap();
        assert_eq!(outcome, FetchOutcome::Executable(expected_pa));
        assert_ne!(expected_pa, target_va);
        assert_eq!(visited, vec![target_root_slot]);
    }
}

#[test]
fn 分页跳转落点支持取指页异常与取指访问异常() {
    use crate::isarch::isa::SampleCodec;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = config();
    let isa = Riscv64Isa::with_replay(cfg.clone());
    let ctx = Context::new(Config::for_model());

    let run_fault = |target_va: u64, forced_pte: Option<u64>, expected_cause: u64, expected_visited: Vec<u64>| {
        let (shared, mut path) = user_path();
        path.pre.insert("$encoding".into(), Val::Bits(B64::new(0x0000_8067, 32)));
        path.post.insert("nextPC".into(), Val::Bits(B64::new(target_va, 64)));
        let mut addrs = vec![Val::Bits(B64::new(0, 64)); 64];
        addrs[0] = Val::Bits(B64::new(PMP[0].1, 64));
        addrs[1] = Val::Bits(B64::new(PMP[1].1, 64));
        path.pre.insert("pmpaddr_n".into(), Val::Vector(addrs));

        let mut solver = Solver::new(&ctx);
        let plan = isa.bind_replay(&[&path], ReplayContext::default(), EntryMode::Mret, &shared, &mut solver).unwrap();
        if let Some(pte_bits) = forced_pte {
            let root_slot = sample::pte_address(0x8010_0000, target_va, 2);
            for (active, addr, val) in &plan.slots {
                solver.assert(or(
                    not(and(active.clone(), eq(addr.clone(), word(root_slot)))),
                    eq(val.clone(), word(pte_bits)),
                ));
            }
        }
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), true);

        let mut model = Model::new(&solver);
        model.set_complete_model(true);
        let installed_addrs: Vec<u64> = plan.words(&mut model).unwrap().into_iter().map(|(a, _)| a).collect();
        let mut expected_installed = vec![ROOT];
        expected_installed.extend(&expected_visited);
        expected_installed.sort_unstable();
        let mut actual_installed = installed_addrs;
        actual_installed.sort_unstable();
        assert_eq!(actual_installed, expected_installed);
        let mut sample = path.materialize(&mut model, &shared, "fork", 1, None).unwrap();
        plan.concretize(&mut sample, &mut model).unwrap();
        let case = isa.generate_case(&sample).unwrap();
        let (outcome, visited) = validate_fetch(
            &cfg,
            &case.riscv().pmp_entries,
            SATP,
            0,
            Privilege::User,
            target_va,
            4,
            &case.memory_writes,
            FetchStage::Landing,
        )
        .unwrap();
        assert_eq!(outcome, FetchOutcome::Fault(expected_cause));
        assert_eq!(visited, expected_visited);
    };

    let high_va = 0xffff_ffc0_0020_2000u64;
    let high_root = sample::pte_address(0x8010_0000, high_va, 2);
    // 1. 非规范 Sv39 虚拟地址 -> 取指页异常 (12)，且不访问任何页表槽。
    run_fault(0x0000_0040_0000_2000, None, 12, vec![]);
    // 2. 规范虚拟地址但 V=0 -> 取指页异常 (12)。
    run_fault(high_va, Some(0), 12, vec![high_root]);
    // 3. 规范虚拟地址但叶 PTE 缺少 X 权限 (V|R|U|A = 0x53) -> 取指页异常 (12)。
    run_fault(high_va, Some(RiscvPte::new(0x80000, 0x53).bits), 12, vec![high_root]);
    // 4. 规范虚拟地址且叶 PTE 可执行，但翻译后物理地址 0xc020_2000 不在 PMP 允许范围 -> 取指访问异常 (1)。
    run_fault(high_va, Some(RiscvPte::new(0xc0000, 0xdb).bits), 1, vec![high_root]);
}

#[test]
fn 载荷本体取指仍严格要求恒等映射() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = config();
    let ctx = Context::new(Config::for_model());
    // 载荷 PC=0x8000_1000 的 1GiB 超级页映射到 0x8000_0000 (恒等) 必须 SAT，映射到 0xc000_0000 (非恒等) 必须 UNSAT。
    for (ppn, expected) in [(0x80000u64, true), (0xc0000u64, false)] {
        let mut solver = Solver::<B64>::new(&ctx);
        let state = State {
            hardware_only: Exp::Bool(false),
            misa_reads: [Exp::Bool(false), Exp::Bool(false)],
            privilege: bits64(0, 2),
            status: word(0),
            satp: word(SATP),
            menvcfg: word(0),
            pmp: vec![(bits64(0x1d, 8), word(0x3fff_ffff)), (bits64(0x19, 8), word(PMP[1].1))],
        };
        let plan = state
            .constrain(
                &cfg,
                &mut solver,
                &[],
                Exp::Bool(false),
                &[(word(PC), 4, 0, bits64(0, 2))],
                bits64(0, 2),
                Exp::Bool(true),
                word(PC + 4),
            )
            .unwrap();
        let root_slot = sample::pte_address(0x8010_0000, PC, 2);
        for (active, addr, val) in &plan.slots {
            solver.assert(or(
                not(and(active.clone(), eq(addr.clone(), word(root_slot)))),
                eq(val.clone(), word(RiscvPte::new(ppn, 0xdb).bits)),
            ));
        }
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), expected);
    }
}

#[test]
fn 缺pmp向量时bind_replay合成符号pmp且空pmp拒绝s态访问() {
    use crate::isarch::isa::SampleCodec;
    use isla_lib::smt::EnumMember;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    assert_eq!(sample::pmp_allows_s_access(&[], 54, 0, 0x8000_0000, 8, 1), false);
    assert_eq!(sample::pmp_allows_s_instruction_fetch(&[], 54, 0, 0x8000_1000, 0x8000_1004), false);

    let cfg = config();
    let isa = Riscv64Isa::with_replay(cfg.clone());
    let ctx = Context::new(Config::for_model());
    let target_va = 0xffff_ffc0_0020_2000u64;
    let target_root = sample::pte_address(0x8010_0000, target_va, 2);

    // 1) M→U MRET 路径缺少 pmpcfg_n/pmpaddr_n 时，bind_replay 必须合成 64 项符号 PMP 向量。
    //    固定合成的 PMP 全部关闭 (cfg=0) → 走表即 Fault(1)，不安装任何页表槽。
    {
        let (mut shared, mut path) = user_path();
        let priv_id = shared.symtab.intern("zPrivilege");
        let machine = Val::Enum(EnumMember { enum_id: isla_lib::smt::EnumId::from_name(priv_id), member: 2 });
        let user = Val::Enum(EnumMember { enum_id: isla_lib::smt::EnumId::from_name(priv_id), member: 0 });
        path.pre.remove("pmpcfg_n");
        path.pre.remove("pmpaddr_n");
        path.pre.insert("cur_privilege".into(), machine);
        path.post.insert("cur_privilege".into(), user);
        path.pre.insert("$encoding".into(), Val::Bits(B64::new(0x3020_0073, 32)));
        path.post.insert("nextPC".into(), Val::Bits(B64::new(target_va, 64)));

        let mut solver = Solver::new(&ctx);
        let plan = isa.bind_replay(&[&path], ReplayContext::default(), EntryMode::Mret, &shared, &mut solver).unwrap();
        let cfg_vec = plan.vectors.get("pmpcfg_n").expect("必须合成 pmpcfg_n 符号向量");
        let addr_vec = plan.vectors.get("pmpaddr_n").expect("必须合成 pmpaddr_n 符号向量");
        assert_eq!(cfg_vec.struct_field, Some("bits"));
        assert_eq!(cfg_vec.values.len(), 64);
        assert_eq!(addr_vec.struct_field, None);
        assert_eq!(addr_vec.values.len(), 64);
        for v in &cfg_vec.values {
            solver.assert_eq(v.clone(), bits64(0, 8));
        }
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), true);

        let mut model = Model::new(&solver);
        model.set_complete_model(true);
        let installed: Vec<u64> = plan.words(&mut model).unwrap().into_iter().map(|(a, _)| a).collect();
        assert_eq!(installed, Vec::<u64>::new());
        let mut sample = path.materialize(&mut model, &shared, "fork", 1, None).unwrap();
        plan.concretize(&mut sample, &mut model).unwrap();
        let case = isa.generate_case(&sample).unwrap();
        assert_eq!(case.riscv().pmp_entries.len(), cfg.pmp.as_ref().unwrap().entries);
        assert_eq!(
            validate_fetch(
                &cfg,
                &case.riscv().pmp_entries,
                SATP,
                0,
                Privilege::User,
                target_va,
                4,
                &case.memory_writes,
                FetchStage::Landing,
            )
            .unwrap(),
            (FetchOutcome::Fault(1), Vec::<u64>::new())
        );
    }

    // 2) 非访存 U 态路径缺少 pmpcfg_n/pmpaddr_n 时，SMT 通过合成符号 PMP 向量自然求解出合法 PMP。
    {
        let (shared, mut path) = user_path();
        path.pre.remove("pmpcfg_n");
        path.pre.remove("pmpaddr_n");
        let mut solver = Solver::new(&ctx);
        let plan = isa.bind_replay(&[&path], ReplayContext::default(), EntryMode::Mret, &shared, &mut solver).unwrap();
        assert!(plan.vectors.contains_key("pmpcfg_n"));
        assert!(plan.vectors.contains_key("pmpaddr_n"));
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), true);
        let mut model = Model::new(&solver);
        model.set_complete_model(true);
        let mut sample = path.materialize(&mut model, &shared, "fork", 1, None).unwrap();
        plan.concretize(&mut sample, &mut model).unwrap();
        let case = isa.generate_case(&sample).unwrap();
        assert_eq!(
            validate_fetch(
                &cfg,
                &case.riscv().pmp_entries,
                SATP,
                0,
                Privilege::User,
                PC,
                4,
                &case.memory_writes,
                FetchStage::Payload,
            )
            .unwrap()
            .0,
            FetchOutcome::Executable(PC)
        );
    }

    // 3) 固定合成的 PMP 仅开放页表读 (PMP[1]) 时，有效叶项与无效项分别产出 Fault(1) 与 Fault(12)。
    for (pte_bits, expected_cause) in [(RiscvPte::new(0x80000, 0xdb).bits, 1u64), (0u64, 12u64)] {
        let (mut shared, mut path) = user_path();
        let priv_id = shared.symtab.intern("zPrivilege");
        let machine = Val::Enum(EnumMember { enum_id: isla_lib::smt::EnumId::from_name(priv_id), member: 2 });
        let user = Val::Enum(EnumMember { enum_id: isla_lib::smt::EnumId::from_name(priv_id), member: 0 });
        path.pre.remove("pmpcfg_n");
        path.pre.remove("pmpaddr_n");
        path.pre.insert("cur_privilege".into(), machine);
        path.post.insert("cur_privilege".into(), user);
        path.pre.insert("$encoding".into(), Val::Bits(B64::new(0x3020_0073, 32)));
        path.post.insert("nextPC".into(), Val::Bits(B64::new(target_va, 64)));

        let mut solver = Solver::new(&ctx);
        let plan = isa.bind_replay(&[&path], ReplayContext::default(), EntryMode::Mret, &shared, &mut solver).unwrap();
        let cfg_vec = &plan.vectors["pmpcfg_n"].values;
        let addr_vec = &plan.vectors["pmpaddr_n"].values;
        solver.assert_eq(cfg_vec[0].clone(), bits64(u64::from(PMP[1].0), 8));
        solver.assert_eq(addr_vec[0].clone(), word(PMP[1].1));
        solver.assert_eq(cfg_vec[1].clone(), bits64(0, 8));
        solver.assert_eq(addr_vec[1].clone(), word(0));
        for (active, addr, val) in &plan.slots {
            solver.assert(or(
                not(and(active.clone(), eq(addr.clone(), word(target_root)))),
                eq(val.clone(), word(pte_bits)),
            ));
        }
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), true);

        let mut model = Model::new(&solver);
        model.set_complete_model(true);
        let installed: Vec<u64> = plan.words(&mut model).unwrap().into_iter().map(|(a, _)| a).collect();
        assert_eq!(installed, vec![target_root]);
        let mut sample = path.materialize(&mut model, &shared, "fork", 1, None).unwrap();
        plan.concretize(&mut sample, &mut model).unwrap();
        let case = isa.generate_case(&sample).unwrap();
        assert_eq!(
            validate_fetch(
                &cfg,
                &case.riscv().pmp_entries,
                SATP,
                0,
                Privilege::User,
                target_va,
                4,
                &case.memory_writes,
                FetchStage::Landing,
            )
            .unwrap(),
            (FetchOutcome::Fault(expected_cause), vec![target_root])
        );
    }
}

#[test]
fn svnapot缺省为none时落点n位叶项与validate_fetch契约一致() {
    use crate::isarch::isa::SampleCodec;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut cfg = config();
    cfg.paging.as_mut().unwrap().svnapot = None;
    let isa = Riscv64Isa::with_replay(cfg.clone());
    let ctx = Context::new(Config::for_model());

    let target_va = 0xffff_ffc0_0000_3004u64;
    let l2_slot = sample::pte_address(0x8010_0000, target_va, 2);
    let l1_table = 0x8010_2000u64;
    let l1_slot = sample::pte_address(l1_table, target_va, 1);
    let l0_table = 0x8010_3000u64;
    let l0_slot = sample::pte_address(l0_table, target_va, 0);
    let l2_pte = RiscvPte::new(l1_table >> 12, 0x01).bits;
    let l1_pte = RiscvPte::new(l0_table >> 12, 0x01).bits;
    let l0_napot_pte = RiscvPte::new(0x80208, 0xdb).bits | (1 << 63);

    let (shared, mut path) = user_path();
    path.pre.insert("$encoding".into(), Val::Bits(B64::new(0x0000_8067, 32)));
    path.post.insert("nextPC".into(), Val::Bits(B64::new(target_va, 64)));
    let mut addrs = vec![Val::Bits(B64::new(0, 64)); 64];
    addrs[0] = Val::Bits(B64::new(0x2007_ffff, 64));
    addrs[1] = Val::Bits(B64::new(PMP[1].1, 64));
    path.pre.insert("pmpaddr_n".into(), Val::Vector(addrs));

    let mut solver = Solver::new(&ctx);
    let plan = isa.bind_replay(&[&path], ReplayContext::default(), EntryMode::Mret, &shared, &mut solver).unwrap();
    for &(slot_addr, pte_bits) in &[(l2_slot, l2_pte), (l1_slot, l1_pte), (l0_slot, l0_napot_pte)] {
        for (active, addr, val) in &plan.slots {
            solver.assert(or(
                not(and(active.clone(), eq(addr.clone(), word(slot_addr)))),
                eq(val.clone(), word(pte_bits)),
            ));
        }
    }
    assert_eq!(solver.check_sat_for_witness(None).unwrap(), true);

    let mut model = Model::new(&solver);
    model.set_complete_model(true);
    let mut sample = path.materialize(&mut model, &shared, "fork", 1, None).unwrap();
    plan.concretize(&mut sample, &mut model).unwrap();
    let case = isa.generate_case(&sample).unwrap();
    assert_eq!(
        validate_fetch(
            &cfg,
            &case.riscv().pmp_entries,
            SATP,
            0,
            Privilege::User,
            target_va,
            4,
            &case.memory_writes,
            FetchStage::Landing,
        )
        .unwrap(),
        (FetchOutcome::Executable(0x8020_3004), vec![l2_slot, l1_slot, l0_slot])
    );
}

#[test]
fn 未分页pmp拒绝落点不施加ecall重叠约束() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = config();
    let ctx = Context::new(Config::for_model());
    let target = 0x8020_0000u64;
    // 锁定 PMP 项仅允许读 (L|NAPOT|R = 0x99) 覆盖 0x8020_0000..0x8020_1000，阻止 M 态取指但允许数据读。
    let pmp = vec![(bits64(0x99, 8), word(0x2008_01ff)), (bits64(0, 8), word(0))];
    let state = State {
        hardware_only: Exp::Bool(false),
        misa_reads: [Exp::Bool(false), Exp::Bool(false)],
        privilege: bits64(3, 2),
        status: word(0),
        satp: word(0),
        menvcfg: word(0),
        pmp,
    };
    let accesses = [(word(target), bits64(0x5a, 8), Exp::Bool(true), true)];
    let mut solver = Solver::<B64>::new(&ctx);
    state
        .constrain(
            &cfg,
            &mut solver,
            &accesses,
            Exp::Bool(false),
            &[(word(PC), 4, 0, bits64(3, 2))],
            bits64(3, 2),
            Exp::Bool(true),
            word(target),
        )
        .unwrap();
    assert_eq!(solver.check_sat_for_witness(None).unwrap(), true);
    let entries = [PmpEntry { cfg: 0x99, address: 0x2008_01ff }, PmpEntry { cfg: 0, address: 0 }];
    assert_eq!(
        validate_fetch(&cfg, &entries, 0, 0, Privilege::Machine, target, 4, &[], FetchStage::Landing).unwrap(),
        (FetchOutcome::Fault(1), vec![])
    );
}

#[test]
fn 非叶ppn第40与43位置位超pa位宽时落点返回访问异常不被截断() {
    let cfg = config();
    let target_va = 0xffff_ffc0_0020_2000u64;
    let l2_slot = sample::pte_address(0x8010_0000, target_va, 2);
    let entries = [PmpEntry { cfg: PMP[0].0, address: PMP[0].1 }, PmpEntry { cfg: PMP[1].0, address: PMP[1].1 }];
    for high_bit in [40u32, 43u32] {
        // 低位指向有效 RAM 0x8010_2000，但 PPN 高位 (40 / 43) 置位超出 PA 位宽，不得被 40 位掩码截断。
        let ppn = (0x8010_2000u64 >> 12) | (1u64 << high_bit);
        let pte = RiscvPte::new(ppn, 0x01);
        assert_eq!(pte.ppn(), ppn);
        let writes = [MemoryWrite { address: l2_slot, value: pte.bits, expected_value: pte.bits }];
        assert_eq!(
            validate_fetch(&cfg, &entries, SATP, 0, Privilege::User, target_va, 4, &writes, FetchStage::Landing,)
                .unwrap(),
            (FetchOutcome::Fault(1), vec![l2_slot])
        );
    }
}

#[test]
fn 未分页bare跳转到香山空洞sat且产出访问异常不安装ecall() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = config();
    let ctx = Context::new(Config::for_model());
    let hole_pa = 0x3900_2000u64;
    assert!(cfg.region(hole_pa, 4).is_some_and(|r| !r.attributes.executable && !r.forbidden));

    let state = State {
        hardware_only: Exp::Bool(false),
        misa_reads: [Exp::Bool(false), Exp::Bool(false)],
        privilege: bits64(3, 2),
        status: word(0),
        satp: word(0),
        menvcfg: word(0),
        pmp: vec![(bits64(0, 8), word(0)), (bits64(0, 8), word(0))],
    };
    let mut solver = Solver::<B64>::new(&ctx);
    let plan = state
        .constrain(
            &cfg,
            &mut solver,
            &[],
            Exp::Bool(false),
            &[(word(PC), 4, 0, bits64(3, 2))],
            bits64(3, 2),
            Exp::Bool(true),
            word(hole_pa),
        )
        .unwrap();
    assert_eq!(solver.check_sat_for_witness(None).unwrap(), true);
    let mut model = Model::new(&solver);
    model.set_complete_model(true);
    assert_eq!(plan.words(&mut model).unwrap(), Vec::<(u64, u64)>::new());
    let entries = [PmpEntry { cfg: 0, address: 0 }, PmpEntry { cfg: 0, address: 0 }];
    assert_eq!(
        validate_fetch(&cfg, &entries, 0, 0, Privilege::Machine, hole_pa, 4, &[], FetchStage::Landing).unwrap(),
        (FetchOutcome::Fault(1), Vec::<u64>::new())
    );
}

#[test]
fn 稀疏pma未声明区间走表与取指落点均为访问异常且保留forbidden禁探() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut cfg = config();
    let unmapped_pa = 0x3900_2000u64;
    let forbidden_pa = 0x4000_0000u64;
    cfg.regions.retain(|r| !(r.base <= unmapped_pa && unmapped_pa < r.base + r.size));
    let mut forbidden_region = cfg.regions[0].clone();
    forbidden_region.base = forbidden_pa;
    forbidden_region.size = 0x10000;
    forbidden_region.attributes.readable = false;
    forbidden_region.attributes.writable = false;
    forbidden_region.attributes.executable = false;
    forbidden_region.attributes.cacheable = false;
    forbidden_region.forbidden = true;
    cfg.regions.insert(0, forbidden_region);
    assert!(cfg.region(unmapped_pa, 8).is_none());
    assert!(cfg.region(forbidden_pa, 8).is_some_and(|r| r.forbidden));

    let ctx = Context::new(Config::for_model());
    let target_va = 0xffff_ffc0_0020_2000u64;
    let l2_slot = sample::pte_address(0x8010_0000, target_va, 2);
    // 开放 0x8010_0000..0x8010_8000 供 L2/L1/L0 页表读，使走表完整到达叶 PA。
    let pmp_pt_addr = 0x2004_0fffu64;
    let entries = [PmpEntry { cfg: PMP[0].0, address: PMP[0].1 }, PmpEntry { cfg: PMP[1].0, address: pmp_pt_addr }];
    let pmp_exprs =
        vec![(bits64(u64::from(PMP[0].0), 8), word(PMP[0].1)), (bits64(u64::from(PMP[1].0), 8), word(pmp_pt_addr))];

    // 1) 分页落点叶 PA 落在稀疏 PMA 未声明区间 → SMT SAT 且 validate_fetch 为 Fault(1)；
    //    叶 PA 落在 forbidden 区域 → SMT UNSAT 且 validate_fetch 返回 Err。
    for (leaf_pa, expect_sat) in [(unmapped_pa, true), (forbidden_pa, false)] {
        let mut solver = Solver::<B64>::new(&ctx);
        let state = State {
            hardware_only: Exp::Bool(false),
            misa_reads: [Exp::Bool(false), Exp::Bool(false)],
            privilege: bits64(0, 2),
            status: word(0),
            satp: word(SATP),
            menvcfg: word(0),
            pmp: pmp_exprs.clone(),
        };
        let plan = state
            .constrain(
                &cfg,
                &mut solver,
                &[],
                Exp::Bool(false),
                &[(word(PC), 4, 0, bits64(0, 2))],
                bits64(0, 2),
                Exp::Bool(true),
                word(target_va),
            )
            .unwrap();
        let l1_table = 0x8010_2000u64;
        let l1_slot = sample::pte_address(l1_table, target_va, 1);
        let l0_table = 0x8010_3000u64;
        let l0_slot = sample::pte_address(l0_table, target_va, 0);
        let l2_pte = RiscvPte::new(l1_table >> 12, 0x01).bits;
        let l1_pte = RiscvPte::new(l0_table >> 12, 0x01).bits;
        let l0_pte = RiscvPte::new(leaf_pa >> 12, 0xdb).bits;
        for &(slot_addr, pte_bits) in &[(l2_slot, l2_pte), (l1_slot, l1_pte), (l0_slot, l0_pte)] {
            for (active, addr, val) in &plan.slots {
                solver.assert(or(
                    not(and(active.clone(), eq(addr.clone(), word(slot_addr)))),
                    eq(val.clone(), word(pte_bits)),
                ));
            }
        }
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), expect_sat);
        let writes = [
            MemoryWrite { address: l2_slot, value: l2_pte, expected_value: l2_pte },
            MemoryWrite { address: l1_slot, value: l1_pte, expected_value: l1_pte },
            MemoryWrite { address: l0_slot, value: l0_pte, expected_value: l0_pte },
        ];
        let res = validate_fetch(&cfg, &entries, SATP, 0, Privilege::User, target_va, 4, &writes, FetchStage::Landing);
        if expect_sat {
            assert_eq!(res.unwrap(), (FetchOutcome::Fault(1), vec![l2_slot, l1_slot, l0_slot]));
        } else {
            assert!(res.is_err());
        }
    }

    // 2) 非叶 PTE 指向稀疏未声明区间 → validate_fetch 为 Fault(1)；指向 forbidden 区域 → Err。
    for (next_table, expect_fault) in [(unmapped_pa, true), (forbidden_pa, false)] {
        let l2_pte = RiscvPte::new(next_table >> 12, 0x01).bits;
        let writes = [MemoryWrite { address: l2_slot, value: l2_pte, expected_value: l2_pte }];
        let res = validate_fetch(&cfg, &entries, SATP, 0, Privilege::User, target_va, 4, &writes, FetchStage::Landing);
        if expect_fault {
            assert_eq!(res.unwrap(), (FetchOutcome::Fault(1), vec![l2_slot]));
        } else {
            assert!(res.is_err());
        }
    }
}

#[test]
fn 固定后缀提交非法satp写被bind_replay拒绝() {
    use serde_json::json;

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let cfg = config();
    let isa = Riscv64Isa::with_replay(cfg.clone());
    let ctx = Context::new(Config::for_model());

    let make_suffix = |priv_name: &str, post_satp: u64| -> Sample {
        let pre = BTreeMap::from([
            ("PC".into(), json!({"bits": format!("{:064b}", PC + 4)})),
            ("cur_privilege".into(), json!({"enum": priv_name})),
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x1800_1073u32)})),
        ]);
        let post = BTreeMap::from([
            ("cur_privilege".into(), json!({"enum": priv_name})),
            ("nextPC".into(), json!({"bits": format!("{:064b}", PC + 8)})),
            ("satp".into(), json!({"bits": format!("{post_satp:064b}")})),
        ]);
        let mut checks = isla_lib::executor::samples::ExpectedStateChecks::default();
        checks.written_registers.insert("satp".into());
        Sample {
            terminal: Default::default(),
            schema_version: 1,
            sample_id: 1,
            mode: "fork".into(),
            path_signature: 0,
            clause_id: "zCSRReg".into(),
            class_id: None,
            truncated: false,
            pre_registers: pre,
            post_registers: post,
            checks,
            isa_state: Default::default(),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: Vec::new(),
            post_memory: Vec::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: String::new(),
            shadow: None,
        }
    };

    // (退出特权级, post_satp, 期望是否 SAT)
    // - Supervisor 写 satp → 拒绝 (UNSAT)
    // - Machine 写非法 MODE=10 (Sv57 不支持) satp → 拒绝 (UNSAT)
    // - Machine 写合法 satp=0 (Bare) → 允许 (SAT)
    for (priv_name, post_satp, expect_sat) in
        [("Supervisor", 0u64, false), ("Machine", 10u64 << 60, false), ("Machine", 0u64, true)]
    {
        let (mut shared, mut path) = user_path();
        let priv_id = shared.symtab.intern("zPrivilege");
        let priv_idx = if priv_name == "Machine" { 2 } else { 1 };
        let cur = Val::Enum(isla_lib::smt::EnumMember {
            enum_id: isla_lib::smt::EnumId::from_name(priv_id),
            member: priv_idx,
        });
        path.pre.insert("cur_privilege".into(), cur.clone());
        path.post.insert("cur_privilege".into(), cur);
        path.pre.insert("satp".into(), Val::Bits(B64::new(0, 64)));
        let suffix = make_suffix(priv_name, post_satp);
        let mut solver = Solver::new(&ctx);
        let _plan = isa
            .bind_replay(
                &[&path],
                ReplayContext { prefix: None, suffix: Some(&suffix) },
                EntryMode::Mret,
                &shared,
                &mut solver,
            )
            .unwrap();
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), expect_sat);
    }
}

#[test]
fn 未分页半字跨界ram末尾与forbidden边界均被拒绝() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut cfg = config();
    // 将 RAM 收窄为 [0x8000_0000, 0x8020_0000)，后接未映射空隙；另在未映射区间中放置 forbidden 区 [0x3900_4000, 0x3900_5000)。
    let ram_end = 0x8020_0000u64;
    let forbidden_pa = 0x3900_4000u64;
    cfg.regions.retain(|r| !(r.base <= 0x3900_2000 && 0x3900_2000 < r.base + r.size));
    for r in &mut cfg.regions {
        if r.base == 0x8000_0000 {
            r.size = ram_end - r.base;
        }
    }
    let mut forbidden_region = cfg.regions[0].clone();
    forbidden_region.base = forbidden_pa;
    forbidden_region.size = 0x1000;
    forbidden_region.attributes.readable = false;
    forbidden_region.attributes.writable = false;
    forbidden_region.attributes.executable = false;
    forbidden_region.attributes.cacheable = false;
    forbidden_region.forbidden = true;
    cfg.regions.insert(0, forbidden_region);

    let ram_boundary = ram_end - 2;
    let forbidden_boundary = forbidden_pa - 2;
    assert!(cfg.region(ram_boundary, 2).is_some_and(|r| r.is_ram() && r.attributes.executable));
    assert!(cfg.region(ram_boundary, 4).is_none());
    assert!(cfg.region(forbidden_boundary, 2).is_none());
    assert!(cfg.region(forbidden_boundary + 2, 2).is_some_and(|r| r.forbidden));

    let ctx = Context::new(Config::for_model());
    let entries = [PmpEntry { cfg: 0, address: 0 }, PmpEntry { cfg: 0, address: 0 }];
    for target in [ram_boundary, forbidden_boundary] {
        let state = State {
            hardware_only: Exp::Bool(false),
            misa_reads: [Exp::Bool(false), Exp::Bool(false)],
            privilege: bits64(3, 2),
            status: word(0),
            satp: word(0),
            menvcfg: word(0),
            pmp: vec![(bits64(0, 8), word(0)), (bits64(0, 8), word(0))],
        };
        let mut solver = Solver::<B64>::new(&ctx);
        state
            .constrain(
                &cfg,
                &mut solver,
                &[],
                Exp::Bool(false),
                &[(word(PC), 4, 0, bits64(3, 2))],
                bits64(3, 2),
                Exp::Bool(true),
                word(target),
            )
            .unwrap();
        assert_eq!(solver.check_sat_for_witness(None).unwrap(), false);
        assert!(validate_fetch(&cfg, &entries, 0, 0, Privilege::Machine, target, 4, &[], FetchStage::Landing).is_err());
    }
}
