use super::*;
use isla_lib::{
    ir::{SharedState, Symtab},
    smt::{checkpoint, Config, Context},
};
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde_json::json;

/// 构造带真实 Sail 风格符号 `$instruction`、`$encoding`、寄存器读写守卫及 `Ite` 读多路器的 `ResidentPath` 测试集：
/// 0: 32-bit `ADD`（双 `%bv5` 源 `rs1`/`rs2` + `%bv5` 目的 `rd`）
/// 1: 16-bit `C_ADDW`（`%bv3` 读改写 `rsd` 映射 `x8..x15` + `%bv3` 源 `rs2` 映射 `x8..x15`）
/// 2: 16-bit `C_JALR`（`%bv5` 源 `rs1 != 0` + 隐式写 `x1`）
/// 3: 32-bit `LOAD` 退休路径（`%bv12` 立即数 + `%bv5` `rs1` + `%bv5` `rd`）
/// 4: 32-bit `LOAD` 同步异常路径（早陷入无寄存器写回，验证从同子句退休路径继承语法 `dst` `rd`）
fn build_fixture_paths() -> (SharedState<'static, B64>, Vec<ResidentPath<B64>>) {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let intern = |symtab: &mut Symtab<'static>, raw: &str| {
        let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
        symtab.intern(encoded)
    };
    let ctor_add = intern(&mut symtab, "RTYPE");
    let ctor_c_addw = intern(&mut symtab, "C_ADDW");
    let ctor_c_jalr = intern(&mut symtab, "C_JALR");
    let ctor_load = intern(&mut symtab, "LOAD");
    let ctor_retire = intern(&mut symtab, "Retire_Success");
    let ctor_mem_exc = intern(&mut symtab, "Memory_Exception");
    let f_rs1 = intern(&mut symtab, "rs1");
    let f_rs2 = intern(&mut symtab, "rs2");
    let f_rd = intern(&mut symtab, "rd");
    let f_rsd = intern(&mut symtab, "rsd");
    let f_imm = intern(&mut symtab, "imm");
    let shared = SharedState::<B64>::empty(symtab);

    let mk_gpr_pre = |solver: &mut Solver<B64>| -> BTreeMap<String, (Sym, Val<B64>)> {
        (1..32u8)
            .map(|i| {
                let s = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
                (format!("x{i}"), (s, Val::Symbolic(s)))
            })
            .collect()
    };
    let mk_rx_mux = |solver: &mut Solver<B64>, idx_exp: Exp<Sym>, gprs: &BTreeMap<String, (Sym, Val<B64>)>| -> Sym {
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

    let ctx = Context::new(Config::new());
    let mut paths = Vec::new();

    // 0: RTYPE ADD (opcode 0x33): [7'b0, rs2(5), rs1(5), 3'b0, rd(5), 7'b0110011]
    {
        let mut solver = Solver::<B64>::new(&ctx);
        let gprs = mk_gpr_pre(&mut solver);
        let rs1 = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
        let rs2 = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
        let rd = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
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
        let v1 = mk_rx_mux(&mut solver, Exp::Var(rs1), &gprs);
        let v2 = mk_rx_mux(&mut solver, Exp::Var(rs2), &gprs);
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
            ctor_add,
            Box::new(Val::Struct(
                [(f_rs1, Val::Symbolic(rs1)), (f_rs2, Val::Symbolic(rs2)), (f_rd, Val::Symbolic(rd))]
                    .into_iter()
                    .collect(),
            )),
        );
        pre.insert("$instruction".into(), inst);
        pre.insert("$encoding".into(), Val::Symbolic(enc));
        paths.push(ResidentPath {
            coverage: Default::default(),
            clause_id: "zRTYPE".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: guards,
            },
            records: Vec::new().into(),
            signature: 101,
            pure_definitions: Vec::new(),
        });
    }

    // 1: C_ADDW (%bv3 rsd, %bv3 rs2): [6'b100111, rsd(3), 2'b01, rs2(3), 2'b01]
    {
        let mut solver = Solver::<B64>::new(&ctx);
        let gprs = mk_gpr_pre(&mut solver);
        let rsd = solver.declare_const(Ty::BitVec(3), SourceLoc::unknown());
        let rs2 = solver.declare_const(Ty::BitVec(3), SourceLoc::unknown());
        let enc = solver.declare_const(Ty::BitVec(16), SourceLoc::unknown());
        let expected_enc = Exp::Concat(
            Box::new(Exp::Bits64(B64::new(0b100111, 6))),
            Box::new(Exp::Concat(
                Box::new(Exp::Var(rsd)),
                Box::new(Exp::Concat(
                    Box::new(Exp::Bits64(B64::new(0b01, 2))),
                    Box::new(Exp::Concat(Box::new(Exp::Var(rs2)), Box::new(Exp::Bits64(B64::new(0b01, 2))))),
                )),
            )),
        );
        solver.assert(Exp::Eq(Box::new(Exp::Var(enc)), Box::new(expected_enc)));
        let rsd5 = Exp::Concat(Box::new(Exp::Bits64(B64::new(0b01, 2))), Box::new(Exp::Var(rsd)));
        let rs25 = Exp::Concat(Box::new(Exp::Bits64(B64::new(0b01, 2))), Box::new(Exp::Var(rs2)));
        let v1 = mk_rx_mux(&mut solver, rsd5.clone(), &gprs);
        let v2 = mk_rx_mux(&mut solver, rs25, &gprs);
        let sum = solver.define_const(Exp::Bvadd(Box::new(Exp::Var(v1)), Box::new(Exp::Var(v2))), SourceLoc::unknown());
        let mut pre = BTreeMap::new();
        let mut post = BTreeMap::new();
        let mut guards = BTreeMap::new();
        for i in 1..32u8 {
            let name = format!("x{i}");
            let (pre_s, pre_v) = gprs[&name].clone();
            pre.insert(name.clone(), pre_v.clone());
            if (8..16).contains(&i) {
                let g_sym = solver.define_const(
                    Exp::Eq(Box::new(rsd5.clone()), Box::new(Exp::Bits64(B64::new(i as u64, 5)))),
                    SourceLoc::unknown(),
                );
                post.insert(name.clone(), Val::Guarded(g_sym, Box::new((Val::Symbolic(sum), Val::Symbolic(pre_s)))));
                guards.insert(name, Exp::Var(g_sym));
            } else {
                post.insert(name.clone(), pre_v);
                guards.insert(name, Exp::Bool(false));
            }
        }
        let inst = Val::Ctor(
            ctor_c_addw,
            Box::new(Val::Struct([(f_rsd, Val::Symbolic(rsd)), (f_rs2, Val::Symbolic(rs2))].into_iter().collect())),
        );
        pre.insert("$instruction".into(), inst);
        pre.insert("$encoding".into(), Val::Symbolic(enc));
        paths.push(ResidentPath {
            coverage: Default::default(),
            clause_id: "zC_ADDW".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: guards,
            },
            records: Vec::new().into(),
            signature: 102,
            pure_definitions: Vec::new(),
        });
    }

    // 2: C_JALR (%bv5 rs1 != 0, 隐式写 x1): [4'b1001, rs1(5), 7'b0000010]
    {
        let mut solver = Solver::<B64>::new(&ctx);
        let gprs = mk_gpr_pre(&mut solver);
        let rs1 = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
        solver.assert(Exp::Neq(Box::new(Exp::Var(rs1)), Box::new(Exp::Bits64(B64::new(0, 5)))));
        let enc = solver.declare_const(Ty::BitVec(16), SourceLoc::unknown());
        let expected_enc = Exp::Concat(
            Box::new(Exp::Bits64(B64::new(0b1001, 4))),
            Box::new(Exp::Concat(Box::new(Exp::Var(rs1)), Box::new(Exp::Bits64(B64::new(0b0000010, 7))))),
        );
        solver.assert(Exp::Eq(Box::new(Exp::Var(enc)), Box::new(expected_enc)));
        let target_pc = mk_rx_mux(&mut solver, Exp::Var(rs1), &gprs);
        let link = solver.define_const(Exp::Bits64(B64::new(0x8000_1002, 64)), SourceLoc::unknown());
        let mut pre = BTreeMap::new();
        let mut post = BTreeMap::new();
        let mut guards = BTreeMap::new();
        for i in 1..32u8 {
            let name = format!("x{i}");
            let (_, pre_v) = gprs[&name].clone();
            pre.insert(name.clone(), pre_v.clone());
            if i == 1 {
                post.insert(name.clone(), Val::Symbolic(link));
                guards.insert(name, Exp::Bool(true));
            } else {
                post.insert(name.clone(), pre_v);
                guards.insert(name, Exp::Bool(false));
            }
        }
        let pre_npc = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        pre.insert("nextPC".into(), Val::Symbolic(pre_npc));
        post.insert("nextPC".into(), Val::Symbolic(target_pc));
        pre.insert("$instruction".into(), Val::Ctor(ctor_c_jalr, Box::new(Val::Symbolic(rs1))));
        pre.insert("$encoding".into(), Val::Symbolic(enc));
        paths.push(ResidentPath {
            coverage: Default::default(),
            clause_id: "zC_JALR".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: guards,
            },
            records: Vec::new().into(),
            signature: 103,
            pure_definitions: Vec::new(),
        });
    }

    // 3 & 4: zLOAD 退休路径 (sig 104) 与 zLOAD 同步异常路径 (sig 105)
    for is_trap in [false, true] {
        let mut solver = Solver::<B64>::new(&ctx);
        let gprs = mk_gpr_pre(&mut solver);
        let imm = solver.declare_const(Ty::BitVec(12), SourceLoc::unknown());
        let rs1 = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
        let rd = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
        let enc = solver.declare_const(Ty::BitVec(32), SourceLoc::unknown());
        let expected_enc = Exp::Concat(
            Box::new(Exp::Var(imm)),
            Box::new(Exp::Concat(
                Box::new(Exp::Var(rs1)),
                Box::new(Exp::Concat(
                    Box::new(Exp::Bits64(B64::new(0b001, 3))),
                    Box::new(Exp::Concat(Box::new(Exp::Var(rd)), Box::new(Exp::Bits64(B64::new(0x03, 7))))),
                )),
            )),
        );
        solver.assert(Exp::Eq(Box::new(Exp::Var(enc)), Box::new(expected_enc)));
        let base = mk_rx_mux(&mut solver, Exp::Var(rs1), &gprs);
        let vaddr = solver.define_const(
            Exp::Bvadd(Box::new(Exp::Var(base)), Box::new(Exp::SignExtend(52, Box::new(Exp::Var(imm))))),
            SourceLoc::unknown(),
        );
        let mem_data = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let mut pre = BTreeMap::new();
        let mut post = BTreeMap::new();
        let mut guards = BTreeMap::new();
        for i in 1..32u8 {
            let name = format!("x{i}");
            let (pre_s, pre_v) = gprs[&name].clone();
            pre.insert(name.clone(), pre_v.clone());
            if !is_trap {
                let g_sym = solver.define_const(
                    Exp::Eq(Box::new(Exp::Var(rd)), Box::new(Exp::Bits64(B64::new(i as u64, 5)))),
                    SourceLoc::unknown(),
                );
                post.insert(
                    name.clone(),
                    Val::Guarded(g_sym, Box::new((Val::Symbolic(mem_data), Val::Symbolic(pre_s)))),
                );
                guards.insert(name, Exp::Var(g_sym));
            } else {
                post.insert(name.clone(), pre_v);
                guards.insert(name, Exp::Bool(false));
            }
        }
        let inst = Val::Ctor(
            ctor_load,
            Box::new(Val::Struct(
                [(f_imm, Val::Symbolic(imm)), (f_rs1, Val::Symbolic(rs1)), (f_rd, Val::Symbolic(rd))]
                    .into_iter()
                    .collect(),
            )),
        );
        pre.insert("$instruction".into(), inst);
        pre.insert("$encoding".into(), Val::Symbolic(enc));
        let result = if is_trap {
            Val::Ctor(ctor_mem_exc, Box::new(Val::Symbolic(vaddr)))
        } else {
            Val::Ctor(ctor_retire, Box::new(Val::Unit))
        };
        paths.push(ResidentPath {
            coverage: Default::default(),
            clause_id: "zLOAD".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result,
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: guards,
            },
            records: Vec::new().into(),
            signature: if is_trap { 105 } else { 104 },
            pure_definitions: Vec::new(),
        });
    }

    (shared, paths)
}

#[test]
fn 语义事实按有效访存和程序计数器变化独立分桶() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, mut paths) = build_fixture_paths();
    let read = Event::ReadMem {
        value: Val::Bits(B64::new(1, 16)),
        read_kind: Val::Unit,
        address: Val::Bits(B64::new(0, 64)),
        bytes: 2,
        tag_value: None,
        opts: Default::default(),
        region: "ram",
    };
    paths[0].path.memory.push(read.clone());
    paths[0].path.memory_guards.insert(0, Exp::Bool(false));
    paths[1].path.register_write_guards.insert("fcsr".into(), Exp::Bool(true));
    paths[3].path.memory.push(read);
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 2, &isa);
    let facts: Vec<_> =
        catalog.signatures.iter().map(|s| (s.has_memory, s.is_control_flow, s.has_system_effects)).collect();
    assert_eq!(
        facts,
        [
            (false, false, false),
            (false, false, true),
            (false, true, false),
            (true, false, false),
            (false, false, false)
        ]
    );
    let key = |has_memory, is_control_flow| SemanticClusterKey {
        primary_dst_bank: Some(RegBank::Gpr),
        has_memory,
        is_control_flow,
    };
    assert_eq!(
        catalog.cluster_index,
        BTreeMap::from([
            (key(false, false), BTreeMap::from([("zRTYPE".into(), vec![0]), ("zC_ADDW".into(), vec![1])])),
            (key(false, true), BTreeMap::from([("zC_JALR".into(), vec![2])])),
            (key(true, false), BTreeMap::from([("zLOAD".into(), vec![3])])),
        ])
    );
    assert_eq!(ShadowCatalog::from_paths(&paths, &shared, 1, &isa).cluster_index, catalog.cluster_index);
}

#[test]
fn 固定种子同簇轮换子句和路径且跨堆混排不虚构依赖() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, mut paths) = build_fixture_paths();
    paths.truncate(2);
    let mut fixed = |name: &str, signature, word, dst: &str| {
        let mut path = paths[0].path.clone();
        path.pre =
            BTreeMap::from([("$instruction".into(), Val::Unit), ("$encoding".into(), Val::Bits(B64::new(word, 32)))]);
        path.post.clear();
        path.register_write_guards = BTreeMap::from([(dst.into(), Exp::Bool(true))]);
        paths.push(ResidentPath {
            coverage: Default::default(),
            clause_id: name.into(),
            signature,
            path,
            checkpoint: paths[0].checkpoint.clone(),
            records: Default::default(),
            pure_definitions: vec![],
        });
    };
    fixed("zRTYPE", 106, 0x0020_81b3, "x3");
    fixed("zFADD", 107, 0x0031_00d3, "f1");
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    let gpr = SemanticClusterKey { primary_dst_bank: Some(RegBank::Gpr), has_memory: false, is_control_flow: false };
    let fpr = SemanticClusterKey { primary_dst_bank: Some(RegBank::Fpr), ..gpr };
    assert_eq!(catalog.cluster_index[&gpr]["zRTYPE"], [0, 2]);
    let mut sample = crate::isarch::fuzz::tests::example_sample();
    sample.pre_registers.insert("misa".into(), json!("0x24"));
    let mut ctx = ManagedContext::new(Config::for_model());

    // 已使用的系统副作用 C.ADDW 不得抢占同簇尚未使用的普通 RTYPE。
    sample.pre_registers.insert("mstatus".into(), json!("0x2000"));
    let io = catalog.extract_main_io(&sample, &isa);
    let mut priority_window = Window::new(WindowStrategy::SameClusterBurst, Some(gpr));
    priority_window.paths.push(1);
    priority_window.clusters.push(gpr);
    priority_window.roles.push("independent");
    let NodeOutcome::Ready(_) = catalog.pick_and_materialize(
        &sample,
        &io,
        &mut priority_window,
        &[],
        None,
        &[],
        true,
        &isa,
        &mut ChaCha8Rng::seed_from_u64(20261220),
        &paths,
        &mut ctx,
    ) else {
        panic!("预期成功生成阴影指令");
    };
    assert_eq!(*priority_window.paths.last().unwrap(), 0);

    for (strategy, status, expected) in [
        (WindowStrategy::SameClusterBurst, "0x2000", [gpr, gpr, gpr]),
        (WindowStrategy::CrossClusterMix, "0x2000", [fpr, gpr, fpr]),
        (WindowStrategy::CrossClusterMix, "0x0", [gpr, gpr, gpr]),
    ] {
        sample.pre_registers.insert("mstatus".into(), json!(status));
        let io = catalog.extract_main_io(&sample, &isa);
        let mut window = Window::new(strategy, Some(gpr));
        let mut rng = ChaCha8Rng::seed_from_u64(20261219);
        for _ in 0..3 {
            let NodeOutcome::Ready(_) = catalog.pick_and_materialize(
                &sample,
                &io,
                &mut window,
                &[],
                None,
                &[],
                false,
                &isa,
                &mut rng,
                &paths,
                &mut ctx,
            ) else {
                panic!("预期成功生成阴影指令");
            };
        }
        assert_eq!(window.clusters, expected);
        if expected == [gpr, gpr, gpr] {
            assert_eq!(window.paths.iter().copied().collect::<BTreeSet<_>>(), BTreeSet::from([0, 1, 2]));
            assert_eq!(
                window.paths[..2].iter().map(|&i| paths[i].clause_id.as_str()).collect::<BTreeSet<_>>(),
                BTreeSet::from(["zRTYPE", "zC_ADDW"])
            );
        }
        assert!(matches!(
            catalog.pick_and_materialize(
                &sample,
                &io,
                &mut window,
                &[Some("x5")],
                Some("f1"),
                &[],
                false,
                &isa,
                &mut rng,
                &paths,
                &mut ctx
            ),
            NodeOutcome::Unsat
        ));
        assert_eq!(window.paths.len(), 3);
    }

    // 即使混排希望切换到 FPR，也只有 GPR 的 ADD 能读取 x5。
    sample.pre_registers.insert("mstatus".into(), json!("0x2000"));
    let io = catalog.extract_main_io(&sample, &isa);
    let mut window = Window::new(WindowStrategy::CrossClusterMix, Some(gpr));
    let mut rng = ChaCha8Rng::seed_from_u64(19);
    let NodeOutcome::Ready((add, dst)) = catalog.pick_and_materialize(
        &sample,
        &io,
        &mut window,
        &[Some("x5")],
        None,
        &[],
        false,
        &isa,
        &mut rng,
        &paths,
        &mut ctx,
    ) else {
        panic!("预期成功生成阴影指令");
    };
    let word = u32::from_le_bytes(add.try_into().unwrap());
    assert_eq!((word & 0x7f, (word >> 15) & 31), (0x33, 5));
    assert_eq!(dst, Some(format!("x{}", (word >> 7) & 31)));
    let NodeOutcome::Ready((fp, _)) = catalog.pick_and_materialize(
        &sample,
        &io,
        &mut window,
        &[],
        None,
        &[],
        false,
        &isa,
        &mut rng,
        &paths,
        &mut ctx,
    ) else {
        panic!("预期成功生成阴影指令");
    };
    assert_eq!(fp, 0x0031_00d3u32.to_le_bytes());
    assert_eq!(window.clusters, [gpr, fpr]);
    assert_eq!(window.roles, ["read", "independent"]);

    // 无主指令操作数时，两种策略都只能生成独立节点。
    sample.clause_id = "zRTYPE".into();
    sample.path_signature = 101;
    sample.pre_registers.insert("mstatus".into(), json!("0x2000"));
    let mut strategies = BTreeSet::new();
    let mut cross_cluster_mix_hits = 0;
    for seed in 0..8 {
        let ShadowSynthesizeOutcome::Synthesized(_, spec, _, stats) = catalog.synthesize_or_grow(
            &sample,
            FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
            0,
            ShadowGrowthConfig { initial_max_len: 2, ..Default::default() },
            &isa,
            &mut ChaCha8Rng::seed_from_u64(seed),
            &paths,
            &mut ctx,
        ) else {
            panic!("预期成功生成阴影指令");
        };
        assert_eq!(spec.topology, "independent");
        assert_eq!(stats["roles"], json!(["independent", "independent"]));
        let kinds: Vec<_> = spec.fallthrough.iter().map(|b| if b[0] & 127 == 0x53 { fpr } else { gpr }).collect();
        match stats["strategy"].as_str().unwrap() {
            "SameClusterBurst" => {
                assert_eq!(kinds, [gpr, gpr]);
                assert_eq!((stats["clusters"].as_u64(), stats["banks"].as_u64()), (Some(1), Some(1)));
            }
            "CrossClusterMix" => {
                assert_eq!(kinds, [fpr, gpr]);
                assert_eq!((stats["clusters"].as_u64(), stats["banks"].as_u64()), (Some(2), Some(2)));
            }
            other => panic!("未知窗口策略 {other}"),
        }
        strategies.insert(stats["strategy"].as_str().unwrap().to_owned());
    }
    assert_eq!(strategies, BTreeSet::from(["SameClusterBurst".to_owned(), "CrossClusterMix".to_owned()]));

    // 两条指令的窗口也应能同时容纳独立浮点节点和真实的整数依赖。
    sample.checks.written_registers.insert("x5".into());
    for seed in 0..8 {
        let ShadowSynthesizeOutcome::Synthesized(_, spec, _, stats) = catalog.synthesize_or_grow(
            &sample,
            FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
            0,
            ShadowGrowthConfig { initial_max_len: 2, ..Default::default() },
            &isa,
            &mut ChaCha8Rng::seed_from_u64(seed),
            &paths,
            &mut ctx,
        ) else {
            panic!("预期成功生成阴影指令");
        };
        if stats["strategy"] == "CrossClusterMix" {
            cross_cluster_mix_hits += 1;
            assert_eq!(stats["banks"], 2);
            assert_eq!(stats["roles"][0], "independent");
            assert_eq!(spec.fallthrough[0], 0x0031_00d3u32.to_le_bytes());
            assert_eq!(spec.fallthrough[1][0] & 0x7f, 0x33);
        }
    }
    assert_eq!(cross_cluster_mix_hits, 5);
}

#[test]
fn native_operand_analysis_covers_bv5_compressed_bv3_implicit_x1_and_trap_dst_inheritance() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, paths) = build_fixture_paths();
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 2, &isa);

    // 0: zRTYPE
    let rtype = catalog.signature_for("zRTYPE", 101).unwrap();
    assert_eq!(rtype.dsts.len(), 1);
    assert_eq!(rtype.dsts[0].domain.len(), 32);
    assert_eq!(rtype.dsts[0].domain["x0"], "00000");
    assert_eq!(rtype.dsts[0].domain["x31"], "11111");
    assert_eq!(rtype.srcs.len(), 2);
    assert!(rtype.implicit_dsts.is_empty());

    // 1: zC_ADDW (%bv3 RMW rsd + %bv3 rs2)
    let c_addw = catalog.signature_for("zC_ADDW", 102).unwrap();
    assert_eq!(c_addw.dsts.len(), 1);
    assert_eq!(c_addw.dsts[0].domain.len(), 8);
    assert_eq!(c_addw.dsts[0].domain["x8"], "000");
    assert_eq!(c_addw.dsts[0].domain["x15"], "111");
    assert_eq!(c_addw.srcs.len(), 2, "C_ADDW 的 rsd 必须同时识别为源与目的槽位");
    assert_eq!(c_addw.srcs[0].domain["x8"], "000");
    assert_eq!(c_addw.srcs[1].domain["x15"], "111");

    // 2: zC_JALR (rs1 != 0 + 隐式写 x1)
    let c_jalr = catalog.signature_for("zC_JALR", 103).unwrap();
    assert!(c_jalr.dsts.is_empty());
    assert_eq!(c_jalr.implicit_dsts, BTreeSet::from(["x1".to_owned()]));
    assert_eq!(c_jalr.srcs.len(), 1);
    assert!(!c_jalr.srcs[0].domain.contains_key("x0"), "C_JALR 路径约束排除了 rs1 = x0");
    assert_eq!(c_jalr.srcs[0].domain.len(), 31);
    assert_eq!(c_jalr.srcs[0].domain["x1"], "00001");

    // 4: zLOAD SyncTrap 路径从同子句退休路径继承语法 dst `rd`
    let load_trap = catalog.signature_for("zLOAD", 105).unwrap();
    assert!(!load_trap.can_retire);
    assert_eq!(load_trap.srcs.len(), 1);
    assert_eq!(load_trap.dsts.len(), 1);
    assert_eq!(load_trap.dsts[0].domain["x31"], "11111");
}

#[test]
fn 压缩目的槽位没有写回时不得假定零编码代表零寄存器() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, mut paths) = build_fixture_paths();
    let path = &mut paths[1].path;
    path.register_write_guards.insert("x8".into(), Exp::Bool(false));
    path.post.insert("x8".into(), path.pre["x8"].clone());
    let sig = analyze_single_path(1, &paths[1], &shared, &isa);
    assert_eq!(sig.dsts[0].domain["x9"], "001");
    assert!(!sig.dsts[0].reverse_domain.contains_key("000"));
}

#[test]
fn 阴影编码求解失败后允许重试() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, paths) = build_fixture_paths();
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    let encode = |managed: &mut ManagedContext| {
        catalog.materialize_node(
            0,
            &[Some("x1"), Some("x2")],
            Some("x3"),
            &[],
            0,
            &isa,
            &mut ChaCha8Rng::seed_from_u64(42),
            &paths,
            managed,
        )
    };
    let mut config = Config::for_model();
    config.solver_options.no_smt = true;
    assert!(matches!(encode(&mut ManagedContext::new(config)), NodeOutcome::Unknown | NodeOutcome::SolverError(_)));
    assert_eq!(catalog.encoding_cache.lock().unwrap().len(), 0);
    let NodeOutcome::Ready(result) = encode(&mut ManagedContext::new(Config::for_model())) else {
        panic!("预期重试后编码成功");
    };
    assert_eq!(result.1.as_deref(), Some("x3"));
    assert_eq!(catalog.encoding_cache.lock().unwrap().len(), 1);
}

#[cfg(feature = "fuzz-ablation")]
#[test]
fn 原生与随机阴影保留窗口统计且未决求解不报耗尽() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, paths) = build_fixture_paths();
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    let mut parent = crate::isarch::fuzz::tests::example_sample();
    parent.checks.written_registers.insert("x5".into());
    let slots = FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: false };
    let config = ShadowGrowthConfig { initial_max_len: 2, ..Default::default() };
    let synthesize = |random, ctx: &mut ManagedContext| {
        let mut rng = ChaCha8Rng::seed_from_u64(19);
        if random {
            catalog.synthesize_random(&parent, slots, 0, config, &isa, &mut rng, &paths, ctx)
        } else {
            catalog.synthesize_or_grow(&parent, slots, 0, config, &isa, &mut rng, &paths, ctx)
        }
    };
    let mut no_smt = Config::for_model();
    no_smt.solver_options.no_smt = true;
    let mut ctx = ManagedContext::new(no_smt);
    for random in [false, true] {
        assert!(matches!(
            synthesize(random, &mut ctx),
            ShadowSynthesizeOutcome::Unknown | ShadowSynthesizeOutcome::SolverError(_)
        ));
    }
    assert!(catalog.encoding_cache.lock().unwrap().is_empty());
    let mut ctx = ManagedContext::new(Config::for_model());
    for random in [false, true] {
        let ShadowSynthesizeOutcome::Synthesized(_, spec, false, stats) = synthesize(random, &mut ctx) else {
            panic!("恢复求解后应合成完整窗口");
        };
        assert_eq!(spec.fallthrough.len(), 2);
        assert_eq!(stats["full_window_nodes"], 2);
        assert_eq!(stats["added_nodes"], 2);
        if random {
            assert_eq!(spec.topology, "random_shadow");
            assert_eq!(stats["roles"], json!(["independent", "independent"]));
        }
    }
}

#[test]
fn synthesize_materializes_valid_sail_encodings_across_all_four_topologies() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, paths) = build_fixture_paths();
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 2, &isa);
    let mut cfg = Config::for_model();
    cfg.solver_options.memory.cache_jobs = 0;
    let mut ctx = ManagedContext::new(cfg);

    // 构造一个陷入的 zLOAD 父样本（语法目的寄存器 rd = x31，源寄存器 rs1 = x9）
    let mut parent = crate::isarch::fuzz::tests::example_sample();
    parent.clause_id = "zLOAD".into();
    parent.path_signature = 105;
    parent.pre_registers.insert(
        "$instruction".into(),
        json!({"ctor": "LOAD", "value": {"struct": {
            "imm": {"bits": "000000000100"},
            "rs1": {"bits": "01001"},
            "rd": {"bits": "11111"}
        }}}),
    );
    parent.checks.preserved_registers = BTreeSet::from(["x10".into(), "x12".into()]);

    let mut seen_topologies = BTreeSet::new();
    let mut rng = ChaCha8Rng::seed_from_u64(20261215);
    for _ in 0..32 {
        let spec = catalog
            .synthesize(
                &parent,
                FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
                &isa,
                &mut rng,
                &paths,
                &mut ctx,
            )
            .expect("必须成功合成阴影序列");
        assert!((2..=6).contains(&spec.fallthrough.len()));
        assert!(spec.untaken_target.is_empty());
        for insn in &spec.fallthrough {
            match insn.len() {
                2 => {
                    let word = u16::from_le_bytes([insn[0], insn[1]]);
                    assert!(word != 0 && (word & 3) != 3);
                }
                4 => {
                    let word = u32::from_le_bytes([insn[0], insn[1], insn[2], insn[3]]);
                    assert!((word & 3) == 3 && (word & 31) != 31);
                }
                other => panic!("非法机器码字节数：{other}"),
            }
        }
        seen_topologies.insert(spec.topology);
    }
    assert_eq!(
        seen_topologies,
        BTreeSet::from([
            "linear_raw".to_owned(),
            "diamond_raw".to_owned(),
            "preserved_waw".to_owned(),
            "war_and_control".to_owned(),
        ])
    );

    // 验证经 path_cache TracePlan/TraceReader 往返后的检查点，以及无操作数 zECALL（preserved 含 f0/vr0 且 FS=VS=00）父样本均可正常物化 GPR 阴影。
    use isla_lib::executor::path_cache::{TracePlan, TraceReader};
    let mut plan = TracePlan::default();
    let captured: Vec<_> = paths.iter().map(|p| plan.capture(&p.checkpoint)).collect();
    let linked: Vec<_> = plan.segments().collect();
    let reader = TraceReader::from_linked(&linked);
    let restored_paths: Vec<ResidentPath<B64>> = paths
        .into_iter()
        .zip(captured)
        .map(|(mut p, cp)| {
            p.checkpoint = reader.restore(&cp);
            p
        })
        .collect();
    let restored_catalog = ShadowCatalog::from_paths(&restored_paths, &shared, 2, &isa);
    let mut ecall_parent = crate::isarch::fuzz::tests::example_sample();
    ecall_parent.clause_id = "zECALL".into();
    ecall_parent.path_signature = 999;
    ecall_parent.pre_registers.insert("$instruction".into(), json!({"ctor": "ECALL", "value": {"unit": true}}));
    ecall_parent
        .pre_registers
        .insert("mstatus".into(), json!({"struct": {"bits": {"bits": "00000000000000000000000000000000"}}}));
    ecall_parent.checks.preserved_registers = BTreeSet::from(["f0".into(), "vr0".into(), "x10".into(), "x12".into()]);
    for _ in 0..8 {
        let spec = restored_catalog
            .synthesize(
                &ecall_parent,
                FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
                &isa,
                &mut rng,
                &restored_paths,
                &mut ctx,
            )
            .expect("无操作数 ECALL 父样本在 FS=VS=00 下必须避开 f0/vr0 并成功物化 GPR 阴影");
        assert!((2..=6).contains(&spec.fallthrough.len()));
    }
}

#[test]
fn early_trap_x0_dst_rematerializes_and_shadow_auto_grows() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, paths) = build_fixture_paths();
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 2, &isa);
    let mut cfg = Config::for_model();
    cfg.solver_options.memory.cache_jobs = 0;
    let mut ctx = ManagedContext::new(cfg);

    // 早陷入 zLOAD（rd = x0），应被原生重求解为非 x0 目的寄存器且保持 imm/rs1 不变。
    let mut trap_x0 = crate::isarch::fuzz::tests::example_sample();
    trap_x0.clause_id = "zLOAD".into();
    trap_x0.path_signature = 105;
    trap_x0.pre_registers.insert(
        "$instruction".into(),
        json!({"ctor": "LOAD", "value": {"struct": {
            "imm": {"bits": "000000000100"},
            "rs1": {"bits": "01001"},
            "rd": {"bits": "00000"}
        }}}),
    );
    trap_x0.pre_registers.insert("$encoding".into(), json!({"bits": "00000000010001001010000000000011"}));
    let mut rng = ChaCha8Rng::seed_from_u64(20261216);
    let grow_cfg = ShadowGrowthConfig {
        initial_max_len: 6,
        max_len: 14,
        initial_max_prefix: 4,
        max_prefix: 10,
        allow_incremental_grow: true,
        ..Default::default()
    };
    let ShadowSynthesizeOutcome::Synthesized(mut evolved, mut spec, rematerialized, _) = catalog.synthesize_or_grow(
        &trap_x0,
        FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
        0,
        grow_cfg,
        &isa,
        &mut rng,
        &paths,
        &mut ctx,
    ) else {
        panic!("早陷入 rd=x0 父样本必须合成阴影");
    };
    assert!(rematerialized, "早陷入 rd=x0 父样本应标记已重求解主指令");
    let new_rd = evolved.pre_registers["$instruction"]["value"]["struct"]["rd"]["bits"].as_str().unwrap();
    assert_ne!(new_rd, "00000", "早陷入父本的 rd 必须重求解为非 x0 寄存器");
    assert_eq!(evolved.pre_registers["$instruction"]["value"]["struct"]["rs1"]["bits"].as_str(), Some("01001"));
    assert_eq!(evolved.pre_registers["$instruction"]["value"]["struct"]["imm"]["bits"].as_str(), Some("000000000100"));
    let new_enc = evolved.pre_registers["$encoding"]["bits"].as_str().unwrap();
    assert_eq!(&new_enc[20..25], new_rd, "$encoding 的 rd 位域必须与重求解后的 $instruction.rd 一致");

    // 连续多轮反馈驱动生长：阴影长度必须自动突破 6 条上限并受 max_len 约束。
    let mut max_seen_len = spec.fallthrough.len();
    let mut saw_unverified_incremental = false;
    for round in 1..=10 {
        evolved.shadow = Some(spec.clone());
        let ShadowSynthesizeOutcome::Synthesized(next_sample, next_spec, _, stats) = catalog.synthesize_or_grow(
            &evolved,
            FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
            round,
            grow_cfg,
            &isa,
            &mut rng,
            &paths,
            &mut ctx,
        ) else {
            panic!("反馈驱动阴影自动生长必须成功");
        };
        assert!(next_spec.fallthrough.len() <= grow_cfg.max_len);
        if next_spec.topology == "unverified_incremental" {
            saw_unverified_incremental = true;
            assert_eq!(stats["inherited_nodes"], evolved.shadow.as_ref().unwrap().fallthrough.len());
            assert_eq!(stats["full_window_nodes"], next_spec.fallthrough.len());
            assert_eq!(
                stats["added_nodes"].as_u64().unwrap() + stats["inherited_nodes"].as_u64().unwrap(),
                stats["full_window_nodes"].as_u64().unwrap()
            );
        }
        max_seen_len = max_seen_len.max(next_spec.fallthrough.len());
        evolved = next_sample;
        spec = next_spec;
    }
    assert!(saw_unverified_incremental, "固定种子必须覆盖增量拼接后的未验证拓扑标签");
    assert!(max_seen_len > 6, "自动生长后的阴影长度应突破初始 6 条上限，实际最大={max_seen_len}");
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn 活前导独立严格退休与完整路径反例() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, mut paths) = build_fixture_paths();
    let success = paths[0].path.result.clone();
    let exception = paths[4].path.result.clone();
    let decode = |n| zencode::decode(shared.symtab.to_str(n));
    let guard = Sym::from_u32(1);
    let Val::Ctor(ok, _) = success.clone() else { unreachable!() };
    let Val::Ctor(err, _) = exception.clone() else { unreachable!() };
    let choices =
        |names: Vec<Name>| Val::<B64>::SymbolicCtor(guard, names.into_iter().map(|n| (n, Val::Unit)).collect());
    assert!(val_must_retire(&choices(vec![ok]), &decode, &isa));
    assert!(!val_must_retire(&choices(vec![ok, err]), &decode, &isa));
    assert!(!val_must_retire(&choices(vec![]), &decode, &isa));
    let mixed = Val::Guarded(guard, Box::new((success.clone(), exception)));
    assert!(val_can_retire(&mixed, &decode, &isa));
    assert!(val_must_retire(&success, &decode, &isa));
    for val in [mixed, Val::Poison, Val::Symbolic(guard), Val::Unit, Val::Bool(true)] {
        assert!(!val_must_retire(&val, &decode, &isa));
    }
    paths.truncate(1);
    for (name, addr) in [("PC", 0x80001000), ("nextPC", 0x80001004)] {
        paths[0].path.pre.insert(name.into(), Val::Bits(B64::new(addr, 64)));
        paths[0].path.post.insert(name.into(), Val::Bits(B64::new(addr, 64)));
    }
    paths[0].coverage = crate::isarch::resident::ClauseCoverage::complete(1);
    let mut sample = crate::isarch::fuzz::tests::example_sample();
    for i in 1..32 {
        sample.checks.preserved_registers.insert(format!("x{i}"));
        sample.pre_registers.insert(format!("x{i}"), json!({"bits":"0".repeat(64)}));
    }
    sample.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}",0x33)}));
    sample.pre_registers.insert("PC".into(), json!({"bits":format!("{:064b}",0x80001000u64)}));
    sample.pre_registers.insert("nextPC".into(), json!({"bits":format!("{:064b}",0x80001004u64)}));
    let checks = sample.checks.clone();
    let mut ctx = ManagedContext::new(Config::for_model());
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    assert_eq!(catalog.live_candidates, vec![0]);
    let profile = live::LivePrefixProfile::new(&paths[0], &shared, &isa);
    let mut sig = catalog.signatures[0].clone();
    for width in [None, Some(16), Some(24), Some(32), Some(64)] {
        sig.encoding_bits = width;
        assert_eq!(profile.candidate(&sig, &isa), width == Some(32));
    }
    let mut rng = rand::rngs::mock::StepRng::new(1, 0);
    let mut no_smt = Config::for_model();
    no_smt.solver_options.no_smt = true;
    assert!(matches!(
        catalog.synthesize_live_prefix(
            &sample,
            1,
            ShadowGrowthConfig::default(),
            &isa,
            &mut rng,
            &paths,
            &mut ManagedContext::new(no_smt)
        ),
        ShadowSynthesizeOutcome::Unknown | ShadowSynthesizeOutcome::SolverError(_)
    ));
    assert!(catalog.encoding_cache.lock().unwrap().is_empty());
    for expected in [2, 4, 6] {
        let ShadowSynthesizeOutcome::Synthesized(child, spec, false, _) =
            catalog.synthesize_live_prefix(&sample, 1, ShadowGrowthConfig::default(), &isa, &mut rng, &paths, &mut ctx)
        else {
            panic!("应生成活前导");
        };
        assert_eq!(child.checks, checks);
        assert_eq!(spec.live_prefix.len(), expected);
        assert!(!spec.live_prefix_is_certified());
        for bytes in &spec.live_prefix {
            assert_eq!(u32::from_le_bytes(bytes.as_slice().try_into().unwrap()) & 0xfff, 0x33);
        }
        sample.shadow = Some(spec);
        assert!(prove_live_prefix(&sample, &paths, &shared, &isa));
        let spec = sample.shadow.as_mut().unwrap();
        spec.main_certified = true;
        spec.live_prefix_certified = true;
        spec.actual_certified = true;
        spec.installed = true;
        assert!(matches!(
            catalog.synthesize_live_prefix(&sample, 0, ShadowGrowthConfig::default(), &isa, &mut rng, &paths, &mut ctx),
            ShadowSynthesizeOutcome::NoCandidate
        ));
    }
    let bytes = serde_json::to_vec(&sample).unwrap();
    let restored: Sample = serde_json::from_slice(&bytes).unwrap();
    assert!(!restored.shadow.as_ref().unwrap().live_prefix_is_certified());
    assert!(prove_live_prefix(&restored, &paths, &shared, &isa));
    {
        // 验证静态 `$encoding` 位掩码预过滤：追加 10 条固定编码不兼容的路径，with_solver 调用次数仍严格等于活前导长度 * 1。
        let mut mixed_paths = paths.clone();
        for idx in 1u64..=10 {
            let mut decoy = paths[0].clone();
            decoy.clause_id = format!("zDECOY_{idx}");
            decoy.signature = 1000 + idx;
            decoy.path.pre.insert("$encoding".into(), Val::Bits(B64::new(0x0000_0073 | ((idx as u64) << 20), 32)));
            mixed_paths.push(decoy);
        }
        live::LIVE_SOLVER_CHECKS.with(|c| c.set(0));
        assert!(prove_live_prefix(&restored, &mixed_paths, &shared, &isa));
        let checks = live::LIVE_SOLVER_CHECKS.with(|c| c.get());
        assert_eq!(checks, restored.shadow.as_ref().unwrap().live_prefix.len());
    }
    use crate::isarch::fuzz::classifier::{classify_input, Classification};
    let facts = crate::isarch::path_cache::analyze(&paths, &mut Default::default());
    let target = crate::isarch::target::RV64::default();
    let classify = |paths: &[ResidentPath<B64>], mode| {
        classify_input(
            &restored,
            mode,
            paths,
            &mut ManagedContext::new(Config::for_model()),
            &facts,
            &shared,
            &target,
            None,
        )
        .unwrap()
    };
    for mode in [Classification::Fast, Classification::Certified, Classification::ExternalCorpus] {
        let row = classify(&paths, mode).unwrap();
        let proof = &row["sample"]["shadow"];
        assert_eq!(proof["main_certified"], true);
        assert_eq!(proof["live_prefix_certified"], true);
        assert_eq!(proof["actual_certified"], true);
        assert_eq!(proof.get("installed"), None);
    }
    let mut partial = paths.clone();
    partial[0].coverage.complete = false;
    assert!(classify(&partial, Classification::Fast).is_none());
    for (filtered, source_matches) in [(true, true), (false, false)] {
        let mut invalid = paths.clone();
        invalid[0].coverage.filtered = filtered;
        invalid[0].coverage.source_matches = source_matches;
        assert!(!prove_live_prefix(&sample, &invalid, &shared, &isa));
    }
    let mut impossible = paths.clone();
    let Val::Symbolic(reg) = paths[0].path.pre["x1"] else { unreachable!() };
    impossible[0].checkpoint = paths[0]
        .checkpoint
        .with_assertion(Exp::Eq(Box::new(Exp::Var(reg)), Box::new(Exp::Bits64(B64::new(1, 64)))), SourceLoc::unknown());
    assert!(!prove_live_prefix(&sample, &impossible, &shared, &isa));
    for name in ["fflags", "vstart", "reservation_valid", "unknown"] {
        paths[0].path.register_write_guards.insert(name.into(), Exp::Bool(true));
        assert!(!prove_live_prefix(&sample, &paths, &shared, &isa));
        paths[0].path.register_write_guards.remove(name);
    }
    let mut changed = paths.clone();
    changed[0].path.post.insert("x1".into(), Val::Bits(B64::new(1, 64)));
    assert!(!prove_live_prefix(&sample, &changed, &shared, &isa));
    changed = paths.clone();
    changed[0].path.memory_guards.insert(0, Exp::Bool(false));
    assert!(!prove_live_prefix(&sample, &changed, &shared, &isa));
    let context = Context::new(Config::new());
    let mut shared = shared;
    let pc_name = shared.symtab.intern("zPC");
    for event in [
        Event::ReadReg(pc_name, vec![], Val::Bits(B64::new(0x80001000, 64))),
        Event::Branch { address: Val::Bits(B64::new(0x80001004, 64)) },
        Event::WriteReg(pc_name, vec![], Val::Bits(B64::new(0x80001000, 64))),
    ] {
        let mut side_effect = paths.clone();
        let mut solver = Solver::from_checkpoint(&context, side_effect[0].checkpoint.clone());
        solver.add_event(event);
        side_effect[0].checkpoint = checkpoint(&mut solver);
        assert!(!prove_live_prefix(&sample, &side_effect, &shared, &isa));
    }
    let mut untraced = shared.untraced_registers.clone();
    untraced.insert(ok);
    shared.untraced_registers = untraced;
    assert!(!prove_live_prefix(&sample, &paths, &shared, &isa));
    shared.untraced_registers.clear();
    paths[0].coverage = Default::default();
    assert!(!prove_live_prefix(&sample, &paths, &shared, &isa));
    paths[0].coverage = crate::isarch::resident::ClauseCoverage::complete(2);
    assert!(!prove_live_prefix(&sample, &paths, &shared, &isa));
    let mut bad = paths[0].clone();
    bad.signature += 1;
    bad.path.terminal = Terminal::SailException { throw_location: String::new() };
    paths.push(bad);
    let mut missing = paths.clone();
    missing[1].coverage.filtered = true;
    missing[1].checkpoint = missing[1].checkpoint.with_assertion(Exp::Bool(false), SourceLoc::unknown());
    assert!(!prove_live_prefix(&sample, &missing, &shared, &isa));
    assert_eq!(ShadowCatalog::from_paths(&missing, &shared, 1, &isa).live_candidates, Vec::<usize>::new());
    assert!(!prove_live_prefix(&sample, &paths, &shared, &isa));
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn 活前导跨子句生成与安装后逐轮重认证() {
    use crate::isarch::{
        fuzz::{
            classifier::{record_live_proof, with_campaign_classifier, Classification},
            platform::PlatformConfig,
        },
        isa::{riscv::Riscv64Isa, SampleCodec},
    };
    let cfg = PlatformConfig::load(
        &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_rocket.toml"),
        None,
    )
    .unwrap()
    .unwrap();
    let isa = Riscv64Isa::with_replay(Riscv64Isa::replay_config(&cfg.architecture, &cfg.harness).unwrap());
    let (mut shared, mut paths) = build_fixture_paths();
    paths.truncate(1);
    let machine = shared.symtab.intern("zMachine");
    let privilege = shared.symtab.intern("zPrivilege");
    shared.type_info.enums.insert(privilege, vec![machine]);
    shared.type_info.enum_members.insert(machine, (0, 1, privilege));
    let path = &mut paths[0];
    path.coverage = crate::isarch::resident::ClauseCoverage::complete(1);
    for (name, value) in [
        ("PC", Val::Bits(B64::new(0x80001000, 64))),
        ("nextPC", Val::Bits(B64::new(0x80001004, 64))),
        ("mstatus", Val::Bits(B64::new(0xa00000000, 64))),
        ("cur_privilege", Val::Enum(isla_lib::smt::EnumMember::from_name(machine, &shared))),
    ] {
        path.path.pre.insert(name.into(), value.clone());
        path.path.post.insert(name.into(), value);
        path.path.register_write_guards.insert(name.into(), Exp::Bool(false));
    }
    let mut sample = crate::isarch::fuzz::tests::example_sample();
    sample.pre_memory.clear();
    sample.clause_id = path.clause_id.clone();
    sample.path_signature = path.signature;
    for (name, value) in [("PC", 0x80001000u64), ("nextPC", 0x80001004)] {
        sample.pre_registers.insert(name.into(), json!({"bits":format!("{value:064b}")}));
    }
    sample.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}",0x33)}));
    for i in 1..32 {
        sample.pre_registers.insert(format!("x{i}"), json!({"bits":"0".repeat(64)}));
    }
    let mut other = path.clone();
    other.clause_id = "zSECOND".into();
    paths.push(other);
    let target = crate::isarch::target::RV64::default();
    let facts = crate::isarch::path_cache::analyze(&paths, &mut Default::default());
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    assert_eq!(catalog.live_candidates, vec![0, 1]);
    let mut ctx = ManagedContext::new(Config::for_model());
    let mut rng = rand::rngs::mock::StepRng::new(1, 0);
    with_campaign_classifier(&paths, &facts, &shared, &target, Some(&isa), |classify| {
        for (size, credit) in [(2, 0), (4, 1), (6, 1)] {
            let ShadowSynthesizeOutcome::Synthesized(mut candidate, spec, false, stats) = catalog
                .synthesize_live_prefix(
                    &sample,
                    credit,
                    ShadowGrowthConfig::default(),
                    &isa,
                    &mut rng,
                    &paths,
                    &mut ctx,
                )
            else {
                panic!("应生成活前导");
            };
            assert_eq!(
                stats["paths"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|row| row["clause_id"].as_str().unwrap())
                    .collect::<BTreeSet<_>>(),
                BTreeSet::from(["zRTYPE", "zSECOND"])
            );
            candidate.shadow = Some(spec);
            let row = classify(&candidate, Classification::Fast).unwrap().unwrap();
            assert_eq!(row["sample"]["shadow"]["installed"], true);
            sample = serde_json::from_value(row["sample"].clone()).unwrap();
            assert!(isa.generate_case(&sample).is_err());
            let proof = classify(&sample, Classification::ExternalCorpus).unwrap().unwrap();
            assert_eq!(proof["sample"]["shadow"], row["sample"]["shadow"]);
            record_live_proof(&mut sample, true);
            let case = isa.generate_case(&sample).unwrap();
            assert_eq!(case.prelude.len(), size);
            assert_eq!(case.prelude_bytes().len(), size * 4);
        }
        assert!(matches!(
            catalog.synthesize_live_prefix(&sample, 1, ShadowGrowthConfig::default(), &isa, &mut rng, &paths, &mut ctx),
            ShadowSynthesizeOutcome::NoCandidate
        ));
    });
}

#[test]
fn incremental_grow_returns_unknown_when_no_node_added_under_no_smt() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, paths) = build_fixture_paths();
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    let mut parent = crate::isarch::fuzz::tests::example_sample();
    parent.checks.written_registers.insert("x5".into());
    parent.shadow = Some(ShadowSpec {
        topology: "linear_raw".into(),
        prelude: vec![],
        fallthrough: vec![0x0011_0093u32.to_le_bytes().to_vec()],
        untaken_target: vec![],
        ..Default::default()
    });
    let slots = FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: false };
    let grow_cfg = ShadowGrowthConfig { allow_incremental_grow: true, max_len: 8, ..Default::default() };
    let mut no_smt = Config::for_model();
    no_smt.solver_options.no_smt = true;
    let mut ctx = ManagedContext::new(no_smt);
    let mut saw_unproven_or_err = false;
    for seed in 0..32u64 {
        let mut rng = ChaCha8Rng::seed_from_u64(seed);
        let outcome = catalog.synthesize_or_grow(&parent, slots, 1, grow_cfg, &isa, &mut rng, &paths, &mut ctx);
        assert!(
            !matches!(outcome, ShadowSynthesizeOutcome::Synthesized(..) | ShadowSynthesizeOutcome::NoCandidate),
            "增量生长在 no_smt 未新增节点时绝不能原样返回 Synthesized 或误报 NoCandidate"
        );
        if matches!(outcome, ShadowSynthesizeOutcome::Unknown | ShadowSynthesizeOutcome::SolverError(_)) {
            saw_unproven_or_err = true;
        }
    }
    assert!(saw_unproven_or_err, "应观察到增量生长返回 Unknown 或 SolverError");
}
