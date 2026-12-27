use super::*;
use crate::isarch::fuzz::classifier::Solvers;
use isla_lib::{
    ir::{SharedState, Symtab},
    smt::{checkpoint, Config, Context, ManagedContext},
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
        let ShadowSynthesizeOutcome::Synthesized(_, spec, _, stats) = ctx.with_context(|smt_ctx| {
            catalog.synthesize_or_grow(
                &sample,
                FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
                0,
                ShadowGrowthConfig { initial_max_len: 2, ..Default::default() },
                &isa,
                &mut ChaCha8Rng::seed_from_u64(seed),
                &paths,
                smt_ctx,
                Duration::from_secs(5),
            )
        }) else {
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
        let ShadowSynthesizeOutcome::Synthesized(_, spec, _, stats) = ctx.with_context(|smt_ctx| {
            catalog.synthesize_or_grow(
                &sample,
                FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
                0,
                ShadowGrowthConfig { initial_max_len: 2, ..Default::default() },
                &isa,
                &mut ChaCha8Rng::seed_from_u64(seed),
                &paths,
                smt_ctx,
                Duration::from_secs(5),
            )
        }) else {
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
fn ranked_leading_clauses按同类突发和跨簇混合对称排序() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, mut paths) = build_fixture_paths();
    paths.truncate(1);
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
    fixed("zRTYPE_PEER", 201, 0x0020_81b3, "x3");
    fixed("zFADD_PEER", 202, 0x0031_00d3, "f1");
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);

    let mut parent = crate::isarch::fuzz::tests::example_sample();
    parent.clause_id = "zRTYPE".into();
    parent.path_signature = paths[0].signature;

    let candidates = ["zRTYPE", "zRTYPE_PEER", "zFADD_PEER"];
    let burst = catalog.ranked_leading_clauses(
        &parent,
        &candidates,
        WindowStrategy::SameClusterBurst,
        &isa,
        &mut ChaCha8Rng::seed_from_u64(42),
    );
    assert_eq!(burst, vec!["zRTYPE_PEER", "zRTYPE", "zFADD_PEER"]);

    let mix = catalog.ranked_leading_clauses(
        &parent,
        &candidates,
        WindowStrategy::CrossClusterMix,
        &isa,
        &mut ChaCha8Rng::seed_from_u64(42),
    );
    assert_eq!(mix[0], "zFADD_PEER");
}

#[test]
fn prepend回退_具体态命中时不调用符号倒接() {
    use crate::isarch::fuzz::backward::BackwardChainOutcome;
    let mut metrics = ChainMetrics::default();
    let mut sym_called = false;
    let mut dummy_ctx = ();
    let (outcome, used_symbolic) = super::try_prepend_with_fallback(
        &mut dummy_ctx,
        &mut metrics,
        |_| BackwardChainOutcome::Sat(7u8),
        |_| {
            sym_called = true;
            BackwardChainOutcome::Sat(9u8)
        },
    );
    assert!(matches!(outcome, BackwardChainOutcome::Sat(7)));
    assert!(!used_symbolic);
    assert!(!sym_called);
    assert_eq!(metrics.prepend_concrete_attempts, 1);
    assert_eq!(metrics.prepend_symbolic_attempts, 0);
}

#[test]
fn prepend回退_具体态unsat时回退符号倒接并准确计数() {
    use crate::isarch::fuzz::backward::BackwardChainOutcome;
    let mut metrics = ChainMetrics::default();
    let mut dummy_ctx = ();
    let (outcome, used_symbolic) = super::try_prepend_with_fallback(
        &mut dummy_ctx,
        &mut metrics,
        |_| BackwardChainOutcome::<u8>::ProvenUnsat,
        |_| BackwardChainOutcome::Sat(42u8),
    );
    assert!(matches!(outcome, BackwardChainOutcome::Sat(42)));
    assert!(used_symbolic);
    assert_eq!(metrics.prepend_concrete_attempts, 1);
    assert_eq!(metrics.prepend_symbolic_attempts, 1);
}

#[test]
fn prepend回退_具体态预算耗尽时回退符号倒接并准确计数() {
    use crate::isarch::fuzz::backward::BackwardChainOutcome;
    let mut metrics = ChainMetrics::default();
    let mut dummy_ctx = ();
    let (outcome, used_symbolic) = super::try_prepend_with_fallback(
        &mut dummy_ctx,
        &mut metrics,
        |_| BackwardChainOutcome::<u8>::BudgetExhausted { had_unknown: false },
        |_| BackwardChainOutcome::Sat(77u8),
    );
    assert!(matches!(outcome, BackwardChainOutcome::Sat(77)));
    assert!(used_symbolic);
    assert_eq!(metrics.prepend_concrete_attempts, 1);
    assert_eq!(metrics.prepend_symbolic_attempts, 1);

    let (outcome2, used_symbolic2) = super::try_prepend_with_fallback(
        &mut dummy_ctx,
        &mut metrics,
        |_| BackwardChainOutcome::<u8>::BudgetExhausted { had_unknown: true },
        |_| BackwardChainOutcome::ProvenUnsat,
    );
    assert!(matches!(outcome2, BackwardChainOutcome::ProvenUnsat));
    assert!(used_symbolic2);
    assert_eq!(metrics.prepend_concrete_attempts, 2);
    assert_eq!(metrics.prepend_symbolic_attempts, 2);
}

#[test]
fn prepend回退_具体态unknown或取消时不回退符号倒接() {
    use crate::isarch::fuzz::backward::BackwardChainOutcome;
    use isla_lib::executor::samples::{CertifyFatal, UnknownReason};
    let mut metrics = ChainMetrics::default();
    let mut sym_called = false;
    let mut dummy_ctx = ();
    let (outcome, used_symbolic) = super::try_prepend_with_fallback(
        &mut dummy_ctx,
        &mut metrics,
        |_| BackwardChainOutcome::<u8>::Unknown(UnknownReason::StateConflict),
        |_| {
            sym_called = true;
            BackwardChainOutcome::Sat(1u8)
        },
    );
    assert!(matches!(outcome, BackwardChainOutcome::Unknown(UnknownReason::StateConflict)));
    assert!(!used_symbolic);
    assert!(!sym_called);

    let (outcome2, used_symbolic2) = super::try_prepend_with_fallback(
        &mut dummy_ctx,
        &mut metrics,
        |_| BackwardChainOutcome::<u8>::CancelledOrError(CertifyFatal::Stopped),
        |_| {
            sym_called = true;
            BackwardChainOutcome::Sat(2u8)
        },
    );
    assert!(matches!(outcome2, BackwardChainOutcome::CancelledOrError(CertifyFatal::Stopped)));
    assert!(!used_symbolic2);
    assert!(!sym_called);
    assert_eq!(metrics.prepend_concrete_attempts, 2);
    assert_eq!(metrics.prepend_symbolic_attempts, 0);
}

#[test]
fn chain_metrics_merge正确累加前导具体态和符号态计数() {
    let mut a = ChainMetrics { prepend_concrete_attempts: 3, prepend_symbolic_attempts: 1, ..Default::default() };
    let b = ChainMetrics { prepend_concrete_attempts: 5, prepend_symbolic_attempts: 4, ..Default::default() };
    a.merge(&b);
    assert_eq!(a.prepend_concrete_attempts, 8);
    assert_eq!(a.prepend_symbolic_attempts, 5);
}

#[test]
fn clause_cost_tier正确区分fast_medium_slow三档() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, mut paths) = build_fixture_paths();
    paths.truncate(1);
    let mut catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    let base_sig = catalog.signatures[0].clone();
    let base_prof = catalog.chain_profiles[0].clone();
    let push_tier = |cat: &mut ShadowCatalog<B64>, name: &str, mem: bool, cf: bool, sys: bool, mem_write: bool| {
        let idx = cat.signatures.len();
        let mut sig = base_sig.clone();
        sig.path_index = 0;
        sig.clause_id = name.into();
        sig.can_retire = true;
        sig.has_memory = mem;
        sig.is_control_flow = cf;
        sig.has_system_effects = sys;
        let mut prof = base_prof.clone();
        prof.has_mem_write = mem_write;
        cat.signatures.push(sig);
        cat.chain_profiles.push(prof);
        cat.by_clause.insert(name.into(), vec![idx]);
    };
    push_tier(&mut catalog, "SLOW_STORE", true, false, false, true);
    push_tier(&mut catalog, "MEDIUM_CF", false, true, false, false);
    push_tier(&mut catalog, "FAST_ALU", false, false, false, false);

    assert_eq!(catalog.clause_cost_tier("FAST_ALU"), 0);
    assert_eq!(catalog.clause_cost_tier("MEDIUM_CF"), 1);
    assert_eq!(catalog.clause_cost_tier("SLOW_STORE"), 2);
    assert_eq!(catalog.clause_cost_tier("UNKNOWN_CLAUSE"), 2);
}

#[test]
fn prepend超时降级判断_按线程cpu时间而非墙钟决定是否切到fast_medium() {
    use crate::isarch::fuzz::backward::BackwardChainOutcome;
    use isla_lib::executor::samples::{CertifyFatal, UnknownReason};
    let budget = Some(Duration::from_millis(500));

    // Sat / ProvenUnsat / CancelledOrError 均不降级
    assert!(!super::should_downgrade_prepend_to_fast(
        &BackwardChainOutcome::Sat(1u8),
        Duration::from_millis(500),
        budget
    ));
    assert!(!super::should_downgrade_prepend_to_fast(
        &BackwardChainOutcome::<u8>::ProvenUnsat,
        Duration::from_millis(500),
        budget
    ));
    assert!(!super::should_downgrade_prepend_to_fast(
        &BackwardChainOutcome::<u8>::CancelledOrError(CertifyFatal::Stopped),
        Duration::from_millis(500),
        budget,
    ));

    // Unknown 但线程 CPU 时间未达预算（如未被调度到）时，不误降级
    assert!(!super::should_downgrade_prepend_to_fast(
        &BackwardChainOutcome::<u8>::Unknown(UnknownReason::StateConflict),
        Duration::from_millis(120),
        budget,
    ));

    // Unknown 且线程 CPU 时间达到或超过预算时，降级到 Fast/Medium
    assert!(super::should_downgrade_prepend_to_fast(
        &BackwardChainOutcome::<u8>::Unknown(UnknownReason::StateConflict),
        Duration::from_millis(500),
        budget,
    ));

    // 配置禁用降级（None）时，Unknown 与 BudgetExhausted 均不降级
    assert!(!super::should_downgrade_prepend_to_fast(
        &BackwardChainOutcome::<u8>::Unknown(UnknownReason::StateConflict),
        Duration::from_secs(10),
        None,
    ));
    assert!(!super::should_downgrade_prepend_to_fast(
        &BackwardChainOutcome::<u8>::BudgetExhausted { had_unknown: true },
        Duration::from_secs(10),
        None,
    ));

    // 启用降级时，显式 BudgetExhausted 立即降级
    assert!(super::should_downgrade_prepend_to_fast(
        &BackwardChainOutcome::<u8>::BudgetExhausted { had_unknown: false },
        Duration::ZERO,
        budget,
    ));
}

#[test]
fn prepend_loop_遇unknown后降级跳过剩余慢子句并接受快子句且不丢弃() {
    use crate::isarch::fuzz::backward::BackwardChainOutcome;
    use isla_lib::executor::samples::UnknownReason;
    use std::cell::Cell;

    // 慢簇 SameClusterBurst 场景：前 5 条全为慢子句，第 6 条为快子句。
    let ranked = ["SLOW_0", "SLOW_1", "SLOW_2", "SLOW_3", "SLOW_4", "FAST_0"];
    let mut metrics = ChainMetrics::default();
    let mut dummy_ctx = ();
    let mut visited = Vec::new();
    // 模拟线程 CPU 时钟：SLOW_0 烧 3s CPU（< 5s 暂不降级），SLOW_1 烧 2.5s CPU（累计 5.5s >= 5s 触发降级）。
    let cpu_now = Cell::new(Duration::ZERO);
    let res = super::execute_prepend_attempts(
        &ranked,
        4,
        Some(Duration::from_millis(5000)),
        Duration::from_secs(15),
        &mut dummy_ctx,
        &mut metrics,
        |clause| if clause.starts_with("SLOW_") { 2 } else { 0 },
        || Some(cpu_now.get()),
        || cpu_now.get(),
        |clause, _| {
            visited.push(clause.to_owned());
            match clause {
                "SLOW_0" => {
                    cpu_now.set(cpu_now.get() + Duration::from_millis(3000));
                    BackwardChainOutcome::Unknown(UnknownReason::SoftTimeout)
                }
                "SLOW_1" => {
                    cpu_now.set(cpu_now.get() + Duration::from_millis(2500));
                    BackwardChainOutcome::Unknown(UnknownReason::SoftTimeout)
                }
                "FAST_0" => {
                    cpu_now.set(cpu_now.get() + Duration::from_millis(10));
                    BackwardChainOutcome::Sat("fast_proof")
                }
                other => panic!("降级后不应再尝试慢子句 {other}"),
            }
        },
        |_, _| unreachable!("不应调用符号回退"),
        Some,
        || false,
    );
    // 必须保留后续 Fast 子句的 Sat，绝不可被先前的 Unknown 吞掉。
    assert_eq!(res.accepted, Some(("fast_proof", false, true)));
    assert!(!res.saw_unknown);
    assert!(!res.cancelled);
    assert_eq!(visited, vec!["SLOW_0", "SLOW_1", "FAST_0"]);
    assert_eq!(metrics.attempts, 3);
    assert_eq!(metrics.prepend_concrete_attempts, 3);
    assert_eq!(metrics.prepend_symbolic_attempts, 0);
}

#[test]
fn prepend_loop_os调度抖动未耗尽cpu时不误降级且禁用降级不跳过慢子句() {
    use crate::isarch::fuzz::backward::BackwardChainOutcome;
    use isla_lib::executor::samples::UnknownReason;
    use std::cell::Cell;

    // 1. OS 调度抖动：每步墙钟超时但线程 CPU 仅耗 100ms，累计 200ms < 5000ms，不误降级。
    let ranked = ["SLOW_0", "SLOW_1", "FAST_0"];
    let mut metrics = ChainMetrics::default();
    let mut dummy_ctx = ();
    let mut visited = Vec::new();
    let cpu_now = Cell::new(Duration::ZERO);
    let res = super::execute_prepend_attempts(
        &ranked,
        4,
        Some(Duration::from_millis(5000)),
        Duration::from_secs(15),
        &mut dummy_ctx,
        &mut metrics,
        |clause| if clause.starts_with("SLOW_") { 2 } else { 0 },
        || Some(cpu_now.get()),
        || cpu_now.get(),
        |clause, _| {
            visited.push(clause.to_owned());
            cpu_now.set(cpu_now.get() + Duration::from_millis(100));
            match clause {
                "SLOW_0" => BackwardChainOutcome::Unknown(UnknownReason::SoftTimeout),
                "SLOW_1" => BackwardChainOutcome::Sat("slow_ok"),
                _ => unreachable!(),
            }
        },
        |_, _| unreachable!(),
        Some,
        || false,
    );
    assert_eq!(res.accepted, Some(("slow_ok", false, false)));
    assert!(!res.saw_unknown);
    assert_eq!(visited, vec!["SLOW_0", "SLOW_1"]);

    // 2. 禁用自动降级（fallback_cpu = None）：即使遇到 BudgetExhausted（回退符号后仍 BudgetExhausted）
    // 与 Unknown，也不跳过后续慢子句。
    let ranked2 = ["SLOW_0", "SLOW_1", "SLOW_2"];
    let mut metrics2 = ChainMetrics::default();
    let mut visited2 = Vec::new();
    let mut symbolic2 = Vec::new();
    let res2 = super::execute_prepend_attempts(
        &ranked2,
        4,
        None,
        Duration::from_secs(15),
        &mut dummy_ctx,
        &mut metrics2,
        |_| 2,
        || Some(Duration::from_secs(100)),
        || Duration::ZERO,
        |clause, _| {
            visited2.push(clause.to_owned());
            match clause {
                "SLOW_0" => BackwardChainOutcome::BudgetExhausted { had_unknown: true },
                "SLOW_1" => BackwardChainOutcome::Unknown(UnknownReason::SoftTimeout),
                "SLOW_2" => BackwardChainOutcome::Sat("still_slow"),
                _ => unreachable!(),
            }
        },
        |clause, _| {
            symbolic2.push(clause.to_owned());
            BackwardChainOutcome::BudgetExhausted { had_unknown: true }
        },
        Some,
        || false,
    );
    assert_eq!(res2.accepted, Some(("still_slow", false, false)));
    assert!(!res2.saw_unknown);
    assert_eq!(visited2, vec!["SLOW_0", "SLOW_1", "SLOW_2"]);
    assert_eq!(symbolic2, vec!["SLOW_0"]);
    assert_eq!(metrics2.prepend_concrete_attempts, 3);
    assert_eq!(metrics2.prepend_symbolic_attempts, 1);
}

#[test]
fn thread_cpu_time在unix下单调非递减() {
    let t0 = super::thread_cpu_time().expect("unix 应支持 CLOCK_THREAD_CPUTIME_ID");
    let mut acc = 0u64;
    for i in 0..10_000 {
        acc = acc.wrapping_add(i);
    }
    std::hint::black_box(acc);
    let t1 = super::thread_cpu_time().expect("unix 应支持 CLOCK_THREAD_CPUTIME_ID");
    assert!(t1 >= t0);
}

#[test]
fn choose_chain_is_prepend按配置比例选择且无候选时关闭() {
    assert!(super::choose_chain_is_prepend(0, true, 70));
    assert!(super::choose_chain_is_prepend(69, true, 70));
    assert!(!super::choose_chain_is_prepend(70, true, 70));
    assert!(!super::choose_chain_is_prepend(99, true, 70));
    assert!(super::choose_chain_is_prepend(100, true, 70));
    assert!(!super::choose_chain_is_prepend(0, false, 70));
    assert!(!super::choose_chain_is_prepend(0, true, 0));
    assert!(super::choose_chain_is_prepend(99, true, 100));
}

#[test]
fn adaptive_prefix_chain_percent尊重显式开关与冷启动并按实测成功率自适应钳制() {
    // 1. 显式 0 / 100 边界开关严格生效，不受实测计数影响。
    assert_eq!(super::adaptive_prefix_chain_percent(0, 50, 50, 50, 0), 0);
    assert_eq!(super::adaptive_prefix_chain_percent(100, 68, 0, 12, 5), 100);
    assert_eq!(super::adaptive_prefix_chain_percent(150, 68, 0, 12, 5), 100);

    // 2. 冷启动（总尝试 < 8）严格维持初始先验。
    assert_eq!(super::adaptive_prefix_chain_percent(70, 0, 0, 0, 0), 70);
    assert_eq!(super::adaptive_prefix_chain_percent(70, 5, 0, 2, 2), 70);

    // 3. 倒接 0/68 + 前向 5/12 时降至 7；更极端 0/200 + 15/20 精确钳制到下界 5。
    assert_eq!(super::adaptive_prefix_chain_percent(70, 68, 0, 12, 5), 7);
    assert_eq!(super::adaptive_prefix_chain_percent(70, 200, 0, 20, 15), 5);

    // 4. 倒接 50/100 + 前向 0/20 时精确钳制到上界 95。
    assert_eq!(super::adaptive_prefix_chain_percent(70, 100, 50, 20, 0), 95);

    // 5. 双方成功率相等（20/40 vs 20/40）时精确保持先验 70。
    assert_eq!(super::adaptive_prefix_chain_percent(70, 40, 20, 40, 20), 70);
}

#[test]
fn chain_lsu_窗口三模式地址引导与退休优先和访存优先排序() {
    use super::chain::{chain_candidate_sort_key, chain_step_prefer_retire, MemAddrHintMode};
    use isla_lib::smt::{
        smtlib::{bits64, Exp},
        Config, Context, SmtResult, Solver,
    };
    use isla_lib::source_loc::SourceLoc;

    // 1. 3 种写后地址偏移模式按 50% / 25% / 25% 四象限映射与次组配对。
    assert_eq!(MemAddrHintMode::pick(0), MemAddrHintMode::SpanOverlap);
    assert_eq!(MemAddrHintMode::pick(1), MemAddrHintMode::SpanOverlap);
    assert_eq!(MemAddrHintMode::pick(2), MemAddrHintMode::Same32BDisjoint);
    assert_eq!(MemAddrHintMode::pick(3), MemAddrHintMode::Same64BDisjoint);
    assert_eq!(MemAddrHintMode::pick(4), MemAddrHintMode::SpanOverlap);
    assert_eq!(MemAddrHintMode::pick(5), MemAddrHintMode::SpanOverlap);
    assert_eq!(MemAddrHintMode::pick(6), MemAddrHintMode::Same32BDisjoint);
    assert_eq!(MemAddrHintMode::pick(7), MemAddrHintMode::Same64BDisjoint);
    assert_eq!(MemAddrHintMode::SpanOverlap.secondary(), MemAddrHintMode::Same64BDisjoint);
    assert_eq!(MemAddrHintMode::Same32BDisjoint.secondary(), MemAddrHintMode::SpanOverlap);
    assert_eq!(MemAddrHintMode::Same64BDisjoint.secondary(), MemAddrHintMode::SpanOverlap);

    // 用 Z3 验证 3 种模式约束的精确集合语义（8B 连续写 [0x1008..0x1010) + 4B 读）：
    // - SpanOverlap：a=0x1008 / 0x100c / 0x1006 / 0x1005 / 0x100f 满足重叠，0x1000 / 0x1004 / 0x1010 / 0x1014 拒绝；
    // - Same32BDisjoint：同 32B 且与 [0x1008..0x1010) 零字节重叠，a=0x1000 / 0x1004 / 0x1010 / 0x1014 满足，
    //   a=0x1008 / 0x100c / 0x1006 / 0x100f 及跨 32B 的 0x1020 均拒绝；
    // - Same64BDisjoint：同 64B 且零字节重叠，a=0x1000 / 0x1004 / 0x1010 / 0x1014 / 0x1020 / 0x103c 满足，
    //   重叠地址与跨 64B 的 0x1040 均拒绝；
    // - access_bytes=0 / span_len=0 均 UNSAT，span_len + n - 1 溢出时 SpanOverlap SAT / Disjoint UNSAT。
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let check_mode_addr = |mode: MemAddrHintMode, span_lo: u64, span_len: u64, access_bytes: u32, addr: u64| -> bool {
        let mut solver = Solver::<B64>::new(&ctx);
        let sym = solver.declare_bitvector(64, info);
        let c = mode.constraint(&Exp::Var(sym), span_lo, span_len, access_bytes);
        solver.assert(c);
        solver.assert_eq(Exp::Var(sym), bits64(addr, 64));
        solver.check_sat(info) == SmtResult::Sat
    };
    let span_lo = 0x1008u64;
    let span_len = 8u64;
    let read_bytes = 4u32;

    for overlap_addr in [0x1008u64, 0x100c, 0x1006, 0x1005, 0x100f] {
        assert!(check_mode_addr(MemAddrHintMode::SpanOverlap, span_lo, span_len, read_bytes, overlap_addr));
        assert!(!check_mode_addr(MemAddrHintMode::Same32BDisjoint, span_lo, span_len, read_bytes, overlap_addr));
        assert!(!check_mode_addr(MemAddrHintMode::Same64BDisjoint, span_lo, span_len, read_bytes, overlap_addr));
    }
    for disjoint_32b_addr in [0x1000u64, 0x1004, 0x1010, 0x1014] {
        assert!(!check_mode_addr(MemAddrHintMode::SpanOverlap, span_lo, span_len, read_bytes, disjoint_32b_addr));
        assert!(check_mode_addr(MemAddrHintMode::Same32BDisjoint, span_lo, span_len, read_bytes, disjoint_32b_addr));
        assert!(check_mode_addr(MemAddrHintMode::Same64BDisjoint, span_lo, span_len, read_bytes, disjoint_32b_addr));
    }
    assert!(!check_mode_addr(MemAddrHintMode::Same32BDisjoint, span_lo, span_len, read_bytes, 0x1020));
    assert!(check_mode_addr(MemAddrHintMode::Same64BDisjoint, span_lo, span_len, read_bytes, 0x1020));
    assert!(check_mode_addr(MemAddrHintMode::Same64BDisjoint, span_lo, span_len, read_bytes, 0x103c));
    assert!(!check_mode_addr(MemAddrHintMode::Same64BDisjoint, span_lo, span_len, read_bytes, 0x1040));

    assert!(!check_mode_addr(MemAddrHintMode::SpanOverlap, span_lo, span_len, 0, 0x1008));
    assert!(!check_mode_addr(MemAddrHintMode::Same32BDisjoint, span_lo, span_len, 0, 0x1000));
    assert!(!check_mode_addr(MemAddrHintMode::SpanOverlap, span_lo, 0, read_bytes, 0x1008));
    assert!(check_mode_addr(MemAddrHintMode::SpanOverlap, span_lo, u64::MAX, read_bytes, 0x1000));
    assert!(!check_mode_addr(MemAddrHintMode::Same32BDisjoint, span_lo, u64::MAX, read_bytes, 0x1000));

    // 2. prefer_mem_hazard=true 时，即使 SameClusterBurst 下 STORE(cluster=0) 与 LOAD(cluster=2) 异簇，
    //    退休 LOAD 仍严格排在退休 STORE 与异常 LOAD 之前。
    let k_retire_load = chain_candidate_sort_key(true, true, true, true, false, 2, 1, 0);
    let k_retire_store = chain_candidate_sort_key(true, true, true, false, true, 0, 0, 0);
    let k_exc_load = chain_candidate_sort_key(false, true, true, true, false, 0, 0, 0);
    let k_retire_alu = chain_candidate_sort_key(true, true, true, false, false, 0, 0, 0);
    assert!(k_retire_load < k_retire_store);
    assert!(k_retire_store < k_retire_alu);
    assert!(k_retire_alu < k_exc_load);

    // 3. 非末步 100% 优先 can_retire；末步 75% 优先（rng%4 != 0）、25% 不区分（rng%4 == 0），
    //    在 25% 末步不区分窗口内异常 LOAD 与退休 LOAD 同处最高 mem_priority=0 梯队。
    for r in 0..8u64 {
        assert!(chain_step_prefer_retire(false, r));
    }
    let final_flags: Vec<bool> = (0..8u64).map(|r| chain_step_prefer_retire(true, r)).collect();
    assert_eq!(final_flags, vec![false, true, true, true, false, true, true, true]);
    let k_final_exc_load = chain_candidate_sort_key(false, false, true, true, false, 0, 0, 0);
    let k_final_retire_store = chain_candidate_sort_key(true, false, true, false, true, 0, 0, 0);
    assert!(k_final_exc_load < k_final_retire_store);

    // 4. 虚存下带 PTW ReadMem + WriteMem 的路径（has_mem_read=true, has_mem_write=true）
    //    在 prefer_mem_hazard=true 且 SameClusterBurst(cluster=0, raw=0, used=0) 下
    //    必须落入 mem_priority=1，严格落后于纯读 ReadMem 路径（mem_priority=0，即便异簇 cluster=2）。
    let k_pure_read_load = chain_candidate_sort_key(true, true, true, true, false, 2, 1, 1);
    let k_ptw_read_write_store = chain_candidate_sort_key(true, true, true, true, true, 0, 0, 0);
    let k_pure_write_store = chain_candidate_sort_key(true, true, true, false, true, 0, 0, 0);
    assert_eq!(k_pure_read_load, (0, 0, 2, 1, 1));
    assert_eq!(k_ptw_read_write_store, (0, 1, 0, 0, 0));
    assert_eq!(k_pure_write_store, (0, 1, 0, 0, 0));
    assert!(k_pure_read_load < k_ptw_read_write_store);
    assert!(k_ptw_read_write_store < k_retire_alu);
}

#[test]
fn hint_group_budget前置加权分配剩余预算() {
    assert_eq!(super::chain::hint_group_budget(Duration::from_secs(60), 3), Duration::from_secs(30));
    assert_eq!(super::chain::hint_group_budget(Duration::from_secs(30), 2), Duration::from_secs(15));
    assert_eq!(super::chain::hint_group_budget(Duration::from_secs(15), 1), Duration::from_secs(15));
    assert_eq!(super::chain::hint_group_budget(Duration::from_secs(60), 1), Duration::from_secs(60));
    assert_eq!(super::chain::hint_group_budget(Duration::from_nanos(1), 3), Duration::from_nanos(1));
}

#[test]
fn prepend_loop_无快子句时仍按cpu降级且单次占满concrete_timeout立即止损() {
    use crate::isarch::fuzz::backward::BackwardChainOutcome;
    use isla_lib::executor::samples::UnknownReason;
    use std::cell::Cell;

    // 1. 候选池仅含 Slow(tier=2) 与 Medium(tier=1)，无 Fast(tier=0)：
    //    SLOW_0 烧 6s（>= 5s 降级阈值但 < 15s 单次止损阈值）触发 fast_only，跳过 SLOW_1 并尝试 MED_0。
    let ranked = ["SLOW_0", "SLOW_1", "MED_0"];
    let mut metrics = ChainMetrics::default();
    let mut dummy_ctx = ();
    let mut visited = Vec::new();
    let cpu_now = Cell::new(Duration::ZERO);
    let res = super::execute_prepend_attempts(
        &ranked,
        4,
        Some(Duration::from_millis(5000)),
        Duration::from_secs(15),
        &mut dummy_ctx,
        &mut metrics,
        |clause| if clause.starts_with("SLOW_") { 2 } else { 1 },
        || Some(cpu_now.get()),
        || cpu_now.get(),
        |clause, _| {
            visited.push(clause.to_owned());
            cpu_now.set(cpu_now.get() + Duration::from_secs(6));
            match clause {
                "SLOW_0" => BackwardChainOutcome::Unknown(UnknownReason::SoftTimeout),
                "MED_0" => BackwardChainOutcome::Sat("med_0_ok"),
                other => panic!("降级后不应再尝试慢子句 {other}"),
            }
        },
        |_, _| unreachable!(),
        Some,
        || false,
    );
    assert_eq!(res.accepted, Some(("med_0_ok", false, true)));
    assert!(!res.saw_unknown);
    assert_eq!(visited, vec!["SLOW_0", "MED_0"]);
    assert_eq!(metrics.prepend_concrete_attempts, 2);

    // 2. 具体态倒接单次返回 Unknown 且墙钟耗时 step_wall >= concrete_timeout（15s）时，
    //    即使线程 CPU step_cpu（10s）严格小于 concrete_timeout，也必须立即止损返回，不再烧后续重候选。
    let ranked2 = ["SLOW_0", "MED_0", "FAST_0"];
    let mut metrics2 = ChainMetrics::default();
    let mut visited2 = Vec::new();
    let cpu_now2 = Cell::new(Duration::ZERO);
    let wall_now2 = Cell::new(Duration::ZERO);
    let res2 = super::execute_prepend_attempts(
        &ranked2,
        4,
        Some(Duration::from_millis(5000)),
        Duration::from_secs(15),
        &mut dummy_ctx,
        &mut metrics2,
        |clause| {
            if clause.starts_with("SLOW_") {
                2
            } else if clause.starts_with("MED_") {
                1
            } else {
                0
            }
        },
        || Some(cpu_now2.get()),
        || wall_now2.get(),
        |clause, _| {
            visited2.push(clause.to_owned());
            cpu_now2.set(cpu_now2.get() + Duration::from_secs(10));
            wall_now2.set(wall_now2.get() + Duration::from_secs(15));
            BackwardChainOutcome::<&str>::Unknown(UnknownReason::SoftTimeout)
        },
        |_, _| unreachable!(),
        Some,
        || false,
    );
    assert_eq!(res2.accepted, None);
    assert!(res2.saw_unknown);
    assert!(!res2.cancelled);
    assert_eq!(visited2, vec!["SLOW_0"]);
    assert_eq!(metrics2.attempts, 1);
    assert_eq!(metrics2.prepend_concrete_attempts, 1);
}

#[test]
fn shadow_growth_config读取前缀链占比和快指令降级预算toml() {
    let default_cfg = ShadowGrowthConfig::default();
    assert_eq!(default_cfg.prefix_chain_percent, 70);
    assert_eq!(default_cfg.chain_fast_fallback_cpu_ms, DEFAULT_CHAIN_FAST_FALLBACK_CPU_MS);
    assert_eq!(default_cfg.effective_chain_fast_fallback_cpu(), Some(Duration::from_millis(5000)));

    let custom: toml::Value = toml::from_str(
        r#"
[shadow]
prefix_chain_percent = 85
chain_fast_fallback_cpu_ms = 1200
"#,
    )
    .unwrap();
    let cfg = ShadowGrowthConfig::from_harness(&custom);
    assert_eq!(cfg.prefix_chain_percent, 85);
    assert_eq!(cfg.chain_fast_fallback_cpu_ms, 1200);
    assert_eq!(cfg.effective_chain_fast_fallback_cpu(), Some(Duration::from_millis(1200)));
    let frozen = cfg.frozen_initial();
    assert_eq!(frozen.prefix_chain_percent, 85);
    assert_eq!(frozen.chain_fast_fallback_cpu_ms, 1200);

    let disabled: toml::Value = toml::from_str(
        r#"
[shadow]
prefix_chain_percent = 150
chain_fast_fallback_cpu_ms = 0
"#,
    )
    .unwrap();
    let dis_cfg = ShadowGrowthConfig::from_harness(&disabled);
    assert_eq!(dis_cfg.prefix_chain_percent, 100);
    assert_eq!(dis_cfg.chain_fast_fallback_cpu_ms, 0);
    assert_eq!(dis_cfg.effective_chain_fast_fallback_cpu(), None);
}

#[test]
#[should_panic(expected = "前缀链占比不能为负")]
fn shadow_growth_config拒绝负数前缀链占比() {
    let bad: toml::Value = toml::from_str("[shadow]\nprefix_chain_percent = -1\n").unwrap();
    let _ = ShadowGrowthConfig::from_harness(&bad);
}

#[test]
#[should_panic(expected = "快指令降级 CPU 预算不能为负")]
fn shadow_growth_config拒绝负数快指令降级预算() {
    let bad: toml::Value = toml::from_str("[shadow]\nchain_fast_fallback_cpu_ms = -5\n").unwrap();
    let _ = ShadowGrowthConfig::from_harness(&bad);
}

#[test]
fn 前向链式按策略区分同簇突发与跨簇混合并记录strategy() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let (shared, mut paths) = build_chain_raw_paths();
    // 保留 zADD_X5 (父)、zADD_X6 (同簇异子句 GPR)、再构造一条跨簇的浮点寄存器写回路径 zFADD_F1。
    paths.truncate(2);
    let mut fp_path = paths[1].clone();
    fp_path.clause_id = "zFADD_F1".into();
    fp_path.signature = 109;
    fp_path.path.pre.insert("$encoding".into(), Val::Bits(B64::new(0x0031_00d3, 32)));
    fp_path.path.register_write_guards.clear();
    fp_path.path.register_write_guards.insert("f1".into(), Exp::Bool(true));
    // 让 zFADD_F1 的后态与 zADD_X6 保持合法顺序推进（不改变 x5/x6），确保两条候选都可解。
    fp_path.path.pre.remove("x5");
    fp_path.path.post.remove("x6");
    paths.push(fp_path);

    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    assert_eq!(
        catalog.signature_for("zADD_X5", 101).unwrap().cluster_key(&isa),
        catalog.signature_for("zADD_X6", 102).unwrap().cluster_key(&isa)
    );
    assert_ne!(
        catalog.signature_for("zADD_X5", 101).unwrap().cluster_key(&isa),
        catalog.signature_for("zFADD_F1", 109).unwrap().cluster_key(&isa)
    );

    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let parent = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 1,
        mode: "fork".into(),
        path_signature: 101,
        clause_id: "zADD_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("mstatus".into(), bits64(0x2200)),
            ("misa".into(), bits64(1u64 << 5)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
            ("x6".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("mstatus".into(), bits64(0x2200)),
            ("misa".into(), bits64(1u64 << 5)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x110)),
            ("x6".into(), bits64(0x0)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::from(["x5".into()]),
            preserved_registers: BTreeSet::from(["x1".into(), "x6".into()]),
            written_memory: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::new(),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: None,
    };

    let mut ctx = ManagedContext::new(Config::for_model());
    let cfg = ShadowGrowthConfig { initial_chain_len: 2, max_chain_len: 2, ..Default::default() };
    let mut saw_burst = false;
    let mut saw_mix = false;
    for seed in 0..16u64 {
        let mut rng = ChaCha8Rng::seed_from_u64(seed);
        let mut metrics = ChainMetrics::default();
        let ShadowSynthesizeOutcome::Synthesized(_, spec, _, stats) = catalog.synthesize_chained_sequence(
            &parent,
            0,
            cfg,
            &target,
            &shared,
            &isa,
            &mut rng,
            &paths,
            Solvers::Scan(&mut ctx),
            &mut metrics,
            Duration::from_secs(5),
        ) else {
            panic!("应成功按策略合成前向链");
        };
        assert_eq!(stats["downgraded_fast_only"], false);
        match stats["strategy"].as_str().unwrap() {
            "SameClusterBurst" => {
                // 同簇突发必须优先选同簇异子句 zADD_X6。
                assert_eq!(spec.chained_suffix, vec![0x0202_8313u32.to_le_bytes().to_vec()]);
                saw_burst = true;
            }
            "CrossClusterMix" => {
                // 跨簇混合必须优先选跨簇子句 zFADD_F1。
                assert_eq!(spec.chained_suffix, vec![0x0031_00d3u32.to_le_bytes().to_vec()]);
                saw_mix = true;
            }
            other => panic!("未预期的 strategy 值：{other}"),
        }
    }
    assert!(saw_burst && saw_mix, "应同时覆盖 SameClusterBurst 与 CrossClusterMix");
}

#[test]
fn 前向链式墙钟余量与累计cpu单次宽限降级与前缀对称() {
    // 1. 墙钟余量：2*smt_timeout <= cpu_budget <= 4*smt_timeout 区间必须严格留出余量，且 smt_timeout=0 保持 0。
    assert_eq!(super::chain::forward_chain_wall_budget(Duration::ZERO, Some(Duration::from_secs(5))), Duration::ZERO);
    assert_eq!(
        super::chain::forward_chain_wall_budget(Duration::from_secs(2), Some(Duration::from_secs(5))),
        Duration::from_secs(7)
    );
    assert_eq!(
        super::chain::forward_chain_wall_budget(Duration::from_secs(3), Some(Duration::from_secs(5))),
        Duration::from_secs(8)
    );
    assert_eq!(
        super::chain::forward_chain_wall_budget(Duration::from_secs(3), Some(Duration::from_secs(10))),
        Duration::from_secs(13)
    );
    assert_eq!(
        super::chain::forward_chain_wall_budget(Duration::from_secs(3), Some(Duration::from_secs(100))),
        Duration::from_secs(15)
    );
    assert_eq!(super::chain::forward_chain_wall_budget(Duration::from_secs(3), None), Duration::from_secs(6));

    // 2. 降级状态机：未达预算或禁用降级时不触发；首次达预算置 fast_only 并仅授予一次宽限窗口。
    let t0 = Instant::now();
    let smt = Duration::from_secs(3);
    let mut deadline = t0 + Duration::from_secs(6);
    let mut fast_only = false;
    assert!(!super::chain::maybe_downgrade_forward_to_fast(
        &mut fast_only,
        Duration::from_millis(4999),
        Some(Duration::from_secs(5)),
        &mut deadline,
        t0 + Duration::from_secs(5),
        smt,
    ));
    assert!(!fast_only);
    assert_eq!(deadline, t0 + Duration::from_secs(6));

    assert!(!super::chain::maybe_downgrade_forward_to_fast(
        &mut fast_only,
        Duration::from_secs(10),
        None,
        &mut deadline,
        t0 + Duration::from_secs(6),
        smt,
    ));
    assert!(!fast_only);

    let trigger_at = t0 + Duration::from_secs(6);
    assert!(super::chain::maybe_downgrade_forward_to_fast(
        &mut fast_only,
        Duration::from_secs(5),
        Some(Duration::from_secs(5)),
        &mut deadline,
        trigger_at,
        smt,
    ));
    assert!(fast_only);
    assert_eq!(deadline, trigger_at + smt);

    // 再次超时不会重复延长 deadline（防止无限延长）。
    assert!(!super::chain::maybe_downgrade_forward_to_fast(
        &mut fast_only,
        Duration::from_secs(9),
        Some(Duration::from_secs(5)),
        &mut deadline,
        trigger_at + Duration::from_secs(2),
        smt,
    ));
    assert_eq!(deadline, trigger_at + smt);
}

#[test]
fn 前向链单候选超时上限与真实调用路径截断() {
    // 1. 纯函数精确固定值：60s -> 20s, 30s -> 10s, 10s -> 5s, 3s -> 3s, 0s -> 0s。
    assert_eq!(super::chain::forward_step_candidate_timeout(Duration::from_secs(60)), Duration::from_secs(20));
    assert_eq!(super::chain::forward_step_candidate_timeout(Duration::from_secs(30)), Duration::from_secs(10));
    assert_eq!(super::chain::forward_step_candidate_timeout(Duration::from_secs(10)), Duration::from_secs(5));
    assert_eq!(super::chain::forward_step_candidate_timeout(Duration::from_secs(3)), Duration::from_secs(3));
    assert_eq!(super::chain::forward_step_candidate_timeout(Duration::ZERO), Duration::ZERO);

    // 2. 单步预算截断：剩余 120s + smt_timeout=60s 时取单候选上限 20s；剩余 12s 时取 12s；剩余 0s 时取 0s。
    assert_eq!(
        super::chain::forward_step_budget(Duration::from_secs(120), Duration::from_secs(60)),
        Duration::from_secs(20)
    );
    assert_eq!(
        super::chain::forward_step_budget(Duration::from_secs(12), Duration::from_secs(60)),
        Duration::from_secs(12)
    );
    assert_eq!(super::chain::forward_step_budget(Duration::ZERO, Duration::from_secs(60)), Duration::ZERO);

    // 3. 真实调用路径（synthesize_chained_sequence -> solve_next_step）：
    //    smt_timeout=60s、整链墙钟 120s 时，实际传给 solve_next_step 的单候选预算精确截断为 20s。
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let (shared, paths) = build_chain_raw_paths();
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let parent = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 1,
        mode: "fork".into(),
        path_signature: 101,
        clause_id: "zADD_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
            ("x6".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x110)),
            ("x6".into(), bits64(0x0)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::from(["x5".into()]),
            preserved_registers: BTreeSet::from(["x1".into(), "x6".into()]),
            written_memory: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::new(),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: None,
    };
    let cfg = ShadowGrowthConfig {
        initial_chain_len: 2,
        max_chain_len: 2,
        chain_fast_fallback_cpu_ms: 0,
        ..Default::default()
    };

    let mut ctx = ManagedContext::new(Config::for_model());
    let mut rng = ChaCha8Rng::seed_from_u64(7);
    let mut metrics = ChainMetrics::default();
    chain::TEST_RECORDED_STEP_TIMEOUTS.replace(Some(Vec::new()));
    let out = catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &paths,
        Solvers::Scan(&mut ctx),
        &mut metrics,
        Duration::from_secs(60),
    );
    let recorded = chain::TEST_RECORDED_STEP_TIMEOUTS.replace(None).unwrap();
    assert!(matches!(out, ShadowSynthesizeOutcome::Synthesized(..)));
    assert_eq!(recorded, vec![Duration::from_secs(20)]);
}

#[test]
fn 前向链式累计线程cpu耗尽时降级跳过慢路径而禁用降级不跳过() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let (shared, base_paths) = build_chain_raw_paths();
    let mut paths = Vec::with_capacity(40);
    for i in 0..40u64 {
        let mut p = base_paths[1].clone();
        p.clause_id = format!("zSLOW_STORE_{i}");
        p.signature = 2000 + i;
        paths.push(p);
    }
    let mut catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    // 将 40 条候选全部标记为 Slow（has_mem_write = true -> solve_cost_tier == 2）。
    for prof in &mut catalog.chain_profiles {
        prof.has_mem_write = true;
    }

    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let parent = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 1,
        mode: "fork".into(),
        path_signature: 101,
        clause_id: "zADD_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
            ("x6".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x110)),
            ("x6".into(), bits64(0x0)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::from(["x5".into()]),
            preserved_registers: BTreeSet::from(["x1".into(), "x6".into()]),
            written_memory: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::new(),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: None,
    };

    let mk_rlimit_ctx = || {
        let mut rlimit_cfg = Config::for_model();
        rlimit_cfg.set_param_value("rlimit", "1");
        ManagedContext::new(rlimit_cfg)
    };

    // 1. 禁用降级（chain_fast_fallback_cpu_ms = 0）：40 条慢路径必须全部被探测。
    let mut ctx_off = mk_rlimit_ctx();
    let mut metrics_off = ChainMetrics::default();
    let cfg_off = ShadowGrowthConfig {
        initial_chain_len: 2,
        max_chain_len: 2,
        chain_fast_fallback_cpu_ms: 0,
        ..Default::default()
    };
    let out_off = catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg_off,
        &target,
        &shared,
        &isa,
        &mut ChaCha8Rng::seed_from_u64(1),
        &paths,
        Solvers::Scan(&mut ctx_off),
        &mut metrics_off,
        Duration::from_secs(5),
    );
    assert!(matches!(out_off, ShadowSynthesizeOutcome::Unknown));
    assert_eq!(metrics_off.step_timeout_skips, 40);

    // 2. 全池不含 Fast(tier=0) 子句时，即使启用 1ms CPU 降级预算也不得误屏蔽 Slow 候选，仍全部探测。
    let mut ctx_no_fast = mk_rlimit_ctx();
    let mut metrics_no_fast = ChainMetrics::default();
    let cfg_on = ShadowGrowthConfig {
        initial_chain_len: 2,
        max_chain_len: 2,
        chain_fast_fallback_cpu_ms: 1,
        ..Default::default()
    };
    let out_no_fast = catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg_on,
        &target,
        &shared,
        &isa,
        &mut ChaCha8Rng::seed_from_u64(1),
        &paths,
        Solvers::Scan(&mut ctx_no_fast),
        &mut metrics_no_fast,
        Duration::from_secs(5),
    );
    assert!(matches!(out_no_fast, ShadowSynthesizeOutcome::Unknown));
    assert_eq!(metrics_no_fast.step_timeout_skips, 40);

    // 3. 当候选池存在 Fast(tier=0) 子句时，启用 1ms CPU 降级预算在累计 CPU 达标后置 fast_only=true，跳过剩余慢路径。
    catalog.chain_profiles[39].has_mem_write = false;
    let mut ctx_on = mk_rlimit_ctx();
    let mut metrics_on = ChainMetrics::default();
    let out_on = catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg_on,
        &target,
        &shared,
        &isa,
        &mut ChaCha8Rng::seed_from_u64(1),
        &paths,
        Solvers::Scan(&mut ctx_on),
        &mut metrics_on,
        Duration::from_secs(5),
    );
    assert!(matches!(out_on, ShadowSynthesizeOutcome::Unknown));
    assert!(
        metrics_on.step_timeout_skips > 0 && metrics_on.step_timeout_skips < 40,
        "存在 Fast 子句且启用 CPU 降级后应在触发 fast_only 时跳过剩余慢路径，实际探测次数={}",
        metrics_on.step_timeout_skips
    );
}

#[test]
fn 前向链式tier1与tier2混合池启用cpu降级跳向tier1而全tier2不饿死() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, base_paths) = build_chain_raw_paths();
    let mut paths = Vec::with_capacity(4);
    for i in 0..4u64 {
        let mut p = base_paths[1].clone();
        p.clause_id = format!("zMIX_CAND_{i}");
        p.signature = 3000 + i;
        paths.push(p);
    }
    let mut catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);

    // 1. 全 Tier 2 池（全部 has_mem_write=true -> solve_cost_tier == 2）：
    //    has_fast_chain_candidate 为 false，不会启用 fast_only 导致饿死。
    for prof in &mut catalog.chain_profiles {
        prof.has_mem_write = true;
    }
    let tiers_all_slow: Vec<u8> = catalog
        .chain_candidates
        .iter()
        .map(|&idx| catalog.signatures[idx].solve_cost_tier(catalog.chain_profiles[idx].has_mem_write))
        .collect();
    assert_eq!(tiers_all_slow, vec![2, 2, 2, 2]);
    assert!(!catalog.has_fast_chain_candidate());

    // 2. Tier 1 + Tier 2 混合池（1 条只读访存 LOAD：has_memory=true, has_mem_write=false -> tier 1；
    //    其余 3 条为 STORE：tier 2；无 Tier 0）：
    //    has_fast_chain_candidate 为 true，5s CPU 预算耗尽后置 fast_only=true，
    //    并精确跳过全部 Tier 2 候选、仅放行 Tier 1 候选。
    let load_idx = catalog.chain_candidates[3];
    catalog.chain_profiles[load_idx].has_mem_write = false;
    catalog.signatures[load_idx].has_memory = true;
    let tiers_mixed: Vec<u8> = catalog
        .chain_candidates
        .iter()
        .map(|&idx| catalog.signatures[idx].solve_cost_tier(catalog.chain_profiles[idx].has_mem_write))
        .collect();
    assert_eq!(tiers_mixed, vec![2, 2, 2, 1]);
    assert!(catalog.has_fast_chain_candidate());

    let cfg = ShadowGrowthConfig::default();
    let fallback_cpu = catalog.has_fast_chain_candidate().then(|| cfg.effective_chain_fast_fallback_cpu()).flatten();
    assert_eq!(fallback_cpu, Some(Duration::from_secs(5)));
    let now = Instant::now();
    let mut fast_only = false;
    let mut deadline = now + Duration::from_secs(5);
    assert!(super::chain::maybe_downgrade_forward_to_fast(
        &mut fast_only,
        Duration::from_secs(5),
        fallback_cpu,
        &mut deadline,
        now,
        Duration::from_secs(15),
    ));
    assert!(fast_only);
    assert_eq!(deadline, now + Duration::from_secs(15));
    let allowed_after_downgrade: Vec<usize> = catalog
        .chain_candidates
        .iter()
        .copied()
        .filter(|&idx| {
            !(fast_only && catalog.signatures[idx].solve_cost_tier(catalog.chain_profiles[idx].has_mem_write) > 1)
        })
        .collect();
    assert_eq!(allowed_after_downgrade, vec![load_idx]);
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
        managed.with_context(|smt_ctx| {
            catalog.materialize_node(
                0,
                &[Some("x1"), Some("x2")],
                Some("x3"),
                &[],
                0,
                &isa,
                &mut ChaCha8Rng::seed_from_u64(42),
                &paths,
                smt_ctx,
                Duration::from_secs(5),
            )
        })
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
        ctx.with_context(|smt_ctx| {
            if random {
                catalog.synthesize_random(
                    &parent,
                    slots,
                    0,
                    config,
                    &isa,
                    &mut rng,
                    &paths,
                    smt_ctx,
                    Duration::from_secs(5),
                )
            } else {
                catalog.synthesize_or_grow(
                    &parent,
                    slots,
                    0,
                    config,
                    &isa,
                    &mut rng,
                    &paths,
                    smt_ctx,
                    Duration::from_secs(5),
                )
            }
        })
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
    let ShadowSynthesizeOutcome::Synthesized(mut evolved, mut spec, rematerialized, _) = ctx.with_context(|smt_ctx| {
        catalog.synthesize_or_grow(
            &trap_x0,
            FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
            0,
            grow_cfg,
            &isa,
            &mut rng,
            &paths,
            smt_ctx,
            Duration::from_secs(5),
        )
    }) else {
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
        let ShadowSynthesizeOutcome::Synthesized(next_sample, next_spec, _, stats) = ctx.with_context(|smt_ctx| {
            catalog.synthesize_or_grow(
                &evolved,
                FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
                round,
                grow_cfg,
                &isa,
                &mut rng,
                &paths,
                smt_ctx,
                Duration::from_secs(5),
            )
        }) else {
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

/// 构造前向链式序列测试所需的独立路径：
/// 0 (`zADD_X5`): `addi x5, x1, 0x10` (0x0100_8293), 写非零寄存器 x5 = x1 + 0x10
/// 1 (`zADD_X6`): `addi x6, x5, 0x20` (0x0202_8313), 读 x5 并写 x6 = x5 + 0x20
/// 2 (`zADD_X7`): `addi x7, x6, 0x05` (0x0053_0393), 读 x6 并写 x7 = x6 + 0x05
fn build_chain_raw_paths() -> (SharedState<'static, B64>, Vec<ResidentPath<B64>>) {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let intern = |symtab: &mut Symtab<'static>, raw: &str| {
        let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
        symtab.intern(encoded)
    };
    let ctor_retire = intern(&mut symtab, "Retire_Success");
    intern(&mut symtab, "PC");
    intern(&mut symtab, "nextPC");
    let shared = SharedState::<B64>::empty(symtab);
    let ctx = Context::new(Config::new());

    let mk_addi_path = |clause: &str, sig: u64, enc: u32, src_reg: &str, dst_reg: &str, imm: u64| {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x5 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x6 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x7 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let src_sym = match src_reg {
            "x1" => x1,
            "x5" => x5,
            "x6" => x6,
            _ => unreachable!(),
        };
        let res_sym = solver.define_const(
            Exp::Bvadd(Box::new(Exp::Var(src_sym)), Box::new(Exp::Bits64(B64::new(imm, 64)))),
            SourceLoc::unknown(),
        );
        let mut pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(u64::from(enc), 32))),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
            ("x5".into(), Val::Symbolic(x5)),
            ("x6".into(), Val::Symbolic(x6)),
            ("x7".into(), Val::Symbolic(x7)),
        ]);
        let mut post = pre.clone();
        post.insert(dst_reg.into(), Val::Symbolic(res_sym));
        pre.remove("$instruction");
        let mut write_guards = BTreeMap::new();
        for reg in ["x1", "x5", "x6", "x7"] {
            write_guards.insert(reg.into(), Exp::Bool(reg == dst_reg));
        }
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: clause.into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: write_guards,
            },
            records: Vec::new().into(),
            signature: sig,
            pure_definitions: Vec::new(),
        }
    };

    let paths = vec![
        mk_addi_path("zADD_X5", 101, 0x0100_8293, "x1", "x5", 0x10),
        mk_addi_path("zADD_X6", 102, 0x0202_8313, "x5", "x6", 0x20),
        mk_addi_path("zADD_X7", 103, 0x0053_0393, "x6", "x7", 0x05),
    ];
    (shared, paths)
}

#[test]
fn 前向链式非零寄存器_raw_推进与增量生长及重认证() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let (shared, paths) = build_chain_raw_paths();
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    assert_eq!(catalog.chain_candidates, vec![0, 1, 2]);

    // 构造已认证的 S_0 -> S_1 父样本：addi x5, x1, 0x10 (x1 = 0x100 -> x5 = 0x110)
    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let parent = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 1,
        mode: "fork".into(),
        path_signature: 101,
        clause_id: "zADD_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
            ("x6".into(), bits64(0x0)),
            ("x7".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x110)),
            ("x6".into(), bits64(0x0)),
            ("x7".into(), bits64(0x0)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::from(["x5".into()]),
            preserved_registers: BTreeSet::from(["x1".into(), "x6".into(), "x7".into()]),
            written_memory: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::new(),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: None,
    };

    // 第 1 轮：仅允许 zADD_X6 作为后续（通过只保留 [0, 1] 验证确定性 RAW 链 x5 -> x6）
    let two_paths = paths[..2].to_vec();
    let two_catalog = ShadowCatalog::from_paths(&two_paths, &shared, 1, &isa);
    let mut ctx = ManagedContext::new(Config::for_model());
    let mut rng = ChaCha8Rng::seed_from_u64(42);
    let mut metrics = ChainMetrics::default();
    let cfg = ShadowGrowthConfig { initial_chain_len: 2, max_chain_len: 3, ..Default::default() };
    let (mut child, mut spec, remat, stats) = match two_catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &two_paths,
        Solvers::Scan(&mut ctx),
        &mut metrics,
        Duration::from_secs(5),
    ) {
        ShadowSynthesizeOutcome::Synthesized(c, s, r, st) => (c, s, r, st),
        _ => panic!("应成功合成非零寄存器 RAW 链"),
    };
    assert!(!remat);
    assert_eq!(spec.topology, "chained_sequence");
    assert_eq!(spec.chained_suffix, vec![0x0202_8313u32.to_le_bytes().to_vec()]);
    assert_eq!(stats["chain_len"], 2);
    assert_eq!(child.pre_registers["x1"], bits64(0x100));
    assert_eq!(child.pre_registers["x5"], bits64(0x0));
    assert_eq!(child.post_registers["x5"], bits64(0x110));
    assert_eq!(child.post_registers["x6"], bits64(0x130));
    assert_eq!(child.post_registers["nextPC"], bits64(0x8000_1008));
    assert_eq!(child.checks.written_registers, BTreeSet::from(["x5".into(), "x6".into()]));
    assert_eq!(metrics.attempts, 1);
    assert_eq!(metrics.synthesized, 1);
    assert_eq!(metrics.length_hist, BTreeMap::from([(2, 1)]));

    // 独立认证 + JSON 往返（模拟 --fuzz-corpus 续跑）
    child.shadow = Some(spec.clone());
    let (proved, clause) = prove_chain(&child, &paths, &shared, &target, &isa, None).unwrap().unwrap();
    assert_eq!(clause, "zADD_X5");
    assert_eq!(proved.sample.post_registers["x5"], bits64(0x110));
    assert_eq!(proved.sample.post_registers["x6"], bits64(0x130));
    assert_eq!(proved.sample.post_registers["nextPC"], bits64(0x8000_1008));
    assert!(proved.sample.shadow.as_ref().unwrap().chain_certified);

    let roundtripped: Sample = serde_json::from_value(serde_json::to_value(&proved.sample).unwrap()).unwrap();
    assert!(!roundtripped.shadow.as_ref().unwrap().chain_certified);
    let (resumed, _) =
        prove_chain_with_context(&roundtripped, true, &paths, &shared, &target, &isa, None, &mut ctx).unwrap().unwrap();
    assert_eq!(resumed.sample.post_registers["x6"], bits64(0x130));

    // 增量生长：credit == 0 或 allow_incremental_grow == false 必须拒绝；credit == 1 生长到长度 3 (x5 -> x6 -> x7)
    spec.main_certified = true;
    spec.chain_certified = true;
    spec.actual_certified = true;
    spec.installed = true;
    child.shadow = Some(spec);
    assert!(matches!(
        catalog.synthesize_chained_sequence(
            &child,
            0,
            cfg,
            &target,
            &shared,
            &isa,
            &mut rng,
            &paths,
            Solvers::Scan(&mut ctx),
            &mut metrics,
            Duration::from_secs(5),
        ),
        ShadowSynthesizeOutcome::NoCandidate
    ));
    assert!(matches!(
        catalog.synthesize_chained_sequence(
            &child,
            1,
            cfg.frozen_initial(),
            &target,
            &shared,
            &isa,
            &mut rng,
            &paths,
            Solvers::Scan(&mut ctx),
            &mut metrics,
            Duration::from_secs(5),
        ),
        ShadowSynthesizeOutcome::NoCandidate
    ));
    // 第 2 轮：隔离 zADD_X7 作为增量后续（避免随机抽到 x5 再次拼接 zADD_X6），再对完整 3 路径池重认证。
    let grow_paths = vec![paths[0].clone(), paths[2].clone()];
    let grow_catalog = ShadowCatalog::from_paths(&grow_paths, &shared, 1, &isa);
    let (mut grown, grown_spec, _, grown_stats) = match grow_catalog.synthesize_chained_sequence(
        &child,
        1,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &grow_paths,
        Solvers::Scan(&mut ctx),
        &mut metrics,
        Duration::from_secs(5),
    ) {
        ShadowSynthesizeOutcome::Synthesized(c, s, r, st) => (c, s, r, st),
        _ => panic!("应成功从长度 2 增量生长到长度 3"),
    };
    assert_eq!(grown_spec.chain_len(), 3);
    assert_eq!(grown_stats["inherited_len"], 2);
    assert_eq!(grown_stats["added_steps"], 1);
    assert_eq!(grown.post_registers["x5"], bits64(0x110));
    assert_eq!(grown.post_registers["x6"], bits64(0x130));
    assert_eq!(grown.post_registers["x7"], bits64(0x135));
    assert_eq!(grown.post_registers["nextPC"], bits64(0x8000_100c));
    grown.shadow = Some(grown_spec);
    let (grown_proved, _) = prove_chain(&grown, &paths, &shared, &target, &isa, None).unwrap().unwrap();
    assert_eq!(grown_proved.sample.post_registers["x7"], bits64(0x135));
}

#[test]
fn 前向链式_store_to_load_真实内存前递与认证() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let intern = |symtab: &mut Symtab<'static>, raw: &str| {
        let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
        symtab.intern(encoded)
    };
    let ctor_retire = intern(&mut symtab, "Retire_Success");
    intern(&mut symtab, "PC");
    intern(&mut symtab, "nextPC");
    let shared = SharedState::<B64>::empty(symtab);
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let ctx = Context::new(Config::new());

    // Path 0: sw x2, 0(x1) -> 0x0020_a023，向地址 x1 写入 x2 低 32 位
    let store_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x2 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x6 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let data32 = solver.define_const(Exp::Extract(31, 0, Box::new(Exp::Var(x2))), SourceLoc::unknown());
        let write_ok = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.assert(Exp::Var(write_ok));
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0020_a023, 32))),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
            ("x2".into(), Val::Symbolic(x2)),
            ("x6".into(), Val::Symbolic(x6)),
        ]);
        let post = pre.clone();
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zSTORE_W".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: vec![Event::WriteMem {
                    value: write_ok,
                    write_kind: Val::Unit,
                    address: Val::Symbolic(x1),
                    data: Val::Symbolic(data32),
                    bytes: 4,
                    tag_value: None,
                    opts: isla_lib::smt::WriteOpts::default(),
                    region: "ram",
                }],
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x1".into(), Exp::Bool(false)),
                    ("x2".into(), Exp::Bool(false)),
                    ("x6".into(), Exp::Bool(false)),
                ]),
            },
            records: Vec::new().into(),
            signature: 201,
            pure_definitions: Vec::new(),
        }
    };

    // Path 1: lw x6, 0(x1) -> 0x0000_a303，从地址 x1 读取 4 字节并零/符号扩展写入 x6
    let load_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x2 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x6 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let loaded32 = solver.declare_const(Ty::BitVec(32), SourceLoc::unknown());
        let loaded64 = solver.define_const(Exp::SignExtend(32, Box::new(Exp::Var(loaded32))), SourceLoc::unknown());
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0000_a303, 32))),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
            ("x2".into(), Val::Symbolic(x2)),
            ("x6".into(), Val::Symbolic(x6)),
        ]);
        let mut post = pre.clone();
        post.insert("x6".into(), Val::Symbolic(loaded64));
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zLOAD_W".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: vec![Event::ReadMem {
                    value: Val::Symbolic(loaded32),
                    read_kind: Val::Unit,
                    address: Val::Symbolic(x1),
                    bytes: 4,
                    tag_value: None,
                    opts: isla_lib::smt::ReadOpts::default(),
                    region: "ram",
                }],
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x1".into(), Exp::Bool(false)),
                    ("x2".into(), Exp::Bool(false)),
                    ("x6".into(), Exp::Bool(true)),
                ]),
            },
            records: Vec::new().into(),
            signature: 202,
            pure_definitions: Vec::new(),
        }
    };

    let paths = vec![store_path, load_path];
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    let addr = 0x8020_0000u64;
    let stored_val = 0x1234_5678u64;
    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let parent = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 2,
        mode: "fork".into(),
        path_signature: 201,
        clause_id: "zSTORE_W".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0020_a023u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(addr)),
            ("x2".into(), bits64(stored_val)),
            ("x6".into(), bits64(0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(addr)),
            ("x2".into(), bits64(stored_val)),
            ("x6".into(), bits64(0)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::new(),
            preserved_registers: BTreeSet::from(["x1".into(), "x2".into(), "x6".into()]),
            written_memory: (0..4).map(|o| addr + o).collect(),
            nondeterministic_registers: BTreeSet::new(),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: (0..4)
            .map(|o| isla_lib::executor::samples::MemoryCell { address: addr + o, value: None, bytes: 1 })
            .collect(),
        post_memory: [0x78u8, 0x56, 0x34, 0x12]
            .into_iter()
            .enumerate()
            .map(|(o, b)| isla_lib::executor::samples::MemoryCell {
                address: addr + o as u64,
                value: Some(b),
                bytes: 1,
            })
            .collect(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: None,
    };

    let mut mctx = ManagedContext::new(Config::for_model());
    let mut rng = ChaCha8Rng::seed_from_u64(7);
    let mut metrics = ChainMetrics::default();
    let cfg = ShadowGrowthConfig { initial_chain_len: 2, max_chain_len: 2, ..Default::default() };
    let (mut child, spec, _, stats) = match catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &paths,
        Solvers::Scan(&mut mctx),
        &mut metrics,
        Duration::from_secs(5),
    ) {
        ShadowSynthesizeOutcome::Synthesized(c, s, r, st) => (c, s, r, st),
        _ => panic!("应成功合成 STORE -> LOAD 内存前递链"),
    };
    assert_eq!(spec.chained_suffix, vec![0x0000_a303u32.to_le_bytes().to_vec()]);
    assert_eq!(stats["stl_forward_hits"], 1);
    assert_eq!(metrics.stl_forward_hits, 1);
    // LOAD 必须精确读出 STORE 写入的 0x1234_5678，且初始 pre_memory 保持 None（写前未读）
    assert_eq!(child.post_registers["x6"], bits64(stored_val));
    assert_eq!(
        child.pre_memory.iter().map(|c| (c.address, c.value)).collect::<Vec<_>>(),
        vec![(addr, None), (addr + 1, None), (addr + 2, None), (addr + 3, None),]
    );
    assert_eq!(
        child.post_memory.iter().map(|c| (c.address, c.value)).collect::<Vec<_>>(),
        vec![(addr, Some(0x78)), (addr + 1, Some(0x56)), (addr + 2, Some(0x34)), (addr + 3, Some(0x12)),]
    );

    child.shadow = Some(spec);
    let (proved, _) = prove_chain(&child, &paths, &shared, &target, &isa, None).unwrap().unwrap();
    assert_eq!(proved.sample.post_registers["x6"], bits64(stored_val));
    assert_eq!(proved.sample.post_registers["nextPC"], bits64(0x8000_1008));
}

#[test]
fn 前向链式中途触发_trap_自然收口() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let intern = |symtab: &mut Symtab<'static>, raw: &str| {
        let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
        symtab.intern(encoded)
    };
    let ctor_retire = intern(&mut symtab, "Retire_Success");
    let ctor_trap = intern(&mut symtab, "Memory_Exception");
    intern(&mut symtab, "PC");
    intern(&mut symtab, "nextPC");
    let shared = SharedState::<B64>::empty(symtab);
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let ctx = Context::new(Config::new());

    // Path 0: addi x5, x1, 0x10（顺序退休）
    let retire_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x5 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        // 仅在步 1 初态 x5 == 0 时可满足；步 1 写 x5 = 0x110 后步 2 自然落到 trap_path 以验证中途 trap 收口。
        solver.assert(Exp::Eq(Box::new(Exp::Var(x5)), Box::new(Exp::Bits64(B64::new(0, 64)))));
        let res = solver.define_const(
            Exp::Bvadd(Box::new(Exp::Var(x1)), Box::new(Exp::Bits64(B64::new(0x10, 64)))),
            SourceLoc::unknown(),
        );
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0100_8293, 32))),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
            ("x5".into(), Val::Symbolic(x5)),
        ]);
        let mut post = pre.clone();
        post.insert("x5".into(), Val::Symbolic(res));
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zADD_X5".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x1".into(), Exp::Bool(false)),
                    ("x5".into(), Exp::Bool(true)),
                ]),
            },
            records: Vec::new().into(),
            signature: 301,
            pure_definitions: Vec::new(),
        }
    };

    // Path 1: 同步异常路径（仅在 x5 == 0x110 时触发 Memory_Exception）
    let trap_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x5 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        solver.assert(Exp::Eq(Box::new(Exp::Var(x5)), Box::new(Exp::Bits64(B64::new(0x110, 64)))));
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0002_a303, 32))), // lw x6, 0(x5)
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
            ("x5".into(), Val::Symbolic(x5)),
        ]);
        let post = pre.clone();
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zTRAP".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_trap, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x1".into(), Exp::Bool(false)),
                    ("x5".into(), Exp::Bool(false)),
                ]),
            },
            records: Vec::new().into(),
            signature: 302,
            pure_definitions: Vec::new(),
        }
    };

    let paths = vec![retire_path, trap_path];
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let parent = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 3,
        mode: "fork".into(),
        path_signature: 301,
        clause_id: "zADD_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x110)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::from(["x5".into()]),
            preserved_registers: BTreeSet::from(["x1".into()]),
            written_memory: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::new(),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: None,
    };

    let mut mctx = ManagedContext::new(Config::for_model());
    let mut rng = ChaCha8Rng::seed_from_u64(9);
    let mut metrics = ChainMetrics::default();
    // 即使目标长度为 4，第 2 步触发 trap 后也必须立即自然收口于长度 2。
    let cfg = ShadowGrowthConfig { initial_chain_len: 4, max_chain_len: 4, ..Default::default() };
    let (mut child, spec, _, stats) = match catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &paths,
        Solvers::Scan(&mut mctx),
        &mut metrics,
        Duration::from_secs(5),
    ) {
        ShadowSynthesizeOutcome::Synthesized(c, s, r, st) => (c, s, r, st),
        _ => panic!("应成功合成中途 trap 收口链"),
    };
    assert_eq!(spec.chained_suffix, vec![0x0002_a303u32.to_le_bytes().to_vec()]);
    assert_eq!(stats["chain_len"], 2);
    assert_eq!(stats["terminated_reason"], "trap");
    assert_eq!(metrics.trap_terminations, 1);
    assert_eq!(metrics.length_hist, BTreeMap::from([(2, 1)]));
    assert_eq!(child.result, json!({"ctor": "Memory_Exception", "value": {"unit": true}}));
    assert_eq!(child.post_registers["x5"], bits64(0x110));

    child.shadow = Some(spec);
    let (proved, _) = prove_chain(&child, &paths, &shared, &target, &isa, None).unwrap().unwrap();
    assert_eq!(proved.sample.result, json!({"ctor": "Memory_Exception", "value": {"unit": true}}));
    assert_eq!(proved.sample.post_registers["x5"], bits64(0x110));
}

#[test]
fn shadow_growth_config_parses_chain_length_bounds() {
    let harness: toml::Value = toml::from_str(
        r#"
[shadow]
initial_chain_len = 3
max_chain_len = 5
"#,
    )
    .unwrap();
    let cfg = ShadowGrowthConfig::from_harness(&harness);
    assert_eq!((cfg.initial_chain_len, cfg.max_chain_len, cfg.allow_incremental_grow), (3, 5, true));
    let frozen = cfg.frozen_initial();
    assert_eq!((frozen.initial_chain_len, frozen.max_chain_len, frozen.allow_incremental_grow), (3, 3, false));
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
        let outcome = ctx.with_context(|smt_ctx| {
            catalog.synthesize_or_grow(
                &parent,
                slots,
                1,
                grow_cfg,
                &isa,
                &mut rng,
                &paths,
                smt_ctx,
                Duration::from_secs(5),
            )
        });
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

#[test]
fn untraced_registers_与写守卫非假时_pc_independent_必须为假() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let ctx = Context::new(Config::new());

    let mk_resident = |write_guards: BTreeMap<String, Exp<Sym>>| {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0100_8293, 32))),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
        ]);
        let post = pre.clone();
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zPC_TEST".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: write_guards,
            },
            records: Vec::new().into(),
            signature: 401,
            pure_definitions: Vec::new(),
        }
    };

    let intern = |symtab: &mut Symtab<'static>, raw: &str| {
        let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
        symtab.intern(encoded)
    };

    // 1. PC / nextPC 均已登记、均被追踪且写守卫为空/false -> pc_independent == true
    let mut symtab_ok = Symtab::new();
    let pc_sym = intern(&mut symtab_ok, "PC");
    let next_sym = intern(&mut symtab_ok, "nextPC");
    let shared_ok = SharedState::<B64>::empty(symtab_ok);
    let resident_ok = mk_resident(BTreeMap::from([("PC".into(), Exp::Bool(false))]));
    assert!(chain::ChainStepProfile::new(&resident_ok, &shared_ok, &isa).pc_independent);

    // 2. PC 位于 untraced_registers -> pc_independent == false
    let mut shared_untraced_pc = SharedState::<B64>::empty(Symtab::new());
    let pc_u = intern(&mut shared_untraced_pc.symtab, "PC");
    let _ = intern(&mut shared_untraced_pc.symtab, "nextPC");
    let _ = (pc_sym, next_sym);
    shared_untraced_pc.untraced_registers.insert(pc_u);
    assert!(!chain::ChainStepProfile::new(&resident_ok, &shared_untraced_pc, &isa).pc_independent);

    // 3. nextPC 位于 untraced_registers -> pc_independent == false
    let mut shared_untraced_next = SharedState::<B64>::empty(Symtab::new());
    let _ = intern(&mut shared_untraced_next.symtab, "PC");
    let next_u = intern(&mut shared_untraced_next.symtab, "nextPC");
    shared_untraced_next.untraced_registers.insert(next_u);
    assert!(!chain::ChainStepProfile::new(&resident_ok, &shared_untraced_next, &isa).pc_independent);

    // 4. symtab 中缺少 PC -> pc_independent == false
    let mut symtab_missing = Symtab::new();
    intern(&mut symtab_missing, "nextPC");
    let shared_missing = SharedState::<B64>::empty(symtab_missing);
    assert!(!chain::ChainStepProfile::new(&resident_ok, &shared_missing, &isa).pc_independent);

    // 5. PC 或 nextPC 写守卫非 false -> pc_independent == false
    let resident_pc_guard = mk_resident(BTreeMap::from([("PC".into(), Exp::Bool(true))]));
    assert!(!chain::ChainStepProfile::new(&resident_pc_guard, &shared_ok, &isa).pc_independent);
    let resident_next_guard = mk_resident(BTreeMap::from([("nextPC".into(), Exp::Bool(true))]));
    assert!(!chain::ChainStepProfile::new(&resident_next_guard, &shared_ok, &isa).pc_independent);
}

#[test]
fn 链式序列拦截跨步读取非确定寄存器并校验确定性覆写与外部见证() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let intern = |symtab: &mut Symtab<'static>, raw: &str| {
        let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
        symtab.intern(encoded)
    };
    let ctor_retire = intern(&mut symtab, "Retire_Success");
    intern(&mut symtab, "PC");
    intern(&mut symtab, "nextPC");
    let shared = SharedState::<B64>::empty(symtab);
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let ctx = Context::new(Config::new());

    // Path 0: 写非确定寄存器 x5（仅约束 x5 低位为 0，即合法见证必为偶数）
    let nondet_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x5_pre = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x5_nondet = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        solver.assert(Exp::Eq(
            Box::new(Exp::Extract(0, 0, Box::new(Exp::Var(x5_nondet)))),
            Box::new(Exp::Bits64(B64::new(0, 1))),
        ));
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0100_8293, 32))),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
            ("x5".into(), Val::Symbolic(x5_pre)),
        ]);
        let mut post = pre.clone();
        post.insert("x5".into(), Val::Symbolic(x5_nondet));
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zNONDET_X5".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x1".into(), Exp::Bool(false)),
                    ("x5".into(), Exp::Bool(true)),
                ]),
            },
            records: Vec::new().into(),
            signature: 501,
            pure_definitions: Vec::new(),
        }
    };

    // Path 1: 读 x5 并写 x6（跨步读取前步非确定寄存器 x5，必须被拦截）
    let read_x5_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x5 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x6 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let res = solver.define_const(
            Exp::Bvadd(Box::new(Exp::Var(x5)), Box::new(Exp::Bits64(B64::new(0x20, 64)))),
            SourceLoc::unknown(),
        );
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0202_8313, 32))),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x5".into(), Val::Symbolic(x5)),
            ("x6".into(), Val::Symbolic(x6)),
        ]);
        let mut post = pre.clone();
        post.insert("x6".into(), Val::Symbolic(res));
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zREAD_X5".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x5".into(), Exp::Bool(false)),
                    ("x6".into(), Exp::Bool(true)),
                ]),
            },
            records: Vec::new().into(),
            signature: 502,
            pure_definitions: Vec::new(),
        }
    };

    // Path 2: 不读 x5，确定性覆写 x5 = x1 + 0x30（应从链级 nondeterministic_registers 移除 x5）
    let overwrite_x5_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let res = solver.define_const(
            Exp::Bvadd(Box::new(Exp::Var(x1)), Box::new(Exp::Bits64(B64::new(0x30, 64)))),
            SourceLoc::unknown(),
        );
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0300_8293, 32))),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
        ]);
        let mut post = pre.clone();
        post.insert("x5".into(), Val::Symbolic(res));
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zOVERWRITE_X5".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x1".into(), Exp::Bool(false)),
                    ("x5".into(), Exp::Bool(true)),
                ]),
            },
            records: Vec::new().into(),
            signature: 503,
            pure_definitions: Vec::new(),
        }
    };

    // Path 3: 不碰 x5，写 x6 = x1 + 0x05（x5 保持在链级 nondeterministic_registers 中）
    let touch_x6_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let res = solver.define_const(
            Exp::Bvadd(Box::new(Exp::Var(x1)), Box::new(Exp::Bits64(B64::new(0x05, 64)))),
            SourceLoc::unknown(),
        );
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0050_8313, 32))),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
        ]);
        let mut post = pre.clone();
        post.insert("x6".into(), Val::Symbolic(res));
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zTOUCH_X6".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x1".into(), Exp::Bool(false)),
                    ("x6".into(), Exp::Bool(true)),
                ]),
            },
            records: Vec::new().into(),
            signature: 504,
            pure_definitions: Vec::new(),
        }
    };

    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let parent = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 10,
        mode: "fork".into(),
        path_signature: 501,
        clause_id: "zNONDET_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x42)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::from(["x5".into()]),
            preserved_registers: BTreeSet::from(["x1".into()]),
            written_memory: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::from(["x5".into()]),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: None,
    };

    let cfg = ShadowGrowthConfig { initial_chain_len: 2, max_chain_len: 2, ..Default::default() };
    let mut mctx = ManagedContext::new(Config::for_model());
    let mut rng = ChaCha8Rng::seed_from_u64(1);
    let mut metrics = ChainMetrics::default();

    // (a) 仅提供读取 x5 的后续路径：在线合成必须拦截
    let read_paths = vec![nondet_path.clone(), read_x5_path.clone()];
    let read_catalog = ShadowCatalog::from_paths(&read_paths[1..], &shared, 1, &isa);
    assert!(matches!(
        read_catalog.synthesize_chained_sequence(
            &parent,
            0,
            cfg,
            &target,
            &shared,
            &isa,
            &mut rng,
            &read_paths[1..],
            Solvers::Scan(&mut mctx),
            &mut metrics,
            Duration::from_secs(5),
        ),
        ShadowSynthesizeOutcome::NoCandidate
    ));

    // (b) 离线 prove_chain 对读取非确定寄存器 x5 的手工链同样必须拒绝
    let mut manual_bad = parent.clone();
    manual_bad.shadow = Some(ShadowSpec {
        topology: "chained_sequence".into(),
        chained_suffix: vec![0x0202_8313u32.to_le_bytes().to_vec()],
        ..Default::default()
    });
    assert!(prove_chain(&manual_bad, &read_paths, &shared, &target, &isa, None).unwrap().is_none());

    // (c) 确定性覆写 x5 后，nondeterministic_registers 必须清空
    let overwrite_paths = vec![nondet_path.clone(), overwrite_x5_path];
    let overwrite_catalog = ShadowCatalog::from_paths(&overwrite_paths, &shared, 1, &isa);
    let (mut cleared_child, cleared_spec, _, _) = match overwrite_catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &overwrite_paths,
        Solvers::Scan(&mut mctx),
        &mut metrics,
        Duration::from_secs(5),
    ) {
        ShadowSynthesizeOutcome::Synthesized(c, s, r, st) => (c, s, r, st),
        _ => panic!("确定性覆写 x5 的链应合成成功"),
    };
    assert_eq!(cleared_child.checks.nondeterministic_registers, BTreeSet::new());
    assert_eq!(cleared_child.post_registers["x5"], bits64(0x130));
    cleared_child.shadow = Some(cleared_spec);
    let (cleared_proved, _) = prove_chain(&cleared_child, &overwrite_paths, &shared, &target, &isa, None)
        .unwrap()
        .expect("确定性覆写后的链应通过重放认证");
    assert_eq!(cleared_proved.sample.checks.nondeterministic_registers, BTreeSet::new());
    assert_eq!(cleared_proved.sample.post_registers["x5"], bits64(0x130));

    // (d) 未覆写 x5 的链在 external_corpus 路径下必须校验外部见证的形状与可达性
    let keep_paths = vec![nondet_path, touch_x6_path];
    let keep_catalog = ShadowCatalog::from_paths(&keep_paths, &shared, 1, &isa);
    let (mut kept_child, kept_spec, _, _) = match keep_catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &keep_paths,
        Solvers::Scan(&mut mctx),
        &mut metrics,
        Duration::from_secs(5),
    ) {
        ShadowSynthesizeOutcome::Synthesized(c, s, r, st) => (c, s, r, st),
        _ => panic!("不读写 x5 的链应合成成功"),
    };
    assert_eq!(kept_child.checks.nondeterministic_registers, BTreeSet::from(["x5".into()]));
    kept_child.shadow = Some(kept_spec);

    // 合法偶数见证 0x84 -> 通过并保留外部见证
    let mut valid_ext = kept_child.clone();
    valid_ext.post_registers.insert("x5".into(), bits64(0x84));
    let (ext_ok, _) = prove_chain_with_context(&valid_ext, true, &keep_paths, &shared, &target, &isa, None, &mut mctx)
        .unwrap()
        .expect("合法偶数见证应通过 external_corpus 认证");
    assert_eq!(ext_ok.sample.post_registers["x5"], bits64(0x84));

    // 不可达奇数见证 0x85 -> 拒绝
    let mut bad_witness = kept_child.clone();
    bad_witness.post_registers.insert("x5".into(), bits64(0x85));
    assert!(prove_chain_with_context(&bad_witness, true, &keep_paths, &shared, &target, &isa, None, &mut mctx)
        .unwrap()
        .is_none());

    // 错误形状见证 -> 拒绝
    let mut bad_shape = kept_child;
    bad_shape.post_registers.insert("x5".into(), json!({"bool": true}));
    assert!(prove_chain_with_context(&bad_shape, true, &keep_paths, &shared, &target, &isa, None, &mut mctx)
        .unwrap()
        .is_none());
}

#[test]
fn 在线合成仅生成见证并由整链认证拒绝同编码多路径接纳() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let (shared, mut paths) = build_chain_raw_paths();
    let path0 = paths.remove(0);
    let path1 = paths.remove(0);
    // 复制路径 1（0x0202_8313）形成两条对同一编码与同一前态均可接纳的竞争路径。
    let mut dup = path1.clone();
    dup.clause_id = "zADD_X6_DUP".into();
    dup.signature = 199;
    let synth_paths = vec![path1.clone(), dup.clone()];
    let catalog = ShadowCatalog::from_paths(&synth_paths, &shared, 1, &isa);

    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let parent = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 20,
        mode: "fork".into(),
        path_signature: 101,
        clause_id: "zADD_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
            ("x6".into(), bits64(0x0)),
            ("x7".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x110)),
            ("x6".into(), bits64(0x0)),
            ("x7".into(), bits64(0x0)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::from(["x5".into()]),
            preserved_registers: BTreeSet::from(["x1".into(), "x6".into(), "x7".into()]),
            written_memory: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::new(),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: None,
    };

    let cfg = ShadowGrowthConfig { initial_chain_len: 2, max_chain_len: 2, ..Default::default() };
    let mut ctx = ManagedContext::new(Config::for_model());
    let mut rng = ChaCha8Rng::seed_from_u64(7);
    let mut metrics = ChainMetrics::default();
    let ShadowSynthesizeOutcome::Synthesized(mut manual, spec, false, _) = catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &synth_paths,
        Solvers::Scan(&mut ctx),
        &mut metrics,
        Duration::from_secs(5),
    ) else {
        panic!("局部求解应返回未认证候选")
    };
    assert!(!spec.actual_certified);
    assert_eq!(spec.chained_suffix, vec![0x0202_8313u32.to_le_bytes().to_vec()]);
    manual.shadow = Some(spec);
    let ambiguous_paths = vec![path0, path1, dup];
    assert!(prove_chain(&manual, &ambiguous_paths, &shared, &target, &isa, None).is_err());
}

#[test]
fn rematerialized_early_trap_certifies_in_place_without_full_scan() {
    use super::super::campaign::{certify_rematerialized_on_path, RematerializeCertifyOutcome};

    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let (shared, paths) = build_fixture_paths();
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 2, &isa);
    let mut cfg = Config::for_model();
    cfg.solver_options.memory.cache_jobs = 0;
    let mut ctx = ManagedContext::new(cfg);

    let trap_resident = paths.iter().find(|p| p.clause_id == "zLOAD" && p.signature == 105).unwrap();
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
    trap_x0.pre_registers.insert("$encoding".into(), json!({"bits": "00000000010001001001000000000011"}));
    for i in 0..32 {
        trap_x0.pre_registers.entry(format!("x{i}")).or_insert_with(|| json!({"bits": format!("{:064b}", 0u64)}));
    }

    let mut rng = ChaCha8Rng::seed_from_u64(20261220);
    let ShadowSynthesizeOutcome::Synthesized(mut evolved, spec, rematerialized, _) = ctx.with_context(|smt_ctx| {
        catalog.synthesize_or_grow(
            &trap_x0,
            FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true },
            0,
            ShadowGrowthConfig::default(),
            &isa,
            &mut rng,
            &paths,
            smt_ctx,
            Duration::from_secs(5),
        )
    }) else {
        panic!("早陷入 rd=x0 父样本必须合成阴影");
    };
    assert!(rematerialized);
    evolved.shadow = Some(spec);

    // 1. 原地单路径认证必须通过，复用 HotMutators 热槽且重复认证零冷重放。
    let mut rd_zero_resident = trap_resident.clone();
    rd_zero_resident.signature = 9105;
    {
        let raw_ctx = Context::new(Config::for_model());
        let mut solver = Solver::<B64>::from_checkpoint(&raw_ctx, trap_resident.checkpoint.clone());
        let Val::Symbolic(enc_sym) = trap_resident.path.pre["$encoding"] else {
            panic!("fixture zLOAD $encoding 必须为符号位向量");
        };
        solver.assert(Exp::Eq(
            Box::new(Exp::Extract(11, 7, Box::new(Exp::Var(enc_sym)))),
            Box::new(Exp::Bits64(B64::new(0, 5))),
        ));
        rd_zero_resident.checkpoint = checkpoint(&mut solver);
    }
    let histories = BTreeMap::from([
        ((trap_resident.clause_id.as_str(), trap_resident.signature), Default::default()),
        ((rd_zero_resident.clause_id.as_str(), rd_zero_resident.signature), Default::default()),
    ]);
    let schemas = BTreeMap::from([
        ((trap_resident.clause_id.as_str(), trap_resident.signature), super::super::mutator::SchemaSlot::new()),
        ((rd_zero_resident.clause_id.as_str(), rd_zero_resident.signature), super::super::mutator::SchemaSlot::new()),
    ]);
    let raw_ctx = Context::new(Config::for_model());
    let mut mutators = super::super::mutator::HotMutators::new(&histories, &schemas);

    let (row, certified) = match certify_rematerialized_on_path(
        trap_resident,
        None,
        &evolved,
        &shared,
        &target,
        &mut mutators,
        &raw_ctx,
        Duration::from_secs(5),
    ) {
        RematerializeCertifyOutcome::Certified(row, sample) => (row, sample),
        RematerializeCertifyOutcome::Rejected(reason) => panic!("期望原地单路径认证通过，实际被拒：{reason}"),
        RematerializeCertifyOutcome::Unknown => panic!("期望原地单路径认证通过，实际返回 Unknown"),
        RematerializeCertifyOutcome::Cancelled => panic!("期望原地单路径认证通过，实际返回 Cancelled"),
    };
    assert_eq!(mutators.opens, 1);
    assert_eq!(certified.clause_id, "zLOAD");
    assert_eq!(certified.path_signature, 105);
    assert_eq!(row["clause_id"], json!("zLOAD"));
    assert_eq!(row["guard_unique"], json!(true));
    assert_eq!(row["post_unique"], json!(true));
    let cert_rd = certified.pre_registers["$instruction"]["value"]["struct"]["rd"]["bits"].as_str().unwrap();
    let cert_enc = certified.pre_registers["$encoding"]["bits"].as_str().unwrap();
    assert_ne!(cert_rd, "00000");
    assert_eq!(&cert_enc[20..25], cert_rd);

    // 重复认证同一路径必须命中热槽，opens 保持为 1 且结果完全一致。
    let (row2, certified2) = match certify_rematerialized_on_path(
        trap_resident,
        None,
        &evolved,
        &shared,
        &target,
        &mut mutators,
        &raw_ctx,
        Duration::from_secs(5),
    ) {
        RematerializeCertifyOutcome::Certified(row, sample) => (row, sample),
        other => {
            panic!("期望热槽二次认证通过，实际返回状态异常：{}", matches!(other, RematerializeCertifyOutcome::Unknown))
        }
    };
    assert_eq!(mutators.opens, 1);
    assert_eq!(row2, row);
    assert_eq!(serde_json::to_value(&certified2).unwrap(), serde_json::to_value(&certified).unwrap());

    // 2. 零超时立即返回 Unknown，不阻塞且不打开新热槽。
    assert!(matches!(
        certify_rematerialized_on_path(
            trap_resident,
            None,
            &evolved,
            &shared,
            &target,
            &mut mutators,
            &raw_ctx,
            Duration::ZERO,
        ),
        RematerializeCertifyOutcome::Unknown
    ));
    assert_eq!(mutators.opens, 1);

    // 3. 若当前路径本身约束了 rd == 0，改写为非零 rd 后原地认证直接拒掉，绝不退回全路径扫描。
    assert!(matches!(
        certify_rematerialized_on_path(
            &rd_zero_resident,
            None,
            &evolved,
            &shared,
            &target,
            &mut mutators,
            &raw_ctx,
            Duration::from_secs(5),
        ),
        RematerializeCertifyOutcome::Rejected("path_unsat")
    ));
    assert_eq!(mutators.opens, 2);
}

#[test]
fn chained_sequence_timeout_and_ineligible_parent_record_exact_metrics() {
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, paths) = build_chain_raw_paths();
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    let cfg = ShadowGrowthConfig { initial_chain_len: 2, max_chain_len: 3, ..Default::default() };

    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let mut parent = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 77,
        mode: "fork".into(),
        path_signature: 101,
        clause_id: "zADD_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
            ("x6".into(), bits64(0x0)),
            ("x7".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x110)),
            ("x6".into(), bits64(0x0)),
            ("x7".into(), bits64(0x0)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::from(["x5".into()]),
            preserved_registers: BTreeSet::from(["x1".into(), "x6".into(), "x7".into()]),
            written_memory: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::new(),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: None,
    };

    // 1. 零超时预算：链合成立即截断为 Unknown，ChainMetrics 计数精确。
    let mut ctx = ManagedContext::new(Config::for_model());
    let mut rng = ChaCha8Rng::seed_from_u64(42);
    let mut zero_metrics = ChainMetrics::default();
    let zero_out = catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &paths,
        Solvers::Scan(&mut ctx),
        &mut zero_metrics,
        Duration::ZERO,
    );
    assert!(matches!(zero_out, ShadowSynthesizeOutcome::Unknown));
    assert_eq!(zero_metrics.attempts, 1);
    assert_eq!(zero_metrics.synthesized, 0);
    assert_eq!(zero_metrics.parent_ineligible_skips, 0);
    assert_eq!(zero_metrics.step_timeout_skips, 1);
    assert_eq!(zero_metrics.step_unknown_truncations, 1);
    assert_eq!(zero_metrics.step_unsat_truncations, 0);

    // 2. rlimit=1 触发每条候选路径在第一组 hint 即返回 Unknown，直接跳出该路径且准确统计跳过数。
    let mut rlimit_cfg = Config::for_model();
    rlimit_cfg.set_param_value("rlimit", "1");
    let mut rlimit_ctx = ManagedContext::new(rlimit_cfg);
    let mut rlimit_metrics = ChainMetrics::default();
    let rlimit_out = catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &paths,
        Solvers::Scan(&mut rlimit_ctx),
        &mut rlimit_metrics,
        Duration::from_secs(5),
    );
    if let ShadowSynthesizeOutcome::SolverError(err) = &rlimit_out {
        panic!("资源限额被当作内部错误：{err}");
    }
    assert!(matches!(rlimit_out, ShadowSynthesizeOutcome::Unknown));
    assert_eq!(rlimit_metrics.attempts, 1);
    assert_eq!(rlimit_metrics.synthesized, 0);
    assert_eq!(rlimit_metrics.parent_ineligible_skips, 0);
    assert_eq!(rlimit_metrics.step_timeout_skips, 3);
    assert_eq!(rlimit_metrics.step_unknown_truncations, 1);
    assert_eq!(rlimit_metrics.step_unsat_truncations, 0);

    // 3. 总预算充足时，八条候选都需要探测。
    let mut wide_paths = Vec::with_capacity(8);
    for i in 0..8 {
        let mut p = paths[i % paths.len()].clone();
        p.signature = 900 + i as u64;
        wide_paths.push(p);
    }
    let wide_catalog = ShadowCatalog::from_paths(&wide_paths, &shared, 1, &isa);
    let mut wide_metrics = ChainMetrics::default();
    let wide_out = wide_catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &wide_paths,
        Solvers::Scan(&mut rlimit_ctx),
        &mut wide_metrics,
        Duration::from_secs(5),
    );
    assert!(matches!(wide_out, ShadowSynthesizeOutcome::Unknown));
    assert_eq!(wide_metrics.attempts, 1);
    assert_eq!(wide_metrics.synthesized, 0);
    assert_eq!(wide_metrics.parent_ineligible_skips, 0);
    assert_eq!(wide_metrics.step_timeout_skips, 8);
    assert_eq!(wide_metrics.step_unknown_truncations, 1);
    assert_eq!(wide_metrics.step_unsat_truncations, 0);

    // 前六条的单次查询预算耗尽，第七条用正常预算实际求解。
    chain::TEST_STEP_BUDGETS.replace(vec![Duration::ZERO; 6]);
    let mut seventh = ChainMetrics::default();
    let result = wide_catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &wide_paths,
        Solvers::Scan(&mut ctx),
        &mut seventh,
        Duration::from_secs(5),
    );
    assert!(matches!(result, ShadowSynthesizeOutcome::Synthesized(..)));
    assert_eq!(seventh.step_timeout_skips, 6);
    assert_eq!(seventh.synthesized, 1);
    assert_eq!(seventh.step_unknown_truncations, 0);

    // 4. 早陷入父本（非顺序退休）必须记录 parent_ineligible_skips 且不进入求解。
    parent.result = json!({"ctor": "Retire_Fail", "value": {"unit": true}});
    let mut trap_metrics = ChainMetrics::default();
    let trap_out = catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &paths,
        Solvers::Scan(&mut ctx),
        &mut trap_metrics,
        Duration::from_secs(5),
    );
    assert!(matches!(trap_out, ShadowSynthesizeOutcome::NoCandidate));
    assert_eq!(trap_metrics.attempts, 1);
    assert_eq!(trap_metrics.synthesized, 0);
    assert_eq!(trap_metrics.parent_ineligible_skips, 1);
    assert_eq!(trap_metrics.step_timeout_skips, 0);
    assert_eq!(trap_metrics.step_unknown_truncations, 0);
}

#[test]
fn 前向链式单步求解对混合退休与异常路径优先产出退休样本() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let intern = |symtab: &mut Symtab<'static>, raw: &str| {
        let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
        symtab.intern(encoded)
    };
    let ctor_retire = intern(&mut symtab, "Retire_Success");
    let ctor_trap = intern(&mut symtab, "Memory_Exception");
    intern(&mut symtab, "PC");
    intern(&mut symtab, "nextPC");
    let shared = SharedState::<B64>::empty(symtab);
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let ctx = Context::new(Config::new());

    // Path 0: addi x5, x1, 0x10（顺序退休）
    let step0_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x5 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let res = solver.define_const(
            Exp::Bvadd(Box::new(Exp::Var(x1)), Box::new(Exp::Bits64(B64::new(0x10, 64)))),
            SourceLoc::unknown(),
        );
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0100_8293, 32))),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
            ("x5".into(), Val::Symbolic(x5)),
        ]);
        let mut post = pre.clone();
        post.insert("x5".into(), Val::Symbolic(res));
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zADD_X5".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x1".into(), Exp::Bool(false)),
                    ("x5".into(), Exp::Bool(true)),
                ]),
            },
            records: Vec::new().into(),
            signature: 401,
            pure_definitions: Vec::new(),
        }
    };

    // Path 1: 混合结果驻留路径：
    // 无约束自由变量 offset 默认取 0 -> retire_ok == false -> Memory_Exception（编码 0x0002_a303）；
    // 加入软退休偏好后约束 retire_ok == true -> offset == 4 -> Retire_Success（编码 0x0042_a303）。
    let mixed_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x5 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let choose_retire = solver.declare_const(Ty::BitVec(1), SourceLoc::unknown());
        let retire_ok = solver.define_const(
            Exp::Eq(Box::new(Exp::Var(choose_retire)), Box::new(Exp::Bits64(B64::new(1, 1)))),
            SourceLoc::unknown(),
        );
        let enc = solver.define_const(
            Exp::Ite(
                Box::new(Exp::Var(retire_ok)),
                Box::new(Exp::Bits64(B64::new(0x0042_a303, 32))), // lw x6, 4(x5)
                Box::new(Exp::Bits64(B64::new(0x0002_a303, 32))), // lw x6, 0(x5)
            ),
            SourceLoc::unknown(),
        );
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Symbolic(enc)),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
            ("x5".into(), Val::Symbolic(x5)),
        ]);
        let post = pre.clone();
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zMIXED".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Guarded(
                    retire_ok,
                    Box::new((Val::Ctor(ctor_retire, Box::new(Val::Unit)), Val::Ctor(ctor_trap, Box::new(Val::Unit)))),
                ),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x1".into(), Exp::Bool(false)),
                    ("x5".into(), Exp::Bool(false)),
                ]),
            },
            records: Vec::new().into(),
            signature: 402,
            pure_definitions: Vec::new(),
        }
    };

    let synth_paths = vec![mixed_path.clone()];
    let all_paths = vec![step0_path, mixed_path];
    let catalog = ShadowCatalog::from_paths(&synth_paths, &shared, 1, &isa);
    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let parent = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 40,
        mode: "fork".into(),
        path_signature: 401,
        clause_id: "zADD_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x110)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::from(["x5".into()]),
            preserved_registers: BTreeSet::from(["x1".into()]),
            written_memory: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::new(),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: None,
    };

    let mut mctx = ManagedContext::new(Config::for_model());
    let mut rng = ChaCha8Rng::seed_from_u64(11);
    let mut metrics = ChainMetrics::default();
    let cfg = ShadowGrowthConfig { initial_chain_len: 2, max_chain_len: 2, ..Default::default() };
    let (mut child, spec, _, stats) = match catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &synth_paths,
        Solvers::Scan(&mut mctx),
        &mut metrics,
        Duration::from_secs(5),
    ) {
        ShadowSynthesizeOutcome::Synthesized(c, s, r, st) => (c, s, r, st),
        _ => panic!("混合路径应优先解出退休链步"),
    };

    assert_eq!(spec.chained_suffix, vec![0x0042_a303u32.to_le_bytes().to_vec()]);
    assert_eq!(stats["chain_len"], 2);
    assert_eq!(stats["terminated_reason"], serde_json::Value::Null);
    assert_eq!(metrics.trap_terminations, 0);
    assert_eq!(metrics.length_hist, BTreeMap::from([(2, 1)]));
    assert_eq!(child.result, json!({"ctor": "Retire_Success", "value": {"unit": true}}));

    child.shadow = Some(spec);
    let (proved, _) = prove_chain(&child, &all_paths, &shared, &target, &isa, None).unwrap().unwrap();
    assert_eq!(proved.sample.result, json!({"ctor": "Retire_Success", "value": {"unit": true}}));
}

#[test]
fn 前向链式单步求解在退休臂不可满足时回落无约束产出异常终止步() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let intern = |symtab: &mut Symtab<'static>, raw: &str| {
        let encoded: &'static str = Box::leak(zencode::encode(raw).into_boxed_str());
        symtab.intern(encoded)
    };
    let ctor_retire = intern(&mut symtab, "Retire_Success");
    let ctor_trap = intern(&mut symtab, "Memory_Exception");
    intern(&mut symtab, "PC");
    intern(&mut symtab, "nextPC");
    let shared = SharedState::<B64>::empty(symtab);
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let ctx = Context::new(Config::new());

    // Path 0: addi x5, x1, 0x10（顺序退休，后态 x5 == 0x110）
    let step0_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x5 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let res = solver.define_const(
            Exp::Bvadd(Box::new(Exp::Var(x1)), Box::new(Exp::Bits64(B64::new(0x10, 64)))),
            SourceLoc::unknown(),
        );
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0100_8293, 32))),
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
            ("x5".into(), Val::Symbolic(x5)),
        ]);
        let mut post = pre.clone();
        post.insert("x5".into(), Val::Symbolic(res));
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zADD_X5".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x1".into(), Exp::Bool(false)),
                    ("x5".into(), Exp::Bool(true)),
                ]),
            },
            records: Vec::new().into(),
            signature: 411,
            pure_definitions: Vec::new(),
        }
    };

    // Path 1: 含 Retire_Success / Memory_Exception 守卫臂，但退休臂要求 x5 == 0x220，
    // 在第 1 步后态 x5 == 0x110 下退休臂 UNSAT，必须回落无约束求解产出 Memory_Exception。
    let unsat_retire_path = {
        let mut solver = Solver::<B64>::new(&ctx);
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x5 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let retire_ok = solver.define_const(
            Exp::Eq(Box::new(Exp::Var(x5)), Box::new(Exp::Bits64(B64::new(0x220, 64)))),
            SourceLoc::unknown(),
        );
        let pre = BTreeMap::from([
            ("$encoding".into(), Val::Bits(B64::new(0x0002_a303, 32))), // lw x6, 0(x5)
            ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
            ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
            ("x1".into(), Val::Symbolic(x1)),
            ("x5".into(), Val::Symbolic(x5)),
        ]);
        let post = pre.clone();
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "zMIXED_UNSAT_RETIRE".into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Guarded(
                    retire_ok,
                    Box::new((Val::Ctor(ctor_retire, Box::new(Val::Unit)), Val::Ctor(ctor_trap, Box::new(Val::Unit)))),
                ),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("x1".into(), Exp::Bool(false)),
                    ("x5".into(), Exp::Bool(false)),
                ]),
            },
            records: Vec::new().into(),
            signature: 412,
            pure_definitions: Vec::new(),
        }
    };

    let synth_paths = vec![unsat_retire_path.clone()];
    let all_paths = vec![step0_path, unsat_retire_path];
    let catalog = ShadowCatalog::from_paths(&synth_paths, &shared, 1, &isa);
    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let parent = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 41,
        mode: "fork".into(),
        path_signature: 411,
        clause_id: "zADD_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x110)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::from(["x5".into()]),
            preserved_registers: BTreeSet::from(["x1".into()]),
            written_memory: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::new(),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: None,
    };

    let mut mctx = ManagedContext::new(Config::for_model());
    let mut rng = ChaCha8Rng::seed_from_u64(13);
    let mut metrics = ChainMetrics::default();
    let cfg = ShadowGrowthConfig { initial_chain_len: 4, max_chain_len: 4, ..Default::default() };
    let (mut child, spec, _, stats) = match catalog.synthesize_chained_sequence(
        &parent,
        0,
        cfg,
        &target,
        &shared,
        &isa,
        &mut rng,
        &synth_paths,
        Solvers::Scan(&mut mctx),
        &mut metrics,
        Duration::from_secs(5),
    ) {
        ShadowSynthesizeOutcome::Synthesized(c, s, r, st) => (c, s, r, st),
        _ => panic!("退休臂不可满足时应回落无约束求解产出异常终止步"),
    };

    assert_eq!(spec.chained_suffix, vec![0x0002_a303u32.to_le_bytes().to_vec()]);
    assert_eq!(stats["chain_len"], 2);
    assert_eq!(stats["terminated_reason"], "trap");
    assert_eq!(metrics.trap_terminations, 1);
    assert_eq!(metrics.length_hist, BTreeMap::from([(2, 1)]));
    assert_eq!(child.result, json!({"ctor": "Memory_Exception", "value": {"unit": true}}));

    child.shadow = Some(spec);
    let (proved, _) = prove_chain(&child, &all_paths, &shared, &target, &isa, None).unwrap().unwrap();
    assert_eq!(proved.sample.result, json!({"ctor": "Memory_Exception", "value": {"unit": true}}));
}

#[test]
fn 整链认证复用求解器缓存与冷扫描完全一致并命中缓存() {
    use super::super::classifier::{classify_with, live_clauses, Classification, ResidentView, Solvers, TEST_SCAN};
    use super::super::solver_cache::SolverCache;
    use isla_lib::executor::samples::CertifyOutcome;
    use isla_lib::smt::Context;

    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let (shared, paths) = build_chain_raw_paths();
    let two_paths = paths[..2].to_vec();
    let clauses = live_clauses(&two_paths, &shared, &target);
    let facts = crate::isarch::path_cache::analyze(&two_paths, &mut Default::default()).unwrap();
    let view = ResidentView { paths: &two_paths, facts: &facts, clauses: &clauses, decode_env: None };

    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let chained = Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 1,
        mode: "fork".into(),
        path_signature: 101,
        clause_id: "zADD_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
            ("x6".into(), bits64(0x0)),
            ("x7".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::from([
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1008)),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x110)),
            ("x6".into(), bits64(0x130)),
            ("x7".into(), bits64(0x0)),
        ]),
        checks: isla_lib::executor::samples::ExpectedStateChecks {
            written_registers: BTreeSet::from(["x5".into(), "x6".into()]),
            preserved_registers: BTreeSet::from(["x1".into(), "x7".into()]),
            written_memory: BTreeSet::new(),
            nondeterministic_registers: BTreeSet::new(),
        },
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: Some(ShadowSpec {
            topology: "chained_sequence".into(),
            chained_suffix: vec![0x0202_8313u32.to_le_bytes().to_vec()],
            ..Default::default()
        }),
    };

    let mut managed = ManagedContext::new(Config::for_model());
    let CertifyOutcome::Accepted(scan_proof) = prove_chain_with_steps_and_context(
        &chained,
        false,
        view,
        &shared,
        &target,
        &isa,
        None,
        Solvers::Scan(&mut managed),
    )
    .unwrap() else {
        panic!("冷扫描整链认证应接纳两步 RAW 链");
    };
    assert_eq!(scan_proof.judged.path_signature, 101);
    assert_eq!(scan_proof.judged.guard_vector, "");
    assert_eq!(scan_proof.steps.len(), 2);
    assert_eq!(scan_proof.steps[0].clause_id, "zADD_X5");
    assert_eq!(scan_proof.steps[1].clause_id, "zADD_X6");
    assert_eq!(scan_proof.judged.sample.post_registers["x5"], bits64(0x110));
    assert_eq!(scan_proof.judged.sample.post_registers["x6"], bits64(0x130));
    assert_eq!(scan_proof.judged.sample.post_registers["nextPC"], bits64(0x8000_1008));

    let assert_same_proof = |actual: &super::super::backward::ChainProof| {
        assert_eq!(actual.judged.path_signature, scan_proof.judged.path_signature);
        assert_eq!(actual.judged.guard_vector, scan_proof.judged.guard_vector);
        assert_eq!(
            serde_json::to_value(&actual.judged.sample).unwrap(),
            serde_json::to_value(&scan_proof.judged.sample).unwrap()
        );
        assert_eq!(
            actual.judged.sample.shadow.as_ref().unwrap().chain_certified,
            scan_proof.judged.sample.shadow.as_ref().unwrap().chain_certified
        );
        assert_eq!(serde_json::to_value(&actual.steps).unwrap(), serde_json::to_value(&scan_proof.steps).unwrap());
        assert_eq!(actual.chain_step_classes, scan_proof.chain_step_classes);
    };

    let smt_ctx = Context::new(Config::for_model());
    let mut cache = SolverCache::for_scan();
    TEST_SCAN.set((0, 0, 0));

    let CertifyOutcome::Accepted(cached_first) = prove_chain_with_steps_and_context(
        &chained,
        false,
        view,
        &shared,
        &target,
        &isa,
        None,
        Solvers::Cached(&smt_ctx, &mut cache),
    )
    .unwrap() else {
        panic!("缓存模式首次整链认证应接纳两步 RAW 链");
    };
    assert_same_proof(&cached_first);
    assert_eq!(cache.len(), 2);
    assert_eq!(TEST_SCAN.get(), (2, 2, 2));

    let CertifyOutcome::Accepted(cached_second) = prove_chain_with_steps_and_context(
        &chained,
        false,
        view,
        &shared,
        &target,
        &isa,
        None,
        Solvers::Cached(&smt_ctx, &mut cache),
    )
    .unwrap() else {
        panic!("缓存模式二次整链认证应接纳两步 RAW 链");
    };
    assert_same_proof(&cached_second);
    assert_eq!(cache.len(), 2);
    assert_eq!(TEST_SCAN.get(), (2, 2, 2));

    // classify_with 入口也应直接透传 Solvers::Cached，不重新打开任何求解器。
    let classified = classify_with(
        &chained,
        Classification::Certified,
        view,
        Solvers::Cached(&smt_ctx, &mut cache),
        &shared,
        &target,
        None,
    )
    .unwrap()
    .expect("classify_with 缓存模式整链认证应接纳两步 RAW 链");
    assert_eq!(classified["clause_id"], json!("zADD_X5"));
    assert_eq!(classified["path_signature"], json!(101));
    assert_eq!(classified["guard_vector"], json!(""));
    assert_eq!(cache.len(), 2);
    assert_eq!(TEST_SCAN.get(), (2, 2, 2));
}

#[test]
fn 链式认证通过通用译码消歧消除catch_all非法子句歧义并忠实注入前态寄存器() {
    use super::super::classifier::{live_clauses, DecodeEnv, ResidentView, Solvers};
    use isla_lib::executor::samples::{CertifyOutcome, JudgeReject};

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ir_source = r#"
union zinstruction {
  zADD_X5: %bv32,
  zADD_X6: %bv32,
  zILLEGAL: %bv32
}

union zretire {
  zRetire_Success: %unit,
  zMemory_Exception: %unit
}

register zPC : %bv64
register znextPC : %bv64
register zcfg_enable : %bv1

val zext_decode : (%bv32) -> %union zinstruction
fn zext_decode(zbits) {
  jump @eq(zbits, 0x01008293) goto 4;
  jump @eq(zbits, 0x02028313) goto 6;
  return = zILLEGAL(zbits);
  end;
  return = zADD_X5(zbits);
  end;
  jump @eq(zcfg_enable, 0b1) goto 9;
  return = zILLEGAL(zbits);
  end;
  return = zADD_X6(zbits);
  end;
}
"#;
    let mut symtab = Symtab::new();
    let arch: &'static mut [isla_lib::ir::Def<Name, B64>] = Box::leak(
        isla_lib::ir_parser::IrParser::new()
            .parse(&mut symtab, isla_lib::ir_lexer::new_ir_lexer(ir_source))
            .expect("解析最小有序译码 IR 失败")
            .into_boxed_slice(),
    );
    let type_info = isla_lib::ir::IRTypeInfo::new(arch);
    let config_toml = include_str!("../../../../test/linearize/base.toml").replace("pc = \"pc\"", "pc = \"PC\"");
    let isa_config = isla_lib::config::ISAConfig::parse(&config_toml, None, &symtab, &type_info).unwrap();
    let isla_lib::init::Initialized { regs, lets, mut shared_state } = isla_lib::init::initialize_architecture(
        arch,
        symtab,
        type_info,
        &isa_config,
        isla_lib::ir::AssertionMode::Pessimistic,
        false,
    );

    let ctor_add_x5 = shared_state.symtab.lookup("zADD_X5");
    let ctor_add_x6 = shared_state.symtab.lookup("zADD_X6");
    let ctor_illegal = shared_state.symtab.lookup("zILLEGAL");
    let ctor_retire = shared_state.symtab.lookup("zRetire_Success");
    let ctor_mem_exc = shared_state.symtab.lookup("zMemory_Exception");

    let ctx = Context::new(Config::new());
    let build_step_path = |clause_id: &str,
                           sig: u64,
                           inst_ctor: Name,
                           fixed_enc: Option<u32>,
                           dst: Option<(&str, &str, u64)>,
                           result_ctor: Name|
     -> ResidentPath<B64> {
        let mut solver = Solver::<B64>::new(&ctx);
        let pc = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let next_pc = solver.define_const(
            Exp::Bvadd(Box::new(Exp::Var(pc)), Box::new(Exp::Bits64(B64::new(4, 64)))),
            SourceLoc::unknown(),
        );
        let enc = solver.declare_const(Ty::BitVec(32), SourceLoc::unknown());
        if let Some(word) = fixed_enc {
            solver.assert(Exp::Eq(Box::new(Exp::Var(enc)), Box::new(Exp::Bits64(B64::new(word as u64, 32)))));
        }
        let cfg_enable = solver.declare_const(Ty::BitVec(1), SourceLoc::unknown());
        let x1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x5 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let x6 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let pre = BTreeMap::from([
            ("$instruction".into(), Val::Ctor(inst_ctor, Box::new(Val::Symbolic(enc)))),
            ("$encoding".into(), Val::Symbolic(enc)),
            ("PC".into(), Val::Symbolic(pc)),
            ("nextPC".into(), Val::Symbolic(next_pc)),
            ("cfg_enable".into(), Val::Symbolic(cfg_enable)),
            ("x1".into(), Val::Symbolic(x1)),
            ("x5".into(), Val::Symbolic(x5)),
            ("x6".into(), Val::Symbolic(x6)),
        ]);
        let mut post = BTreeMap::from([
            ("PC".into(), Val::Symbolic(pc)),
            ("nextPC".into(), Val::Symbolic(next_pc)),
            ("cfg_enable".into(), Val::Symbolic(cfg_enable)),
            ("x1".into(), Val::Symbolic(x1)),
            ("x5".into(), Val::Symbolic(x5)),
            ("x6".into(), Val::Symbolic(x6)),
        ]);
        let mut guards = BTreeMap::from([
            ("cfg_enable".into(), Exp::Bool(false)),
            ("x1".into(), Exp::Bool(false)),
            ("x5".into(), Exp::Bool(false)),
            ("x6".into(), Exp::Bool(false)),
        ]);
        if let Some((src_name, dst_name, imm)) = dst {
            let src_sym = match pre[src_name] {
                Val::Symbolic(sym) => sym,
                _ => unreachable!(),
            };
            let sum = solver.define_const(
                Exp::Bvadd(Box::new(Exp::Var(src_sym)), Box::new(Exp::Bits64(B64::new(imm, 64)))),
                SourceLoc::unknown(),
            );
            post.insert(dst_name.into(), Val::Symbolic(sum));
            guards.insert(dst_name.into(), Exp::Bool(true));
        }
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage {
                position: crate::isarch::resident::PathPositionSemantics::Independent,
                ..crate::isarch::resident::ClauseCoverage::complete(1)
            },
            clause_id: clause_id.into(),
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre,
                post,
                result: Val::Ctor(result_ctor, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: guards,
            },
            records: Vec::new().into(),
            signature: sig,
            pure_definitions: Vec::new(),
        }
    };

    let paths = vec![
        build_step_path("zADD_X5", 101, ctor_add_x5, Some(0x0100_8293), Some(("x1", "x5", 0x10)), ctor_retire),
        build_step_path("zADD_X6", 102, ctor_add_x6, Some(0x0202_8313), Some(("x5", "x6", 0x20)), ctor_retire),
        // catch-all ILLEGAL 子句：$encoding 无任何位约束，任意 32 位编码都会在缺少 $instruction 时与其重叠。
        build_step_path("zILLEGAL", 199, ctor_illegal, None, None, ctor_mem_exc),
    ];

    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let clauses = live_clauses(&paths, &shared_state, &target);
    let facts = crate::isarch::path_cache::analyze(&paths, &mut Default::default()).unwrap();
    let view = ResidentView {
        paths: &paths,
        facts: &facts,
        clauses: &clauses,
        decode_env: Some(DecodeEnv { regs: &regs, lets: &lets }),
    };

    let bits64 = |v: u64| json!({"bits": format!("{v:064b}")});
    let mk_chain = |cfg_enable_bit: &str, step2_word: u32| Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 1,
        mode: "fork".into(),
        path_signature: 101,
        clause_id: "zADD_X5".into(),
        class_id: Some(0),
        truncated: false,
        pre_registers: BTreeMap::from([
            ("$instruction".into(), json!({"ctor": "ADD_X5", "value": {"bits": format!("{:032b}", 0x0100_8293u32)}})),
            ("$encoding".into(), json!({"bits": format!("{:032b}", 0x0100_8293u32)})),
            ("PC".into(), bits64(0x8000_1000)),
            ("nextPC".into(), bits64(0x8000_1004)),
            ("cfg_enable".into(), json!({"bits": cfg_enable_bit})),
            ("x1".into(), bits64(0x100)),
            ("x5".into(), bits64(0x0)),
            ("x6".into(), bits64(0x0)),
        ]),
        post_registers: BTreeMap::new(),
        checks: isla_lib::executor::samples::ExpectedStateChecks::default(),
        isa_state: BTreeMap::new(),
        pre_tags: Default::default(),
        post_tags: Default::default(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: "Retire_Success(())".into(),
        shadow: Some(ShadowSpec {
            topology: "chained_sequence".into(),
            chained_suffix: vec![step2_word.to_le_bytes().to_vec()],
            ..Default::default()
        }),
    };

    let mut managed = ManagedContext::new(Config::for_model());

    // 1. 合法 Step 2 编码（0x0202_8313）+ cfg_enable=1：精准译码为 ADD_X6，通过认证而非 AmbiguousCrossPath。
    let valid_chain = mk_chain("1", 0x0202_8313);
    let valid_outcome = prove_chain_with_steps_and_context(
        &valid_chain,
        false,
        view,
        &shared_state,
        &target,
        &isa,
        None,
        Solvers::Scan(&mut managed),
    )
    .unwrap();
    let valid_proof = match valid_outcome {
        CertifyOutcome::Accepted(proof) => proof,
        CertifyOutcome::Rejected(r) => panic!("合法 Step 2 应接纳，实际 Rejected({r:?})"),
        CertifyOutcome::Unknown(u) => panic!("合法 Step 2 应接纳，实际 Unknown({u:?})"),
    };
    assert_eq!(valid_proof.steps.len(), 2);
    assert_eq!(valid_proof.steps[0].clause_id, "zADD_X5");
    assert_eq!(valid_proof.steps[1].clause_id, "zADD_X6");
    assert_eq!(valid_proof.judged.sample.post_registers["x5"], bits64(0x110));
    assert_eq!(valid_proof.judged.sample.post_registers["x6"], bits64(0x130));
    assert_eq!(valid_proof.judged.sample.result, json!({"ctor": "Retire_Success", "value": {"unit": true}}));

    // 2. 真正非法 Step 2 编码（0x0000_0003，32 位指令长度但不匹配任何合法指令）：精准译码为 ILLEGAL，命中 zILLEGAL 子句并接纳。
    let illegal_chain = mk_chain("1", 0x0000_0003);
    let illegal_proof = match prove_chain_with_steps_and_context(
        &illegal_chain,
        false,
        view,
        &shared_state,
        &target,
        &isa,
        None,
        Solvers::Scan(&mut managed),
    )
    .unwrap()
    {
        CertifyOutcome::Accepted(proof) => proof,
        CertifyOutcome::Rejected(r) => panic!("真正非法 Step 2 编码应接纳，实际 Rejected({r:?})"),
        CertifyOutcome::Unknown(u) => panic!("真正非法 Step 2 编码应接纳，实际 Unknown({u:?})"),
    };
    assert_eq!(illegal_proof.steps.len(), 2);
    assert_eq!(illegal_proof.steps[0].clause_id, "zADD_X5");
    assert_eq!(illegal_proof.steps[1].clause_id, "zILLEGAL");
    assert_eq!(illegal_proof.judged.sample.post_registers["x5"], bits64(0x110));
    assert_eq!(illegal_proof.judged.sample.post_registers["x6"], bits64(0x0));
    assert_eq!(illegal_proof.judged.sample.result, json!({"ctor": "Memory_Exception", "value": {"unit": true}}));

    // 3. 前态控制寄存器 cfg_enable=0 改变译码结果：同一编码 0x0202_8313 应译码为 ILLEGAL 而非 ADD_X6。
    let gated_chain = mk_chain("0", 0x0202_8313);
    let gated_proof = match prove_chain_with_steps_and_context(
        &gated_chain,
        false,
        view,
        &shared_state,
        &target,
        &isa,
        None,
        Solvers::Scan(&mut managed),
    )
    .unwrap()
    {
        CertifyOutcome::Accepted(proof) => proof,
        CertifyOutcome::Rejected(r) => panic!("cfg_enable=0 时 0x0202_8313 应接纳，实际 Rejected({r:?})"),
        CertifyOutcome::Unknown(u) => panic!("cfg_enable=0 时 0x0202_8313 应接纳，实际 Unknown({u:?})"),
    };
    assert_eq!(gated_proof.steps.len(), 2);
    assert_eq!(gated_proof.steps[0].clause_id, "zADD_X5");
    assert_eq!(gated_proof.steps[1].clause_id, "zILLEGAL");
    assert_eq!(gated_proof.judged.sample.result, json!({"ctor": "Memory_Exception", "value": {"unit": true}}));

    // 4. 负对照：当 shared_state.functions 不含 codec.decoder 时不 panic、回退原行为（触发 AmbiguousCrossPath）。
    let decoder_id = shared_state.symtab.lookup("zext_decode");
    shared_state.functions.remove(&decoder_id);
    let without_decoder = prove_chain_with_steps_and_context(
        &valid_chain,
        false,
        view,
        &shared_state,
        &target,
        &isa,
        None,
        Solvers::Scan(&mut managed),
    )
    .unwrap();
    assert!(
        matches!(without_decoder, CertifyOutcome::Rejected(JudgeReject::AmbiguousCrossPath)),
        "无 codec.decoder 时应保持原行为并暴露 zADD_X6 与 zILLEGAL 的跨路径歧义"
    );
}

#[test]
fn classify_materialize_query_maps_interruptible_timeout_to_unknown() {
    use isla_lib::error::{ExecError, SmtError, Z3QueryFailure, Z3Timeout};
    let loc = SourceLoc::unknown();
    let failure = || Z3QueryFailure {
        reason: "rlimit".into(),
        source_loc: loc,
        purpose: "test",
        wall: Duration::ZERO,
        limit: None,
    };
    for query in [
        Ok(None),
        Err(ExecError::Unproven(SmtError::DeferredQuery { source_loc: loc, purpose: "interruptible_timeout" })),
        Err(ExecError::Smt(SmtError::DeferredQuery { source_loc: loc, purpose: "interruptible_timeout" })),
        Err(ExecError::Unproven(SmtError::Z3ResourceExhausted(failure()))),
        Err(ExecError::Smt(SmtError::Z3ResourceExhausted(failure()))),
        Err(ExecError::Unproven(SmtError::Z3Timeout(Z3Timeout::Native(failure())))),
        Err(ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Native(failure())))),
        Err(ExecError::Unproven(SmtError::Z3Unknown(failure()))),
        Err(ExecError::Smt(SmtError::Z3Unknown(failure()))),
    ] {
        assert!(matches!(classify_materialize_query(query), MaterializeOutcome::Unknown));
    }
    assert!(matches!(classify_materialize_query(Err(ExecError::ProgramStopped)), MaterializeOutcome::Cancelled));
    assert!(matches!(
        classify_materialize_query(Err(ExecError::Type("unexpected".into(), loc))),
        MaterializeOutcome::SolverError(_)
    ));
}

#[test]
fn extract_encoding_bytes_timeout_propagates_to_unknown_and_recovers_on_retry() {
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (shared, paths) = build_fixture_paths();
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    let mut managed = ManagedContext::new(Config::for_model());

    // 1. 直接在同一 solver 上验证 materialize_on_solver 超时后事务深度立即归零，并可复用同一 solver 重试成功。
    managed.with_isolated_solver(&paths[0].checkpoint, |solver| {
        TEST_EXPIRE_EXTRACT_TIMEOUT.set(true);
        let timed_out = materialize_on_solver(&paths[0].path, solver, &[], None, &isa, Duration::from_secs(5));
        assert!(matches!(timed_out, MaterializeOutcome::Unknown));
        assert_eq!(solver.transaction_depth(), 0);

        let recovered = materialize_on_solver(&paths[0].path, solver, &[], None, &isa, Duration::from_secs(5));
        assert!(matches!(recovered, MaterializeOutcome::Sat(_)));
        assert_eq!(solver.transaction_depth(), 0);
    });

    // 2. 经生产 materialize_node 路径验证未决结果不污染缓存，恢复预算后重试成功。
    TEST_EXPIRE_EXTRACT_TIMEOUT.set(true);
    let first = managed.with_context(|smt_ctx| {
        catalog.materialize_node(
            0,
            &[Some("x1"), Some("x2")],
            Some("x3"),
            &[],
            0,
            &isa,
            &mut ChaCha8Rng::seed_from_u64(42),
            &paths,
            smt_ctx,
            Duration::from_secs(5),
        )
    });
    assert!(matches!(first, NodeOutcome::Unknown));
    assert!(catalog.encoding_cache.lock().unwrap().is_empty());

    let retry = managed.with_context(|smt_ctx| {
        catalog.materialize_node(
            0,
            &[Some("x1"), Some("x2")],
            Some("x3"),
            &[],
            0,
            &isa,
            &mut ChaCha8Rng::seed_from_u64(42),
            &paths,
            smt_ctx,
            Duration::from_secs(5),
        )
    });
    assert!(matches!(retry, NodeOutcome::Ready(_)));
    assert_eq!(catalog.encoding_cache.lock().unwrap().len(), 1);
}
