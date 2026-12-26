use super::super::solver_cache::SolverCache;
use super::{solve_mutation, Attempt, MutationMiss};
use crate::isarch::{
    isa::Isa,
    resident::ResidentPath,
    samples::{self, ReplayPlan},
    target::Target,
};
use isla_lib::{
    bitvector::BV,
    executor::samples::Sample,
    ir::SharedState,
    smt::{smtlib::Exp, Context, Model, Solver, Sym},
};
use std::time::{Duration, Instant};

pub(super) struct LazySolver<'ctx, B: BV> {
    solver: Solver<'ctx, B>,
    replay: ReplayPlan,
    idle: Option<Exp<Sym>>,
    retire_cond: Option<Exp<Sym>>,
    sparse_mem_prefs: Option<Vec<Exp<Sym>>>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lazy_prestate<'ctx, B: BV>(
    cache: &mut SolverCache<LazySolver<'ctx, B>>,
    ctx: &'ctx Context,
    resident: &ResidentPath<B>,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    isa: Option<&dyn Isa>,
    seed: u64,
    sample_id: u64,
    timeout: Duration,
    is_retry: bool,
) -> Attempt<Sample, ()> {
    let path = &resident.path;
    let deadline = Instant::now() + timeout;
    solve_mutation(deadline, || {
        cache.with(
            (&resident.clause_id, resident.signature),
            || {
                let mut solver =
                    Solver::try_from_randomized_witness_checkpoint(ctx, resident.checkpoint.clone(), seed)?;
                samples::bind_payload(path, target, &mut solver);
                let replay = target.bind_replay(&[path], Default::default(), shared, &mut solver)?;
                let idle = samples::idle_preference(path, target, shared, &solver);
                // 仅在路径同时包含可退休臂与异常臂（退休条件非布尔常量）时记录退休条件，
                // 纯退休或纯异常路径不增加任何额外子事务与 SMT 查询。
                let retire_cond = match isa {
                    Some(isa) => match samples::retirement(&path.result, shared, isa, &mut solver)? {
                        Exp::Bool(_) => None,
                        cond => Some(cond),
                    },
                    None => None,
                };
                let sparse_mem_prefs = (!is_retry)
                    .then(|| samples::sparse_memory_preferences(&[path], &replay, &mut solver))
                    .transpose()?;
                Ok(LazySolver { solver, replay, idle, retire_cond, sparse_mem_prefs })
            },
            |LazySolver { solver, replay, idle, retire_cond, sparse_mem_prefs }| {
                solver.reseed_randomized_witness(seed);
                // 首次预算已超时的重试直接跳过软偏好，把整段重试预算留给退休臂与裸求解；
                // 若缓存项在重试时创建且后续由非重试路径命中，则按需惰性构造一次。
                let active_sparse_prefs: &[Exp<Sym>] = if is_retry {
                    &[]
                } else {
                    if sparse_mem_prefs.is_none() {
                        *sparse_mem_prefs = Some(samples::sparse_memory_preferences(&[path], replay, solver)?);
                    }
                    sparse_mem_prefs.as_deref().unwrap()
                };
                // 命中的闲置偏好会提交到外层事务。求解模型与回放输入都必须在回滚前读取。
                let tx = solver.start_transaction();
                let mut retire_tx = None;
                let result = (|| {
                    let sat = if let Some(cond) = retire_cond {
                        retire_tx = Some(solver.start_transaction());
                        solver.assert(cond.clone());
                        let now = Instant::now();
                        let retire_deadline = now + deadline.saturating_duration_since(now) / 2;
                        let retire_sat = isla_lib::smt::with_interruptible_query_until(retire_deadline, || {
                            samples::check_sat_with_sparse_preference(
                                solver,
                                idle,
                                active_sparse_prefs,
                                Some(retire_deadline),
                            )
                            .map(Some)
                        })?;
                        if matches!(retire_sat, Some(true)) {
                            true
                        } else {
                            solver.rollback_transaction(retire_tx.take().unwrap());
                            samples::check_sat_with_sparse_preference(
                                solver,
                                idle,
                                active_sparse_prefs,
                                Some(deadline),
                            )?
                        }
                    } else {
                        samples::check_sat_with_sparse_preference(solver, idle, active_sparse_prefs, Some(deadline))?
                    };
                    if !sat {
                        return Ok(Err(MutationMiss::Exhausted(())));
                    }
                    let mut model = Model::new(solver);
                    model.set_complete_model(true);
                    let mode = if resident.records.is_empty() { "fork" } else { "merge" };
                    let mut sample = path.materialize(&mut model, shared, mode, resident.signature, None)?;
                    replay.concretize(&mut sample, &mut model)?;
                    sample.clause_id.clone_from(&resident.clause_id);
                    sample.isa_state = samples::isa_state(target, &sample, &mut model, shared)?;
                    sample.path_signature = 0;
                    sample.class_id = None;
                    sample.post_registers.clear();
                    sample.post_tags.clear();
                    sample.result = serde_json::Value::Null;
                    sample.ret_val.clear();
                    sample.sample_id = sample_id;
                    Ok(Ok(sample))
                })();
                if let Some(inner) = retire_tx {
                    solver.rollback_transaction(inner);
                }
                solver.rollback_transaction(tx);
                result
            },
            |outcome| !matches!(outcome, Err(MutationMiss::Unknown(_))),
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isarch::{
        isa::riscv::Riscv64Isa,
        resident::{ClauseCoverage, ResidentPath},
        target::RV64,
    };
    use isla_lib::{
        bitvector::b64::B64,
        executor::samples::{SamplePath, Terminal},
        ir::{Symtab, Val},
        smt::{
            checkpoint,
            smtlib::{bits64, Exp, Ty},
            Config, Context, Event, Solver,
        },
        source_loc::SourceLoc,
    };
    use serde_json::json;

    #[test]
    fn lazy_prestate_混合路径优先产出可退休样本且纯异常路径正常产出() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let shared = SharedState::<B64>::empty(Symtab::new());
        let target = RV64::default();
        let isa = Riscv64Isa::new();
        let ctx = Context::new(Config::for_model());
        let info = SourceLoc::unknown();

        // 1. 混合路径（退休臂可满足）：g <-> (x == 0b1111)，result = Guarded(g, Unit, false)。
        // 无论随机种子取何值，均必须优先命中可退休臂（g = true, x = 1111）。
        let mixed_retirable = {
            let mut solver = Solver::<B64>::new(&ctx);
            let x = solver.declare_bitvector(4, info);
            let g = solver.declare_const(Ty::Bool, info);
            solver.assert_eq(Exp::Var(g), Exp::Eq(Box::new(Exp::Var(x)), Box::new(bits64(0b1111, 4))));
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "mixed_retirable".into(),
                signature: 1,
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre: [("x".into(), Val::Symbolic(x)), ("g".into(), Val::Symbolic(g))].into(),
                    post: Default::default(),
                    result: Val::Guarded(g, Box::new((Val::Unit, Val::Bool(false)))),
                    memory: Vec::new(),
                    memory_guards: Default::default(),
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: Vec::new(),
            }
        };

        // 2. 混合路径（退休臂不可满足）：同样含 Guarded(g, Unit, false)，但路径约束限定 x == 0b0000，
        // 退休子事务 UNSAT 后必须回滚并在外层事务正常产出异常臂样本（g = false, x = 0000）。
        let mixed_trap_only = {
            let mut solver = Solver::<B64>::new(&ctx);
            let x = solver.declare_bitvector(4, info);
            let g = solver.declare_const(Ty::Bool, info);
            solver.assert_eq(Exp::Var(g), Exp::Eq(Box::new(Exp::Var(x)), Box::new(bits64(0b1111, 4))));
            solver.assert_eq(Exp::Var(x), bits64(0b0000, 4));
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "mixed_trap_only".into(),
                signature: 2,
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre: [("x".into(), Val::Symbolic(x)), ("g".into(), Val::Symbolic(g))].into(),
                    post: Default::default(),
                    result: Val::Guarded(g, Box::new((Val::Unit, Val::Bool(false)))),
                    memory: Vec::new(),
                    memory_guards: Default::default(),
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: Vec::new(),
            }
        };

        // 3. 纯异常路径（result 为常量 false）：retire_cond 为常量 false，不创建退休子事务，正常产出样本。
        let pure_trap = {
            let mut solver = Solver::<B64>::new(&ctx);
            let x = solver.declare_bitvector(4, info);
            solver.assert_eq(Exp::Var(x), bits64(0b0101, 4));
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "pure_trap".into(),
                signature: 3,
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre: [("x".into(), Val::Symbolic(x))].into(),
                    post: Default::default(),
                    result: Val::Bool(false),
                    memory: Vec::new(),
                    memory_guards: Default::default(),
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: Vec::new(),
            }
        };

        let mut cache = SolverCache::new(8);
        for seed in 0..8u64 {
            match lazy_prestate(
                &mut cache,
                &ctx,
                &mixed_retirable,
                &shared,
                &target,
                Some(&isa),
                seed,
                100 + seed,
                Duration::from_secs(5),
                false,
            ) {
                Attempt::Generated(sample) => {
                    assert_eq!(sample.pre_registers.get("g"), Some(&json!({"bool": true})));
                    assert_eq!(sample.pre_registers.get("x"), Some(&json!({"bits": "1111"})));
                    assert_eq!(sample.sample_id, 100 + seed);
                }
                _ => panic!("混合可退休路径 seed={seed} 必须产出可退休样本"),
            }
        }

        match lazy_prestate(
            &mut cache,
            &ctx,
            &mixed_trap_only,
            &shared,
            &target,
            Some(&isa),
            1,
            200,
            Duration::from_secs(5),
            false,
        ) {
            Attempt::Generated(sample) => {
                assert_eq!(sample.pre_registers.get("g"), Some(&json!({"bool": false})));
                assert_eq!(sample.pre_registers.get("x"), Some(&json!({"bits": "0000"})));
                assert_eq!(sample.sample_id, 200);
            }
            _ => panic!("退休臂 UNSAT 的混合路径必须正常回退产出异常样本"),
        }

        match lazy_prestate(
            &mut cache,
            &ctx,
            &pure_trap,
            &shared,
            &target,
            Some(&isa),
            2,
            300,
            Duration::from_secs(5),
            false,
        ) {
            Attempt::Generated(sample) => {
                assert_eq!(sample.pre_registers.get("x"), Some(&json!({"bits": "0101"})));
                assert_eq!(sample.sample_id, 300);
            }
            _ => panic!("纯异常路径必须正常产出异常样本"),
        }
    }

    #[test]
    fn lazy_prestate_退休子事务超时回滚后外层无退休约束正常产出样本() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let shared = SharedState::<B64>::empty(Symtab::new());
        let target = RV64::default();
        let isa = Riscv64Isa::new();
        let ctx = Context::new(Config::for_model());
        let info = SourceLoc::unknown();

        // 退休臂 (g = true) 要求 64-bit 素数 (2^64 - 59) 的非平凡因数分解，bit-blast 仅数毫秒但求解必然超时；
        // g 由多个自由布尔变量合取构成，回滚 retire_tx 后外层无退休约束可将 g 置 false 迅速解出合法样本。
        let mixed_retire_timeout = {
            let mut solver = Solver::<B64>::new(&ctx);
            let x = solver.declare_bitvector(4, info);
            let g = solver.declare_const(Ty::Bool, info);
            let flags: Vec<_> = (0..16).map(|_| solver.declare_const(Ty::Bool, info)).collect();
            let all_flags =
                flags.into_iter().map(Exp::Var).reduce(|acc, flag| Exp::And(Box::new(acc), Box::new(flag))).unwrap();
            solver.assert_eq(Exp::Var(g), all_flags);
            let a = solver.declare_bitvector(64, info);
            let b = solver.declare_bitvector(64, info);
            let one = bits64(1, 64);
            let prime = bits64(0xffff_ffff_ffff_ffc5, 64);
            let hard = Exp::And(
                Box::new(Exp::Bvugt(Box::new(Exp::Var(a)), Box::new(one.clone()))),
                Box::new(Exp::And(
                    Box::new(Exp::Bvugt(Box::new(Exp::Var(b)), Box::new(one))),
                    Box::new(Exp::Eq(
                        Box::new(Exp::Bvmul(Box::new(Exp::Var(a)), Box::new(Exp::Var(b)))),
                        Box::new(prime),
                    )),
                )),
            );
            solver.assert(Exp::Or(Box::new(Exp::Not(Box::new(Exp::Var(g)))), Box::new(hard)));
            solver.assert_eq(Exp::Var(x), bits64(0b1010, 4));
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "mixed_retire_timeout".into(),
                signature: 4,
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre: [("x".into(), Val::Symbolic(x)), ("g".into(), Val::Symbolic(g))].into(),
                    post: Default::default(),
                    result: Val::Guarded(g, Box::new((Val::Unit, Val::Bool(false)))),
                    memory: Vec::new(),
                    memory_guards: Default::default(),
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: Vec::new(),
            }
        };

        let mut cache = SolverCache::new(8);
        match lazy_prestate(
            &mut cache,
            &ctx,
            &mixed_retire_timeout,
            &shared,
            &target,
            Some(&isa),
            7,
            400,
            Duration::from_millis(400),
            false,
        ) {
            Attempt::Generated(sample) => {
                assert_eq!(sample.pre_registers.get("g"), Some(&json!({"bool": false})));
                assert_eq!(sample.pre_registers.get("x"), Some(&json!({"bits": "1010"})));
                assert_eq!(sample.sample_id, 400);
            }
            Attempt::ProvenExhausted(()) => panic!("意外返回 ProvenExhausted"),
            Attempt::Deferred => panic!("意外返回 Deferred（外层无退休约束未能在剩余预算内解出）"),
            Attempt::Stopped => panic!("意外返回 Stopped"),
        }
    }

    #[test]
    fn lazy_prestate_稀疏内存见证剔除必激活守卫并剪除可选重型分支() {
        use isla_lib::smt::{ReadOpts, WriteOpts};
        use std::collections::{BTreeMap, BTreeSet};

        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let shared = SharedState::<B64>::empty(Symtab::new());
        let target = RV64::default();
        let isa = Riscv64Isa::new();
        let ctx = Context::new(Config::for_model());
        let info = SourceLoc::unknown();

        // 模拟多访存退休路径：
        // - 退休臂 (g_ret = true) 串行要求两项条件数据访存 g_req2 -> g_req 必须激活；
        // - 另有可选条件重型访存 g_opt 为 32 个自由布尔变量的析取（无偏好随机相位以 1 - 2^-32 概率命中 true），
        //   且 g_opt = true 时绑定 64-bit 素数 (2^64 - 59) 的非平凡因数分解（必超时）；
        // - 稀疏内存见证通过 unsat_core 精确剥离 !g_req 与 !g_req2、保留 !g_opt，毫秒级产出完整认证样本。
        let sparse_retirable = {
            let mut solver = Solver::<B64>::new(&ctx);
            let g_ret = solver.declare_const(Ty::Bool, info);
            let g_req = solver.declare_const(Ty::Bool, info);
            let g_req2 = solver.declare_const(Ty::Bool, info);
            let g_opt = solver.declare_const(Ty::Bool, info);
            let write_ok = solver.declare_const(Ty::Bool, info);
            let read_val = solver.declare_bitvector(32, info);
            let write_val = solver.declare_bitvector(32, info);
            let opt_val = solver.declare_bitvector(64, info);

            solver.assert(Exp::Var(write_ok));
            solver.assert(Exp::Or(Box::new(Exp::Not(Box::new(Exp::Var(g_ret)))), Box::new(Exp::Var(g_req2))));
            solver.assert(Exp::Or(Box::new(Exp::Not(Box::new(Exp::Var(g_req2)))), Box::new(Exp::Var(g_req))));
            solver.assert_eq(Exp::Var(read_val), bits64(0x1122_3344, 32));
            solver.assert_eq(Exp::Var(write_val), bits64(0x5566_7788, 32));

            let opt_flags: Vec<_> = (0..32).map(|_| solver.declare_const(Ty::Bool, info)).collect();
            let any_opt_flag =
                opt_flags.into_iter().map(Exp::Var).reduce(|acc, flag| Exp::Or(Box::new(acc), Box::new(flag))).unwrap();
            solver.assert_eq(Exp::Var(g_opt), any_opt_flag);

            let a = solver.declare_bitvector(64, info);
            let b = solver.declare_bitvector(64, info);
            let one = bits64(1, 64);
            let prime = bits64(0xffff_ffff_ffff_ffc5, 64);
            let hard = Exp::And(
                Box::new(Exp::Bvugt(Box::new(Exp::Var(a)), Box::new(one.clone()))),
                Box::new(Exp::And(
                    Box::new(Exp::Bvugt(Box::new(Exp::Var(b)), Box::new(one))),
                    Box::new(Exp::Eq(
                        Box::new(Exp::Bvmul(Box::new(Exp::Var(a)), Box::new(Exp::Var(b)))),
                        Box::new(prime),
                    )),
                )),
            );
            solver.assert(Exp::Or(Box::new(Exp::Not(Box::new(Exp::Var(g_opt)))), Box::new(hard)));

            let memory = vec![
                Event::ReadMem {
                    value: Val::Symbolic(read_val),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x8000_0010, 64)),
                    bytes: 4,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                },
                Event::WriteMem {
                    value: write_ok,
                    write_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x8000_0020, 64)),
                    data: Val::Symbolic(write_val),
                    bytes: 4,
                    tag_value: None,
                    opts: WriteOpts::default(),
                    region: "ram",
                },
                Event::ReadMem {
                    value: Val::Symbolic(opt_val),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x8000_1000, 64)),
                    bytes: 8,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                },
            ];
            let memory_guards = BTreeMap::from([(0, Exp::Var(g_req)), (1, Exp::Var(g_req2)), (2, Exp::Var(g_opt))]);

            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "sparse_retirable".into(),
                signature: 501,
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre: [
                        ("g_ret".into(), Val::Symbolic(g_ret)),
                        ("g_req".into(), Val::Symbolic(g_req)),
                        ("g_req2".into(), Val::Symbolic(g_req2)),
                        ("g_opt".into(), Val::Symbolic(g_opt)),
                    ]
                    .into(),
                    post: Default::default(),
                    result: Val::Guarded(g_ret, Box::new((Val::Bool(true), Val::Bool(false)))),
                    memory,
                    memory_guards,
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: Vec::new(),
            }
        };

        let mut cache = SolverCache::new(8);
        for seed in 0..4u64 {
            match lazy_prestate(
                &mut cache,
                &ctx,
                &sparse_retirable,
                &shared,
                &target,
                Some(&isa),
                seed,
                500 + seed,
                Duration::from_secs(2),
                false,
            ) {
                Attempt::Generated(sample) => {
                    assert_eq!(sample.sample_id, 500 + seed);
                    assert_eq!(sample.pre_registers.get("g_ret"), Some(&json!({"bool": true})));
                    assert_eq!(sample.pre_registers.get("g_req"), Some(&json!({"bool": true})));
                    assert_eq!(sample.pre_registers.get("g_req2"), Some(&json!({"bool": true})));
                    assert_eq!(sample.pre_registers.get("g_opt"), Some(&json!({"bool": false})));
                    let pre_cells: Vec<_> = sample.pre_memory.iter().map(|c| (c.address, c.value, c.bytes)).collect();
                    assert_eq!(
                        pre_cells,
                        vec![
                            (0x8000_0010, Some(0x44), 1),
                            (0x8000_0011, Some(0x33), 1),
                            (0x8000_0012, Some(0x22), 1),
                            (0x8000_0013, Some(0x11), 1),
                            (0x8000_0020, None, 1),
                            (0x8000_0021, None, 1),
                            (0x8000_0022, None, 1),
                            (0x8000_0023, None, 1),
                        ]
                    );
                    let post_cells: Vec<_> = sample.post_memory.iter().map(|c| (c.address, c.value, c.bytes)).collect();
                    assert_eq!(
                        post_cells,
                        vec![
                            (0x8000_0010, Some(0x44), 1),
                            (0x8000_0011, Some(0x33), 1),
                            (0x8000_0012, Some(0x22), 1),
                            (0x8000_0013, Some(0x11), 1),
                            (0x8000_0020, Some(0x88), 1),
                            (0x8000_0021, Some(0x77), 1),
                            (0x8000_0022, Some(0x66), 1),
                            (0x8000_0023, Some(0x55), 1),
                        ]
                    );
                    assert_eq!(
                        sample.checks.written_memory,
                        BTreeSet::from([0x8000_0020, 0x8000_0021, 0x8000_0022, 0x8000_0023])
                    );

                    // 独立全符号校验：产出样本必须 100% 满足原完整路径公式与访存语义。
                    let mut check_sample = sample.clone();
                    check_sample.result = json!({"bool": true});
                    let mut verifier =
                        Solver::<B64>::try_from_checkpoint(&ctx, sparse_retirable.checkpoint.clone()).unwrap();
                    assert_eq!(sparse_retirable.path.check(&mut verifier, &shared, &check_sample).unwrap(), Some(true));
                }
                other => panic!(
                    "稀疏内存见证 seed={seed} 必须毫秒级产出合法退休样本，实际收到 {:?}",
                    matches!(other, Attempt::Deferred)
                ),
            }
        }
    }

    #[test]
    fn lazy_prestate_稀疏内存见证在全必激活时回落全符号且基础矛盾时返回耗尽() {
        use isla_lib::smt::{ReadOpts, WriteOpts};
        use std::collections::{BTreeMap, BTreeSet};

        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let shared = SharedState::<B64>::empty(Symtab::new());
        let target = RV64::default();
        let isa = Riscv64Isa::new();
        let ctx = Context::new(Config::for_model());
        let info = SourceLoc::unknown();

        // 1. 所有条件访存守卫均必须激活 (g1 = true, g2 = true)：剥离全部假设后干净回落全符号求解并产出合法样本。
        let all_mandatory = {
            let mut solver = Solver::<B64>::new(&ctx);
            let x = solver.declare_bitvector(4, info);
            let y = solver.declare_bitvector(4, info);
            let g1 = solver.declare_const(Ty::Bool, info);
            let g2 = solver.declare_const(Ty::Bool, info);
            let write_ok = solver.declare_const(Ty::Bool, info);
            let r_byte = solver.declare_bitvector(8, info);
            let w_byte = solver.declare_bitvector(8, info);
            solver.assert(Exp::Var(write_ok));
            solver.assert_eq(Exp::Var(x), bits64(0b1100, 4));
            solver.assert_eq(Exp::Var(y), bits64(0b0011, 4));
            solver.assert_eq(Exp::Var(g1), Exp::Eq(Box::new(Exp::Var(x)), Box::new(bits64(0b1100, 4))));
            solver.assert_eq(Exp::Var(g2), Exp::Eq(Box::new(Exp::Var(y)), Box::new(bits64(0b0011, 4))));
            solver.assert_eq(Exp::Var(r_byte), bits64(0xa5, 8));
            solver.assert_eq(Exp::Var(w_byte), bits64(0x5a, 8));

            let memory = vec![
                Event::ReadMem {
                    value: Val::Symbolic(r_byte),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x8000_0030, 64)),
                    bytes: 1,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                },
                Event::WriteMem {
                    value: write_ok,
                    write_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x8000_0038, 64)),
                    data: Val::Symbolic(w_byte),
                    bytes: 1,
                    tag_value: None,
                    opts: WriteOpts::default(),
                    region: "ram",
                },
            ];
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "all_mandatory".into(),
                signature: 601,
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre: [
                        ("x".into(), Val::Symbolic(x)),
                        ("y".into(), Val::Symbolic(y)),
                        ("g1".into(), Val::Symbolic(g1)),
                        ("g2".into(), Val::Symbolic(g2)),
                    ]
                    .into(),
                    post: Default::default(),
                    result: Val::Unit,
                    memory,
                    memory_guards: BTreeMap::from([(0, Exp::Var(g1)), (1, Exp::Var(g2))]),
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: Vec::new(),
            }
        };

        // 2. 基础公式本身 UNSAT（同样携带 2 项非常量访存守卫）：空核直接证明 UNSAT 并返回 ProvenExhausted。
        let base_unsat = {
            let mut solver = Solver::<B64>::new(&ctx);
            let x = solver.declare_bitvector(4, info);
            let g1 = solver.declare_const(Ty::Bool, info);
            let g2 = solver.declare_const(Ty::Bool, info);
            let r1 = solver.declare_bitvector(8, info);
            let r2 = solver.declare_bitvector(8, info);
            solver.assert_eq(Exp::Var(x), bits64(0b1111, 4));
            solver.assert_eq(Exp::Var(x), bits64(0b0000, 4));
            let memory = vec![
                Event::ReadMem {
                    value: Val::Symbolic(r1),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x8000_0040, 64)),
                    bytes: 1,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                },
                Event::ReadMem {
                    value: Val::Symbolic(r2),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x8000_0048, 64)),
                    bytes: 1,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                },
            ];
            ResidentPath {
                coverage: ClauseCoverage::complete(1),
                clause_id: "base_unsat".into(),
                signature: 602,
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: Terminal::Normal,
                    pre: [
                        ("x".into(), Val::Symbolic(x)),
                        ("g1".into(), Val::Symbolic(g1)),
                        ("g2".into(), Val::Symbolic(g2)),
                    ]
                    .into(),
                    post: Default::default(),
                    result: Val::Unit,
                    memory,
                    memory_guards: BTreeMap::from([(0, Exp::Var(g1)), (1, Exp::Var(g2))]),
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: Vec::new(),
            }
        };

        let mut cache = SolverCache::new(8);
        match lazy_prestate(
            &mut cache,
            &ctx,
            &all_mandatory,
            &shared,
            &target,
            Some(&isa),
            3,
            600,
            Duration::from_secs(5),
            false,
        ) {
            Attempt::Generated(sample) => {
                assert_eq!(sample.sample_id, 600);
                assert_eq!(sample.pre_registers.get("x"), Some(&json!({"bits": "1100"})));
                assert_eq!(sample.pre_registers.get("y"), Some(&json!({"bits": "0011"})));
                assert_eq!(sample.pre_registers.get("g1"), Some(&json!({"bool": true})));
                assert_eq!(sample.pre_registers.get("g2"), Some(&json!({"bool": true})));
                let pre_cells: Vec<_> = sample.pre_memory.iter().map(|c| (c.address, c.value, c.bytes)).collect();
                assert_eq!(pre_cells, vec![(0x8000_0030, Some(0xa5), 1), (0x8000_0038, None, 1)]);
                let post_cells: Vec<_> = sample.post_memory.iter().map(|c| (c.address, c.value, c.bytes)).collect();
                assert_eq!(post_cells, vec![(0x8000_0030, Some(0xa5), 1), (0x8000_0038, Some(0x5a), 1)]);
                assert_eq!(sample.checks.written_memory, BTreeSet::from([0x8000_0038]));

                let mut check_sample = sample.clone();
                check_sample.result = json!({"unit": true});
                let mut verifier = Solver::<B64>::try_from_checkpoint(&ctx, all_mandatory.checkpoint.clone()).unwrap();
                assert_eq!(all_mandatory.path.check(&mut verifier, &shared, &check_sample).unwrap(), Some(true));
            }
            _ => panic!("所有条件访存守卫必激活时必须干净回落全符号求解并产出合法样本"),
        }

        assert!(matches!(
            lazy_prestate(
                &mut cache,
                &ctx,
                &base_unsat,
                &shared,
                &target,
                Some(&isa),
                5,
                601,
                Duration::from_secs(5),
                false,
            ),
            Attempt::ProvenExhausted(())
        ));
    }

    #[test]
    fn sparse_pref_subbudget按剩余时间四分之一精确切分() {
        assert_eq!(samples::sparse_pref_subbudget(Duration::from_secs(60)), Duration::from_secs(15));
        assert_eq!(samples::sparse_pref_subbudget(Duration::from_secs(30)), Duration::from_millis(7500));
        assert_eq!(samples::sparse_pref_subbudget(Duration::from_millis(160)), Duration::from_millis(40));
        assert_eq!(samples::sparse_pref_subbudget(Duration::from_nanos(3)), Duration::ZERO);
    }

    #[test]
    fn check_sat_with_sparse_preference_子预算超时后回退执行裸求解且不吞取消或内部错误() {
        use isla_lib::error::{ExecError, SmtError};

        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::for_model());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new_for_randomized_witness(&ctx, 13);
        let g1 = solver.declare_const(Ty::Bool, info);
        let g2 = solver.declare_const(Ty::Bool, info);
        let a = solver.declare_bitvector(64, info);
        let b = solver.declare_bitvector(64, info);
        let one = bits64(1, 64);
        let prime = bits64(0xffff_ffff_ffff_ffc5, 64);
        solver.assert(Exp::Bvugt(Box::new(Exp::Var(a)), Box::new(one.clone())));
        solver.assert(Exp::Bvugt(Box::new(Exp::Var(b)), Box::new(one.clone())));
        solver.assert_eq(
            Exp::Bvmul(
                Box::new(Exp::ZeroExtend(64, Box::new(Exp::Var(a)))),
                Box::new(Exp::ZeroExtend(64, Box::new(Exp::Var(b)))),
            ),
            Exp::ZeroExtend(64, Box::new(prime.clone())),
        );
        let prefs = [Exp::Not(Box::new(Exp::Var(g1))), Exp::Not(Box::new(Exp::Var(g2)))];

        // 1. 160ms 臂内软偏好仅获得 40ms（remaining / 4）子预算：子预算超时后不被 DeferredQuery 饿死，
        //    立即在剩余 120ms 臂预算内回退执行第 2 次裸 check_sat_for_witness（calls == 2）。
        isla_lib::smt::reset_path_smt_stats();
        let arm_deadline = Instant::now() + Duration::from_millis(160);
        let outcome = isla_lib::smt::with_interruptible_query_until(arm_deadline, || {
            samples::check_sat_with_sparse_preference(&mut solver, &None, &prefs, Some(arm_deadline)).map(Some)
        })
        .unwrap();
        assert_eq!(outcome, None);
        assert_eq!(isla_lib::smt::path_smt_stats().calls, 2);

        // 2. 内部错误/资源耗尽（非子预算软超时，如 rlimit=1）绝不被吞掉，原样向上传播 Err。
        let mut rlimit_cfg = Config::for_model();
        rlimit_cfg.set_param_value("rlimit", "1");
        let rlimit_ctx = Context::new(rlimit_cfg);
        let mut rlimit_solver = Solver::<B64>::new_for_randomized_witness(&rlimit_ctx, 13);
        let rg1 = rlimit_solver.declare_const(Ty::Bool, info);
        let rg2 = rlimit_solver.declare_const(Ty::Bool, info);
        let ra = rlimit_solver.declare_bitvector(64, info);
        let rb = rlimit_solver.declare_bitvector(64, info);
        rlimit_solver.assert(Exp::Bvugt(Box::new(Exp::Var(ra)), Box::new(one.clone())));
        rlimit_solver.assert(Exp::Bvugt(Box::new(Exp::Var(rb)), Box::new(one)));
        rlimit_solver.assert_eq(
            Exp::Bvmul(
                Box::new(Exp::ZeroExtend(64, Box::new(Exp::Var(ra)))),
                Box::new(Exp::ZeroExtend(64, Box::new(Exp::Var(rb)))),
            ),
            Exp::ZeroExtend(64, Box::new(prime)),
        );
        let rprefs = [Exp::Not(Box::new(Exp::Var(rg1))), Exp::Not(Box::new(Exp::Var(rg2)))];
        let err = samples::check_sat_with_sparse_preference(
            &mut rlimit_solver,
            &None,
            &rprefs,
            Some(Instant::now() + Duration::from_secs(10)),
        )
        .expect_err("rlimit 资源耗尽不是子预算软超时，绝不得被吞掉");
        assert!(matches!(err, ExecError::Smt(SmtError::Z3ResourceExhausted(_)) | ExecError::Unproven(_)));

        // 3. 内部错误（如 ExecError::Type）绝不被子预算包装吞掉，原样向上传播。
        let internal_err = isla_lib::smt::with_interruptible_query_until(
            Instant::now() + Duration::from_secs(10),
            || -> Result<Option<bool>, ExecError> { Err(ExecError::Type("internal_error".into(), info)) },
        )
        .expect_err("内部错误绝不得被子预算包装吞掉");
        assert!(matches!(internal_err, ExecError::Type(msg, _) if msg == "internal_error"));
    }

    #[test]
    fn lazy_prestate_is_retry跳过软偏好直走裸求解() {
        use isla_lib::smt::{ReadOpts, WriteOpts};
        use std::collections::BTreeMap;

        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let shared = SharedState::<B64>::empty(Symtab::new());
        let target = RV64::default();
        let isa = Riscv64Isa::new();
        let ctx = Context::new(Config::for_model());
        let info = SourceLoc::unknown();

        // 构造含 2 个条件访存守卫的路径：g_opt 为 32 个自由布尔变量析取，且 g_opt = true 时绑定 64-bit 素数因数分解：
        // - is_retry = false：启用软偏好，!g_opt 立即剪除重型分支并产出合法样本（g_opt == false）；
        // - is_retry = true：跳过软偏好直走裸求解，在随机相位下 g_opt = true 触发重型分支，200ms 内确定性返回 Deferred。
        let mut solver = Solver::<B64>::new(&ctx);
        let g1 = solver.declare_const(Ty::Bool, info);
        let g_opt = solver.declare_const(Ty::Bool, info);
        let write_ok = solver.declare_const(Ty::Bool, info);
        let read_val = solver.declare_bitvector(8, info);
        let write_val = solver.declare_bitvector(8, info);
        let flags: Vec<_> = (0..32).map(|_| solver.declare_const(Ty::Bool, info)).collect();
        let any_flag = flags.into_iter().map(Exp::Var).reduce(|a, b| Exp::Or(Box::new(a), Box::new(b))).unwrap();
        solver.assert_eq(Exp::Var(g_opt), any_flag);
        solver.assert(Exp::Var(write_ok));
        solver.assert_eq(Exp::Var(read_val), bits64(0x11, 8));
        solver.assert_eq(Exp::Var(write_val), bits64(0x22, 8));
        let a = solver.declare_bitvector(64, info);
        let b = solver.declare_bitvector(64, info);
        let one = bits64(1, 64);
        let prime = bits64(0xffff_ffff_ffff_ffc5, 64);
        let hard = Exp::And(
            Box::new(Exp::Bvugt(Box::new(Exp::Var(a)), Box::new(one.clone()))),
            Box::new(Exp::And(
                Box::new(Exp::Bvugt(Box::new(Exp::Var(b)), Box::new(one))),
                Box::new(Exp::Eq(
                    Box::new(Exp::Bvmul(
                        Box::new(Exp::ZeroExtend(64, Box::new(Exp::Var(a)))),
                        Box::new(Exp::ZeroExtend(64, Box::new(Exp::Var(b)))),
                    )),
                    Box::new(Exp::ZeroExtend(64, Box::new(prime))),
                )),
            )),
        );
        solver.assert(Exp::Or(Box::new(Exp::Not(Box::new(Exp::Var(g_opt)))), Box::new(hard)));
        let path = ResidentPath {
            coverage: ClauseCoverage::complete(1),
            clause_id: "retry_skip_sparse".into(),
            signature: 701,
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Terminal::Normal,
                pre: [("g1".into(), Val::Symbolic(g1)), ("g_opt".into(), Val::Symbolic(g_opt))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![
                    Event::ReadMem {
                        value: Val::Symbolic(read_val),
                        read_kind: Val::Unit,
                        address: Val::Bits(B64::new(0x8000_0040, 64)),
                        bytes: 1,
                        tag_value: None,
                        opts: ReadOpts::default(),
                        region: "ram",
                    },
                    Event::WriteMem {
                        value: write_ok,
                        write_kind: Val::Unit,
                        address: Val::Bits(B64::new(0x8000_0048, 64)),
                        data: Val::Symbolic(write_val),
                        bytes: 1,
                        tag_value: None,
                        opts: WriteOpts::default(),
                        region: "ram",
                    },
                ],
                memory_guards: BTreeMap::from([(0, Exp::Var(g1)), (1, Exp::Var(g_opt))]),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };

        let mut cache1 = SolverCache::new(4);
        match lazy_prestate(
            &mut cache1,
            &ctx,
            &path,
            &shared,
            &target,
            Some(&isa),
            9,
            700,
            Duration::from_secs(2),
            false,
        ) {
            Attempt::Generated(sample) => {
                assert_eq!(sample.sample_id, 700);
                assert_eq!(sample.pre_registers.get("g_opt"), Some(&json!({"bool": false})));
            }
            _ => panic!("is_retry = false 必须启用软偏好剪除重型分支并产出样本"),
        }

        let mut cache2 = SolverCache::new(4);
        assert!(matches!(
            lazy_prestate(
                &mut cache2,
                &ctx,
                &path,
                &shared,
                &target,
                Some(&isa),
                9,
                701,
                Duration::from_millis(200),
                true,
            ),
            Attempt::Deferred
        ));
    }
}
