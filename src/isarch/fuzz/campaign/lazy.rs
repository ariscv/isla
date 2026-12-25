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
                Ok(LazySolver { solver, replay, idle, retire_cond })
            },
            |LazySolver { solver, replay, idle, retire_cond }| {
                solver.reseed_randomized_witness(seed);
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
                            solver.check_sat_for_witness(idle.clone()).map(Some)
                        })?;
                        if matches!(retire_sat, Some(true)) {
                            true
                        } else {
                            solver.rollback_transaction(retire_tx.take().unwrap());
                            solver.check_sat_for_witness(idle.clone())?
                        }
                    } else {
                        solver.check_sat_for_witness(idle.clone())?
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
            Config, Context, Solver,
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
        ) {
            Attempt::Generated(sample) => {
                assert_eq!(sample.pre_registers.get("g"), Some(&json!({"bool": false})));
                assert_eq!(sample.pre_registers.get("x"), Some(&json!({"bits": "0000"})));
                assert_eq!(sample.sample_id, 200);
            }
            _ => panic!("退休臂 UNSAT 的混合路径必须正常回退产出异常样本"),
        }

        match lazy_prestate(&mut cache, &ctx, &pure_trap, &shared, &target, Some(&isa), 2, 300, Duration::from_secs(5))
        {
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
}
