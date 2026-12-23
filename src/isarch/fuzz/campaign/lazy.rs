use super::super::solver_cache::SolverCache;
use super::{solve_mutation, Attempt, MutationMiss};
use crate::isarch::{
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
}

pub(super) fn lazy_prestate<'ctx, B: BV>(
    cache: &mut SolverCache<LazySolver<'ctx, B>>,
    ctx: &'ctx Context,
    resident: &ResidentPath<B>,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    seed: u64,
    sample_id: u64,
    timeout: Duration,
) -> Attempt<Sample, ()> {
    let path = &resident.path;
    solve_mutation(Instant::now() + timeout, || {
        cache.with(
            (&resident.clause_id, resident.signature),
            || {
                let mut solver =
                    Solver::try_from_randomized_witness_checkpoint(ctx, resident.checkpoint.clone(), seed)?;
                samples::bind_payload(path, target, &mut solver);
                let replay = target.bind_replay(&[path], Default::default(), shared, &mut solver)?;
                let idle = samples::idle_preference(path, target, shared, &solver);
                Ok(LazySolver { solver, replay, idle })
            },
            |LazySolver { solver, replay, idle }| {
                solver.reseed_randomized_witness(seed);
                // 命中的闲置偏好会提交到外层事务。求解模型与回放输入都必须在回滚前读取。
                let tx = solver.start_transaction();
                let result = (|| {
                    if !solver.check_sat_for_witness(idle.clone())? {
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
                solver.rollback_transaction(tx);
                result
            },
            |outcome| !matches!(outcome, Err(MutationMiss::Unknown(_))),
        )
    })
}
