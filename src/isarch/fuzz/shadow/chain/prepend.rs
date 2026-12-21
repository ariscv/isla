//! 两种倒接共用候选搜索和认证。生成约束撤销后，按真实安装输入独立重验整链。
#[path = "symbolic.rs"]
mod symbolic;
use super::*;
use crate::isarch::{
    fuzz::{classifier::val_may_match, DagClassKey},
    resident::PathPositionSemantics,
};
use isla_lib::executor::program_control;

fn retirement<B: BV>(
    result: &Val<B>,
    shared: &SharedState<B>,
    isa: &dyn Isa,
    solver: &mut Solver<B>,
) -> Result<Exp<Sym>, ExecError> {
    let accepts = |name| isa.outcome_ctor_can_retire(&zencode::decode(shared.symtab.to_str(name)));
    let mut pending = vec![(result, false)];
    let mut values = Vec::new();
    while let Some((value, finish)) = pending.pop() {
        if program_control::stopping() {
            return Err(ExecError::ProgramStopped);
        }
        let condition = match value {
            Val::Unit => Exp::Bool(true),
            Val::Bool(b) => Exp::Bool(*b),
            Val::Symbolic(s) if solver.is_bool(*s) => Exp::Var(*s),
            Val::Ctor(name, _) => Exp::Bool(accepts(*name)),
            Val::Guarded(_, arms) if !finish => {
                pending.extend([(value, true), (&arms.1, false), (&arms.0, false)]);
                continue;
            }
            Val::Guarded(g, _) => {
                let no = values.pop().unwrap();
                let yes = values.pop().unwrap();
                let condition = Exp::Ite(Box::new(Exp::Var(*g)), Box::new(yes), Box::new(no)).eval();
                match condition {
                    Exp::Bool(_) | Exp::Var(_) => condition,
                    _ => Exp::Var(solver.define_const(condition, SourceLoc::unknown())),
                }
            }
            Val::SymbolicCtor(tag, choices) => {
                let mut any = Exp::Bool(false);
                for name in choices.keys() {
                    if program_control::stopping() {
                        return Err(ExecError::ProgramStopped);
                    }
                    if accepts(*name) {
                        any = Exp::Or(
                            Box::new(any),
                            Box::new(Exp::Eq(Box::new(Exp::Var(*tag)), Box::new(name.to_smt()))),
                        );
                    }
                }
                any.eval()
            }
            _ => Exp::Bool(false),
        };
        values.push(condition);
    }
    Ok(values.pop().unwrap())
}

/// 入口按指令长度绑定。非末步还必须退休并将有效下一地址推进至后继槽位。
fn bind_position<B: BV>(
    p: &SamplePath<B>,
    pc: u64,
    next: u64,
    width: u32,
    nonfinal: bool,
    shared: &SharedState<B>,
    isa: &dyn Isa,
    solver: &mut Solver<B>,
) -> Result<(), ExecError> {
    let (pc_name, next_name) = isa.chain_entry_registers().unwrap();
    let expected = u64_to_json_bits(next, width);
    for (reg, value) in [(&p.pre[pc_name], &u64_to_json_bits(pc, width)), (&p.pre[next_name], &expected)] {
        let condition = equal(reg, value, shared, solver)?;
        solver.assert(condition);
    }
    if nonfinal {
        let retire = retirement(&p.result, shared, isa, solver)?;
        solver.assert(retire);
        let mut condition = equal(&p.post[next_name], &expected, shared, solver)?;
        if let Some(guard) = p.register_write_guards.get(next_name) {
            // 未提交时保留刚才已绑定的入口下一地址。
            condition = Exp::Or(Box::new(Exp::Not(Box::new(guard.clone()))), Box::new(condition)).eval();
        }
        solver.assert(condition);
    }
    Ok(())
}

/// 两种模式在相同槽位和后缀上生成候选。认证始终使用原始路径池。
#[derive(Clone, Copy)]
struct Candidate<'a, 'ir, B: BV> {
    path: &'a ResidentPath<B>,
    anchor: &'a Sample,
    suffix: &'a [Vec<u8>],
    pc: u64,
    next: u64,
    width: u32,
    shared: &'a SharedState<'ir, B>,
    target: &'a dyn Target<B>,
    isa: &'a dyn Isa,
}

struct Witness {
    input: Sample,
    // 模式 B 从联合模型逐步读取守卫，认证后需要核对每一步的路径身份。
    classes: Option<Vec<DagClassKey>>,
}

fn concrete<B: BV>(
    candidate: Candidate<'_, '_, B>,
    solver: &mut Solver<B>,
) -> Result<CertifyOutcome<Witness>, ExecError> {
    let Candidate { path, anchor, suffix, pc, next, width, shared, target, isa } = candidate;
    let p = &path.path;
    bind_position(p, pc, next, width, true, shared, isa, solver)?;
    let anchor_inputs = anchor.pre_registers.iter().filter_map(|(name, value)| {
        (!matches!(name.as_str(), "$encoding" | "$instruction") && !isa.is_program_counter_register(name))
            .then_some((name.as_str(), value))
    });
    for (name, value) in anchor_inputs {
        if program_control::stopping() {
            return Err(ExecError::ProgramStopped);
        }
        let before = p.pre.get(name).map(|v| equal(v, value, shared, solver)).transpose()?;
        let after = p.post.get(name).map(|v| equal(v, value, shared, solver)).transpose()?;
        let condition = match (p.register_write_guards.get(name), after, before) {
            (Some(guard), Some(post), pre) => {
                Exp::Ite(Box::new(guard.clone()), Box::new(post), Box::new(pre.unwrap_or(Exp::Bool(true)))).eval()
            }
            (_, Some(post), _) => post,
            (_, None, Some(pre)) => pre,
            (_, None, None) => continue,
        };
        solver.assert(condition);
    }
    p.bind_step_memory(solver, &BTreeMap::new(), &BTreeMap::new(), Some(anchor))?;
    let idle = crate::isarch::samples::idle_preference(p, target, shared, solver);
    if !solver.check_sat_for_witness(idle)? {
        return Ok(CertifyOutcome::Rejected(JudgeReject::NoMatch));
    }
    let mode = if path.records.is_empty() { "fork" } else { "merge" };
    let mut sample = p.materialize(&mut Model::new(solver), shared, mode, path.signature, None)?;
    sample.sample_id = anchor.sample_id;
    sample.clause_id = path.clause_id.clone();
    // 前导未定义的后继输入来自整链初态。写后读不反向约束原值。
    for (name, value) in &anchor.pre_registers {
        if program_control::stopping() {
            return Err(ExecError::ProgramStopped);
        }
        if !matches!(name.as_str(), "$encoding" | "$instruction")
            && !sample.checks.written_registers.contains(name)
            && !isa.is_program_counter_register(name)
        {
            sample.pre_registers.entry(name.clone()).or_insert_with(|| value.clone());
        }
    }
    let mut pre = sample.pre_memory.into_iter().map(|c| (c.address, c)).collect::<BTreeMap<_, _>>();
    for cell in &anchor.pre_memory {
        if program_control::stopping() {
            return Err(ExecError::ProgramStopped);
        }
        pre.entry(cell.address).or_insert_with(|| cell.clone());
    }
    sample.pre_memory = pre.into_values().collect();
    for (&a, &tag) in &anchor.pre_tags {
        if program_control::stopping() {
            return Err(ExecError::ProgramStopped);
        }
        if !sample.post_tags.contains_key(&a) {
            sample.pre_tags.entry(a).or_insert(tag);
        }
    }
    sample.checks.written_memory.extend(&anchor.checks.written_memory);
    let mut post = sample.post_memory.into_iter().map(|c| (c.address, c)).collect::<BTreeMap<_, _>>();
    for cell in &anchor.post_memory {
        if program_control::stopping() {
            return Err(ExecError::ProgramStopped);
        }
        post.insert(cell.address, cell.clone());
    }
    sample.post_memory = post.into_values().collect();
    sample.shadow =
        Some(ShadowSpec { topology: "chained_sequence".into(), chained_suffix: suffix.to_vec(), ..Default::default() });
    Ok(CertifyOutcome::Accepted(Witness { input: sample, classes: None }))
}

impl<B: BV> ShadowCatalog<B> {
    pub(in crate::isarch::fuzz) fn prepend(
        &self,
        clause: &str,
        anchor: &Sample,
        budget: Option<usize>,
        view: ResidentView<'_, B>,
        shared: &SharedState<B>,
        target: &dyn Target<B>,
        isa: &dyn Isa,
        directory: &Directory,
        scenario: &str,
        ctx: &mut ManagedContext,
        mut joint: Option<(&ResidentPath<B>, &mut Solver<B>)>,
    ) -> BackwardChainOutcome<ChainProof> {
        use BackwardChainOutcome::*;
        if program_control::stopping() {
            return CancelledOrError(CertifyFatal::Stopped);
        }
        if anchor.shadow.as_ref().is_some_and(|s| !s.prelude.is_empty() || s.chained_suffix.len() >= 5) {
            return ProvenUnsat;
        }
        let Some((pc_name, next_name)) = isa.chain_entry_registers() else {
            return Unknown(UnknownReason::Relocation);
        };
        let Some(pc) = isa.chain_start_pc(anchor) else {
            return Unknown(UnknownReason::Relocation);
        };
        let Some(main) = encoding_bytes_from_sample(anchor, isa) else {
            return ProvenUnsat;
        };
        let (_, width) = json_bits_u64(&anchor.pre_registers[pc_name]).unwrap();
        let mut suffix = vec![main];
        if let Some(spec) = &anchor.shadow {
            suffix.extend(spec.chained_suffix.iter().cloned());
        }
        if !view.clauses.contains_key(clause) {
            return Unknown(UnknownReason::IncompleteCoverage);
        }
        let mut choices = Vec::new();
        if joint.is_some() {
            // Q 由身份锁定。其余后缀只提供编码，保留所有可能匹配的驻留路径。
            for bytes in &suffix[1..] {
                let Some(bits) = isa.encoding_le_bytes_to_bitstring(bytes) else { return ProvenUnsat };
                let encoding = json!({"bits":bits});
                let mut slot = Vec::new();
                for path in view.paths {
                    if program_control::stopping() {
                        return CancelledOrError(CertifyFatal::Stopped);
                    }
                    if path.path.pre.get("$encoding").is_some_and(|v| val_may_match(v, &encoding, shared)) {
                        slot.push(path);
                    }
                }
                let empty = slot.is_empty();
                choices.push(slot);
                // 保留空槽供组合迭代器识别，仍按下方的槽位覆盖检查聚合未决结果。
                if empty {
                    break;
                }
            }
        }
        let indices = self.by_clause.get(clause).map(Vec::as_slice).unwrap_or_default();
        let mut unknown = (!view.complete_at(Some((pc, pc_name)), None)).then_some(UnknownReason::IncompleteCoverage);
        let mut checked_lengths = BTreeSet::new();
        let mut attempt = 0;
        for &index in indices {
            if program_control::stopping() {
                return CancelledOrError(CertifyFatal::Stopped);
            }
            if !self.signatures[index].can_retire {
                continue;
            }
            if budget.is_some_and(|n| attempt >= n) {
                return BudgetExhausted { had_unknown: unknown.is_some() };
            }
            attempt += 1;
            let path = &view.paths[index];
            if matches!(path.coverage.position,PathPositionSemantics::Fixed{pc:old} if old!=pc)
                || matches!(path.path.pre.get(pc_name),Some(Val::Bits(v)) if v.lower_u64()!=pc)
            {
                unknown = Some(UnknownReason::Relocation);
                continue;
            }
            let Some(bits) =
                self.signatures[index].encoding_bits.filter(|&bits| isa.is_valid_shadow_encoding_width(bits))
            else {
                unknown = Some(UnknownReason::StateConflict);
                continue;
            };
            let Some(next) = pc.checked_add(u64::from(bits / 8)) else {
                continue;
            };
            if width < 64 && next >> width != 0 {
                continue;
            }
            // 即使前导全部不可满足，也必须有资格排除目标槽位上遗漏的竞争子句。
            if checked_lengths.insert(bits) {
                let mut slot = next;
                for bytes in &suffix {
                    if !view.complete_at(Some((slot, pc_name)), None) {
                        unknown = Some(UnknownReason::IncompleteCoverage);
                    }
                    let Some(end) = slot.checked_add(bytes.len() as u64) else {
                        unknown = Some(UnknownReason::AddressConflict);
                        break;
                    };
                    slot = end;
                }
            }
            if !path.path.pre.contains_key(pc_name)
                || !path.path.pre.contains_key(next_name)
                || !path.path.post.contains_key(next_name)
            {
                unknown = Some(UnknownReason::StateConflict);
                continue;
            }
            let candidate = Candidate { path, anchor, suffix: &suffix, pc, next, width, shared, target, isa };
            for tail in symbolic::combinations(&choices, program_control::stopping) {
                let tail = match tail {
                    Ok(tail) => tail,
                    Err(error) => return CancelledOrError(error),
                };
                let generated = if let Some((q, solver)) = &mut joint {
                    let tx = solver.start_transaction();
                    let result = symbolic::generate(candidate, q, &tail, view, solver);
                    solver.rollback_transaction(tx);
                    result
                } else {
                    ctx.with_solver(&path.checkpoint, |solver| concrete(candidate, solver))
                };
                let (result, classes) = match generated {
                    Ok(CertifyOutcome::Rejected(_)) => continue,
                    Ok(CertifyOutcome::Unknown(reason)) => {
                        unknown = Some(reason);
                        continue;
                    }
                    Ok(CertifyOutcome::Accepted(Witness { input, classes })) => (
                        prove_chain_with_steps_and_context(&input, false, view, shared, target, isa, Some(isa), ctx),
                        classes,
                    ),
                    Err(e) => (Err(e), None),
                };
                let result = match result {
                    Ok(row) => Ok(row),
                    Err(e) => CertifyOutcome::from_error(e),
                };
                match result {
                    Ok(CertifyOutcome::Accepted(mut proof)) => {
                        let anchor_matches = match classes {
                            Some(classes) => {
                                classes[0].guard_vector() == proof.judged.guard_vector
                                    && classes[1..] == proof.chain_step_classes
                            }
                            None => anchor.pre_registers.iter().all(|(name, value)| {
                                matches!(name.as_str(), "$encoding" | "$instruction")
                                    || isa.is_program_counter_register(name)
                                    || (!proof.steps[0].checks.nondeterministic_registers.contains(name)
                                        && proof.steps[1].pre_registers.get(name) == Some(value))
                            }),
                        };
                        if proof.judged.path_signature != path.signature
                            || proof.judged.sample.clause_id != path.clause_id
                            || proof.steps[1].path_signature != anchor.path_signature
                            || proof.steps[1].clause_id != anchor.clause_id
                            || !anchor_matches
                        {
                            unknown = Some(UnknownReason::StateConflict);
                            continue;
                        }
                        let id = super::super::super::ClassIdentity {
                            scenario_config_id: scenario.into(),
                            clause_id: path.clause_id.clone(),
                            path_signature: path.signature,
                            guard_vector: proof.judged.guard_vector.clone(),
                        };
                        proof.judged.sample.class_id = directory.classes.get(&id).map(|pair| pair.0);
                        return Sat(proof);
                    }
                    Ok(CertifyOutcome::Unknown(r)) => unknown = Some(r),
                    Ok(CertifyOutcome::Rejected(JudgeReject::UninstallableLayout)) => {
                        unknown = Some(UnknownReason::AddressConflict)
                    }
                    Ok(CertifyOutcome::Rejected(_)) => unknown = Some(UnknownReason::StateConflict),
                    Err(e) => return CancelledOrError(e),
                }
            }
        }
        unknown.map_or(ProvenUnsat, Unknown)
    }
}

#[cfg(test)]
#[test]
fn 深层带守卫的退休判定保持分支语义() {
    use isla_lib::{
        ir::Symtab,
        smt::{Config, Context},
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let shared = SharedState::<B64>::empty(Symtab::new());
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let g = solver.declare_const(Ty::Bool, info);
    let mut result = Val::Unit;
    for _ in 0..4096 {
        result = Val::Guarded(g, Box::new((result, Val::Bool(false))));
    }
    assert!(val_can_retire(&result, &|_| unreachable!(), &isa));
    let condition = retirement(&result, &shared, &isa, &mut solver).unwrap();
    assert_eq!(solver.check_sat_with(&Exp::Neq(Box::new(condition), Box::new(Exp::Var(g))), info), SmtResult::Unsat);
    while let Val::Guarded(_, pair) = result {
        result = pair.0;
    }
}
