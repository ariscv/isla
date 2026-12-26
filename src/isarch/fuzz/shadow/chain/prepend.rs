//! 两种倒接共用候选搜索和认证。生成约束撤销后，按真实安装输入独立重验整链。
#[path = "symbolic.rs"]
mod symbolic;
use super::*;
use crate::isarch::{
    fuzz::{classifier::val_may_match, DagClassKey},
    resident::PathPositionSemantics,
};
use isla_lib::executor::program_control;

use crate::isarch::samples::retirement;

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
    let replay = target.bind_replay(
        &[p],
        crate::isarch::samples::ReplayContext { prefix: None, suffix: Some(anchor) },
        shared,
        solver,
    )?;
    let idle = crate::isarch::samples::idle_preference(p, target, shared, solver);
    let sparse_mem_prefs = crate::isarch::samples::sparse_memory_preferences(&[p], &replay, solver)?;
    if !crate::isarch::samples::check_sat_with_sparse_preference(
        solver,
        &idle,
        &sparse_mem_prefs,
        isla_lib::smt::current_interruptible_deadline(),
    )? {
        return Ok(CertifyOutcome::Rejected(JudgeReject::NoMatch));
    }
    let mode = if path.records.is_empty() { "fork" } else { "merge" };
    let mut model = Model::new(solver);
    let mut sample = p.materialize(&mut model, shared, mode, path.signature, None)?;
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
    replay.concretize(&mut sample, &mut model)?;
    sample.shadow =
        Some(ShadowSpec { topology: "chained_sequence".into(), chained_suffix: suffix.to_vec(), ..Default::default() });
    Ok(CertifyOutcome::Accepted(Witness { input: sample, classes: None }))
}

impl<B: BV> ShadowCatalog<B> {
    fn claim_prepend_window(
        &self,
        sample_id: u64,
        clause: &str,
        is_symbolic: bool,
        total: usize,
        budget: usize,
    ) -> usize {
        if total <= 1 {
            return 0;
        }
        let window_len = budget.min(total);
        let cursor_key = (sample_id, clause.to_owned(), is_symbolic);
        let mut cursors = self.prepend_cursors.lock().unwrap();
        let cursor = cursors.entry(cursor_key).or_insert(0);
        let start = *cursor % total;
        *cursor = (start + window_len) % total;
        start
    }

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
        mut solvers: Solvers<'_, '_, B>,
        mut joint: Option<(&ResidentPath<B>, &mut Solver<B>)>,
    ) -> BackwardChainOutcome<ChainProof> {
        use BackwardChainOutcome::*;
        if program_control::stopping() {
            return CancelledOrError(CertifyFatal::Stopped);
        }
        if !chain_spec_allows_growth(anchor, MAX_CHAIN_LEN, false, true, 0) {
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
        let is_symbolic = joint.is_some();
        let raw_indices = self.by_clause.get(clause).map(Vec::as_slice).unwrap_or_default();
        let shuffled;
        let indices: &[usize] = if let Some(limit) = budget {
            let mut eligible: Vec<usize> =
                raw_indices.iter().copied().filter(|&index| self.signatures[index].can_retire).collect();
            if eligible.len() > limit {
                use rand::seq::SliceRandom;
                use rand_chacha::{rand_core::SeedableRng, ChaCha8Rng};
                let mut seed = anchor.sample_id.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x517c_c1b7_2722_0a95;
                for byte in clause.as_bytes() {
                    seed = (seed ^ u64::from(*byte)).wrapping_mul(0x1000_0000_01b3);
                }
                let mut rng = ChaCha8Rng::seed_from_u64(seed);
                eligible.shuffle(&mut rng);
            }
            if eligible.len() > 1 {
                let offset = self.claim_prepend_window(anchor.sample_id, clause, is_symbolic, eligible.len(), limit);
                eligible.rotate_left(offset);
            }
            shuffled = eligible;
            &shuffled
        } else {
            raw_indices
        };
        let mut unknown = (!view.complete_at(Some((pc, pc_name)), None)).then_some(UnknownReason::IncompleteCoverage);
        let mut checked_lengths = BTreeSet::new();
        let mut attempt = 0;
        for &index in indices {
            if let Err(err) = isla_lib::smt::check_interruptible_query() {
                return if matches!(err, ExecError::ProgramStopped) || program_control::stopping() {
                    CancelledOrError(CertifyFatal::Stopped)
                } else {
                    Unknown(UnknownReason::SoftTimeout)
                };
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
                if let Err(err) = isla_lib::smt::check_interruptible_query() {
                    return if matches!(err, ExecError::ProgramStopped) || program_control::stopping() {
                        CancelledOrError(CertifyFatal::Stopped)
                    } else {
                        Unknown(UnknownReason::SoftTimeout)
                    };
                }
                let generated = if let Some((q, solver)) = &mut joint {
                    let tx = solver.start_transaction();
                    let result = symbolic::generate(candidate, q, &tail, view, solver);
                    solver.rollback_transaction(tx);
                    result
                } else {
                    solvers.with_checkpoint_solver(
                        path,
                        |solver| concrete(candidate, solver),
                        |outcome| !matches!(outcome, CertifyOutcome::Unknown(_)),
                    )
                };
                let (result, classes) = match generated {
                    Ok(CertifyOutcome::Rejected(_)) => continue,
                    Ok(CertifyOutcome::Unknown(reason)) => {
                        if matches!(reason, UnknownReason::SoftTimeout) {
                            if let Err(err) = isla_lib::smt::check_interruptible_query() {
                                return if matches!(err, ExecError::ProgramStopped) || program_control::stopping() {
                                    CancelledOrError(CertifyFatal::Stopped)
                                } else {
                                    Unknown(reason)
                                };
                            }
                        }
                        unknown = Some(reason);
                        continue;
                    }
                    Ok(CertifyOutcome::Accepted(Witness { input, classes })) => (
                        prove_chain_with_steps_and_context(
                            &input,
                            false,
                            view,
                            shared,
                            target,
                            isa,
                            Some(isa),
                            solvers.reborrow(),
                        ),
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
                    Ok(CertifyOutcome::Unknown(r)) => {
                        if matches!(r, UnknownReason::SoftTimeout) {
                            if let Err(err) = isla_lib::smt::check_interruptible_query() {
                                return if matches!(err, ExecError::ProgramStopped) || program_control::stopping() {
                                    CancelledOrError(CertifyFatal::Stopped)
                                } else {
                                    Unknown(r)
                                };
                            }
                        }
                        unknown = Some(r);
                    }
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

#[cfg(test)]
#[test]
fn prepend_有界预算下确定性打乱候选且不超过预算() {
    use crate::isarch::{
        isa::riscv::{
            pma::{PmaAttributes, PmaBacking},
            sample::{Harness, Region, RiscvReplayConfig},
            Riscv64Isa,
        },
        resident::{ClauseCoverage, ClausePositionCoverage, ResidentPath},
        target::RV64,
    };
    use isla_lib::{
        executor::samples::{Sample, SamplePath, Terminal},
        ir::Symtab,
        smt::{
            checkpoint,
            smtlib::{bits64, Exp},
            Config, Context, EnumId, EnumMember,
        },
        source_loc::SourceLoc,
    };

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let mut symtab = Symtab::new();
    let ctor_retire = symtab.intern(Box::leak(zencode::encode("Retire_Success").into_boxed_str()));
    let priv_ty = symtab.intern(Box::leak(zencode::encode("Privilege").into_boxed_str()));
    let priv_machine = symtab.intern(Box::leak(zencode::encode("Machine").into_boxed_str()));
    let mut shared = SharedState::<B64>::empty(symtab);
    shared.type_info.enums.insert(priv_ty, vec![priv_machine]);
    shared.type_info.enum_members.insert(priv_machine, (0, 1, priv_ty));
    let val_machine = Val::Enum(EnumMember { enum_id: EnumId::from_name(priv_ty), member: 0 });
    let target = RV64::default();
    let isa = Riscv64Isa::with_replay(RiscvReplayConfig {
        xlen: 64,
        regions: vec![Region {
            base: 0x8000_0000,
            size: 0x10_0000,
            attributes: PmaAttributes::permissive_for_excluded(),
            backing: Some(PmaBacking::Memory),
            forbidden: false,
        }],
        harness: Harness {
            reserved: [0x8000_0000, 0x8001_0000],
            payload_addr: Some(0x8000_1000),
            leaf_ppn_bits: None,
            vlen_bits: None,
            medeleg_mask: None,
            mideleg_mask: None,
            mie_mask: None,
            cbo_flush_initial_memory: false,
        },
        pmp: None,
        paging: None,
        csr_init: Value::Null,
        writable_misa_mask: 0,
        m_trap_mstatus_set_mask: 0,
        mstatus_clear_mask: 0,
        menvcfg_reset_zero: false,
        misaligned_access: true,
        zifencei: true,
        zmmul: false,
    });
    let info = SourceLoc::unknown();
    let ctx = Context::new(Config::for_model());

    let independent_coverage =
        |count| ClauseCoverage { position: PathPositionSemantics::Independent, ..ClauseCoverage::complete(count) };
    // 构造 6 条同子句可退休前导路径（sig 1..=6）：
    // 前 5 条（index 0..5）把 x1 写成 1..5（均与 anchor 要求的 x1 == 6 冲突），
    // 仅最后 1 条（index 5, sig 6）把 x1 写成 6（唯一与 anchor 兼容）。
    let mut paths = Vec::new();
    for sig in 1..=6u64 {
        let mut solver = Solver::<B64>::new(&ctx);
        let pc = solver.declare_bitvector(64, info);
        let next = solver.declare_bitvector(64, info);
        let x1_in = solver.declare_bitvector(64, info);
        solver.assert_eq(Exp::Var(next), Exp::Bvadd(Box::new(Exp::Var(pc)), Box::new(bits64(4, 64))));
        let point = checkpoint(&mut solver);
        paths.push(ResidentPath {
            coverage: independent_coverage(6),
            clause_id: "LEAD".into(),
            signature: sig,
            checkpoint: point,
            path: SamplePath {
                terminal: Terminal::Normal,
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013 | (sig << 7), 32))),
                    ("PC".into(), Val::Symbolic(pc)),
                    ("nextPC".into(), Val::Symbolic(next)),
                    ("cur_privilege".into(), val_machine.clone()),
                    ("mstatus".into(), Val::Bits(B64::new(0, 64))),
                    ("x1".into(), Val::Symbolic(x1_in)),
                ]
                .into(),
                post: [
                    ("PC".into(), Val::Symbolic(pc)),
                    ("nextPC".into(), Val::Symbolic(next)),
                    ("x1".into(), Val::Bits(B64::new(sig, 64))),
                ]
                .into(),
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: [("x1".into(), Exp::Bool(true))].into(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        });
    }
    // 追加一条锚点路径（ANCHOR，要求 x1 == 6）。
    {
        let mut solver = Solver::<B64>::new(&ctx);
        let pc = solver.declare_bitvector(64, info);
        let next = solver.declare_bitvector(64, info);
        let x1 = solver.declare_bitvector(64, info);
        solver.assert_eq(Exp::Var(next), Exp::Bvadd(Box::new(Exp::Var(pc)), Box::new(bits64(4, 64))));
        solver.assert_eq(Exp::Var(x1), bits64(6, 64));
        let point = checkpoint(&mut solver);
        paths.push(ResidentPath {
            coverage: independent_coverage(1),
            clause_id: "ANCHOR".into(),
            signature: 99,
            checkpoint: point,
            path: SamplePath {
                terminal: Terminal::Normal,
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0033, 32))),
                    ("PC".into(), Val::Symbolic(pc)),
                    ("nextPC".into(), Val::Symbolic(next)),
                    ("cur_privilege".into(), val_machine),
                    ("mstatus".into(), Val::Bits(B64::new(0, 64))),
                    ("x1".into(), Val::Symbolic(x1)),
                ]
                .into(),
                post: [("nextPC".into(), Val::Symbolic(next))].into(),
                result: Val::Ctor(ctor_retire, Box::new(Val::Unit)),
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        });
    }

    let facts = crate::isarch::path_cache::analyze(&paths, &mut Default::default()).unwrap();
    let clauses = BTreeMap::from([
        ("LEAD".into(), ClausePositionCoverage { coverage: independent_coverage(6), entry: BTreeMap::new() }),
        ("ANCHOR".into(), ClausePositionCoverage { coverage: independent_coverage(1), entry: BTreeMap::new() }),
    ]);
    let catalog = ShadowCatalog::from_paths(&paths, &shared, 1, &isa);
    let view = ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None };
    let directory = Directory { classes: BTreeMap::new(), entries: BTreeMap::new() };
    let mut managed = ManagedContext::new(Config::for_model());

    let make_anchor = |sample_id: u64| Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id,
        mode: "fork".into(),
        path_signature: 99,
        clause_id: "ANCHOR".into(),
        class_id: None,
        truncated: false,
        pre_registers: [
            ("$encoding".into(), u64_to_json_bits(0x0000_0033, 32)),
            ("PC".into(), u64_to_json_bits(0x8000_1000, 64)),
            ("nextPC".into(), u64_to_json_bits(0x8000_1004, 64)),
            ("cur_privilege".into(), json!({"enum": "Machine"})),
            ("mstatus".into(), u64_to_json_bits(0, 64)),
            ("x1".into(), u64_to_json_bits(6, 64)),
        ]
        .into(),
        post_registers: BTreeMap::new(),
        checks: Default::default(),
        isa_state: BTreeMap::new(),
        pre_tags: BTreeMap::new(),
        post_tags: BTreeMap::new(),
        pre_memory: Vec::new(),
        post_memory: Vec::new(),
        result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
        ret_val: String::new(),
        shadow: None,
    };

    // 先确认无预算限制时可正常命中 sig=6，再测试 budget=Some(1)。
    let full_outcome = catalog.prepend(
        "LEAD",
        &make_anchor(6),
        None,
        view,
        &shared,
        &target,
        &isa,
        &directory,
        "test-prepend-budget",
        Solvers::Scan(&mut managed),
        None,
    );
    match full_outcome {
        BackwardChainOutcome::Sat(proof) => assert_eq!(proof.judged.path_signature, 6),
        BackwardChainOutcome::Unknown(r) => panic!("budget=None 实际 Unknown({r:?})"),
        BackwardChainOutcome::ProvenUnsat => panic!("budget=None 实际 ProvenUnsat"),
        BackwardChainOutcome::BudgetExhausted { had_unknown } => {
            panic!("budget=None 实际 BudgetExhausted({had_unknown})")
        }
        BackwardChainOutcome::CancelledOrError(e) => panic!("budget=None 实际 CancelledOrError({e:?})"),
    }

    // 在 budget = Some(1) 下遍历不同 sample_id：
    // 若未打乱顺序，每次都只会尝试 index 0（sig 1），全部返回 BudgetExhausted；
    // 打乱后，部分 sample_id 会把 index 5（sig 6）排到首位从而直接 Sat，其余严格返回 BudgetExhausted。
    let mut sat_ids = Vec::new();
    let mut exhausted_ids = Vec::new();
    for sample_id in 0..24u64 {
        let anchor = make_anchor(sample_id);
        let outcome = catalog.prepend(
            "LEAD",
            &anchor,
            Some(1),
            view,
            &shared,
            &target,
            &isa,
            &directory,
            "test-prepend-budget",
            Solvers::Scan(&mut managed),
            None,
        );
        match outcome {
            BackwardChainOutcome::Sat(proof) => {
                assert_eq!(proof.judged.path_signature, 6);
                sat_ids.push(sample_id);
            }
            BackwardChainOutcome::BudgetExhausted { had_unknown: false } => {
                exhausted_ids.push(sample_id);
            }
            BackwardChainOutcome::BudgetExhausted { had_unknown: true } => {
                panic!("sample_id={sample_id} 实际 BudgetExhausted(had_unknown=true)")
            }
            BackwardChainOutcome::ProvenUnsat => panic!("sample_id={sample_id} 实际 ProvenUnsat"),
            BackwardChainOutcome::Unknown(r) => panic!("sample_id={sample_id} 实际 Unknown({r:?})"),
            BackwardChainOutcome::CancelledOrError(e) => panic!("sample_id={sample_id} 实际 CancelledOrError({e:?})"),
        }
    }
    assert_eq!(sat_ids, vec![6, 14, 15, 16]);
    assert_eq!(exhausted_ids, vec![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23]);

    // 同一锚点跨派发沿确定性排列轮转：
    // - sample_id=6 首次已从位置 0 命中 sig=6，游标推进到 1；
    //   第 2..=6 次尝试剩余 5 个不兼容候选全部返回 BudgetExhausted，第 7 次绕回位置 0 再次命中 sig=6。
    let sat_anchor = make_anchor(sat_ids[0]);
    for _ in 0..5 {
        assert!(matches!(
            catalog.prepend(
                "LEAD",
                &sat_anchor,
                Some(1),
                view,
                &shared,
                &target,
                &isa,
                &directory,
                "test-prepend-budget",
                Solvers::Scan(&mut managed),
                None,
            ),
            BackwardChainOutcome::BudgetExhausted { had_unknown: false }
        ));
    }
    assert!(matches!(
        catalog.prepend(
            "LEAD",
            &sat_anchor,
            Some(1),
            view,
            &shared,
            &target,
            &isa,
            &directory,
            "test-prepend-budget",
            Solvers::Scan(&mut managed),
            None,
        ),
        BackwardChainOutcome::Sat(p) if p.judged.path_signature == 6
    ));

    // - sample_id=0 首次（位置 0）返回 BudgetExhausted，后续跨派发轮转必在其余 5 步内的固定步数命中 sig=6；
    // - 且联合符号模式（prepend_with_symbolic）与具体态模式的轮转游标完全独立，
    //   具体态游标推进后，符号模式对 sample_id=6 的首次调用仍从位置 0 直接命中 sig=6。
    let exhausted_anchor = make_anchor(exhausted_ids[0]);
    let mut hit_step = None;
    for step in 1..6usize {
        match catalog.prepend(
            "LEAD",
            &exhausted_anchor,
            Some(1),
            view,
            &shared,
            &target,
            &isa,
            &directory,
            "test-prepend-budget",
            Solvers::Scan(&mut managed),
            None,
        ) {
            BackwardChainOutcome::Sat(p) => {
                assert_eq!(p.judged.path_signature, 6);
                hit_step = Some(step);
                break;
            }
            BackwardChainOutcome::BudgetExhausted { had_unknown: false } => {}
            BackwardChainOutcome::BudgetExhausted { had_unknown: true } => {
                panic!("sample_id=0 轮转第 {step} 步实际 BudgetExhausted(had_unknown=true)")
            }
            BackwardChainOutcome::ProvenUnsat => panic!("sample_id=0 轮转第 {step} 步实际 ProvenUnsat"),
            BackwardChainOutcome::Unknown(r) => panic!("sample_id=0 轮转第 {step} 步实际 Unknown({r:?})"),
            BackwardChainOutcome::CancelledOrError(e) => {
                panic!("sample_id=0 轮转第 {step} 步实际 CancelledOrError({e:?})")
            }
        }
    }
    assert_eq!(hit_step, Some(1));
    // 此时 sample_id=6 的具体态游标为 1（下一次具体态为 BudgetExhausted），
    // 但联合符号模式游标尚未推进（仍为 0），因此首次符号倒接直接命中 sig=6，
    // 而紧接着第二次符号倒接轮转到位置 1 返回 BudgetExhausted。
    match catalog.prepend_with_symbolic(
        "LEAD",
        &sat_anchor,
        Some(1),
        view,
        &shared,
        &target,
        &isa,
        &directory,
        "test-prepend-budget",
        Solvers::Scan(&mut managed),
    ) {
        BackwardChainOutcome::Sat(p) => assert_eq!(p.judged.path_signature, 6),
        BackwardChainOutcome::BudgetExhausted { had_unknown } => {
            panic!("首次符号倒接实际 BudgetExhausted({had_unknown})")
        }
        BackwardChainOutcome::ProvenUnsat => panic!("首次符号倒接实际 ProvenUnsat"),
        BackwardChainOutcome::Unknown(r) => panic!("首次符号倒接实际 Unknown({r:?})"),
        BackwardChainOutcome::CancelledOrError(e) => panic!("首次符号倒接实际 CancelledOrError({e:?})"),
    }
    assert!(matches!(
        catalog.prepend_with_symbolic(
            "LEAD",
            &sat_anchor,
            Some(1),
            view,
            &shared,
            &target,
            &isa,
            &directory,
            "test-prepend-budget",
            Solvers::Scan(&mut managed),
        ),
        BackwardChainOutcome::BudgetExhausted { had_unknown: false }
    ));
}

#[cfg(test)]
#[test]
fn prepend_cursors_并发交错领取不重叠窗口() {
    use crate::isarch::isa::riscv::Riscv64Isa;
    use isla_lib::ir::Symtab;
    use std::sync::Barrier;

    let shared = SharedState::<B64>::empty(Symtab::new());
    let isa = Riscv64Isa::new();
    let catalog = ShadowCatalog::from_paths(&[], &shared, 1, &isa);

    let slice_window = |offset: usize, total: usize, budget: usize| -> Vec<usize> {
        let mut items: Vec<usize> = (0..total).collect();
        items.rotate_left(offset);
        items.truncate(budget.min(total));
        items
    };

    // 1. 同一 (anchor, clause, is_symbolic) 在第一次未结束前连续两次领取，精确获得 [0,1,2,3] 与 [4,5,6,7]（零重叠）。
    let start_1 = catalog.claim_prepend_window(42, "LEAD", false, 8, 4);
    let start_2 = catalog.claim_prepend_window(42, "LEAD", false, 8, 4);
    let start_3 = catalog.claim_prepend_window(42, "LEAD", false, 8, 4);
    assert_eq!(slice_window(start_1, 8, 4), vec![0, 1, 2, 3]);
    assert_eq!(slice_window(start_2, 8, 4), vec![4, 5, 6, 7]);
    assert_eq!(slice_window(start_3, 8, 4), vec![0, 1, 2, 3]);

    // 2. 符号模式游标独立，不受具体态推进影响。
    let sym_start = catalog.claim_prepend_window(42, "LEAD", true, 8, 4);
    assert_eq!(slice_window(sym_start, 8, 4), vec![0, 1, 2, 3]);

    // 3. 双线程并发同时领取同一游标，原子推进确保拿到互不重叠的两个窗口。
    let barrier = Barrier::new(2);
    let mut windows = std::thread::scope(|s| {
        let h1 = s.spawn(|| {
            barrier.wait();
            slice_window(catalog.claim_prepend_window(99, "CONCURRENT", false, 8, 4), 8, 4)
        });
        let h2 = s.spawn(|| {
            barrier.wait();
            slice_window(catalog.claim_prepend_window(99, "CONCURRENT", false, 8, 4), 8, 4)
        });
        vec![h1.join().unwrap(), h2.join().unwrap()]
    });
    windows.sort();
    assert_eq!(windows, vec![vec![0, 1, 2, 3], vec![4, 5, 6, 7]]);
}
