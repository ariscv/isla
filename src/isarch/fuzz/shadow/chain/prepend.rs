//! 模式 A 仅在前导路径上求解。撤销生成约束后，按真实安装输入独立重验整链。
use super::*;
use crate::isarch::resident::PathPositionSemantics;
use isla_lib::executor::program_control;

fn retirement<B: BV>(result: &Val<B>, shared: &SharedState<B>, isa: &dyn Isa, solver: &Solver<B>) -> Exp<Sym> {
    let accepts = |name| isa.outcome_ctor_can_retire(&zencode::decode(shared.symtab.to_str(name)));
    match result {
        Val::Unit => Exp::Bool(true),
        Val::Bool(b) => Exp::Bool(*b),
        Val::Symbolic(s) if solver.is_bool(*s) => Exp::Var(*s),
        Val::Ctor(name, _) => Exp::Bool(accepts(*name)),
        Val::Guarded(g, arms) => Exp::Ite(
            Box::new(Exp::Var(*g)),
            Box::new(retirement(&arms.0, shared, isa, solver)),
            Box::new(retirement(&arms.1, shared, isa, solver)),
        )
        .eval(),
        Val::SymbolicCtor(tag, choices) => {
            choices.keys().filter(|&&name| accepts(name)).fold(Exp::Bool(false), |other, name| {
                Exp::Or(Box::new(other), Box::new(Exp::Eq(Box::new(Exp::Var(*tag)), Box::new(name.to_smt())))).eval()
            })
        }
        _ => Exp::Bool(false),
    }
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
        let indices = self.by_clause.get(clause).map(Vec::as_slice).unwrap_or_default();
        let mut unknown = (!view.complete_at(pc, pc_name, Some(pc))).then_some(UnknownReason::IncompleteCoverage);
        let mut checked_lengths = BTreeSet::new();
        for (attempt, &index) in indices.iter().filter(|&&i| self.signatures[i].can_retire).enumerate() {
            if program_control::stopping() {
                return CancelledOrError(CertifyFatal::Stopped);
            }
            if budget.is_some_and(|n| attempt >= n) {
                return BudgetExhausted { had_unknown: unknown.is_some() };
            }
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
                    if !view.complete_at(slot, pc_name, Some(pc)) {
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
            let candidate = ctx.with_solver(&path.checkpoint, |solver| -> Result<Option<Sample>, ExecError> {
                let p = &path.path;
                let retire = retirement(&p.result, shared, isa, solver);
                solver.assert(retire);
                for (reg, address) in [(&p.pre[pc_name], pc), (&p.pre[next_name], next), (&p.post[next_name], next)] {
                    let condition = equal(reg, &u64_to_json_bits(address, width), shared, solver)?;
                    solver.assert(condition);
                }
                for (name, value) in &anchor.pre_registers {
                    if matches!(name.as_str(), "$encoding" | "$instruction") || isa.is_program_counter_register(name) {
                        continue;
                    }
                    let before = p.pre.get(name).map(|v| equal(v, value, shared, solver)).transpose()?;
                    let after = p.post.get(name).map(|v| equal(v, value, shared, solver)).transpose()?;
                    let condition = match (p.register_write_guards.get(name), after, before) {
                        (Some(guard), Some(post), pre) => {
                            Exp::Ite(Box::new(guard.clone()), Box::new(post), Box::new(pre.unwrap_or(Exp::Bool(true))))
                                .eval()
                        }
                        (_, Some(post), _) => post,
                        (_, None, Some(pre)) => pre,
                        (_, None, None) => continue,
                    };
                    solver.assert(condition);
                }
                p.bind_step_memory(solver, &BTreeMap::new(), &BTreeMap::new(), Some(anchor))?;
                if !solver.check_sat(SourceLoc::unknown()).is_sat()? {
                    return Ok(None);
                }
                let mode = if path.records.is_empty() { "fork" } else { "merge" };
                let mut sample = p.materialize(&mut Model::new(solver), shared, mode, path.signature, None)?;
                sample.sample_id = anchor.sample_id;
                sample.clause_id = path.clause_id.clone();
                // 前导未定义的后继输入来自整链初态。写后读不反向约束原值。
                for (name, value) in &anchor.pre_registers {
                    if !matches!(name.as_str(), "$encoding" | "$instruction")
                        && !sample.checks.written_registers.contains(name)
                        && !isa.is_program_counter_register(name)
                    {
                        sample.pre_registers.entry(name.clone()).or_insert_with(|| value.clone());
                    }
                }
                for cell in &anchor.pre_memory {
                    if !sample.pre_memory.iter().any(|c| c.address == cell.address) {
                        sample.pre_memory.push(cell.clone());
                    }
                }
                sample.pre_memory.sort_by_key(|c| c.address);
                for (&a, &tag) in &anchor.pre_tags {
                    if !sample.post_tags.contains_key(&a) {
                        sample.pre_tags.entry(a).or_insert(tag);
                    }
                }
                sample.checks.written_memory.extend(&anchor.checks.written_memory);
                let mut post = sample.post_memory.into_iter().map(|c| (c.address, c)).collect::<BTreeMap<_, _>>();
                post.extend(anchor.post_memory.iter().map(|c| (c.address, c.clone())));
                sample.post_memory = post.into_values().collect();
                sample.shadow = Some(ShadowSpec {
                    topology: "chained_sequence".into(),
                    chained_suffix: suffix.clone(),
                    ..Default::default()
                });
                Ok(Some(sample))
            });
            let result = match candidate {
                Ok(None) => continue,
                Ok(Some(input)) => {
                    prove_chain_with_steps_and_context(&input, false, view, shared, target, isa, Some(isa), ctx)
                }
                Err(e) => Err(e),
            };
            let result = match result {
                Ok(row) => Ok(row),
                Err(e) => CertifyOutcome::from_error(e),
            };
            match result {
                Ok(CertifyOutcome::Accepted(mut proof)) => {
                    if proof.judged.path_signature != path.signature
                        || proof.judged.sample.clause_id != path.clause_id
                        || proof.steps[1].path_signature != anchor.path_signature
                        || proof.steps[1].clause_id != anchor.clause_id
                        || anchor.pre_registers.iter().any(|(name, value)| {
                            !matches!(name.as_str(), "$encoding" | "$instruction")
                                && !isa.is_program_counter_register(name)
                                && proof.steps[1].pre_registers.get(name) != Some(value)
                        })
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
        unknown.map_or(ProvenUnsat, Unknown)
    }
}
