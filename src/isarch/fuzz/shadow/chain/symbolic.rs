//! 模式 B 在锚点求解器的保存点内联合生成，各步共享同一个求解模型。
use super::*;
use isla_lib::{executor::RegionMergeRecord, primop::eq_anything};

/// 按槽位惰性展开后缀。空后缀也对应一次 P、Q 联合查询。
pub(super) fn combinations<'a, T: Copy>(
    choices: &'a [Vec<T>],
    mut stopping: impl FnMut() -> bool + 'a,
) -> impl Iterator<Item = Result<Vec<T>, CertifyFatal>> + 'a {
    let mut done = choices.iter().any(Vec::is_empty);
    let mut indices = vec![0; choices.len()];
    std::iter::from_fn(move || {
        if done {
            return None;
        }
        if stopping() {
            done = true;
            return Some(Err(CertifyFatal::Stopped));
        }
        let row = choices.iter().zip(&indices).map(|(slot, &i)| slot[i]).collect();
        // 最后一槽变化最快。全部进位时结束，无需计算组合总数。
        done = true;
        for (slot, i) in choices.iter().zip(&mut indices).rev() {
            *i += 1;
            if *i < slot.len() {
                done = false;
                break;
            }
            *i = 0;
        }
        Some(Ok(row))
    })
}

/// 顺序折叠同名寄存器。缺少本步前态且写未提交时，继续沿用更早的有效值。
fn link_registers<B: BV>(
    previous: &[&SamplePath<B>],
    path: &SamplePath<B>,
    shared: &SharedState<B>,
    isa: &dyn Isa,
    solver: &mut Solver<B>,
) -> Result<(), ExecError> {
    for (name, input) in &path.pre {
        if program_control::stopping() {
            return Err(ExecError::ProgramStopped);
        }
        if matches!(name.as_str(), "$instruction" | "$encoding")
            || isa.is_program_counter_register(name)
            || is_untraced_register(shared, name)
        {
            continue;
        }
        let mut matches = |value: &Val<B>| {
            let info = SourceLoc::unknown();
            let eq = eq_anything(value.clone(), input.clone(), solver, info)?;
            smt_value(&eq, info)
        };
        let mut condition = Exp::Bool(true);
        for step in previous {
            if let Some(before) = step.pre.get(name) {
                condition = matches(before)?;
            }
            if let Some(after) = step.post.get(name) {
                condition = match step.register_write_guards.get(name) {
                    Some(guard) => {
                        Exp::Ite(Box::new(guard.clone()), Box::new(matches(after)?), Box::new(condition)).eval()
                    }
                    None => matches(after)?,
                };
            }
        }
        solver.assert(condition);
    }
    Ok(())
}

pub(super) fn generate<B: BV>(
    candidate: Candidate<'_, '_, B>,
    q: &ResidentPath<B>,
    tail: &[&ResidentPath<B>],
    view: ResidentView<'_, B>,
    solver: &mut Solver<B>,
) -> Result<CertifyOutcome<Witness>, ExecError> {
    use CertifyOutcome::*;
    let Candidate { path: p, anchor, suffix, pc, next, width, shared, target, isa } = candidate;
    let (pc_name, next_name) = isa.chain_entry_registers().unwrap();
    let (first, records) = p.path.import_step(solver, &p.checkpoint, &p.records)?;
    bind_position(&first, pc, next, width, true, shared, isa, solver)?;
    let mut imported = Vec::new();
    for r in tail {
        imported.push(r.path.import_step(solver, &r.checkpoint, &r.records)?);
    }
    // 合并记录始终逐步解释，不把不同步骤的 record_id 放入同一张表。
    let mut steps = vec![(p, &first, records.as_slice()), (q, &q.path, &q.records[..])];
    steps.extend(tail.iter().zip(&imported).map(|(&r, (path, records))| (r, path, records.as_slice())));
    let mut paths = vec![&first];
    let mut slot = next;
    for (i, (&(resident, path, _), bytes)) in steps[1..].iter().zip(suffix).enumerate() {
        let nonfinal = i + 1 < suffix.len();
        if nonfinal && path.terminal != Terminal::Normal {
            return Ok(Rejected(JudgeReject::NoMatch));
        }
        if !view.clauses[&resident.clause_id].position_matches(resident.coverage.position, slot, pc_name)
            || matches!(path.pre.get(pc_name),Some(Val::Bits(old)) if old.lower_u64()!=slot)
        {
            return Ok(Unknown(UnknownReason::Relocation));
        }
        if !path.pre.contains_key(pc_name)
            || !path.pre.contains_key(next_name)
            || nonfinal && !path.post.contains_key(next_name)
        {
            return Ok(Unknown(UnknownReason::StateConflict));
        }
        let Some(end) = slot.checked_add(bytes.len() as u64) else {
            return Ok(Unknown(UnknownReason::AddressConflict));
        };
        if width < 64 && end >> width != 0 {
            return Ok(Unknown(UnknownReason::AddressConflict));
        }
        let Some(encoding) = path.pre.get("$encoding") else { return Ok(Unknown(UnknownReason::MissingInput)) };
        let Some(bits) = isa.encoding_le_bytes_to_bitstring(bytes) else { return Ok(Rejected(JudgeReject::NoMatch)) };
        let enc = equal(encoding, &json!({"bits":bits}), shared, solver)?;
        solver.assert(enc);
        bind_position(path, slot, end, width, nonfinal, shared, isa, solver)?;
        link_registers(&paths, path, shared, isa, solver)?;
        paths.push(path);
        slot = end;
    }
    SamplePath::bind_chain_memory(&paths, solver, &BTreeMap::new(), &BTreeMap::new(), None)?;
    let replay = target.bind_replay(&paths, Default::default(), shared, solver)?;
    let idle = crate::isarch::samples::idle_preference(paths[0], target, shared, solver);
    let sparse_mem_prefs = crate::isarch::samples::sparse_memory_preferences(&paths, &replay, solver)?;
    if !crate::isarch::samples::check_sat_with_sparse_preference(
        solver,
        &idle,
        &sparse_mem_prefs,
        isla_lib::smt::current_interruptible_deadline(),
    )? {
        return Ok(Rejected(JudgeReject::NoMatch));
    }

    let mut model = Model::new(solver);
    let mut samples = Vec::new();
    let mut classes = Vec::new();
    for (resident, path, records) in steps {
        let mode = if records.is_empty() { "fork" } else { "merge" };
        let mut sample = path.materialize(&mut model, shared, mode, resident.signature, None)?;
        sample.clause_id = resident.clause_id.clone();
        sample.sample_id = anchor.sample_id;
        classes.push(DagClassKey::new(
            &resident.clause_id,
            resident.signature,
            RegionMergeRecord::guard_vector(&mut model, records)?,
        ));
        samples.push(sample);
    }
    let base = &samples[0];
    let Some(mut state) = ChainState::from_parent(base, pc_name, next_name, isa) else {
        return Ok(Unknown(UnknownReason::StateConflict));
    };
    for (step, bytes) in samples[1..].iter().zip(suffix) {
        match state.try_merge_step(base, step, bytes.clone(), pc_name, next_name, shared, isa) {
            Ok(()) => (),
            Err(MergeReject::AddrConflict) => return Ok(Unknown(UnknownReason::AddressConflict)),
            Err(MergeReject::StateConflict) => return Ok(Unknown(UnknownReason::StateConflict)),
        }
        state.current_pc += bytes.len() as u64;
    }
    let mut candidate = state.finalize(base, pc_name, next_name);
    replay.concretize(&mut candidate, &mut model)?;
    candidate.shadow =
        Some(ShadowSpec { topology: "chained_sequence".into(), chained_suffix: suffix.to_vec(), ..Default::default() });
    Ok(Accepted(Witness { input: candidate, classes: Some(classes) }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn 空后缀槽位不展开十亿个前缀() {
        let choices = [vec![1; 1000], vec![2; 1000], vec![3; 1000], vec![]];
        let mut rows = combinations(&choices, || panic!("空槽位不应进入枚举"));
        assert!(rows.next().is_none());
    }

    #[test]
    fn 后缀按槽位顺序枚举并在中途传播停止() {
        let choices = [vec![1, 2], vec![3, 4]];
        let all = combinations(&choices, || false).collect::<Result<Vec<_>, _>>().unwrap();
        assert_eq!(all, [[1, 3], [1, 4], [2, 3], [2, 4]]);
        let stop = std::cell::Cell::new(false);
        let mut rows = combinations(&choices, || stop.get());
        assert_eq!(rows.next().unwrap().unwrap(), [1, 3]);
        assert_eq!(rows.next().unwrap().unwrap(), [1, 4]);
        stop.set(true);
        assert!(matches!(rows.next(), Some(Err(CertifyFatal::Stopped))));
        assert!(rows.next().is_none());
    }
}
