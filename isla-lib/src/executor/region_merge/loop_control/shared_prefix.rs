//! 共用一条首段前缀，只在共同调用返回后分配各片。
use super::*;
use crate::ir::regions::loop_control::{RecoverySlot, SharedPrefix};

#[derive(Clone)]
pub(in crate::executor) struct PendingLoopSplit<B> {
    scope: usize,
    plan: Arc<SharedPrefix>,
    entry: Retry<B>,
    binding: Val<B>,
    recovered: Option<Arc<Recovery<B>>>,
}

pub(super) struct Recovery<B> {
    plan: Arc<SharedPrefix>,
    values: Vec<Vec<Val<B>>>,
}

fn field<'a, B>(value: &'a Val<B>, path: &[Name]) -> Option<&'a Val<B>> {
    if let Some((name, path)) = path.split_first() {
        let Val::Struct(members) = value else { return None };
        field(members.get(name)?, path)
    } else {
        Some(value)
    }
}

fn set_field<B>(value: &mut Val<B>, path: &[Name], selected: Val<B>) {
    if let Some((name, path)) = path.split_first() {
        let Val::Struct(members) = value else { panic!("恢复槽的结构已验证") };
        set_field(members.get_mut(name).expect("恢复字段已验证"), path, selected);
    } else {
        *value = selected;
    }
}

impl<B: BV> Recovery<B> {
    pub(super) fn install(&self, frame: &mut LocalFrame<B>, index: usize) {
        for (slot, value) in self.plan.recovery.iter().zip(&self.values[index]) {
            let UVal::Init(binding) = frame.vars_mut().get_mut(&slot.name).expect("恢复槽已验证") else {
                panic!("恢复槽必须已初始化");
            };
            set_field(binding, &slot.fields, value.clone());
        }
    }
}

impl<B: BV> PendingLoopSplit<B> {
    fn owns(&self, frame: &LocalFrame<B>) -> bool {
        (self.entry.function, self.entry.depth) == (frame.function_name, frame.backtrace.len())
            && frame.local_state.speculative_access.as_ref().is_some_and(|access| access.call_scope == self.scope)
    }

    pub(super) fn is_entry(&self, frame: &LocalFrame<B>) -> bool {
        self.owns(frame) && self.entry.pc == frame.pc
    }

    pub(in crate::executor) fn remap(&mut self, remap: &crate::smt::SymRemap) {
        self.entry.remap(remap);
        self.binding = self.binding.remap_symbols(remap);
    }

    pub(in crate::executor) fn collect(&self, vars: &mut HashSet<Sym, ahash::RandomState>) {
        self.entry.collect(vars);
        self.binding.collect_symbolic_variables(vars);
    }

    pub(in crate::executor) fn compatible(&self, other: &Self) -> bool {
        self.scope == other.scope
            && self.entry.pc == other.entry.pc
            && Arc::ptr_eq(&self.plan, &other.plan)
            && self.binding == other.binding
            && match (&self.recovered, &other.recovered) {
                (None, None) => true,
                (Some(a), Some(b)) => Arc::ptr_eq(a, b),
                _ => false,
            }
    }
}

fn slot_value<'a, B: BV>(frame: &'a LocalFrame<B>, slot: &RecoverySlot) -> Option<&'a Val<B>> {
    let Some(UVal::Init(value)) = frame.vars().get(&slot.name) else { return None };
    field(value, &slot.fields)
}

fn concrete_value<B: BV>(value: &Val<B>, ty: &Ty<Name>, solver: &mut Solver<B>, info: SourceLoc) -> Option<Val<B>> {
    match value {
        Val::I64(_) | Val::I128(_) => Some(value.clone()),
        Val::Symbolic(sym) => {
            let domain = if solver.finite_domain_enabled() {
                solver.resolve_scalar(*sym, info)
            } else {
                solver.with_finite_domain(|solver| solver.resolve_scalar(*sym, info))
            };
            let (FiniteDomain::Known(values) | FiniteDomain::Bounded(values)) = domain else { return None };
            let [literal] = values.as_slice() else { return None };
            typed(literal, ty)
        }
        Val::Guarded(sym, values) => {
            let select = solver.structural_bool(&Var(*sym))?;
            concrete_value(if select { &values.0 } else { &values.1 }, ty, solver, info)
        }
        _ => None,
    }
}

/// 调用前先确认方向，再在小前缀中证明待恢复槽的具体值。此处只读取已执行的定义。
pub(in crate::executor) fn check_shared_prefix<B: BV>(
    frame: &mut LocalFrame<B>,
    solver: &mut Solver<B>,
) -> Result<(), ExecError> {
    let Some(pending) = &frame.pending_loop_split else { return Ok(()) };
    if !pending.owns(frame) {
        return Ok(());
    }
    let (order_pc, slot, [first, _, step]) = pending.plan.order;
    let rejected = || reject(frame, SpeculativeRejectReason::IncompatibleState);
    if frame.pc == order_pc {
        let Some(UVal::Init(Val::Struct(fields))) = frame.vars().get(&slot) else { return Err(rejected()) };
        if !matches!(fields.get(&first), Some(Val::I64(0) | Val::I128(0)))
            || !matches!(fields.get(&step), Some(Val::I64(1) | Val::I128(1)))
        {
            return Err(rejected());
        }
    }
    if pending.plan.region.join != RegionPoint::Instruction(frame.pc + 1) {
        return Ok(());
    }
    let Candidates::Finite { values, range } = &pending.entry.candidates else { unreachable!() };
    let bindings = pending
        .plan
        .recovery
        .iter()
        .map(|slot| Some((slot_value(frame, slot)?, &slot.ty)))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(rejected)?;
    let mut recovered = Vec::new();
    for candidate in &values[range.clone()] {
        let tx = solver.start_transaction_with_guard(Some(candidate.guard.clone()));
        let concrete = bindings
            .iter()
            .map(|(value, ty)| concrete_value(value, ty, solver, pending.entry.info))
            .collect::<Option<Vec<_>>>();
        solver.rollback_transaction(tx);
        recovered.push(concrete.ok_or_else(rejected)?);
    }
    let pending = frame.pending_loop_split.as_mut().unwrap();
    pending.recovered = Some(Arc::new(Recovery { plan: pending.plan.clone(), values: recovered }));
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(in crate::executor::region_merge) fn try_shared_prefix<'ir, 'task, B: BV>(
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    base: &mut LocalFrame<'ir, B>,
    retry: &mut Retry<B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
) -> Result<Option<usize>, ExecError> {
    let Candidates::Finite { values, range } = &retry.candidates else { return Ok(None) };
    let Target::Local(slot) = retry.target else { return Ok(None) };
    let execution = base.region_execution.as_ref().unwrap();
    if base.pending_loop_split.is_some()
        || execution.remote_cancel.is_some()
        || execution.remaining.is_some()
        || execution.additional_fragments.is_some()
        || !values[range.clone()].iter().all(|candidate| match candidate.value {
            Val::I64(n) => n > 0,
            Val::I128(n) => n > 0 && n <= i128::from(i64::MAX),
            _ => false,
        })
    {
        return Ok(None);
    }
    let sites = base.loop_control_sites.as_ref().expect("局部拆片必须已计算循环站点");
    let Some(site) =
        sites.iter().find(|site| site.region.as_ref().is_some_and(|region| Arc::ptr_eq(region, &execution.region)))
    else {
        return Ok(None);
    };
    let plan = site.shared_prefix.get_or_init(|| {
        let summaries = state.region_effect_summaries.get().expect("站点分析前已加载效应摘要");
        shared.function_regions.lock().unwrap()[&(base.function_name, true)].find_shared_prefix(
            site,
            &shared.type_info.structs,
            |function| summaries.get(&function).filter(|summary| !summary.non_returning).map(|summary| summary.effect),
        )
    });
    let Some(plan) = plan.clone() else { return Ok(None) };
    let Some(UVal::Init(binding)) = base.vars().get(&slot) else { unreachable!() };
    let RegionPoint::Instruction(boundary) = plan.region.join else { unreachable!() };
    let parent = base.region_arm.or_else(|| solver.current_logical_arm());
    let guard = retry.candidates.union(0);
    let save = solver.start_transaction();
    let owner = solver.new_logical_arm(parent);
    let mut trial = branch_arm(base, base.pc, guard, owner);
    let execution = trial.region_execution.as_mut().unwrap();
    execution.region = plan.region.clone();
    execution.verified_prefix = None;
    trial.pending_loop_split = Some(PendingLoopSplit {
        scope: trial.local_state.speculative_access.as_ref().unwrap().call_scope,
        plan: plan.clone(),
        entry: retry.clone(),
        binding: binding.clone(),
        recovered: None,
    });
    let errors = ArmErrorSink::new();
    let mut trial_fraction = fraction.clone();
    let started = std::time::Instant::now();
    let reach = trial.local_state.speculative_access.as_ref().unwrap().guard.clone().unwrap();
    let arm_save = solver.start_transaction_with_guard(Some(reach));
    let result = solver.with_logical_arm(owner, |solver| {
        advance_arm(
            tid,
            task_id,
            &mut trial_fraction,
            timeout,
            stop,
            &errors,
            &mut trial,
            state,
            shared,
            solver,
            true,
            arm_save,
            retry.info,
        )
    });
    let recovered = trial.pending_loop_split.take().and_then(|pending| pending.recovered);
    let ready = matches!(result, Ok(Some(true)))
        && trial.region_arrivals.is_empty()
        && errors.tasks.lock().unwrap().is_empty()
        && trial.pc == boundary
        && trial.function_name == base.function_name
        && trial.backtrace.len() == base.backtrace.len()
        && !prefix_commit::is_cut(&trial);
    if let (true, Some(recovered)) = (ready, recovered) {
        solver.commit_transaction();
        trial.region_execution = base.region_execution.clone();
        retry.pc = boundary;
        retry.shared = Some(recovered);
        *base = trial;
        if diagnostics::enabled() {
            eprintln!(
                "{}",
                serde_json::json!({
                    "kind":"loop_control_shared_prefix", "function":zencode::decode(shared.symtab.to_str(base.function_name)),
                    "entry":plan.region.branch_pc, "call":boundary - 1, "boundary":boundary,
                    "candidates":range.len(), "seconds":started.elapsed().as_secs_f64()
                })
            );
        }
        return Ok(Some(boundary));
    }
    solver.rollback_transaction(save);
    if let Err(error @ (ExecError::ProgramStopped | ExecError::Timeout)) = result {
        return Err(error);
    }
    if diagnostics::enabled() {
        eprintln!(
            "{}",
            serde_json::json!({
                "kind":"loop_control_shared_prefix_rollback", "function":zencode::decode(shared.symtab.to_str(base.function_name)),
                "entry":plan.region.branch_pc, "call":boundary - 1, "boundary":boundary,
                "seconds":started.elapsed().as_secs_f64(), "result":format!("{result:?}"), "pc":trial.pc
            })
        );
    }
    Ok(None)
}
