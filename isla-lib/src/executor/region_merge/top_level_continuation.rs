//! 将已分组的顶层片段留在同一保存点，直到不兼容的局部槽停止可达读取。
use super::*;
use std::collections::{BTreeMap, BTreeSet};

mod suffix;
pub(in crate::executor) use suffix::limits_unreachable;

struct Continuation {
    region: Arc<Region>,
    dead_strings: Vec<Name>,
    written_register: Option<Name>,
}

/// 续行只经过无环的局部计算。遇到其它写入、外部调用或终止指令时，
/// 各组仍在原出口交付。
fn continuation<'ir, B: BV>(
    frame: &LocalFrame<'ir, B>,
    branch: &Region,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
) -> Option<Continuation> {
    let limits = state.execution_limits.as_ref()?;
    if frame.region_execution.is_some()
        || frame.stack_call.is_some()
        || !frame.backtrace.is_empty()
        || frame.region_arrivals.len() < 2
        || limits.merge_concrete_values
        || limits.ordered_events
    {
        return None;
    }
    let RegionPoint::Instruction(start) = branch.join else { return None };
    let arrivals = &frame.region_arrivals;
    if arrivals.iter().any(|arrival| {
        arrival.pc != start
            || arrival.function_name != frame.function_name
            || !std::ptr::eq(arrival.instrs, frame.instrs)
            || arrival.backtrace.len() != frame.backtrace.len()
    }) {
        return None;
    }
    // 根交付会给每个被写寄存器补发一条无条件写。继续合并不同写足迹会改变逐输入的迹。
    let first_writes = &arrivals[0].local_state.speculative_access.as_ref().unwrap().writes.modified_regs;
    if arrivals[1..]
        .iter()
        .any(|part| &part.local_state.speculative_access.as_ref().unwrap().writes.modified_regs != first_writes)
    {
        return None;
    }
    let declarations: HashSet<_> = frame
        .instrs
        .iter()
        .filter_map(|instr| match instr {
            Instr::Decl(name, ..) | Instr::Init(name, ..) => Some(*name),
            _ => None,
        })
        .collect();
    let mut different_strings: Vec<_> = frame
        .vars()
        .keys()
        .filter(|&&name| name != RETURN && declarations.contains(&name))
        .filter_map(|&name| {
            let Some(UVal::Init(Val::String(first))) = arrivals[0].vars().get(&name) else {
                return None;
            };
            arrivals[1..]
                .iter()
                .any(|part| matches!(part.vars().get(&name), Some(UVal::Init(Val::String(value))) if first != value))
                .then_some(name)
        })
        .collect();
    if different_strings.is_empty() {
        return None;
    }

    different_strings.sort_unstable();
    let summaries =
        state.region_effect_summaries.get_or_init(|| function_effect_summaries(shared, limits.region_global_state));
    with_function_regions(frame, shared, summaries, true, |analysis| {
        let cfg = analysis.cfg();
        let mut join = start;
        while different_strings.iter().any(|name| !analysis.slot_unused_at(join, *name)) {
            let RegionPoint::Instruction(next) = cfg.immediate_postdominator(join).ok()? else { return None };
            if next <= join {
                return None;
            }
            join = next;
        }
        if join == start {
            // 此处没有续行消费。严格值模式仍交付原先已形成的字符串组。
            return None;
        }

        // PC 向前推进，因此每个指令只分析一次。合流只保留每个前驱都已建立的局部槽。
        let live_locals = arrivals[0]
            .vars()
            .keys()
            .filter(|name| arrivals[1..].iter().all(|part| part.vars().contains_key(name)))
            .copied()
            .collect::<HashSet<_>>();
        let mut nodes = BTreeSet::new();
        let mut written_register = None;
        let mut pending = BTreeMap::from([(start, live_locals)]);
        while let Some((pc, mut locals)) = pending.pop_first() {
            if pc == join {
                continue;
            }
            nodes.insert(pc);
            let safe = match &frame.instrs[pc] {
                Instr::Decl(name, ..) | Instr::Init(name, ..) => {
                    locals.insert(*name);
                    true
                }
                Instr::Goto(_) => true,
                Instr::Jump(exp, _, info) => {
                    crate::ir::regions::exception_polarity(exp, HAVE_EXCEPTION).is_none()
                        && limits.merge_mode(frame.function_name, *info, None) == MergeMode::Adaptive
                }
                Instr::Copy(Loc::Id(name), _, _) => locals.contains(name),
                Instr::PrimopUnary(Loc::Id(name), primop, ..) => {
                    locals.contains(name) && primop::unary_effect(*primop) == Some(primop::Effect::Pure)
                }
                Instr::PrimopBinary(Loc::Id(name), primop, ..) => {
                    locals.contains(name) && primop::binary_effect(*primop) == Some(primop::Effect::Pure)
                }
                Instr::PrimopVariadic(Loc::Id(name), primop, ..) => {
                    locals.contains(name) && primop::variadic_effect(*primop) == Some(primop::Effect::Pure)
                }
                Instr::Call(Loc::Id(name), _, callee, ..)
                    if frame.function_assumptions.is_empty()
                        && summaries.get(callee).is_some_and(|summary| {
                            summary.effect == primop::Effect::Pure
                                && !summary.non_returning
                                && summary.rejection.is_none()
                        }) =>
                {
                    if locals.contains(name) {
                        true
                    } else if written_register.is_none()
                        && !first_writes.contains(name)
                        && !frame.lets().contains_key(name)
                        && frame.regs().contains_key(*name)
                        && !frame.regs().is_relaxed(*name)
                        && matches!(shared.registers.get(name), Some(Ty::Bool | Ty::Bits(_)))
                    {
                        // 调用体只读实参。唯一的外部写入来自它的返回目的槽。
                        written_register = Some(*name);
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if !safe {
                return None;
            }
            for (point, _) in cfg.successors(pc) {
                match point {
                    RegionPoint::Instruction(next) if pc < next && next <= join => {
                        pending
                            .entry(next)
                            .and_modify(|names| names.retain(|name| locals.contains(name)))
                            .or_insert_with(|| locals.clone());
                    }
                    _ => return None,
                }
            }
        }
        let local_variables = nodes
            .iter()
            .filter_map(|&pc| match &frame.instrs[pc] {
                Instr::Decl(name, ..) | Instr::Init(name, ..)
                    if *name != RETURN && analysis.slot_unused_at(join, *name) =>
                {
                    Some(*name)
                }
                _ => None,
            })
            .collect();
        let region = Arc::new(Region {
            branch_pc: branch.branch_pc,
            has_back_edge: false,
            join: RegionPoint::Instruction(join),
            nodes,
            kind: crate::ir::regions::RegionKind::Reconvergent,
            local_variables,
        });
        Some(Continuation { region, dead_strings: different_strings, written_register })
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_join<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    branch: &Region,
    condition: Sym,
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    sink: &S,
    frame: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<RegionResult>, ExecError> {
    let limits = state.execution_limits.as_ref().expect("区域续行需要执行配置");
    let mode = policy(frame, state, info);
    if mode != MergeMode::Adaptive
        || state.pc_limit.is_some()
        || state.region_step_budget().is_some()
        || crate::config::RegionOptions::current().merge_depth_limit().is_some()
        || limits.max_region_fragments.is_some()
        || stop.is_some()
        || !shared.probes.is_empty()
        || !shared.probe_functions.is_empty()
        || solver.transaction_has_observable_events(false)
    {
        return Ok(None);
    }
    let Some(Continuation { region, dead_strings, written_register }) = continuation(frame, branch, state, shared)
    else {
        return Ok(None);
    };
    if !unrestricted_adaptive(state, mode)
        && frame.region_arrivals.iter().any(|part| !limits_unreachable(part, solver, shared, limits))
    {
        return Ok(None);
    }
    let original = std::mem::take(&mut frame.region_arrivals);
    let mut candidate = frame.clone();
    let mut arms = original.clone();
    frame.region_arrivals = original;
    let tx = solver.start_transaction();
    let mut base = prepare_region_base(&candidate, &region, 1, MergeMode::Adaptive, state, info);
    for arm in &mut arms {
        arm.region_execution = base.region_execution.clone();
        arm.speculation_mode = base.speculation_mode;
        // 续行若被证为空，只撤销续行事件，原交付组的事件仍属于父保存点。
        arm.region_arm = Some(solver.new_logical_arm(arm.region_arm));
    }
    let mut arm = base.clone();
    arm.region_arrivals = arms;
    let pending = ArmErrorSink::new();
    let advance_tx = solver.start_transaction();
    let result = advance_region_arm(
        tid, task_id, fraction, timeout, stop, &pending, &mut arm, state, shared, solver, true, advance_tx, info,
    )
    .and_then(|alive| {
        let mut reached = if !alive {
            Vec::new()
        } else if arm.region_arrivals.is_empty() {
            vec![arm]
        } else {
            std::mem::take(&mut arm.region_arrivals)
        };
        if solver.transaction_has_observable_events(written_register.is_some()) {
            return Err(reject(frame, SpeculativeRejectReason::StateEffect));
        }
        if reached.iter().any(|part| region.join != RegionPoint::Instruction(part.pc) || prefix_commit::is_cut(part)) {
            return Err(reject(frame, SpeculativeRejectReason::RegionEscaped));
        }
        // 局部字符串失活不意味着它产生的布尔值、地址或控制选择可改变表示。
        // 无法证明所有后继接受合并表示时，回滚这次续行，保留原始到达组。
        if suffix::certified(&reached, solver, shared, limits, timeout).is_none() {
            return Err(reject(frame, SpeculativeRejectReason::IncompatibleState));
        }
        if let Some(reg) = written_register {
            for part in &mut reached {
                if !part.local_state.speculative_access.as_ref().unwrap().writes.modified_regs.contains(&reg) {
                    return Err(reject(frame, SpeculativeRejectReason::IncompatibleState));
                }
                // 拼接结果与定长位向量等价。统一表示后仍按原守卫选择返回值。
                if let Some(value @ Val::MixedBits(_)) = part.regs().get_last_if_initialized(reg) {
                    let value = crate::primop_util::replace_mixed_bits(value.clone(), solver, info)?;
                    part.regs_mut().assign(reg, value, shared);
                }
            }
        }
        // 活跃性只用于选择汇合表示。collector 仍能根据完整守卫读取旧字符串。
        let mut saved = Vec::new();
        for name in dead_strings {
            let mut choices: BTreeMap<String, smtlib::Exp<Sym>> = BTreeMap::new();
            for part in &mut reached {
                let Some(UVal::Init(Val::String(value))) = part.vars_mut().remove(&name) else {
                    return Err(reject(frame, SpeculativeRejectReason::IncompatibleState));
                };
                let guard = part.local_state.speculative_access.as_ref().unwrap().guard.as_ref().unwrap();
                choices
                    .entry(value)
                    .and_modify(|old| *old = smtlib::Exp::Or(Box::new(old.clone()), Box::new(guard.clone())))
                    .or_insert_with(|| guard.clone());
            }
            base.vars_mut().remove(&name);
            let mut choices = choices.into_iter();
            if let Some((value, _)) = choices.next() {
                let value = choices.fold(Val::String(value), |other, (value, guard)| {
                    let guard = match guard {
                        smtlib::Exp::Var(sym) => sym,
                        guard => solver.define_const(guard, info),
                    };
                    Val::Guarded(guard, Box::new((Val::String(value), other)))
                });
                saved.push((name, UVal::Init(value)));
            }
        }
        for part in &reached {
            promote_initials(&mut base, part, solver);
        }
        let outcome = finish_arrivals(
            next_region_record(),
            condition,
            &region,
            false,
            true,
            &base,
            [reached, Vec::new()],
            &mut candidate,
            state,
            shared,
            solver,
            info,
        )?;
        if matches!(outcome, RegionResult::Merged) {
            candidate.vars_mut().extend(saved);
        } else {
            for part in &mut candidate.region_arrivals {
                part.vars_mut().extend(saved.iter().cloned());
            }
        }
        Ok(outcome)
    });
    match result {
        Ok(result) => {
            solver.commit_transaction();
            *frame = candidate;
            pending.forward(sink);
            Ok(Some(result))
        }
        Err(error) => {
            solver.rollback_transaction(tx);
            match error {
                ExecError::SpeculativeReject { .. } | ExecError::Timeout => Ok(None),
                error if error.query_failure().is_some() => Ok(None),
                _ => Err(error),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn collector_reads_original_strings_after_last_use_join() {
        for max_forks in [None, Some(8)] {
            check_collector_after_last_use_join(max_forks);
        }
    }

    fn check_collector_after_last_use_join(max_forks: Option<u32>) {
        use smtlib::Exp::{Bool, Eq, Var};
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let info = SourceLoc::unknown();
        let mut shared = SharedState::<B64>::empty(Symtab::new());
        let function = shared.symtab.intern("zlate_join");
        let input = shared.symtab.intern("zinput");
        let label = shared.symtab.intern("zlabel");
        let write = |text: &str| Instr::Copy(Loc::Id(label), Exp::String(text.into()), info);
        let body = [
            Instr::Decl(label, Ty::String, info),
            Instr::Jump(Exp::Id(input), 4, info),
            write("p"),
            Instr::Goto(5),
            write("q"),
            Instr::PrimopBinary(
                Loc::Id(RETURN),
                primop::binary_primops()["eq_string"],
                Exp::Id(label),
                Exp::String("p".into()),
                info,
            ),
            Instr::End,
        ];
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let selector = solver.declare_const(smtlib::Ty::Bool, info);
        let frame =
            LocalFrame::new(function, &[(input, &Ty::Bool)], &Ty::Bool, Some(&[Val::Symbolic(selector)]), &body);
        let mut limits = ExecutionLimits::default().with_path_merging(true);
        limits.max_forks_per_path = max_forks;
        limits.merge_concrete_values = false;
        let state = TaskState::new().with_execution_limits(limits);
        let observed = Mutex::new(Vec::new());
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            &shared,
            &observed,
            &move |_, _, outcome, _, mut solver, observed| {
                let (result, frame) = match outcome {
                    Ok((Run::Finished(value), frame)) => (value, frame),
                    _ => panic!("夹具必须正常结束"),
                };
                let UVal::Init(value) = &frame.vars()[&label] else {
                    panic!("collector 必须能读取已初始化的局部值")
                };
                let point = checkpoint(&mut solver);
                let context = Context::new(Config::new());
                let mut rows = Vec::new();
                for input in [false, true] {
                    let mut model_solver = Solver::from_checkpoint(&context, point.clone());
                    model_solver.assert(Eq(Box::new(Var(selector)), Box::new(Bool(input))));
                    if model_solver.check_sat(info) == SmtResult::Sat {
                        let mut model = Model::new(&model_solver);
                        rows.push((input, model.get_val(value).unwrap(), model.get_val(&result).unwrap()));
                    }
                }
                observed.lock().unwrap().push(rows);
            },
        );
        assert_eq!(
            observed.into_inner().unwrap(),
            vec![vec![
                (false, Val::String("p".into()), Val::Bool(true)),
                (true, Val::String("q".into()), Val::Bool(false))
            ]]
        );
    }

    #[derive(Clone, Copy, Debug)]
    enum Consumer {
        Assert,
        Write,
    }

    #[derive(Clone, Debug)]
    struct ConcreteAddressWrites;

    impl crate::memory::MemoryCallbacks<B64> for ConcreteAddressWrites {
        fn symbolic_read(
            &self,
            _: &[crate::memory::Region<B64>],
            _: &mut Solver<B64>,
            _: &Val<B64>,
            _: &Val<B64>,
            _: u32,
            _: &Option<Val<B64>>,
            _: &crate::smt::ReadOpts,
        ) -> (Val<B64>, bool) {
            panic!("本夹具只写内存")
        }

        fn symbolic_write(
            &mut self,
            _: &[crate::memory::Region<B64>],
            solver: &mut Solver<B64>,
            result: Sym,
            _: &Val<B64>,
            address: &Val<B64>,
            _: &Val<B64>,
            _: u32,
            _: &Option<Val<B64>>,
            _: &crate::smt::WriteOpts,
        ) -> bool {
            assert_eq!(solver.transaction_depth(), 0, "不透明回调必须由普通任务执行");
            solver.assert_eq(smtlib::Exp::Var(result), smtlib::Exp::Bool(matches!(address, Val::Bits(_))));
            false
        }

        fn symbolic_write_tag(
            &mut self,
            _: &[crate::memory::Region<B64>],
            _: &mut Solver<B64>,
            _: Sym,
            _: &Val<B64>,
            _: &Val<B64>,
            _: &Val<B64>,
        ) {
            panic!("本夹具只写数据")
        }
    }

    fn guarded_string_consumer(consumer: Consumer, in_caller: bool, strategy: Option<crate::config::MergeStrategy>) {
        use smtlib::Exp::{Bool, Eq, Var};

        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let info = SourceLoc::unknown();
        let mut shared = SharedState::<B64>::empty(Symtab::new());
        let caller = shared.symtab.intern("zcaller");
        let callee = shared.symtab.intern("zcallee");
        let input = shared.symtab.intern("zinput");
        let label = shared.symtab.intern("zlabel");
        let flag = shared.symtab.intern("zflag");
        let addr = shared.symtab.intern("zaddr");
        let unit = shared.symtab.intern("zunit");
        let copy = |dest, exp| Instr::Copy(Loc::Id(dest), exp, info);
        let mut body = vec![
            Instr::Decl(label, Ty::String, info),
            Instr::Decl(flag, Ty::Bool, info),
            Instr::Decl(addr, Ty::Bits(64), info),
            Instr::Jump(Exp::Id(input), 7, info),
            copy(label, Exp::String("p".into())),
            copy(addr, Exp::Bits(B64::new(0x1000, 64))),
            Instr::Goto(9),
            copy(label, Exp::String("q".into())),
            copy(addr, Exp::Bits(B64::new(0x1001, 64))),
            Instr::PrimopBinary(
                Loc::Id(flag),
                primop::binary_primops()["eq_string"],
                Exp::Id(label),
                Exp::String("p".into()),
                info,
            ),
        ];
        let action = match consumer {
            Consumer::Assert => vec![
                Instr::Decl(unit, Ty::Unit, info),
                Instr::PrimopBinary(
                    Loc::Id(unit),
                    primop::binary_primops()["pessimistic_assert"],
                    Exp::Id(flag),
                    Exp::String("must be p".into()),
                    info,
                ),
                copy(RETURN, Exp::Bool(true)),
                Instr::End,
            ],
            Consumer::Write => vec![
                Instr::PrimopVariadic(
                    Loc::Id(RETURN),
                    primop::variadic_primops()["platform_write_mem"],
                    vec![Exp::Unit, Exp::I128(64), Exp::Id(addr), Exp::I128(1), Exp::Bits(B64::new(0x5a, 8))],
                    info,
                ),
                Instr::End,
            ],
        };
        let root = if in_caller {
            assert!(matches!(consumer, Consumer::Assert));
            body.extend([copy(RETURN, Exp::Id(flag)), Instr::End]);
            let callee_body: &'static _ = Box::leak(body.into_boxed_slice());
            shared.functions.insert(callee, (vec![(input, &Ty::Bool)], &Ty::Bool, callee_body));
            body = vec![
                Instr::Decl(flag, Ty::Bool, info),
                Instr::Call(Loc::Id(flag), false, callee, vec![Exp::Id(input)], info),
            ];
            caller
        } else {
            // 调用发生在新汇合点之后的另一条 CFG 路径中。
            body.extend([Instr::Goto(11)]);
            caller
        };
        body.extend(action);
        let root_body: &'static _ = Box::leak(body.into_boxed_slice());

        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let selector = solver.declare_const(smtlib::Ty::Bool, info);
        let mut frame =
            LocalFrame::new(root, &[(input, &Ty::Bool)], &Ty::Bool, Some(&[Val::Symbolic(selector)]), root_body);
        if matches!(consumer, Consumer::Write) {
            frame.memory_mut().set_client_info(Box::new(ConcreteAddressWrites));
        }
        let mut limits = ExecutionLimits::default().with_path_merging(strategy.is_some());
        limits.merge_concrete_values = false;
        if let Some(strategy) = strategy {
            limits.merge_strategy = strategy;
        }
        let state = TaskState::new().with_execution_limits(limits);
        let observed = Mutex::new(Vec::new());
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            &shared,
            &observed,
            &move |_, _, outcome, _, mut solver, observed| {
                let value = match outcome {
                    Ok((Run::Finished(value), _)) => Some(value),
                    Err((ExecError::AssertionFailure(..), _)) => None,
                    _ => panic!("应正常完成或报告原断言失败"),
                };
                let writes: Vec<_> = solver
                    .trace()
                    .to_vec()
                    .into_iter()
                    .filter_map(|event| match event {
                        Event::WriteMem { address, data, bytes: 1, .. } => {
                            assert_eq!(*data, Val::Bits(B64::new(0x5a, 8)));
                            Some(address.clone())
                        }
                        _ => None,
                    })
                    .collect();
                let point = checkpoint(&mut solver);
                let context = Context::new(Config::new());
                for input in [false, true] {
                    let mut model_solver = Solver::from_checkpoint(&context, point.clone());
                    model_solver.assert(Eq(Box::new(Var(selector)), Box::new(Bool(input))));
                    if model_solver.check_sat(info) != SmtResult::Sat {
                        continue;
                    }
                    let mut model = Model::new(&model_solver);
                    let result = value.as_ref().map(|value| model.get_val(value).unwrap());
                    observed.lock().unwrap().push((input, result, writes.clone()));
                }
            },
        );
        let mut rows = observed.into_inner().unwrap();
        rows.sort_by_key(|(input, ..)| *input);
        let expected = match consumer {
            Consumer::Assert => [(false, Some(Val::Bool(true)), Vec::new()), (true, None, Vec::new())],
            Consumer::Write => [
                (false, Some(Val::Bool(true)), vec![Val::Bits(B64::new(0x1000, 64))]),
                (true, Some(Val::Bool(true)), vec![Val::Bits(B64::new(0x1001, 64))]),
            ],
        };
        assert_eq!(rows, expected, "{consumer:?}, caller={in_caller}, {strategy:?}");
    }

    #[test]
    fn top_level_continuation_keeps_pessimistic_assertion_domains() {
        for strategy in [None, Some(crate::config::MergeStrategy::Recursive), Some(crate::config::MergeStrategy::Flat)]
        {
            guarded_string_consumer(Consumer::Assert, false, strategy);
        }
    }

    #[test]
    fn top_level_continuation_keeps_pessimistic_assertion_domains_in_caller() {
        for strategy in [None, Some(crate::config::MergeStrategy::Recursive), Some(crate::config::MergeStrategy::Flat)]
        {
            guarded_string_consumer(Consumer::Assert, true, strategy);
        }
    }

    #[test]
    fn top_level_continuation_keeps_opaque_write_operands_concrete() {
        for strategy in [None, Some(crate::config::MergeStrategy::Recursive), Some(crate::config::MergeStrategy::Flat)]
        {
            guarded_string_consumer(Consumer::Write, false, strategy);
        }
    }
}
