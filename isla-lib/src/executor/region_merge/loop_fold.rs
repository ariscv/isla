//! 折叠时优先运行可退出的臂。CFG 只决定访问顺序，是否折叠由实际到达帧决定。
use super::*;

pub(super) fn back_edge_predecessors(cfg: &crate::ir::regions::RegionCfg, region: &Region) -> HashSet<usize> {
    let mut predecessors = HashMap::<usize, Vec<usize>>::new();
    for pc in region.nodes.iter().copied().chain([region.branch_pc]) {
        for (target, _) in cfg.successors(pc) {
            if let RegionPoint::Instruction(target) = target {
                predecessors.entry(target).or_default().push(pc);
            }
        }
    }
    let mut reaches = HashSet::new();
    let mut pending = vec![region.branch_pc];
    while let Some(pc) = pending.pop() {
        if reaches.insert(pc) {
            if let Some(previous) = predecessors.remove(&pc) {
                pending.extend(previous);
            }
        }
    }
    reaches
}

/// 保留继续帧及每个原始出口的身份与事件可见性，仅合并等价的历史臂。
pub(super) fn compact_arms<'ir, B: BV>(
    exit_prefix: &mut [LocalFrame<'ir, B>],
    next: &mut LocalFrame<'ir, B>,
    arm_start: usize,
    solver: &mut Solver<B>,
) {
    let mut live: Vec<_> =
        exit_prefix.iter().chain([&*next]).map(|frame| frame.region_arm.expect("循环前沿必须属于逻辑臂")).collect();
    solver.compact_loop_arms(arm_start, &mut live);
    for (frame, id) in exit_prefix.iter_mut().chain(std::iter::once(&mut *next)).zip(live) {
        frame.region_arm = Some(id);
    }
}

/// 仅压缩已完成轮次的记录，保留完整状态和守卫供闭合时配对。
pub(super) fn compact_history<'ir, B: BV>(
    exit_prefix: &mut [LocalFrame<'ir, B>],
    next: &mut LocalFrame<'ir, B>,
    base: &LocalFrame<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) {
    for frame in exit_prefix.iter_mut().chain(std::iter::once(&mut *next)) {
        frame.region_merge_records.compact_loop_suffix(&base.region_merge_records, solver, info);
    }
}

#[cfg(test)]
pub(super) fn sample_frontiers<'ir, B: BV>(
    exit_prefix: &[LocalFrame<'ir, B>],
    next: &LocalFrame<'ir, B>,
    exit_ids: &Option<HashSet<usize>>,
    solver: &Solver<B>,
    arms_before: usize,
) {
    FOLD_SAMPLES.with_borrow_mut(|samples| {
        if let Some(samples) = samples {
            let frames = exit_prefix.iter().chain([next]);
            let (_, slots, reads) = MergeHistory::frontier_storage(frames.map(|f| &f.region_merge_records));
            samples.push([
                exit_prefix.len() + 1,
                slots,
                reads,
                exit_ids.as_ref().map_or(0, HashSet::len),
                solver.loop_arm_count(),
                solver.transaction_depth(),
                solver.loop_event_count(),
                arms_before - solver.loop_arm_count(),
            ]);
        }
    });
}

type ScalarSort = (smtlib::Ty, bool);

#[cfg(test)]
#[test]
fn loop_exit_closes_over_global_scalar_binding() {
    use crate::bitvector::b64::B64;

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let solver = Solver::<B64>::new(&context);
    let binding = Name::from_u32(1800);
    let instructions = [
        Instr::Jump(Exp::Id(binding), 3, SourceLoc::unknown()),
        Instr::Copy(Loc::Id(binding), Exp::Bool(true), SourceLoc::unknown()),
        Instr::Goto(0),
        Instr::End,
    ];
    let mut frame = LocalFrame::new(TOP_LEVEL_LET, &[], &Ty::Unit, None, &instructions);
    frame.lets_mut().insert(binding, UVal::Init(Val::Bool(false)));
    let region = Arc::new(Region {
        branch_pc: 0,
        join: RegionPoint::Instruction(3),
        has_back_edge: true,
        nodes: [1, 2].into_iter().collect(),
        kind: RegionKind::Reconvergent,
        local_variables: Default::default(),
    });
    let base = prepare_region_base(&frame, &region, 0, MergeMode::Adaptive, SourceLoc::unknown());
    assert!(exits_always_compatible(&base, &region, &solver));
}

fn expr_sort(exp: &Exp<Name>, id_sort: &impl Fn(Name) -> Option<ScalarSort>) -> Option<ScalarSort> {
    use smtlib::Ty as Sort;
    let boolean = (Sort::Bool, false);
    match exp {
        Exp::Bool(_) => Some(boolean),
        Exp::Bits(bits) if bits.len() > 0 => Some((Sort::BitVec(bits.len()), true)),
        Exp::I128(_) => Some((Sort::BitVec(128), false)),
        Exp::Id(name) => id_sort(*name),
        Exp::Call(Op::Eq | Op::Neq, args) if args.len() == 2 => {
            let first = expr_sort(&args[0], id_sort)?;
            (expr_sort(&args[1], id_sort)? == first).then_some(boolean)
        }
        Exp::Call(Op::Not, args) if args.len() == 1 => (expr_sort(&args[0], id_sort)? == boolean).then_some(boolean),
        Exp::Call(Op::And | Op::Or, args) if args.len() == 2 => {
            args.iter().all(|arg| expr_sort(arg, id_sort).as_ref() == Some(&boolean)).then_some(boolean)
        }
        _ => None,
    }
}

/// 只有证明所有可到达循环出口的状态可以无条件汇合，才可丢弃早期成员。
/// 这是对少量类型保持原语的归纳证明。未识别的赋值、调用及顺序约束交给闭合后的规划。
pub(super) fn exits_always_compatible<B: BV>(base: &LocalFrame<B>, region: &Region, solver: &Solver<B>) -> bool {
    use std::ptr::fn_addr_eq;
    type Sort = smtlib::Ty;

    // 具体机器整数不是严格汇合下的封闭类别。Sail 整数与定长位向量的
    // SMT 排序相同，但其表示不同，必须分别核对。
    let value_sort = |value: &Val<B>| match value {
        Val::Bool(_) => Some((Sort::Bool, false)),
        Val::I128(_) => Some((Sort::BitVec(128), false)),
        Val::Bits(bits) if bits.len() > 0 => Some((Sort::BitVec(bits.len()), true)),
        Val::Symbolic(sym) => match solver.scalar_sort(*sym) {
            Some(sort @ Sort::Bool) => Some((sort, false)),
            Some(sort @ Sort::BitVec(width)) if solver.is_sail_bitvector(*sym) && width > 0 => Some((sort, true)),
            Some(sort @ Sort::BitVec(128)) => Some((sort, false)),
            _ => None,
        },
        _ => None,
    };
    let type_sort = |ty: &Ty<Name>| match ty {
        Ty::Bool => Some((Sort::Bool, false)),
        Ty::I128 => Some((Sort::BitVec(128), false)),
        Ty::Bits(width) if *width > 0 => Some((Sort::BitVec(*width), true)),
        _ => None,
    };
    let slot_sort = |slot: &UVal<B>| match slot {
        UVal::Init(value) => value_sort(value),
        UVal::Uninit(ty) => type_sort(ty),
    };

    let access = base.local_state.speculative_access.as_ref().unwrap();
    // 已有状态可能来自外层推演。读、写寄存器必须拥有定长且非 relaxed 的基态。
    let reg_sort = |name: Name| {
        let regs = base.regs();
        if regs.contains_key(name) && regs.can_join_conditional_write(name) {
            value_sort(regs.get_last_if_initialized(name)?)
        } else {
            None
        }
    };
    if access.writes.read_regs.iter().chain(&access.writes.modified_regs).any(|&name| reg_sort(name).is_none()) {
        return false;
    }

    let id_sort = |name| {
        if let Some(slot) = base.vars().get(&name) {
            slot_sort(slot)
        } else if base.regs().contains_key(name) {
            reg_sort(name)
        } else {
            base.lets().get(&name).and_then(slot_sort)
        }
    };
    let destination_sort = |name| match base.vars().get(&name).or_else(|| base.lets().get(&name)) {
        Some(slot) => slot_sort(slot),
        None => reg_sort(name),
    };
    let expression_sort = |exp: &Exp<Name>| expr_sort(exp, &id_sort);

    let mut written = HashSet::new();
    let mut vector_inputs = HashSet::new();
    let mut return_sort = None;
    for pc in region.nodes.iter().copied().chain([region.branch_pc]) {
        let (slot, sort) = match &base.instrs[pc] {
            Instr::Goto(_) | Instr::End => continue,
            Instr::Jump(exp, ..) if expression_sort(exp) == Some((Sort::Bool, false)) => continue,
            Instr::Copy(Loc::Id(slot), exp, ..) => (*slot, expression_sort(exp)),
            Instr::PrimopBinary(Loc::Id(slot), f, a, b, _)
                if fn_addr_eq(*f, primop::add_int::<B> as primop::Binary<B>) =>
            {
                let sort = Some((Sort::BitVec(128), false));
                (
                    *slot,
                    sort.filter(|sort| {
                        expression_sort(a).as_ref() == Some(sort) && expression_sort(b).as_ref() == Some(sort)
                    }),
                )
            }
            Instr::PrimopBinary(Loc::Id(slot), f, Exp::Id(vector), index, _)
                if fn_addr_eq(*f, primop::vector_access::<B> as primop::Binary<B>)
                    && expression_sort(index) == Some((Sort::BitVec(128), false)) =>
            {
                vector_inputs.insert(*vector);
                let Some(UVal::Init(Val::Vector(values))) = base.vars().get(vector) else { return false };
                let sort = values.first().and_then(value_sort);
                (*slot, sort.filter(|sort| values.iter().all(|value| value_sort(value).as_ref() == Some(sort))))
            }
            Instr::PrimopVariadic(Loc::Id(slot), f, ..)
                if primop::variadic_effect(*f) == Some(primop::Effect::WritesMemory) =>
            {
                (*slot, Some((Sort::Bool, false)))
            }
            _ => return false,
        };
        let Some(sort) = sort else { return false };
        written.insert(slot);
        if slot == RETURN {
            if return_sort.as_ref().is_some_and(|previous| previous != &sort) {
                return false;
            }
            return_sort = Some(sort);
        } else if destination_sort(slot) != Some(sort) {
            return false;
        }
    }
    if !vector_inputs.is_disjoint(&written) {
        return false;
    }
    let Some(return_sort) = return_sort else { return true };
    if base.vars().get(&RETURN).and_then(slot_sort) == Some(return_sort) {
        return true;
    }
    // 入口可能用占位类型（例如将单元槽交给测试执行的函数体）。仅当每条
    // 到 End 的静态路径都先写入结果时，才允许跳过入口类型。
    let mut pending = vec![region.branch_pc];
    let mut seen = HashSet::new();
    while let Some(pc) = pending.pop() {
        if !seen.insert(pc) {
            continue;
        }
        match base.instrs.get(pc) {
            Some(Instr::Copy(Loc::Id(RETURN), ..))
            | Some(Instr::PrimopBinary(Loc::Id(RETURN), ..))
            | Some(Instr::PrimopVariadic(Loc::Id(RETURN), ..)) => (),
            Some(Instr::Goto(target)) => pending.push(*target),
            Some(Instr::Jump(_, target, _)) => pending.extend([*target, pc + 1]),
            Some(Instr::End) | None => return false,
            _ => pending.push(pc + 1),
        }
    }
    true
}
