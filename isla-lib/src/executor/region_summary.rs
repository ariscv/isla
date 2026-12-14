//! 函数调用图的静态效应与终止摘要；不参与运行事务或记录输出。
use super::*;
use crate::ir::regions::{instruction_operands, EdgeKind, Region, RegionCfg, RegionOptions, RegionPoint};
use crate::primop::{self as effects, Effect};

#[cfg(test)]
mod tests;

#[cfg(test)]
thread_local! {
    static LOCAL_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static EFFECT_SUMMARY_BUILDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// 状态访问类型与宿主执行边界各自传播。
#[derive(Clone, Debug)]
pub(crate) struct FunctionEffect {
    pub effect: Effect,
    /// 只含全定义运算且正常返回。直接递归的递减性由调用点另证。
    pub(super) normal_body: bool,
    /// 仅当指定位置的实参为该具体构造子时，函数体才已证明全定义。
    defer_for_ctor: Vec<(usize, Name)>,
    pub non_returning: bool,
    pub(super) reads_tracked: bool,
    pub(super) rejection: Option<CachedReject>,
    pub(super) constant_return: Option<bool>,
}
impl FunctionEffect {
    pub(super) fn can_defer(&self) -> bool {
        self.normal_body && self.effect == Effect::Pure && self.rejection.is_none()
    }

    fn can_defer_with(&self, args: &[LocalSlot]) -> bool {
        self.can_defer()
            || (self.effect == Effect::Pure
                && self.rejection.is_none()
                && self.defer_for_ctor.iter().any(|&(i, tag)| args.get(i) == Some(&LocalSlot::Constructor(tag))))
    }

    fn join(&mut self, other: Self) -> bool {
        // 调用图不传播实参事实。任一被调函数不全定义时，具体标签也不能放行调用者。
        if !other.normal_body {
            self.defer_for_ctor.clear();
        }
        let changed = other.effect > self.effect
            || (self.normal_body && !other.normal_body)
            || (self.rejection.is_none() && other.rejection.is_some())
            || (self.reads_tracked && !other.reads_tracked);
        if other.rejection.is_some() && (other.effect > self.effect || self.rejection.is_none()) {
            self.rejection = other.rejection;
        }
        self.effect = self.effect.max(other.effect);
        self.normal_body &= other.normal_body;
        self.reads_tracked &= other.reads_tracked;
        changed
    }
}

/// 已加载的原语调用通常已改写为 Primop；特殊内建仍保留 Call 形态。
pub(super) fn direct_effect<B: BV>(instr: &Instr<Name, B>, shared: &SharedState<B>) -> Effect {
    if let Instr::PrimopVariadic(_, f, ..) = instr {
        return shared.variadic_effect(*f).unwrap_or(Effect::HostIo);
    }
    if let Some(effect) = effects::intrinsic_effect(instr) {
        return effect;
    }
    match instr {
        Instr::Call(_, _, function, _, _) if !shared.functions.contains_key(function) => match *function {
            REG_DEREF | READ_REGISTER_FROM_VECTOR => Effect::ReadsState,
            WRITE_REGISTER_FROM_VECTOR
            | RESET_REGISTERS
            | INTERRUPT_PENDING
            | INSTR_ANNOUNCE
            | ABSTRACT_CALL
            | ABSTRACT_PRIMOP => Effect::WritesState,
            INTERNAL_VECTOR_INIT | INTERNAL_VECTOR_UPDATE | ITE_PHI => Effect::Pure,
            // 与执行器 special_primop 的构造子路径一致：只构造载荷值，不调用不透明实现。
            _ if shared.type_info.union_ctors.contains(function) => Effect::Pure,
            _ => match shared.externs.get(function) {
                Some((_, _, name)) => effects::effect(name).unwrap_or(Effect::Unknown),
                None => effects::effect(&zencode::decode(shared.symtab.to_str(*function))).unwrap_or(Effect::Unknown),
            },
        },
        Instr::Call(..) => Effect::Pure,
        _ => unreachable!("非调用指令已经过原语效应分类"),
    }
}

impl<'ir, B: BV> SharedState<'ir, B> {
    pub(crate) fn effect_summaries(&self) -> &HashMap<Name, FunctionEffect> {
        self.region_effect_summaries.get_or_init(|| function_effect_summaries(self))
    }
}

mod total;
pub(super) use total::LocalSlot;

/// 入口缺项表示没有局部绑定，Uninit 表示已建槽但尚未赋值。汇合仅保留所有来边
/// 共有的事实。按指令位置先合并前向来边，避免每条来边都重新遍历整个后缀。
/// 只有入口和回边目标需要在处理后保留状态，以便再次到达时判定是否已收敛。
pub(super) fn local_effects<B: BV>(
    body: &[Instr<Name, B>],
    cfg: &RegionCfg,
    shared: &SharedState<B>,
    region: Option<&Region>,
    entry: HashMap<Name, LocalSlot>,
    bounded_access: Option<usize>,
) -> (Effect, bool) {
    if body.is_empty() {
        return (Effect::Pure, false);
    }
    let start = region.map_or(0, |r| r.branch_pc);
    let mut pending = std::collections::BTreeSet::from([start]);
    let mut inputs = HashMap::from([(start, entry)]);
    let mut effect = Effect::Pure;
    let mut total = true;
    while let Some(pc) = pending.pop_first() {
        let mut slots = if pc == start || cfg.predecessors(pc).any(|pred| pred >= pc) {
            inputs[&pc].clone()
        } else {
            inputs.remove(&pc).unwrap()
        };
        #[cfg(test)]
        LOCAL_VISITS.set(LOCAL_VISITS.get() + 1);
        let instr = &body[pc];
        // 无环区域入口的条件已由当前帧求值。回边会再次执行入口。
        if !region.is_some_and(|r| pc == start && !r.has_back_edge) {
            let (expressions, destination, implicit) = instruction_operands(instr);
            let mut reads = HashSet::new();
            reads.extend(implicit);
            for exp in &expressions {
                exp.collect_ids(&mut reads);
            }
            for name in reads {
                match slots.get(&name) {
                    Some(slot) => total &= *slot != LocalSlot::Uninit,
                    None if shared.type_info.enum_members.contains_key(&name)
                        && !shared.registers.contains_key(&name) =>
                    {
                        ()
                    }
                    None => effect = effect.max(Effect::ReadsState),
                }
            }
            // 先按写入前的槽求值，原地更新也不能提前覆盖操作数的位宽。
            let result = if total {
                expressions
                    .iter()
                    .map(|exp| total::total_expression(exp, &slots, &shared.type_info))
                    .collect::<Option<Vec<_>>>()
                    .and_then(|args| match instr {
                        Instr::Init(_, ty, ..) => Some(match args[0] {
                            LocalSlot::Init => LocalSlot::initialized(ty, &shared.type_info),
                            value => value,
                        }),
                        Instr::Copy(..) => Some(args[0]),
                        Instr::Decl(..) | Instr::Jump(..) | Instr::Goto(_) | Instr::End => Some(LocalSlot::Init),
                        Instr::PrimopUnary(_, f, ..) => total::unary(&effects::unary_effect_name(*f)?, args[0]),
                        Instr::PrimopBinary(..) if bounded_access == Some(pc) => {
                            matches!(args[0], LocalSlot::InitializedVector(_)).then_some(LocalSlot::Init)
                        }
                        Instr::PrimopBinary(_, f, ..) => {
                            total::binary(&effects::binary_effect_name(*f)?, args[0], args[1])
                        }
                        Instr::PrimopVariadic(_, f, ..) if direct_effect(instr, shared) == Effect::Pure => {
                            total::variadic(&effects::variadic_effect_name(*f)?, &args)
                        }
                        Instr::Call(_, false, callee, ..) => {
                            if let Some((_, ty, callee_body)) = shared.functions.get(callee) {
                                // 整函数摘要由调用图传播；局部出口只借用已收敛的非递归摘要。
                                region
                                    .is_none_or(|r| {
                                        !r.has_back_edge
                                            && shared.effect_summaries()[callee].can_defer_with(&args)
                                            && !callee_body
                                                .iter()
                                                .any(|i| matches!(i, Instr::Call(_, _, f, ..) if f == callee))
                                    })
                                    .then(|| LocalSlot::initialized(ty, &shared.type_info))
                            } else {
                                shared.type_info.union_ctors.contains(callee).then_some(LocalSlot::Constructor(*callee))
                            }
                        }
                        // Reset 可执行任意闭包，纯度分类不提供全定义保证。
                        _ => None,
                    })
            } else {
                None
            };
            total &= result.is_some();
            // 即使已经拒绝延后，也必须继续收集每条路径上的状态访问。
            let written = result.unwrap_or(LocalSlot::Init);
            match instr {
                Instr::Decl(name, ..) => {
                    slots.insert(*name, LocalSlot::Uninit);
                }
                Instr::Init(name, ..) => {
                    slots.insert(*name, written);
                }
                _ => (),
            }
            if let Some(loc) = destination {
                if !slots.contains_key(&loc.id()) || matches!(loc, Loc::Addr(_)) {
                    effect = effect.max(Effect::WritesState);
                }
                if let Loc::Id(name) = loc {
                    if let Some(slot) = slots.get_mut(name) {
                        *slot = written;
                    }
                } else {
                    total = false;
                }
            }
        }
        // 具体构造子的 Kind 直接返回布尔值，不会推演另一臂。符号标签仍须检查两臂。
        let known_jump = match instr {
            Instr::Jump(Exp::Kind(tag, base), ..) => match base.as_ref() {
                Exp::Id(name) => match slots.get(name) {
                    Some(LocalSlot::Constructor(actual)) => Some(actual != tag),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        let next = cfg.successors(pc).filter_map(|(point, edge)| match point {
            _ if matches!(edge, EdgeKind::Jump(taken) if known_jump == Some(!taken)) => None,
            RegionPoint::Instruction(next) if region.is_none_or(|r| next == start || r.nodes.contains(&next)) => {
                Some(next)
            }
            _ => None,
        });
        let mut next = next.peekable();
        while let Some(target) = next.next() {
            if let Some(old) = inputs.get_mut(&target) {
                let mut changed = false;
                old.retain(|name, slot| {
                    let Some(incoming) = slots.get(name) else {
                        changed = true;
                        return false;
                    };
                    if slot != incoming {
                        let common = slot.common(*incoming);
                        changed |= *slot != common;
                        *slot = common;
                    }
                    true
                });
                if changed {
                    pending.insert(target);
                }
            } else {
                pending.insert(target);
                if next.peek().is_none() {
                    inputs.insert(target, slots);
                    break;
                }
                inputs.insert(target, slots.clone());
            }
        }
    }
    (effect, total)
}

/// 仅当所有回边都属于同一个已证明单调且不回绕的计数循环，才允许整函数延后。
/// 动态入口仍交给 bounded_scan 在实际帧上证明。
fn counted_loop<B: BV>(body: &[Instr<Name, B>]) -> bool {
    use crate::ir::regions::{loop_control::Source, FunctionRegions};
    let analysis = FunctionRegions::with_options(body, RegionOptions::default());
    analysis.loop_controls(None).iter().any(|site| {
        let Source::Entry { iterations: Some(shape), .. } = &site.source else { return false };
        if !site.entry_pure
            || site.head != site.comparison
            || !body.iter().enumerate().all(|(pc, instr)| match instr {
                Instr::Jump(_, target, _) | Instr::Goto(target) if *target <= pc => {
                    *target == site.head && site.latches.contains(&pc)
                }
                Instr::Call(..) => false,
                _ => true,
            })
        {
            return false;
        }
        let initial = |name| {
            let def = body[..site.head].iter().rev().find(|instr| match instr {
                Instr::Decl(dest, ..) | Instr::Init(dest, ..) => *dest == name,
                _ => instruction_operands(instr).1.is_some_and(|loc| loc.id() == name),
            })?;
            match def {
                Instr::Init(_, _, Exp::I64(n), _) | Instr::Copy(_, Exp::I64(n), _) => Some(*n),
                _ => None,
            }
        };
        let (Some(start), Some(end), Some(step)) =
            (initial(shape.index), initial(shape.end), shape.step.map_or(Some(1), initial))
        else {
            return false;
        };
        shape.count(start, end, step).is_some()
    })
}

/// 从格底 Pure 开始，按调用图的 SCC 逆拓扑序处理；分量内迭代到最小不动点。
/// 递归边只传播已知效应。
fn function_effect_summaries<B: BV>(shared: &SharedState<B>) -> HashMap<Name, FunctionEffect> {
    #[cfg(test)]
    EFFECT_SUMMARY_BUILDS.with(|count| count.set(count.get() + 1));

    // 函数假设可以跳过实际函数体，原字面量返回不能代表这些调用的结果。
    let assumed: HashSet<_> =
        shared.function_assumptions.iter().map(|(function, _, _)| shared.symtab.lookup(function)).collect();
    let constant_returns: HashMap<_, _> = shared
        .functions
        .iter()
        .filter(|(function, _)| !assumed.contains(function))
        .filter_map(|(function, (_, ret_ty, body))| match (*ret_ty, *body) {
            (Ty::Bool, [Instr::Copy(Loc::Id(name), Exp::Bool(value), _), Instr::End]) if *name == RETURN => {
                Some((*function, *value))
            }
            _ => None,
        })
        .collect();
    let mut graph = petgraph::graph::DiGraph::<Name, ()>::new();
    let nodes: HashMap<_, _> = shared.functions.keys().map(|function| (*function, graph.add_node(*function))).collect();
    for (function, (_, _, body)) in &shared.functions {
        for instr in *body {
            if let Instr::Call(_, _, callee, _, _) = instr {
                if let Some(callee) = nodes.get(callee) {
                    graph.update_edge(nodes[function], *callee, ());
                }
            }
        }
    }
    let components = petgraph::algo::kosaraju_scc(&graph);
    let mut non_returning = HashSet::new();
    let mut terminating: HashMap<_, _> = shared.functions.keys().map(|function| (*function, false)).collect();
    for component in &components {
        let cfgs: Vec<_> = component
            .iter()
            .map(|node| {
                let function = graph[*node];
                (
                    function,
                    RegionCfg::new(
                        shared.functions[&function].2,
                        RegionOptions {
                            bounded_loops: false,
                            filter_assertion_failures: false,
                            recreated_slot_liveness: false,
                            have_exception: None,
                            terminal_calls: &[],
                        },
                    ),
                )
            })
            .collect();
        loop {
            let mut changed = false;
            for (function, cfg) in &cfgs {
                if !terminating[function]
                    && cfg.always_terminates(
                        shared.functions[function].2,
                        HAVE_EXCEPTION,
                        &non_returning,
                        &terminating,
                        true,
                    )
                {
                    *terminating.get_mut(function).unwrap() = true;
                    changed = true;
                }
                if !non_returning.contains(function)
                    && cfg.always_terminates(
                        shared.functions[function].2,
                        HAVE_EXCEPTION,
                        &non_returning,
                        &terminating,
                        false,
                    )
                {
                    changed |= non_returning.insert(*function);
                }
            }
            if !changed {
                break;
            }
        }
    }
    let terminal_calls: Vec<_> = non_returning.iter().copied().collect();
    // 效应只沿能继续执行的调用边传播；终止调用与其后的不可达指令不贡献效应。
    graph.clear_edges();
    let mut summaries = HashMap::new();
    for (function, (params, _, body)) in &shared.functions {
        let mut summary = FunctionEffect {
            effect: Effect::Pure,
            normal_body: !assumed.contains(function)
                && body.iter().all(|instr| match instr {
                    Instr::Exit(..) | Instr::Arbitrary | Instr::Monomorphize(..) => false,

                    Instr::Call(_, _, callee, ..) if callee != function => {
                        !non_returning.contains(callee) && terminating.get(callee) != Some(&false)
                    }
                    _ => true,
                }),
            defer_for_ctor: Vec::new(),
            non_returning: non_returning.contains(function),
            reads_tracked: true,
            rejection: None,
            constant_return: constant_returns.get(function).copied(),
        };
        let mut cfg = RegionCfg::new(
            body,
            RegionOptions {
                bounded_loops: false,
                filter_assertion_failures: false,
                recreated_slot_liveness: false,
                have_exception: None,
                terminal_calls: &terminal_calls,
            },
        );
        let branches = cfg.constant_branches(body, &constant_returns);
        cfg.retain_constant_branches(&branches);
        let entry = || {
            params
                .iter()
                .map(|(name, ty)| (*name, LocalSlot::initialized(ty, &shared.type_info)))
                .chain([(RETURN, LocalSlot::Uninit)])
                .collect()
        };
        let (effect, total) = local_effects(body, &cfg, shared, None, entry(), None);
        summary.effect = effect;
        for pc in cfg.reachable_instructions() {
            let instr = &body[pc];
            if matches!(instr, Instr::Call(_, _, callee, _, _) if non_returning.contains(callee)) {
                continue;
            }
            let mut effect = direct_effect(instr, shared);
            // 只有内建寄存器读取提供运行时快照。原语还可读取周期、内存和宿主状态。
            let reads_tracked = effect != Effect::ReadsState
                || matches!(instr, Instr::Call(_, _, REG_DEREF | READ_REGISTER_FROM_VECTOR, _, _));
            let rejection = if matches!(instr, Instr::Call(_, _, callee, _, _) if shared.functions.contains_key(callee))
            {
                None
            } else {
                instruction_effect(*function, pc, instr, shared, &HashMap::new())
            };
            if matches!(instr, Instr::Call(_, _, WRITE_REGISTER_FROM_VECTOR, _, _)) {
                effect = effect.max(Effect::WritesState);
            }
            summary.join(FunctionEffect {
                effect,
                defer_for_ctor: Vec::new(),
                normal_body: true,
                non_returning: false,
                reads_tracked,
                rejection,
                constant_return: None,
            });
            if let Instr::Call(_, _, callee, _, _) = instr {
                if let Some(callee) = nodes.get(callee) {
                    graph.update_edge(nodes[function], *callee, ());
                }
            }
        }
        if summary.can_defer() {
            let cyclic = body
                .iter()
                .enumerate()
                .any(|(pc, instr)| matches!(instr, Instr::Jump(_, target, _) | Instr::Goto(target) if *target <= pc));
            if cyclic {
                summary.normal_body = total && counted_loop(body);
            } else if !total {
                // 每次只固定一个联合形参，其余形参仍取通用事实。复用同一数据流，
                // 赋值会覆盖标签，汇合会丢弃不一致的标签，不能凭守卫推断载荷存在。
                for (index, (name, ty)) in params.iter().enumerate() {
                    let Ty::Union(union) = ty else { continue };
                    let Some(variants) = shared.type_info.unions.get(union) else { continue };
                    for (tag, _) in variants {
                        let mut specialized = entry();
                        specialized.insert(*name, LocalSlot::Constructor(*tag));
                        if local_effects(body, &cfg, shared, None, specialized, None) == (Effect::Pure, true) {
                            summary.defer_for_ctor.push((index, *tag));
                        }
                    }
                }
            }
        }
        summary.normal_body &= total;
        summaries.insert(*function, summary);
    }
    // kosaraju_scc 返回汇点优先的逆拓扑序，因此分量外的被调函数已收敛。
    for component in components {
        loop {
            let mut changed = false;
            for node in &component {
                let function = graph[*node];
                for callee in graph.neighbors(*node) {
                    let effect = summaries[&graph[callee]].clone();
                    changed |= summaries.get_mut(&function).unwrap().join(effect);
                }
            }
            if !changed {
                break;
            }
        }
    }
    summaries
}

pub(super) fn instruction_effect<B: BV>(
    function_name: Name,
    pc: usize,
    instr: &Instr<Name, B>,
    shared: &SharedState<B>,
    summaries: &HashMap<Name, FunctionEffect>,
) -> Option<CachedReject> {
    match instr {
        Instr::Call(_, _, function, _, _) if shared.functions.contains_key(function) => {
            let summary = summaries.get(function).expect("IR 函数必须有收敛的效应摘要");
            // 被调函数中的宿主调用检查延后到实际执行位置。
            return summary
                .rejection
                .as_ref()
                .filter(|rejection| !summary.non_returning && rejection.reason != SpeculativeRejectReason::HostIo)
                .cloned();
        }
        _ => (),
    }
    (direct_effect(instr, shared) == Effect::HostIo).then(|| {
        let detail = match instr {
            Instr::PrimopUnary(..) | Instr::PrimopBinary(..) | Instr::PrimopVariadic(..) => {
                let name = shared.primop_names.get(&std::ptr::from_ref(instr).addr()).cloned().unwrap_or_else(|| {
                    // 直接构造的原语指令只有实现指针，仍按现有保守规则选注册名。
                    let name = match instr {
                        Instr::PrimopUnary(_, f, ..) => effects::unary_effect_name(*f),
                        Instr::PrimopBinary(_, f, ..) => effects::binary_effect_name(*f),
                        Instr::PrimopVariadic(_, f, ..) => shared
                            .model_primops
                            .get(&(*f as usize))
                            .map(|(name, _)| name.to_string())
                            .or_else(|| effects::variadic_effect_name(*f)),
                        _ => unreachable!(),
                    };
                    name.map_or_else(|| Arc::from("未注册原语"), Arc::from)
                });
                RejectionDetail::StaticPrimitive(name)
            }
            Instr::PrimopReset(_, _, _, extern_name, _) => RejectionDetail::StaticReset(extern_name.map(|name| {
                let (_, _, primitive) = shared.externs.get(&name).expect("配置原语必须保留 extern 声明");
                Arc::from(*primitive)
            })),
            Instr::Call(_, _, name, ..) => RejectionDetail::StaticPrimitive(
                shared
                    .externs
                    .get(name)
                    .map_or_else(|| zencode::decode(shared.symtab.to_str(*name)), |(_, _, primop)| (*primop).to_owned())
                    .into(),
            ),
            _ => unreachable!("只有原语或特殊调用具有直接拒绝效应"),
        };
        CachedReject {
            reason: SpeculativeRejectReason::HostIo,
            detail,
            function: function_name,
            pc,
            location: stats::instr_source_loc(instr).unwrap_or(SourceLoc::unknown()),
        }
    })
}

#[derive(Clone, Debug)]
pub(super) struct CachedReject {
    pub reason: SpeculativeRejectReason,
    pub detail: RejectionDetail,
    pub function: Name,
    pub pc: usize,
    pub location: SourceLoc,
}
impl CachedReject {
    pub(super) fn error<B: BV>(self, frame: &LocalFrame<B>, stage: RejectionStage) -> ExecError {
        ExecError::SpeculativeReject {
            cause: None,
            reason: self.reason,
            provenance: RejectionProvenance::new(self.detail, stage, frame.region_arm),
            function: self.function,
            pc: self.pc,
            location: self.location,
        }
    }
}

/// 对静态终止调用做额外证明。任何能够经过其它出口的函数仍由原有准入拒绝。
pub(super) fn filtered_terminal_calls<B: BV>(
    shared: &SharedState<B>,
    summaries: &HashMap<Name, FunctionEffect>,
    limits: &ExecutionOptions,
) -> HashSet<Name> {
    let constructors: HashSet<_> = shared
        .type_info
        .union_ctors
        .iter()
        .copied()
        .filter(|ctor| {
            super::model_exception::filtered_constructor(&limits.filter_model_exceptions, *ctor, &shared.symtab)
        })
        .collect();
    let candidates: Vec<_> = shared
        .functions
        .iter()
        .filter(|(function, _)| summaries[*function].non_returning)
        .map(|(function, (_, _, body))| (*function, *body, RegionCfg::new(body, RegionOptions::default())))
        .collect();
    let mut proven = HashSet::new();
    loop {
        let previous = proven.len();
        for (function, body, cfg) in &candidates {
            if !proven.contains(function)
                && stops_at_filtered_exit(body, cfg, &constructors, &proven, shared, limits.filter_match_failures)
            {
                proven.insert(*function);
            }
        }
        if proven.len() == previous {
            return proven;
        }
    }
}

fn stops_at_filtered_exit<B: BV>(
    body: &[Instr<Name, B>],
    cfg: &RegionCfg,
    constructors: &HashSet<Name>,
    proven: &HashSet<Name>,
    shared: &SharedState<B>,
    filter_match_failures: bool,
) -> bool {
    use crate::ir::regions::RegionPoint;
    let mut pending = vec![RegionPoint::Instruction(0)];
    let mut visited = HashSet::new();
    while let Some(point) = pending.pop() {
        let RegionPoint::Instruction(pc) = point else { return false };
        if !visited.insert(pc) {
            continue;
        }
        let suffix = &body[pc..];
        match suffix {
            [Instr::Exit(ExitCause::MatchFailure, _), ..] if filter_match_failures => continue,
            // 从构造指令开始证明连续的 throw 序列。跳到序列中间的路径仍须独立证明。
            [Instr::Call(Loc::Id(slot), _, ctor, _, _), Instr::Copy(Loc::Id(exception), Exp::Id(source), _), Instr::Copy(Loc::Id(flag), Exp::Bool(true), _), ..]
                if constructors.contains(ctor)
                    && !shared.functions.contains_key(ctor)
                    && slot == source
                    && *exception == CURRENT_EXCEPTION
                    && *flag == HAVE_EXCEPTION =>
            {
                continue
            }
            [Instr::Call(Loc::Id(exception), _, ctor, _, _), Instr::Copy(Loc::Id(flag), Exp::Bool(true), _), ..]
                if constructors.contains(ctor)
                    && !shared.functions.contains_key(ctor)
                    && *exception == CURRENT_EXCEPTION
                    && *flag == HAVE_EXCEPTION =>
            {
                continue
            }
            [Instr::Call(_, _, callee, _, _), ..] if proven.contains(callee) => continue,
            [Instr::Call(_, _, callee, _, _), ..]
                if shared.functions.contains_key(callee) || !shared.type_info.union_ctors.contains(callee) =>
            {
                return false;
            }
            [] => return false,
            _ => (),
        }
        pending.extend(cfg.successors(pc).map(|(point, _)| point));
    }
    // 候选已通过有限终止证明。所有可达的终止边都必须被已过滤的出口或已证明调用截断。
    true
}
