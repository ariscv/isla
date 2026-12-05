use super::*;
use crate::ir::Ty;
use crate::source_loc::SourceLoc;
use dataflow::Conversion;

mod dataflow;
mod register_index;
mod segment_width;
mod shared_prefix;
use dataflow::{
    address_taken, destination, local_projection, Def, Primitives, Relation, SegmentArithmetic, Slice, Term,
};
pub(crate) use register_index::{bank_size, IndexParameters};
pub(crate) use segment_width::{SegmentWidth, WidthInput};
pub(crate) use shared_prefix::{RecoverySlot, SharedPrefix};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Source {
    Parameter(Name),
    Local { pc: usize, slot: Name },
    RegisterIndex { pc: usize, slot: Name, registers: usize },
    Order { pc: usize, function: Name, slot: Name },
    CallResult { pc: usize, slot: Name, fields: Arc<[Name]>, forwarded_by: Vec<Name> },
    Entry { pc: usize, slots: Arc<[(Name, Ty<Name>)]>, iterations: Option<EntryIterations> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct EntryIterations {
    pub index: Name,
    pub end: Name,
    pub step: Option<Name>,
    pub indexed: bool,
    pub increment: i64,
    pub inclusive: bool,
    pub ascending: bool,
    pub exit_when: bool,
}

impl EntryIterations {
    pub(crate) fn count(&self, start: i64, end: i64, step: i64) -> Option<i128> {
        let start = i128::from(start);
        let end = i128::from(end);
        let distance = if self.ascending { end - start } else { start - end } + i128::from(self.inclusive);
        if distance <= 0 {
            return Some(0);
        }
        let step = i128::from(step) * i128::from(self.increment);
        if step == 0 || (step > 0) != self.ascending || i64::try_from(step).is_err() {
            return None;
        }
        let stride = step.abs();
        let count = (distance + stride - 1) / stride;
        // 最后一轮更新仍按 I64 执行，回绕不能用单调轮数替代。
        i64::try_from(start + count * step).ok()?;
        Some(count)
    }
}

#[derive(Debug)]
pub(crate) struct Site {
    pub head: usize,
    pub comparison: usize,
    pub latches: Vec<usize>,
    pub source: Source,
    pub info: SourceLoc,
    pub join: RegionPoint,
    pub normal_exit: Option<usize>,
    pub entry_pure: bool,
    pub order_fields: Option<[Vec<Name>; 3]>,
    pub region: Option<Arc<Region>>,
    pub ty: Option<Ty<Name>>,
    pub reported: std::sync::Mutex<HashSet<Option<u32>>>,
    pub order_supported: OnceLock<bool>,
    pub shared_prefix: OnceLock<Option<Arc<SharedPrefix>>>,
    pub segment_widths: OnceLock<Vec<SegmentWidth>>,
}

/// 沿一个比较分支核对能否到达回边。只传播本轮实际写入的布尔常量。
/// 对 finished 菱形，取退出侧后可一直跟到消费该布尔槽的最后一个 Jump。
fn reaches_latch<B: BV>(
    slice: &Slice<'_, B>,
    start: RegionPoint,
    latches: &[usize],
    blocked: &BTreeSet<usize>,
) -> bool {
    let mut relevant = HashSet::new();
    for &latch in latches {
        for pc in std::iter::once(latch).chain(slice.cfg.predecessors(latch)) {
            if let Instr::Jump(exp, ..) = &slice.ir[pc] {
                exp.collect_ids(&mut relevant);
            }
        }
    }
    loop {
        let before = relevant.len();
        for &pc in slice.members {
            match &slice.ir[pc] {
                Instr::Copy(Loc::Id(dest), Exp::Id(source), _) | Instr::Init(dest, _, Exp::Id(source), _)
                    if relevant.contains(dest) =>
                {
                    relevant.insert(*source);
                }
                _ => (),
            }
        }
        if relevant.len() == before {
            break;
        }
    }
    let mut visited = HashSet::new();
    let mut pending = vec![(start, BTreeMap::<Name, bool>::new())];
    while let Some((point, mut flags)) = pending.pop() {
        let RegionPoint::Instruction(pc) = point else { continue };
        if !slice.members.contains(&pc) || blocked.contains(&pc) || !visited.insert((pc, flags.clone())) {
            continue;
        }
        if latches.contains(&pc) {
            return true;
        }
        let read = |exp: &Exp<Name>| match exp {
            Exp::Bool(value) => Some(*value),
            Exp::Id(name) => flags.get(name).copied(),
            Exp::Call(Op::Not, args) if matches!(args.as_slice(), [Exp::Id(_)]) => {
                let Exp::Id(name) = args[0] else { unreachable!() };
                flags.get(&name).map(|value| !value)
            }
            _ => None,
        };
        let condition = match &slice.ir[pc] {
            Instr::Jump(exp, ..) => read(exp),
            _ => None,
        };
        if let Some((name, fields)) = destination(&slice.ir[pc]) {
            if relevant.contains(&name) && !slice.address_taken.contains(&name) {
                let value = match &slice.ir[pc] {
                    Instr::Init(_, _, exp, _) | Instr::Copy(_, exp, _) if fields.is_empty() => read(exp),
                    _ => None,
                };
                if let Some(value) = value {
                    flags.insert(name, value);
                } else {
                    flags.remove(&name);
                }
            }
        }
        pending.extend(slice.cfg.successors(pc).filter_map(|(point, edge)| match edge {
            EdgeKind::Jump(polarity) if condition.is_some_and(|value| value != polarity) => None,
            _ => Some((point, flags.clone())),
        }));
    }
    false
}

fn source_for<B: BV>(
    slice: &mut Slice<'_, B>,
    counter: &Term,
    bound: &Term,
    latches: &[usize],
) -> Option<(Source, Option<[Vec<Name>; 3]>)> {
    let name = counter.counter()?;
    let (steps, updates) = slice.progress(name, latches)?;
    if reaches_latch(slice, RegionPoint::Instruction(slice.head), latches, &updates) {
        return None;
    }
    let initial = slice.initial(name)?;
    match (initial.origin(), bound.origin(), steps.first()?.origin()) {
        (_, _, _)
            if initial.integer().is_some()
                && bound.integer() == Some(0)
                && *counter == Term::Current(name)
                && steps.iter().all(|step| matches!(step, Term::Int(n) if *n < 0)) =>
        {
            Some((Source::Local { pc: slice.head, slot: name }, None))
        }
        (Term::Call(first, a), Term::Call(last, b), Term::Call(step, c))
            if steps.len() == 1
                && first == last
                && last == step
                && !a.is_empty()
                && !b.is_empty()
                && !c.is_empty()
                && a != b
                && a != c
                && b != c =>
        {
            let Instr::Call(_, _, function, args, _) = &slice.ir[*first] else { unreachable!() };
            let [Exp::Id(argument)] = args.as_slice() else { return None };
            let mut source = Source::Order { pc: *first, function: *function, slot: *argument };
            let defs = slice.definitions(*first, *argument, &[]);
            if let Some(Def::Write(conversion)) = defs.first().copied() {
                if defs.len() == 1 && conversion < *first && !slice.members.contains(&conversion) {
                    if let Instr::PrimopUnary(Loc::Id(dest), f, Exp::Id(slot), _) = &slice.ir[conversion] {
                        if dest == argument
                            && std::ptr::fn_addr_eq(slice.primitives.unary["%i64->%i"], *f)
                            && slice.ir[conversion + 1..*first].iter().all(|instr| matches!(instr, Instr::Decl(..)))
                        {
                            source = Source::Order { pc: conversion, function: *function, slot: *slot };
                        }
                    }
                }
            }
            Some((source, Some([a.clone(), b.clone(), c.clone()])))
        }
        (_, _, Term::Int(1 | -1)) if steps.len() == 1 && initial.integer().is_some() => {
            bound.source().or_else(|| call_result_source(slice, bound)).map(|source| (source, None))
        }
        (_, _, Term::Int(1 | -1)) if steps.len() == 1 && bound.integer().is_some() => {
            call_result_source(slice, &initial).map(|source| (source, None))
        }
        _ => None,
    }
}

fn call_result_source<B: BV>(slice: &Slice<'_, B>, term: &Term) -> Option<Source> {
    let mut forwarded_by = Vec::new();
    let (producer, fields) = term.call_result(&mut forwarded_by)?;
    let Instr::Call(Loc::Id(slot), ..) = &slice.ir[producer] else { return None };
    // 先具体化原字段，后续解构、复制与常量加减都在同一片内执行。
    // 仅当前缀直通循环时在此切分。含其他控制流的前缀只执行一次，在循环头用已求值的槽。
    let pc = producer + 1;
    if pc > slice.head
        || (pc..slice.head).any(|at| {
            slice.members.contains(&at)
                || slice.cfg.successors(at).map(|(point, _)| point).ne([RegionPoint::Instruction(at + 1)])
        })
    {
        return None;
    }
    Some(Source::CallResult { pc, slot: *slot, fields: Arc::from(fields), forwarded_by })
}

/// 只有单调且不会回绕的仿射转移可省略已知方向的比较。
fn entry_iterations<B: BV>(
    slice: &mut Slice<B>,
    comparison: usize,
    continuing: bool,
    latches: &[usize],
    slots: &[(Name, Ty<Name>)],
) -> Option<EntryIterations> {
    let Instr::Jump(condition, ..) = &slice.ir[comparison] else { unreachable!() };
    let (mut relation, mut a, mut b) = slice.exp(comparison, condition, &[])?.predicate(continuing)?;
    if matches!(a, Term::EntryLocal(_)) {
        std::mem::swap(&mut a, &mut b);
        relation = relation.reversed();
    }
    let (Term::Current(index), Term::EntryLocal(end)) = (a, b) else { return None };
    let (ascending, inclusive) = match relation {
        Relation::Lt => (true, false),
        Relation::Le => (true, true),
        Relation::Gt => (false, false),
        Relation::Ge => (false, true),
        _ => return None,
    };
    let (steps, _) = slice.progress(index, latches)?;
    if steps.len() != 1 {
        return None;
    }
    let (step, increment) = match steps.first()? {
        Term::Int(increment) => (None, i64::try_from(*increment).ok()?),
        Term::EntryLocal(step) => (Some(*step), 1),
        Term::Sub(zero, step) if **zero == Term::Int(0) => {
            let Term::EntryLocal(step) = **step else { return None };
            (Some(step), -1)
        }
        _ => return None,
    };
    if [Some(index), Some(end), step].into_iter().flatten().any(|name| !slots.contains(&(name, Ty::I64))) {
        return None;
    }
    // 跳过比较只对每轮执行一次的站点成立。内层回路可能重访同一比较点。
    let mut pending: Vec<_> = slice.cfg.successors(comparison).map(|(point, _)| point).collect();
    let mut seen = HashSet::new();
    while let Some(point) = pending.pop() {
        let RegionPoint::Instruction(pc) = point else { continue };
        if !slice.members.contains(&pc) || pc == slice.head || !seen.insert(pc) {
            continue;
        }
        if pc == comparison {
            return None;
        }
        pending.extend(slice.cfg.successors(pc).map(|(point, _)| point));
    }
    Some(EntryIterations { index, end, step, indexed: false, increment, inclusive, ascending, exit_when: !continuing })
}

fn entry_sources<B: BV>(slice: &mut Slice<'_, B>, a: &Term, b: &Term, latches: &[usize]) -> Option<BTreeSet<Name>> {
    let (counter, bound) = if let Some(counter) = a.counter() { (counter, b) } else { (b.counter()?, a) };
    let (steps, updates) = slice.progress(counter, latches)?;
    if reaches_latch(slice, RegionPoint::Instruction(slice.head), latches, &updates) {
        return None;
    }
    let mut slots = BTreeSet::from([counter]);
    bound.entry_slots(&mut slots)?;
    for step in steps {
        step.entry_slots(&mut slots)?;
    }
    Some(slots)
}

#[derive(Clone, Copy)]
pub(crate) enum RecursiveControl {
    Decreasing(usize),
    Finite(usize),
}

impl RecursiveControl {
    pub(crate) fn parameter(self) -> usize {
        match self {
            Self::Decreasing(index) | Self::Finite(index) => index,
        }
    }
}

/// 每条直接自调用都必须经过基例检查，有限标量也可以按实际值拆片。
pub(crate) fn recursive_control<B: BV>(
    function: Name,
    params: &[(Name, &Ty<Name>)],
    body: &[Instr<Name, B>],
) -> Option<RecursiveControl> {
    let finite = |ty: &Ty<Name>| matches!(ty, Ty::Bool | Ty::Enum(_) | Ty::Bits(_));
    if !params.iter().any(|(_, ty)| finite(ty))
        && !body.iter().any(|instr| matches!(instr, Instr::Call(_, _, callee, ..) if *callee == function))
    {
        return None;
    }
    let address_taken = address_taken(body);
    let cfg = &RegionCfg::new(body, RegionOptions::default());
    let forward = simple_fast(&cfg.graph, cfg.pcs[0]);
    let reachable = cfg.reachable_instructions();
    let calls: Vec<_> = reachable
        .iter()
        .filter_map(|&pc| match body.get(pc) {
            Some(Instr::Call(_, _, callee, args, _)) if *callee == function => Some((pc, args)),
            _ => None,
        })
        .collect();
    let primitives = Primitives::new();
    let mut slice = Slice { preserve_casts: true, ..Slice::new(body, cfg, &primitives, &address_taken) };
    let immutable = |name| {
        !address_taken.contains(&name)
            && !body.iter().any(|instr| destination(instr).is_some_and(|(dest, _)| dest == name))
    };
    let jumps: Vec<_> = reachable
        .iter()
        .filter_map(|&pc| match body.get(pc) {
            Some(Instr::Jump(condition, ..)) => Some((pc, condition)),
            _ => None,
        })
        .collect();
    for (index, &(name, ty)) in params.iter().enumerate().filter(|(_, (name, _))| !calls.is_empty() && immutable(*name))
    {
        let input = Term::Input(name);
        let updates = calls.iter().map(|&(pc, args)| slice.exp(pc, &args[index], &[])).collect::<Vec<_>>();
        for &(pc, condition) in &jumps {
            let Some(mut term) = slice.exp(pc, condition, &[]) else { continue };
            let mut continuing = true;
            while let Term::Not(inner) = term {
                term = *inner;
                continuing = !continuing;
            }
            let finish = match term {
                Term::Empty(list) if *list == input && matches!(ty, Ty::List(_)) => {
                    continuing = !continuing;
                    updates.iter().all(|update| matches!(update, Some(Term::Tail(list)) if **list == input))
                }
                Term::Comparison(mut relation, mut a, mut b) => {
                    if a.integer().is_some() {
                        std::mem::swap(&mut a, &mut b);
                        relation = relation.reversed();
                    }
                    let Some(bound) = b.integer() else { continue };
                    let widened = matches!(&*a, Term::Convert(Conversion::Widen, inner) if **inner == input);
                    if *a != input && !(widened && matches!(ty, Ty::I64)) {
                        continue;
                    }
                    match ty {
                        Ty::Bits(width) if *width > 0 && relation == Relation::Eq && bound == 0 => {
                            continuing = !continuing;
                            updates.iter().all(|update| {
                                matches!(update,
                                Some(Term::Sub(a, b)) if **a == input && b.integer() == Some(1))
                            })
                        }
                        Ty::Bits(width) if *width > 0 && relation == Relation::Ne && bound == 0 => {
                            updates.iter().all(|update| {
                                matches!(update,
                                Some(Term::Sub(a, b)) if **a == input && b.integer() == Some(1))
                            })
                        }
                        Ty::I64 | Ty::I128 => {
                            if matches!(relation, Relation::Le | Relation::Lt) {
                                continuing = !continuing;
                                relation = relation.negated();
                            }
                            if !matches!(relation, Relation::Gt | Relation::Ge)
                                || bound < i128::from(relation == Relation::Ge)
                            {
                                continue;
                            }
                            updates.iter().all(|update| {
                                let Some(update) = update else { return false };
                                let (value, before) = match (update, ty) {
                                    (Term::Convert(Conversion::Narrow, inner), Ty::I64) => {
                                        (inner.as_ref(), Term::Convert(Conversion::Widen, Box::new(input.clone())))
                                    }
                                    _ => (update, input.clone()),
                                };
                                let Some(Term::Int(step)) = value.step_from(&before) else { return false };
                                step < 0 && (!matches!(ty, Ty::I64) || i64::try_from(step).is_ok())
                            })
                        }
                        _ => false,
                    }
                }
                _ => false,
            };
            if !finish
                || !calls.iter().all(|(call, _)| {
                    forward.dominators(cfg.pcs[*call]).is_some_and(|mut chain| chain.any(|node| node == cfg.pcs[pc]))
                })
            {
                continue;
            }
            let mut pending: Vec<_> = cfg
                .successors(pc)
                .filter_map(|(point, edge)| (edge == EdgeKind::Jump(!continuing)).then_some(point))
                .collect();
            let mut seen = HashSet::new();
            while let Some(RegionPoint::Instruction(next)) = pending.pop() {
                if seen.insert(next) {
                    pending.extend(
                        cfg.successors(next)
                            .map(|(point, _)| point)
                            .filter(|point| matches!(point, RegionPoint::Instruction(_))),
                    );
                }
            }
            if calls.iter().all(|(call, _)| !seen.contains(call)) {
                return Some(RecursiveControl::Decreasing(index));
            }
        }
    }
    params
        .iter()
        .position(|(name, ty)| {
            finite(ty)
                && immutable(*name)
                && jumps.iter().any(|&(pc, condition)| slice.inputs(pc, condition, |_| &[], |_| false).contains(name))
        })
        .map(RecursiveControl::Finite)
}

impl<B: BV> FunctionRegions<B> {
    pub(crate) fn loop_controls(&self, context: Option<(Name, &crate::ir::SharedState<B>)>) -> Arc<[Site]> {
        let analysis = self.analysis();
        analysis.loop_controls.get_or_init(|| self.find_loop_controls(analysis, context)).clone()
    }

    fn control_region(&self, start: usize, join: RegionPoint) -> Option<Arc<Region>> {
        let cfg = &self.analysis().cfg;
        let mut nodes = BTreeSet::new();
        let mut pending = vec![RegionPoint::Instruction(start)];
        while let Some(point) = pending.pop() {
            if point == join {
                continue;
            }
            let RegionPoint::Instruction(pc) = point else { return None };
            if matches!(self.instrs[pc], Instr::End) && join == RegionPoint::FunctionExit {
                continue;
            }
            if nodes.insert(pc) {
                pending.extend(cfg.successors(pc).map(|(point, _)| point));
            }
        }
        Some(Arc::new(self.build_region(start, join, nodes, true)))
    }

    fn slot_type(&self, slot: Name) -> Option<Ty<Name>> {
        self.instrs.iter().find_map(|instr| match instr {
            Instr::Decl(name, ty, _) | Instr::Init(name, ty, _, _) if *name == slot => Some(ty.clone()),
            _ => None,
        })
    }

    fn find_loop_controls(
        &self,
        analysis: &FunctionAnalysis,
        context: Option<(Name, &crate::ir::SharedState<B>)>,
    ) -> Arc<[Site]> {
        let cfg = &analysis.full_cfg;
        let mut loops: Vec<_> = cfg.natural_loops().collect();
        if loops.is_empty() {
            return Arc::from([]);
        }
        loops.sort_by_key(|(head, members, _)| (members.len(), *head));
        let forward = simple_fast(&cfg.graph, cfg.pcs[0]);
        let primitives = Primitives::new();
        // Sail 的解构和依值类型检查可在循环内留下原样返回实参的函数。
        let identities = self
            .instrs
            .iter()
            .filter_map(|instr| {
                let Instr::Call(_, false, function, args, _) = instr else { return None };
                let (params, _, body) = context?.1.functions.get(function)?;
                match (params.as_slice(), *body, args.as_slice()) {
                    ([(parameter, _)], [Instr::Copy(Loc::Id(RETURN), Exp::Id(result), _), Instr::End], [_])
                        if parameter == result =>
                    {
                        Some(*function)
                    }
                    _ => None,
                }
            })
            .collect();
        let mut sites = Vec::new();
        let mut positioned_banks = HashMap::new();
        for (head, members, mut latches) in loops {
            latches.sort_unstable();
            latches.dedup();
            let writes = members.iter().filter_map(|pc| destination(&self.instrs[*pc]).map(|(name, _)| name)).collect();
            let mut slice = Slice {
                identities: &identities,
                head,
                members: &members,
                writes,
                ..Slice::new(&self.instrs, cfg, &primitives, &analysis.address_taken)
            };
            let join = {
                let mut next = analysis.cfg.immediate_postdominator(head);
                while let Ok(RegionPoint::Instruction(pc)) = next {
                    if !members.contains(&pc) {
                        break;
                    }
                    next = analysis.cfg.immediate_postdominator(pc);
                }
                next
            };
            let Ok(join) = join else { continue };
            let mut register_counters = HashMap::new();
            if let Some((function, shared)) = context {
                let selectors = self.register_index_slots(function, shared, &slice);
                if !selectors.is_empty() {
                    if let (Some(region), Some((comparison, info))) = (
                        self.control_region(head, join),
                        members.iter().find_map(|&pc| match self.instrs[pc] {
                            Instr::Jump(_, _, info) => Some((pc, info)),
                            _ => None,
                        }),
                    ) {
                        for (slot, ty, registers) in selectors {
                            if slice.writes.contains(&slot) {
                                register_counters.insert(slot, registers);
                                continue;
                            }
                            sites.push(Site {
                                normal_exit: None,
                                head,
                                comparison,
                                latches: latches.clone(),
                                source: Source::RegisterIndex { pc: head, slot, registers },
                                info,
                                join,
                                entry_pure: false,
                                order_fields: None,
                                region: Some(region.clone()),
                                ty: Some(ty),
                                reported: Default::default(),
                                order_supported: OnceLock::new(),
                                shared_prefix: OnceLock::new(),
                                segment_widths: OnceLock::new(),
                            });
                        }
                    }
                }
            }
            let entry_straight = self.instrs[..head].iter().all(|instr| {
                let (_, dest, _) = instruction_operands(instr);
                (matches!(dest, Some(Loc::Id(_))) || matches!(instr, Instr::Decl(..) | Instr::Init(..)))
                    && primop::intrinsic_effect(instr) == Some(primop::Effect::Pure)
            });
            // 直通前缀可沿用参数来源。把拆片移动到调用之前还要排除可见状态访问。
            let entry_pure = entry_straight
                && self.instrs[..head].iter().all(|instr| {
                    let (args, dest, _) = instruction_operands(instr);
                    let state = |name| context.is_some_and(|(_, shared)| shared.registers.contains_key(&name));
                    if dest.is_some_and(|dest| state(dest.id())) {
                        return false;
                    }
                    let mut reads = HashSet::new();
                    for arg in args {
                        arg.collect_ids(&mut reads);
                    }
                    !reads.into_iter().any(state)
                });
            for &comparison in &members {
                let Instr::Jump(cond, _, info) = &self.instrs[comparison] else { continue };
                if !latches.iter().all(|latch| {
                    forward.dominators(cfg.pcs[*latch]).is_some_and(|mut chain| chain.any(|n| n == cfg.pcs[comparison]))
                }) {
                    continue;
                }
                let mut continuing = cfg
                    .successors(comparison)
                    .filter(|(point, _)| reaches_latch(&slice, *point, &latches, &BTreeSet::new()));
                let Some((_, EdgeKind::Jump(continuing_edge))) = continuing.next() else { continue };
                if continuing.next().is_some() {
                    continue;
                }
                let comparison_terms = |slice: &mut Slice<B>| {
                    let (_, a, b) = slice.exp(comparison, cond, &[])?.predicate(continuing_edge)?;
                    Some((a, b))
                };
                let legacy = comparison_terms(&mut slice).and_then(|(a, b)| {
                    source_for(&mut slice, &a, &b, &latches).or_else(|| source_for(&mut slice, &b, &a, &latches))
                });
                let source = if legacy
                    .as_ref()
                    .is_none_or(|(source, _)| matches!(source, Source::Parameter(_)) && !entry_straight)
                {
                    let mut entry = Slice {
                        capture_entry: true,
                        values: HashMap::new(),
                        visiting: HashSet::new(),
                        writes: slice.writes.clone(),
                        ..slice
                    };
                    comparison_terms(&mut entry)
                        .and_then(|(a, b)| entry_sources(&mut entry, &a, &b, &latches))
                        .and_then(|names| {
                            let slots = names
                                .into_iter()
                                .map(|name| {
                                    let ty = self.slot_type(name).or_else(|| {
                                        let (function, shared) = context?;
                                        let (parameters, _, _) = shared.functions.get(&function)?;
                                        parameters.iter().find(|(p, _)| *p == name).map(|(_, ty)| (*ty).clone())
                                    })?;
                                    Some((name, ty))
                                })
                                .collect::<Option<Vec<_>>>()?;
                            // 若循环下标选择寄存器，保留各个起点，使内层写回可沿用具体槽号。
                            let mut precise = Slice {
                                preserve_casts: true,
                                values: HashMap::new(),
                                visiting: HashSet::new(),
                                ..entry
                            };
                            let iterations =
                                entry_iterations(&mut precise, comparison, continuing_edge, &latches, &slots).map(
                                    |mut shape| {
                                        if let Some(&count) = register_counters.get(&shape.index) {
                                            positioned_banks.insert(head, count);
                                            shape.indexed = true;
                                        }
                                        shape
                                    },
                                );
                            Some((Source::Entry { pc: head, slots: slots.into(), iterations }, None))
                        })
                        .or(legacy)
                } else {
                    legacy
                };
                if let Some((source, order_fields)) = source {
                    let (region, ty) = match &source {
                        Source::Parameter(_) => (None, None),
                        Source::Order { pc, slot, .. } | Source::CallResult { pc, slot, .. } => {
                            if (members.contains(pc) && (*pc != head || matches!(source, Source::Order { .. })))
                                || !forward
                                    .dominators(cfg.pcs[head])
                                    .is_some_and(|mut chain| chain.any(|n| n == cfg.pcs[*pc]))
                            {
                                continue;
                            }
                            if analysis.address_taken.contains(slot) {
                                continue;
                            }
                            if matches!(source, Source::CallResult { .. })
                                && !forward
                                    .dominators(cfg.pcs[*pc])
                                    .is_some_and(|mut chain| chain.any(|n| n == cfg.pcs[*pc - 1]))
                            {
                                // 若入口就是循环头，回边由拆片覆盖，首个来边仍必须来自生产者。
                                if *pc != head || cfg.predecessors(head).filter(|p| !members.contains(p)).ne([*pc - 1])
                                {
                                    continue;
                                }
                            }
                            (self.control_region(*pc, join), self.slot_type(*slot))
                        }
                        Source::Local { pc, slot } => (self.control_region(*pc, join), self.slot_type(*slot)),
                        Source::RegisterIndex { .. } => unreachable!("寄存器下标已在循环入口处理"),
                        Source::Entry { pc, .. } => (self.control_region(*pc, join), None),
                    };
                    // repeat 可先设置完成标志，再在回边前检查它。各回边必须指向同一个正常出口。
                    let mut exits = latches.iter().map(|&latch| {
                        let test = match self.instrs[latch] {
                            Instr::Jump(..) => latch,
                            Instr::Goto(_) => {
                                let mut preds = cfg.predecessors(latch);
                                let test = preds.next()?;
                                (preds.next().is_none() && matches!(self.instrs[test], Instr::Jump(..)))
                                    .then_some(test)?
                            }
                            _ => return None,
                        };
                        cfg.successors(test).find_map(|(point, _)| match point {
                            RegionPoint::Instruction(pc) if !members.contains(&pc) => Some(pc),
                            _ => None,
                        })
                    });
                    let normal_exit = exits.next().flatten().filter(|first| exits.all(|exit| exit == Some(*first)));
                    sites.push(Site {
                        normal_exit,
                        head,
                        comparison,
                        latches: latches.clone(),
                        source,
                        info: *info,
                        join,
                        entry_pure,
                        order_fields,
                        region,
                        ty,
                        reported: Default::default(),
                        order_supported: OnceLock::new(),
                        shared_prefix: OnceLock::new(),
                        segment_widths: OnceLock::new(),
                    });
                    break;
                }
            }
        }
        // 位置已按入口分片时，位宽恰好覆盖整组的基址交给既有的符号寄存器读写。
        // 原始 R/W 仍检查索引、记录事件并处理不相容的寄存器值。
        sites.retain(|site| {
            !matches!((&site.source, &site.ty),
            (Source::RegisterIndex { registers, .. }, Some(Ty::Bits(width)))
            if positioned_banks.get(&site.head) == Some(registers) && 1usize.checked_shl(*width) == Some(*registers))
        });
        sites.into()
    }
}

/// 纯辅助函数在一个固定或二选一的顺序下，返回同一实参的首项、末项和单位步长。
pub(crate) fn proves_order<B: BV>(
    body: &[Instr<Name, B>],
    parameter: Name,
    fields: &[Vec<Name>; 3],
    registers: &HashMap<Name, Ty<Name>>,
) -> bool {
    let locals: HashSet<_> = body
        .iter()
        .filter_map(|instr| match instr {
            Instr::Decl(name, ..) | Instr::Init(name, ..) => Some(*name),
            _ => None,
        })
        .chain([parameter, RETURN])
        .collect();
    if body.iter().any(|instr| {
        let (args, loc, _) = instruction_operands(instr);
        let mut reads = HashSet::new();
        for arg in args {
            arg.collect_ids(&mut reads);
        }
        loc.is_some_and(|loc| local_projection(loc).is_none_or(|(name, _)| !locals.contains(&name)))
            || reads.iter().any(|name| registers.contains_key(name))
            || !matches!(
                instr,
                Instr::Decl(..)
                    | Instr::Init(..)
                    | Instr::Copy(..)
                    | Instr::End
                    | Instr::Goto(..)
                    | Instr::Jump(..)
                    | Instr::PrimopUnary(..)
                    | Instr::PrimopBinary(..)
                    | Instr::PrimopVariadic(..)
            )
            || primop::intrinsic_effect(instr) != Some(primop::Effect::Pure)
    }) {
        return false;
    }
    let address_taken = address_taken(body);
    if !address_taken.is_empty() {
        return false;
    }
    let cfg = RegionCfg::new(body, RegionOptions::default());
    let primitives = Primitives::new();
    let endpoint = |term: &Term| {
        matches!(term, Term::Sub(input, one)
        if **input == Term::Input(parameter) && one.integer() == Some(1))
    };
    let slice = Slice::new(body, &cfg, &primitives, &address_taken);
    slice.all_returns(|slice, _, end| {
        let [Some(first), Some(last), Some(step)] = fields.each_ref().map(|field| slice.variable(end, RETURN, field))
        else {
            return false;
        };
        match step.integer() {
            Some(1) => first.integer() == Some(0) && endpoint(&last),
            Some(-1) => last.integer() == Some(0) && endpoint(&first),
            _ => false,
        }
    })
}

#[cfg(test)]
#[path = "loop_control_tests.rs"]
mod tests;
