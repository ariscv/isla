//! 沿 IR 的数据依赖寻找首次消费延后字段的执行位置。
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::Arc;

use petgraph::graph::{DiGraph, NodeIndex};

use super::region_merge::loop_control;
use super::{Backtrace, EntryResume, TaskState};
use crate::bitvector::BV;
use crate::ir::regions::{
    instruction_operands,
    loop_control::{Site, Source},
};
use crate::ir::{Exp, Instr, Loc, Name, SharedState, Val, RETURN};
use crate::smt::Sym;

#[derive(Clone, PartialEq, Eq)]
enum Value {
    Independent,
    Deferred,
    Bool(bool),
    Ctor(Name, Box<Value>),
    Struct(BTreeMap<Name, Value>),
}

impl Value {
    fn input<B: BV>(value: &Val<B>, deferred: &HashSet<Sym>) -> Self {
        match value {
            Val::Bool(b) => Self::Bool(*b),
            Val::Ctor(tag, payload) => Self::Ctor(*tag, Box::new(Self::input(payload, deferred))),
            Val::Struct(fields) => {
                Self::Struct(fields.iter().map(|(&name, value)| (name, Self::input(value, deferred))).collect())
            }
            _ if value.symbolic_variables().iter().any(|symbol| deferred.contains(symbol)) => Self::Deferred,
            _ => Self::Independent,
        }
    }

    fn depends(&self) -> bool {
        match self {
            Self::Deferred => true,
            Self::Ctor(_, value) => value.depends(),
            Self::Struct(fields) => fields.values().any(Self::depends),
            _ => false,
        }
    }

    fn join(&self, incoming: &Self) -> Self {
        match (self, incoming) {
            (Self::Ctor(a, lhs), Self::Ctor(b, rhs)) if a == b => Self::Ctor(*a, Box::new(lhs.join(rhs))),
            (Self::Struct(lhs), Self::Struct(rhs)) if lhs.keys().eq(rhs.keys()) => {
                Self::Struct(lhs.iter().map(|(&key, value)| (key, value.join(&rhs[&key]))).collect())
            }
            _ if self == incoming => self.clone(),
            _ if self.depends() || incoming.depends() => Self::Deferred,
            _ => Self::Independent,
        }
    }

    fn independent(self) -> Result<Self, ()> {
        if self.depends() {
            Err(())
        } else {
            Ok(self)
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Slot {
    local: bool,
    value: Value,
}

const UNBOUND: Slot = Slot { local: false, value: Value::Independent };

#[derive(Clone, Default, PartialEq, Eq)]
struct State {
    slots: HashMap<Name, Slot>,
    work: usize,
}

impl State {
    fn value(&self, name: &Name) -> &Value {
        &self.slots.get(name).unwrap_or(&UNBOUND).value
    }

    fn bind(&mut self, name: Name, value: Value) {
        self.slots.insert(name, Slot { local: true, value });
    }

    fn join(&mut self, incoming: &Self) {
        self.work = self.work.min(incoming.work);
        for (name, slot) in &mut self.slots {
            let other = incoming.slots.get(name).unwrap_or(&UNBOUND);
            slot.local &= other.local;
            slot.value = slot.value.join(&other.value);
        }
        for (&name, slot) in &incoming.slots {
            self.slots.entry(name).or_insert_with(|| Slot { local: false, value: slot.value.join(&UNBOUND.value) });
        }
    }

    fn expression(&self, exp: &Exp<Name>) -> Result<Value, ()> {
        Ok(match exp {
            Exp::Id(name) => self.value(name).clone(),
            Exp::Bool(b) => Value::Bool(*b),
            Exp::Struct(_, fields) => Value::Struct(
                fields.iter().map(|(name, value)| Ok((*name, self.expression(value)?))).collect::<Result<_, ()>>()?,
            ),
            Exp::Kind(tag, value) => match self.expression(value)? {
                Value::Ctor(actual, _) => Value::Bool(*tag != actual),
                other => {
                    other.independent()?;
                    Value::Independent
                }
            },
            Exp::Unwrap(tag, value) => match self.expression(value)? {
                Value::Ctor(actual, payload) if *tag == actual => *payload,
                other => {
                    other.independent()?;
                    Value::Independent
                }
            },
            Exp::Field(value, field) => match self.expression(value)? {
                Value::Struct(mut fields) => fields.remove(field).expect("结构体字段必须存在"),
                other => {
                    other.independent()?;
                    Value::Independent
                }
            },
            Exp::Call(_, args) => {
                for arg in args {
                    self.expression(arg)?.independent()?;
                }
                Value::Independent
            }
            _ => Value::Independent,
        })
    }

    fn local_location(&mut self, loc: &Loc<Name>) -> Option<&mut Value> {
        match loc {
            Loc::Id(name) => self.slots.get_mut(name).filter(|slot| slot.local).map(|slot| &mut slot.value),
            Loc::Field(record, field) => match self.local_location(record)? {
                Value::Struct(fields) => fields.get_mut(field),
                _ => None,
            },
            Loc::Addr(_) | Loc::Index(..) => None,
        }
    }

    fn store(&mut self, location: &Loc<Name>, value: Value) -> Result<(), ()> {
        if let Some(slot) = self.local_location(location) {
            *slot = value;
        } else {
            let name = location.id();
            value.independent()?;
            if !matches!(location, Loc::Id(_)) {
                self.value(&name).clone().independent()?;
            }
            self.work += 1;
            if matches!(location, Loc::Addr(_)) {
                // 间接写入可能命中与寄存器同名的局部槽。
                for slot in self.slots.values_mut() {
                    slot.value = slot.value.join(&Value::Independent);
                }
            } else if let Some(slot) = self.slots.get_mut(&name) {
                slot.value = Value::Independent;
            }
        }
        Ok(())
    }
}

struct Analysis<'a, 'ir, B> {
    shared: &'a SharedState<'ir, B>,
    task: &'a TaskState<B>,
    callers: Backtrace,
    boundaries: BTreeSet<EntryResume>,
    first_use: Option<usize>,
    most_work: usize,
}

impl<B: BV> Analysis<'_, '_, B> {
    fn reads_deferred(pc: usize, state: &State, sites: &[Site]) -> bool {
        sites.iter().any(|site| {
            let depends = |slot| state.value(slot).depends();
            match &site.source {
                Source::Local { pc: at, slot }
                | Source::RegisterIndex { pc: at, slot, .. }
                | Source::Order { pc: at, slot, .. }
                | Source::CallResult { pc: at, slot, .. } => *at == pc && depends(slot),
                Source::Entry { pc: at, slots, .. } => *at == pc && slots.iter().any(|(slot, _)| depends(slot)),
                Source::Parameter(_) => false,
            }
        })
    }

    fn walk(&mut self, function: Name, initial: State, return_alias: bool) -> Option<(usize, Value)> {
        let (_, _, body) = &self.shared.functions[&function];
        let analyze_loops = self
            .task
            .execution_limits
            .as_ref()
            .is_some_and(|limits| limits.merge_concrete_values && limits.region_loop_analysis);
        let mut graph = analyze_loops.then(|| DiGraph::<(), ()>::with_capacity(body.len() + 1, body.len()));
        if let Some(graph) = &mut graph {
            for _ in 0..=body.len() {
                graph.add_node(());
            }
        }
        let mut incoming_edges = vec![0u32; body.len() + 1];
        incoming_edges[0] = 1;
        for (pc, instruction) in body.iter().enumerate() {
            let successors = match instruction {
                Instr::Jump(_, target, _) => [Some(pc + 1), Some(*target)],
                Instr::Goto(target) => [Some(*target), None],
                Instr::Exit(..) | Instr::Arbitrary | Instr::End => [None, None],
                _ => [Some(pc + 1), None],
            };
            for next in successors.into_iter().flatten() {
                incoming_edges[next] += 1;
                if let Some(graph) = &mut graph {
                    graph.add_edge(NodeIndex::new(pc), NodeIndex::new(next), ());
                }
            }
        }
        // 循环头的编号不一定早于回边源。用强连通分量排除不可成环的站点。
        let loop_nodes: HashSet<_> = graph
            .as_ref()
            .into_iter()
            .flat_map(|graph| {
                petgraph::algo::kosaraju_scc(graph)
                    .into_iter()
                    .filter(|component| component.len() > 1 || graph.contains_edge(component[0], component[0]))
                    .flatten()
                    .map(NodeIndex::index)
            })
            .collect();
        let mut loop_sites = None::<Arc<[Site]>>;
        let mut joins = HashMap::<usize, State>::new();
        let mut pending = VecDeque::from([(0, initial)]);
        let mut returned = None::<(usize, Value)>;
        while let Some((mut pc, mut state)) = pending.pop_front() {
            while let Some(instruction) = body.get(pc) {
                if incoming_edges[pc] > 1 {
                    match joins.entry(pc) {
                        std::collections::hash_map::Entry::Occupied(mut previous) => {
                            let mut joined = previous.get().clone();
                            joined.join(&state);
                            if joined == *previous.get() {
                                break;
                            }
                            previous.insert(joined.clone());
                            state = joined;
                        }
                        std::collections::hash_map::Entry::Vacant(entry) => {
                            entry.insert(state.clone());
                        }
                    }
                }

                self.most_work = self.most_work.max(state.work);
                // 循环分析也会隐式读取槽。只有遇到可能的读取位置时才加载完整站点。
                let loop_read = !loop_nodes.is_empty() && (
                    loop_nodes.contains(&pc) && state.slots.values().any(|slot| slot.value.depends())
                    || match instruction {
                        Instr::Call(_, _, _, args, _) =>
                            matches!(args.as_slice(), [Exp::Id(slot)] if state.value(slot).depends()),
                        Instr::PrimopUnary(_, _, Exp::Id(slot), _) => state.value(slot).depends(),
                        _ => false,
                    }
                    || pc.checked_sub(1).is_some_and(|previous| {
                        matches!(&body[previous], Instr::Call(loc, ..) if state.value(&loc.id()).depends())
                    })
                );
                let next = if loop_read
                    && Self::reads_deferred(
                        pc,
                        &state,
                        loop_sites
                            .get_or_insert_with(|| loop_control::controls(function, body, self.task, self.shared)),
                    ) {
                    Err(())
                } else {
                    self.step(function, pc, instruction, &mut state, &mut pending, return_alias)
                };
                match next {
                    Ok(Next::At(next_pc)) => pc = next_pc,
                    Ok(Next::Return(value)) => {
                        returned = Some(match returned {
                            Some((work, prior)) => (work.min(state.work), prior.join(&value)),
                            None => (state.work, value),
                        });
                        break;
                    }
                    Ok(Next::Stop) => break,
                    Err(()) => {
                        self.boundaries.insert(EntryResume { function, pc, callers: self.callers.clone() });
                        self.first_use = Some(self.first_use.map_or(state.work, |prior| prior.min(state.work)));
                        break;
                    }
                }
            }
        }
        returned
    }

    fn step(
        &mut self,
        function: Name,
        pc: usize,
        instr: &Instr<Name, B>,
        state: &mut State,
        pending: &mut VecDeque<(usize, State)>,
        return_alias: bool,
    ) -> Result<Next, ()> {
        match instr {
            Instr::Decl(name, ..) => state.bind(*name, Value::Independent),
            Instr::Init(name, _, exp, _) => {
                let value = state.expression(exp)?;
                state.work += usize::from(matches!(exp, Exp::Call(..)));
                state.bind(*name, value);
            }
            Instr::Copy(location, exp, _) => {
                let value = state.expression(exp)?;
                state.work += usize::from(matches!(exp, Exp::Call(..)));
                state.store(location, value)?;
            }
            Instr::Goto(target) => return Ok(Next::At(*target)),
            Instr::Jump(exp, target, _) => match state.expression(exp)?.independent()? {
                Value::Bool(true) => return Ok(Next::At(*target)),
                Value::Bool(false) => (),
                _ => {
                    state.work += 1;
                    pending.push_back((*target, state.clone()));
                }
            },
            Instr::End => {
                let value = state.value(&RETURN).clone();
                return Ok(Next::Return(if return_alias { value } else { value.independent()? }));
            }
            // 被调函数的 Poison 走普通返回边，调用者仍可处理异常并继续读取形参。
            Instr::Arbitrary if !self.callers.is_empty() => return Ok(Next::Return(Value::Independent)),
            Instr::Exit(..) | Instr::Arbitrary => return Ok(Next::Stop),
            Instr::Call(location, _, callee, expressions, _) => {
                let args = expressions.iter().map(|exp| state.expression(exp)).collect::<Result<Vec<_>, _>>()?;
                let value = if args.iter().any(Value::depends) {
                    if let Some((params, _, body)) = self.shared.functions.get(callee) {
                        // 递归和调用预处理可能在进入函数体前使用实参。
                        if *callee == function
                            || self.callers.iter().any(|(caller, _)| caller == callee)
                            || self.shared.probes.contains(callee)
                            || !self.shared.function_assumptions.is_empty()
                            || body.iter().enumerate().any(|(pc, instr)| {
                                matches!(instr, Instr::Jump(_, target, _) | Instr::Goto(target) if *target <= pc)
                            })
                        {
                            return Err(());
                        }
                        let mut initial = State { work: state.work, ..State::default() };
                        initial.bind(RETURN, Value::Independent);
                        assert_eq!(params.len(), args.len(), "调用实参须匹配 IR 签名");
                        for ((param, _), value) in params.iter().zip(args) {
                            initial.bind(*param, value);
                        }
                        let returns_to_local = matches!(location, Loc::Id(name)
                            if state.slots.get(name).is_some_and(|slot| slot.local)
                                && !self.shared.registers.contains_key(name));
                        self.callers.push((function, pc));
                        let returned = self.walk(*callee, initial, returns_to_local);
                        self.callers.pop();
                        let Some((work, value)) = returned else { return Ok(Next::Stop) };
                        state.work = work;
                        value
                    } else if self.shared.type_info.union_ctors.contains(callee) {
                        let [payload] = args.try_into().ok().expect("构造子须接收一个载荷");
                        Value::Ctor(*callee, Box::new(payload))
                    } else {
                        return Err(());
                    }
                } else {
                    state.work += 1;
                    Value::Independent
                };
                state.store(location, value)?;
            }
            _ => {
                let (operands, destination, implicit) = instruction_operands(instr);
                for exp in operands {
                    state.expression(exp)?.independent()?;
                }
                if let Some(slot) = implicit {
                    state.value(&slot).clone().independent()?;
                }
                if let Some(location) = destination {
                    state.store(location, Value::Independent)?;
                }
                state.work += 1;
            }
        }
        Ok(Next::At(pc + 1))
    }
}

enum Next {
    At(usize),
    Return(Value),
    Stop,
}

/// 返回各条 CFG 路径首次消费延后字段的位置，以及到达这些位置前的共享工作量。
pub fn entry_prefix<B: BV>(
    function: Name,
    arguments: &[Val<B>],
    deferred: &HashSet<Sym>,
    shared: &SharedState<B>,
    task: &TaskState<B>,
) -> (Vec<EntryResume>, usize) {
    let (parameters, _, _) = &shared.functions[&function];
    assert_eq!(parameters.len(), arguments.len(), "入口实参须匹配 IR 签名");
    let mut analysis =
        Analysis { shared, task, callers: Vec::new(), boundaries: BTreeSet::new(), first_use: None, most_work: 0 };
    let mut initial = State::default();
    initial.bind(RETURN, Value::Independent);
    for ((param, _), value) in parameters.iter().zip(arguments) {
        initial.bind(*param, Value::input(value, deferred));
    }
    analysis.walk(function, initial, false);
    (analysis.boundaries.into_iter().collect(), analysis.first_use.unwrap_or(analysis.most_work))
}
