//! 只读调用结果及其读取事件随求解器前缀存活。
use super::*;
use crate::ir::{Bindings, UVal};
use crate::register::RegisterBindings;

pub(super) struct Memo<B> {
    entries: ahash::AHashMap<u64, Vec<Arc<Entry<B>>>>,
    hasher: ahash::RandomState,
    prefix: Arc<()>,
    serial: u64,
    dependencies: Vec<Dependency<B>>,
}

impl<B> Default for Memo<B> {
    fn default() -> Self {
        Self {
            entries: Default::default(),
            hasher: Default::default(),
            prefix: Arc::new(()),
            serial: 0,
            dependencies: Vec::new(),
        }
    }
}

impl<B> Memo<B> {
    pub(super) fn mark(&self) -> (u64, usize) {
        (self.serial, self.dependencies.len())
    }

    pub(super) fn rollback(&mut self, (serial, dependencies): (u64, usize)) {
        self.dependencies.truncate(dependencies);
        if self.serial != serial {
            self.entries.retain(|_, entries| {
                entries.retain(|entry| entry.serial <= serial);
                !entries.is_empty()
            });
        }
    }

    pub(super) fn clear(&mut self) {
        self.entries.clear();
        self.dependencies.clear();
        self.prefix = Arc::new(());
    }

    fn recording(&self) -> bool {
        Arc::strong_count(&self.prefix) > 1
    }
}

#[derive(Clone)]
enum Dependency<B> {
    Register(Name, u64),
    Let(Name, Val<B>),
    UntracedRead(Name, Vec<Accessor>, Option<Exp<Sym>>),
    Effect,
}

pub(crate) struct Capture<B> {
    prefix: Arc<()>,
    dependency_start: usize,
    hash: u64,
    function: Name,
    args: Vec<Val<B>>,
    guards: Vec<Exp<Sym>>,
    trace_checkpoint: usize,
    transaction: Option<SolverTransaction>,
    event_start: usize,
    arm: Option<LogicalArm>,
}

pub(crate) struct Read<B> {
    pub(crate) register: Name,
    pub(crate) accessors: Vec<Accessor>,
    pub(crate) value: Option<Val<B>>,
    pub(crate) guard: Option<Exp<Sym>>,
}

pub(crate) struct Entry<B> {
    serial: u64,
    function: Name,
    args: Vec<Val<B>>,
    guards: Vec<Exp<Sym>>,
    registers: Vec<(Name, u64)>,
    lets: Vec<(Name, Val<B>)>,
    symbols: Vec<Sym>,
    pub(crate) reads: Vec<Read<B>>,
    pub(crate) value: Val<B>,
}

fn conjunct(guard: &Exp<Sym>, premise: &Exp<Sym>) -> bool {
    guard == premise || matches!(guard, Exp::And(left, right) if conjunct(left, premise) || conjunct(right, premise))
}

impl<B: BV> Solver<'_, B> {
    pub(crate) fn record_memo_register(&mut self, name: Name, revision: Option<u64>) {
        if self.call_memo.recording() {
            self.call_memo.dependencies.push(match revision {
                Some(revision) => Dependency::Register(name, revision),
                None => Dependency::Effect,
            });
        }
    }

    pub(crate) fn record_memo_let(&mut self, name: Name, value: &Val<B>) {
        if self.call_memo.recording() {
            self.call_memo.dependencies.push(Dependency::Let(name, value.clone()));
        }
    }

    pub(crate) fn record_memo_effect(&mut self) {
        if self.call_memo.recording() {
            self.call_memo.dependencies.push(Dependency::Effect);
        }
    }

    pub(crate) fn record_memo_untraced_read(
        &mut self,
        name: Name,
        accessors: &[Accessor],
        extra_guard: Option<&Exp<Sym>>,
    ) {
        if self.call_memo.recording() {
            let guard = match (self.transaction_conditions.last(), extra_guard) {
                (Some(parent), Some(inner)) => Some(Exp::And(Box::new(parent.clone()), Box::new(inner.clone()))),
                (parent, inner) => parent.or(inner).cloned(),
            };
            self.call_memo.dependencies.push(Dependency::UntracedRead(name, accessors.to_vec(), guard));
        }
    }

    pub(crate) fn begin_readonly_call(
        &mut self,
        function: Name,
        args: &[Val<B>],
        regs: &RegisterBindings<B>,
        lets: &Bindings<B>,
    ) -> Result<Arc<Entry<B>>, Capture<B>> {
        let hash = self.call_memo.hasher.hash_one((function, args));
        if let Some(entry) = self
            .call_memo
            .entries
            .get(&hash)
            .and_then(|entries| {
                entries.iter().rev().find(|entry| {
                    entry.function == function
                        && entry.args == args
                        && entry.registers.iter().all(|&(name, revision)| regs.memo_revision(name) == Some(revision))
                        && entry
                            .lets
                            .iter()
                            .all(|(name, value)| matches!(lets.get(name), Some(UVal::Init(v)) if v == value))
                        && entry
                            .guards
                            .iter()
                            .all(|guard| self.transaction_conditions.iter().any(|current| conjunct(current, guard)))
                        && entry.symbols.iter().all(|symbol| self.decls.contains_key(symbol))
                })
            })
            .cloned()
        {
            // 命中也必须向外层调用交付读取依赖。
            if self.call_memo.recording() {
                self.call_memo
                    .dependencies
                    .extend(entry.registers.iter().map(|&(name, revision)| Dependency::Register(name, revision)));
                self.call_memo
                    .dependencies
                    .extend(entry.lets.iter().map(|(name, value)| Dependency::Let(*name, value.clone())));
            }
            return Ok(entry);
        }
        if !self.call_memo.recording() {
            self.call_memo.dependencies.clear();
        }
        let transaction = self.savepoints.first().map(|saved| saved.token);
        Err(Capture {
            prefix: self.call_memo.prefix.clone(),
            dependency_start: self.call_memo.dependencies.len(),
            hash,
            function,
            args: args.to_vec(),
            guards: self.transaction_conditions.clone(),
            trace_checkpoint: self.trace.checkpoints,
            transaction,
            event_start: if transaction.is_some() { self.transaction_events.len() } else { head_len(&self.trace) },
            arm: self.current_logical_arm(),
        })
    }

    pub(crate) fn finish_readonly_call(&mut self, capture: &Capture<B>, value: &Val<B>) {
        if !Arc::ptr_eq(&capture.prefix, &self.call_memo.prefix)
            || capture.transaction != self.savepoints.first().map(|saved| saved.token)
            || capture.arm != self.current_logical_arm()
            || capture.guards != self.transaction_conditions
        {
            return;
        }
        let mut registers = Vec::new();
        let mut lets = Vec::new();
        let mut reads = Vec::new();
        for dependency in &self.call_memo.dependencies[capture.dependency_start..] {
            match dependency {
                Dependency::Effect => return,
                Dependency::Register(name, revision) => {
                    if !registers.contains(&(*name, *revision)) {
                        registers.push((*name, *revision));
                    }
                }
                Dependency::Let(name, value) => {
                    if !lets.iter().any(|(n, v)| n == name && v == value) {
                        lets.push((*name, value.clone()));
                    }
                }
                Dependency::UntracedRead(register, accessors, guard) => {
                    reads.push(Read {
                        register: *register,
                        accessors: accessors.clone(),
                        value: None,
                        guard: guard.as_ref().filter(|guard| !capture.guards.contains(guard)).cloned(),
                    });
                }
            }
        }
        if capture.transaction.is_some() {
            let Some(events) = self.transaction_events.get(capture.event_start..) else { return };
            let guards = &self.transaction_event_guards[capture.event_start..];
            let guarded = events.iter().zip(guards).any(|(event, guard)| event.is_read_reg() && guard.is_some());
            if guarded {
                let projected = self.project_register_reads(capture.arm).0;
                let owners = self.logical_arms.group_owners(capture.arm).skip(capture.event_start);
                if !collect_reads(
                    events.iter().map(Arc::as_ref).zip(guards).zip(owners).enumerate().filter_map(
                        |(index, ((event, guard), (selected, owner)))| {
                            if owner.register_read.is_some() {
                                projected.get(&(index + capture.event_start)).map(|guard| (event, guard.as_deref()))
                            } else {
                                (selected || event.is_smt()).then_some((event, guard.as_deref()))
                            }
                        },
                    ),
                    &mut reads,
                ) {
                    return;
                }
            } else if !collect_reads(
                events.iter().map(Arc::as_ref).zip(guards.iter().map(Option::as_deref)),
                &mut reads,
            ) {
                return;
            }
        } else if capture.trace_checkpoint == self.trace.checkpoints && head_len(&self.trace) == self.trace.head.len() {
            let Some(events) = self.trace.head.get(capture.event_start..) else { return };
            let mut guards =
                self.trace.event_guards.iter().skip_while(|(index, _)| *index < capture.event_start).peekable();
            if !collect_reads(
                events.iter().enumerate().map(|(index, event)| {
                    let guard = if guards.peek().is_some_and(|(position, _)| *position == index + capture.event_start) {
                        guards.next().map(|(_, guard)| guard.as_ref())
                    } else {
                        None
                    };
                    (event, guard)
                }),
                &mut reads,
            ) {
                return;
            }
        } else {
            // 并行推演可封存已发布的迹。创建检查点不撤销主求解器的绑定。
            let mut segment = &self.trace;
            let mut len = 0;
            while segment.checkpoints > capture.trace_checkpoint {
                len += head_len(segment);
                let Some(previous) = segment.tail.as_ref() else { return };
                segment = previous;
            }
            if segment.checkpoints != capture.trace_checkpoint {
                return;
            }
            let Some(last) = head_len(segment).checked_sub(capture.event_start) else { return };
            let events: Vec<_> = self.trace.events_with_guard_nodes_rev().take(len + last).collect();
            if !collect_reads(
                events.into_iter().rev().map(|(event, guard)| (event, guard.map(Arc::as_ref))),
                &mut reads,
            ) {
                return;
            }
        }

        if reads.iter().any(|read| !registers.iter().any(|(name, _)| *name == read.register)) {
            return;
        }

        let mut symbols = value.symbolic_variables();
        for arg in &capture.args {
            arg.collect_symbolic_variables(&mut symbols);
        }
        for guard in &capture.guards {
            guard.collect_variables(&mut symbols);
        }
        for read in &reads {
            if let Some(value) = &read.value {
                value.collect_symbolic_variables(&mut symbols);
            }
            if let Some(guard) = &read.guard {
                guard.collect_variables(&mut symbols);
            }
        }
        if !symbols.iter().all(|symbol| self.decls.contains_key(symbol)) {
            return;
        }
        self.call_memo.serial = self.call_memo.serial.checked_add(1).expect("调用备忘录版本溢出");
        let entries = self.call_memo.entries.entry(capture.hash).or_default();
        entries.retain(|entry| {
            entry.function != capture.function || entry.args != capture.args || entry.guards != capture.guards
        });
        entries.push(Arc::new(Entry {
            serial: self.call_memo.serial,
            function: capture.function,
            args: capture.args.clone(),
            guards: capture.guards.clone(),
            registers,
            lets,
            symbols: symbols.into_iter().collect(),
            reads,
            value: value.clone(),
        }));
    }
}

fn head_len<B>(trace: &Trace<B>) -> usize {
    trace.local_len() + trace.head_prefix.as_ref().map_or(0, |prefix| prefix.events.len())
}

fn collect_reads<'a, B: BV>(
    events: impl Iterator<Item = (&'a Event<B>, Option<&'a EventGuard>)>,
    reads: &mut Vec<Read<B>>,
) -> bool {
    let mut declared = None;
    for (event, guard) in events {
        // 缩写等式只能定义一个刚声明的自由符号。独立声明会引入新的非确定性。
        if let Some(symbol) = declared.take() {
            if matches!(event, Event::Smt(Def::Assert(exp), attrs, _) if attrs.is_abbreviation() && abbreviation_parts(exp).0 == symbol)
            {
                continue;
            }
            return false;
        }
        match event {
            Event::Smt(Def::DeclareConst(symbol, _), ..) => declared = Some(*symbol),
            Event::Smt(Def::DefineConst(..) | Def::DefineEnum(..), ..) | Event::Fork(..) | Event::Merge(..) => (),
            Event::ReadReg(register, accessors, value) => reads.push(Read {
                register: *register,
                accessors: accessors.clone(),
                value: Some(value.clone()),
                guard: guard.map(|guard| guard.expression().clone()),
            }),
            _ => return false,
        }
    }
    declared.is_none()
}
