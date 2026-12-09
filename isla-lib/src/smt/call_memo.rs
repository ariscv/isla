//! 只读调用结果及其读取事件随求解器前缀存活。
use super::*;
use crate::executor::program_control::stopping;
use crate::ir::{Bindings, UVal};
use crate::register::RegisterBindings;

pub(super) struct Memo<B> {
    entries: ahash::AHashMap<u64, Vec<Arc<Entry<B>>>>,
    hasher: ahash::RandomState,
    prefix: Arc<()>,
    serial: u64,
    dependencies: Vec<Dependency<B>>,
    register_reads: ahash::AHashMap<(Name, u64), usize>,
    dependency_floor: usize,
    remote_dispatches: u64,
}

impl<B> Default for Memo<B> {
    fn default() -> Self {
        Self {
            entries: Default::default(),
            hasher: Default::default(),
            prefix: Arc::new(()),
            serial: 0,
            dependencies: Vec::new(),
            register_reads: Default::default(),
            dependency_floor: 0,
            remote_dispatches: 0,
        }
    }
}

impl<B> Memo<B> {
    pub(super) fn mark(&self) -> (u64, usize) {
        (self.serial, self.dependencies.len())
    }

    pub(super) fn rollback(&mut self, (serial, dependencies): (u64, usize)) {
        while self.dependencies.len() > dependencies {
            if let Some(Dependency::Register(name, revision, previous)) = self.dependencies.pop() {
                if let Some(index) = previous {
                    self.register_reads.insert((name, revision), index);
                } else {
                    self.register_reads.remove(&(name, revision));
                }
            }
        }
        self.dependency_floor = self.dependency_floor.min(self.dependencies.len());
        if self.serial != serial {
            self.entries.retain(|_, entries| {
                entries.retain(|entry| entry.serial <= serial);
                !entries.is_empty()
            });
        }
    }

    pub(super) fn clear(&mut self) {
        self.entries.clear();
        self.clear_dependencies();
        self.prefix = Arc::new(());
    }

    fn clear_dependencies(&mut self) {
        self.dependencies.clear();
        self.register_reads.clear();
        self.dependency_floor = 0;
    }

    fn recording(&self) -> bool {
        Arc::strong_count(&self.prefix) > 1
    }
}

enum Dependency<B> {
    Register(Name, u64, Option<usize>),
    Let(Name, Val<B>),
    UntracedRead(Name, Vec<Accessor>, Vec<Exp<Sym>>, Option<Exp<Sym>>),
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
    remote_dispatches: u64,
}

pub(crate) struct Read<B> {
    pub(crate) register: Name,
    pub(crate) accessors: Vec<Accessor>,
    pub(crate) value: Option<Val<B>>,
    pub(crate) guard: Option<Exp<Sym>>,
    pub(crate) occurrence: Option<usize>,
}

pub(crate) struct Entry<B> {
    serial: u64,
    function: Name,
    args: Vec<Val<B>>,
    guards: Vec<Exp<Sym>>,
    registers: Vec<(Name, u64)>,
    lets: Vec<(Name, Val<B>)>,
    symbols: Vec<Sym>,
    guarded_without_occurrences: bool,
    pub(crate) reads: Vec<Read<B>>,
    pub(crate) has_relative_occurrences: bool,
    pub(crate) value: Val<B>,
}

fn conjunct(guard: &Exp<Sym>, premise: &Exp<Sym>) -> bool {
    guard == premise || matches!(guard, Exp::And(left, right) if conjunct(left, premise) || conjunct(right, premise))
}

impl<B: BV> Solver<'_, B> {
    pub(crate) fn record_memo_register(&mut self, name: Name, revision: Option<u64>) {
        if self.call_memo.recording() {
            let Some(revision) = revision else {
                self.call_memo.dependencies.push(Dependency::Effect);
                return;
            };
            let index = self.call_memo.dependencies.len();
            let previous = self.call_memo.register_reads.get(&(name, revision)).copied();
            if previous.is_some_and(|previous| previous >= self.call_memo.dependency_floor) {
                return;
            }
            self.call_memo.register_reads.insert((name, revision), index);
            // 回滚时恢复外层捕获已有的登记位置。
            self.call_memo.dependencies.push(Dependency::Register(name, revision, previous));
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

    pub(crate) fn record_memo_remote_dispatch(&mut self) {
        if self.call_memo.recording() {
            // 派发经过的保存点可以回滚，远端执行缺失的依赖仍不能由调用者验证。
            self.call_memo.remote_dispatches =
                self.call_memo.remote_dispatches.checked_add(1).expect("调用备忘录派单计数溢出");
        }
    }

    pub(crate) fn record_memo_untraced_read(
        &mut self,
        name: Name,
        accessors: &[Accessor],
        extra_guard: Option<&Exp<Sym>>,
    ) {
        if self.call_memo.recording() {
            self.call_memo.dependencies.push(Dependency::UntracedRead(
                name,
                accessors.to_vec(),
                self.transaction_conditions.clone(),
                extra_guard.cloned(),
            ));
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
                entries.iter().rev().take_while(|_| !stopping()).find(|entry| {
                    entry.function == function
                        && entry.args == args
                        && (!entry.guarded_without_occurrences || self.current_logical_arm().is_none())
                        && entry
                            .registers
                            .iter()
                            .all(|&(name, revision)| !stopping() && regs.memo_revision(name) == Some(revision))
                        && entry.lets.iter().all(|(name, value)| {
                            !stopping() && matches!(lets.get(name), Some(UVal::Init(v)) if v == value)
                        })
                        && entry
                            .guards
                            .iter()
                            .all(|guard| self.transaction_conditions.iter().any(|current| conjunct(current, guard)))
                        && entry.symbols.iter().all(|symbol| !stopping() && self.decls.contains_key(symbol))
                })
            })
            .cloned()
        {
            // 命中也必须向外层调用交付读取依赖。
            if self.call_memo.recording() {
                for &(name, revision) in &entry.registers {
                    if stopping() {
                        break;
                    }
                    self.record_memo_register(name, Some(revision));
                }
                for (name, value) in &entry.lets {
                    if stopping() {
                        break;
                    }
                    self.record_memo_let(*name, value);
                }
            }
            return Ok(entry);
        }
        if !self.call_memo.recording() {
            self.call_memo.clear_dependencies();
        }
        self.call_memo.dependency_floor = self.call_memo.dependencies.len();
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
            remote_dispatches: self.call_memo.remote_dispatches,
        })
    }

    pub(crate) fn finish_readonly_call(&mut self, capture: &Capture<B>, value: &Val<B>, joined: bool) {
        if joined {
            self.save_readonly_call(capture, value);
        }
        if Arc::ptr_eq(&capture.prefix, &self.call_memo.prefix) && Arc::strong_count(&capture.prefix) == 2 {
            self.call_memo.clear_dependencies();
        }
    }

    fn save_readonly_call(&mut self, capture: &Capture<B>, value: &Val<B>) {
        if !Arc::ptr_eq(&capture.prefix, &self.call_memo.prefix)
            || capture.remote_dispatches != self.call_memo.remote_dispatches
            || capture.transaction != self.savepoints.first().map(|saved| saved.token)
            || capture.arm != self.current_logical_arm()
            || capture.guards != self.transaction_conditions
        {
            return;
        }
        let mut registers = Vec::new();
        let mut lets = Vec::new();
        let mut reads = Vec::new();
        let Some(dependencies) = self.call_memo.dependencies.get(capture.dependency_start..) else { return };
        for (offset, dependency) in dependencies.iter().enumerate() {
            if stopping() {
                return;
            }
            match dependency {
                Dependency::Effect => return,
                Dependency::Register(name, revision, _) => {
                    if self.call_memo.register_reads[&(*name, *revision)] == capture.dependency_start + offset {
                        registers.push((*name, *revision));
                    }
                }
                Dependency::Let(name, value) => {
                    if !lets.iter().any(|(n, v)| n == name && v == value) {
                        lets.push((*name, value.clone()));
                    }
                }
                Dependency::UntracedRead(register, accessors, guards, guard) => {
                    let Some(guards) = guards.strip_prefix(capture.guards.as_slice()) else { return };
                    let guard =
                        guards.iter().rev().fold(guard.clone(), |inner, outer| {
                            Some(inner.map_or_else(
                                || outer.clone(),
                                |inner| Exp::And(Box::new(outer.clone()), Box::new(inner)),
                            ))
                        });
                    reads.push(Read {
                        register: *register,
                        accessors: accessors.clone(),
                        value: None,
                        guard,
                        occurrence: None,
                    });
                }
            }
        }
        if capture.transaction.is_some() {
            let Some(events) = self.transaction_events.get(capture.event_start..) else { return };
            let guards = &self.transaction_event_guards[capture.event_start..];
            let guarded = events
                .iter()
                .zip(guards)
                .take_while(|_| !stopping())
                .any(|(event, guard)| event.is_read_reg() && guard.is_some());
            if guarded && self.logical_arms.group_owners(None).len() != 0 {
                let projected = self.project_register_reads(capture.arm, Some(capture.event_start)).0;
                let owners = self.logical_arms.group_owners(capture.arm);
                if !collect_reads(
                    events.iter().map(Arc::as_ref).zip(guards).zip(owners.skip(capture.event_start)).enumerate().map(
                        |(index, ((event, guard), (selected, owner)))| {
                            if let Some(occurrence) = owner.register_read {
                                let guard = projected.get(&(index + capture.event_start));
                                (event, guard.and_then(Option::as_deref), guard.is_some(), Some(occurrence.get() - 1))
                            } else {
                                (event, guard.as_deref(), selected, None)
                            }
                        },
                    ),
                    &mut reads,
                ) {
                    return;
                }
            } else if !collect_reads(
                events.iter().zip(guards).map(|(event, guard)| (event.as_ref(), guard.as_deref(), true, None)),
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
                    (event, guard, true, None)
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
                if stopping() {
                    return;
                }
                len += head_len(segment);
                let Some(previous) = segment.tail.as_ref() else { return };
                segment = previous;
            }
            if segment.checkpoints != capture.trace_checkpoint {
                return;
            }
            let Some(last) = head_len(segment).checked_sub(capture.event_start) else { return };
            let events: Vec<_> =
                self.trace.events_with_guard_nodes_rev().take(len + last).take_while(|_| !stopping()).collect();
            if stopping() {
                return;
            }
            if !collect_reads(
                events.into_iter().rev().map(|(event, guard)| (event, guard.map(Arc::as_ref), true, None)),
                &mut reads,
            ) {
                return;
            }
        }

        let mut first_occurrences = ahash::AHashMap::new();
        let mut guarded_without_occurrences = false;
        for read in &reads {
            if stopping() || !registers.iter().any(|(name, _)| *name == read.register) {
                return;
            }
            if let Some(occurrence) = read.occurrence {
                first_occurrences
                    .entry((read.register, read.accessors.clone()))
                    .and_modify(|first: &mut usize| *first = (*first).min(occurrence))
                    .or_insert(occurrence);
            } else if read.value.is_some() && read.guard.is_some() {
                // 已发布的迹只保留生效守卫，无法为区域臂还原分支内读取序号。
                guarded_without_occurrences = true;
            }
        }

        let mut symbols = value.symbolic_variables();
        for arg in &capture.args {
            if stopping() {
                return;
            }
            arg.collect_symbolic_variables(&mut symbols);
        }
        for guard in &capture.guards {
            if stopping() {
                return;
            }
            guard.collect_variables(&mut symbols);
        }
        for read in &reads {
            if stopping() {
                return;
            }
            if let Some(value) = &read.value {
                value.collect_symbolic_variables(&mut symbols);
            }
            if let Some(guard) = &read.guard {
                guard.collect_variables(&mut symbols);
            }
        }
        if stopping() || !symbols.iter().all(|symbol| !stopping() && self.decls.contains_key(symbol)) {
            return;
        }
        let has_relative_occurrences = !first_occurrences.is_empty();
        if has_relative_occurrences {
            for read in &mut reads {
                if stopping() {
                    return;
                }
                if let Some(n) = &mut read.occurrence {
                    *n -= first_occurrences[&(read.register, read.accessors.clone())];
                }
            }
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
            guarded_without_occurrences,
            reads,
            has_relative_occurrences,
            value: value.clone(),
        }));
    }
}

fn head_len<B>(trace: &Trace<B>) -> usize {
    trace.local_len() + trace.head_prefix.as_ref().map_or(0, |prefix| prefix.events.len())
}

fn collect_reads<'a, B: BV>(
    events: impl Iterator<Item = (&'a Event<B>, Option<&'a EventGuard>, bool, Option<usize>)>,
    reads: &mut Vec<Read<B>>,
) -> bool {
    let mut declared = None;
    for (event, guard, selected, occurrence) in events {
        if stopping() {
            return false;
        }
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
            Event::ReadReg(register, accessors, value) => {
                if selected {
                    reads.push(Read {
                        register: *register,
                        accessors: accessors.clone(),
                        value: Some(value.clone()),
                        guard: guard.map(|guard| guard.expression().clone()),
                        occurrence,
                    });
                }
            }
            _ => return false,
        }
    }
    declared.is_none()
}
