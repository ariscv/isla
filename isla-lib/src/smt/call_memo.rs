//! 只读调用结果及其读取事件随求解器前缀存活。
mod guards;
mod trie;

use super::*;
use crate::executor::program_control::stopping;
use crate::ir::{Bindings, UVal};
use crate::register::RegisterBindings;
use guards::{GuardChainId, GuardChains, GuardId, GuardInterner};
use trie::CallKeys;

pub(super) struct MemoMark {
    serial: u64,
    dependencies: usize,
    clear_epoch: u64,
    guards_len: usize,
    chains_len: usize,
}

pub(super) struct Memo<B> {
    calls: CallKeys<B>,
    hasher: ahash::RandomState,
    guards: GuardInterner,
    chains: GuardChains,
    active_chain: GuardChainId,
    active_covered: ahash::AHashMap<GuardId, u32>,
    prefix: Arc<()>,
    serial: u64,
    clear_epoch: u64,
    dependencies: Vec<Dependency<B>>,
    dependency_base: usize,
    register_reads: ahash::AHashMap<(Name, u64), usize>,
    dependency_floor: usize,
    remote_dispatches: u64,
    #[cfg(test)]
    hash_override: Option<u64>,
}

impl<B> Default for Memo<B> {
    fn default() -> Self {
        Self {
            calls: CallKeys::default(),
            hasher: Default::default(),
            guards: GuardInterner::default(),
            chains: GuardChains::default(),
            active_chain: GuardChainId::EMPTY,
            active_covered: Default::default(),
            prefix: Arc::new(()),
            serial: 0,
            clear_epoch: 0,
            dependencies: Vec::new(),
            dependency_base: 0,
            register_reads: Default::default(),
            dependency_floor: 0,
            remote_dispatches: 0,
            #[cfg(test)]
            hash_override: None,
        }
    }
}

impl<B> Memo<B> {
    pub(super) fn mark(&self) -> MemoMark {
        MemoMark {
            serial: self.serial,
            dependencies: self.dependency_end(),
            clear_epoch: self.clear_epoch,
            guards_len: self.guards.len(),
            chains_len: self.chains.len(),
        }
    }

    pub(super) fn rollback(&mut self, mark: MemoMark) {
        let dependencies = mark.dependencies.saturating_sub(self.dependency_base);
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
        if self.serial != mark.serial {
            self.calls.rollback(mark.serial, &self.chains);
        }
        if self.clear_epoch == mark.clear_epoch {
            debug_assert!((self.active_chain.0 as usize) <= mark.chains_len);
            self.chains.truncate(mark.chains_len, &mut self.guards);
            self.guards.truncate(mark.guards_len);
        }
    }

    pub(super) fn commit_outermost(&mut self) {
        self.calls.clear_writes();
    }

    fn clear(&mut self, conditions: &[Exp<Sym>]) {
        self.clear_epoch = self.clear_epoch.wrapping_add(1);
        self.calls = CallKeys::default();
        self.clear_dependencies();
        self.prefix = Arc::new(());
        self.guards = GuardInterner::default();
        self.chains = GuardChains::default();
        self.active_chain = GuardChainId::EMPTY;
        self.active_covered.clear();
        for condition in conditions {
            self.push_guard(condition);
        }
    }

    pub(super) fn active_depth(&self) -> usize {
        self.chains.depth(self.active_chain) as usize
    }

    fn push_guard(&mut self, condition: &Exp<Sym>) {
        let guard = self.guards.intern(condition);
        self.active_chain = self.chains.intern(self.active_chain, guard);
        self.guards.retain_root_exp(guard, self.active_chain, condition);
        self.guards.for_each_covered(guard, |id| {
            let count = self.active_covered.entry(id).or_insert(0);
            *count = count.checked_add(1).expect("活动守卫覆盖计数溢出");
        });
    }

    fn pop_guard(&mut self) {
        let node = self.chains.node(self.active_chain);
        self.active_chain = node.parent;
        self.guards.for_each_covered(node.guard, |id| {
            let std::collections::hash_map::Entry::Occupied(mut count) = self.active_covered.entry(id) else {
                panic!("被弹出的守卫必须处于活动覆盖集合");
            };
            if *count.get() == 1 {
                count.remove();
            } else {
                *count.get_mut() = count.get().checked_sub(1).expect("活动守卫覆盖计数下溢");
            }
        });
    }

    fn dependency_end(&self) -> usize {
        self.dependency_base.checked_add(self.dependencies.len()).expect("调用备忘录依赖位置溢出")
    }

    fn clear_dependencies(&mut self) {
        // 保持活动保存点的依赖位置有效，清空后写入的依赖必须能继续回滚。
        self.dependency_base = self.dependency_end();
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
    UntracedRead(Name, Vec<Accessor>, GuardChainId, Option<Exp<Sym>>),
    Effect,
}

pub(crate) struct Capture<B> {
    prefix: Arc<()>,
    dependency_start: usize,
    hash: u64,
    function: Name,
    args: Vec<Val<B>>,
    guard_chain: GuardChainId,
    guard_chain_generation: u32,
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
    registers: Vec<(Name, u64)>,
    lets: Vec<(Name, Val<B>)>,
    symbols: Vec<Sym>,
    guarded_without_occurrences: bool,
    pub(crate) reads: Vec<Read<B>>,
    pub(crate) has_relative_occurrences: bool,
    pub(crate) value: Val<B>,
}

impl<B: BV> Solver<'_, B> {
    pub(super) fn push_transaction_condition(&mut self, condition: Exp<Sym>) {
        self.call_memo.push_guard(&condition);
        self.transaction_conditions.push(condition);
        debug_assert_eq!(self.call_memo.active_depth(), self.transaction_conditions.len());
    }

    pub(super) fn pop_transaction_condition(&mut self) {
        self.transaction_conditions.pop().unwrap();
        self.call_memo.pop_guard();
        debug_assert_eq!(self.call_memo.active_depth(), self.transaction_conditions.len());
    }

    pub(super) fn extend_transaction_conditions(&mut self, conditions: impl IntoIterator<Item = Exp<Sym>>) {
        for condition in conditions {
            self.push_transaction_condition(condition);
        }
    }

    pub(super) fn truncate_transaction_conditions(&mut self, depth: usize) {
        assert!(depth <= self.transaction_conditions.len());
        while self.transaction_conditions.len() > depth {
            self.pop_transaction_condition();
        }
    }

    pub(super) fn clear_call_memo(&mut self) {
        self.call_memo.clear(&self.transaction_conditions);
        debug_assert_eq!(self.call_memo.active_depth(), self.transaction_conditions.len());
    }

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
                self.call_memo.active_chain,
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
        #[cfg(test)]
        let hash = self.call_memo.hash_override.unwrap_or(hash);
        if let Some(entry) =
            self.call_memo.calls.lookup(hash, function, args, &self.call_memo.active_covered, |entry| {
                (!entry.guarded_without_occurrences || self.current_logical_arm().is_none())
                    && entry
                        .registers
                        .iter()
                        .all(|&(name, revision)| !stopping() && regs.memo_revision(name) == Some(revision))
                    && entry
                        .lets
                        .iter()
                        .all(|(name, value)| !stopping() && matches!(lets.get(name), Some(UVal::Init(v)) if v == value))
                    && entry.symbols.iter().all(|symbol| !stopping() && self.decls.contains_key(symbol))
            })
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
            guard_chain: self.call_memo.active_chain,
            guard_chain_generation: self.call_memo.chains.generation(self.call_memo.active_chain),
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
            || capture.guard_chain != self.call_memo.active_chain
            || capture.guard_chain_generation != self.call_memo.chains.generation(self.call_memo.active_chain)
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
                Dependency::UntracedRead(register, accessors, chain, guard) => {
                    let Some(guards) = self.call_memo.chains.strip_prefix(*chain, capture.guard_chain) else { return };
                    let guard = guards.into_iter().fold(guard.clone(), |inner, outer| {
                        let outer = self.call_memo.guards.root_exp(outer).clone();
                        Some(match inner {
                            Some(inner) => Exp::And(Box::new(outer), Box::new(inner)),
                            None => outer,
                        })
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
        for guard in &self.transaction_conditions {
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
        let entry = Entry {
            serial: self.call_memo.serial,
            registers,
            lets,
            symbols: symbols.into_iter().collect(),
            guarded_without_occurrences,
            reads,
            has_relative_occurrences,
            value: value.clone(),
        };
        self.call_memo.calls.insert(
            capture.hash,
            capture.function,
            &capture.args,
            &self.call_memo.chains,
            capture.guard_chain,
            entry,
            capture.transaction.is_some(),
        );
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    fn context() -> Context {
        configure_tastic(Tactic::Qfaufbv);
        Context::new(Config::new())
    }

    fn value(id: u32) -> Val<B64> {
        Val::Symbolic(Sym::from_u32(id))
    }

    fn declare(solver: &mut Solver<B64>, n: u32) {
        for _ in 0..n {
            solver.declare_const(Ty::Bool, SourceLoc::unknown());
        }
    }

    fn begin(solver: &mut Solver<B64>, function: Name) -> Result<Arc<Entry<B64>>, Capture<B64>> {
        solver.begin_readonly_call(function, &[], &RegisterBindings::new(), &Bindings::default())
    }

    fn save(solver: &mut Solver<B64>, function: Name, sym: u32) {
        let capture = begin(solver, function).err().unwrap();
        solver.finish_readonly_call(&capture, &value(sym), true);
    }

    fn hit(solver: &mut Solver<B64>, function: Name) -> Option<Val<B64>> {
        begin(solver, function).ok().map(|entry| entry.value.clone())
    }

    fn and(left: Exp<Sym>, right: Exp<Sym>) -> Exp<Sym> {
        Exp::And(Box::new(left), Box::new(right))
    }

    fn var(id: u32) -> Exp<Sym> {
        Exp::Var(Sym::from_u32(id))
    }

    #[test]
    fn call_memo_deep_conjunct_lookup_uses_no_expression_equality() {
        let [function, other] = [520, 521].map(Name::from_u32);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 4);
        let left = (0..127).fold(var(0), |guard, _| and(guard, var(1)));
        let right = (0..127).fold(var(2), |guard, _| and(guard, var(1)));
        let a = and(left.clone(), var(1));
        let b = and(right, var(1));
        assert_eq!(a.subexpressions().count(), 257);
        assert_eq!(b.subexpressions().count(), 257);
        solver.start_transaction();
        solver.with_transaction_condition(&a, |solver| {
            assert_eq!(solver.call_memo.guards.visits, 257);
            save(solver, function, 3);
        });
        solver.with_transaction_condition(&left, |solver| save(solver, other, 2));
        solver.with_transaction_condition(&b, |solver| {
            smtlib::EXP_EQUALITY_CHECKS.set(0);
            assert_eq!(hit(solver, function), None);
            assert_eq!(smtlib::EXP_EQUALITY_CHECKS.get(), 0);
        });
        solver.with_transaction_condition(&a, |solver| {
            smtlib::EXP_EQUALITY_CHECKS.set(0);
            assert_eq!(hit(solver, function), Some(value(3)));
            assert_eq!(hit(solver, other), Some(value(2)));
            assert_eq!(smtlib::EXP_EQUALITY_CHECKS.get(), 0);
        });
    }

    #[test]
    fn call_memo_conjunct_coverage_preserves_newest_visible_entry() {
        let function = Name::from_u32(520);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 4);
        let (a, b) = (var(0), var(1));
        let conjunction = and(a.clone(), b.clone());
        solver.start_transaction();
        let newer = solver.with_transaction_condition(&conjunction, |solver| begin(solver, function).err().unwrap());
        solver.with_transaction_condition(&a, |solver| save(solver, function, 2));
        solver.with_transaction_condition(&conjunction, |solver| {
            assert_eq!(hit(solver, function), Some(value(2)));
            solver.finish_readonly_call(&newer, &value(3), true);
            assert_eq!(hit(solver, function), Some(value(3)));
        });
        solver.with_transaction_condition(&a, |solver| {
            solver.with_transaction_condition(&b, |solver| assert_eq!(hit(solver, function), Some(value(2))));
        });
        solver.with_transaction_condition(&Exp::Or(Box::new(a), Box::new(b)), |solver| {
            assert_eq!(hit(solver, function), None);
        });
    }

    #[test]
    fn call_memo_rolls_back_writes_and_keeps_capture_guard_order() {
        let [function, other] = [520, 521].map(Name::from_u32);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 6);
        solver.start_transaction();
        let sibling_capture = solver.with_transaction_condition(&var(0), |solver| {
            solver.with_transaction_condition(&var(2), |solver| {
                let capture = begin(solver, function).err().unwrap();
                let sibling_capture = begin(solver, other).err().unwrap();
                solver.with_transaction_condition(&var(1), |_| {});
                solver.finish_readonly_call(&capture, &value(3), true);
                assert_eq!(hit(solver, function), Some(value(3)));
                sibling_capture
            })
        });
        solver.with_transaction_condition(&var(1), |solver| {
            solver.with_transaction_condition(&var(2), |solver| {
                assert_eq!(hit(solver, function), None);
                solver.finish_readonly_call(&sibling_capture, &value(4), true);
                assert_eq!(hit(solver, other), None);
            });
        });
        drop(sibling_capture);
        let tx = solver.start_transaction();
        solver.with_transaction_condition(&var(1), |solver| {
            save(solver, function, 4);
            assert_eq!(hit(solver, function), Some(value(4)));
        });
        solver.rollback_transaction(tx);
        solver.with_transaction_condition(&var(1), |solver| assert_eq!(hit(solver, function), None));
        solver.with_transaction_condition(&var(0), |solver| {
            solver.with_transaction_condition(&var(2), |solver| assert_eq!(hit(solver, function), Some(value(3))));
        });
        solver.with_transaction_condition(&var(1), |solver| {
            let old = begin(solver, other).err().unwrap();
            let new = begin(solver, other).err().unwrap();
            solver.finish_readonly_call(&old, &value(4), true);
            let tx = solver.start_transaction();
            solver.finish_readonly_call(&new, &value(5), true);
            assert_eq!(hit(solver, other), Some(value(5)));
            solver.rollback_transaction(tx);
            assert_eq!(hit(solver, other), None);
        });
    }

    #[test]
    fn call_memo_rollback_truncates_guards_with_and_without_writes() {
        let function = Name::from_u32(520);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 6);
        let outer = solver.start_transaction_with_guard(Some(and(var(0), var(1))));
        let sizes = |solver: &Solver<B64>| (solver.call_memo.guards.sizes(), solver.call_memo.chains.sizes());
        assert_eq!(sizes(&solver), ((3, 3, 1), (1, 1)));
        for write in [false, true] {
            let tx = solver.start_transaction_with_guard(Some(and(var(2), var(3))));
            solver.with_transaction_condition(&var(0), |solver| {
                solver.with_transaction_condition(&var(4), |solver| {
                    if write {
                        save(solver, function, 5);
                        assert_eq!(hit(solver, function), Some(value(5)));
                    }
                    assert_eq!(sizes(solver), ((7, 7, 4), (4, 4)));
                });
            });
            solver.rollback_transaction(tx);
            assert_eq!(sizes(&solver), ((3, 3, 1), (1, 1)));
            assert_eq!(solver.call_memo.active_depth(), 1);
            assert_eq!(solver.call_memo.active_covered.len(), 3);
            assert!(solver.call_memo.active_covered.values().all(|&count| count == 1));
        }
        let tx = solver.start_transaction_with_guard(Some(and(var(2), var(3))));
        solver.with_transaction_condition(&var(0), |solver| {
            solver.with_transaction_condition(&var(4), |solver| assert_eq!(hit(solver, function), None));
        });
        solver.rollback_transaction(tx);
        solver.rollback_transaction(outer);
        assert_eq!(sizes(&solver), ((0, 0, 0), (0, 0)));
    }

    #[test]
    fn call_memo_clear_before_rollback_preserves_rebuilt_active_chain() {
        let [function, other] = [520, 521].map(Name::from_u32);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 5);
        let tx = solver.start_transaction_with_guard(Some(var(0)));
        solver.with_transaction_condition(&and(var(1), var(2)), |_| {});
        let inner = solver.start_transaction_with_guard(Some(var(3)));
        save(&mut solver, function, 4);
        solver.clear_call_memo();
        assert_eq!(solver.call_memo.active_depth(), 2);
        assert_eq!(solver.transaction_conditions.len(), 2);
        save(&mut solver, other, 4);
        assert_eq!(hit(&mut solver, other), Some(value(4)));
        solver.rollback_transaction(inner);
        assert_eq!(solver.call_memo.active_depth(), 1);
        assert_eq!(solver.transaction_conditions, [var(0)]);
        assert_eq!(solver.call_memo.guards.sizes(), (2, 2, 2));
        assert_eq!(solver.call_memo.chains.sizes(), (2, 2));
        solver.with_transaction_condition(&var(3), |solver| {
            assert_eq!(hit(solver, function), None);
            assert_eq!(hit(solver, other), None);
        });
        solver.rollback_transaction(tx);
        assert_eq!(solver.call_memo.active_depth(), 0);
        assert_eq!(solver.transaction_conditions.len(), 0);
    }

    #[test]
    fn call_memo_reused_chain_id_cannot_revive_a_rolled_back_capture() {
        let function = Name::from_u32(520);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 3);
        solver.start_transaction();
        let tx = solver.start_transaction_with_guard(Some(var(0)));
        let capture = begin(&mut solver, function).err().unwrap();
        solver.rollback_transaction(tx);
        let sibling = solver.start_transaction_with_guard(Some(var(1)));
        solver.finish_readonly_call(&capture, &value(2), true);
        assert_eq!(hit(&mut solver, function), None);
        solver.rollback_transaction(sibling);
    }

    #[test]
    fn call_memo_rollback_discards_dependencies_recorded_after_the_log_was_cleared() {
        let [function, other, register] = [520, 521, 522].map(Name::from_u32);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 1);
        solver.start_transaction();
        let first = begin(&mut solver, function).err().unwrap();
        solver.record_memo_register(register, Some(1));
        assert_eq!(solver.call_memo.dependencies.len(), 1);
        let tx = solver.start_transaction();
        solver.finish_readonly_call(&first, &value(0), false);
        drop(first);
        assert_eq!(solver.call_memo.dependencies.len(), 0);
        let second = begin(&mut solver, other).err().unwrap();
        solver.with_transaction_condition(&var(0), |solver| {
            solver.record_memo_untraced_read(register, &[], None);
        });
        assert_eq!(solver.call_memo.dependencies.len(), 1);
        solver.rollback_transaction(tx);
        assert_eq!(solver.call_memo.dependencies.len(), 0);
        solver.finish_readonly_call(&second, &value(0), true);
    }

    #[test]
    fn call_memo_keeps_write_records_until_outermost_commit() {
        let [outside, outer, inner] = [520, 521, 522].map(Name::from_u32);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 3);
        save(&mut solver, outside, 0);
        assert_eq!(solver.call_memo.calls.writes_len(), 0);
        solver.start_transaction();
        save(&mut solver, outer, 1);
        assert_eq!(solver.call_memo.calls.writes_len(), 1);
        solver.start_transaction();
        save(&mut solver, inner, 2);
        assert_eq!(solver.call_memo.calls.writes_len(), 2);
        solver.commit_transaction();
        assert_eq!(solver.call_memo.calls.writes_len(), 2);
        solver.commit_transaction();
        assert_eq!(solver.call_memo.calls.writes_len(), 0);
        assert_eq!(hit(&mut solver, outside), Some(value(0)));
        assert_eq!(hit(&mut solver, outer), Some(value(1)));
        assert_eq!(hit(&mut solver, inner), Some(value(2)));
    }

    #[test]
    fn call_memo_checks_registers_and_lets_on_each_compatible_entry() {
        let [function, other, register, let_name] = [520, 521, 522, 523].map(Name::from_u32);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 5);
        let mut regs = RegisterBindings::new();
        regs.insert(register, false, UVal::Init(Val::Bool(false)));
        let mut lets = Bindings::default();
        lets.insert(let_name, UVal::Init(Val::Bool(false)));
        let (a, b, c) = (var(0), var(1), var(2));
        solver.start_transaction();
        solver.with_transaction_condition(&a, |solver| save(solver, function, 3));
        solver.with_transaction_condition(&b, |solver| {
            let capture = solver.begin_readonly_call(function, &[], &regs, &lets).err().unwrap();
            solver.record_memo_register(register, regs.memo_revision(register));
            solver.record_memo_let(let_name, &Val::Bool(false));
            solver.finish_readonly_call(&capture, &value(4), true);
        });
        solver.with_transaction_condition(&c, |solver| {
            let capture = solver.begin_readonly_call(other, &[], &regs, &lets).err().unwrap();
            solver.record_memo_register(register, regs.memo_revision(register));
            solver.finish_readonly_call(&capture, &value(4), true);
        });
        let checks = thread_smt_check_count();
        solver.with_transaction_condition(&and(a, b.clone()), |solver| {
            let entry = |solver: &mut Solver<B64>, lets: &Bindings<B64>| {
                solver.begin_readonly_call(function, &[], &regs, lets).ok().unwrap().value.clone()
            };
            assert_eq!(entry(solver, &lets), value(4));
            lets.insert(let_name, UVal::Init(Val::Bool(true)));
            assert_eq!(entry(solver, &lets), value(3));
        });
        solver.with_transaction_condition(&b, |solver| {
            assert!(solver.begin_readonly_call(function, &[], &regs, &lets).is_err());
        });
        regs.update_values(|name, v| {
            assert_eq!(name, register);
            *v = Val::Bool(true);
            true
        });
        solver.with_transaction_condition(&c, |solver| {
            assert!(solver.begin_readonly_call(other, &[], &regs, &lets).is_err());
        });
        assert_eq!(thread_smt_check_count() - checks, 0);
    }

    #[test]
    fn call_memo_counts_shared_coverage_and_rebuilds_it_on_clear() {
        let [function, other] = [520, 521].map(Name::from_u32);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 3);
        let compound = (0..8).fold(var(0), |guard, _| and(guard.clone(), guard));
        let expected = |solver: &Solver<B64>, depth, repeats| {
            assert_eq!(solver.call_memo.active_depth(), depth);
            assert_eq!(solver.call_memo.active_covered.len(), 9);
            assert!(solver.call_memo.active_covered.values().all(|&count| count == repeats));
        };
        let tx = solver.start_transaction_with_guard(Some(compound.clone()));
        assert_eq!(solver.call_memo.guards.visits, 511);
        expected(&solver, 1, 1);
        save(&mut solver, function, 1);
        let stale = begin(&mut solver, other).err().unwrap();
        let inner = solver.start_transaction_with_guard(Some(compound));
        expected(&solver, 2, 2);
        solver.rollback_transaction(inner);
        expected(&solver, 1, 1);
        assert_eq!(hit(&mut solver, function), Some(value(1)));

        solver.clear_call_memo();
        expected(&solver, 1, 1);
        solver.finish_readonly_call(&stale, &value(2), true);
        assert_eq!(hit(&mut solver, other), None);
        assert_eq!(hit(&mut solver, function), None);
        save(&mut solver, function, 2);
        assert_eq!(hit(&mut solver, function), Some(value(2)));
        solver.rollback_transaction(tx);
        assert_eq!(solver.call_memo.active_depth(), 0);
        assert_eq!(solver.call_memo.active_covered.len(), 0);
    }

    #[test]
    fn call_memo_probes_the_smaller_set_and_keeps_colliding_keys_distinct() {
        let [function, other] = [520, 521].map(Name::from_u32);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 132);
        solver.call_memo.hash_override = Some(7);
        let regs = RegisterBindings::new();
        let lets = Bindings::default();
        let args = [Val::Bool(false)];
        let other_args = [Val::Bool(true)];
        let lookup =
            |solver: &mut Solver<B64>, args: &[Val<B64>]| solver.begin_readonly_call(function, args, &regs, &lets);
        let mut replacement = None;
        // 直接同步守卫栈，单独测量备忘录两侧集合的探测次数。
        for i in 0..64 {
            solver.push_transaction_condition(var(i));
            let capture = lookup(&mut solver, &args).err().unwrap();
            if i == 37 {
                replacement = Some(lookup(&mut solver, &args).err().unwrap());
            }
            solver.finish_readonly_call(&capture, &value(i + 64), true);
            solver.pop_transaction_condition();
        }
        assert_eq!(solver.call_memo.calls.root_children(7, function, &args), 64);
        solver.push_transaction_condition(var(37));
        assert_eq!(lookup(&mut solver, &args).ok().unwrap().value, value(101));
        assert_eq!(trie::LOOKUP_COUNTS.get(), (1, 1));
        solver.finish_readonly_call(&replacement.unwrap(), &value(129), true);
        assert_eq!(solver.call_memo.calls.root_children(7, function, &args), 64);
        let capture = lookup(&mut solver, &other_args).err().unwrap();
        solver.finish_readonly_call(&capture, &value(130), true);
        assert_eq!(lookup(&mut solver, &args).ok().unwrap().value, value(129));
        assert_eq!(lookup(&mut solver, &other_args).ok().unwrap().value, value(130));
        save(&mut solver, other, 131);
        solver.pop_transaction_condition();

        let wide = (1..129).fold(var(0), |guard, id| and(guard, var(id)));
        solver.push_transaction_condition(wide);
        assert_eq!(solver.call_memo.active_covered.len(), 257);
        assert_eq!(hit(&mut solver, other), Some(value(131)));
        assert_eq!(trie::LOOKUP_COUNTS.get(), (1, 1));
        solver.pop_transaction_condition();
    }

    #[test]
    fn call_memo_untraced_read_rebuilds_the_ordered_guard_suffix() {
        let [function, other, register, field] = [520, 521, 522, 523].map(Name::from_u32);
        let context = context();
        let mut solver = Solver::new(&context);
        declare(&mut solver, 5);
        let mut regs = RegisterBindings::new();
        regs.insert(register, false, UVal::Init(Val::Bool(false)));
        let lets = Bindings::default();
        let path = vec![Accessor::Field(field)];
        let checks = thread_smt_check_count();
        let tx = solver.start_transaction();
        solver.with_transaction_condition(&var(0), |solver| {
            let capture = solver.begin_readonly_call(function, &[], &regs, &lets).err().unwrap();
            solver.with_transaction_condition(&var(1), |solver| {
                solver.with_transaction_condition(&var(2), |solver| {
                    solver.record_memo_register(register, regs.memo_revision(register));
                    solver.record_memo_untraced_read(register, &path, Some(&var(3)));
                });
            });
            solver.finish_readonly_call(&capture, &value(4), true);
            let entry = solver.begin_readonly_call(function, &[], &regs, &lets).ok().unwrap();
            assert_eq!(entry.value, value(4));
            let [read] = entry.reads.as_slice() else { panic!("必须重构一条未跟踪的读取") };
            assert_eq!(read.register, register);
            assert_eq!(read.accessors, path);
            assert_eq!(read.value, None);
            assert_eq!(read.occurrence, None);
            assert_eq!(read.guard, Some(and(var(1), and(var(2), var(3)))));
        });
        let capture = solver.with_transaction_condition(&var(0), |solver| begin(solver, other).err().unwrap());
        solver.with_transaction_condition(&var(1), |solver| {
            solver.record_memo_register(register, regs.memo_revision(register));
            solver.record_memo_untraced_read(register, &path, None);
        });
        solver.with_transaction_condition(&var(0), |solver| {
            solver.finish_readonly_call(&capture, &value(4), true);
            assert_eq!(hit(solver, other), None);
        });
        solver.rollback_transaction(tx);
        assert_eq!(thread_smt_check_count() - checks, 0);
    }
}
