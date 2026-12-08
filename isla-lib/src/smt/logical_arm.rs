//! 逻辑臂跨越多个原生作用域，拥有区域事务内的事件及周期贡献。
mod dependencies;
mod transfer;
use super::*;
use std::num::NonZeroUsize;
pub(crate) use transfer::SliceSuffix;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LogicalArm(NonZeroUsize);

impl LogicalArm {
    pub(crate) fn id(self) -> usize {
        self.0.get()
    }
}

#[derive(Clone, Copy, Default)]
pub(super) struct EffectOwner {
    arm: Option<LogicalArm>,
    pub(super) register_read: Option<NonZeroUsize>,
    pub(super) cycle: bool,
    discarded: bool,
    flags: u8,
}

impl EffectOwner {
    const SMT: u8 = 1 << 0;
    const TRACE_GUARD: u8 = 1 << 1;
    const MEMORY: u8 = 1 << 2;
    const REGISTER_READ: u8 = 1 << 3;

    fn new<B: BV>(arm: Option<LogicalArm>, event: &Event<B>) -> Self {
        let flags = u8::from(event.is_smt()) * Self::SMT
            | u8::from(event.has_trace_guard()) * Self::TRACE_GUARD
            | u8::from(event.is_memory_read_or_write()) * Self::MEMORY
            | u8::from(event.is_read_reg()) * Self::REGISTER_READ;
        Self { arm, flags, ..Self::default() }
    }

    pub(super) fn is_smt(&self) -> bool {
        self.flags & Self::SMT != 0
    }

    pub(super) fn has_trace_guard(&self) -> bool {
        self.flags & Self::TRACE_GUARD != 0
    }

    pub(super) fn is_memory_read_or_write(&self) -> bool {
        self.flags & Self::MEMORY != 0
    }

    pub(super) fn is_register_read(&self) -> bool {
        self.flags & Self::REGISTER_READ != 0
    }
}

#[derive(Clone)]
struct Arm {
    parent: Option<LogicalArm>,
    sources: Vec<LogicalArm>,
}

pub(super) struct LogicalArmSavepoint {
    pub(super) arms_len: usize,
    sources_undo_len: usize,
}

#[derive(Default)]
pub(super) struct LogicalArms {
    arms: Vec<Arm>,
    sources_undo: Vec<(LogicalArm, usize)>,
    active: Option<LogicalArm>,
    owners: Vec<EffectOwner>,
}

impl LogicalArms {
    fn record_prefix<B: BV>(&mut self, events: &[Arc<Event<B>>]) {
        assert!(self.owners.is_empty(), "公共前缀只登记一次");
        self.owners.extend(events.iter().map(|event| EffectOwner::new(None, event)));
    }

    pub(super) fn record_event<B: BV>(&mut self, event: &Event<B>) {
        if !self.arms.is_empty() || !self.owners.is_empty() {
            self.owners.push(EffectOwner::new(self.active, event));
        }
    }

    pub(super) fn mark_cycle<B: BV>(&mut self, events: &[Arc<Event<B>>]) {
        if !events.is_empty() {
            // 区域公共前缀也会产生周期，先登记它们，再分配逻辑臂。
            if self.owners.is_empty() {
                self.record_prefix(events);
            }
            self.owners.last_mut().unwrap().cycle = true;
        }
    }

    pub(super) fn mark_register_read(&mut self, occurrence: usize) {
        assert!(self.active.is_some(), "区域读取必须属于活动逻辑臂");
        self.owners.last_mut().expect("区域读取必须有缓冲事件").register_read =
            Some(NonZeroUsize::new(occurrence.checked_add(1).expect("读取序号溢出")).unwrap());
    }

    pub(super) fn has_register_reads(&self) -> bool {
        self.owners.iter().any(|owner| owner.register_read.is_some())
    }

    pub(super) fn savepoint(&self) -> LogicalArmSavepoint {
        LogicalArmSavepoint { arms_len: self.arms.len(), sources_undo_len: self.sources_undo.len() }
    }

    pub(super) fn rewind(&mut self, saved: LogicalArmSavepoint, events_len: usize) {
        while self.sources_undo.len() > saved.sources_undo_len {
            let (owner, len) = self.sources_undo.pop().unwrap();
            // 本层分配的臂会整批丢弃，循环压缩也可能已改写其编号。
            if owner.id() <= saved.arms_len {
                self.arms[owner.id() - 1].sources.truncate(len);
            }
        }
        self.arms.truncate(saved.arms_len);
        self.owners.truncate(events_len);
    }

    pub(super) fn record_global_event<B: BV>(&mut self, event: &Event<B>) {
        if !self.arms.is_empty() || !self.owners.is_empty() {
            self.owners.push(EffectOwner::new(None, event));
        }
    }

    pub(super) fn clear(&mut self) {
        assert!(self.active.is_none(), "根事务必须在全部逻辑臂停止后关闭");
        self.arms.clear();
        self.sources_undo.clear();
        self.owners.clear();
    }

    pub(super) fn heap_bytes(&self) -> usize {
        self.arms.capacity() * std::mem::size_of::<Arm>()
            + self.arms.iter().map(|arm| arm.sources.capacity() * std::mem::size_of::<LogicalArm>()).sum::<usize>()
            + self.sources_undo.capacity() * std::mem::size_of::<(LogicalArm, usize)>()
            + self.owners.capacity() * std::mem::size_of::<EffectOwner>()
    }

    fn reachable(&self, arm: LogicalArm, neighbours: impl Fn(LogicalArm, &Arm, &mut Vec<LogicalArm>)) -> Vec<bool> {
        let mut seen = vec![false; self.arms.len()];
        let mut pending = vec![arm];
        while let Some(id) = pending.pop() {
            let index = id.0.get() - 1;
            if !std::mem::replace(&mut seen[index], true) {
                let arm = &self.arms[index];
                pending.extend(&arm.sources);
                neighbours(id, arm, &mut pending);
            }
        }
        seen
    }

    /// 汇合组可见其成员、成员依赖及共同执行前缀。
    pub(super) fn group_events(
        &self,
        arm: Option<LogicalArm>,
    ) -> impl Iterator<Item = (bool, bool, Option<NonZeroUsize>)> + '_ {
        self.group_owners(arm).map(|(visible, owner)| (visible, owner.cycle, owner.register_read))
    }

    pub(super) fn group_owners(
        &self,
        arm: Option<LogicalArm>,
    ) -> impl ExactSizeIterator<Item = (bool, &EffectOwner)> + '_ {
        let seen = arm.map(|arm| self.reachable(arm, |_, arm, pending| pending.extend(arm.parent)));
        self.owners.iter().map(move |owner| {
            let visible =
                !owner.discarded && owner.arm.is_none_or(|id| seen.as_ref().is_none_or(|seen| seen[id.0.get() - 1]));
            (visible, owner)
        })
    }
}

impl<B: BV> Solver<'_, B> {
    pub(crate) fn current_logical_arm(&self) -> Option<LogicalArm> {
        self.logical_arms.active
    }

    pub(crate) fn new_logical_arm(&mut self, parent: Option<LogicalArm>) -> LogicalArm {
        assert!(!self.savepoints.is_empty(), "逻辑臂必须属于区域事务");
        assert!(parent.is_none_or(|id| id.0.get() <= self.logical_arms.arms.len()), "父臂必须已分配");
        if self.logical_arms.arms.is_empty() && self.logical_arms.owners.is_empty() {
            self.logical_arms.record_prefix(&self.transaction_events);
        }
        self.logical_arms.arms.push(Arm { parent, sources: Vec::new() });
        LogicalArm(NonZeroUsize::new(self.logical_arms.arms.len()).unwrap())
    }

    pub(crate) fn with_logical_arm<T>(&mut self, arm: LogicalArm, f: impl FnOnce(&mut Self) -> T) -> T {
        assert!(arm.0.get() <= self.logical_arms.arms.len(), "只能恢复已分配的逻辑臂");
        let prior = self.logical_arms.active.replace(arm);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(self)));
        assert_eq!(std::mem::replace(&mut self.logical_arms.active, prior), Some(arm));
        match result {
            Ok(value) => value,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }

    pub(crate) fn join_logical_arm(&mut self, owner: LogicalArm, sources: impl IntoIterator<Item = LogicalArm>) {
        let saved = &self.savepoints.last().expect("汇合逻辑臂必须处于区域事务中").logical_arms;
        let inputs = &mut self.logical_arms.arms[owner.id() - 1].sources;
        let previous_len = inputs.len();
        inputs.extend(sources.into_iter().filter(|source| *source != owner));
        if owner.id() <= saved.arms_len && inputs.len() != previous_len {
            self.logical_arms.sources_undo.push((owner, previous_len));
        }
    }

    /// 调用方已确定整条逻辑臂的正常出口不可达。只撤去该臂及后代的事件。
    /// 已提交断言受完整守卫保护；保留它们及定义，以供冻结的义务和其它存活记录使用。
    pub(crate) fn discard_logical_arm_effects(&mut self, arm: LogicalArm) {
        let journal = &self.logical_arms;
        let children = journal.children();
        // 撤销时沿下游作用域和本组成员走，不越过各组共用的前缀。
        let seen = journal.reachable(arm, |id, _, pending| pending.extend(&children[id.0.get() - 1]));
        let owned_by_arm = |owner: Option<LogicalArm>| owner.is_some_and(|id| seen[id.0.get() - 1]);
        assert!(!owned_by_arm(journal.active), "先退出当前原生作用域再丢弃逻辑臂");
        self.discard_effects(|_, owner| owned_by_arm(owner.arm));
    }

    pub(super) fn discard_dead_transaction_effects(&mut self, start: usize) {
        if self.logical_arms.owners.is_empty() {
            self.logical_arms.record_prefix(&self.transaction_events);
        }
        self.discard_effects(|index, _| index >= start);
    }

    fn discard_effects(&mut self, discard: impl Fn(usize, &EffectOwner) -> bool) {
        let journal = &mut self.logical_arms;
        assert_eq!(journal.owners.len(), self.transaction_events.len(), "事件归属必须对齐");
        assert_eq!(self.transaction_event_guards.len(), self.transaction_events.len(), "事件条件必须对齐");
        let savepoint = self.savepoints.last().expect("死臂必须在根提交前撤销").events_len;
        let mut removed_cycles = 0;
        let remove: Vec<_> = journal
            .owners
            .iter_mut()
            .enumerate()
            .map(|(index, owner)| {
                if !owner.is_smt() && discard(index, owner) {
                    assert!(index >= savepoint, "逻辑臂事件不能越过活动保存点");
                    if owner.register_read.is_some() {
                        // 保留原始位置供仍实际读取的臂使用，撤去死臂的读取条件。
                        owner.discarded = true;
                        return false;
                    }
                    removed_cycles += i128::from(owner.cycle);
                    return true;
                }
                false
            })
            .collect();
        assert!(removed_cycles <= self.cycles, "撤销的周期不能超过当前计数");
        self.cycles -= removed_cycles;
        let first_removed = remove.iter().position(|drop| *drop);
        if let Some(start) = first_removed {
            self.invalidate_error_snapshot(start);
            self.compact_deferred_prefix(&remove, start);
            if let Some(footprint) = &mut self.transaction_footprint {
                footprint.discard_effects(&remove);
            }
        }
        if let (Some(prefix), Some(start)) = (&mut self.finite_prefix, first_removed) {
            prefix.remove_suffix(finite_domain::BUFFERED, &self.transaction_events, start);
        }
        let mut drop = remove.iter();
        self.transaction_events.retain(|_| !drop.next().unwrap());
        if let (Some(prefix), Some(start)) = (&mut self.finite_prefix, first_removed) {
            let trace = finite_domain::TraceEvents::new(&self.trace);
            for (index, event) in self.transaction_events.iter().enumerate().skip(start) {
                prefix.push(finite_domain::BUFFERED, index, event, &trace, &self.transaction_events, None);
            }
        }
        let mut drop = remove.iter();
        self.transaction_event_guards.retain(|_| !drop.next().unwrap());
        let mut drop = remove.iter();
        self.logical_arms.owners.retain(|_| !drop.next().unwrap());
    }
}
