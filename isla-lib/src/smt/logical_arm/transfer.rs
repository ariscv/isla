//! 一片内的前沿共用事务事件和逻辑臂图。编号只在所属求解器内有效。
use super::*;

pub(crate) struct SliceSuffix<B> {
    arms: Vec<Arm>,
    owners: Vec<EffectOwner>,
    pub(crate) events: Vec<Arc<Event<B>>>,
    guards: Vec<Option<Arc<EventGuard>>>,
}

/// 所有局部节点按原顺序分配。循环压缩后的父边、来源边可以指向后面的节点。
#[derive(Clone, Copy)]
pub(crate) struct ImportedArms {
    start: usize,
    count: usize,
}

impl ImportedArms {
    pub(crate) fn get(self, arm: LogicalArm) -> LogicalArm {
        assert!(arm.id() <= self.count, "前沿必须属于本次导入的片");
        LogicalArm(NonZeroUsize::new(self.start.checked_add(arm.id()).expect("逻辑臂编号溢出")).unwrap())
    }
}

impl<B: BV> SliceSuffix<B> {
    pub(crate) fn closes_dead_arm(&self, guard: &Exp<Sym>) -> bool {
        self.events.split_last().is_some_and(|(last, prefix)| {
            prefix
                .iter()
                .zip(&self.owners)
                .all(|(event, owner)| owner.discarded || matches!(event.as_ref(), Event::Smt(..)))
                && self.guards.last().and_then(Option::as_deref).is_some_and(|saved| saved.expression() == guard)
                && matches!(last.as_ref(), Event::Smt(Def::Assert(Exp::Not(inner)), ..) if inner.as_ref() == guard)
        })
    }

    pub(crate) fn remap_symbols(
        &mut self,
        remap: Option<&SymRemap>,
        error_events: &HashMap<*const Event<B>, Arc<Event<B>>>,
        mapped_guards: &mut HashMap<*const EventGuard, Arc<EventGuard>>,
    ) {
        if remap.is_none() && error_events.is_empty() {
            return;
        }
        for event in &mut self.events {
            if let Some(shared) = error_events.get(&Arc::as_ptr(event)) {
                *event = shared.clone();
            } else if let Some(remap) = remap {
                *event = Arc::new(remap.event(event));
            }
        }
        let Some(remap) = remap else { return };
        for guard in self.guards.iter_mut().flatten() {
            *guard = guard.remap(remap, mapped_guards);
        }
    }
}

impl<B: BV> Solver<'_, B> {
    /// worker 即将撤销自己的根保存点。事件载荷与已经冻结的错误快照继续共享。
    pub(crate) fn export_slice_suffix(&self) -> SliceSuffix<B> {
        assert_eq!(self.savepoints.len(), 1, "只有片内所有子保存点关闭后才能交付");
        let journal = &self.logical_arms;
        assert_eq!(journal.owners.len(), self.transaction_events.len());
        SliceSuffix {
            arms: journal.arms.clone(),
            owners: journal.owners.clone(),
            events: self.transaction_events.clone(),
            guards: self.transaction_event_guards.clone(),
        }
    }

    /// 错误叶沿用工作线程交付的守卫和读取次序，并接入组织者的共同前缀。
    pub(crate) fn freeze_imported_error(
        &mut self,
        owner: LogicalArm,
        events: impl IntoIterator<Item = ArmSuffixEvent<B>>,
        conditions: impl IntoIterator<Item = Exp<Sym>>,
        reads: &mut Vec<Option<usize>>,
    ) -> (Checkpoint<B>, Vec<(usize, Arc<EventGuard>)>) {
        assert!(!self.savepoints.is_empty() && !self.transaction_invalid());
        self.with_logical_arm(owner, |solver| {
            let start = solver.transaction_events.len();
            let depth = solver.transaction_conditions.len();
            for item in events {
                assert_eq!(item.cycle, matches!(item.event.as_ref(), Event::Cycle));
                if let Some(sym) = item.event.defines() {
                    solver.next_var = solver.next_var.max(sym.id.checked_add(1).expect("错误叶符号编号溢出"));
                }
                solver.logical_arms.record_event(&item.event);
                if let Some(n) = item.register_read_occurrence {
                    assert!(matches!(item.event.as_ref(), Event::ReadReg(..)));
                    solver.logical_arms.mark_register_read(n);
                }
                solver.transaction_events.push(item.event);
                solver.transaction_event_guards.push(item.guard);
                if item.cycle {
                    solver.logical_arms.mark_cycle(&solver.transaction_events);
                }
            }
            solver.transaction_conditions.extend(conditions);
            let snapshot = solver.freeze_arm_error_trace(owner, Some(reads));
            solver.invalidate_error_snapshot(start);
            solver.transaction_conditions.truncate(depth);
            solver.logical_arms.owners.truncate(start);
            solver.transaction_events.truncate(start);
            solver.transaction_event_guards.truncate(start);
            snapshot
        })
    }

    /// 共同事件归于片入口；各前沿继续使用原读取序号、周期和已撤销读取的位置。
    pub(crate) fn import_slice_suffix(&mut self, parent: LogicalArm, suffix: SliceSuffix<B>) -> ImportedArms {
        assert!(!self.savepoints.is_empty() && !self.transaction_invalid(), "片导入需要有效的保存点");
        let mapped = ImportedArms { start: self.logical_arms.arms.len(), count: suffix.arms.len() };
        assert!(parent.id() <= mapped.start);
        self.logical_arms.arms.extend(suffix.arms.into_iter().map(|node| Arm {
            parent: Some(node.parent.map_or(parent, |arm| mapped.get(arm))),
            sources: node.sources.into_iter().map(|arm| mapped.get(arm)).collect(),
        }));
        // 片内定义已经求值。沿用检查点重放的原始操作数，后续消费时再化简。
        // 有界重写沿用原有预算和中断行为。
        let replay_mode = self.replay_mode;
        if self.ctx.has_unbounded_rewriting() {
            self.replay_mode = ReplayMode::ArmEntry;
        }
        for ((event, guard), mut owner) in suffix.events.into_iter().zip(suffix.guards).zip(suffix.owners) {
            if let Some(symbol) = event.defines() {
                self.next_var = self.next_var.max(symbol.id.checked_add(1).expect("片内符号编号溢出"));
            }
            self.add_buffered_event(event);
            owner.arm = Some(owner.arm.map_or(parent, |arm| mapped.get(arm)));
            self.cycles += i128::from(owner.cycle);
            let recorded = self.logical_arms.owners.last_mut().unwrap();
            debug_assert_eq!(recorded.flags, owner.flags, "片内事件重放必须保持类别");
            *recorded = owner;
            *self.transaction_event_guards.last_mut().unwrap() = guard;
        }
        self.replay_mode = replay_mode;
        mapped
    }
}
