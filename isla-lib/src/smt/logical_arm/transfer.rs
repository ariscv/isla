//! 一片内的前沿共用事务事件和逻辑臂图。编号只在所属求解器内有效。
use super::*;

pub(crate) struct SliceSuffix<B> {
    arms: Vec<Arm>,
    owners: Vec<EffectOwner>,
    pub(crate) events: Vec<Arc<Event<B>>>,
    guards: Vec<Option<Arc<Exp<Sym>>>>,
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
                && self.guards.last().and_then(Option::as_deref) == Some(guard)
                && matches!(last.as_ref(), Event::Smt(Def::Assert(Exp::Not(inner)), ..) if inner.as_ref() == guard)
        })
    }

    pub(crate) fn remap_symbols(
        &mut self,
        remap: Option<&SymRemap>,
        error_events: &HashMap<*const Event<B>, Arc<Event<B>>>,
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
        let mut previous: Option<(Arc<Exp<Sym>>, Arc<Exp<Sym>>)> = None;
        for guard in self.guards.iter_mut().flatten() {
            if let Some((original, mapped)) = &previous {
                if Arc::ptr_eq(original, guard) {
                    *guard = mapped.clone();
                    continue;
                }
            }
            let mapped = Arc::new(remap.exp(guard));
            previous = Some((std::mem::replace(guard, mapped.clone()), mapped));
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

    /// 错误叶单独重放。这里只借用组织者的逻辑臂投影，以保留共同前缀和读取位置。
    pub(crate) fn freeze_imported_error(
        &mut self,
        owner: LogicalArm,
        events: impl IntoIterator<Item = ArmSuffixEvent<B>>,
        conditions: impl IntoIterator<Item = Exp<Sym>>,
        reads: &mut Vec<Option<usize>>,
    ) -> (Checkpoint<B>, Vec<(usize, Exp<Sym>)>) {
        assert!(!self.savepoints.is_empty() && !self.transaction_invalid());
        self.with_logical_arm(owner, |solver| {
            let start = solver.transaction_events.len();
            let depth = solver.transaction_conditions.len();
            let events: Vec<_> = events.into_iter().collect();
            let projection = events
                .iter()
                .any(|item| item.register_read_occurrence.is_some() && item.guard.is_some())
                .then(|| solver.start_transaction());
            let replay_mode = solver.replay_mode;
            let arm_body_enums = if projection.is_some() {
                // 读取投影要翻译守卫。按迹顺序临时重放定义，错误叶的断言仍只随快照交付。
                if solver.ctx.has_unbounded_rewriting() {
                    solver.replay_mode = ReplayMode::ArmEntry;
                }
                solver.arm_body_enums.replace(Vec::new())
            } else {
                None
            };
            for item in events {
                assert_eq!(item.cycle, matches!(item.event.as_ref(), Event::Cycle));
                if let Some(sym) = item.event.defines() {
                    solver.next_var = solver.next_var.max(sym.id.checked_add(1).expect("错误叶符号编号溢出"));
                }
                if projection.is_some()
                    && matches!(item.event.as_ref(), Event::Smt(def, ..) if !matches!(def, Def::Assert(_)))
                {
                    solver.add_event_internal(&item.event);
                }
                solver.logical_arms.record_event();
                if let Some(n) = item.register_read_occurrence {
                    assert!(matches!(item.event.as_ref(), Event::ReadReg(..)));
                    solver.logical_arms.mark_register_read(n);
                }
                solver.transaction_events.push(item.event);
                solver.transaction_event_guards.push(item.guard.map(Arc::new));
                if item.cycle {
                    solver.logical_arms.mark_cycle(solver.transaction_events.len());
                }
            }
            solver.replay_mode = replay_mode;
            solver.transaction_conditions.extend(conditions);
            let snapshot = solver.freeze_arm_error(owner, Some(reads));
            solver.invalidate_error_snapshot(start);
            solver.transaction_conditions.truncate(depth);
            solver.logical_arms.owners.truncate(start);
            solver.transaction_events.truncate(start);
            solver.transaction_event_guards.truncate(start);
            if let Some(projection) = projection {
                let enums = std::mem::replace(&mut solver.arm_body_enums, arm_body_enums).unwrap();
                solver.declaration_undo.extend(enums.into_iter().map(DeclarationUndo::ReplayEnum));
                solver.rollback_transaction(projection);
            }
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
            *self.logical_arms.owners.last_mut().unwrap() = owner;
            *self.transaction_event_guards.last_mut().unwrap() = guard;
        }
        self.replay_mode = replay_mode;
        mapped
    }
}
