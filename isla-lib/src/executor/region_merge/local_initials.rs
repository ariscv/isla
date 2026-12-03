//! 按调用作用域和函数保存局部槽位的入口值。快照和同源臂共享各作用域的值表。
use super::*;

type Slots<B> = HashMap<Name, Val<B>>;

#[derive(Clone, Debug)]
pub(in crate::executor) struct LocalInitials<B>(Arc<HashMap<(usize, Name), Arc<Slots<B>>>>);

impl<B> Default for LocalInitials<B> {
    fn default() -> Self {
        Self(Arc::default())
    }
}

impl<B: BV> LocalInitials<B> {
    pub(in crate::executor) fn scope(&self, scope: usize, function: Name) -> Option<&Slots<B>> {
        self.0.get(&(scope, function)).map(Arc::as_ref)
    }

    pub(in crate::executor) fn record(&mut self, scope: usize, function: Name, slot: Name, value: &Val<B>) {
        if self.scope(scope, function).is_some_and(|slots| slots.contains_key(&slot)) {
            return;
        }
        let slots = Arc::make_mut(&mut self.0).entry((scope, function)).or_default();
        Arc::make_mut(slots).insert(slot, value.clone());
    }

    pub(in crate::executor) fn forget(&mut self, scope: usize, function: Name, slot: Name) {
        let Some(slots) = self.scope(scope, function) else { return };
        if !slots.contains_key(&slot) {
            return;
        }
        if slots.len() == 1 {
            Arc::make_mut(&mut self.0).remove(&(scope, function));
        } else {
            let slots = Arc::make_mut(&mut self.0).get_mut(&(scope, function)).unwrap();
            Arc::make_mut(slots).remove(&slot);
        }
    }

    /// 保留两臂的所有入口值。同键沿用右臂，未变化的整张表直接共享。
    pub(in crate::executor) fn merge(&self, right: &Self) -> Self {
        if Arc::ptr_eq(&self.0, &right.0) || right.0.is_empty() {
            return self.clone();
        }
        let mut merged = right.clone();
        for (key, left_slots) in self.0.iter() {
            let Some(right_slots) = right.0.get(key) else {
                Arc::make_mut(&mut merged.0).insert(*key, left_slots.clone());
                continue;
            };
            if !Arc::ptr_eq(left_slots, right_slots) {
                for (name, value) in left_slots.iter() {
                    if !right_slots.contains_key(name) {
                        let slots = Arc::make_mut(&mut merged.0).get_mut(key).unwrap();
                        Arc::make_mut(slots).insert(*name, value.clone());
                    }
                }
            }
        }
        merged
    }

    pub(super) fn remap_symbols(&self, remap: &crate::smt::SymRemap) -> Self {
        Self(Arc::new(
            self.0
                .iter()
                .map(|(key, slots)| {
                    (*key, Arc::new(slots.iter().map(|(name, value)| (*name, value.remap_symbols(remap))).collect()))
                })
                .collect(),
        ))
    }
}
