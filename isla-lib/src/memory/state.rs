//! 区域事务共用的符号内存状态遍历。
use super::{Memory, Region};
use crate::bitvector::BV;
use crate::executor::stats::region_cost as cost;
use crate::smt::Sym;
use std::sync::Arc;

impl<B: BV> Memory<B> {
    #[cfg(test)]
    pub(crate) fn ram_version(&self) -> Option<Sym> {
        self.client_info.as_ref().and_then(|client| client.symbolic_state().get(super::sequential::BYTES).copied())
    }

    #[cfg(test)]
    pub(crate) fn set_ram_version(&mut self, version: Sym) {
        self.client_info.as_mut().unwrap().symbolic_state_mut()[super::sequential::BYTES] = version;
    }

    fn symbolic_state(&self) -> impl Iterator<Item = Sym> + '_ {
        self.client_info
            .iter()
            .map(|client| client.symbolic_state())
            .chain(self.regions.iter().filter_map(|region| match region {
                Region::Custom(_, device) => Some(device.symbolic_state()),
                _ => None,
            }))
            .flatten()
            .copied()
    }

    pub(crate) fn map_symbolic_state(memory: &mut Arc<Self>, mut map: impl FnMut(Sym) -> Sym) {
        let changes: Vec<_> = memory
            .symbolic_state()
            .enumerate()
            .filter_map(|(index, symbol)| {
                let new = map(symbol);
                (new != symbol).then_some((index, new))
            })
            .collect();
        if changes.is_empty() {
            return;
        }
        let memory = cost::make_mut(memory);
        let mut slots = memory
            .client_info
            .iter_mut()
            .map(|client| client.symbolic_state_mut())
            .chain(memory.regions.iter_mut().filter_map(|region| match region {
                Region::Custom(_, device) => Some(device.symbolic_state_mut()),
                _ => None,
            }))
            .flatten();
        let mut next = 0;
        for (index, symbol) in changes {
            *slots.nth(index - next).expect("内存后端的符号状态槽位必须固定") = symbol;
            next = index + 1;
        }
    }

    pub(crate) fn join_symbolic_state(
        memory: &mut Arc<Self>,
        left: &Arc<Self>,
        right: &Arc<Self>,
        mut join: impl FnMut(Sym, Sym) -> Sym,
    ) {
        if Arc::ptr_eq(left, right) {
            *memory = Arc::clone(left);
            return;
        }
        let mut left = left.symbolic_state();
        let mut right = right.symbolic_state();
        Self::map_symbolic_state(memory, |_| {
            let a = left.next().expect("左臂的符号内存状态必须与入口对应");
            let b = right.next().expect("右臂的符号内存状态必须与入口对应");
            if a == b {
                a
            } else {
                join(a, b)
            }
        });
        assert!(left.next().is_none() && right.next().is_none(), "臂的符号内存状态必须与入口对应");
    }
}
