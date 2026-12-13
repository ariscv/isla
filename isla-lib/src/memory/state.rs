//! 区域事务共用的符号内存状态遍历。
use super::{Memory, Region};
use crate::bitvector::BV;
use crate::executor::stats::region_cost as cost;
use crate::primop_util::merge_terms::MergeTerms;
use crate::smt::{
    smtlib::{Exp, Ty},
    Sym,
};
use crate::source_loc::SourceLoc;
use std::collections::HashSet;
use std::sync::Arc;

/// 内存后端的固定槽位。名称与 SMT 类型在后端生命周期内固定，符号随路径推进。
#[derive(Clone, Debug)]
pub struct SymbolicMemorySlot {
    name: &'static str,
    ty: Ty,
    pub symbol: Sym,
}

impl SymbolicMemorySlot {
    pub fn new(name: &'static str, ty: Ty, symbol: Sym) -> Self {
        Self { name, ty, symbol }
    }
}

// 每次注册独占一份布局。快照克隆共享注册身份，独立安装的后端拥有各自的身份。
type BackendLayout = Arc<[(&'static str, Ty)]>;

#[derive(Clone, Debug, Default)]
pub(super) struct SymbolicMemoryLayout {
    client: Option<BackendLayout>,
    custom: Vec<(usize, BackendLayout)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Backend {
    Client,
    Custom(usize),
}

impl SymbolicMemoryLayout {
    fn register(slots: &[SymbolicMemorySlot]) -> BackendLayout {
        let mut names = HashSet::new();
        slots
            .iter()
            .map(|slot| {
                assert!(names.insert(slot.name), "同一内存后端的槽位名称必须唯一：{}", slot.name);
                (slot.name, slot.ty.clone())
            })
            .collect()
    }

    pub(super) fn register_client(&mut self, slots: &[SymbolicMemorySlot]) {
        self.client = Some(Self::register(slots));
    }

    pub(super) fn register_custom(&mut self, index: usize, slots: &[SymbolicMemorySlot]) {
        self.custom.push((index, Self::register(slots)));
    }

    fn backends(&self) -> impl Iterator<Item = (Backend, &BackendLayout)> {
        self.client
            .iter()
            .map(|layout| (Backend::Client, layout))
            .chain(self.custom.iter().map(|(index, layout)| (Backend::Custom(*index), layout)))
    }
}

fn assert_slots(layout: &BackendLayout, slots: &[SymbolicMemorySlot]) {
    assert_eq!(slots.len(), layout.len(), "内存后端的符号槽位数量发生变化");
    for ((name, ty), slot) in layout.iter().zip(slots) {
        assert_eq!((*name, ty), (slot.name, &slot.ty), "内存后端的符号槽位身份、顺序或声明类型发生变化");
    }
}

impl<B: BV> Memory<B> {
    #[cfg(test)]
    pub(crate) fn ram_version(&self) -> Option<Sym> {
        self.client_info
            .as_ref()
            .and_then(|client| client.symbolic_state().get(super::sequential::WORDS))
            .map(|slot| slot.symbol)
    }

    #[cfg(test)]
    pub(crate) fn set_ram_version(&mut self, version: Sym) {
        self.client_info.as_mut().unwrap().symbolic_state_mut()[super::sequential::WORDS].symbol = version;
    }

    fn slots(&self, backend: Backend) -> &[SymbolicMemorySlot] {
        match backend {
            Backend::Client => self.client_info.as_ref().expect("已注册的内存回调必须存在").symbolic_state(),
            Backend::Custom(index) => {
                let Region::Custom(_, device) = &self.regions[index] else {
                    panic!("已注册的自定义内存后端必须存在")
                };
                device.symbolic_state()
            }
        }
    }

    pub(crate) fn any_symbolic_state(&self, mut predicate: impl FnMut(&SymbolicMemorySlot) -> bool) -> bool {
        self.symbolic_layout.backends().any(|(backend, _)| self.slots(backend).iter().any(&mut predicate))
    }

    pub(crate) fn assert_symbolic_layout_matches(&self, arm: &Self) {
        let mut arm_backends = arm.symbolic_layout.backends();
        for (backend, layout) in self.symbolic_layout.backends() {
            let (arm_backend, arm_layout) = arm_backends.next().expect("区域臂缺少入口的内存后端");
            assert!(backend == arm_backend && Arc::ptr_eq(layout, arm_layout), "区域臂的内存后端身份或顺序与入口不符");
            assert_slots(layout, arm.slots(backend));
        }
        assert!(arm_backends.next().is_none(), "区域臂新增了内存后端");
    }

    pub(crate) fn validate_symbolic_state(&self, terms: &dyn MergeTerms<B>) {
        for (backend, layout) in self.symbolic_layout.backends() {
            let slots = self.slots(backend);
            assert_slots(layout, slots);
            for slot in slots {
                let actual = terms.sort(slot.symbol).expect("内存槽位必须引用具有 SMT 类型的符号");
                assert_eq!(actual, slot.ty, "内存槽位 {} 的 SMT 类型与注册类型不符", slot.name);
            }
        }
    }

    pub(crate) fn map_symbolic_state(memory: &mut Arc<Self>, mut map: impl FnMut(&SymbolicMemorySlot) -> Sym) {
        Self::update_symbolic_state(memory, |_, _, slot| map(slot));
    }

    fn update_symbolic_state(memory: &mut Arc<Self>, mut map: impl FnMut(Backend, usize, &SymbolicMemorySlot) -> Sym) {
        for (backend, layout) in memory.symbolic_layout.backends() {
            assert_slots(layout, memory.slots(backend));
        }
        let mut changes = Vec::new();
        for (backend, layout) in memory.symbolic_layout.backends() {
            let updated: Vec<_> = memory
                .slots(backend)
                .iter()
                .enumerate()
                .filter_map(|(index, slot)| {
                    let symbol = map(backend, index, slot);
                    (slot.symbol != symbol).then_some((index, symbol))
                })
                .collect();
            if !updated.is_empty() {
                changes.push((backend, Arc::clone(layout), updated));
            }
        }
        if changes.is_empty() {
            return;
        }
        let memory = cost::make_mut(memory);
        for (backend, layout, updated) in changes {
            let slots = match backend {
                Backend::Client => memory.client_info.as_mut().expect("已注册的内存回调必须存在").symbolic_state_mut(),
                Backend::Custom(index) => {
                    let Region::Custom(_, device) = &mut memory.regions[index] else {
                        panic!("已注册的自定义内存后端必须存在")
                    };
                    device.symbolic_state_mut()
                }
            };
            assert_slots(&layout, slots);
            for (index, symbol) in updated {
                slots[index].symbol = symbol;
            }
        }
    }

    pub(crate) fn join_symbolic_state(
        memory: &mut Arc<Self>,
        left: &Arc<Self>,
        right: &Arc<Self>,
        solver: &mut dyn MergeTerms<B>,
        condition: Sym,
        info: SourceLoc,
    ) {
        memory.assert_symbolic_layout_matches(left);
        memory.assert_symbolic_layout_matches(right);
        memory.validate_symbolic_state(solver);
        left.validate_symbolic_state(solver);
        if Arc::ptr_eq(left, right) {
            *memory = Arc::clone(left);
            return;
        }
        right.validate_symbolic_state(solver);
        Self::update_symbolic_state(memory, |backend, index, _| {
            let a = left.slots(backend)[index].symbol;
            let b = right.slots(backend)[index].symbol;
            if a == b {
                a
            } else {
                solver.define_join(
                    Exp::Ite(Box::new(Exp::Var(condition)), Box::new(Exp::Var(a)), Box::new(Exp::Var(b))),
                    false,
                    info,
                )
            }
        });
    }
}
