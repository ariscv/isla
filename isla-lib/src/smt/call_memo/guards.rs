use ahash::{AHashMap, AHashSet};

use crate::bitvector::b64::B64;
use crate::smt::smtlib::tree::{child_type, expression_variants};
use crate::smt::smtlib::{Exp, FPBinary, FPConstant, FPRoundingBinary, FPRoundingMode, FPRoundingUnary, FPUnary};
use crate::smt::{EnumMember, Sym};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct GuardId(u32);

// 与 SMTLIB 表达式共用变体清单，标量参与精确相等比较，子项按原序存储。
macro_rules! guard_keys {
    (@ignore $field:ident) => { _ };
    ([] $($tag:literal $variant:ident ($($field:ident: $ty:ty),*) [$($child:ident),*] $(($list:ident))?;)*) => {
        #[derive(PartialEq, Eq, Hash)]
        enum GuardKey {
            $($variant($($ty,)* $(child_type!($child, GuardId),)* $(child_type!($list, Vec<GuardId>),)?),)*
        }

        impl GuardKey {
            fn new(exp: &Exp<Sym>, mut children: std::vec::Drain<'_, GuardId>) -> Self {
                match exp {
                    $(Exp::$variant($($field,)* $(guard_keys!(@ignore $child),)* $(guard_keys!(@ignore $list),)?) => Self::$variant(
                        $($field.clone(),)*
                        $(child_type!(@value $child, children.next().unwrap()),)*
                        $(child_type!(@value $list, children.by_ref().collect()),)?
                    ),)*
                }
            }
        }
    };
}
expression_variants!(guard_keys [], Sym, Sym, EnumMember);

struct GuardNode {
    and_children: Option<(GuardId, GuardId)>,
    root_exp: Option<Exp<Sym>>,
}

#[derive(Default)]
pub(super) struct GuardInterner {
    ids: AHashMap<GuardKey, GuardId>,
    nodes: Vec<GuardNode>,
    #[cfg(test)]
    pub(super) visits: usize,
}

impl GuardInterner {
    pub(super) fn intern_root(&mut self, exp: &Exp<Sym>) -> GuardId {
        let root = exp
            .try_fold(|node, children| {
                #[cfg(test)]
                {
                    self.visits += 1;
                }
                let key = GuardKey::new(node, children);
                let and_children = match key {
                    GuardKey::And(left, right) => Some((left, right)),
                    _ => None,
                };
                let id = *self.ids.entry(key).or_insert_with(|| {
                    let id = GuardId(self.nodes.len().try_into().expect("守卫 ID 溢出"));
                    self.nodes.push(GuardNode { and_children, root_exp: None });
                    id
                });
                Ok::<_, std::convert::Infallible>(id)
            })
            .unwrap();
        self.nodes[root.0 as usize].root_exp.get_or_insert_with(|| exp.clone());
        root
    }

    pub(super) fn root_exp(&self, guard: GuardId) -> &Exp<Sym> {
        self.nodes[guard.0 as usize].root_exp.as_ref().expect("守卫链只能引用已压入的顶层守卫")
    }

    pub(super) fn for_each_covered(&self, root: GuardId, mut visit: impl FnMut(GuardId)) {
        visit(root);
        let Some((left, right)) = self.nodes[root.0 as usize].and_children else { return };
        let mut pending = vec![right, left];
        let mut seen = AHashSet::new();
        while let Some(guard) = pending.pop() {
            if seen.insert(guard) {
                visit(guard);
                if let Some((left, right)) = self.nodes[guard.0 as usize].and_children {
                    pending.extend([right, left]);
                }
            }
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct GuardChainId(u32);

impl GuardChainId {
    pub(super) const EMPTY: Self = Self(0);
}

pub(super) struct GuardChainNode {
    pub(super) parent: GuardChainId,
    pub(super) guard: GuardId,
    depth: u32,
}

#[derive(Default)]
pub(super) struct GuardChains {
    ids: AHashMap<(GuardChainId, GuardId), GuardChainId>,
    nodes: Vec<GuardChainNode>,
}

impl GuardChains {
    pub(super) fn intern(&mut self, parent: GuardChainId, guard: GuardId) -> GuardChainId {
        let depth = self.depth(parent).checked_add(1).expect("守卫链深度溢出");
        *self.ids.entry((parent, guard)).or_insert_with(|| {
            let id = u32::try_from(self.nodes.len() + 1).expect("守卫链 ID 溢出");
            self.nodes.push(GuardChainNode { parent, guard, depth });
            GuardChainId(id)
        })
    }

    pub(super) fn node(&self, id: GuardChainId) -> &GuardChainNode {
        &self.nodes[(id.0.checked_sub(1).expect("空守卫链没有链节点")) as usize]
    }

    pub(super) fn depth(&self, id: GuardChainId) -> u32 {
        if id == GuardChainId::EMPTY {
            0
        } else {
            self.node(id).depth
        }
    }

    /// 后缀以从内到外的顺序返回，调用方可直接构造合取表达式。
    pub(super) fn strip_prefix(&self, mut chain: GuardChainId, prefix: GuardChainId) -> Option<Vec<GuardId>> {
        let len = self.depth(chain).checked_sub(self.depth(prefix))?;
        let mut suffix = Vec::with_capacity(len as usize);
        for _ in 0..len {
            let node = self.node(chain);
            suffix.push(node.guard);
            chain = node.parent;
        }
        (chain == prefix).then_some(suffix)
    }

    pub(super) fn path(&self, chain: GuardChainId) -> Vec<GuardId> {
        let mut path = self.strip_prefix(chain, GuardChainId::EMPTY).expect("所有守卫链均以空链为根");
        path.reverse();
        path
    }
}
