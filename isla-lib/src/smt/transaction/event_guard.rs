//! 缓冲事件以共享节点保留各层守卫，在需要 SMT 表达式的边界展开。
use crate::executor::stats::memory_stats::exp_heap_bytes;
use crate::executor::stats::region_cost::{Category, Scope};
use crate::smt::{smtlib::Exp, Sym, SymRemap};
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::mem::size_of;
use std::sync::Arc;

pub(in crate::smt) enum EventGuard {
    Expression(Exp<Sym>),
    // 左侧是本次提交的表达式节点，右侧是事件原有的守卫。
    // 析构时取走右侧引用，沿独占的链迭代释放。
    And(Arc<Self>, Option<Arc<Self>>),
}

impl Drop for EventGuard {
    fn drop(&mut self) {
        let Self::And(_, inner) = self else { return };
        let mut next = inner.take();
        while let Some(inner) = next {
            let Some(mut guard) = Arc::into_inner(inner) else { break };
            let Self::And(_, inner) = &mut guard else { break };
            next = inner.take();
        }
    }
}

impl EventGuard {
    pub(in crate::smt) fn new(exp: Exp<Sym>) -> Arc<Self> {
        Arc::new(Self::Expression(exp))
    }

    pub(super) fn and(outer: Arc<Self>, inner: Arc<Self>) -> Arc<Self> {
        Arc::new(Self::And(outer, Some(inner)))
    }

    pub(super) fn layer(&self) -> &Exp<Sym> {
        let Self::Expression(exp) = self else { unreachable!("事务守卫层必须是单个表达式节点") };
        exp
    }

    pub(super) fn layers(&self) -> impl Iterator<Item = &Exp<Sym>> {
        let mut current = Some(self);
        std::iter::from_fn(move || match current.take()? {
            Self::Expression(exp) => Some(exp),
            Self::And(outer, inner) => {
                current = Some(inner.as_deref().unwrap());
                Some(outer.layer())
            }
        })
    }

    pub(in crate::smt) fn expression(&self) -> Cow<'_, Exp<Sym>> {
        if let Self::Expression(exp) = self {
            return Cow::Borrowed(exp);
        }
        let layers = self.layers().collect::<Vec<_>>();
        let (last, outer) = layers.split_last().unwrap();
        Cow::Owned(
            outer.iter().rev().fold((*last).clone(), |inner, exp| Exp::And(Box::new((*exp).clone()), Box::new(inner))),
        )
    }

    pub(super) fn collect_variables(&self, variables: &mut HashSet<Sym, ahash::RandomState>) {
        let scope = Scope::enter(Category::Traverse);
        let _ = &scope;
        for exp in self.layers() {
            exp.collect_variables_in_scope(variables);
        }
    }

    pub(in crate::smt) fn remap(&self, remap: &SymRemap, mapped: &mut HashMap<*const Self, Arc<Self>>) -> Arc<Self> {
        let mut pending = Vec::new();
        let mut current = self;
        let mut result = loop {
            if let Some(guard) = mapped.get(&(current as *const Self)) {
                break guard.clone();
            }
            match current {
                Self::Expression(exp) => {
                    let guard = Self::new(remap.exp(exp));
                    mapped.insert(current, guard.clone());
                    break guard;
                }
                Self::And(outer, inner) => {
                    pending.push((current, outer));
                    current = inner.as_deref().unwrap();
                }
            }
        };
        for (original, outer) in pending.into_iter().rev() {
            let outer = outer.remap(remap, mapped);
            result = Self::and(outer, result);
            mapped.insert(original, result.clone());
        }
        result
    }

    pub(super) fn heap_bytes(&self, seen: &mut HashSet<*const Self>) -> usize {
        let mut bytes = 0;
        let mut current = self;
        while seen.insert(current) {
            bytes += 2 * size_of::<usize>() + size_of::<Self>();
            match current {
                Self::Expression(exp) => return bytes + exp_heap_bytes(exp),
                Self::And(outer, inner) => {
                    bytes += outer.heap_bytes(seen);
                    current = inner.as_deref().unwrap();
                }
            }
        }
        bytes
    }
}
