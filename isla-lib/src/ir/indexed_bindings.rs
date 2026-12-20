//! 写时复制的绑定表只索引值中出现的符号。选择器及其方向由当前求解器判定。
use super::{Name, Sym, UVal, Val, BV};
use std::collections::{HashMap, HashSet};
use std::ops::{Deref, DerefMut};
use std::sync::OnceLock;

type Table<V> = HashMap<Name, V, ahash::RandomState>;

pub(crate) struct IndexedBindings<V> {
    table: Table<V>,
    symbols: OnceLock<BindingSymbols>,
}

pub(crate) struct BindingSymbols {
    // 独立符号只选取汇合值，复合值还要选取嵌套的守卫。
    pub(crate) direct: Box<[Sym]>,
    pub(crate) nested: Box<[Sym]>,
}

impl<V> From<Table<V>> for IndexedBindings<V> {
    fn from(table: Table<V>) -> Self {
        Self { table, symbols: OnceLock::new() }
    }
}

impl<V: Clone> Clone for IndexedBindings<V> {
    fn clone(&self) -> Self {
        Self::from(self.table.clone())
    }
}

impl<V> Deref for IndexedBindings<V> {
    type Target = Table<V>;

    fn deref(&self) -> &Self::Target {
        &self.table
    }
}

impl<V> DerefMut for IndexedBindings<V> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.symbols.take();
        &mut self.table
    }
}

impl<V> IndexedBindings<V> {
    pub(crate) fn into_table(self) -> Table<V> {
        self.table
    }

    pub(crate) fn index_bytes(&self) -> usize {
        self.symbols.get().map_or(0, |s| (s.direct.len() + s.nested.len()) * std::mem::size_of::<Sym>())
    }

    pub(crate) fn index_values<'a, B: BV + 'a>(
        &'a self,
        values: impl Iterator<Item = &'a Val<B>>,
    ) -> &'a BindingSymbols {
        self.symbols.get_or_init(|| {
            let mut direct = HashSet::<_, ahash::RandomState>::default();
            let mut nested = HashSet::default();
            for value in values {
                if let Val::Symbolic(symbol) = value {
                    direct.insert(*symbol);
                } else {
                    value.collect_symbolic_variables(&mut nested);
                }
            }
            BindingSymbols {
                direct: direct.difference(&nested).copied().collect(),
                nested: nested.into_iter().collect(),
            }
        })
    }
}

impl<B: BV> IndexedBindings<UVal<'_, B>> {
    pub(crate) fn symbols(&self) -> &BindingSymbols {
        self.index_values(self.values().filter_map(|slot| match slot {
            UVal::Init(value) => Some(value),
            UVal::Uninit(_) => None,
        }))
    }
}
