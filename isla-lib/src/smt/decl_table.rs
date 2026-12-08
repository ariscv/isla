//! 常量绑定按首次插入顺序存放，符号编号通过分页索引定位槽位。
use super::{ConstBinding, Sym};
use std::cell::Cell;
use std::mem::{size_of, size_of_val};
use std::ops::Index;

const PAGE_BITS: usize = 8;
const PAGE_SIZE: usize = 1 << PAGE_BITS;
const INLINE_PAGES: usize = 8;
const EMPTY_SLOT: u32 = u32::MAX;
type Page = [Cell<u32>; PAGE_SIZE];

const DIRECTORY_BITS: usize = 6;
const DIRECTORY_SIZE: usize = 1 << DIRECTORY_BITS;
// 页号的 24 位均分到四层目录。稀疏编号只分配到达目标页的目录节点。
type SparsePages = Directory<Directory<Directory<Directory<Page>>>>;

struct Directory<T>([Option<Box<T>>; DIRECTORY_SIZE]);

impl<T> Default for Directory<T> {
    fn default() -> Self {
        Self(std::array::from_fn(|_| None))
    }
}

impl<T> Directory<T> {
    fn heap_bytes(&self, child_bytes: impl Fn(&T) -> usize) -> usize {
        size_of::<Self>() + self.0.iter().flatten().map(|child| child_bytes(child)).sum::<usize>()
    }
}

#[derive(Default)]
struct DeclPages {
    inline: [Option<Box<Page>>; INLINE_PAGES],
    sparse: Option<Box<SparsePages>>,
}

impl DeclPages {
    fn sparse_path(page: usize) -> [usize; 4] {
        std::array::from_fn(|depth| (page >> ((3 - depth) * DIRECTORY_BITS)) & (DIRECTORY_SIZE - 1))
    }

    fn slot(&self, sym: Sym) -> Option<&Cell<u32>> {
        let id = sym.id as usize;
        let page = id >> PAGE_BITS;
        let entries = if page < INLINE_PAGES {
            self.inline[page].as_deref()?
        } else {
            let [a, b, c, d] = Self::sparse_path(page);
            self.sparse.as_deref()?.0[a].as_deref()?.0[b].as_deref()?.0[c].as_deref()?.0[d].as_deref()?
        };
        Some(&entries[id & (PAGE_SIZE - 1)])
    }

    fn slot_or_create(&mut self, sym: Sym) -> &Cell<u32> {
        let id = sym.id as usize;
        let page = id >> PAGE_BITS;
        let entries = if page < INLINE_PAGES {
            &mut self.inline[page]
        } else {
            let [a, b, c, d] = Self::sparse_path(page);
            let root = self.sparse.get_or_insert_with(Box::default);
            let second = root.0[a].get_or_insert_with(Box::default);
            let third = second.0[b].get_or_insert_with(Box::default);
            let fourth = third.0[c].get_or_insert_with(Box::default);
            &mut fourth.0[d]
        };
        &entries.get_or_insert_with(|| Box::new(std::array::from_fn(|_| Cell::new(EMPTY_SLOT))))[id & (PAGE_SIZE - 1)]
    }

    fn heap_bytes(&self) -> usize {
        self.inline.iter().flatten().count() * size_of::<Page>()
            + self.sparse.as_deref().map_or(0, |root| {
                root.heap_bytes(|second| {
                    second.heap_bytes(|third| third.heap_bytes(|fourth| fourth.heap_bytes(size_of_val)))
                })
            })
    }
}

#[derive(Default)]
pub(super) struct DeclTable<'ctx> {
    slots: Vec<(Sym, ConstBinding<'ctx>)>,
    pages: DeclPages,
}

impl<'ctx> DeclTable<'ctx> {
    fn slot_index(&self, sym: Sym) -> Option<usize> {
        let slot = self.pages.slot(sym)?.get();
        (slot != EMPTY_SLOT).then_some(slot as usize)
    }

    pub(super) fn get(&self, sym: &Sym) -> Option<&ConstBinding<'ctx>> {
        Some(&self.slots[self.slot_index(*sym)?].1)
    }

    pub(super) fn get_mut(&mut self, sym: &Sym) -> Option<&mut ConstBinding<'ctx>> {
        let index = self.slot_index(*sym)?;
        Some(&mut self.slots[index].1)
    }

    pub(super) fn contains_key(&self, sym: &Sym) -> bool {
        self.slot_index(*sym).is_some()
    }

    pub(super) fn try_insert(&mut self, sym: Sym, binding: ConstBinding<'ctx>) -> Result<(), ConstBinding<'ctx>> {
        let slot = self.pages.slot_or_create(sym);
        if slot.get() != EMPTY_SLOT {
            return Err(binding);
        }
        let index = self.slots.len();
        assert!(index < EMPTY_SLOT as usize, "常量绑定槽号耗尽");
        self.slots.push((sym, binding));
        slot.set(index as u32);
        Ok(())
    }

    pub(super) fn pop(&mut self, sym: Sym) {
        let (last, _) = self.slots.last().expect("撤销的常量绑定必须存在");
        assert_eq!(*last, sym, "常量绑定必须按首次插入的逆序撤销");
        let slot = self.pages.slot(sym).unwrap();
        assert_eq!(slot.get() as usize, self.slots.len() - 1, "常量绑定槽号必须指向末尾");
        // 保留已分配的页，切换兄弟臂时可重新使用同一编号。
        slot.set(EMPTY_SLOT);
        self.slots.pop().unwrap();
    }

    pub(super) fn len(&self) -> usize {
        self.slots.len()
    }

    pub(super) fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &(Sym, ConstBinding<'ctx>)> {
        self.slots.iter()
    }

    pub(super) fn heap_bytes(&self) -> usize {
        self.slots.capacity() * size_of::<(Sym, ConstBinding<'ctx>)>() + self.pages.heap_bytes()
    }
}

impl<'ctx> Index<&Sym> for DeclTable<'ctx> {
    type Output = ConstBinding<'ctx>;

    fn index(&self, sym: &Sym) -> &Self::Output {
        self.get(sym).expect("常量绑定必须存在")
    }
}
