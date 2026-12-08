//! 常量绑定按首次插入顺序存放，符号编号通过分页索引定位槽位。
use super::{ConstBinding, Sym};
use std::mem::size_of;
use std::ops::Index;

const PAGE_BITS: usize = 8;
const PAGE_SIZE: usize = 1 << PAGE_BITS;
const INLINE_PAGES: usize = 8;
const EMPTY_SLOT: u32 = u32::MAX;
type Page = [u32; PAGE_SIZE];

const DIRECTORY_BITS: usize = 6;
const DIRECTORY_SIZE: usize = 1 << DIRECTORY_BITS;
// 页号的 24 位均分到四层目录。稀疏编号只分配到达目标页的目录节点。
type SparsePages = Directory<Directory<Directory<Directory<SparsePage>>>>;

struct SparsePage {
    slots: Page,
    live: u16,
}

impl Default for SparsePage {
    fn default() -> Self {
        Self { slots: [EMPTY_SLOT; PAGE_SIZE], live: 0 }
    }
}

struct Directory<T> {
    entries: [Option<Box<T>>; DIRECTORY_SIZE],
    children: u8,
}

impl<T> Default for Directory<T> {
    fn default() -> Self {
        Self { entries: std::array::from_fn(|_| None), children: 0 }
    }
}

impl<T> Directory<T> {
    fn child_or_create(&mut self, index: usize, heap_bytes: &mut usize) -> &mut T
    where
        T: Default,
    {
        self.entries[index].get_or_insert_with(|| {
            let child = Box::default();
            self.children += 1;
            *heap_bytes += size_of::<T>();
            child
        })
    }

    fn remove_child(&mut self, index: usize, heap_bytes: &mut usize) -> bool {
        drop(self.entries[index].take().expect("回收的目录子项必须存在"));
        *heap_bytes -= size_of::<T>();
        self.children = self.children.checked_sub(1).expect("目录子项计数必须为正");
        self.children == 0
    }

    #[cfg(test)]
    fn allocations(&self, child_allocations: impl Fn(&T) -> (usize, usize)) -> (usize, usize) {
        self.entries.iter().flatten().fold((0, 1), |(pages, directories), child| {
            let (child_pages, child_directories) = child_allocations(child);
            (pages + child_pages, directories + child_directories)
        })
    }
}

#[derive(Default)]
struct DeclPages {
    inline: [Option<Box<Page>>; INLINE_PAGES],
    sparse: Option<Box<SparsePages>>,
    heap_bytes: usize,
}

impl DeclPages {
    fn sparse_path(page: usize) -> [usize; 4] {
        std::array::from_fn(|depth| (page >> ((3 - depth) * DIRECTORY_BITS)) & (DIRECTORY_SIZE - 1))
    }

    fn slot(&self, sym: Sym) -> Option<u32> {
        let id = sym.id as usize;
        let page = id >> PAGE_BITS;
        let entries = if page < INLINE_PAGES {
            self.inline[page].as_deref()?
        } else {
            let [a, b, c, d] = Self::sparse_path(page);
            &self.sparse.as_deref()?.entries[a].as_deref()?.entries[b].as_deref()?.entries[c].as_deref()?.entries[d]
                .as_deref()?
                .slots
        };
        Some(entries[id & (PAGE_SIZE - 1)])
    }

    fn try_insert(&mut self, sym: Sym, index: usize) -> bool {
        let id = sym.id as usize;
        let page = id >> PAGE_BITS;
        let offset = id & (PAGE_SIZE - 1);
        let heap_bytes = &mut self.heap_bytes;
        if page < INLINE_PAGES {
            let entries = self.inline[page].get_or_insert_with(|| {
                let entries = Box::new([EMPTY_SLOT; PAGE_SIZE]);
                *heap_bytes += size_of::<Page>();
                entries
            });
            return Self::try_assign(&mut entries[offset], index);
        }

        let [a, b, c, d] = Self::sparse_path(page);
        let root = self.sparse.get_or_insert_with(|| {
            let root = Box::default();
            *heap_bytes += size_of::<SparsePages>();
            root
        });
        let second = root.child_or_create(a, heap_bytes);
        let third = second.child_or_create(b, heap_bytes);
        let fourth = third.child_or_create(c, heap_bytes);
        let sparse_page = fourth.child_or_create(d, heap_bytes);
        if !Self::try_assign(&mut sparse_page.slots[offset], index) {
            return false;
        }
        sparse_page.live += 1;
        true
    }

    fn try_assign(slot: &mut u32, index: usize) -> bool {
        if *slot != EMPTY_SLOT {
            return false;
        }
        assert!(index < EMPTY_SLOT as usize, "常量绑定槽号耗尽");
        *slot = index as u32;
        true
    }

    fn pop(&mut self, sym: Sym, index: usize) {
        let id = sym.id as usize;
        let page = id >> PAGE_BITS;
        let offset = id & (PAGE_SIZE - 1);
        if page < INLINE_PAGES {
            // 保留直接寻址页，供兄弟臂复用。
            Self::clear_slot(&mut self.inline[page].as_deref_mut().unwrap()[offset], index);
            return;
        }

        let [a, b, c, d] = Self::sparse_path(page);
        let root = self.sparse.as_deref_mut().unwrap();
        let second = root.entries[a].as_deref_mut().unwrap();
        let third = second.entries[b].as_deref_mut().unwrap();
        let fourth = third.entries[c].as_deref_mut().unwrap();
        let sparse_page = fourth.entries[d].as_deref_mut().unwrap();
        Self::clear_slot(&mut sparse_page.slots[offset], index);
        sparse_page.live = sparse_page.live.checked_sub(1).expect("稀疏页绑定计数必须为正");

        let heap_bytes = &mut self.heap_bytes;
        // 子项释放后，仅当父节点变空时才继续向上回收。
        if sparse_page.live == 0
            && fourth.remove_child(d, heap_bytes)
            && third.remove_child(c, heap_bytes)
            && second.remove_child(b, heap_bytes)
            && root.remove_child(a, heap_bytes)
        {
            self.sparse = None;
            *heap_bytes -= size_of::<SparsePages>();
        }
    }

    fn clear_slot(slot: &mut u32, index: usize) {
        assert_eq!(*slot as usize, index, "常量绑定槽号必须指向末尾");
        *slot = EMPTY_SLOT;
    }
}

#[derive(Default)]
pub(super) struct DeclTable<'ctx> {
    slots: Vec<(Sym, ConstBinding<'ctx>)>,
    pages: DeclPages,
}

impl<'ctx> DeclTable<'ctx> {
    #[cfg(test)]
    pub(super) fn page_allocations(&self) -> (usize, usize, usize) {
        let inline = self.pages.inline.iter().flatten().count();
        let (sparse, directories) = self.pages.sparse.as_deref().map_or((0, 0), |root| {
            root.allocations(|second| {
                second.allocations(|third| third.allocations(|fourth| fourth.allocations(|_| (1, 0))))
            })
        });
        assert_eq!(
            self.heap_bytes(),
            self.slots.capacity() * size_of::<(Sym, ConstBinding<'ctx>)>()
                + inline * size_of::<Page>()
                + sparse * size_of::<SparsePage>()
                + directories * size_of::<SparsePages>()
        );
        (inline, sparse, directories)
    }

    fn slot_index(&self, sym: Sym) -> Option<usize> {
        let slot = self.pages.slot(sym)?;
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
        if !self.pages.try_insert(sym, self.slots.len()) {
            return Err(binding);
        }
        self.slots.push((sym, binding));
        Ok(())
    }

    pub(super) fn pop(&mut self, sym: Sym) {
        let (last, _) = self.slots.last().expect("撤销的常量绑定必须存在");
        assert_eq!(*last, sym, "常量绑定必须按首次插入的逆序撤销");
        let last_index = self.slots.len() - 1;
        self.pages.pop(sym, last_index);
        self.slots.truncate(last_index);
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
        self.slots.capacity() * size_of::<(Sym, ConstBinding<'ctx>)>() + self.pages.heap_bytes
    }
}

impl<'ctx> Index<&Sym> for DeclTable<'ctx> {
    type Output = ConstBinding<'ctx>;

    fn index(&self, sym: &Sym) -> &Self::Output {
        self.get(sym).expect("常量绑定必须存在")
    }
}
