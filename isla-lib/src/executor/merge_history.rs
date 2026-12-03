//! 合并历史的不可变分段；执行帧克隆不复制历史，连续视图只在消费边界建立。
use super::RegionMergeRecord;
use std::ops::Deref;
#[cfg(test)]
use std::ops::DerefMut;
use std::sync::{Arc, OnceLock};

#[derive(Debug)]
pub struct MergeHistory<B>(Arc<Segment<B>>);
#[derive(Debug)]
struct Segment<B> {
    len: usize,
    // 从此位置到末尾只有最后一条记录无父记录。仅在汇合收尾或投影后登记。
    closed_from: Option<usize>,
    // 即使是 Range，也必须保证其保活的源分段没有载荷。
    payload_free: bool,
    items: Option<Items<B>>,
    flat: OnceLock<Vec<RegionMergeRecord<B>>>,
}
#[derive(Debug)]
enum Items<B> {
    Leaf(Vec<RegionMergeRecord<B>>),
    Concat(MergeHistory<B>, MergeHistory<B>),
    Range(MergeHistory<B>, usize),
}

fn has_payload<B>(record: &RegionMergeRecord<B>) -> bool {
    !record.value_symbols.is_empty()
        || !record.input_symbols.is_empty()
        || !record.single_arm_reads.is_empty()
        || !record.memory_reads.is_empty()
}
// 长时间执行可产生很长的前缀链，最后一个引用释放时用迭代销毁。
impl<B> Drop for Segment<B> {
    fn drop(&mut self) {
        let mut pending = vec![self.items.take()];
        while let Some(items) = pending.pop() {
            let children = match items {
                Some(Items::Concat(a, b)) => vec![a, b],
                Some(Items::Range(a, _)) => vec![a],
                _ => continue,
            };
            for child in children {
                if let Some(mut segment) = Arc::into_inner(child.0) {
                    pending.push(segment.items.take());
                }
            }
        }
    }
}
impl<B> Clone for MergeHistory<B> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}
impl<B> From<Vec<RegionMergeRecord<B>>> for MergeHistory<B> {
    fn from(items: Vec<RegionMergeRecord<B>>) -> Self {
        Self(Arc::new(Segment {
            len: items.len(),
            closed_from: None,
            payload_free: !items.iter().any(has_payload),
            items: Some(Items::Leaf(items)),
            flat: OnceLock::new(),
        }))
    }
}
impl<B> Default for MergeHistory<B> {
    fn default() -> Self {
        Vec::new().into()
    }
}
impl<B> MergeHistory<B> {
    /// 未追踪的寄存器读取只在足迹公开时展开。同一份读取在多条记录中共用定义。
    pub(super) fn materialize_reads(&mut self, start: usize, solver: &mut crate::smt::Solver<B>)
    where
        B: crate::bitvector::BV,
    {
        let mut expanded = Vec::new();
        self.edit_occurrences(start, |record| {
            if !record.single_arm_reads.iter().any(|read| read.value.contains_overlay_vector()) {
                return None;
            }
            let mut record = record.clone();
            for read in Arc::make_mut(&mut record.single_arm_reads) {
                if read.value.contains_overlay_vector() {
                    if let Some((_, plain)) = expanded.iter().find(|(value, _)| value == &read.value) {
                        read.value = crate::ir::Val::clone(plain);
                    } else {
                        let before = read.value.clone();
                        crate::primop_util::materialize_overlays(&mut read.value, solver, record.source_loc)
                            .expect("区域读取足迹中的向量必须能展开");
                        expanded.push((before, read.value.clone()));
                    }
                }
            }
            Some(record)
        });
    }

    pub(super) fn remap_suffix(&mut self, start: usize, remap: &crate::smt::SymRemap)
    where
        B: crate::bitvector::BV,
    {
        self.edit_occurrences(start, |record| {
            if has_payload(record) {
                return Some(record.remap_symbols(remap));
            }
            let condition = remap.get(record.condition);
            if condition == record.condition {
                return None;
            }
            let mut record = record.clone();
            // 已剥离的记录只需改写条件，继续共享空载荷。
            record.condition = condition;
            Some(record)
        });
    }

    pub fn len(&self) -> usize {
        self.0.len
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(super) fn has_live_closed_tail_since(&self, start: usize) -> bool {
        if self.len() <= start || self.0.closed_from.is_none() {
            return false;
        }
        let mut current = self;
        let mut index = self.len() - 1;
        loop {
            match current.0.items.as_ref().unwrap() {
                Items::Leaf(records) => return records[index].outcome == super::RegionRecordOutcome::Merged,
                Items::Concat(left, _) if index < left.len() => current = left,
                Items::Concat(left, right) => {
                    current = right;
                    index -= left.len();
                }
                Items::Range(source, offset) => {
                    current = source;
                    index += offset;
                }
            }
        }
    }
    #[cfg(test)]
    pub(super) fn retained_record_slots(&self) -> usize {
        self.retained_storage().1
    }
    #[cfg(test)]
    pub(super) fn retained_storage(&self) -> (usize, usize) {
        let (nodes, slots, _) = Self::frontier_storage([self]);
        (nodes, slots)
    }
    #[cfg(test)]
    pub(super) fn frontier_storage<'a>(frontiers: impl IntoIterator<Item = &'a Self>) -> (usize, usize, usize)
    where
        B: 'a,
    {
        let mut pending: Vec<_> = frontiers.into_iter().collect();
        let mut payloads = std::collections::HashSet::new();
        let mut reads = 0;
        let mut count_reads = |records: &[RegionMergeRecord<B>]| {
            for record in records {
                for (ptr, len) in [
                    (record.single_arm_reads.as_ptr().cast::<()>(), record.single_arm_reads.len()),
                    (record.memory_reads.as_ptr().cast::<()>(), record.memory_reads.len()),
                ] {
                    if len != 0 && payloads.insert(ptr) {
                        reads += len;
                    }
                }
            }
        };
        let mut seen = std::collections::HashSet::new();
        let mut slots = 0;
        while let Some(history) = pending.pop() {
            if !seen.insert(Arc::as_ptr(&history.0)) {
                continue;
            }
            slots += history.0.flat.get().map_or(0, Vec::capacity);
            if let Some(flat) = history.0.flat.get() {
                count_reads(flat);
            }
            match history.0.items.as_ref().unwrap() {
                Items::Leaf(items) => {
                    slots += items.capacity();
                    count_reads(items);
                }
                Items::Concat(left, right) => pending.extend([left, right]),
                Items::Range(source, _) => pending.push(source),
            }
        }
        (seen.len(), slots, reads)
    }
    pub fn clear(&mut self) {
        *self = Self::default();
    }
    fn concat(&mut self, right: Self) {
        if right.is_empty() {
            return;
        }
        if self.is_empty() {
            *self = right;
            return;
        }
        *self = Self(Arc::new(Segment {
            len: self.len().checked_add(right.len()).expect("合并历史长度溢出"),
            closed_from: None,
            payload_free: self.0.payload_free && right.0.payload_free,
            items: Some(Items::Concat(self.clone(), right)),
            flat: OnceLock::new(),
        }));
    }
    fn range(&self, mut start: usize, mut end: usize) -> Self {
        assert!(start <= end && end <= self.len());
        if start == end {
            return Self::default();
        }
        let mut source = self;
        loop {
            if start == 0 && end == source.len() {
                return source.clone();
            }
            // 区间完全落在一侧时，直接引用那一侧，避免保活已替换的兄弟段。
            match source.0.items.as_ref().unwrap() {
                Items::Concat(left, _) if end <= left.len() => source = left,
                Items::Concat(left, right) if start >= left.len() => {
                    start -= left.len();
                    end -= left.len();
                    source = right;
                }
                Items::Range(inner, offset) => {
                    start += offset;
                    end += offset;
                    source = inner;
                }
                _ => break,
            }
        }
        Self(Arc::new(Segment {
            len: end - start,
            closed_from: None,
            payload_free: source.0.payload_free,
            items: Some(Items::Range(source.clone(), start)),
            flat: OnceLock::new(),
        }))
    }
    pub(super) fn append_suffix(&mut self, other: &Self, start: usize) {
        self.concat(other.range(start, other.len()));
    }

    pub fn push(&mut self, record: RegionMergeRecord<B>) {
        if let Some(segment) = Arc::get_mut(&mut self.0) {
            if let Some(Items::Leaf(items)) = &mut segment.items {
                segment.payload_free &= !has_payload(&record);
                items.push(record);
                segment.len += 1;
                segment.closed_from = None;
                segment.flat.take();
                return;
            }
        }
        self.concat(vec![record].into());
    }
    pub fn iter(&self) -> HistoryIter<'_, B> {
        self.suffix(0)
    }
    pub(super) fn suffix(&self, start: usize) -> HistoryIter<'_, B> {
        assert!(start <= self.len());
        HistoryIter { pending: vec![(self, start, self.len())], current: [].iter() }
    }
}
impl<B: crate::bitvector::BV> MergeHistory<B> {
    /// 波前的多条路径可能继承同一次执行的记录。只共享发生位置和载荷完全相同的前缀。
    pub(super) fn common_prefix(&self, other: &Self) -> Self {
        if Arc::ptr_eq(&self.0, &other.0) {
            return self.clone();
        }
        let len = self.iter().zip(other.iter()).take_while(|(left, right)| left.same_occurrence(right)).count();
        self.range(0, len)
    }

    /// 入口段常作为最左子树共享。被拆段时逐条核对载荷和父臂元数据。
    fn has_prefix(&self, prefix: &Self) -> bool {
        if self.len() < prefix.len() {
            return false;
        }
        if prefix.is_empty() {
            return true;
        }
        let mut part = self;
        loop {
            if Arc::ptr_eq(&part.0, &prefix.0) {
                return true;
            }
            match part.0.items.as_ref().unwrap() {
                Items::Concat(left, _) if left.len() >= prefix.len() => part = left,
                Items::Range(source, 0) => part = source,
                _ => return part.iter().zip(prefix.iter()).all(|(a, b)| a.same_occurrence(b)),
            }
        }
    }

    /// 保留每条记录的守卫与父臂，将后缀载荷集中到末尾的根记录。
    pub(super) fn compact_loop_suffix(
        &mut self,
        entry: &Self,
        solver: &mut crate::smt::Solver<B>,
        info: crate::source_loc::SourceLoc,
    ) {
        use crate::smt::{smtlib::Exp, Sym};
        use std::collections::{HashMap, HashSet};
        static EMPTY_SYMBOLS: OnceLock<Arc<HashSet<Sym>>> = OnceLock::new();

        if !self.has_prefix(entry) {
            return;
        }
        let start = entry.len();
        if self.len() == start {
            *self = entry.clone();
            return;
        }
        let last = self.len() - 1;
        let root = self.suffix(last).next().unwrap();
        if root.parent_record.is_some() || root.arm != "root" {
            return;
        }
        let closed = self.0.closed_from.is_some_and(|closed| closed <= start)
            || self.suffix(start).take(last - start).all(|record| record.parent_record.is_some());
        let empty_symbols = EMPTY_SYMBOLS.get_or_init(Arc::default);
        let empty_reads = Arc::default();
        let empty_memory = Arc::default();
        let mut stripped = Self::default();
        let mut payloads = Vec::new();
        let mut pending = vec![(self as &Self, start, last)];
        while let Some((history, from, until)) = pending.pop() {
            if from == until {
                continue;
            }
            if history.0.payload_free && from == 0 && until == history.len() {
                // 前轮已经剥离的整段直接共享；不逐条复制守卫。
                stripped.concat(history.clone());
                continue;
            }
            match history.0.items.as_ref().unwrap() {
                Items::Leaf(items) => stripped.concat(
                    items[from..until]
                        .iter()
                        .map(|record| {
                            let mut stripped = record.clone();
                            if has_payload(record) {
                                payloads.push(record);
                                stripped.value_symbols = empty_symbols.clone();
                                stripped.input_symbols = empty_symbols.clone();
                                stripped.single_arm_reads = Arc::clone(&empty_reads);
                                stripped.memory_reads = Arc::clone(&empty_memory);
                            }
                            stripped
                        })
                        .collect::<Vec<_>>()
                        .into(),
                ),
                Items::Concat(left, right) => {
                    let split = left.len();
                    if until > split {
                        pending.push((right, from.saturating_sub(split), until - split));
                    }
                    if from < split {
                        pending.push((left, from, until.min(split)));
                    }
                }
                Items::Range(source, offset) => pending.push((source, from + offset, until + offset)),
            }
        }
        let mut combined = root.clone();
        if !payloads.is_empty() {
            let mut values = HashSet::new();
            let mut inputs = HashSet::new();
            let mut reads: Vec<super::GuardedRegisterRead<B>> = Vec::new();
            let mut memory = Vec::new();
            let mut by_register = HashMap::<_, Vec<usize>>::new();
            for record in payloads.into_iter().chain([root]) {
                values.extend(record.value_symbols.iter().copied());
                inputs.extend(record.input_symbols.iter().copied());
                for read in record.single_arm_reads.iter() {
                    let indices = by_register.entry((read.register, read.accessor.as_slice())).or_default();
                    if let Some(old) = indices.iter().copied().find(|&i| reads[i].value == read.value) {
                        if reads[old].guard != read.guard {
                            reads[old].guard = Exp::Var(solver.define_const(
                                Exp::Or(Box::new(reads[old].guard.clone()), Box::new(read.guard.clone())),
                                info,
                            ));
                        }
                        continue;
                    }
                    indices.push(reads.len());
                    reads.push(read.clone());
                }
                memory.extend(record.memory_reads.iter().cloned());
            }
            combined.value_symbols = values.into();
            combined.input_symbols = inputs.into();
            combined.single_arm_reads = reads.into();
            combined.memory_reads = memory.into();
        }
        // 入口直接引用原段，已剥离的后缀作为独立子树供下一轮共享。
        stripped.concat(vec![combined].into());
        let mut compact = entry.clone();
        compact.concat(stripped);
        if closed {
            compact.mark_closed(start);
        }
        *self = compact;
    }
}

impl<B: Clone> MergeHistory<B> {
    pub(super) fn mark_closed(&mut self, start: usize) {
        assert!(start < self.len(), "汇合后缀必须包含新的根记录");
        Arc::get_mut(&mut self.0).expect("汇合结果必须拥有新的历史段").closed_from = Some(start);
    }

    pub(super) fn attach_roots(&mut self, start: usize, parent: usize, side: &'static str) {
        let start = if start < self.len() && self.0.closed_from.is_some_and(|closed| start >= closed) {
            self.len() - 1
        } else {
            start
        };
        self.edit_occurrences(start, |record| {
            if record.parent_record.is_some() {
                return None;
            }
            let mut record = record.clone();
            record.parent_record = Some(parent);
            record.arm = side;
            Some(record)
        });
    }

    /// 只复制位置元数据被修改的记录，未改动的区间继续共享。
    pub(super) fn edit_occurrences(
        &mut self,
        start: usize,
        mut edit: impl FnMut(&RegionMergeRecord<B>) -> Option<RegionMergeRecord<B>>,
    ) {
        let mut updated = Self::default();
        let mut changed = Vec::new();
        let mut next = 0;
        for (offset, record) in self.suffix(start).enumerate() {
            let Some(record) = edit(record) else { continue };
            let index = start + offset;
            if index != next {
                updated.concat(std::mem::take(&mut changed).into());
                updated.concat(self.range(next, index));
            }
            changed.push(record);
            next = index + 1;
        }
        if next != 0 {
            updated.concat(changed.into());
            updated.concat(self.range(next, self.len()));
            *self = updated;
        }
    }

    /// 只重建本次产生或重命名的后缀；已有前缀不建立连续视图。
    pub(super) fn edit_suffix(&mut self, start: usize, edit: impl FnOnce(&mut [RegionMergeRecord<B>])) {
        let mut items: Vec<_> = self.suffix(start).cloned().collect();
        edit(&mut items);
        let unchanged = self.suffix(start).zip(&items).take_while(|(a, b)| a.same_occurrence(b)).count();
        if unchanged == items.len() {
            return;
        }
        let mut prefix = self.range(0, start + unchanged);
        // into_iter().skip().collect() 可以复用原 Vec 的整段容量，必须显式收缩。
        items.drain(..unchanged);
        items.shrink_to_fit();
        prefix.concat(items.into());
        *self = prefix;
    }
    pub(super) fn last_mut(&mut self) -> Option<&mut RegionMergeRecord<B>> {
        if self.is_empty() {
            return None;
        }
        let last = self.len() - 1;
        let unique_leaf = Arc::get_mut(&mut self.0).is_some_and(|s| matches!(s.items, Some(Items::Leaf(_))));
        if !unique_leaf {
            let tail = vec![self.suffix(last).next().unwrap().clone()];
            let mut prefix = self.range(0, last);
            prefix.concat(tail.into());
            *self = prefix;
        }
        let segment = Arc::get_mut(&mut self.0).unwrap();
        segment.closed_from = None;
        segment.payload_free = false;
        match segment.items.as_mut().unwrap() {
            Items::Leaf(items) => items.last_mut(),
            Items::Concat(_, tail) => tail.last_mut(),
            Items::Range(..) => unreachable!(),
        }
    }
}
impl<B: Clone> Deref for MergeHistory<B> {
    type Target = [RegionMergeRecord<B>];
    fn deref(&self) -> &Self::Target {
        if let Some(Items::Leaf(items)) = &self.0.items {
            items
        } else {
            self.0.flat.get_or_init(|| self.iter().cloned().collect())
        }
    }
}
// 可变切片仅用于需要原位改动的测试；生产更新必须指定新增后缀边界。
#[cfg(test)]
impl<B: Clone> DerefMut for MergeHistory<B> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        let unique_leaf = Arc::get_mut(&mut self.0).is_some_and(|s| matches!(s.items, Some(Items::Leaf(_))));
        if !unique_leaf {
            *self = self.iter().cloned().collect::<Vec<_>>().into();
        }
        let segment = Arc::get_mut(&mut self.0).unwrap();
        segment.closed_from = None;
        segment.payload_free = false;
        match segment.items.as_mut().unwrap() {
            Items::Leaf(items) => items,
            _ => unreachable!(),
        }
    }
}
pub struct HistoryIter<'a, B> {
    pending: Vec<(&'a MergeHistory<B>, usize, usize)>,
    current: std::slice::Iter<'a, RegionMergeRecord<B>>,
}
impl<'a, B> Iterator for HistoryIter<'a, B> {
    type Item = &'a RegionMergeRecord<B>;
    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(record) = self.current.next() {
                return Some(record);
            }
            let (history, start, end) = self.pending.pop()?;
            if start == end {
                continue;
            }
            match history.0.items.as_ref().unwrap() {
                Items::Leaf(items) => self.current = items[start..end].iter(),
                Items::Range(source, offset) => self.pending.push((source, start + offset, end + offset)),
                Items::Concat(left, right) => {
                    let split = left.len();
                    if end > split {
                        self.pending.push((right, start.saturating_sub(split), end - split));
                    }
                    if start < split {
                        self.pending.push((left, start, end.min(split)));
                    }
                }
            }
        }
    }
}
impl<'a, B> IntoIterator for &'a MergeHistory<B> {
    type Item = &'a RegionMergeRecord<B>;
    type IntoIter = HistoryIter<'a, B>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
