//! 一个根事务内，按事件缓冲的位置冻结不可变分段。错误叶和汇合组只引用各自可见的位置。
use super::{arm_replay::TraceHeadReplayCache, Event, BV};
use std::sync::{Arc, OnceLock, Weak};

pub(super) const BLOCK: usize = u64::BITS as usize;

#[cfg(test)]
thread_local! {
    pub(super) static PROJECTED_BLOCK_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[derive(Debug)]
pub(super) struct Segment<B> {
    previous: Option<Arc<Self>>,
    frozen: Arc<FrozenBlock<B>>,
    selected: u64,
    pub(super) len: usize,
    pub(super) memory_events: usize,
}

// 不同的投影掩码共享事件地址和重放缓存。
#[derive(Debug)]
pub(super) struct FrozenBlock<B> {
    pub(super) events: Vec<Arc<Event<B>>>,
    pub(super) replay_cache: OnceLock<TraceHeadReplayCache>,
    memory_events: u64,
}

struct SelectedIndices(u64);

impl Iterator for SelectedIndices {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        let index = self.0.trailing_zeros() as usize;
        self.0 &= self.0 - 1;
        Some(index)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.0.count_ones() as usize;
        (len, Some(len))
    }
}

impl DoubleEndedIterator for SelectedIndices {
    fn next_back(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        let index = BLOCK - 1 - self.0.leading_zeros() as usize;
        self.0 ^= 1 << index;
        Some(index)
    }
}

impl ExactSizeIterator for SelectedIndices {}

impl<B> Drop for Segment<B> {
    fn drop(&mut self) {
        let mut previous = self.previous.take();
        while let Some(node) = previous {
            let Some(mut node) = Arc::into_inner(node) else { break };
            previous = node.previous.take();
        }
    }
}

impl<B> Segment<B> {
    fn indices(&self) -> SelectedIndices {
        debug_assert!(BLOCK - self.selected.leading_zeros() as usize <= self.frozen.events.len());
        SelectedIndices(self.selected)
    }

    pub(super) fn frozen(&self) -> &Arc<FrozenBlock<B>> {
        &self.frozen
    }

    pub(super) fn selected_len(&self) -> usize {
        self.selected.count_ones() as usize
    }

    pub(super) fn indexed_events(&self) -> impl DoubleEndedIterator<Item = (usize, &Event<B>)> + ExactSizeIterator {
        self.indexed_arc_events().map(|(i, event)| (i, event.as_ref()))
    }

    pub(super) fn indexed_arc_events(
        &self,
    ) -> impl DoubleEndedIterator<Item = (usize, &Arc<Event<B>>)> + ExactSizeIterator {
        self.indices().map(|i| (i, &self.frozen.events[i]))
    }

    pub(super) fn blocks(&self) -> impl Iterator<Item = &Self> {
        std::iter::successors(Some(self), |s| s.previous.as_deref())
    }

    pub(super) fn iter(&self) -> impl DoubleEndedIterator<Item = &Event<B>> {
        let chunks: Vec<_> = self.blocks().collect();
        chunks.into_iter().rev().flat_map(|block| block.indexed_events().map(|(_, event)| event))
    }

    pub(super) fn iter_from(&self, offset: usize) -> impl DoubleEndedIterator<Item = &Event<B>> {
        let chunks: Vec<_> = self.blocks().take_while(|block| block.len > offset).collect();
        chunks.into_iter().rev().flat_map(move |block| {
            let start = block.len - block.selected_len();
            block.indexed_events().skip(offset.saturating_sub(start)).map(|(_, event)| event)
        })
    }

    pub(super) fn common_prefix(left: &Arc<Self>, right: &Arc<Self>) -> usize {
        if Arc::ptr_eq(left, right) {
            return left.len;
        }

        let (mut left, mut right) = (Some(left), Some(right));
        let (mut left_suffix, mut right_suffix) = (Vec::new(), Vec::new());
        let mut matched = loop {
            let (left_len, right_len) = (left.map_or(0, |block| block.len), right.map_or(0, |block| block.len));
            if left_len == right_len {
                if left_len == 0 {
                    break 0;
                }
                if Arc::ptr_eq(left.unwrap(), right.unwrap()) {
                    break left_len;
                }
            }
            // 累计长度沿祖先严格递减，只收集共享祖先之后的块。
            if left_len >= right_len {
                let block = left.unwrap();
                left_suffix.push(block.as_ref());
                left = block.previous.as_ref();
            }
            if right_len >= left_len {
                let block = right.unwrap();
                right_suffix.push(block.as_ref());
                right = block.previous.as_ref();
            }
        };

        let (mut left, mut right) = (left_suffix.into_iter().rev(), right_suffix.into_iter().rev());
        let (mut a, mut b) = (left.next(), right.next());
        let (mut rem_a, mut rem_b) = (a.map_or(0, |block| block.selected), b.map_or(0, |block| block.selected));
        while let (Some(a_block), Some(b_block)) = (a, b) {
            if rem_a == a_block.selected
                && rem_b == b_block.selected
                && rem_a == rem_b
                && Arc::ptr_eq(a_block.frozen(), b_block.frozen())
            {
                matched += rem_a.count_ones() as usize;
                (rem_a, rem_b) = (0, 0);
            } else {
                let a_event = a_block.frozen.events[rem_a.trailing_zeros() as usize].as_ref();
                let b_event = b_block.frozen.events[rem_b.trailing_zeros() as usize].as_ref();
                if !std::ptr::eq(a_event, b_event) {
                    return matched;
                }
                matched += 1;
                rem_a &= rem_a - 1;
                rem_b &= rem_b - 1;
            }
            if rem_a == 0 {
                a = left.next();
                rem_a = a.map_or(0, |block| block.selected);
            }
            if rem_b == 0 {
                b = right.next();
                rem_b = b.map_or(0, |block| block.selected);
            }
        }
        matched
    }

    /// 按逆时间判定依赖，重建按原顺序重放的投影。
    pub(super) fn select_rev(self: &Arc<Self>, mut keep: impl FnMut(&Event<B>) -> bool) -> Option<Arc<Self>> {
        let mut blocks = Vec::new();
        for block in std::iter::successors(Some(self), |s| s.previous.as_ref()) {
            let mask = block
                .indexed_events()
                .rev()
                .fold(0, |mask, (i, event)| if keep(event) { mask | (1 << i) } else { mask });
            blocks.push((block, mask));
        }
        let mut tip = None;
        let mut unchanged = true;
        for (block, mask) in blocks.into_iter().rev() {
            unchanged &= mask == block.selected;
            if unchanged {
                tip = Some(block.clone());
            } else if mask != 0 {
                let len = tip.as_ref().map_or(0, |parent| parent.len) + mask.count_ones() as usize;
                let memory_events = tip.as_ref().map_or(0, |parent| parent.memory_events)
                    + (mask & block.frozen.memory_events).count_ones() as usize;
                tip = Some(Arc::new(Self {
                    previous: tip,
                    frozen: block.frozen.clone(),
                    selected: mask,
                    len,
                    memory_events,
                }));
            }
        }
        tip
    }

    pub(super) fn event<'a>(&'a self, index: usize, blocks: &std::cell::OnceCell<Vec<&'a Self>>) -> &'a Event<B> {
        let blocks = blocks.get_or_init(|| {
            #[cfg(test)]
            let blocks: Vec<_> =
                self.blocks().inspect(|_| PROJECTED_BLOCK_VISITS.set(PROJECTED_BLOCK_VISITS.get() + 1)).collect();
            #[cfg(not(test))]
            let blocks = self.blocks().collect();
            blocks
        });
        // 累计长度按新块到旧块递减。取最后一个仍包含该偏移的块。
        let block = blocks[blocks.partition_point(|block| block.len > index) - 1];
        let offset = index - block.previous.as_ref().map_or(0, |parent| parent.len);
        if block.selected == u64::MAX {
            return block.frozen.events[offset].as_ref();
        }
        let mut selected = block.selected;
        for _ in 0..offset {
            selected &= selected - 1;
        }
        block.frozen.events[selected.trailing_zeros() as usize].as_ref()
    }
}

impl<B: BV> Segment<B> {
    pub(super) fn estimated_bytes(node: &Arc<Self>, seen: &mut std::collections::HashSet<usize>) -> usize {
        let mut bytes = 0;
        for node in std::iter::successors(Some(node), |s| s.previous.as_ref()) {
            if !seen.insert(Arc::as_ptr(node) as usize) {
                break;
            }
            bytes += std::mem::size_of::<Self>();
            if seen.insert(Arc::as_ptr(&node.frozen) as usize) {
                bytes += std::mem::size_of::<FrozenBlock<B>>()
                    + node.frozen.events.capacity() * std::mem::size_of::<Arc<Event<B>>>()
                    + node.frozen.replay_cache.get().map_or(0, TraceHeadReplayCache::heap_bytes);
                bytes += node
                    .frozen
                    .events
                    .iter()
                    .filter(|event| seen.insert(Arc::as_ptr(event) as usize))
                    .map(|event| event_allocation_bytes(event))
                    .sum::<usize>();
            }
        }
        bytes
    }
}

/// 不含持有该引用的槽位。活动日志与冻结段共用同一份事件和堆载荷。
pub(crate) fn event_allocation_bytes<B: BV>(event: &Event<B>) -> usize {
    2 * std::mem::size_of::<usize>()
        + std::mem::size_of::<Event<B>>()
        + crate::executor::stats::memory_stats::event_heap_bytes(event)
}

struct Block<B> {
    end: usize,
    events: Weak<FrozenBlock<B>>,
    projection: Weak<Segment<B>>,
}

pub(super) struct SnapshotBlocks<B>(Vec<Block<B>>);

impl<B> Default for SnapshotBlocks<B> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<B: BV> SnapshotBlocks<B> {
    pub(super) fn freeze_all(events: &[Arc<Event<B>>]) -> Option<Arc<Segment<B>>> {
        Self::default().project(events, &vec![u64::MAX; events.len().div_ceil(BLOCK)])
    }

    /// 保留改写点前面的槽位。被截短的最后一段仍引用原数组，旧叶不受影响。
    pub(super) fn truncate(&mut self, start: usize) {
        if self.0.last().is_none_or(|block| block.end <= start) {
            return;
        }
        let full = self.0.partition_point(|block| block.end <= start);
        let partial = start > 0 && (full == 0 || self.0[full - 1].end < start);
        self.0.truncate(full + usize::from(partial));
        if partial {
            self.0[full].end = start;
        }
    }

    pub(super) fn project(&mut self, events: &[Arc<Event<B>>], selected: &[u64]) -> Option<Arc<Segment<B>>> {
        assert_eq!(events.len().div_ceil(BLOCK), selected.len());
        let mut end = self.0.last().map_or(0, |block| block.end);
        assert!(end <= events.len(), "缓冲缩短时必须截断冻结块");
        while end < events.len() {
            end = (end + BLOCK).min(events.len());
            self.0.push(Block { end, events: Weak::new(), projection: Weak::new() });
        }

        let mut tip = None;
        let mut start = 0;
        for block in &mut self.0 {
            let range = start..block.end;
            let word = start / BLOCK;
            let shift = start % BLOCK;
            let len = range.len();
            start = block.end;
            let mut mask = selected[word] >> shift;
            if shift + len > BLOCK {
                mask |= selected[word + 1] << (BLOCK - shift);
            }
            mask &= u64::MAX >> (BLOCK - len);
            if mask == 0 {
                continue;
            }
            // 同一输入段、相同位置和相同父段对应同一段投影。不同选择仍共用事件载荷。
            if let Some(old) = block.projection.upgrade() {
                let same_parent = match (&old.previous, &tip) {
                    (Some(a), Some(b)) => Arc::ptr_eq(a, b),
                    (None, None) => true,
                    _ => false,
                };
                if same_parent && old.selected == mask {
                    tip = Some(old);
                    continue;
                }
            }
            let frozen = block.events.upgrade().unwrap_or_else(|| {
                let events = &events[range];
                let memory_events = events
                    .iter()
                    .enumerate()
                    .fold(0, |bits, (index, event)| bits | (u64::from(event.is_memory_read_or_write()) << index));
                let items =
                    Arc::new(FrozenBlock { events: events.to_vec(), replay_cache: OnceLock::new(), memory_events });
                block.events = Arc::downgrade(&items);
                items
            });
            let len = tip.as_ref().map_or(0, |p| p.len) + mask.count_ones() as usize;
            let memory_events =
                tip.as_ref().map_or(0, |p| p.memory_events) + (mask & frozen.memory_events).count_ones() as usize;
            let node = Arc::new(Segment { previous: tip, frozen, selected: mask, len, memory_events });
            block.projection = Arc::downgrade(&node);
            tip = Some(node);
        }
        tip
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::ir::{Name, Val};
    use crate::smt::{smtlib, DefAttrs, ReadOpts, Sym, WriteOpts};
    use crate::source_loc::SourceLoc;

    #[test]
    fn segment_memory_events_tracks_masks_and_select_rev() {
        let read = Event::ReadMem {
            value: Val::I64(1),
            read_kind: Val::Unit,
            address: Val::Bits(B64::from_u64(8)),
            bytes: 1,
            tag_value: None,
            opts: ReadOpts::default(),
            region: "读",
        };
        let write = Event::WriteMem {
            value: Sym::from_u32(0),
            write_kind: Val::Unit,
            address: Val::Bits(B64::from_u64(8)),
            data: Val::I64(2),
            bytes: 1,
            tag_value: None,
            opts: WriteOpts::default(),
            region: "写",
        };
        let events: Vec<_> = (0..2 * BLOCK + 1)
            .map(|index| {
                Arc::new(match index {
                    0 | 64 | 128 => read.clone(),
                    63 | 127 => write.clone(),
                    1 | 65 => Event::ReadReg(Name::from_u32(0), vec![], Val::I64(0)),
                    _ => Event::Smt(
                        smtlib::Def::Assert(smtlib::Exp::Bool(true)),
                        DefAttrs::default(),
                        SourceLoc::unknown(),
                    ),
                })
            })
            .collect();
        let mut blocks = SnapshotBlocks::default();
        let projected = blocks.project(&events, &[0b110 | (1 << 63), 0b11, 1]).unwrap();
        let check = |segment: &Segment<B64>, expected| {
            assert_eq!(segment.memory_events, expected);
            assert_eq!(segment.iter().filter(|event| event.is_memory_read_or_write()).count(), expected);
        };
        assert_eq!(projected.blocks().map(|block| block.memory_events).collect::<Vec<_>>(), [3, 2, 1]);
        check(&projected, 3);

        let remasked = blocks.project(&events, &[0b11, 1 << 63, 0]).unwrap();
        check(&remasked, 2);
        assert!(Arc::ptr_eq(projected.blocks().last().unwrap().frozen(), remasked.blocks().last().unwrap().frozen()));

        let reads = projected.select_rev(Event::is_memory_read).unwrap();
        check(&reads, 2);
        assert_eq!(reads.blocks().map(|block| block.memory_events).collect::<Vec<_>>(), [2, 1]);
        let registers = projected.select_rev(|event| matches!(event, Event::ReadReg(..))).unwrap();
        check(&registers, 0);
        assert!(Arc::ptr_eq(&projected, &projected.select_rev(|_| true).unwrap()));
        assert!(projected.select_rev(|_| false).is_none());
    }

    #[test]
    fn common_prefix_crosses_block_boundaries_with_different_masks() {
        let events: Vec<_> = (0..2 * BLOCK + 1).map(|_| Arc::new(Event::<B64>::Cycle)).collect();
        let left = SnapshotBlocks::default().project(&events, &[1 | (1 << 63), 1, 1]).unwrap();
        let moved = [Arc::clone(&events[0]), Arc::clone(&events[63]), Arc::clone(&events[64])];
        let right = SnapshotBlocks::default().project(&moved, &[0b111]).unwrap();
        assert_eq!(Segment::common_prefix(&left, &right), 3);
        assert_eq!(Segment::common_prefix(&right, &left), 3);
        assert_eq!(Segment::common_prefix(&left, &left), 4);
        assert_eq!(
            left.iter_from(1).map(std::ptr::from_ref).collect::<Vec<_>>(),
            [63, 64, 128].map(|index| Arc::as_ptr(&events[index]))
        );
        assert_eq!(left.iter_from(3).count(), 1);
        assert!(std::ptr::eq(left.iter_from(3).next().unwrap(), events[128].as_ref()));
        assert_eq!(left.iter_from(4).count(), 0);
        let mut indices = left.blocks().last().unwrap().indices();
        assert_eq!(indices.next_back(), Some(63));
        assert_eq!(indices.next(), Some(0));
        assert_eq!(indices.next_back(), None);
    }
}
