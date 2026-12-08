//! 一个根事务内，按事件缓冲的位置冻结不可变分段。错误叶只引用本臂可见的位置。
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
}

// 不同的投影掩码共享事件地址和重放缓存。
#[derive(Debug)]
pub(super) struct FrozenBlock<B> {
    pub(super) events: Vec<Arc<Event<B>>>,
    pub(super) replay_cache: OnceLock<TraceHeadReplayCache>,
}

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
    fn indices(&self) -> impl DoubleEndedIterator<Item = usize> + '_ {
        (0..self.frozen.events.len()).filter(|i| self.selected & (1 << i) != 0)
    }

    pub(super) fn frozen(&self) -> &Arc<FrozenBlock<B>> {
        &self.frozen
    }

    pub(super) fn selected_len(&self) -> usize {
        self.selected.count_ones() as usize
    }

    pub(super) fn indexed_events(&self) -> impl DoubleEndedIterator<Item = (usize, &Event<B>)> {
        self.indices().map(|i| (i, self.frozen.events[i].as_ref()))
    }

    pub(super) fn blocks(&self) -> impl Iterator<Item = &Self> {
        std::iter::successors(Some(self), |s| s.previous.as_deref())
    }

    pub(super) fn iter(&self) -> impl DoubleEndedIterator<Item = &Event<B>> {
        let chunks: Vec<_> = self.blocks().collect();
        chunks.into_iter().rev().flat_map(|s| s.indexed_events().map(|(_, event)| event))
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
                tip = Some(Arc::new(Self { previous: tip, frozen: block.frozen.clone(), selected: mask, len }));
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
                let items = Arc::new(FrozenBlock { events: events[range].to_vec(), replay_cache: OnceLock::new() });
                block.events = Arc::downgrade(&items);
                items
            });
            let len = tip.as_ref().map_or(0, |p| p.len) + mask.count_ones() as usize;
            let node = Arc::new(Segment { previous: tip, frozen, selected: mask, len });
            block.projection = Arc::downgrade(&node);
            tip = Some(node);
        }
        tip
    }
}
