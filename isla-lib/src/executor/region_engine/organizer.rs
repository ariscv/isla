//! 组织者只保存就绪片段。准入、保存点和汇合条件由调用方共同处理。

use super::super::TaskState;
use crate::config::MergeStrategy;
use crate::ir::regions::{Region, RegionCfg, RegionPoint};
use std::collections::{BTreeMap, VecDeque};

/// 无环区域的逆后序。只有同一调用帧的区域内指令有顺序编号。
pub(in crate::executor) struct WaveOrder {
    ranks: BTreeMap<usize, usize>,
}

impl WaveOrder {
    pub(in crate::executor) fn new(region: &Region, cfg: &RegionCfg) -> Option<Self> {
        let mut graph = petgraph::graph::DiGraph::new();
        let nodes: BTreeMap<_, _> = region.nodes.iter().map(|&pc| (pc, graph.add_node(pc))).collect();
        for (&pc, &node) in &nodes {
            for (point, _) in cfg.successors(pc) {
                if let RegionPoint::Instruction(target) = point {
                    if let Some(&successor) = nodes.get(&target) {
                        graph.add_edge(node, successor, ());
                    }
                }
            }
        }
        let order = petgraph::algo::toposort(&graph, None).ok()?;
        let ranks = order.into_iter().enumerate().map(|(index, node)| (graph[node], index + 1)).collect();
        Some(Self { ranks })
    }

    pub(in crate::executor) fn rank(&self, pc: usize) -> Option<usize> {
        self.ranks.get(&pc).copied()
    }
}

pub(in crate::executor) enum ReadyFragments<T> {
    Stack(Vec<T>, bool),
    Queue(VecDeque<T>, bool),
    Wave(BTreeMap<usize, Vec<T>>),
}

impl<T> ReadyFragments<T> {
    pub(in crate::executor) fn new<B>(state: &TaskState<B>) -> Self {
        match state.execution_limits.as_ref().map(|limits| limits.merge_strategy).unwrap_or_default() {
            MergeStrategy::Recursive => Self::Stack(Vec::new(), state.reverse_region_ready),
            MergeStrategy::Flat => Self::Queue(VecDeque::new(), state.reverse_region_ready),
        }
    }

    /// 同一组片段的原始顺序由分叉决定。栈把新发现的一组放到旧工作之前。
    pub(in crate::executor) fn extend(&mut self, fragments: impl DoubleEndedIterator<Item = T>) {
        match self {
            Self::Stack(stack, false) => stack.extend(fragments.rev()),
            Self::Stack(stack, true) => stack.extend(fragments),
            Self::Queue(queue, false) => queue.extend(fragments),
            Self::Queue(queue, true) => queue.extend(fragments.rev()),
            Self::Wave(_) => panic!("波前片段必须按逆后序入队"),
        }
    }

    pub(in crate::executor) fn extend_ranked(
        &mut self,
        fragments: impl DoubleEndedIterator<Item = T>,
        rank: impl Fn(&T) -> usize,
    ) {
        if let Self::Wave(waves) = self {
            for fragment in fragments {
                waves.entry(rank(&fragment)).or_default().push(fragment);
            }
        } else {
            self.extend(fragments);
        }
    }

    pub(in crate::executor) fn next_wave(&mut self) -> (Vec<T>, Option<(usize, Option<usize>)>) {
        match self {
            Self::Wave(waves) => waves.pop_first().map_or_else(
                || (Vec::new(), None),
                |(rank, fragments)| (fragments, Some((rank, waves.first_key_value().map(|(&key, _)| key)))),
            ),
            _ => (self.pop().into_iter().collect(), None),
        }
    }

    pub(in crate::executor) fn len(&self) -> usize {
        match self {
            Self::Stack(stack, _) => stack.len(),
            Self::Queue(queue, _) => queue.len(),
            Self::Wave(waves) => waves.values().map(Vec::len).sum(),
        }
    }

    pub(in crate::executor) fn pop(&mut self) -> Option<T> {
        match self {
            Self::Stack(stack, _) => stack.pop(),
            Self::Queue(queue, _) => queue.pop_front(),
            Self::Wave(waves) => {
                let mut wave = waves.first_entry()?;
                let fragment = wave.get_mut().pop().unwrap();
                if wave.get().is_empty() {
                    wave.remove();
                }
                Some(fragment)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::executor::ExecutionLimits;

    #[test]
    fn organizers_choose_distinct_next_fragments_when_both_are_ready() {
        for (strategy, expected) in [(MergeStrategy::Recursive, 3), (MergeStrategy::Flat, 2)] {
            let mut limits = ExecutionLimits::default().with_path_merging(true);
            limits.merge_strategy = strategy;
            let state = TaskState::<B64>::new().with_execution_limits(limits);
            let mut ready = ReadyFragments::new(&state);
            ready.extend([1, 2].into_iter());
            assert_eq!(ready.pop(), Some(1));
            ready.extend([3, 4].into_iter());
            assert_eq!(ready.pop(), Some(expected));
        }
    }
}
