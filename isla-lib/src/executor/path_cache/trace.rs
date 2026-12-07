//! 按真实 Arc 节点去重，保留空段及检查点计数。
use super::{event::Event, expr::Exp};
use crate::bitvector::BV;
use crate::smt::{Checkpoint, EventGuard, Trace, TraceHead};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Segment<B> {
    pub id: u64,
    pub parent: Option<u64>,
    pub checkpoints: u64,
    pub events: Vec<Event<B>>,
}

/// schema 7：第一次使用前缀时携带事件，其余段引用首次使用的段号。
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum HeadPrefix<B> {
    Define(Vec<Event<B>>),
    Reference(u64),
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct LinkedSegment<B> {
    pub id: u64,
    pub parent: Option<u64>,
    pub checkpoints: u64,
    pub event_count: u64,
    pub head_prefix: Option<HeadPrefix<B>>,
    pub events: Vec<Event<B>>,
    pub guards: SegmentGuards,
}

/// 版本 12 将守卫与事件标签分开，索引分别相对于局部段和首次定义的共享前缀。
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct SegmentGuards {
    pub local: Vec<(u64, Exp)>,
    pub prefix: Vec<(u64, Exp)>,
}

/// 版本 10 与 11 共用此布局。由清单版本决定如何读取二进制记录。
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct LegacyLinkedSegment<B> {
    pub id: u64,
    pub parent: Option<u64>,
    pub checkpoints: u64,
    pub event_count: u64,
    pub head_prefix: Option<HeadPrefix<B>>,
    pub events: Vec<Event<B>>,
}

impl<B> From<LegacyLinkedSegment<B>> for LinkedSegment<B> {
    fn from(segment: LegacyLinkedSegment<B>) -> Self {
        Self {
            id: segment.id,
            parent: segment.parent,
            checkpoints: segment.checkpoints,
            event_count: segment.event_count,
            head_prefix: segment.head_prefix,
            events: segment.events,
            guards: SegmentGuards::default(),
        }
    }
}

impl<B> From<Segment<B>> for LinkedSegment<B> {
    fn from(segment: Segment<B>) -> Self {
        Self {
            id: segment.id,
            parent: segment.parent,
            checkpoints: segment.checkpoints,
            event_count: segment.events.len() as u64,
            head_prefix: None,
            events: segment.events,
            guards: SegmentGuards::default(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckpointData {
    pub num: u64,
    pub next_var: u32,
    pub leaf: Option<u64>,
}

struct PlannedSegment<B> {
    source: Arc<Option<Trace<B>>>,
    parent: Option<u64>,
    depth: u64,
    event_count: u64,
    prefix_owner: Option<u64>,
}

/// 只登记段的顺序、父链和长度。源 Arc 防止登记期间节点释放并复用地址。
pub struct TracePlan<B> {
    nodes: HashMap<usize, u64>,
    prefix_owners: HashMap<usize, u64>,
    segments: Vec<PlannedSegment<B>>,
}

impl<B> Default for TracePlan<B> {
    fn default() -> Self {
        Self { nodes: HashMap::new(), prefix_owners: HashMap::new(), segments: Vec::new() }
    }
}

impl<B: BV> TracePlan<B> {
    pub fn capture(&mut self, checkpoint: &Checkpoint<B>) -> CheckpointData {
        let (num, next_var, trace) = checkpoint.path_cache_parts();
        let mut pending = Vec::new();
        let mut next = trace;
        let mut parent = loop {
            let key = Arc::as_ptr(next) as usize;
            if let Some(id) = self.nodes.get(&key) {
                break Some(*id);
            }
            match next.as_ref() {
                None => break None,
                Some(segment) => {
                    pending.push((key, segment, next.clone()));
                    next = segment.path_cache_parts().2;
                }
            }
        };
        for (key, segment, source) in pending.into_iter().rev() {
            let id = self.segments.len() as u64;
            let depth = segment.path_cache_parts().0 as u64;
            let (local_len, _, prefix) = segment.path_cache_head();
            let event_count = (local_len + prefix.map_or(0, |prefix| prefix.events.len())) as u64;
            let prefix_owner =
                prefix.map(|prefix| *self.prefix_owners.entry(Arc::as_ptr(prefix) as usize).or_insert(id));
            self.segments.push(PlannedSegment { source, parent, depth, event_count, prefix_owner });
            assert!(self.nodes.insert(key, id).is_none());
            parent = Some(id);
        }
        CheckpointData { num: num as u64, next_var, leaf: parent }
    }

    pub fn segment(&self, index: usize) -> LinkedSegment<B> {
        let segment = &self.segments[index];
        let id = index as u64;
        let (_, events, prefix) = segment.source.as_ref().as_ref().unwrap().path_cache_head();
        let encode = |guards: &[(usize, Arc<EventGuard>)]| {
            guards.iter().map(|(index, guard)| (*index as u64, guard.expression().into())).collect()
        };
        let mut guards = SegmentGuards {
            local: encode(segment.source.as_ref().as_ref().unwrap().local_event_guards()),
            ..Default::default()
        };
        let head_prefix = segment.prefix_owner.map(|owner| {
            if owner == id {
                let prefix = prefix.unwrap();
                guards.prefix = encode(&prefix.event_guards);
                HeadPrefix::Define(prefix.events.iter().map(Into::into).collect())
            } else {
                HeadPrefix::Reference(owner)
            }
        });
        LinkedSegment {
            id,
            parent: segment.parent,
            checkpoints: segment.depth,
            event_count: segment.event_count,
            head_prefix,
            events: events.map(Into::into).collect(),
            guards,
        }
    }

    pub fn segments(&self) -> impl ExactSizeIterator<Item = LinkedSegment<B>> + '_ {
        (0..self.segments.len()).map(|index| self.segment(index))
    }
}

/// 用于旧格式的精确往返检查和小型测试。
pub struct TraceWriter<B> {
    pub segments: Vec<Segment<B>>,
    plan: TracePlan<B>,
}
impl<B> Default for TraceWriter<B> {
    fn default() -> Self {
        Self { segments: Vec::new(), plan: TracePlan::default() }
    }
}
impl<B: BV> TraceWriter<B> {
    pub fn capture(&mut self, checkpoint: &Checkpoint<B>) -> CheckpointData {
        let result = self.plan.capture(checkpoint);
        for segment in &self.plan.segments[self.segments.len()..] {
            let (_, events, _) = segment.source.as_ref().as_ref().unwrap().path_cache_parts();
            self.segments.push(Segment {
                id: self.segments.len() as u64,
                parent: segment.parent,
                checkpoints: segment.depth,
                events: events.map(Into::into).collect(),
            });
        }
        result
    }
}

fn decode_guards(guards: &[(u64, Exp)]) -> Vec<(usize, Arc<EventGuard>)> {
    guards.iter().map(|(index, guard)| (usize::try_from(*index).unwrap(), EventGuard::new(guard.into()))).collect()
}

pub struct TraceReader<B> {
    nodes: Vec<Arc<Option<Trace<B>>>>,
    depths: Vec<u64>,
    empty: Arc<Option<Trace<B>>>,
}
impl<B: BV> TraceReader<B> {
    pub fn new(segments: &[Segment<B>]) -> Self {
        let mut reader = Self::empty();
        for segment in segments {
            reader.push(segment.id, segment.parent, segment.checkpoints, &segment.events, &[], None);
        }
        reader
    }

    /// 使用已完成结构校验的段重建检查点，运行态继续共享同一份头部事件。
    pub fn from_linked(segments: &[LinkedSegment<B>]) -> Self {
        let mut reader = Self::empty();
        let mut prefixes = HashMap::<u64, Arc<TraceHead<B>>>::new();
        for segment in segments {
            let prefix = match &segment.head_prefix {
                Some(HeadPrefix::Define(events)) => {
                    let prefix = Trace::path_cache_prefix(
                        events.iter().map(Into::into).collect(),
                        decode_guards(&segment.guards.prefix),
                    );
                    assert!(prefixes.insert(segment.id, prefix.clone()).is_none());
                    Some(prefix)
                }
                Some(HeadPrefix::Reference(id)) => Some(prefixes.get(id).expect("缓存共享前缀不存在").clone()),
                None => None,
            };
            reader.push(
                segment.id,
                segment.parent,
                segment.checkpoints,
                &segment.events,
                &segment.guards.local,
                prefix,
            );
        }
        reader
    }

    fn empty() -> Self {
        Self { nodes: Vec::new(), depths: Vec::new(), empty: Arc::new(None) }
    }

    fn push(
        &mut self,
        id: u64,
        parent: Option<u64>,
        checkpoints: u64,
        events: &[Event<B>],
        guards: &[(u64, Exp)],
        prefix: Option<Arc<TraceHead<B>>>,
    ) {
        assert_eq!(id, self.nodes.len() as u64, "缓存段编号不连续");
        let (parent, depth) = match parent {
            Some(parent) => {
                assert!(parent < id, "缓存父段不存在或父链成环：{id}");
                (self.nodes[parent as usize].clone(), self.depths[parent as usize])
            }
            None => (self.empty.clone(), 0),
        };
        assert_eq!(checkpoints, depth, "缓存空段或检查点计数不一致");
        let events = events.iter().map(Into::into).collect();
        self.nodes.push(Arc::new(Some(Trace::from_path_cache_parts(
            depth.try_into().unwrap(),
            events,
            decode_guards(guards),
            prefix,
            parent,
        ))));
        self.depths.push(depth + 1);
    }

    pub fn restore(&self, checkpoint: &CheckpointData) -> Checkpoint<B> {
        let (trace, num) = match checkpoint.leaf {
            Some(id) => {
                let index = usize::try_from(id).expect("缓存叶段编号越界");
                (self.nodes.get(index).expect("缓存叶段不存在").clone(), self.depths[index])
            }
            None => (self.empty.clone(), 0),
        };
        assert_eq!(num, checkpoint.num, "缓存检查点段数不一致");
        Checkpoint::from_path_cache_parts(num.try_into().unwrap(), checkpoint.next_var, trace)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        bitvector::b64::B64,
        ir::Val,
        smt::{self, smtlib::Exp as SmtExp, smtlib::Ty, Config, Context, Event, Solver},
        source_loc::SourceLoc,
    };
    #[test]
    fn 按地址去重期间必须持有原节点() {
        smt::configure_tastic(smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        solver.add_event(Event::Cycle);
        let checkpoint = smt::checkpoint(&mut solver);
        let trace = checkpoint.path_cache_parts().2;
        let count = Arc::strong_count(trace);
        let mut writer = TraceWriter::default();
        writer.capture(&checkpoint);
        assert!(Arc::strong_count(trace) > count, "按地址去重必须阻止节点释放后复用地址");
    }

    #[test]
    fn 第十二版段守卫的固定字节与事件对应关系() {
        use bincode::Options;
        use SmtExp::{And, Var};

        smt::configure_tastic(smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let [prefix_guard, outer, middle, inner] =
            [(); 4].map(|()| Var(solver.declare_const(Ty::Bool, SourceLoc::unknown())));
        let instr = |id| Event::<B64>::Instr(Val::I64(id));
        solver.add_event(instr(11));
        solver.add_event_with_guard(instr(12), Some(prefix_guard.clone()));
        let root = solver.start_transaction();
        let left = solver.new_logical_arm(None);
        let right = solver.new_logical_arm(None);
        for guard in [&outer, &middle, &inner] {
            solver.start_transaction_with_guard(Some(guard.clone()));
        }
        solver.with_logical_arm(left, |solver| solver.add_event(instr(21)));
        for _ in 0..3 {
            solver.commit_transaction();
        }
        solver.with_logical_arm(left, |solver| solver.add_event(instr(22)));
        solver.with_logical_arm(right, |solver| solver.add_event(instr(31)));
        let [first, second] =
            [left, right].map(|arm| solver.with_logical_arm(arm, |solver| solver.freeze_arm_error(arm, None).0));
        solver.rollback_transaction(root);

        let mut plan = TracePlan::default();
        let [first, second] = [&first, &second].map(|point| plan.capture(point));
        let fixture = include_bytes!("../../../tests/path_cache_golden/segments-v12.bin");
        assert_eq!(bincode::serialize(&("v12", plan.segments().collect::<Vec<_>>())).unwrap(), fixture);

        let (batch, segments): (String, Vec<LinkedSegment<B64>>) =
            bincode::DefaultOptions::new().with_fixint_encoding().reject_trailing_bytes().deserialize(fixture).unwrap();
        assert_eq!(batch, "v12");
        assert!(matches!(segments[0].head_prefix, Some(HeadPrefix::Define(_))));
        assert_eq!(segments[1].head_prefix, Some(HeadPrefix::Reference(0)));
        let reader = TraceReader::from_linked(&segments);
        let [first, second] = [first, second].map(|point| reader.restore(&point));
        let [first, second] = [&first, &second].map(|point| point.trace().as_ref().unwrap());
        assert!(Arc::ptr_eq(first.path_cache_head().2.unwrap(), second.path_cache_head().2.unwrap()));
        let guarded_instructions = |trace: &Trace<B64>| {
            trace
                .events_with_guards_rev()
                .filter_map(|(event, guard)| match event {
                    Event::Instr(Val::I64(id)) => Some((*id, guard.cloned())),
                    Event::Smt(smt::smtlib::Def::DeclareConst(_, Ty::Bool), ..) if guard.is_none() => None,
                    _ => panic!("夹具只含指令事件和无守卫的布尔声明"),
                })
                .collect::<Vec<_>>()
        };
        let local_guard = And(Box::new(outer), Box::new(And(Box::new(middle), Box::new(inner))));
        assert_eq!(
            guarded_instructions(first),
            [(22, None), (21, Some(local_guard)), (12, Some(prefix_guard.clone())), (11, None)]
        );
        assert_eq!(guarded_instructions(second), [(31, None), (12, Some(prefix_guard)), (11, None)]);
    }
}
