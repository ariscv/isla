//! 场景取证使用的控制图。只保留已交付路径可追溯的指令与汇合。
use super::{stats::instr_source_loc, LocalFrame};
use crate::ir::{Instr, Loc, Name, HAVE_EXCEPTION, RETURN, THROW_LOCATION};
use crate::smt::{Sym, SymRemap};
use crate::source_loc::SourceLoc;
use serde::Serialize;
use std::collections::{BTreeSet, HashMap};
use std::sync::{Arc, Mutex};

#[derive(Clone)]
pub(super) struct ControlObservation {
    nodes: Arc<Mutex<Vec<ControlNode>>>,
    tail: usize,
    selectors: Arc<HashMap<usize, Sym>>,
}

#[derive(Clone, Copy, Serialize)]
pub struct ControlNode {
    pub id: usize,
    pub parents: [Option<usize>; 2],
    #[serde(skip)]
    pub function: Name,
    pub depth: usize,
    pub pc: usize,
    pub location: Option<SourceLoc>,
    pub kind: &'static str,
    pub target: Option<usize>,
}

impl ControlObservation {
    fn append(&mut self, mut node: ControlNode) {
        let mut nodes = self.nodes.lock().unwrap();
        node.id = nodes.len();
        self.tail = node.id;
        nodes.push(node);
    }

    /// 派发时预选的片只提供执行入口。交付时沿用组织者实际展开的控制前缀。
    pub(super) fn rebase_slice(&mut self, entry: &Self, local: &Self, mapped: &mut HashMap<usize, usize>) {
        assert!(Arc::ptr_eq(&self.nodes, &entry.nodes) && Arc::ptr_eq(&self.nodes, &local.nodes));
        assert_eq!(*mapped.entry(entry.tail).or_insert(local.tail), local.tail);
        let mut nodes = self.nodes.lock().unwrap();
        let mut suffix = BTreeSet::new();
        let mut pending = vec![self.tail];
        while let Some(id) = pending.pop() {
            if !mapped.contains_key(&id) && suffix.insert(id) {
                assert!(id > entry.tail, "远端循环片的控制图必须继承派发入口");
                pending.extend(nodes[id].parents.iter().flatten().copied());
            }
        }
        for id in suffix {
            let mut node = nodes[id];
            node.id = nodes.len();
            node.parents = node.parents.map(|parent| parent.map(|parent| mapped[&parent]));
            mapped.insert(id, node.id);
            nodes.push(node);
        }
        let mut selectors = local.selectors.clone();
        for (&id, &selector) in self.selectors.iter().filter(|(id, _)| **id > entry.tail) {
            Arc::make_mut(&mut selectors).insert(mapped[&id], selector);
        }
        self.selectors = selectors;
        self.tail = mapped[&self.tail];
    }
}

impl<B> LocalFrame<'_, B> {
    fn control_node(&self, kind: &'static str) -> ControlNode {
        ControlNode {
            id: 0,
            parents: [self.control_observation.as_ref().map(|flow| flow.tail), None],
            function: self.function_name,
            depth: self.backtrace.len(),
            pc: self.pc,
            location: self.instrs.get(self.pc).and_then(instr_source_loc),
            kind,
            target: None,
        }
    }

    pub fn enable_control_observation(&mut self) {
        assert!(self.control_observation.is_none(), "交付任务的控制观测只能初始化一次");
        self.control_observation = Some(ControlObservation {
            nodes: Arc::new(Mutex::new(vec![self.control_node("entry")])),
            tail: 0,
            selectors: Arc::default(),
        });
    }

    pub(super) fn observe_control_step(&mut self) {
        if self.control_observation.is_none() {
            return;
        }
        let mut node = self.control_node("step");
        match &self.instrs[self.pc] {
            Instr::Jump(_, target, _) => {
                node.kind = "jump";
                node.target = Some(*target);
            }
            Instr::Goto(target) => {
                node.kind = "goto";
                node.target = Some(*target);
                if self.pc > 0 && matches!(self.instrs.get(*target), Some(Instr::End)) {
                    if let Instr::Copy(Loc::Id(RETURN), _, location) = &self.instrs[self.pc - 1] {
                        if location.is_unknown() {
                            node.kind = "ret";
                            node.location = Some(*location);
                        }
                    }
                }
            }
            Instr::End => node.kind = "end",
            Instr::Arbitrary => node.kind = "arbitrary",
            Instr::Copy(Loc::Id(THROW_LOCATION), _, _) => node.kind = "throw",
            Instr::Copy(Loc::Id(HAVE_EXCEPTION), crate::ir::Exp::Bool(false), _) => node.kind = "catch",
            Instr::Exit(..) => node.kind = "exit",
            _ => (),
        }
        self.control_observation.as_mut().unwrap().append(node);
    }

    pub(super) fn observe_control_arm(&mut self, base: &Self) {
        if self.control_observation.is_none() {
            return;
        }
        let mut node = base.control_node("arm");
        node.target = Some(self.pc);
        self.control_observation.as_mut().unwrap().append(node);
    }

    pub(super) fn observe_control_join(&mut self, left: &Self, right: &Self, selector: Sym) {
        let Some(left) = &left.control_observation else {
            assert!(right.control_observation.is_none());
            return;
        };
        let right = right.control_observation.as_ref().expect("参与观测的汇合必须保留两侧控制端");
        assert!(Arc::ptr_eq(&left.nodes, &right.nodes));
        let mut node = self.control_node("join");
        node.parents = [Some(left.tail), Some(right.tail)];
        let mut joined = left.clone();
        joined.append(node);
        let selectors = Arc::make_mut(&mut joined.selectors);
        for (&id, &condition) in right.selectors.iter() {
            assert_eq!(*selectors.entry(id).or_insert(condition), condition, "同一控制汇合的选择条件必须一致");
        }
        assert!(selectors.insert(joined.tail, selector).is_none());
        self.control_observation = Some(joined);
    }

    pub(super) fn remap_control_selectors(&mut self, remap: &SymRemap) {
        if let Some(observation) = &mut self.control_observation {
            for selector in Arc::make_mut(&mut observation.selectors).values_mut() {
                *selector = remap.get(*selector);
            }
        }
    }

    pub fn control_nodes(&self) -> Option<Vec<(ControlNode, Option<Sym>)>> {
        let flow = self.control_observation.as_ref()?;
        let nodes = flow.nodes.lock().unwrap();
        let mut ancestry = BTreeSet::new();
        let mut pending = vec![flow.tail];
        while let Some(id) = pending.pop() {
            if ancestry.insert(id) {
                pending.extend(nodes[id].parents.iter().flatten().copied());
            }
        }
        Some(ancestry.into_iter().map(|id| (nodes[id], flow.selectors.get(&id).copied())).collect())
    }
}
