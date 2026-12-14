//! 函数内区域的纯静态分析，不调用解释器或 SMT 求解器。
//!
//! 图中的 pc 均指原始指令序列。虚拟出口用 [`RegionPoint::FunctionExit`]
//! 表示，绝不作为真实指令交给调用者。调用形态的 Sail exit 没有固定的
//! `Name`，分析未经规范化的 IR 时须通过 [`RegionOptions::terminal_calls`]
//! 传入相应名字；解析后的 `Exit`、match failure 和断言失败直接识别。
//!
//! 区域只说明控制流结构；它不证明调用纯度、没有递归或没有内存副作用。

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::{Arc, OnceLock};

use petgraph::algo::dominators::{simple_fast, Dominators};
use petgraph::graph::{Graph, NodeIndex};
use petgraph::visit::{EdgeRef, Reversed};
use petgraph::Direction;

use super::ssa::{Edge, Terminator, CFG};
use super::{Exp, Instr, LabeledInstr, Loc, Name, Op, RESET_REGISTERS, RETURN, SAIL_ASSERT};
use crate::bitvector::BV;
use crate::primop;

mod constants;
pub(crate) use constants::known_boolean;
pub(crate) mod loop_control;
mod poison_slots;
pub(crate) use poison_slots::SlotProjection;

#[cfg(test)]
mod constant_liveness_tests;

/// 区域边界或 CFG 后继；函数出口独立于任何 pc。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RegionPoint {
    Instruction(usize),
    FunctionExit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EdgeKind {
    Jump(bool),
    Goto,
    Continue,
    Terminate,
    AssertionFailure,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegionKind {
    Reconvergent,
    /// 两臂在统一出口汇合；可能包含返回、Arbitrary 或异常终止。
    /// 执行层仍须检查终止原因是否允许合并。
    FunctionReturn,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    pub branch_pc: usize,
    /// 已完成边界校验的含回边区域；执行层必须使用共享推演预算。
    pub has_back_edge: bool,
    pub join: RegionPoint,
    /// 入口 Jump 与 join 均不包含在内，按原始 pc 排序。
    pub nodes: BTreeSet<usize>,
    pub kind: RegionKind,
    /// 区域内 Decl/Init 且区域离开后不再用到槽位的名字，可在提交处丢弃。
    pub local_variables: BTreeSet<Name>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegionRejection {
    NotJump,
    ExceptionCheck,
    NoJoin,
    HasBackEdge,
    ExitsRegion { from: usize, to: RegionPoint },
}

/// `None` 保留异常边，供诊断和对比使用。`Some(name)` 按边的极性剔除。
#[derive(Clone, Copy, Debug, Default)]
pub struct RegionOptions<'a> {
    /// 仅供有预算和完整回滚的执行器使用；默认仍拒绝回边。
    pub bounded_loops: bool,
    /// 仅区域查询启用：计算正常完成路径的汇合点，断言失败作为死端。
    pub filter_assertion_failures: bool,
    /// 在 Decl/Init 处截断槽位活跃性；默认保留旧的保守分析。
    pub recreated_slot_liveness: bool,
    pub have_exception: Option<Name>,
    /// 原始 Call 形式的无返回函数（包括 Sail exit），由调用者解析名字。
    pub terminal_calls: &'a [Name],
}

/// 统一出口的指令级 CFG。结构边来自 SSA CFG，边界保留 Jump 的真/落空极性。
///
/// SSA CFG 的字段和后继均公开，但变量枚举方法仅供其模块内部使用。
/// 本模块复用 `Exp::collect_ids` 枚举表达式读取，再补充子位置与地址逃逸。
/// SSA CFG 不接受 PrimopReset，也不识别调用形态的终止；仅在建图副本中
/// 把它们规范化，原始指令始终用于变量分析。
pub struct RegionCfg {
    graph: Graph<RegionPoint, EdgeKind>,
    pcs: Vec<NodeIndex>,
    exit: NodeIndex,
    postdominators: Dominators<NodeIndex>,
    declarations: HashMap<Name, BTreeSet<usize>>,
    jump_pcs: HashSet<usize>,
    exception_pcs: HashSet<usize>,
    assertion_dead_ends: HashSet<usize>,
    assertion_tails: HashSet<usize>,
}

pub(crate) fn exception_polarity(exp: &Exp<Name>, name: Name) -> Option<bool> {
    match exp {
        Exp::Id(id) if *id == name => Some(true),
        Exp::Call(Op::Not, args) if matches!(args.as_slice(), [Exp::Id(id)] if *id == name) => Some(false),
        _ => None,
    }
}

/// 只接受调用者已经证明可读取的值，排除引用逃逸和新建的任意值。
pub(crate) fn expression_reads_values(exp: &Exp<Name>, readable: &HashSet<Name>) -> bool {
    match exp {
        Exp::Id(name) => readable.contains(name),
        Exp::Ref(_) | Exp::Undefined(_) => false,
        Exp::Field(exp, _) | Exp::Kind(_, exp) | Exp::Unwrap(_, exp) => expression_reads_values(exp, readable),
        Exp::Call(_, args) => args.iter().all(|arg| expression_reads_values(arg, readable)),
        Exp::Struct(_, fields) => fields.iter().all(|(_, exp)| expression_reads_values(exp, readable)),
        _ => true,
    }
}

fn assertion_condition<B: BV>(instr: &Instr<Name, B>) -> Option<&Exp<Name>> {
    match instr {
        Instr::Call(_, _, name, args, _) if *name == SAIL_ASSERT => {
            assert_eq!(args.len(), 2, "断言必须有条件和消息两个参数");
            Some(&args[0])
        }
        Instr::PrimopBinary(_, f, condition, _, _)
            if [primop::optimistic_assert::<B> as primop::Binary<B>, primop::pessimistic_assert::<B>]
                .into_iter()
                .any(|assertion| std::ptr::fn_addr_eq(assertion, *f)) =>
        {
            Some(condition)
        }
        _ => None,
    }
}

impl RegionCfg {
    /// 只剔除完整CFG上已证明恒定的分支边；原始指令和pc保持不变。
    pub(crate) fn retain_constant_branches(&mut self, branches: &HashMap<usize, bool>) {
        self.graph.retain_edges(|graph, edge| {
            let (source, _) = graph.edge_endpoints(edge).unwrap();
            match (graph[source], graph[edge]) {
                (RegionPoint::Instruction(pc), EdgeKind::Jump(polarity)) => {
                    branches.get(&pc).map_or(true, |value| *value == polarity)
                }
                _ => true,
            }
        });
        self.postdominators = simple_fast(Reversed(&self.graph), self.exit);
    }

    pub fn new<B: BV>(instrs: &[Instr<Name, B>], options: RegionOptions<'_>) -> Self {
        let len = instrs.len();
        // 每条指令带标签：复用 SSA 的基本块切分、跳转目标解析和后继构造，
        // 同时使每个块对应一个原始 pc。尾部补 End，保留空函数和尾部非终止指令。
        let mut failure_pcs = HashSet::new();
        let mut assertion_dead_ends = HashSet::new();
        let mut jump_pcs = HashSet::new();
        let mut exception_pcs = HashSet::new();
        let mut normalized = Vec::with_capacity(len + 1);
        for (pc, instr) in instrs.iter().enumerate() {
            let assertion = assertion_condition(instr);
            match instr {
                Instr::Goto(target) | Instr::Jump(_, target, _) => {
                    assert!(*target <= len, "跳转目标超出函数：{} → {}", pc, target)
                }
                _ => (),
            }
            match instr {
                Instr::Jump(condition, _, _) => {
                    jump_pcs.insert(pc);
                    if options.have_exception.and_then(|name| exception_polarity(condition, name)).is_some() {
                        exception_pcs.insert(pc);
                    }
                }
                _ => (),
            }
            if let Some(condition) = assertion {
                if !matches!(condition, Exp::Bool(true)) {
                    failure_pcs.insert(pc);
                }
            }
            let normalized_instr = match instr {
                Instr::Call(_, _, name, _, info) if options.terminal_calls.contains(name) => {
                    Instr::Exit(super::ExitCause::Explicit, *info)
                }
                Instr::Call(_, _, _, _, info) | Instr::PrimopBinary(_, _, _, _, info)
                    if matches!(assertion, Some(Exp::Bool(false))) =>
                {
                    Instr::Exit(super::ExitCause::AssertionFailure, *info)
                }
                Instr::PrimopReset(loc, .., info) => Instr::Copy(loc.clone(), Exp::Unit, *info),
                _ => instr.clone(),
            };
            if matches!(normalized_instr, Instr::Exit(super::ExitCause::AssertionFailure, _)) {
                assertion_dead_ends.insert(pc);
            }
            normalized.push(LabeledInstr::Labeled(pc, normalized_instr));
        }
        normalized.push(LabeledInstr::Labeled(len, Instr::End));
        let cfg = CFG::new(&normalized);
        assert_eq!(cfg.graph.node_count(), len + 1, "SSA CFG 必须保留所有指令标签");
        let mut declarations: HashMap<Name, BTreeSet<usize>> = HashMap::new();
        for ix in cfg.graph.node_indices() {
            let block = &cfg.graph[ix];
            for instr in &block.instrs {
                if let Some(name) = instr.declares() {
                    declarations.entry(name).or_default().insert(block.label.expect("指令基本块必须有标签"));
                }
            }
        }
        let mut graph = Graph::new();
        let pcs: Vec<_> = (0..len).map(|pc| graph.add_node(RegionPoint::Instruction(pc))).collect();
        let exit = graph.add_node(RegionPoint::FunctionExit);
        let indices: Vec<_> = cfg
            .graph
            .node_indices()
            .map(|ix| {
                let label = cfg.graph[ix].label.expect("指令基本块必须有标签");
                if label == len {
                    exit
                } else {
                    pcs[label]
                }
            })
            .collect();
        for edge in cfg.graph.edge_references() {
            let source = indices[edge.source().index()];
            let target = indices[edge.target().index()];
            let kind = match edge.weight().1 {
                Edge::Jump(polarity) => {
                    let RegionPoint::Instruction(pc) = graph[source] else { panic!("虚拟出口不能跳转") };
                    let Instr::Jump(condition, _, _) = &instrs[pc] else { panic!("Jump 边必须来自 Jump") };
                    if options.have_exception.and_then(|name| exception_polarity(condition, name)) == Some(polarity) {
                        continue;
                    }
                    EdgeKind::Jump(polarity)
                }
                Edge::Goto => EdgeKind::Goto,
                Edge::Continue => EdgeKind::Continue,
                Edge::MultiJump(_) => panic!("原始指令不能生成 MultiJump"),
            };
            graph.add_edge(source, target, kind);
        }
        for ix in cfg.graph.node_indices() {
            let source = indices[ix.index()];
            if source != exit
                && matches!(cfg.graph[ix].terminator, Terminator::End | Terminator::Arbitrary | Terminator::Exit(..))
            {
                if options.filter_assertion_failures
                    && matches!(graph[source], RegionPoint::Instruction(pc) if assertion_dead_ends.contains(&pc))
                {
                    continue;
                }
                graph.add_edge(source, exit, EdgeKind::Terminate);
            }
        }
        for pc in failure_pcs.into_iter().filter(|_| !options.filter_assertion_failures) {
            if !graph.contains_edge(pcs[pc], exit) {
                graph.add_edge(pcs[pc], exit, EdgeKind::AssertionFailure);
            }
        }
        // 只允许无法到达正常出口、但可到达断言失败的尾部进入区域闭包。
        // 没有任何出口的循环仍保持 NoJoin；尾部中的环由 validate_region 拒绝。
        let mut assertion_tails = HashSet::new();
        if options.filter_assertion_failures {
            let mut pending: Vec<_> = assertion_dead_ends.iter().map(|pc| pcs[*pc]).collect();
            while let Some(ix) = pending.pop() {
                let RegionPoint::Instruction(pc) = graph[ix] else { panic!("虚拟出口不能通向断言失败") };
                if assertion_tails.insert(pc) {
                    pending.extend(graph.neighbors_directed(ix, Direction::Incoming));
                }
            }
        }
        let postdominators = simple_fast(Reversed(&graph), exit);
        Self {
            graph,
            pcs,
            exit,
            postdominators,
            declarations,
            jump_pcs,
            exception_pcs,
            assertion_dead_ends,
            assertion_tails,
        }
    }

    pub fn instruction_count(&self) -> usize {
        self.pcs.len()
    }

    /// 返回的边保留极性，即使真边与落空边指向同一节点也不合并。
    pub fn successors(&self, pc: usize) -> impl Iterator<Item = (RegionPoint, EdgeKind)> + '_ {
        self.graph.edges(self.pcs[pc]).map(|edge| (self.graph[edge.target()], *edge.weight()))
    }

    pub(crate) fn predecessors(&self, pc: usize) -> impl Iterator<Item = usize> + '_ {
        self.graph.neighbors_directed(self.pcs[pc], Direction::Incoming).map(|node| {
            let RegionPoint::Instruction(pc) = self.graph[node] else { unreachable!() };
            pc
        })
    }

    /// 每个支配回边源的循环头及其自然循环；不可约环没有唯一的支配入口。
    pub(crate) fn natural_loops(&self) -> impl Iterator<Item = (usize, BTreeSet<usize>, Vec<usize>)> + '_ {
        let mut loops = BTreeMap::<usize, (BTreeSet<usize>, Vec<usize>)>::new();
        if let Some(entry) = self.pcs.first() {
            let forward = simple_fast(&self.graph, *entry);
            for edge in self.graph.edge_references() {
                let (source, header) = (edge.source(), edge.target());
                let (RegionPoint::Instruction(latch_pc), RegionPoint::Instruction(header_pc)) =
                    (self.graph[source], self.graph[header])
                else {
                    continue;
                };
                if !forward.dominators(source).is_some_and(|mut nodes| nodes.any(|n| n == header)) {
                    continue;
                }
                let (body, latches) = loops.entry(header_pc).or_default();
                latches.push(latch_pc);
                body.insert(header_pc);
                let mut pending = vec![source];
                while let Some(node) = pending.pop() {
                    let RegionPoint::Instruction(pc) = self.graph[node] else { unreachable!() };
                    if body.insert(pc) {
                        pending.extend(self.graph.neighbors_directed(node, Direction::Incoming).filter(|pred| {
                            forward.dominators(*pred).is_some_and(|mut nodes| nodes.any(|n| n == header))
                        }));
                    }
                }
            }
        }
        loops.into_iter().map(|(header, (body, latches))| (header, body, latches))
    }

    /// 在完整 CFG 上证明每条路径有限终止；normal_return 决定是否允许正常返回。
    /// 两个入口状态分别表示 have_exception 为假/真，不能依赖调用前已有异常。
    /// 从未证明开始反向传播，环和未经证明的递归调用不会自行获得证明。
    pub fn always_terminates<B: BV>(
        &self,
        instrs: &[Instr<Name, B>],
        have_exception: Name,
        terminal_calls: &HashSet<Name>,
        terminating_calls: &HashMap<Name, bool>,
        normal_return: bool,
    ) -> bool {
        assert_eq!(instrs.len(), self.pcs.len(), "终止分析必须使用建图时的指令");
        if instrs.is_empty() {
            return false;
        }
        assert!(self.exception_pcs.is_empty(), "终止证明不能剔除异常边");
        let mut proven = vec![[false; 2]; instrs.len()];
        let mut pending: VecDeque<_> = (0..instrs.len()).rev().collect();
        let mut queued = vec![true; instrs.len()];
        while let Some(pc) = pending.pop_front() {
            queued[pc] = false;
            for exception in [false, true] {
                if proven[pc][exception as usize] {
                    continue;
                }
                let mut next_exception = Some(exception);
                let terminal = match &instrs[pc] {
                    Instr::Exit(..) => Some(true),
                    Instr::End | Instr::Arbitrary => Some(normal_return || exception),
                    Instr::Call(_, _, callee, _, _) if terminal_calls.contains(callee) => Some(true),
                    Instr::Call(_, _, callee, _, _) if terminating_calls.get(callee) == Some(&false) => Some(false),
                    Instr::Call(..) => {
                        // 未知调用可能设置或清除异常，两种后继都必须终止。
                        next_exception = None;
                        None
                    }
                    Instr::Copy(loc, exp, _) if loc.id() == have_exception => {
                        next_exception = if let Exp::Bool(value) = exp { Some(*value) } else { None };
                        None
                    }
                    Instr::Init(name, _, exp, _) if *name == have_exception => {
                        next_exception = if let Exp::Bool(value) = exp { Some(*value) } else { None };
                        None
                    }
                    Instr::Decl(name, ..) | Instr::Monomorphize(name, ..) if *name == have_exception => {
                        next_exception = None;
                        None
                    }
                    Instr::PrimopUnary(loc, ..)
                    | Instr::PrimopBinary(loc, ..)
                    | Instr::PrimopVariadic(loc, ..)
                    | Instr::PrimopReset(loc, ..)
                        if loc.id() == have_exception =>
                    {
                        next_exception = None;
                        None
                    }
                    // 间接赋值可能覆盖异常状态，不能保留先前的证明。
                    Instr::Copy(Loc::Addr(_), ..)
                    | Instr::PrimopUnary(Loc::Addr(_), ..)
                    | Instr::PrimopBinary(Loc::Addr(_), ..)
                    | Instr::PrimopVariadic(Loc::Addr(_), ..)
                    | Instr::PrimopReset(Loc::Addr(_), ..) => {
                        next_exception = None;
                        None
                    }
                    _ => None,
                };
                let succeeds = terminal.unwrap_or_else(|| {
                    let condition = match &instrs[pc] {
                        Instr::Jump(Exp::Bool(value), ..) => Some(*value),
                        Instr::Jump(exp, ..) => {
                            exception_polarity(exp, have_exception)
                                .map(|positive| if positive { exception } else { !exception })
                        }
                        _ => None,
                    };
                    self.successors(pc).all(|(target, kind)| {
                        if matches!(kind, EdgeKind::Jump(polarity) if condition.is_some_and(|value| value != polarity))
                        {
                            return true;
                        }
                        match target {
                            RegionPoint::Instruction(next) => next_exception
                                .map_or(proven[next] == [true, true], |value| proven[next][value as usize]),
                            // 除已单独处理的 End/Arbitrary 外，虚拟出口来自断言失败等终止。
                            RegionPoint::FunctionExit => {
                                matches!(kind, EdgeKind::AssertionFailure | EdgeKind::Terminate)
                            }
                        }
                    })
                });
                if succeeds {
                    proven[pc][exception as usize] = true;
                    for predecessor in self.graph.neighbors_directed(self.pcs[pc], Direction::Incoming) {
                        let RegionPoint::Instruction(previous) = self.graph[predecessor] else {
                            panic!("虚拟出口不能有出边")
                        };
                        if !queued[previous] {
                            queued[previous] = true;
                            pending.push_back(previous);
                        }
                    }
                }
            }
        }
        proven[0] == [true, true]
    }

    /// 从函数入口可达的真实指令；终止调用后的指令不会进入传递效应上界。
    pub fn reachable_instructions(&self) -> BTreeSet<usize> {
        self.reachable_from(0)
    }

    pub(crate) fn reachable_from(&self, start: usize) -> BTreeSet<usize> {
        let mut reachable = BTreeSet::new();
        let mut pending = vec![RegionPoint::Instruction(start)];
        while let Some(RegionPoint::Instruction(pc)) = pending.pop() {
            if pc < self.pcs.len() && reachable.insert(pc) {
                pending.extend(self.successors(pc).filter_map(|(point, _)| match point {
                    RegionPoint::Instruction(_) => Some(point),
                    RegionPoint::FunctionExit => None,
                }));
            }
        }
        reachable
    }

    pub(crate) fn topological_order(&self, pcs: &BTreeSet<usize>) -> Option<Vec<usize>> {
        let mut graph = petgraph::graph::DiGraph::new();
        let nodes: BTreeMap<_, _> = pcs.iter().map(|&pc| (pc, graph.add_node(pc))).collect();
        for (&pc, &node) in &nodes {
            for (point, _) in self.successors(pc) {
                if let RegionPoint::Instruction(target) = point {
                    if let Some(&successor) = nodes.get(&target) {
                        graph.add_edge(node, successor, ());
                    }
                }
            }
        }
        Some(petgraph::algo::toposort(&graph, None).ok()?.into_iter().map(|node| graph[node]).collect())
    }

    pub fn immediate_postdominator(&self, pc: usize) -> Result<RegionPoint, RegionRejection> {
        self.postdominators.immediate_dominator(self.pcs[pc]).map(|ix| self.graph[ix]).ok_or(RegionRejection::NoJoin)
    }

    /// 两臂都可到达的第一个内部延续。绕过此处的路径仍须完成原区域。
    fn common_continuation(&self, region: &Region) -> Option<usize> {
        let mut successors = self.successors(region.branch_pc).map(|(target, _)| target);
        let (left, right) = (successors.next()?, successors.next()?);
        assert!(successors.next().is_none(), "Jump 只有两个后继");
        let mut reach = HashMap::new();
        for (entry, side) in [(left, 1), (right, 2)] {
            let mut pending = vec![entry];
            while let Some(point) = pending.pop() {
                let RegionPoint::Instruction(pc) = point else { continue };
                if !region.nodes.contains(&pc) {
                    continue;
                }
                let mask = reach.entry(pc).or_insert(0);
                if *mask & side == 0 {
                    *mask |= side;
                    pending.extend(self.successors(pc).map(|(target, _)| target));
                }
            }
        }
        if region.has_back_edge && !self.predecessors(region.branch_pc).any(|pc| reach.get(&pc) == Some(&3)) {
            return None;
        }
        region.nodes.iter().copied().find(|pc| {
            reach.get(pc) == Some(&3)
                && !self.graph.neighbors_directed(self.pcs[*pc], Direction::Incoming).any(|pred| {
                    matches!(self.graph[pred], RegionPoint::Instruction(previous) if reach.get(&previous) == Some(&3))
                })
        })
    }

    /// 找出绕过共享尾段的正常返回或真正的终止边。
    fn ordinary_return_bypass<B: BV>(
        &self,
        region: &Region,
        continuation: usize,
        instrs: &[Instr<Name, B>],
        allow_terminal: bool,
    ) -> bool {
        let mut pending = vec![region.branch_pc];
        let mut visited = HashSet::new();
        let mut early_return = false;
        while let Some(pc) = pending.pop() {
            if pc == continuation || !visited.insert(pc) {
                continue;
            }
            if matches!(instrs[pc], Instr::End) {
                early_return = true;
                continue;
            }
            let mut successors = self.successors(pc).peekable();
            if successors.peek().is_none() {
                return false;
            }
            for (target, kind) in successors {
                match target {
                    RegionPoint::Instruction(next) => pending.push(next),
                    RegionPoint::FunctionExit if kind == EdgeKind::Terminate && allow_terminal => early_return = true,
                    RegionPoint::FunctionExit => return false,
                }
            }
        }
        early_return && (!region.has_back_edge || self.topological_order(&visited.into_iter().collect()).is_some())
    }

    /// 校验候选节点集的所有出边与无环性，可用于审计外部提供的区域边界。
    /// 自动求得的可达闭包天然对后继闭合；手工边界则可能返回 ExitsRegion。
    /// pc 越界或把入口/join 放入节点集属于调用者违反不变量，直接 panic。
    pub fn validate_region(
        &self,
        branch_pc: usize,
        join: RegionPoint,
        nodes: &BTreeSet<usize>,
    ) -> Result<(), RegionRejection> {
        assert!(branch_pc < self.pcs.len(), "区域入口 pc 越界");
        if !self.jump_pcs.contains(&branch_pc) {
            return Err(RegionRejection::NotJump);
        }
        assert!(!nodes.contains(&branch_pc), "区域不包含入口 Jump");
        if let RegionPoint::Instruction(pc) = join {
            assert!(pc < self.pcs.len() && pc != branch_pc && !nodes.contains(&pc), "join 必须在区域外");
        }
        for pc in nodes.iter().copied().chain([branch_pc]) {
            if self.successors(pc).next().is_none() && !self.assertion_dead_ends.contains(&pc) {
                return Err(RegionRejection::NoJoin);
            }
            for (to, _) in self.successors(pc) {
                if to == join {
                    continue;
                }
                if let RegionPoint::Instruction(target) = to {
                    if target == branch_pc || nodes.contains(&target) {
                        continue;
                    }
                }
                return Err(RegionRejection::ExitsRegion { from: pc, to });
            }
        }
        // 显式栈的三色 DFS：灰色节点恰是当前路径的祖先。
        // 把入口也纳入子图，捕获自环、不可约环及返回入口的边。
        let mut colors: HashMap<usize, u8> = nodes.iter().copied().chain([branch_pc]).map(|pc| (pc, 0)).collect();
        for root in nodes.iter().copied().chain([branch_pc]) {
            if colors[&root] != 0 {
                continue;
            }
            let mut pending = vec![(root, false)];
            while let Some((pc, finished)) = pending.pop() {
                if finished {
                    *colors.get_mut(&pc).unwrap() = 2;
                    continue;
                }
                match colors[&pc] {
                    1 => return Err(RegionRejection::HasBackEdge),
                    2 => continue,
                    0 => (),
                    _ => unreachable!(),
                }
                *colors.get_mut(&pc).unwrap() = 1;
                pending.push((pc, true));
                for (to, _) in self.successors(pc) {
                    if to == join {
                        continue;
                    }
                    let RegionPoint::Instruction(target) = to else { unreachable!() };
                    pending.push((target, false));
                }
            }
        }
        Ok(())
    }
}

struct FunctionAnalysis {
    cfg: RegionCfg,
    full_cfg: RegionCfg,
    future_reads: Vec<HashSet<Name>>,
    reset_reachable: Vec<bool>,
    address_taken: HashSet<Name>,
    comparison_consumers: HashMap<usize, ComparisonConsumer>,
    loop_controls: OnceLock<Arc<[loop_control::Site]>>,
}

struct ComparisonConsumer {
    pc: usize,
    direct_jump: bool,
    entry_locals: HashMap<Name, bool>,
}

#[derive(Clone, Copy)]
enum ComparisonSlot {
    Boolean,
    Other,
    Entry(Name),
}

/// 调用者持有的函数缓存。借用不可变指令序列，避免函数改写后复用陈旧结果。
/// CFG、后支配树及活跃性在首次查询时计算；每个 Jump 的结果（含拒绝）单独缓存。
pub struct FunctionRegions<B> {
    // 拥有函数指令副本，使 SharedState 的并发缓存不引入生命周期不变性。
    instrs: Arc<[Instr<Name, B>]>,
    have_exception: Option<Name>,
    filter_assertion_failures: bool,
    recreated_slot_liveness: bool,
    bounded_loops: bool,
    terminal_calls: Vec<Name>,
    constant_returns: Option<HashMap<Name, bool>>,
    analysis: OnceLock<FunctionAnalysis>,
    regions: HashMap<usize, Result<Arc<Region>, RegionRejection>>,
    normal_continuations: HashMap<(usize, bool), Option<usize>>,
    reference_writes: BTreeMap<usize, Name>,
    reference_regions: HashMap<usize, Arc<Region>>,
}

/// 显式表达式、目的槽和隐式读取，供槽位与当前内容的分析共用。
/// 返回指令的显式读操作数、写位置和隐式读操作数。
pub fn instruction_operands<B>(instr: &Instr<Name, B>) -> (Vec<&Exp<Name>>, Option<&Loc<Name>>, Option<Name>) {
    let mut expressions = Vec::new();
    let mut destination = None;
    let mut implicit_read = None;
    match instr {
        Instr::Decl(..) => (),
        Instr::Init(_, _, exp, _) | Instr::Jump(exp, _, _) => expressions.push(exp),
        Instr::Copy(loc, exp, _) | Instr::PrimopUnary(loc, _, exp, _) => {
            destination = Some(loc);
            expressions.push(exp);
        }
        Instr::Call(loc, _, _, args, _) | Instr::PrimopVariadic(loc, _, args, _) => {
            destination = Some(loc);
            expressions.extend(args);
        }
        Instr::PrimopBinary(loc, _, lhs, rhs, _) => {
            destination = Some(loc);
            expressions.extend([lhs, rhs]);
        }
        Instr::PrimopReset(loc, ..) => destination = Some(loc),
        Instr::Monomorphize(name, _, _) => {
            implicit_read = Some(*name);
        }
        Instr::End => {
            implicit_read = Some(RETURN);
        }
        Instr::Goto(_) | Instr::Exit(..) | Instr::Arbitrary => (),
    }
    (expressions, destination, implicit_read)
}

fn boolean_guard_operand(exp: &Exp<Name>, boolean: &mut impl FnMut(Name) -> bool) -> bool {
    match exp {
        Exp::Id(name) => boolean(*name),
        Exp::Bool(_) => true,
        Exp::Call(Op::Not, args) if args.len() == 1 => boolean_guard_operand(&args[0], boolean),
        Exp::Call(Op::And | Op::Or, args) if args.len() == 2 => {
            args.iter().all(|arg| boolean_guard_operand(arg, boolean))
        }
        _ => false,
    }
}

impl<B: BV> FunctionRegions<B> {
    pub fn new(instrs: &[Instr<Name, B>], have_exception: Name) -> Self {
        Self::with_options(
            instrs,
            RegionOptions {
                bounded_loops: false,
                filter_assertion_failures: false,
                recreated_slot_liveness: false,
                have_exception: Some(have_exception),
                terminal_calls: &[],
            },
        )
    }

    pub fn with_options(instrs: &[Instr<Name, B>], options: RegionOptions<'_>) -> Self {
        Self {
            instrs: Arc::from(instrs),
            have_exception: options.have_exception,
            filter_assertion_failures: options.filter_assertion_failures,
            recreated_slot_liveness: options.recreated_slot_liveness,
            bounded_loops: options.bounded_loops,
            terminal_calls: options.terminal_calls.to_vec(),
            constant_returns: None,
            analysis: OnceLock::new(),
            regions: HashMap::new(),
            normal_continuations: HashMap::new(),
            reference_writes: BTreeMap::new(),
            reference_regions: HashMap::new(),
        }
    }

    /// 常量摘要来自配置改写后的确切函数体，不从运行态或函数名推断。
    pub(crate) fn with_constant_returns(mut self, constants: HashMap<Name, bool>) -> Self {
        assert!(!self.is_initialized(), "常量摘要必须在CFG初始化前安装");
        self.constant_returns = Some(constants);
        self
    }

    pub fn is_initialized(&self) -> bool {
        self.analysis.get().is_some()
    }
    pub fn cached_regions(&self) -> usize {
        self.regions.len()
    }
    pub fn cfg(&self) -> &RegionCfg {
        &self.analysis().cfg
    }

    /// 当前槽在后续指令中不再使用，也未通过地址逃逸。
    pub(crate) fn slot_unused_at(&self, pc: usize, name: Name) -> bool {
        assert!(self.recreated_slot_liveness, "必须计入普通赋值对现有槽位的使用");
        self.reference_unused(pc, name)
    }

    /// 仅接受比较赋值后沿直线运行到唯一读者的本地布尔槽。
    pub(crate) fn comparison_jump(&self, pc: usize, name: Name) -> Option<usize> {
        let analysis = self.analysis();
        let consumer = analysis.comparison_consumers.get(&pc)?;
        let declarations = analysis.full_cfg.declarations.get(&name)?;
        (consumer.direct_jump && declarations.len() == 1 && declarations.first()? < &pc).then_some(consumer.pc)
    }

    /// 静态链按 PC 缓存。运行时只检查链入口需要的本地槽位及布尔类型。
    pub(crate) fn comparison_consumer(&self, pc: usize, active_local: impl Fn(Name) -> Option<bool>) -> Option<usize> {
        let consumer = self.analysis().comparison_consumers.get(&pc)?;
        consumer
            .entry_locals
            .iter()
            .all(|(name, boolean)| active_local(*name).is_some_and(|is_boolean| !boolean || is_boolean))
            .then_some(consumer.pc)
    }

    /// 沿唯一前驱的直线追踪每个只在一条指令中读取的布尔结果。
    fn analyze_comparison_consumer(
        &self,
        pc: usize,
        mut name: Name,
        cfg: &RegionCfg,
        single_reads: &HashMap<Name, Option<usize>>,
        address_taken: &HashSet<Name>,
        mut sources: HashSet<Name>,
    ) -> Option<ComparisonConsumer> {
        let private = |name| {
            !matches!(name, RETURN | crate::ir::HAVE_EXCEPTION | crate::ir::CURRENT_EXCEPTION)
                && !address_taken.contains(&name)
        };
        if !private(name) {
            return None;
        }
        let mut reader = (*single_reads.get(&name)?)?;
        let mut slots = HashMap::from([(name, ComparisonSlot::Boolean)]);
        let mut entry_locals = HashMap::from([(name, false)]);
        let slot_at = |name, slots: &HashMap<_, _>, entry: &mut HashMap<_, _>| {
            if !private(name) {
                return None;
            }
            Some(slots.get(&name).copied().unwrap_or_else(|| {
                entry.entry(name).or_insert(false);
                ComparisonSlot::Entry(name)
            }))
        };
        let boolean = |exp: &Exp<Name>, slots: &HashMap<_, _>, entry: &mut HashMap<_, _>| {
            boolean_guard_operand(exp, &mut |slot| match slot_at(slot, slots, entry) {
                Some(ComparisonSlot::Boolean) => true,
                Some(ComparisonSlot::Entry(source)) => {
                    entry.insert(source, true);
                    true
                }
                _ => false,
            })
        };
        let operand = |exp: &Exp<Name>, slots: &HashMap<_, _>, entry: &mut HashMap<_, _>| match exp {
            Exp::Id(slot) => slot_at(*slot, slots, entry),
            Exp::Bits(_) | Exp::I64(_) | Exp::I128(_) => Some(ComparisonSlot::Other),
            exp => boolean(exp, slots, entry).then_some(ComparisonSlot::Boolean),
        };
        let mut direct = true;
        for (next, instr) in self.instrs.iter().enumerate().skip(pc + 1) {
            if next > reader || !cfg.predecessors(next).eq(std::iter::once(next - 1)) {
                return None;
            }
            let (destination, kind) = match instr {
                Instr::Jump(exp, target, _)
                    if next == reader && *target > next && boolean(exp, &slots, &mut entry_locals) =>
                {
                    let direct_jump = direct && matches!(exp, Exp::Id(input) if *input == name);
                    return Some(ComparisonConsumer { pc: next, direct_jump, entry_locals });
                }
                Instr::PrimopBinary(_, f, Exp::Id(input), _, _)
                    if next == reader && *input == name && primop::is_assertion(*f) =>
                {
                    return Some(ComparisonConsumer { pc: next, direct_jump: false, entry_locals });
                }
                Instr::Decl(slot, ty, _) if private(*slot) => {
                    let kind =
                        if matches!(ty, super::Ty::Bool) { ComparisonSlot::Boolean } else { ComparisonSlot::Other };
                    (*slot, kind)
                }
                Instr::Init(slot, _, exp, _) if private(*slot) => (*slot, operand(exp, &slots, &mut entry_locals)?),
                Instr::Copy(Loc::Id(slot), exp, _) => {
                    slot_at(*slot, &slots, &mut entry_locals)?;
                    (*slot, operand(exp, &slots, &mut entry_locals)?)
                }
                Instr::PrimopUnary(Loc::Id(slot), f, exp, _)
                    if std::ptr::fn_addr_eq(*f, primop::not_bool::<B> as primop::Unary<B>) =>
                {
                    slot_at(*slot, &slots, &mut entry_locals)?;
                    if !boolean(exp, &slots, &mut entry_locals) {
                        return None;
                    }
                    (*slot, ComparisonSlot::Boolean)
                }
                Instr::PrimopBinary(Loc::Id(slot), f, lhs, rhs, _) => {
                    slot_at(*slot, &slots, &mut entry_locals)?;
                    // Sail 的 neq_bool 展开为 eq_bool 和 not_bool。
                    if [primop::and_bool::<B> as primop::Binary<B>, primop::or_bool::<B>, primop::eq_bool::<B>]
                        .into_iter()
                        .any(|op| std::ptr::fn_addr_eq(*f, op))
                    {
                        if !boolean(lhs, &slots, &mut entry_locals) || !boolean(rhs, &slots, &mut entry_locals) {
                            return None;
                        }
                        if next == reader && std::ptr::fn_addr_eq(*f, primop::eq_bool::<B> as primop::Binary<B>) {
                            lhs.collect_ids(&mut sources);
                            rhs.collect_ids(&mut sources);
                        }
                    } else if next != reader && primop::deferred_comparison(*f).is_some() {
                        operand(lhs, &slots, &mut entry_locals)?;
                        operand(rhs, &slots, &mut entry_locals)?;
                    } else {
                        return None;
                    }
                    (*slot, ComparisonSlot::Boolean)
                }
                _ => return None,
            };
            if destination == name || sources.contains(&destination) {
                return None;
            }
            direct &= matches!(instr, Instr::Decl(..));
            slots.insert(destination, kind);
            if next == reader {
                name = destination;
                reader = (*single_reads.get(&name)?)?;
            }
        }
        None
    }

    fn analysis(&self) -> &FunctionAnalysis {
        self.analysis.get_or_init(|| {
            let mut cfg = RegionCfg::new(
                &self.instrs,
                RegionOptions {
                    bounded_loops: false,
                    filter_assertion_failures: self.filter_assertion_failures,
                    recreated_slot_liveness: self.recreated_slot_liveness,
                    have_exception: self.have_exception,
                    terminal_calls: &self.terminal_calls,
                },
            );
            // 无正常返回的函数仍可能以异常返回并恢复调用者。活跃性保留调用后继和异常边。
            let mut full_cfg = RegionCfg::new(
                &self.instrs,
                RegionOptions {
                    bounded_loops: false,
                    filter_assertion_failures: false,
                    recreated_slot_liveness: false,
                    have_exception: None,
                    terminal_calls: &[],
                },
            );
            let mut reads = vec![HashSet::new(); self.instrs.len() + 1];
            let mut reset_reachable = vec![false; reads.len()];
            let mut address_taken = HashSet::new();
            let mut single_reads = HashMap::new();
            for (pc, instr) in self.instrs.iter().enumerate() {
                // 重置约束和函数假设可按名字读取当前帧中的任意局部槽。
                reset_reachable[pc] = matches!(instr, Instr::Call(_, _, callee, _, _) if *callee == RESET_REGISTERS);
                let (expressions, destination, implicit_read) = instruction_operands(instr);
                reads[pc].extend(implicit_read);
                if let Some(loc) = destination {
                    if matches!(loc, Loc::Field(..) | Loc::Addr(_)) {
                        reads[pc].insert(loc.id());
                    }
                }
                for exp in expressions {
                    exp.collect_ids(&mut reads[pc]);
                    // collect_ids 正确排除类型名/字段名，但不枚举 Ref。
                    // 只要地址可能逃逸，就保留整个函数中对应的局部名字。
                    exp.visit_references(&mut |name| {
                        address_taken.insert(*name);
                        reads[pc].insert(*name);
                    });
                }
                for name in &reads[pc] {
                    single_reads.entry(*name).and_modify(|reader| *reader = None).or_insert(Some(pc));
                }
                // 普通赋值要求已有槽位，但直接覆盖不会读取原值。
                if self.recreated_slot_liveness {
                    reads[pc].extend(destination.map(Loc::id));
                }
            }
            // 常量边裁剪前判定唯一前驱，避免其它 CFG 边进入比较链。
            let mut comparison_consumers = HashMap::new();
            for (pc, instr) in self.instrs.iter().enumerate() {
                if let Instr::PrimopBinary(Loc::Id(name), operation, lhs, rhs, _) = instr {
                    if primop::deferred_comparison(*operation).is_some() {
                        let mut sources = HashSet::new();
                        lhs.collect_ids(&mut sources);
                        rhs.collect_ids(&mut sources);
                        if let Some(consumer) = self.analyze_comparison_consumer(
                            pc,
                            *name,
                            &full_cfg,
                            &single_reads,
                            &address_taken,
                            sources,
                        ) {
                            comparison_consumers.insert(pc, consumer);
                        }
                    }
                }
            }
            if let Some(constants) = &self.constant_returns {
                let branches = full_cfg.constant_branches(&self.instrs, constants);
                cfg.retain_constant_branches(&branches);
                full_cfg.retain_constant_branches(&branches);
            }
            // 槽位活跃性：live_in = 用到 ∪ (⋃ live_in(successor) − 重新建槽)。
            // 只在 Decl/Init 截断；Init 右侧读取已保留在本指令的用途中。
            // 工作队列向前驱传播至不动点，覆盖绕行及任意回边。
            let mut queue: VecDeque<_> = full_cfg.graph.node_indices().collect();
            let mut queued = vec![true; reads.len()];
            while let Some(ix) = queue.pop_front() {
                queued[ix.index()] = false;
                for predecessor in full_cfg.graph.neighbors_directed(ix, Direction::Incoming) {
                    let (source, target) = (ix.index(), predecessor.index());
                    if source == target {
                        continue;
                    }
                    let recreated = match &self.instrs[target] {
                        Instr::Decl(name, ..) | Instr::Init(name, ..) if self.recreated_slot_liveness => Some(name),
                        _ => None,
                    };
                    let additions: Vec<_> = reads[source]
                        .difference(&reads[target])
                        .filter(|name| Some(*name) != recreated)
                        .copied()
                        .collect();
                    let new_reset = reset_reachable[source] && !reset_reachable[target];
                    if !additions.is_empty() || new_reset {
                        reset_reachable[target] |= new_reset;
                        reads[target].extend(additions);
                        if !queued[target] {
                            queued[target] = true;
                            queue.push_back(predecessor);
                        }
                    }
                }
            }
            FunctionAnalysis {
                cfg,
                full_cfg,
                future_reads: reads,
                reset_reachable,
                address_taken,
                comparison_consumers,
                loop_controls: OnceLock::new(),
            }
        })
    }

    /// 对指定 Jump 求区域。pc 越界属于接口误用并 panic；非 Jump 等静态拒绝
    /// 用结构化错误返回。只识别结构，不判断该 Jump 在运行时是否为符号值。
    /// 返回共享句柄，持有外层区域时仍可查询内层；不复制节点集和活跃性集合。
    pub fn region(&mut self, branch_pc: usize) -> Result<Arc<Region>, RegionRejection> {
        self.region_with_cache_hit(branch_pc).0
    }

    pub(crate) fn region_with_cache_hit(&mut self, branch_pc: usize) -> (Result<Arc<Region>, RegionRejection>, bool) {
        assert!(branch_pc < self.instrs.len(), "区域入口 pc 越界");
        let cache_hit = self.regions.contains_key(&branch_pc);
        if !cache_hit {
            let result = self.compute_region(branch_pc).map(Arc::new);
            self.regions.insert(branch_pc, result);
        }
        (self.regions[&branch_pc].clone(), cache_hit)
    }

    /// 保留真实的函数返回边界。提前返回与共享延续分开推进，再一起尝试出口汇合。
    pub(crate) fn normal_continuation(&mut self, branch_pc: usize, allow_terminal: bool) -> Option<usize> {
        if let Some(pc) = self.normal_continuations.get(&(branch_pc, allow_terminal)) {
            return *pc;
        }
        let region = self.region(branch_pc).ok()?;
        let returns = match region.join {
            RegionPoint::Instruction(pc) => matches!(self.instrs[pc], Instr::End),
            RegionPoint::FunctionExit => true,
        };
        let continuation = if returns {
            self.cfg().common_continuation(&region).filter(|pc| {
                !matches!(self.instrs[*pc], Instr::End | Instr::Exit(..) | Instr::Arbitrary)
                    && self.cfg().ordinary_return_bypass(&region, *pc, &self.instrs, allow_terminal)
            })
        } else {
            None
        };
        self.normal_continuations.insert((branch_pc, allow_terminal), continuation);
        continuation
    }

    /// 在指令已绑定到架构类型后，索引能产生寄存器引用的局部写入。
    pub(crate) fn with_reference_writes(mut self, types: &super::IRTypeInfo) -> Self {
        fn carries(ty: &super::Ty<Name>, types: &super::IRTypeInfo, seen: &mut HashSet<Name>) -> bool {
            match ty {
                super::Ty::Ref(_) => true,
                super::Ty::Union(name) if seen.insert(*name) => {
                    types.unions.get(name).is_some_and(|ctors| ctors.iter().any(|(_, ty)| carries(ty, types, seen)))
                }
                _ => false,
            }
        }
        let slots: HashSet<_> = self
            .instrs
            .iter()
            .filter_map(|instr| match instr {
                Instr::Init(name, ty, ..) | Instr::Decl(name, ty, ..) if carries(ty, types, &mut HashSet::new()) => {
                    Some(*name)
                }
                _ => None,
            })
            .collect();
        if !slots.is_empty() {
            for (pc, instr) in self.instrs.iter().enumerate() {
                let name = match instr {
                    Instr::Init(name, ..)
                    | Instr::Copy(Loc::Id(name), ..)
                    | Instr::Call(Loc::Id(name), ..)
                    | Instr::PrimopUnary(Loc::Id(name), ..)
                    | Instr::PrimopBinary(Loc::Id(name), ..)
                    | Instr::PrimopVariadic(Loc::Id(name), ..) => name,
                    _ => continue,
                };
                if slots.contains(name) {
                    self.reference_writes.insert(pc, *name);
                }
            }
        }
        self
    }

    pub(crate) fn reference_region(&mut self, region: Arc<Region>) -> Arc<Region> {
        if self.reference_writes.is_empty() || region.has_back_edge || region.join == RegionPoint::FunctionExit {
            return region;
        }
        if let Some(cached) = self.reference_regions.get(&region.branch_pc) {
            return cached.clone();
        }
        let mut extended = region;
        loop {
            let slots = self
                .reference_writes
                .iter()
                .filter(|(pc, _)| extended.nodes.contains(pc))
                .map(|(_, name)| *name)
                .collect();
            let Some(next) = self.after_reference_use(&extended, &slots) else { break };
            extended = Arc::new(next);
        }
        self.reference_regions.insert(extended.branch_pc, extended.clone());
        extended
    }

    /// 沿共同后继推过引用的最后一次使用。只有经 CFG 校验的无环延续可以纳入。
    pub(crate) fn after_reference_use(&self, region: &Region, slots: &HashSet<Name>) -> Option<Region> {
        let RegionPoint::Instruction(start) = region.join else { return None };
        let analysis = self.analysis();
        let unused = |pc: usize| slots.iter().all(|name| self.reference_unused(pc, *name));
        let mut join = start;
        while !unused(join) {
            let RegionPoint::Instruction(next) = analysis.cfg.immediate_postdominator(join).ok()? else { return None };
            if next <= join {
                return None;
            }
            join = next;
        }
        if join == start {
            return None;
        }
        let join = RegionPoint::Instruction(join);
        let mut nodes = region.nodes.clone();
        let mut pending = vec![region.join];
        while let Some(point) = pending.pop() {
            if point == join {
                continue;
            }
            let RegionPoint::Instruction(pc) = point else { return None };
            if pc == region.branch_pc {
                return None;
            }
            if nodes.insert(pc) {
                pending.extend(analysis.cfg.successors(pc).map(|(next, _)| next));
            }
        }
        analysis.cfg.validate_region(region.branch_pc, join, &nodes).ok()?;
        Some(self.build_region(region.branch_pc, join, nodes, false))
    }

    pub(crate) fn reference_unused(&self, pc: usize, name: Name) -> bool {
        let analysis = self.analysis();
        !analysis.reset_reachable[pc]
            && !analysis.address_taken.contains(&name)
            && !analysis.future_reads[pc].contains(&name)
    }

    fn compute_region(&self, branch_pc: usize) -> Result<Region, RegionRejection> {
        let analysis = self.analysis();
        let cfg = &analysis.cfg;
        if !cfg.jump_pcs.contains(&branch_pc) {
            return Err(RegionRejection::NotJump);
        }
        if cfg.exception_pcs.contains(&branch_pc) {
            return Err(RegionRejection::ExceptionCheck);
        }
        let join = match cfg.immediate_postdominator(branch_pc) {
            Ok(join) => join,
            Err(RegionRejection::NoJoin) if cfg.assertion_tails.contains(&branch_pc) => RegionPoint::FunctionExit,
            Err(reason) => return Err(reason),
        };
        let mut nodes = BTreeSet::new();
        let mut pending: Vec<_> = cfg.successors(branch_pc).map(|(point, _)| point).collect();
        while let Some(point) = pending.pop() {
            if point == join {
                continue;
            }
            let RegionPoint::Instruction(pc) = point else { panic!("虚拟出口不能越过后支配点") };
            // 失败尾块可能无法到达正常出口，仍须保留并由闭包校验拒绝其中的环。
            if cfg.postdominators.dominators(cfg.pcs[pc]).is_none() && !cfg.assertion_tails.contains(&pc) {
                return Err(RegionRejection::NoJoin);
            }
            if nodes.insert(pc) {
                pending.extend(cfg.successors(pc).map(|(point, _)| point));
            }
        }
        // 返回入口的路径由边界校验连同入口一起做 DFS 检查。
        nodes.remove(&branch_pc);
        // validate_region 先完整校验所有出边，再检查环；只接纳单独报告的回边。
        // 是否在预算内抵达出口由真实推演决定，不能在静态层假定循环终止。
        let has_back_edge = match cfg.validate_region(branch_pc, join, &nodes) {
            Ok(()) => false,
            Err(RegionRejection::HasBackEdge)
                if self.bounded_loops && cfg.postdominators.dominators(cfg.pcs[branch_pc]).is_some() =>
            {
                true
            }
            Err(reason) => return Err(reason),
        };
        Ok(self.build_region(branch_pc, join, nodes, has_back_edge))
    }

    fn build_region(&self, branch_pc: usize, join: RegionPoint, nodes: BTreeSet<usize>, has_back_edge: bool) -> Region {
        let analysis = self.analysis();
        let mut live_after = HashSet::new();
        let mut boundary = vec![match join {
            RegionPoint::Instruction(pc) => analysis.full_cfg.pcs[pc],
            RegionPoint::FunctionExit => analysis.full_cfg.exit,
        }];
        // 正常 join 之外，纳入异常等额外出口的读取；常量不可达边已统一剔除。
        for pc in nodes.iter().copied().chain([branch_pc]) {
            for (point, _) in analysis.full_cfg.successors(pc) {
                match point {
                    RegionPoint::Instruction(target) if !nodes.contains(&target) && target != branch_pc => {
                        boundary.push(analysis.full_cfg.pcs[target])
                    }
                    RegionPoint::FunctionExit => boundary.push(analysis.full_cfg.exit),
                    _ => (),
                }
            }
        }
        let reset_after = boundary.iter().any(|ix| analysis.reset_reachable[ix.index()]);
        for ix in boundary {
            live_after.extend(analysis.future_reads[ix.index()].iter().copied());
        }
        let local_variables = analysis
            .full_cfg
            .declarations
            .iter()
            .filter_map(|(name, pcs)| {
                (!reset_after
                    && *name != RETURN
                    && pcs.is_subset(&nodes)
                    && !analysis.address_taken.contains(name)
                    && !live_after.contains(name))
                .then_some(*name)
            })
            .collect();
        Region {
            branch_pc,
            has_back_edge,
            join,
            nodes,
            kind: if join == RegionPoint::FunctionExit { RegionKind::FunctionReturn } else { RegionKind::Reconvergent },
            local_variables,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::ir::{Def, ExitCause, Symtab, Ty, HAVE_EXCEPTION, RETURN, SAIL_ASSERT};
    use crate::source_loc::SourceLoc;

    pub(super) fn name(id: u32) -> Name {
        Name::from_u32(id + 100)
    }
    fn jump(pc: usize) -> Instr<Name, B64> {
        Instr::Jump(Exp::Id(name(0)), pc, SourceLoc::unknown())
    }
    pub(super) fn copy(id: Name, exp: Exp<Name>) -> Instr<Name, B64> {
        Instr::Copy(Loc::Id(id), exp, SourceLoc::unknown())
    }
    fn decl(id: Name) -> Instr<Name, B64> {
        Instr::Decl(id, Ty::Bool, SourceLoc::unknown())
    }
    fn options() -> RegionOptions<'static> {
        RegionOptions {
            bounded_loops: false,
            filter_assertion_failures: false,
            recreated_slot_liveness: false,
            have_exception: Some(HAVE_EXCEPTION),
            terminal_calls: &[],
        }
    }

    #[test]
    fn deferred_comparison_tracks_the_complete_guard() {
        use crate::primop;

        let (left, right, both, guard) = (name(1), name(2), name(3), name(4));
        let source = SourceLoc::unknown();
        let mut body = vec![
            decl(left),
            Instr::PrimopBinary(Loc::Id(left), primop::eq_int, Exp::I128(3), Exp::I128(3), source),
            decl(right),
            Instr::PrimopBinary(Loc::Id(right), primop::gt_int, Exp::I128(5), Exp::I128(2), source),
            decl(both),
            Instr::PrimopBinary(Loc::Id(both), primop::and_bool, Exp::Id(left), Exp::Id(right), source),
            Instr::Init(guard, Ty::Bool, Exp::Id(both), source),
            Instr::Jump(Exp::Id(guard), 9, source),
            Instr::Exit(ExitCause::AssertionFailure, source),
            Instr::End,
        ];
        let consumer = |body: &[Instr<Name, B64>], pc, slot| {
            FunctionRegions::new(body, HAVE_EXCEPTION)
                .comparison_consumer(pc, |name| (name == left || name == slot).then_some(true))
        };
        assert_eq!(consumer(&body, 1, left), Some(7));
        assert_eq!(consumer(&body, 3, right), Some(7));

        body[7] = Instr::PrimopBinary(Loc::Id(RETURN), primop::optimistic_assert, Exp::Id(guard), Exp::Unit, source);
        assert_eq!(consumer(&body, 1, left), Some(7));

        body[8] = copy(RETURN, Exp::Id(left));
        assert_eq!(consumer(&body, 1, left), None, "比较值另有读者");
        body[8] = copy(RETURN, Exp::Ref(right));
        assert_eq!(consumer(&body, 3, right), None, "比较槽地址逃逸");

        body[8] = Instr::Exit(ExitCause::AssertionFailure, source);
        body[5] = Instr::PrimopBinary(Loc::Id(both), primop::and_bool, Exp::Id(left), Exp::I128(2), source);
        assert_eq!(consumer(&body, 1, left), None, "原有具体值短路可以掩盖另一项的类型错误");
        body[5] = Instr::PrimopBinary(Loc::Id(both), primop::and_bool, Exp::Id(left), Exp::Id(right), source);
        body[2] = Instr::Goto(5);
        assert_eq!(consumer(&body, 1, left), None, "不得越过控制流边界");
        body[2] = copy(HAVE_EXCEPTION, Exp::Bool(true));
        assert_eq!(consumer(&body, 1, left), None, "异常写入先于最终守卫");
    }

    #[test]
    fn regions_premerge_review_default_preserves_assertion_exit_and_slot_liveness() {
        let local = name(1);
        let body = vec![
            jump(3),
            Instr::Exit(ExitCause::AssertionFailure, SourceLoc::unknown()),
            Instr::Goto(4),
            decl(local),
            Instr::End,
        ];
        assert_eq!(
            FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().join,
            RegionPoint::FunctionExit,
            "默认构造必须保持旧的断言出口"
        );
    }

    #[test]
    fn regions_premerge_review_default_preserves_slot_liveness() {
        let local = name(1);
        let body = vec![decl(local), copy(RETURN, Exp::Id(local)), Instr::End];
        assert!(
            FunctionRegions::new(&body, HAVE_EXCEPTION).analysis().future_reads[0].contains(&local),
            "默认构造必须保持旧的保守槽位活跃性"
        );
        let body = vec![copy(local, Exp::Bool(false)), Instr::End];
        assert!(
            !FunctionRegions::new(&body, HAVE_EXCEPTION).analysis().future_reads[0].contains(&local),
            "默认构造必须保持旧的普通赋值目标规则"
        );
        assert!(loop_regions(&body, HAVE_EXCEPTION).analysis().future_reads[0].contains(&local));
    }

    fn loop_regions(body: &[Instr<Name, B64>], have_exception: Name) -> FunctionRegions<B64> {
        FunctionRegions::with_options(
            body,
            RegionOptions {
                bounded_loops: false,
                filter_assertion_failures: true,
                recreated_slot_liveness: true,
                have_exception: Some(have_exception),
                terminal_calls: &[],
            },
        )
    }

    #[test]
    fn regions_assertion_dead_end_shortens_loop_region_and_keeps_tail() {
        let body = vec![
            jump(4),
            jump(7),
            copy(name(1), Exp::Bool(true)),
            Instr::Goto(5),
            copy(name(1), Exp::Bool(false)),
            jump(0),
            Instr::End,
            decl(name(2)),
            Instr::Exit(ExitCause::AssertionFailure, SourceLoc::unknown()),
        ];
        let region = loop_regions(&body, HAVE_EXCEPTION).region(0).unwrap();
        assert_eq!(region.join, RegionPoint::Instruction(5));
        assert_eq!(region.nodes, [1, 2, 3, 4, 7, 8].into_iter().collect());
        // 完整图仍保留失败出口；区域过滤不得改变保守分析。
        let full = RegionCfg::new(&body, options());
        assert_eq!(full.successors(8).count(), 1);
    }

    #[test]
    fn regions_direct_assertion_normal_paths_join_inside_loop() {
        let info = SourceLoc::unknown();
        let primops = primop::binary_primops::<B64>();
        for condition in [Exp::Bool(true), Exp::Bool(false), Exp::Id(name(3))] {
            for assertion in [
                Instr::Call(
                    Loc::Id(name(2)),
                    false,
                    SAIL_ASSERT,
                    vec![condition.clone(), Exp::String("失败".into())],
                    info,
                ),
                Instr::PrimopBinary(
                    Loc::Id(name(2)),
                    primops["optimistic_assert"],
                    condition.clone(),
                    Exp::String("失败".into()),
                    info,
                ),
                Instr::PrimopBinary(
                    Loc::Id(name(2)),
                    primops["pessimistic_assert"],
                    condition,
                    Exp::String("失败".into()),
                    info,
                ),
            ] {
                let body =
                    vec![jump(3), assertion, Instr::Goto(4), copy(name(1), Exp::Bool(false)), jump(0), Instr::End];
                let region = loop_regions(&body, HAVE_EXCEPTION).region(0).unwrap();
                assert_eq!(
                    region.join,
                    if matches!(&body[1], Instr::Call(_, _, _, args, _) if matches!(args[0], Exp::Bool(false)))
                        || matches!(&body[1], Instr::PrimopBinary(_, _, Exp::Bool(false), _, _))
                    {
                        RegionPoint::Instruction(3)
                    } else {
                        RegionPoint::Instruction(4)
                    }
                );
                assert!(region.nodes.contains(&1));
            }
        }
    }

    #[test]
    fn regions_assertion_filter_rejects_cycles_and_preserves_other_exits() {
        let info = SourceLoc::unknown();
        assert!(!RegionOptions::default().filter_assertion_failures);
        for cause in [ExitCause::MatchFailure, ExitCause::Explicit] {
            let body = vec![jump(3), Instr::Exit(cause, info), Instr::Goto(4), decl(name(1)), jump(0), Instr::End];
            assert_eq!(loop_regions(&body, HAVE_EXCEPTION).region(0), Err(RegionRejection::HasBackEdge));
        }
        for body in [
            // 死端之前存在环，仍必须拒绝。
            vec![jump(4), jump(3), Instr::Goto(1), Instr::Exit(ExitCause::AssertionFailure, info), Instr::End],
            // 一臂无正常出口且无限循环，不能视为断言失败。
            vec![jump(2), Instr::Goto(1), Instr::End],
            vec![jump(2), Instr::Goto(0), Instr::Exit(ExitCause::AssertionFailure, info)],
        ] {
            assert!(matches!(
                loop_regions(&body, HAVE_EXCEPTION).region(0),
                Err(RegionRejection::HasBackEdge | RegionRejection::NoJoin)
            ));
        }
        let all_failed =
            [jump(2), Instr::Exit(ExitCause::AssertionFailure, info), Instr::Exit(ExitCause::AssertionFailure, info)];
        assert_eq!(loop_regions(&all_failed, HAVE_EXCEPTION).region(0).unwrap().join, RegionPoint::FunctionExit);
        let body =
            vec![jump(3), Instr::Exit(ExitCause::AssertionFailure, info), Instr::Goto(4), decl(name(1)), Instr::End];
        let mut filtered = loop_regions(&body, HAVE_EXCEPTION);
        let region = filtered.region(0).unwrap();
        assert_eq!(region.join, RegionPoint::Instruction(3));
        assert_eq!(region.nodes, [1].into_iter().collect());
        filtered.cfg().validate_region(0, region.join, &region.nodes).unwrap();
        assert!(filtered.analysis().full_cfg.successors(1).any(|(to, _)| to == RegionPoint::FunctionExit));
        assert_eq!(FunctionRegions::with_options(&body, options()).region(0).unwrap().join, RegionPoint::FunctionExit);
    }

    #[test]
    fn regions_slot_liveness_stops_at_loop_redeclaration() {
        let local = name(1);
        let info = SourceLoc::unknown();
        for declaration in [decl(local), Instr::Init(local, Ty::Bool, Exp::Bool(true), info)] {
            let body = vec![
                jump(5),
                declaration,
                copy(local, Exp::Bool(true)),
                copy(RETURN, Exp::Id(local)),
                Instr::Goto(6),
                copy(RETURN, Exp::Bool(false)),
                jump(0),
                Instr::End,
            ];
            let regions = loop_regions(&body, HAVE_EXCEPTION);
            assert!(!regions.analysis().future_reads[6].contains(&local), "下一轮建槽必须截断活跃性");
            let mut regions = regions;
            assert!(regions.region(0).unwrap().local_variables.contains(&local));
        }
        let body = vec![
            jump(3),
            Instr::Init(local, Ty::Bool, Exp::Id(local), info),
            Instr::Goto(4),
            decl(name(2)),
            jump(0),
            Instr::End,
        ];
        assert!(
            !loop_regions(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables.contains(&local),
            "Init 右侧读自身时必须保留旧槽位"
        );
    }

    #[test]
    fn regions_slot_liveness_keeps_plain_assignment_destination() {
        let local = name(1);
        let body = vec![jump(3), decl(local), Instr::Goto(4), decl(name(2)), copy(local, Exp::Bool(false)), Instr::End];
        let mut regions = loop_regions(&body, HAVE_EXCEPTION);
        assert!(!regions.region(0).unwrap().local_variables.contains(&local), "普通赋值也需要现有槽位");
    }

    #[test]
    fn regions_keep_outer_handle_while_querying_inner() {
        let body = vec![
            jump(4),
            jump(3),
            copy(name(1), Exp::Bool(false)),
            Instr::Goto(5),
            copy(name(1), Exp::Bool(true)),
            Instr::End,
        ];
        let mut regions = FunctionRegions::new(&body, HAVE_EXCEPTION);
        let outer = regions.region(0).unwrap();
        let inner = regions.region(1).unwrap();
        assert!(outer.nodes.contains(&inner.branch_pc));
        assert_eq!(outer.join, RegionPoint::Instruction(5));
        assert_eq!(inner.join, RegionPoint::Instruction(3));
        assert!(std::sync::Arc::ptr_eq(&outer, &regions.region(0).unwrap()));
    }

    #[test]
    fn regions_init_only_locals_and_outside_same_name() {
        let init = |id| Instr::Init(id, Ty::Bool, Exp::Bool(true), SourceLoc::unknown());
        let body = vec![jump(3), init(name(1)), Instr::Goto(4), init(name(2)), Instr::End];
        assert_eq!(
            FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables,
            [name(1), name(2)].into_iter().collect()
        );
        let body = vec![jump(3), init(name(1)), Instr::Goto(4), init(name(2)), init(name(1)), Instr::End];
        assert_eq!(
            FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables,
            [name(2)].into_iter().collect()
        );
    }

    #[test]
    fn regions_diamond_triangle_and_lazy_cache() {
        let body =
            vec![jump(3), copy(name(1), Exp::Bool(false)), Instr::Goto(4), copy(name(1), Exp::Bool(true)), Instr::End];
        let mut regions = FunctionRegions::new(&body, HAVE_EXCEPTION);
        assert!(!regions.is_initialized());
        assert_eq!(regions.cached_regions(), 0);
        let region = regions.region(0).unwrap();
        assert_eq!(region.join, RegionPoint::Instruction(4));
        assert_eq!(region.nodes, [1, 2, 3].into_iter().collect());
        assert_eq!(region.kind, RegionKind::Reconvergent);
        let address = Arc::as_ptr(&region);
        assert_eq!(Arc::as_ptr(&regions.region(0).unwrap()), address);
        assert_eq!(regions.cached_regions(), 1);
        let triangle = vec![jump(2), copy(name(1), Exp::Bool(true)), Instr::End];
        assert_eq!(FunctionRegions::new(&triangle, HAVE_EXCEPTION).region(0).unwrap().nodes, [1].into_iter().collect());
    }

    #[test]
    fn regions_four_term_or_chain_and_shared_join() {
        let body = vec![
            jump(11),
            jump(8),
            jump(5),
            copy(name(1), Exp::Bool(false)),
            Instr::Goto(6),
            copy(name(1), Exp::Bool(true)),
            copy(name(2), Exp::Id(name(1))),
            Instr::Goto(9),
            copy(name(2), Exp::Bool(true)),
            copy(name(3), Exp::Id(name(2))),
            Instr::Goto(12),
            copy(name(3), Exp::Bool(true)),
            Instr::End,
        ];
        let mut regions = FunctionRegions::new(&body, HAVE_EXCEPTION);
        for (pc, join) in [(0, 12), (1, 9), (2, 6)] {
            assert_eq!(regions.region(pc).unwrap().join, RegionPoint::Instruction(join));
        }
        let shared = vec![
            jump(4),
            jump(4),
            copy(name(1), Exp::Bool(false)),
            Instr::Goto(5),
            copy(name(1), Exp::Bool(true)),
            Instr::End,
        ];
        let mut regions = FunctionRegions::new(&shared, HAVE_EXCEPTION);
        for pc in [0, 1] {
            assert_eq!(regions.region(pc).unwrap().join, RegionPoint::Instruction(5));
        }
    }

    #[test]
    fn regions_cycles_use_graph_not_pc_order() {
        // 数值向后的边 4→1 没有构成环。
        let acyclic =
            vec![jump(4), copy(name(1), Exp::Bool(true)), Instr::Goto(5), Instr::Arbitrary, Instr::Goto(1), Instr::End];
        assert!(FunctionRegions::new(&acyclic, HAVE_EXCEPTION).region(0).is_ok());
        for body in [
            vec![jump(3), jump(3), Instr::Goto(1), Instr::End],
            vec![jump(3), Instr::Goto(0), Instr::Arbitrary, Instr::End],
        ] {
            assert_eq!(FunctionRegions::new(&body, HAVE_EXCEPTION).region(0), Err(RegionRejection::HasBackEdge));
        }
        let no_exit = vec![jump(0), Instr::Goto(0)];
        assert_eq!(FunctionRegions::new(&no_exit, HAVE_EXCEPTION).region(0), Err(RegionRejection::NoJoin));
    }

    #[test]
    fn regions_exception_edges_follow_polarity_after_pure_call() {
        let exception = name(8);
        for negated in [false, true] {
            let condition = if negated { Exp::Id(exception).bool_not() } else { Exp::Id(exception) };
            let target = if negated { 6 } else { 8 };
            let body = vec![
                jump(3),
                copy(name(1), Exp::Bool(false)),
                Instr::Goto(7),
                Instr::Call(Loc::Id(name(1)), false, name(9), vec![], SourceLoc::unknown()),
                Instr::Jump(condition, target, SourceLoc::unknown()),
                if negated { Instr::Arbitrary } else { copy(name(1), Exp::Bool(true)) },
                if negated { copy(name(1), Exp::Bool(true)) } else { Instr::Goto(7) },
                Instr::End,
                Instr::Arbitrary,
            ];
            let mut regions = FunctionRegions::new(&body, exception);
            assert_eq!(regions.region(0).unwrap().join, RegionPoint::Instruction(7));
            assert_eq!(
                regions.cfg().successors(4).collect::<Vec<_>>(),
                vec![(
                    RegionPoint::Instruction(if negated { 6 } else { 5 }),
                    if negated { EdgeKind::Jump(true) } else { EdgeKind::Jump(false) }
                )]
            );
            let mut unfiltered = FunctionRegions::with_options(
                &body,
                RegionOptions {
                    bounded_loops: false,
                    filter_assertion_failures: false,
                    recreated_slot_liveness: false,
                    have_exception: None,
                    terminal_calls: &[],
                },
            );
            assert_eq!(unfiltered.region(0).unwrap().join, RegionPoint::FunctionExit);
        }
    }

    #[test]
    fn regions_all_terminal_forms_and_return_goto() {
        let info = SourceLoc::unknown();
        for terminal in [
            Instr::Arbitrary,
            Instr::Exit(ExitCause::Explicit, info),
            Instr::Exit(ExitCause::MatchFailure, info),
            Instr::Exit(ExitCause::AssertionFailure, info),
            Instr::Call(Loc::Id(name(2)), false, name(9), vec![], info),
            Instr::Call(Loc::Id(name(2)), false, SAIL_ASSERT, vec![Exp::Bool(false), Exp::String("失败".into())], info),
        ] {
            let body = vec![jump(3), terminal, Instr::Goto(4), copy(RETURN, Exp::Bool(true)), Instr::End];
            let mut regions = FunctionRegions::with_options(
                &body,
                RegionOptions {
                    bounded_loops: false,
                    filter_assertion_failures: false,
                    recreated_slot_liveness: false,
                    have_exception: Some(HAVE_EXCEPTION),
                    terminal_calls: &[name(9)],
                },
            );
            let region = regions.region(0).unwrap();
            assert_eq!(region.join, RegionPoint::FunctionExit);
            assert_eq!(region.kind, RegionKind::FunctionReturn);
            assert!(!region.nodes.contains(&2));
        }
        let body = vec![
            jump(3),
            copy(RETURN, Exp::Bool(false)),
            Instr::Goto(5),
            copy(RETURN, Exp::Bool(true)),
            Instr::Goto(5),
            Instr::End,
        ];
        assert_eq!(FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().join, RegionPoint::Instruction(5));
        let body = vec![jump(3), copy(RETURN, Exp::Bool(false)), Instr::End, copy(RETURN, Exp::Bool(true)), Instr::End];
        assert_eq!(FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().join, RegionPoint::FunctionExit);
    }

    #[test]
    fn regions_non_returning_call_has_only_virtual_exit_and_keeps_full_liveness() {
        let info = SourceLoc::unknown();
        let callee = name(9);
        let body = vec![
            jump(3),
            copy(RETURN, Exp::Bool(false)),
            Instr::Goto(6),
            Instr::Call(Loc::Id(RETURN), false, callee, vec![], info),
            copy(RETURN, Exp::Id(name(1))),
            Instr::Goto(6),
            Instr::End,
        ];
        let mut regions = FunctionRegions::with_options(
            &body,
            RegionOptions {
                bounded_loops: false,
                filter_assertion_failures: false,
                recreated_slot_liveness: false,
                have_exception: Some(HAVE_EXCEPTION),
                terminal_calls: &[callee],
            },
        );
        let region = regions.region(0).unwrap();
        assert_eq!(region.join, RegionPoint::FunctionExit);
        assert!(region.nodes.contains(&3));
        assert!(!region.nodes.contains(&4));
        assert!(!region.nodes.contains(&5));
        assert_eq!(
            regions.cfg().successors(3).collect::<Vec<_>>(),
            vec![(RegionPoint::FunctionExit, EdgeKind::Terminate)]
        );
        assert!(!regions.reference_unused(3, name(1)), "被调函数可能以异常返回，调用后的局部读取仍可达");
    }

    #[test]
    fn regions_boundary_validation_reports_exit() {
        let body =
            vec![jump(3), copy(name(1), Exp::Bool(false)), Instr::Goto(4), copy(name(1), Exp::Bool(true)), Instr::End];
        let graph = RegionCfg::new(&body, options());
        assert!(matches!(
            graph.validate_region(0, RegionPoint::Instruction(4), &[1, 3].into_iter().collect()),
            Err(RegionRejection::ExitsRegion { from: 1, to: RegionPoint::Instruction(2) })
        ));
    }

    #[test]
    fn regions_local_liveness_bypasses_redefinitions_and_sub_locations() {
        let local = name(1);
        let body = vec![
            jump(3),
            decl(local),
            Instr::Goto(4),
            decl(name(2)),
            jump(7),
            copy(local, Exp::Bool(false)),
            Instr::Goto(8),
            copy(name(3), Exp::Id(local)),
            Instr::End,
        ];
        let mut regions = FunctionRegions::new(&body, HAVE_EXCEPTION);
        assert_eq!(regions.region(0).unwrap().local_variables, [name(2)].into_iter().collect());
        for loc in [Loc::Field(Box::new(Loc::Id(local)), name(9)), Loc::Addr(Box::new(Loc::Id(local)))] {
            let body = vec![
                jump(3),
                decl(local),
                Instr::Goto(4),
                decl(name(2)),
                Instr::Copy(loc, Exp::Bool(true), SourceLoc::unknown()),
                Instr::End,
            ];
            assert!(!FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables.contains(&local));
        }
        // 重定义不杀死名字的活跃性，避免在后面的读取之前误删槽位。
        let body = vec![
            jump(3),
            decl(local),
            Instr::Goto(4),
            decl(name(2)),
            copy(local, Exp::Bool(false)),
            copy(name(3), Exp::Id(local)),
            Instr::End,
        ];
        assert!(!FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables.contains(&local));
        let body = vec![jump(3), decl(local), Instr::Goto(4), decl(name(2)), Instr::End];
        assert_eq!(
            FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables,
            [local, name(2)].into_iter().collect()
        );
    }

    #[test]
    fn regions_liveness_tracks_later_loops_exception_reads_and_addresses() {
        let local = name(1);
        let body = vec![
            jump(3),
            decl(local),
            Instr::Goto(4),
            decl(name(2)),
            jump(7),
            copy(name(3), Exp::Id(local)),
            Instr::Goto(4),
            Instr::End,
        ];
        assert!(!FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables.contains(&local));
        let body = vec![
            jump(3),
            decl(local),
            Instr::Goto(6),
            decl(name(2)),
            Instr::Jump(Exp::Id(HAVE_EXCEPTION), 7, SourceLoc::unknown()),
            Instr::Goto(6),
            Instr::End,
            copy(name(3), Exp::Id(local)),
            Instr::Arbitrary,
        ];
        assert!(!FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables.contains(&local));
        let body =
            vec![jump(4), decl(local), copy(name(3), Exp::Ref(local)), Instr::Goto(5), decl(name(2)), Instr::End];
        assert!(!FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables.contains(&local));
    }

    #[test]
    fn regions_assertion_failure_edge_and_empty_trailing_ir() {
        let body = vec![
            jump(3),
            copy(name(1), Exp::Bool(true)),
            Instr::Goto(4),
            Instr::Call(
                Loc::Id(name(2)),
                false,
                SAIL_ASSERT,
                vec![Exp::Id(name(3)), Exp::String("失败".into())],
                SourceLoc::unknown(),
            ),
            Instr::End,
        ];
        assert_eq!(FunctionRegions::with_options(&body, options()).region(0).unwrap().join, RegionPoint::FunctionExit);
        let empty: Vec<Instr<Name, B64>> = vec![];
        assert_eq!(RegionCfg::new(&empty, options()).instruction_count(), 0);
        let trailing = vec![jump(2), decl(name(1)), copy(name(2), Exp::Bool(true))];
        assert_eq!(
            FunctionRegions::new(&trailing, HAVE_EXCEPTION).region(0).unwrap().join,
            RegionPoint::Instruction(2)
        );
    }

    #[test]
    #[should_panic(expected = "跳转目标超出函数")]
    fn regions_invalid_target_panics() {
        RegionCfg::new(&[jump(9)], options());
    }

    #[test]
    fn regions_parallel_polarity_edges_and_cached_rejections() {
        let body = vec![jump(1), Instr::End];
        let graph = RegionCfg::new(&body, options());
        let edges: Vec<_> = graph.successors(0).collect();
        assert_eq!(edges.len(), 2);
        assert!(edges.contains(&(RegionPoint::Instruction(1), EdgeKind::Jump(true))));
        assert!(edges.contains(&(RegionPoint::Instruction(1), EdgeKind::Jump(false))));
        for condition in [Exp::Id(HAVE_EXCEPTION), Exp::Id(HAVE_EXCEPTION).bool_not()] {
            let body: Vec<Instr<Name, B64>> = vec![Instr::Jump(condition, 1, SourceLoc::unknown()), Instr::End];
            let mut regions = FunctionRegions::new(&body, HAVE_EXCEPTION);
            assert_eq!(regions.cfg().successors(0).count(), 1);
            for pc in [0, 0, 1, 1] {
                assert_eq!(
                    regions.region(pc),
                    Err(if pc == 0 { RegionRejection::ExceptionCheck } else { RegionRejection::NotJump })
                );
            }
            assert_eq!(regions.cached_regions(), 2);
        }
    }

    #[test]
    fn regions_nonreturning_arm_and_irreducible_loop_are_rejected() {
        let body = vec![jump(2), Instr::Goto(1), Instr::End];
        assert_eq!(FunctionRegions::new(&body, HAVE_EXCEPTION).region(0), Err(RegionRejection::NoJoin));
        // 1、3 是同一 SCC 的两个入口，不能只检查单一循环头。
        let body = vec![jump(3), jump(4), Instr::Goto(3), jump(1), Instr::End];
        assert_eq!(FunctionRegions::new(&body, HAVE_EXCEPTION).region(0), Err(RegionRejection::HasBackEdge));
    }

    #[test]
    fn regions_primop_assertions_and_reset_preserve_control_flow() {
        let info = SourceLoc::unknown();
        let primops = primop::binary_primops::<B64>();
        for assertion in [primops["optimistic_assert"], primops["pessimistic_assert"]] {
            for condition in [Exp::Bool(false), Exp::Bool(true), Exp::Id(name(3))] {
                let successful = matches!(condition, Exp::Bool(true));
                let body = vec![
                    jump(3),
                    copy(name(1), Exp::Bool(true)),
                    Instr::Goto(4),
                    Instr::PrimopBinary(Loc::Id(name(2)), assertion, condition, Exp::String("失败".into()), info),
                    Instr::End,
                ];
                assert_eq!(
                    FunctionRegions::with_options(&body, options()).region(0).unwrap().join,
                    if successful { RegionPoint::Instruction(4) } else { RegionPoint::FunctionExit }
                );
            }
        }
        let local = name(1);
        let reset: super::super::Reset<B64> = std::sync::Arc::new(|memory, typedefs, solver| {
            let _ = (memory, typedefs, solver);
            panic!("纯分析不允许执行 reset")
        });
        let body = vec![
            jump(3),
            decl(local),
            Instr::Goto(4),
            decl(name(2)),
            Instr::PrimopReset(
                Loc::Addr(Box::new(Loc::Id(local))),
                reset.clone(),
                primop::reset_effect(&reset),
                None,
                info,
            ),
            Instr::End,
        ];
        let mut regions = FunctionRegions::with_options(&body, options());
        assert_eq!(regions.region(0).unwrap().join, RegionPoint::Instruction(4));
        assert!(!regions.region(0).unwrap().local_variables.contains(&local));
    }

    #[test]
    fn regions_variable_enumeration_uses_values_not_field_or_type_names() {
        let info = SourceLoc::unknown();
        let local = name(1);
        let expressions = [
            Exp::Id(local),
            Exp::Field(Box::new(Exp::Id(local)), name(9)),
            Exp::Struct(name(8), vec![(name(9), Exp::Id(local))]),
            Exp::Kind(name(8), Box::new(Exp::Id(local))),
            Exp::Unwrap(name(8), Box::new(Exp::Id(local))),
            Exp::Id(local).bool_not(),
        ];
        for exp in expressions {
            let body = vec![jump(3), decl(local), Instr::Goto(4), decl(name(2)), copy(name(3), exp), Instr::End];
            assert!(!FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables.contains(&local));
        }
        let body = vec![
            jump(3),
            decl(local),
            Instr::Goto(4),
            decl(name(2)),
            copy(name(3), Exp::Struct(local, vec![(local, Exp::Bool(true))])),
            Instr::End,
        ];
        assert!(FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables.contains(&local));
        for reader in [
            Instr::Monomorphize(local, super::super::Ty::Bool, info),
            Instr::Init(name(3), super::super::Ty::Bool, Exp::Id(local), info),
            Instr::Call(Loc::Id(name(3)), false, name(9), vec![Exp::Id(local)], info),
            Instr::PrimopUnary(Loc::Id(name(3)), primop::unary_primops::<B64>()["not"], Exp::Id(local), info),
            Instr::PrimopVariadic(
                Loc::Id(name(3)),
                primop::variadic_primops::<B64>()["vector_update"],
                vec![Exp::Id(local)],
                info,
            ),
        ] {
            let body = vec![jump(3), decl(local), Instr::Goto(4), decl(name(2)), reader, Instr::End];
            assert!(!FunctionRegions::new(&body, HAVE_EXCEPTION).region(0).unwrap().local_variables.contains(&local));
        }
        // 同名声明出现在区域外时，不能删除该名字。
        let body = vec![decl(local), jump(4), decl(local), Instr::Goto(5), decl(name(2)), Instr::End];
        assert!(!FunctionRegions::new(&body, HAVE_EXCEPTION).region(1).unwrap().local_variables.contains(&local));
    }

    /// 运行：ISLA_REGIONS_IR=/绝对路径/rv64d.ir cargo test -p isla-lib regions_real_ir --offline --features smt-thread-interrupt -- --ignored --nocapture
    #[test]
    #[ignore = "需要外部 rv64d.ir；用 ISLA_REGIONS_IR 指定路径"]
    fn regions_real_ir() {
        let path = std::env::var("ISLA_REGIONS_IR").expect("必须设置 ISLA_REGIONS_IR");
        let text = std::fs::read_to_string(path).unwrap();
        let mut symtab = Symtab::new();
        // 只解析目标函数，使用正式词法器/语法器，避免整份架构的加载成本。
        for (function, expected_len, joins) in [
            ("zpte_is_invalid", 141, vec![(9, 138), (32, 135), (54, 132), (43, 52), (82, 129), (99, 108)]),
            ("zupdate_PTE_Bits", 101, vec![(20, 52), (63, 69), (77, 100)]),
        ] {
            let start = text.find(&format!("fn {}(", function)).unwrap();
            let end = start + text[start..].find("\n}").unwrap() + 2;
            let definition: Def<Name, B64> = crate::ir_parser::DefParser::new()
                .parse(&mut symtab, crate::ir_lexer::new_ir_lexer(&text[start..end]))
                .unwrap();
            let Def::Fn(_, _, body) = definition else { panic!("目标必须是函数") };
            assert_eq!(body.len(), expected_len);
            let exception = symtab.lookup("have_exception");
            let mut filtered = FunctionRegions::new(&body, exception);
            let mut original = FunctionRegions::with_options(
                &body,
                RegionOptions {
                    bounded_loops: false,
                    filter_assertion_failures: false,
                    recreated_slot_liveness: false,
                    have_exception: None,
                    terminal_calls: &[],
                },
            );
            for (pc, join) in joins {
                assert_eq!(filtered.region(pc).unwrap().join, RegionPoint::Instruction(join), "{} pc {}", function, pc);
                if function == "zpte_is_invalid" {
                    assert_eq!(original.region(pc).unwrap().join, RegionPoint::FunctionExit, "原图 pc {}", pc);
                }
            }
        }
    }
}
