"""按第七稿的落出股和挂起股规则搜索嵌套结构。"""

from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import product


@dataclass(frozen=True)
class Node:
    id: int
    kind: str
    site: str
    parents: tuple[int, ...]
    target: str | None = None
    detail: dict | None = None


@dataclass(frozen=True, order=True)
class Edge:
    node: int
    slot: int


@dataclass(frozen=True, order=True)
class Parked:
    edge: Edge
    at: str


@dataclass
class Block:
    tree: tuple[dict, ...]
    fronts: tuple[Edge, ...] = ()
    parked: tuple[Parked, ...] = ()


class Graph:
    def __init__(self, nodes):
        self.nodes = {node.id: node for node in nodes}
        assert len(self.nodes) == len(nodes), "存在重复控制点编号"
        edges = defaultdict(list)
        self.inputs = {}
        entries = []
        for node in nodes:
            inputs = tuple(Edge(node.id, slot) for slot, _ in enumerate(node.parents))
            self.inputs[node.id] = inputs
            for incoming, parent in zip(inputs, node.parents):
                assert parent in self.nodes and parent < node.id, (node, parent)
                edges[parent].append(incoming)
            if not inputs:
                entries.append(node.id)
        self.edges = {key: tuple(value) for key, value in edges.items()}
        assert len(entries) == 1, f"交付图有 {len(entries)} 个入口"
        self.entry, = entries

    def outgoing(self, node):
        return self.edges.get(node, ())

    def describe(self, edge):
        node = self.nodes[edge.node]
        return {"node": node.id, "kind": node.kind, "at": node.site, "slot": edge.slot}


def combine(blocks):
    return (
        tuple(sorted(edge for block in blocks for edge in block.fronts)),
        tuple(sorted(edge for block in blocks for edge in block.parked)),
    )


def event(node, **attributes):
    at = node.detail["label"] if node.detail else node.site
    return {"kind": node.kind, "at": at, "site": node.site, "node": node.id, **attributes}


def edge_label(edge):
    return [edge.node, edge.slot]


class Reconstructor:
    def __init__(self, graph, edge_inputs):
        self.graph = graph
        self.incomplete = []
        # 来股按控制位置和可达输入排序，同位置的死股再比较其来源和续接。
        # 编号只用于反向遍历 DAG，确保续接的排序键已经算好。
        edge_keys = {}
        for identifier in sorted(graph.nodes, reverse=True):
            node = graph.nodes[identifier]
            continuation = tuple(sorted(edge_keys[edge] for edge in graph.outgoing(identifier)))
            for edge, parent in zip(graph.inputs[identifier], node.parents, strict=True):
                edge_keys[edge] = (node.site, tuple(sorted(edge_inputs[edge])), node.kind,
                                   graph.nodes[parent].site, node.target or "", continuation)
        self.edge_key = edge_keys.__getitem__

    def run(self):
        starts = self.graph.outgoing(self.graph.entry)
        assert len(starts) == 1, "入口本身须在缩图中保留分叉节点"
        try:
            for block in self.blocks(starts, ()):
                if not block.fronts and not block.parked:
                    return list(block.tree)
                self.incomplete.append(block)
            return None
        finally:
            self.blocks.cache_clear()

    @cache
    def blocks(self, fronts, parked):
        # 一个块可以在其末尾把原来的股交给外层。去重依据是剩余边，
        # 其后可接的节点只取决于这些边及已经挂起的转移。
        out = {}
        for block in self.expand(fronts, parked):
            out.setdefault((block.fronts, block.parked), block)
        return tuple(out.values())

    def expand(self, fronts, parked):
        graph = self.graph
        if len(fronts) != 1 or graph.nodes[fronts[0].node].kind in {"arrival", "join"}:
            yield Block((), fronts, parked)
        if len(fronts) == 1:
            node = graph.nodes[fronts[0].node]
            onward = graph.outgoing(node.id)
            if node.kind == "leaf":
                yield Block((event(node),), (), parked)
            elif node.kind == "arrival":
                yield from self.blocks(onward, parked)
            elif node.kind == "fork":
                onward = sorted(onward, key=self.edge_key)
                arms = [self.blocks((edge,), ()) for edge in onward]
                for arm_blocks in product(*arms):
                    next_edges, suspensions = combine(arm_blocks)
                    fork = event(node, arms=[
                        {"edge": edge_label(edge), "nodes": block.tree}
                        for edge, block in zip(onward, arm_blocks)
                    ])
                    for more in self.blocks(next_edges, tuple(sorted((*parked, *suspensions)))):
                        yield Block((fork, *more.tree), more.fronts, more.parked)
            elif node.kind in {"ret", "throw"}:
                edge, = onward
                if node.target is not None and graph.nodes[edge.node].site == node.target:
                    pending = tuple(sorted((*parked, Parked(edge, node.target))))
                    yield Block((event(node, target=node.target),), (), pending)
                for child in self.blocks(onward, ()):
                    if child.tree:
                        yield Block((event(node, children=child.tree),), child.fronts,
                                    tuple(sorted((*parked, *child.parked))))
            else:
                assert node.kind == "join", node
        yield from self.joins(fronts, parked)

    def joins(self, fronts, parked):
        graph = self.graph
        candidates = {
            graph.nodes[edge.node].site
            for edge in (*fronts, *(item.edge for item in parked))
            if graph.nodes[edge.node].kind == "join"
        }
        for site in sorted(candidates):
            if any(graph.nodes[edge.node].site != site for edge in fronts):
                continue
            pending_here = tuple(item for item in parked if item.at == site)
            remaining = tuple(item for item in parked if item.at != site)
            stocks = (*fronts, *(item.edge for item in pending_here))
            if not stocks:
                continue
            groups = defaultdict(list)
            for edge in sorted(stocks, key=self.edge_key):
                groups[edge.node].append(edge)
            if not any(graph.nodes[node].kind == "join" for node in groups):
                continue
            if any(
                graph.nodes[node].kind not in {"join", "arrival"} or set(edges) != set(graph.inputs[node])
                for node, edges in groups.items()
            ):
                continue
            if len(groups) == 1:
                takeaway, = groups
                joined = event(graph.nodes[takeaway], inputs=[edge_label(edge) for edge in groups[takeaway]])
                for more in self.blocks(graph.outgoing(takeaway), remaining):
                    yield Block((joined, *more.tree), more.fronts, more.parked)
            else:
                group_blocks = [self.blocks(graph.outgoing(node), ()) for node in groups]
                for blocks in product(*group_blocks):
                    next_edges, suspensions = combine(blocks)
                    options = [
                        {"inputs": [edge_label(edge) for edge in edges], "nodes": block.tree}
                        for edges, block in zip(groups.values(), blocks)
                    ]
                    actual = next(graph.nodes[node] for node in groups if graph.nodes[node].kind == "join")
                    at = actual.detail["label"] if actual.detail else site
                    grouped = {"kind": "join", "at": at, "site": site, "nodes": list(groups), "groups": options}
                    pending = tuple(sorted((*remaining, *suspensions)))
                    for more in self.blocks(next_edges, pending):
                        yield Block((grouped, *more.tree), more.fronts, more.parked)

    def explanation(self):
        graph = self.graph
        if not self.incomplete:
            return {"category": "没有合法的入口序列"}
        best = max(self.incomplete, key=lambda part: (
            bool(part.tree), len(part.tree),
            max((edge.node for edge in part.fronts), default=-1),
        ))
        fronts = [graph.describe(edge) for edge in best.fronts]
        parked = [{**graph.describe(item.edge), "target": item.at} for item in best.parked]
        sites = {item["at"] for item in fronts}
        if best.tree and "groups" in best.tree[-1]:
            category = "分组汇合后仍有待连接的控制股"
        elif len(sites) > 1:
            category = "同一分叉的落出股抵达不同续接点"
        elif parked:
            category = "挂起股未能在目标处汇合"
        else:
            category = "汇合来边无法归入同一序列"
        return {"category": category, "fronts": fronts, "parked": parked, "partial_tree": best.tree}


def reconstruct(graph):
    return Reconstructor(graph, {edge: () for edges in graph.inputs.values() for edge in edges}).run()
