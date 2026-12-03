"""从交付路径的真实控制边重建分叉、汇合和结束位置。"""

from collections import defaultdict
import re

from shape_flow import Graph, Node


def connections(nodes):
    successors = defaultdict(list)
    for node in nodes.values():
        for parent in node["parents"]:
            successors[parent].append(node["id"])
    return successors


def display(node, *, resume=None, ending=False):
    function = node["function"]
    if ending:
        return f"{function}:end"
    location = (resume or node).get("location")
    if location and location["file"] >= 0:
        return f'{function}:{location["line1"]}'
    if not resume and node.get("unknown_fork_ordinal") is not None:
        return f'{function}:#{node["unknown_fork_ordinal"]}'
    return f'{function}:PC{(resume or node)["pc"]}'


def label_unknown(nodes):
    pending = defaultdict(list)
    for node in nodes:
        if node.detail is not None:
            marker = re.fullmatch(r"(.+):PC(\d+)", node.detail["label"])
            if marker:
                pending[node.kind, marker[1]].append((int(marker[2]), node))
    for (_, function), entries in pending.items():
        ordinals = {pc: index for index, pc in enumerate(sorted({pc for pc, _ in entries}), 1)}
        for pc, node in entries:
            node.detail["label"] = f"{function}:#{ordinals[pc]}"


def key(node, pc):
    return f'{node["function"]}@{node["depth"]}:{pc}'


def read_native(paths):
    raw = {}
    endings = []
    for path in paths:
        trace = path.get("control_events")
        assert trace, "原生控制观测缺失"
        for data in trace:
            node = {name: value for name, value in data.items() if name != "choose_left"}
            node["parents"] = tuple(parent for parent in data["parents"] if parent is not None)
            assert raw.setdefault(node["id"], node) == node, ("控制编号的重复记录不一致", node["id"])
        endings.append((trace[-1]["id"], path))
    assert raw and tuple(raw[0]["parents"]) == (), "缺少公共任务入口"
    return raw, endings


def flatten_same_site(raw):
    successors = connections(raw)
    joins = {i: (node["resume"]["pc"], node["resume"]["function_end"])
             for i, node in raw.items() if node["kind"] == "join"}
    origins = {}
    for identifier in sorted(joins, reverse=True):
        if identifier not in joins:
            continue
        node = raw[identifier]
        pc, _ = joins[identifier]
        parents = list(node["parents"])
        inputs = [(identifier, slot) for slot in range(len(parents))]
        index = 0
        while index < len(parents):
            parent = parents[index]
            ignored = []
            following = identifier
            while raw[parent]["kind"] == "goto" and successors[parent] == [following]:
                ignored.append(parent)
                following = parent
                parent, = raw[parent]["parents"]
            if parent in joins and successors[parent] == [following] and key(raw[parent], joins[parent][0]) == key(node, pc):
                parents[index:index + 1] = raw[parent]["parents"]
                inputs[index:index + 1] = origins.pop(parent, [(parent, slot) for slot in range(2)])
                del joins[parent]
                del raw[parent]
                for discarded in ignored:
                    del raw[discarded]
                node["parents"] = tuple(parents)
                successors = connections(raw)
            else:
                index += 1
        if len(inputs) > 2:
            origins[identifier] = inputs
            node["parents"] = tuple(parents)
    return joins, origins


def target_after_transfer(node, raw, successors, joins):
    identifier = node["id"]
    caught = False
    while len(successors[identifier]) == 1:
        identifier, = successors[identifier]
        current = raw[identifier]
        if node["kind"] == "ret" and current["kind"] == "end" and node["function"] == current["function"]:
            break
        if current["kind"] == "catch":
            caught = True
        if identifier not in joins:
            continue
        pc, ending = joins[identifier]
        if node["kind"] == "ret":
            return key(current, pc) if ending and key(current, pc) == key(node, node["target"]) else None
        return key(current, pc) if caught else None
    return None


def has_catch(identifier, raw, successors):
    pending = list(successors[identifier])
    visited = set()
    while pending:
        future = pending.pop()
        if future in visited:
            continue
        visited.add(future)
        if raw[future]["kind"] == "catch":
            return True
        if raw[future]["kind"] != "throw":
            pending.extend(successors[future])
    return False


def terminal_site(raw, tail, terminal):
    if terminal != "uncaught_exception":
        return raw[tail]
    pending = [tail]
    seen = set()
    throws = {}
    while pending:
        identifier = pending.pop()
        if identifier in seen:
            continue
        seen.add(identifier)
        node = raw[identifier]
        if node["kind"] == "throw":
            throws[node["function"], node["pc"]] = node
        else:
            pending.extend(node["parents"])
    assert len(throws) == 1, ("未捕获异常的交付叶应有一个抛出位置", sorted(throws))
    return next(iter(throws.values()))


def control_graph(paths):
    raw, endings = read_native(paths)
    for index, (tail, path) in enumerate(endings):
        terminal = path.get("terminal", "normal")
        identifier = max(raw) + 1
        raw[identifier] = {**terminal_site(raw, tail, terminal), "id": identifier, "parents": (tail,), "kind": "leaf",
                           "terminal": terminal, "target": None, "path_index": index}
    joins, origins = flatten_same_site(raw)
    successors = connections(raw)
    joining_sites = defaultdict(list)
    for identifier, (pc, _) in joins.items():
        joining_sites[key(raw[identifier], pc)].append(identifier)
    ancestors = {}
    for identifier in sorted(raw):
        ancestors[identifier] = 0
        for parent in raw[identifier]["parents"]:
            ancestors[identifier] |= ancestors[parent] | (1 << parent)
    seen = {}
    graph = [Node(-1, "entry", "入口", ())]
    for identifier in sorted(raw):
        node = raw[identifier]
        parents = tuple(seen[parent] for parent in node["parents"]) or (-1,)
        kind = node["kind"]
        site = key(node, node["pc"])
        label = display(node)
        target = None
        if identifier in joins:
            pc, ending = joins[identifier]
            site = key(node, pc)
            label = display(node, resume=node["resume"], ending=ending)
            node["site_pc"] = pc
            kind = "join"
        elif len(successors[identifier]) > 1:
            kind = "fork"
        elif kind == "leaf":
            label = display(node, ending=node["terminal"] == "normal")
        elif kind == "ret" or kind == "throw" and has_catch(identifier, raw, successors):
            target = target_after_transfer(node, raw, successors, joins)
        elif kind not in {"arm", "entry"} and any(
            not (ancestors[identifier] & (1 << joined) or ancestors[joined] & (1 << identifier))
            for joined in joining_sites[site]
        ):
            kind = "arrival"
        else:
            assert len(parents) == 1, ("非结构点有多个来边", node, parents)
            seen[identifier], = parents
            continue
        detail = {**node, "label": label}
        if identifier in origins:
            detail["incoming"] = origins[identifier]
        graph.append(Node(identifier, kind, site, parents, target, detail))
        seen[identifier] = identifier
    label_unknown(graph)
    return Graph(graph)
