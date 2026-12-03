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


def decode_name(encoded):
    decoded = []
    characters = iter(encoded.removeprefix("z"))
    for letter in characters:
        if letter != "z":
            decoded.append(letter)
            continue
        code = ord(next(characters))
        if code <= 57:
            code -= 16
        elif code <= 70:
            code -= 23
        elif code <= 77:
            code -= 13
        elif code <= 83:
            code += 13
        elif code != 122:
            code += 39
        decoded.append(chr(code))
    return "".join(decoded)


class Locations:
    def __init__(self, source):
        functions = {}
        body = None
        for line in source.read_text().splitlines():
            function = re.match(r"^fn (\w+)\(", line)
            if function:
                body = functions.setdefault(decode_name(function[1]), [])
            elif line == "}":
                body = None
            elif body is not None and line.strip().endswith(";") and not line.strip().startswith(("!", "/*")):
                body.append(line.strip())
        self.functions = functions

    def normalized(self, node):
        function, pc = node["function"], node["pc"]
        instructions = self.functions.get(function, ())
        seen = set()
        while pc not in seen and 0 <= pc < len(instructions):
            seen.add(pc)
            command = instructions[pc]
            jump = re.fullmatch(r"goto (\d+);", command)
            if jump:
                pc = int(jump[1])
            elif re.search(r" = .* `\d+;$", command) and "(" not in command.split(" = ", 1)[1]:
                pc += 1
            else:
                return pc, command == "end;"
        return node["pc"], node["kind"] == "end"

    def display(self, node, pc=None, ending=False):
        function = node["function"]
        if ending:
            return f"{function}:end"
        if pc is not None:
            instructions = self.functions.get(function, ())
            if 0 <= pc < len(instructions):
                where = re.search(r" `\d+ (\d+):\d+-\d+:\d+;$", instructions[pc])
                if where:
                    return f"{function}:{where[1]}"
        location = node.get("location")
        if location and location["file"] >= 0:
            return f'{function}:{location["line1"]}'
        # 结构分析始终用函数、PC 和栈深识别位置，显示时才能附上第五稿序号。
        return f'{function}:PC{node["pc"] if pc is None else pc}'

    def label_unknown(self, nodes):
        candidates = defaultdict(set)
        unknown = []
        for node in nodes:
            if node.detail is None:
                continue
            marker = re.fullmatch(r"(.+):PC(\d+)", node.detail["label"])
            if marker:
                function, pc = marker[1], int(marker[2])
                candidates[node.kind, function].add(pc)
                unknown.append((node, function, pc))
        for kind, function in candidates:
            if kind == "fork":
                candidates[kind, function].update(
                    pc for pc, statement in enumerate(self.functions.get(function, ()))
                    if statement.startswith(("jump ", "monomorphize ")) and re.search(r" `\d+;$", statement)
                )
        ordinals = {(kind, function): {pc: i for i, pc in enumerate(sorted(pcs), 1)}
                    for (kind, function), pcs in candidates.items()}
        for node, function, pc in unknown:
            node.detail["label"] = f"{function}:#{ordinals[node.kind, function][pc]}"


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


def flatten_same_site(raw, locations):
    successors = connections(raw)
    joins = {i: locations.normalized(node) for i, node in raw.items() if node["kind"] == "join"}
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


def target_after_transfer(node, raw, successors, joins, locations):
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


def control_graph(paths, locations, live_edges):
    raw, endings = read_native(paths)
    for identifier, node in list(raw.items()):
        if not node["parents"]:
            continue
        live = [(slot, parent) for slot, parent in enumerate(node["parents"])
                if live_edges.get((identifier, slot))]
        if not live:
            del raw[identifier]
            continue
        node["parents"] = tuple(parent for _, parent in live)
        if node["kind"] == "join" and len(live) == 1:
            # 交付守卫判定只剩一臂时，原指令仍可作为另一分组的到达点。
            node["kind"] = "step"
            node["incoming"] = [(identifier, live[0][0])]
    for index, (tail, path) in enumerate(endings):
        terminal = path.get("terminal", "normal")
        identifier = max(raw) + 1
        raw[identifier] = {**raw[tail], "id": identifier, "parents": (tail,), "kind": "leaf",
                           "terminal": terminal, "target": None, "path_index": index}
    joins, origins = flatten_same_site(raw, locations)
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
        label = locations.display(node)
        target = None
        if identifier in joins:
            pc, ending = joins[identifier]
            site = key(node, pc)
            label = locations.display(node, pc=pc, ending=ending)
            node["site_pc"] = pc
            kind = "join"
        elif len(successors[identifier]) > 1:
            kind = "fork"
        elif kind == "leaf":
            label = locations.display(node, ending=node["terminal"] == "normal")
        elif kind == "ret" or kind == "throw" and has_catch(identifier, raw, successors):
            target = target_after_transfer(node, raw, successors, joins, locations)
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
    locations.label_unknown(graph)
    return Graph(graph)
