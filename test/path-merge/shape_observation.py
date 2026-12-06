"""用交付路径的控制边和符号事实构造形状。"""

from collections import Counter, defaultdict
from dataclasses import replace
import re

from shape_expectations import LeafEvidence, POSITION, Shape, ShapeError, check, smt_or, source_labels
from shape_flow import Edge, Reconstructor
from shape_graph import control_graph


TERMINAL = {None: "normal", "exit": "exit", "assertion_failure": "assert", "uncaught_exception": "exception"}


def select_edges(path, reachable, conditions, model_values, replay, query, seconds):
    """沿已交付的边反向传播每个输入，仅检查该输入经过的二元选择。"""
    trace = path["control_events"]
    nodes = {node["id"]: node for node in trace}
    selectors = {node["id"]: node["choose_left"] for node in trace if node["kind"] == "join"}
    terms = tuple(dict.fromkeys(selectors.values()))
    requests = [(condition, terms) for condition in conditions]
    if terms:
        evaluations = model_values(path["guard_smtlib"], requests, seconds)
    else:
        evaluations = (tuple() for _ in reachable)
    edges = defaultdict(set)
    mismatches = []
    for values, condition, evaluated in zip(reachable, conditions, evaluations, strict=True):
        check(set(evaluated) <= {"true", "false"}, "汇合选择须为布尔值")
        table = dict(zip(terms, evaluated))
        active = set()
        pending = [trace[-1]["id"]]
        visited = set()
        while pending:
            identifier = pending.pop()
            if identifier in visited:
                continue
            visited.add(identifier)
            node = nodes[identifier]
            if identifier in selectors:
                selector = selectors[identifier]
                active.add(selector)
                slots = (0,) if table[selector] == "true" else (1,)
            else:
                slots = (0,) if node["parents"][0] is not None else ()
            for slot in slots:
                parent = node["parents"][slot]
                edges[identifier, slot].add(values)
                pending.append(parent)
        if active:
            disagreement = smt_or(f"(distinct {term} {table[term]})" for term in sorted(active))
            mismatches.append(f"(and {condition} {disagreement})")
    if mismatches:
        verdict = replay(path["guard_smtlib"], query(smt_or(mismatches)), seconds)
        check(verdict == "unsat", f"汇合来边无法由场景输入唯一决定，Z3 返回 {verdict}")
    return edges


def prepare(paths, reachability, outcomes, edge_observer):
    """保留位置证据，即使某格无法重建，以便继续核对同场景其他格。"""
    expected = set(outcomes)
    counts = Counter(values for group in reachability for values in group)
    repeated = sorted(value for value, count in counts.items() if count != 1)
    check(not repeated and set(counts) == expected,
          f"叶子守卫未形成合法输入分区，重叠 {repeated}，缺失 {sorted(expected - counts.keys())}")
    native_edges = defaultdict(set)
    for path, reachable in zip(paths, reachability, strict=True):
        for edge, values in edge_observer(path, reachable).items():
            native_edges[edge].update(values)
    try:
        graph = control_graph(paths)
        edges = {}
        for identifier, node in graph.nodes.items():
            for edge in graph.inputs[identifier]:
                data = node.detail
                if node.kind == "leaf":
                    edges[edge] = set(reachability[data["path_index"]])
                elif "incoming" in data:
                    edges[edge] = native_edges[tuple(data["incoming"][edge.slot])]
                else:
                    edges[edge] = native_edges[identifier, edge.slot]
        analysis = Reconstructor(graph, edges)
        tree = analysis.run()
        if tree is None:
            raise ShapeError(f"实际 DAG 无法写成第七稿结构 {analysis.explanation()}")
    except (AssertionError, RecursionError) as error:
        raise ShapeError(f"控制边不符合第七稿 {error}") from error
    return graph, tree, edges


def location_key(node):
    result = POSITION.fullmatch(node.detail["label"])
    if result is None:
        raise ShapeError(f"{node.kind} {node.detail['label']} 无法定位")
    function, place = result.groups()
    return (node.kind, int(place)), (node.detail.get("site_pc", node.detail["pc"]), function)


def render_cells(cells, source, *, generate):
    """同一行的不同静态位置共享一套标签，循环重复到达原位置时沿用标签。"""
    labels = source_labels(source)
    distinct = defaultdict(set)
    malformed = {}
    for cell, (graph, _, _) in cells.items():
        try:
            for node in graph.nodes.values():
                if node.kind not in {"entry", "arrival"}:
                    result = POSITION.fullmatch(node.detail["label"])
                    check(result, f"{node.kind} {node.detail['label']} 无法定位")
                    if result[2].isdecimal():
                        line, site = location_key(node)
                        distinct[line].add(site)
        except ShapeError as error:
            malformed[cell] = str(error)

    lines = source.splitlines(keepends=True)
    annotations = defaultdict(list)
    mapping = {}
    for (kind, line), sites in sorted(distinct.items()):
        known = labels.get((kind, line), ())
        check(0 < line <= len(lines), f"{kind} 的 Sail 行号不在场景源文件 {line}")
        if len(known) < len(sites) and generate:
            text = lines[line - 1].partition("//")[0]
            words = re.findall(r"[A-Za-z][A-Za-z_0-9]*", text)
            ignored = {"if", "else", "then", "match", "let", "in", "return", "throw", "true", "false",
                       "bitone", "bitzero", "function", "var", "assert", "bits", "unit"}
            words = [word.lower().replace("_", "-") for word in words if word not in ignored]
            base = {"fork": "choose", "join": "resume", "leaf": "finish", "ret": "return", "throw": "raise"}[kind]
            names = "-".join(words[:2]) if words else "branch" if kind == "fork" else "result"
            used = {name for (event, _), names_at_line in labels.items() if event == kind for name in names_at_line}
            known = list(known)
            for _ in range(len(known), len(sites)):
                prefix = f"{base}-{names}".replace("--", "-").rstrip("-")
                name = prefix
                suffix = 2
                while name in used:
                    name = f"{prefix}-{suffix}"
                    suffix += 1
                known.append(name)
                used.add(name)
                annotations[line].append(f"@{kind} {name}")
            labels[kind, line] = known
        # 缺少标签保留错误位置，便于报告该格。
        for index, site in enumerate(sorted(sites)):
            if index < len(known):
                mapping[(kind, line), site] = known[index]

    for line, tags in annotations.items():
        lines[line - 1] = lines[line - 1].rstrip("\r\n") + " // " + " ".join(tags) + "\n"
    return mapping, "".join(lines), malformed


def build_tree(cell, labels, guards, paths, observe):
    graph, tree, edges = cell

    def guard_set(coordinates):
        return set().union(*(edges[Edge(*edge)] for edge in coordinates))

    def annotate(node):
        at = node.detail["label"]
        match = POSITION.fullmatch(at)
        check(match, f"{node.kind} {at} 无法定位")
        function, where = match.groups()
        if where.isdecimal():
            key = location_key(node)
            check(key in labels, f"{node.kind} 在 {at} 缺少源码标签")
            return labels[key]
        if node.kind == "leaf":
            check(where == "end", f"{node.kind} {at} 无法使用无源码位置编号")
            return "done"
        return f"{function}-{node.kind}-{where.removeprefix('#')}".replace("_", "-")

    def convert(data):
        kind, at = data["kind"], data["at"]
        actual = graph.nodes[data["nodes"][0] if "nodes" in data else data["node"]]
        if actual.kind == "arrival":
            actual = next(graph.nodes[index] for index in data["nodes"] if graph.nodes[index].kind == "join")
        props = [("at", at)]
        children = ()
        domain = None
        evidence = None
        if kind == "fork":
            incoming = edges[Edge(actual.id, 0)]
            arm_sets = [guard_set((arm["edge"],)) for arm in data["arms"]]
            check(set().union(*arm_sets) == incoming and sum(map(len, arm_sets)) == len(incoming),
                  f"fork {at} 的臂条件须划分该分叉可达域")
            children = tuple(sorted((
                Shape("arm", (guards.condition(values, incoming),), children=tuple(map(convert, arm["nodes"])))
                for arm, values in zip(data["arms"], arm_sets, strict=True)
            ), key=lambda child: child.args))
            domain = guards.condition(incoming)
        elif kind == "join" and "groups" in data:
            group_sets = [[guard_set((edge,)) for edge in group["inputs"]] for group in data["groups"]]
            values = [value for group in group_sets for value in group]
            incoming = set().union(*values)
            check(len(incoming) == sum(map(len, values)), f"join {at} 的分组来股重叠")
            domain = guards.condition(incoming)
            children = tuple(sorted((
                Shape("group", tuple(sorted(guards.condition(values, incoming) for values in current)),
                      children=tuple(map(convert, group["nodes"])))
                for group, current in zip(data["groups"], group_sets, strict=True)
            ), key=lambda child: child.args))
        elif kind == "leaf":
            path = paths[actual.detail["path_index"]]
            terminal = TERMINAL[path.get("terminal")]
            props.append(("kind", terminal))
            reached = frozenset(edges[Edge(actual.id, 0)])
            registers = path["register_values"]
            # 绑定路径已导出的输入寄存器项。求解器的其他符号保留原名和原约束。
            aliases = "".join(f"\n(define-fun {name} () (_ BitVec {width}) {registers[name]})"
                              for name, width in guards.inputs if registers[name] != name)
            evidence = LeafEvidence(path["guard_smtlib"] + aliases, reached)
            facts = [Shape("guard", (guards.condition(reached),))]
            if terminal == "normal":
                facts.append(Shape("return", (path["return_value"],)))
            for name in observe:
                if name in registers:
                    facts.append(Shape("reg", (name, registers[name])))
            children = tuple(facts)
        elif "children" in data:
            children = tuple(map(convert, data["children"]))
        return Shape(kind, (annotate(actual),), tuple(props), children, domain, evidence)

    return tuple(map(convert, tree))


def draft_tree(tree, guards, outcomes):
    """为 bless 拟合可读的输入表达式，写入前仍须与原符号叶子证明等价。"""
    def convert(node):
        if node.kind != "leaf":
            return replace(node, children=tuple(map(convert, node.children)))
        parts = []
        for fact in node.children:
            if fact.kind == "guard":
                parts.append(fact)
            else:
                name = "prop" if fact.kind == "return" else fact.args[0]
                samples = {values: outcomes[values]["值"][name] for values in node.evidence.reachable}
                parts.append(replace(fact, args=(*fact.args[:-1], guards.value(samples))))
        return replace(node, children=tuple(parts), evidence=None)

    return tuple(map(convert, tree))
