"""读取、生成并核对路径合并场景的 KDL 2.0 期望。"""

from collections import defaultdict
from dataclasses import dataclass, field
from functools import cache
from hashlib import sha256
from itertools import product
import json
import re

import ckdl

from smt_depth import IteDepth


class ShapeError(ValueError):
    """形状格式或语义不符。"""


class LeafProofError(ValueError):
    """叶子证明未完成，不能通过其他臂的配对消解。"""


def check(condition, message):
    if not condition:
        raise ShapeError(message)


@dataclass(frozen=True)
class LeafEvidence:
    smtlib: str
    reachable: frozenset[tuple[int, ...]]


@dataclass(frozen=True)
class Shape:
    kind: str
    args: tuple[str, ...] = ()
    props: tuple[tuple[str, str], ...] = ()
    children: tuple = ()
    domain: str | None = field(default=None, compare=False)
    evidence: LeafEvidence | None = field(default=None, compare=False)

    def property(self, name):
        return dict(self.props)[name]


EVENTS = {"fork", "join", "ret", "throw", "leaf"}
FACTS = {"guard", "return", "reg"}
TERMINALS = {"normal", "assert", "exit", "exception"}
POSITION = re.compile(r"(.+):(end|#[1-9]\d*|[1-9]\d*)$")
SOURCE_TAG = re.compile(r"@(fork|join|ret|throw|leaf)\s+([-\w]+)")


def parse_node(node):
    check(node.type_annotation is None, f"{node.name} 不允许 KDL 类型注解")
    check(all(isinstance(value, str) for value in (*node.args, *node.properties.values())),
          f"{node.name} 的参数及属性必须是字符串")
    return Shape(node.name, tuple(node.args), tuple(sorted(node.properties.items())),
                 tuple(map(parse_node, node.children)))


def structure(nodes, observe):
    """核对落出股的数量和挂起的返回；捕获位置由实际图核对。"""
    fronts, parked = 1, []
    # 挂起异常未写明目标，可行数量构成闭区间。
    min_throws = max_throws = 0
    for index, node in enumerate(nodes):
        kind = node.kind
        check(kind in EVENTS, f"序列内的非法节点 {kind}")
        context = f"{kind} {' '.join(node.args)}"
        expected_props = {"at", "kind"} if kind == "leaf" else {"at"}
        check(len(node.args) == 1 and node.args[0] and set(dict(node.props)) == expected_props,
              f"{context} 的参数或属性无效")
        at = node.property("at")
        location = POSITION.fullmatch(at)
        allowed = location and (location[2] != "end" or kind in {"join", "leaf"})
        check(allowed and (kind != "leaf" or not location[2].startswith("#")), f"{context} 的位置无效 {at}")
        if kind == "join":
            resumed = [target for target in parked if target == at]
            parked = [target for target in parked if target != at]
            available = fronts + len(resumed)
            can_catch = location[2] != "end"
            catch_capacity = max_throws if can_catch else 0
            check(available + catch_capacity >= 2, f"{context} 没有至少两股可以汇合")
            if node.children:
                check(len(node.children) >= 2, f"{context} 单组汇合应省略 group")
                caught = sum(len(group.args) for group in node.children) - available
                check(0 <= caught <= catch_capacity, f"{context} 的分组须恰好划分全部来股")
                min_throws = max(0, min_throws - caught)
                max_throws -= caught
                fronts = 0
                for group in node.children:
                    check(group.kind == "group" and group.args and not group.props,
                          f"{context} 只允许带臂条件的 group")
                    tail, suspended, lower, upper = structure(group.children, observe)
                    fronts += tail
                    parked.extend(suspended)
                    min_throws += lower
                    max_throws += upper
            else:
                # 无 group 的汇合只给出来股下限。保留各种可行的挂起异常数，
                # 具体在哪个汇合恢复由实际形状核对。
                if can_catch:
                    min_throws = 0
                    max_throws -= max(0, 2 - available)
                fronts = 1
            continue
        check(fronts == 1, f"{context} 前缺少汇合，或前面的节点应在序列最后")
        if kind == "fork":
            check(len(node.children) >= 2, f"{context} 须有至少两臂")
            fronts = 0
            for arm in node.children:
                check(arm.kind == "arm" and len(arm.args) == 1 and arm.args[0] and not arm.props,
                      f"{context} 只允许带一个条件的 arm")
                tail, suspended, lower, upper = structure(arm.children, observe)
                fronts += tail
                parked.extend(suspended)
                min_throws += lower
                max_throws += upper
            continue
        check(index == len(nodes) - 1, f"{context} 只能是序列最后一个节点")
        fronts = 0
        if kind == "leaf":
            terminal = node.property("kind")
            check(terminal in TERMINALS and (terminal != "normal" or at == "prop:end"),
                  f"{context} 的终态或位置无效")
            fact_keys = set()
            for fact in node.children:
                check(fact.kind in FACTS and not fact.children and
                      len(fact.args) == (2 if fact.kind == "reg" else 1) and all(fact.args),
                      f"{context} 的事实无效 {fact.kind}")
                if fact.props:
                    check(fact.kind == "reg" and len(fact.props) == 1 and fact.props[0][0] == "ite-depth"
                          and re.fullmatch(r"[0-9]+", fact.props[0][1]),
                          f'{context} 的 {fact.kind} 只允许 reg 使用 ite-depth="非负十进制整数"')
                name = fact.args[0] if fact.kind == "reg" else None
                check(name is None or name in observe, f"{context} 的寄存器 {name} 没有登记 observe")
                key = fact.kind, name
                check(key not in fact_keys, f"{context} 有重复的事实 {key}")
                fact_keys.add(key)
            check(("guard", None) in fact_keys and (terminal != "normal" or ("return", None) in fact_keys)
                  and (terminal == "normal" or ("return", None) not in fact_keys),
                  f"{context} 须有 guard，正常终态还须有 return")
        elif node.children:
            fronts, suspended, lower, upper = structure(node.children, observe)
            parked.extend(suspended)
            min_throws += lower
            max_throws += upper
        elif kind == "ret":
            parked.append(f"{location[1]}:end")
        else:
            min_throws += 1
            max_throws += 1
    return fronts, parked, min_throws, max_throws


def parse(contents, scenario):
    try:
        document = tuple(map(parse_node, ckdl.parse(contents, version=2).nodes))
    except ckdl.ParseError as error:
        raise ShapeError(f"KDL 2.0 格式错误：{error}") from error
    check(document and document[0] == Shape("shape", (scenario,)), f"形状文件头须为 shape {scenario}")
    body = document[1:]
    observe = ()
    if body and body[0].kind == "observe":
        observe = body[0].args
        check(observe and len(set(observe)) == len(observe) and not body[0].props and not body[0].children,
              "observe 须列出互异的寄存器")
        body = body[1:]
    modes = {}
    for mode in body:
        check(mode.kind == "mode" and len(mode.args) == 1 and
              mode.args[0] in {"off", "merged", "recursive", "flat"} and mode.props in ((), (("profile", "long"),)),
              "mode 须为 off、merged、recursive 或 flat，可指定 profile=long")
        profile = "long" if mode.props else "default"
        key = profile, mode.args[0]
        check(key not in modes, f"重复的 mode {key}")
        fronts, parked, min_throws, _ = structure(mode.children, observe)
        check(not fronts and not parked and not min_throws,
              f"{key} 在入口块末尾仍有落出股或挂起股 {parked}，至少 {min_throws} 股异常")
        modes[key] = mode.children
    for profile in ("default", "long"):
        check(not ((profile, "merged") in modes and
                   any((profile, mode) in modes for mode in ("recursive", "flat"))),
              f"{profile} 同时登记了 merged 和单独的合并模式")
    check(bool(modes), "缺少 mode")
    return modes, observe


def events(nodes):
    for node in nodes:
        if node.kind in EVENTS:
            yield node
        yield from events(node.children)


def source_labels(source):
    labels = defaultdict(list)
    for line, text in enumerate(source.splitlines(), 1):
        comment = text.partition("//")[2]
        for kind, name in SOURCE_TAG.findall(comment):
            labels[kind, line].append(name)
    return labels


def verify_labels(modes, source):
    labels = source_labels(source)
    for nodes in modes.values():
        for node in events(nodes):
            function, place = POSITION.fullmatch(node.property("at")).groups()
            if not place.isdecimal():
                continue
            name, = node.args
            if name not in labels.get((node.kind, int(place)), ()):
                moved = [f"{function}:{line}" for (kind, line), names in labels.items()
                         if kind == node.kind and name in names]
                raise ShapeError(f"{node.kind} {name} 在源码的位置 {', '.join(moved) or '缺失'}，"
                                 f"形状填写 {function}:{place}")


def select_mode(modes, profile, mode):
    alias = mode if mode == "off" else "merged"
    for key in ((profile, mode), (profile, alias), ("default", mode), ("default", alias)):
        if key in modes:
            return modes[key], f"mode {key[1]}" + (" profile=long" if key[0] == "long" else "")
    raise ShapeError(f"缺少 {profile}/{mode} 的形状")


def smt_or(terms):
    terms = tuple(terms)
    return "false" if not terms else terms[0] if len(terms) == 1 else f"(or {' '.join(terms)})"


def smt_and(terms):
    terms = tuple(terms)
    return "true" if not terms else terms[0] if len(terms) == 1 else f"(and {' '.join(terms)})"


class InputGuards:
    def __init__(self, inputs, domain):
        self.inputs = tuple(inputs.items())
        self.domain = frozenset(domain)

    def condition(self, values, within=None):
        """在可达域内按单个输入取值分组，省去固定的前缀条件。"""
        chosen = frozenset(values)
        domain = self.domain if within is None else frozenset(within)
        check(chosen <= domain, f"条件包含域外输入 {sorted(chosen - domain)}")
        return self.describe(chosen, domain, 0)

    @cache
    def describe(self, chosen, domain, index):
        if not chosen:
            return "false"
        if chosen == domain:
            return "true"
        name, width = self.inputs[index]
        groups = defaultdict(list)
        whole = {values[index] for values in domain}
        for value in sorted(whole):
            selection = frozenset(values for values in domain if values[index] == value)
            suffix = self.describe(chosen & selection, selection, index + 1)
            if suffix != "false":
                groups[suffix].append(value)
        terms = []
        for suffix, values in groups.items():
            selector = smt_or(f"(= {name} #b{value:0{width}b})" for value in values)
            if len(values) == len(whole):
                selector = "true"
            terms.append(smt_and(term for term in (selector, suffix) if term != "true"))
        return smt_or(terms)

    def value(self, samples):
        groups = defaultdict(set)
        for values, term in sorted(samples.items()):
            groups[term].add(values)
        last = next(reversed(groups))
        result = last
        for term, values in reversed(list(groups.items())[:-1]):
            result = f"(ite {self.condition(values, samples)} {term} {result})"
        return result


class Comparison:
    def __init__(self, inputs, domain, seconds, replay, query, equivalence, *, output_dir=None):
        self.names = tuple(inputs)
        self.base = "\n".join(f"(declare-const {name} (_ BitVec {width}))" for name, width in inputs.items())
        whole = product(*(range(1 << width) for width in inputs.values()))
        self.guards = InputGuards(inputs, whole)
        self.domain = self.guards.condition(domain)
        self.seconds = seconds
        self.replay = replay
        self.query = query
        self.equivalence = equivalence
        self.output_dir = output_dir

    def difference(self, expected, actual, within):
        if expected == actual:
            return None
        guard = self.base + f"\n(assert {within})"
        answer = self.equivalence(guard, actual, expected, self.seconds)
        check(answer in {"sat", "unsat"}, f"Z3 等价检查没有结论 {answer}")
        if answer == "unsat":
            return None
        if not self.names:
            return "无符号输入"
        witness = self.replay(
            guard, self.query(f"(distinct {expected} {actual})", f"(get-value ({' '.join(self.names)}))"), self.seconds)
        return " ".join(witness.splitlines()[1:])

    def leaf_witness(self, smtlib, condition, terms):
        names = tuple(dict.fromkeys((*self.names, *terms)))
        if not names:
            return "无符号输入"
        response = self.replay(smtlib, self.query(condition, f"(get-value ({' '.join(names)}))"), self.seconds)
        lines = response.splitlines()
        if not lines or lines[0] != "sat" or len(lines) < 2:
            raise LeafProofError(f"Z3 未给出叶子反例 {response}")
        return " ".join(lines[1:])

    def compare_leaf(self, expected, actual, context):
        expected_facts = {(fact.kind, *fact.args[:-1]): fact.args[-1] for fact in expected.children}
        actual_facts = {(fact.kind, *fact.args[:-1]): fact.args[-1] for fact in actual.children}
        extra = actual_facts.keys() - expected_facts.keys()
        missing = expected_facts.keys() - actual_facts.keys()
        check(not extra and not missing,
              f"{context} 的叶子事实不全，期望缺少且实际多出 {sorted(extra)}，实际缺少 {sorted(missing)}")

        evidence = actual.evidence
        assert evidence is not None, "实际叶子必须关联交付路径的 SMT 守卫"
        guard = ("guard",)
        expected_guard, projected_guard = expected_facts[guard], actual_facts[guard]
        # 逆向检查在独立的输入域内进行，包含执行确实排除的输入。
        outside = f"(and {expected_guard} (not {projected_guard}))"
        # 单独检查期望值只引用场景输入，防止引用求解器内部的自由符号。
        terms = [term for key, term in expected_facts.items() if key != guard]
        declarations = "".join(f"\n(assert (= {term} {term}))" for term in terms)
        verdict = self.replay(self.base + declarations, self.query(outside), self.seconds)
        if verdict not in {"sat", "unsat"}:
            raise LeafProofError(f"{context} > guard 的覆盖证明没有结论 {verdict}")
        if verdict == "sat":
            witness = self.leaf_witness(self.base, outside, ())
            raise ShapeError(f"{context} > guard 期望覆盖实际不可达的输入，反例 {witness}")

        # 正向守卫检查和值等价检查都保留交付路径上的所有符号与约束。
        obligations = [(guard, f"(not {expected_guard})", ())]
        for key, term in expected_facts.items():
            if key != guard:
                values = term, actual_facts[key]
                obligations.append((key, f"(distinct {' '.join(values)})", values))
        requests = "".join(self.query(predicate) for _, predicate, _ in obligations)
        responses = self.replay(evidence.smtlib, requests, self.seconds).splitlines()
        if len(responses) != len(obligations):
            raise LeafProofError(f"{context} 的叶子证明输出不完整 {responses}")
        for (key, predicate, values), answer in zip(obligations, responses, strict=True):
            if answer not in {"sat", "unsat"}:
                raise LeafProofError(f"{context} > {' '.join(key)} 的等价证明没有结论 {answer}")
        for (key, predicate, values), answer in zip(obligations, responses, strict=True):
            if answer == "sat":
                witness = self.leaf_witness(evidence.smtlib, predicate, values)
                raise ShapeError(f"{context} > {' '.join(key)} 期望 {expected_facts[key]}，"
                                 f"实际 {actual_facts[key]}，反例 {witness}")

        depth_facts = [fact for fact in expected.children if fact.props]
        if depth_facts:
            measures = IteDepth(evidence.smtlib, (term for key, term in actual_facts.items() if key != guard))
            for fact in depth_facts:
                name = fact.args[0]
                wanted = fact.property("ite-depth")
                term = actual_facts["reg", name]
                depth, definitions = measures.measure(term)
                if str(depth) == (wanted.lstrip("0") or "0"):
                    continue
                description = measures.describe(term, definitions)
                if len(description) > 2000:
                    assert self.output_dir is not None, "长 SMT-LIB 项须有场景输出目录"
                    digest = sha256(description.encode("utf-8")).hexdigest()[:16]
                    path = self.output_dir / f"ite-depth-{digest}.txt"
                    path.write_text(description + "\n", encoding="utf-8")
                    description = f"{description[:2000]}…（全文见 {path}）"
                raise ShapeError(f"{context} > reg {name} 期望层数 {wanted}，实际层数 {depth}，"
                                 f"层数不符，需查原因。实际项及其绑定\n{description}")

    def compare_blocks(self, expected, actual, context, within):
        for left, right in zip(expected, actual):
            place = f"{context} > {left.kind} {left.args[0]}"
            check((left.kind, left.args, left.props) == (right.kind, right.args, right.props),
                  f"{place} 期望 {left.kind} {left.args} {dict(left.props)}，"
                  f"实际 {right.kind} {right.args} {dict(right.props)}")
            if left.kind in {"fork", "join"}:
                self.compare_arms(left.children, right.children, place, right.domain or within)
            elif left.kind == "leaf":
                self.compare_leaf(left, right, place)
            else:
                self.compare_blocks(left.children, right.children, place, within)
        if len(expected) != len(actual):
            tail = expected[len(actual):] or actual[len(expected):]
            side = "少了" if len(expected) > len(actual) else "多了"
            check(False, f"{context} {side} {tail[0].kind} {tail[0].args[0]} {dict(tail[0].props)}")

    def compare_arms(self, expected, actual, context, within):
        unmatched = list(actual)
        for arm in expected:
            differences = []
            subtree_errors = []
            for index, other in enumerate(unmatched):
                if arm.kind != other.kind or len(arm.args) != len(other.args):
                    continue
                terms = list(other.args)
                for term in arm.args:
                    for candidate in terms:
                        witness = self.difference(term, candidate, within)
                        if witness is None:
                            terms.remove(candidate)
                            break
                        differences.append(f"期望 {term}，实际 {candidate}，反例 {witness}")
                    else:
                        break
                else:
                    domain = smt_and((within, smt_or(other.args)))
                    try:
                        self.compare_blocks(arm.children, other.children, f"{context} > {arm.kind} {arm.args}", domain)
                    except ShapeError as error:
                        subtree_errors.append(error)
                        continue
                    unmatched.pop(index)
                    break
            else:
                if subtree_errors:
                    raise subtree_errors[0]
                detail = differences[0] if differences else f"实际剩余 {[item.args for item in unmatched]}"
                raise ShapeError(f"{context} > {arm.kind} {arm.args} 少了对应的臂或分组，{detail}")
        check(not unmatched, f"{context} 多了臂或分组 {[item.args for item in unmatched]}")

    def check(self, expected, actual, context):
        self.compare_blocks(expected, actual, context, self.domain)


def render(node, depth=0):
    def argument(index, value):
        smt = node.kind in {"arm", "group", "guard", "return"} or (node.kind == "reg" and index == 1)
        reserved = {"true", "false", "null", "inf", "-inf", "nan"}
        if not smt and value not in reserved and re.fullmatch(r"[-a-zA-Z_][\w-]*", value):
            return value
        return json.dumps(value, ensure_ascii=False)

    args = [argument(index, arg) for index, arg in enumerate(node.args)]
    props = [f"{name}={json.dumps(value, ensure_ascii=False)}" for name, value in node.props]
    indent = "    " * depth
    header = indent + " ".join((node.kind, *args, *props))
    if not node.children:
        return header
    return "\n".join((header + " {", *(render(child, depth + 1) for child in node.children), indent + "}"))


def render_file(scenario, observe, cells):
    def modes(profile):
        off, recursive, flat = (cells.get((profile, mode)) for mode in ("off", "recursive", "flat"))
        yield "off", off
        if recursive == flat:
            yield "merged", recursive
        else:
            yield "recursive", recursive
            yield "flat", flat

    lines = [render(Shape("shape", (scenario,)))]
    if observe:
        lines.append(render(Shape("observe", observe)))
    default = dict(modes("default"))
    for profile in ("default", "long"):
        for mode, nodes in modes(profile):
            if nodes is None:
                continue
            if profile == "long" and nodes == default.get(mode, default.get("merged") if mode != "off" else None):
                continue
            props = (("profile", "long"),) if profile == "long" else ()
            lines.extend(("", render(Shape("mode", (mode,), props, nodes))))
    return "\n".join(lines) + "\n"
