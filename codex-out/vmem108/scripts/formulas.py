"""比较两个完整 DAG 内联后的观测公式，以结构相等判定观测等同。"""

import argparse
import json
import re
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "directory",
    type=Path,
    nargs="?",
    default=Path(__file__).resolve().parents[1] / "semantic",
    help="含 base、candidate 两份导出 DAG 的目录，默认使用 C_SH",
)
directory = parser.parse_args().directory

# 用完整元组相等性合并相同子项。保存连续编号，避免内联长守卫时复制表达式树。
terms = {}
nodes = []


def intern(key):
    if key not in terms:
        terms[key] = len(nodes)
        nodes.append(key)
    return terms[key]


truth, false, neg = [intern(x) for x in ["true", "false", "not"]]
conj, disj, eq, ite = [intern(x) for x in ["and", "or", "=", "ite"]]


def call(seq):
    if not seq:
        return intern(())
    op, *args = seq
    if op == neg:
        (a,) = args
        if a in (truth, false):
            return false if a == truth else truth
        sub = nodes[a]
        if isinstance(sub, tuple) and len(sub) == 2 and sub[0] == neg:
            return sub[1]
    if op in (conj, disj):
        neutral, zero = (truth, false) if op == conj else (false, truth)
        if zero in args:
            return zero
        args = sorted(set(args) - {neutral})
        if len(args) < 2:
            return args[0] if args else neutral
    if op == eq and len(args) == 2:
        if args[0] == args[1]:
            return truth
        args.sort()
    if op == ite and len(args) == 3:
        c, a, b = args
        if c == truth or a == b:
            return a
        if c == false:
            return b
    return intern((op, *args))


tokens = re.compile(r"\(|\)|\|[^|]*\||[^\s()|]+")


def term(s, env, binder=None):
    stack = [[]]
    for m in tokens.finditer(s):
        token = m[0]
        if token == "(":
            stack.append([])
        elif token == ")":
            group = stack.pop()
            stack[-1].append(call(group))
        else:
            if token.startswith("v") and token[1:].isdigit():
                assert token in env or token == binder, ("未绑定引用", token)
            stack[-1].append(env[token] if token in env else intern(token))
    assert len(stack) == len(stack[0]) == 1
    return stack[0][0]


def read(tag):
    path = directory / tag / "dag-0.json"
    data = json.loads(path.read_text())
    rows = data.pop("definitions")
    abbrev = {}
    # 缓存只序列化部分 DefAttrs。相邻的声明及无条件、非递归等式
    # 本身已足够作定义替换；原输入若受此等式约束，也在前态中同时替换。
    for prev, r in zip(rows, rows[1:]):
        if r["kind"] != "assert" or prev["kind"] != "declare_const":
            continue
        match = re.fullmatch(r"\(assert \(= (v\d+) (.+)\)\)", r["smtlib"])
        if (
            match
            and match[1] == prev["symbol"]
            and match[1] not in tokens.findall(match[2])
        ):
            assert match[1] not in abbrev
            abbrev[match[1]] = match[2]
    env, assertions, free, types = {}, set(), [], set()
    declared_names = set()
    for r in rows:
        op = r["kind"]
        s = r["smtlib"]
        name = r.get("symbol")
        if op in ("declare_const", "define_const"):
            assert name not in declared_names, ("符号被重复绑定", name)
            declared_names.add(name)
        if op == "declare_const":
            if name not in abbrev:
                ty = json.dumps(r["type"], sort_keys=True)
                env[name] = intern(("外部声明", len(free), ty))
                free.append(ty)
        elif op == "define_const":
            # define-const 的最后一项是定义右侧。
            node = nodes[term(s, env, name)]
            assert len(node) == 4 and nodes[node[0]] == "define-const"
            env[name] = node[3]
        elif op == "assert":
            match = re.match(r"\(assert \(= (v\d+) ", s)
            if (
                match
                and match[1] in abbrev
                and s == "(assert (= " + match[1] + " " + abbrev[match[1]] + "))"
            ):
                name = match[1]
                assert name not in env
                env[name] = term(abbrev[name], env)
            else:
                node = nodes[term(s, env)]
                assert nodes[node[0]] == "assert" and len(node) == 2
                if node[1] != truth:
                    assertions.add(node[1])
        elif op == "define_enum":
            types.add(s)
        else:
            raise ValueError(op)

    def observe(v):
        if isinstance(v, list):
            return [observe(x) for x in v]
        if isinstance(v, dict):
            if "smtlib" in v:
                return [term(v["smtlib"], env), v["type"]]
            return {k: observe(x) for k, x in v.items()}
        return v

    state = data["state"]
    return dict(
        终止=data["terminal"],
        前态=observe(state["pre"]),
        后态=observe(state["post"]),
        结果=observe(state["result"]),
        访存=observe(state["memory"]),
        断言=assertions,
        自由声明=free,
        枚举=types,
    ), len(abbrev)


(a, na), (b, nb) = [read(t) for t in ["base", "candidate"]]
summary = dict(
    等同={k: a[k] == b[k] for k in a},
    辅助等式=[na, nb],
    归一断言=[len(a["断言"]), len(b["断言"])],
    前态相等字段=sum(a["前态"][k] == b["前态"][k] for k in a["前态"]),
    后态相等字段=sum(a["后态"][k] == b["后态"][k] for k in a["后态"]),
    访存相等数=sum(x == y for x, y in zip(a["访存"], b["访存"])),
    公共断言=len(a["断言"] & b["断言"]),
)
(directory / "formulas.json").write_text(
    json.dumps(summary, ensure_ascii=False, indent=2) + "\n"
)
print(summary)
assert all(summary["等同"].values()), "两份 DAG 仍有未能证明等同的公式"
