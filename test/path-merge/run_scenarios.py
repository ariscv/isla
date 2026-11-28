#!/usr/bin/env python3
"""用 property 的完成路径核对 path merge 场景。"""

import argparse
import itertools
import json
import os
import re
import subprocess
import sys
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
PROPERTY = HERE.parent / "property"
MODES = ("off", "recursive", "flat")
PROFILES = ("default", "long")
NAME = re.compile(r"[A-Za-z_]\w*\Z", re.ASCII)
SCALAR = r"(?:true|false|#[bx][0-9a-fA-F]+)"
TERM = re.compile(rf"{SCALAR}|[A-Za-z_][\w!]*", re.ASCII)
DEFAULTS = {
    "expect_paths_unmerged": 2,
    "expect_paths_merged": 1,
    "modes": list(MODES),
    "status": "ready",
    "title": "",
    "intent": "",
    "reason": "",
    "must_merge": "",
    "must_not_merge": "",
    "inputs": {},
    "registers": [],
    "observe": "out_value",
    "ordered_events": False,
    "ordered_memory_events": True,
    "register_reads": {},
    "assertion_inputs": None,
    "sequential_ram": False,
    "reverse_region_ready": False,
    "assertion_failures": [],
    "initialized_registers": [],
    "merge_concrete_values": None,
    "expect_local_rejection": None,
    "expect_prefix_rejection": None,
    "require_coi_slice": False,
    "path_merge": {},
    "const_primops": {},
    "expected_outcomes": [],
    "root_rejection": None,
    "tail_function": None,
}


class CheckError(Exception):
    """配置、执行或语义错误。"""


def require(condition, detail):
    if not condition:
        raise CheckError(detail)


def input_domain(scene):
    return list(itertools.product(*(range(1 << width) for width in scene["inputs"].values())))


def valid_scalar(value):
    return isinstance(value, str) and re.fullmatch(r"true|false|#b[01]+|#x[0-9a-fA-F]+", value)


def valid_hex(value):
    return isinstance(value, str) and re.fullmatch(r"0x[0-9a-fA-F]+", value)


def read_scene(path):
    source = path.read_text(encoding="utf-8")
    header = re.match(r"\A// --- TOML\n((?://[^\n]*\n)*)// ---\n", source)
    require(header, "需要 // --- TOML 元数据块")
    metadata = tomllib.loads("\n".join(line[2:].removeprefix(" ") for line in header[1].splitlines()))
    require(not (metadata.keys() - DEFAULTS.keys() - {"id", "group"}), "存在未知元数据字段")
    scene = {**DEFAULTS, "id": path.stem, "group": path.stem[0], **metadata}
    require(re.fullmatch(r"[A-I][1-9]\d*-[a-z0-9]+(?:-[a-z0-9]+)*", path.stem), "场景文件名无效")
    require(scene["id"] == path.stem and scene["group"] == path.stem[0], "id、group 须与文件名一致")
    for key in ("title", "intent", "reason", "must_merge", "must_not_merge"):
        require(isinstance(scene[key], str), f"{key} 须是字符串")
    scene["title"] = scene["title"].strip() or path.stem
    scene["intent"] = scene["intent"].strip() or f"核对{scene['title']}的完成路径与观测值。"
    require(scene["status"] in ("ready", "xfail", "todo"), "status 须为 ready、xfail 或 todo")
    require(scene["status"] == "ready" or scene["reason"].strip(), "xfail 和 todo 须说明 reason")
    require(isinstance(scene["modes"], list) and len(scene["modes"]) == len(MODES)
            and all(mode in scene["modes"] for mode in MODES), "modes 必须包含 off、recursive、flat 各一次")
    expected = scene["expected_outcomes"]
    require(isinstance(expected, list), "expected_outcomes 须逐项列出输入、值和事件")
    access_spec = any(isinstance(row, dict) and "accesses" in row for row in expected)
    for key in ("expect_paths_unmerged", "expect_paths_merged"):
        if access_spec and key not in metadata:
            scene[key] = None
        else:
            require(type(scene[key]) is int and scene[key] >= 0, f"{key} 须是非负整数")
    for key in ("ordered_events", "ordered_memory_events", "sequential_ram", "reverse_region_ready", "require_coi_slice"):
        require(type(scene[key]) is bool, f"{key} 须是布尔值")
    reads = scene["register_reads"]
    require(isinstance(reads, dict) and all(NAME.fullmatch(name) and type(count) is int and count >= 0
                                            for name, count in reads.items()),
            "register_reads 须是寄存器名到非负读取次数的表")
    merge_concrete = scene["merge_concrete_values"]
    require(merge_concrete is None or type(merge_concrete) is bool, "merge_concrete_values 须是布尔值")
    local_rejection = scene["expect_local_rejection"]
    require(local_rejection is None or (isinstance(local_rejection, str) and NAME.fullmatch(local_rejection)),
            "expect_local_rejection 须为区域拒绝枚举名")
    require(scene["expect_prefix_rejection"] in (None, "UnknownDeferredMode"),
            "expect_prefix_rejection 当前支持 UnknownDeferredMode")
    inputs = scene["inputs"]
    require(isinstance(inputs, dict) and all(NAME.fullmatch(name) and type(width) is int and width > 0
                                             for name, width in inputs.items()), "inputs 须是寄存器名到正位宽的表")
    assertion_inputs = scene["assertion_inputs"]
    require(assertion_inputs is None or (isinstance(assertion_inputs, list)
            and all(isinstance(row, list) and len(row) == len(inputs)
                    and all(type(value) is int and 0 <= value < (1 << width)
                            for value, width in zip(row, inputs.values()))
                    for row in assertion_inputs)), "assertion_inputs 须列出失败断言的完整输入取值")
    registers = scene["registers"]
    require(isinstance(registers, list) and all(isinstance(name, str) and NAME.fullmatch(name) for name in registers),
            "registers 须是观测寄存器名列表")
    observe = scene["observe"]
    require(isinstance(observe, str) and NAME.fullmatch(observe), "observe 须是返回值观测寄存器名")
    initialized = scene["initialized_registers"]
    require(isinstance(initialized, list) and all(isinstance(name, str) and NAME.fullmatch(name) for name in initialized),
            "initialized_registers 须为寄存器名列表")
    errors = scene["assertion_failures"]
    require(isinstance(errors, list) and all(isinstance(row, list) and len(row) == len(inputs)
                and all(type(n) is int and 0 <= n < 1 << w for n, w in zip(row, inputs.values())) for row in errors),
            "assertion_failures 必须列出断言失败对应的完整输入")
    names = [*inputs, observe, *registers]
    require(len(names) == len(set(names)), "inputs、observe、registers 的寄存器名须各不相同")
    primops = scene["const_primops"]
    require(isinstance(primops, dict) and all(name and isinstance(value, str) for name, value in primops.items()),
            "const_primops 须为原语名到值字符串的表")
    overrides = scene["path_merge"]
    require(isinstance(overrides, dict) and all(NAME.fullmatch(key) and type(value) in (bool, int, str)
                                               for key, value in overrides.items())
            and not (overrides.keys() & {"enabled", "strategy"}),
            "path_merge 须逐项设置路径合并标量选项，enabled 和 strategy 由运行模式指定")
    rejection = scene["root_rejection"]
    require(rejection is None or (isinstance(rejection, dict)
            and rejection.keys() == {"function", "branch_pc", "pc", "stage", "reason"}
            and all(isinstance(rejection[key], str) and NAME.fullmatch(rejection[key])
                    for key in ("function", "stage", "reason"))
            and all(type(rejection[key]) is int and rejection[key] >= 0 for key in ("branch_pc", "pc"))),
            "root_rejection 须登记根入口、拒绝指令、阶段和原因")
    tail = scene["tail_function"]
    require(tail is None or (isinstance(tail, str) and NAME.fullmatch(tail)), "tail_function 须为函数名")
    if expected:
        domain = set(input_domain(scene))
        seen = set()
        for row in expected:
            event_key = "accesses" if access_spec else "writes"
            keys = {"input", "values", event_key}
            require(isinstance(row, dict) and keys <= row.keys() <= keys | {"exception"},
                    f"逐输入规格须包含 input、values 和 {event_key}")
            values, events = row["values"], row[event_key]
            require(isinstance(row["input"], list) and all(type(value) is int for value in row["input"]),
                    "规格输入须为整数列表")
            key = tuple(row["input"])
            require(key in domain and key not in seen, f"规格输入越界或重复 {key}")
            seen.add(key)
            require(isinstance(values, dict) and values.keys() == {observe, *registers}
                    and all(valid_scalar(value) for value in values.values()),
                    f"规格输入 {key} 须列出全部观测寄存器的布尔值或位向量")
            require(isinstance(events, list), f"规格输入 {key} 的 {event_key} 须为列表")
            for event in events:
                require(isinstance(event, dict), f"规格输入 {key} 的事件须为表")
                if access_spec and "register" in event:
                    require(event.keys() == {"register", "data"} and isinstance(event["register"], str)
                            and event["register"] in reads and valid_scalar(event["data"]),
                            f"规格输入 {key} 须列出已登记的寄存器读取及数据")
                    continue
                fields = {"address", "bytes", "data"}
                if access_spec:
                    fields.add("operation")
                require(event.keys() == fields and (not access_spec or event["operation"] in ("read", "write"))
                        and valid_hex(event["address"]) and valid_hex(event["data"])
                        and type(event["bytes"]) is int and event["bytes"] > 0
                        and int(event["data"], 16) < 1 << (8 * event["bytes"]),
                        f"规格输入 {key} 须列出访存的地址、字节数和数据")
            if "exception" in row:
                exception = row["exception"]
                require(isinstance(exception, dict) and exception.keys() == {"constructor", "payload"}
                        and isinstance(exception["constructor"], str) and NAME.fullmatch(exception["constructor"])
                        and valid_scalar(exception["payload"]), f"规格输入 {key} 须登记异常构造子和标量载荷")
        require(seen == domain, f"逐输入规格未覆盖全域，缺少 {sorted(domain - seen)}")
    scene["source"] = source[header.end():]
    return scene


def run(command, seconds, *, cwd=None, script=None, env=None):
    try:
        return subprocess.run(command, input=script, capture_output=True, text=True, cwd=cwd, env=env,
                              timeout=seconds, check=False)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise CheckError(f"{Path(command[0]).name} 执行失败（外限 {seconds}s）\n{error}") from error


def replay(guard, commands, seconds):
    result = run(["z3", "-in", "-smt2"], seconds, script=f"{guard}\n{commands}\n")
    require(result.returncode == 0 and not result.stderr and "(error" not in result.stdout,
            f"Z3 重放失败\n{result.stdout}{result.stderr}")
    return result.stdout.strip()


def smt_and(terms):
    return f"(and {' '.join(terms)})" if terms else "true"


def query(condition, after=""):
    return f"(push 1)\n(assert {condition})\n(check-sat)\n{after}\n(pop 1)\n"


def register_term(registers, name):
    require(name in registers, f"完成路径缺少已初始化的观测寄存器 {name}")
    return registers[name]


def model_values(guard, requests, seconds):
    script = "".join(query(cond, f"(get-value ({' '.join(terms)}))") for cond, terms in requests)
    raw = replay(guard, script, seconds)
    models = re.split(r"(?m)^sat\s*\n", raw)
    require(models[0] == "" and len(models) == len(requests) + 1, f"Z3 观测结果异常\n{raw}")
    for (_, terms), model in zip(requests, models[1:]):
        pattern = r"\(\s*" + rf"\((?:{TERM.pattern})\s+({SCALAR})\)\s*" * len(terms) + r"\)"
        match = re.fullmatch(pattern, model.strip())
        require(match, f"Z3 观测值须为布尔值或位向量\n{model}")
        yield match.groups()


def path_outcomes(path, scene, domain, seconds):
    inputs = scene["inputs"]
    terminal = path.get("terminal")
    names = [] if terminal == "assertion_failure" else [scene["observe"], *scene["registers"]]
    registers = path["register_values"]
    input_terms = [register_term(registers, name) for name in inputs]
    state_terms = [register_term(registers, name) for name in names]
    if terminal != "uncaught_exception":
        names.insert(0, "prop")
        state_terms.insert(0, path["return_value"])
    if terminal == "uncaught_exception":
        state_terms.append(path["exception"]["payload"])
        names.append("exception_payload")
    for name in scene["initialized_registers"]:
        state_terms.append(register_term(path["register_initialized"], name))
        names.append(f"initialized({name})")
    require(all(TERM.fullmatch(term) for term in input_terms + state_terms),
            "场景观测须为可重放的布尔值或位向量，请在 Sail 中投影复合值")
    guard = path["guard_smtlib"]
    conditions = [
        smt_and([f"(= {term} (_ bv{value} {width}))"
                 for term, value, width in zip(input_terms, values, inputs.values())])
        for values in domain
    ]
    replies = replay(guard, "".join(query(cond) for cond in conditions), seconds).splitlines()
    require(len(replies) == len(domain) and set(replies) <= {"sat", "unsat"}, f"Z3 守卫结果异常 {replies}")
    reachable = [(values, cond) for values, cond, reply in zip(domain, conditions, replies) if reply == "sat"]
    require(reachable, "导出的可满足路径在观测输入域中没有对应取值")

    access_spec = any("accesses" in row for row in scene.get("expected_outcomes", ()))
    memory = path["memory_events"]
    reads = [event for event in path["register_reads"] if event["register"] in scene["register_reads"]]
    events = memory + reads
    predicates = path["memory_event_guards"]
    require(len(predicates) == len(memory), "访存事件与逐事件守卫数量不符")
    predicates = predicates + [event["guard_smtlib"] for event in reads]
    guard_terms = []
    for index, predicate in enumerate(predicates):
        if predicate in ("true", "false"):
            guard_terms.append(predicate)
        else:
            alias = f"isla_observed_event_guard_{index}"
            guard += f"\n(define-fun {alias} () Bool {predicate})"
            guard_terms.append(alias)
    requests = [(cond, guard_terms) for _, cond in reachable]
    enabled = model_values(guard, requests, seconds) if events else itertools.repeat(())
    projections = []
    requests = []
    for (_, cond), evaluated in zip(reachable, enabled):
        require(set(evaluated) <= {"true", "false"}, "事件条件须为布尔值")
        active_memory, active_reads, active_accesses = [], [], []
        terms = state_terms.copy()
        for index, (event, active) in enumerate(zip(events, evaluated)):
            if active == "true":
                fields = {key: value for key, value in event.items() if key not in ("guard_smtlib", "trace_index")}
                if access_spec:
                    active_accesses.append((event["trace_index"], fields))
                if index < len(memory):
                    require(fields["kind"] is not None, "场景的访存 kind 须为具体值")
                    active_memory.append(fields)
                    keys = ("address", "data", "tag")
                else:
                    active_reads.append(fields)
                    keys = ("data",)
                terms.extend(fields[key] for key in keys if fields[key] is not None)
        require(all(TERM.fullmatch(term) for term in terms),
                "生效事件的观测值须为可重放的布尔值或位向量")
        guard_equalities = [f"(= {term} {value})" for term, value in zip(guard_terms, evaluated)]
        projections.append((active_memory, active_reads, active_accesses, guard_equalities))
        requests.append((smt_and([cond, *guard_equalities]), terms))

    # 只取生效事件的值，再证明事件是否生效及其观测值都由输入唯一决定。
    mismatches = []
    outcomes = {}
    for ((values, cond), (_, terms), (active_memory, active_reads, active_accesses, equalities), observed) in zip(
            reachable, requests, projections, model_values(guard, requests, seconds)):
        equalities.extend(f"(= {term} {value})" for term, value in zip(terms, observed))
        mismatches.append(f"(and {cond} (not {smt_and(equalities)}))")
        accesses = iter(observed[len(state_terms):])
        for event in active_memory:
            event["address"] = next(accesses)
            event["data"] = next(accesses)
            if event["tag"] is not None:
                event["tag"] = next(accesses)
        for event in active_reads:
            event["data"] = next(accesses)
        if not scene["ordered_memory_events"]:
            active_memory.sort(key=lambda event: json.dumps(event, sort_keys=True))
        if not scene["ordered_events"]:
            active_reads.sort(key=lambda event: (event["register"], event["accessors"], event["data"]))
        outcomes[values] = {"值": dict(zip(names, observed)), "访存": active_memory, "ReadReg": active_reads}
        if access_spec:
            outcomes[values]["访问顺序"] = [event for _, event in sorted(active_accesses, key=lambda entry: entry[0])]
        if terminal is not None:
            outcomes[values]["终态"] = terminal
        if terminal == "uncaught_exception":
            outcomes[values]["异常构造子"] = path["exception"]["constructor"]
    result = replay(guard, f"(assert (or {' '.join(mismatches)}))\n(check-sat)", seconds)
    require(result == "unsat", f"观测或事件生效条件无法证明唯一（{result}）。把自由选择或访存读值登记为输入")
    for values, outcome in outcomes.items():
        for name, count in scene["register_reads"].items():
            actual = sum(event["register"] == name for event in outcome["ReadReg"])
            require(actual == count, f"输入 {values} 的 ReadReg({name}) 期望 {count} 次，实际 {actual} 次")
    return outcomes


def assertion_partition(assertions, scene, seconds):
    inputs = scene["inputs"]
    domain = input_domain(scene)
    reached = set()
    for leaf in assertions:
        terms = [register_term(leaf["register_values"], name) for name in inputs]
        require(all(TERM.fullmatch(term) for term in terms), "失败断言的输入须可重放")
        probes = [query(smt_and([f"(= {term} (_ bv{value} {width}))"
                                for term, value, width in zip(terms, values, inputs.values())]))
                  for values in domain]
        replies = replay(leaf["guard_smtlib"], "".join(probes), seconds).splitlines()
        require(len(replies) == len(domain) and set(replies) <= {"sat", "unsat"},
                f"失败断言守卫结果异常 {replies}")
        members = {values for values, reply in zip(domain, replies) if reply == "sat"}
        require(members and reached.isdisjoint(members), "失败断言须各自可达且守卫互斥")
        reached.update(members)
    return reached


def summarize_paths(paths, scene, seconds):
    domain = input_domain(scene)
    outcomes, partition = {}, []
    for path in paths:
        values = path_outcomes(path, scene, domain, seconds)
        if path.get("terminal") is None:
            partition.append(tuple(sorted(values)))
        for key, value in values.items():
            require(key not in outcomes or (not path.get("terminal") and outcomes[key] == value),
                    f"同一输入 {key} 有不同结果或重复错误终态")
            outcomes[key] = value
    failures = [key for key, value in outcomes.items() if value.get("终态") == "assertion_failure"]
    require(sorted(failures) == sorted(map(tuple, scene["assertion_failures"])), f"断言错误输入与预期不一致 {failures}")
    return outcomes, sorted(partition)


def bits(term):
    return int(term[2:], 2 if term.startswith("#b") else 16)


def scalar(term):
    if term in ("true", "false"):
        return term
    return (len(term[2:]) * (1 if term.startswith("#b") else 4), bits(term))


def verify_expected_outcomes(scene, outcomes):
    expected = {tuple(row["input"]): row for row in scene["expected_outcomes"]}
    if not expected:
        return
    require(expected.keys() == outcomes.keys(),
            f"规格与执行的输入域不同，缺少 {sorted(expected.keys() - outcomes.keys())}，"
            f"多出 {sorted(outcomes.keys() - expected.keys())}")
    for inputs, row in expected.items():
        outcome = outcomes[inputs]
        exception = row.get("exception")
        if exception is not None:
            require(outcome.get("终态") == "uncaught_exception"
                    and outcome["异常构造子"] == exception["constructor"]
                    and scalar(outcome["值"]["exception_payload"]) == scalar(exception["payload"]),
                    f"输入 {inputs} 的未捕获异常与规格不同 {outcome}")
        else:
            require("终态" not in outcome and outcome["值"]["prop"] == "true",
                    f"输入 {inputs} 应到达返回 true 的正常出口，实际 {outcome}")
        for name, value in row["values"].items():
            actual = outcome["值"][name]
            require(scalar(actual) == scalar(value), f"输入 {inputs} 的 {name} 期望 {value}，实际 {actual}")
        if "accesses" in row:
            actual = [
                ("ReadReg", event["register"], scalar(event["data"])) if "register" in event
                else (event["operation"], hex(bits(event["address"])), event["bytes"], hex(bits(event["data"])))
                for event in outcome["访问顺序"]
            ]
            expected_accesses = [
                ("ReadReg", event["register"], scalar(event["data"])) if "register" in event
                else (event["operation"], hex(int(event["address"], 16)), event["bytes"], hex(int(event["data"], 16)))
                for event in row["accesses"]
            ]
            require(actual == expected_accesses,
                    f"输入 {inputs} 的访问顺序期望 {expected_accesses}，实际 {actual}")
            continue
        writes = [(bits(event["address"]), event["bytes"], bits(event["data"])) for event in outcome["访存"]
                  if event["operation"] == "write"]
        expected_writes = [(int(write["address"], 16), write["bytes"], int(write["data"], 16))
                           for write in row["writes"]]
        require(writes == expected_writes, f"输入 {inputs} 的写入序列期望 {expected_writes}，实际 {writes}")


def semantic_difference(baseline, other):
    for inputs in sorted(baseline.keys() | other.keys()):
        if baseline.get(inputs) != other.get(inputs):
            return f"输入 {inputs} 的语义不同\n关闭合并 {baseline.get(inputs)}\n开启合并 {other.get(inputs)}"
    return None


@dataclass
class ModeResult:
    count: int | None = None
    status: str = "FAIL"
    observations: tuple | None = None
    errors: list = field(default_factory=list)
    assertions: list = field(default_factory=list)
    diagnostics: dict | None = None
    reverse_diagnostics: dict | None = None


def rejects_as(row, reason):
    # 旧日志用下划线分词，固化诊断也可携带枚举限定名。
    observed = (row.get("reason") or "").rsplit("::", 1)[-1]
    return observed.replace("_", "").casefold() == reason.casefold()


def config_text(scene, profile, mode):
    enabled = mode != "off"
    includes = [str(ROOT / "configs/plain.toml")]
    if profile == "long":
        includes.append(str(HERE / "long.toml"))
    options = {"enabled": enabled, "strategy": mode if enabled else "recursive",
               "ordered_events": scene["ordered_events"]}
    if scene["merge_concrete_values"] is not None:
        options["merge_concrete_values"] = scene["merge_concrete_values"]
    if scene["assertion_inputs"] is not None:
        options["arm_error_leaf"] = True
    if enabled and scene["expect_prefix_rejection"] is not None:
        options.update(defer_exit_check=True, partial_commit_deferred_mode=True, partial_commit_prefix=True)
    diagnostics = {}
    if enabled and scene["require_coi_slice"]:
        options.update(incremental_choice_dag=True, coi_query_slicing=True, defer_exit_check=True)
        diagnostics["probe_query_timings"] = True
    if scene["tail_function"]:
        diagnostics["call_census"] = True
    options.update(scene["path_merge"])
    settings = [f"includes = {json.dumps(includes, ensure_ascii=False)}"]
    for table, values in (("execution_limits.path_merge", options),
                          ("execution_limits.path_merge.diagnostics", diagnostics),
                          ("const_primops", scene["const_primops"])):
        if values:
            settings.append(f"\n[{table}]")
            settings.extend(f"{json.dumps(key, ensure_ascii=False)} = {json.dumps(value, ensure_ascii=False)}"
                            for key, value in values.items())
    return "\n".join(settings) + "\n"


def matches_root_rejection(row, expected):
    if row.get("kind") != "merge_root_end" or not row.get("failure"):
        return False
    origin, failure = row["origin"], row["failure"]
    return (origin["function"] == expected["function"] and origin["pc"] == expected["branch_pc"]
            and failure["at"]["function"] == expected["function"] and failure["at"]["pc"] == expected["pc"]
            and failure["stage"] == expected["stage"] and rejects_as(failure, expected["reason"]))


def run_mode(scene, shape, profile, mode, binary, directory, seconds, *, reverse=False):
    result = ModeResult()
    output_name = f"{mode}-reverse" if reverse else mode
    target = directory / f"{output_name}.paths.json"
    target.unlink(missing_ok=True)
    stats = directory / f"{output_name}.stats.json"
    stats.unlink(missing_ok=True)
    config = directory / f"{mode}.toml"
    enabled = mode != "off"
    expected = scene["expect_paths_merged" if enabled else "expect_paths_unmerged"]
    expected_failures = scene["assertion_inputs"]
    local_rejection = scene["expect_local_rejection"] if enabled else None
    prefix_rejection = scene["expect_prefix_rejection"] if enabled else None
    root_rejection = scene["root_rejection"] if enabled else None
    observes_exception = any("exception" in row for row in scene["expected_outcomes"])
    config.write_text(config_text(scene, profile, mode), encoding="utf-8")
    try:
        command = [str(binary), "-A", str(directory.parent / "model.ir"), "-C", str(config), "-p", "prop", "-T", "2",
                   "--dump-paths", str(target), "--scenario-observations",
                   *(["--expect-paths", str(expected)] if expected is not None else []),
                   "--scenario-stats", str(stats),
                   *(["--sequential-ram"] if scene["sequential_ram"] else []),
                   *(["--merge-diagnostics", "detail"] if local_rejection or prefix_rejection or root_rejection else []),
                   *(["--observe-assertion-failures"] if scene["assertion_failures"] else []),
                   *(["--observe-uncaught-exceptions"] if observes_exception else []),
                   *(["--reverse-region-ready"] if reverse else [])]
        if expected_failures is not None:
            assertions = directory / f"{output_name}.assertions.json"
            assertions.unlink(missing_ok=True)
            command.extend(["--dump-assertions", str(assertions)])
        process = run(command, seconds, cwd=directory, env={**os.environ, "ISLA_STATS": "1"})
        log = directory / f"{output_name}.log"
        log.write_text(process.stdout + process.stderr, encoding="utf-8")
        if stats.is_file():
            result.diagnostics = json.loads(stats.read_text(encoding="utf-8"))
            require(all(type(result.diagnostics[key]) is int and result.diagnostics[key] >= 0
                        for key in ("region_attempts", "native_z3_checks")), f"执行计数无效，见 {stats}")
        require(process.returncode in (0, 2) and "ok" in process.stdout.splitlines(),
                f"property 执行或性质失败（退出 {process.returncode}），见 {log}")
        require(result.diagnostics is not None, f"缺少执行计数，见 {log}")
        if enabled and scene["require_coi_slice"]:
            events = (json.loads(line) for line in process.stderr.splitlines()
                      if line.startswith('{"') and '"probe_query_event"' in line)
            require(any(row["event"]["type"] == "coi_slice" and row["event"]["removed"] > 0 for row in events),
                    f"没有实际省略断言的切片，见 {log}")
        paths = json.loads(target.read_text(encoding="utf-8"))
        result.count = sum(path.get("terminal") is None for path in paths)
        failures = [path for path in paths if path.get("terminal") is not None]
        known = {"assertion_failure", "uncaught_exception"} if observes_exception else {"assertion_failure"}
        require(all(path["terminal"] in known for path in failures), "未知场景错误终态")
        wrong_count = expected is not None and result.count != expected
        if wrong_count:
            result.assertions.append(f"期望 {expected} 条完成路径，实际 {result.count} 条")
        require(process.returncode == (2 if wrong_count else 0), "property 退出码与路径计数不符")
        result.observations = summarize_paths(paths, scene, seconds)
        verify_expected_outcomes(scene, result.observations[0])
        if enabled and expected is None and not any(path["merge_records"] for path in paths):
            result.assertions.append("合并模式未留下实际汇合记录")
        if expected_failures is not None:
            failures = assertion_partition(json.loads(assertions.read_text(encoding="utf-8")), scene, seconds)
            require(failures == set(map(tuple, expected_failures)), f"失败断言输入不符，实际 {sorted(failures)}")
            normal_inputs = {values for values, outcome in result.observations[0].items() if "终态" not in outcome}
            require(failures.isdisjoint(normal_inputs), "失败断言输入也到达了正常出口")
        if enabled and shape.is_file():
            checked = run(["ruby", str(PROPERTY / "include/check_paths.rb"), str(target), str(shape)], seconds)
            (directory / f"{output_name}.shape.log").write_text(checked.stdout + checked.stderr, encoding="utf-8")
            require(checked.returncode in (0, 2), f"形状检查器失败\n{checked.stdout}{checked.stderr}")
            if checked.returncode == 2:
                result.assertions.append(checked.stderr.strip())
        if local_rejection or prefix_rejection or root_rejection or scene["tail_function"]:
            diagnostic_rows = [json.loads(line) for line in process.stderr.splitlines() if line.startswith('{"')]
            if scene["tail_function"]:
                require(not any(row.get("kind") == "call_census_truncated" for row in diagnostic_rows),
                        f"调用计数诊断被截断，见 {log}")
                result.diagnostics["tail_calls"] = sum(row.get("kind") == "call_census_enter"
                                                       and row.get("function") == scene["tail_function"]
                                                       for row in diagnostic_rows)
                require(result.diagnostics["tail_calls"] == expected,
                        f"尾段 {scene['tail_function']} 期望推演 {expected} 次，实际 "
                        f"{result.diagnostics['tail_calls']} 次，见 {log}")
            if root_rejection and (scene["status"] != "xfail" or result.assertions):
                matches = [row["failure"] for row in diagnostic_rows if matches_root_rejection(row, root_rejection)]
                require(len(matches) == 1, f"期望恰好一次目标区域拒绝 {root_rejection}，见 {log}")
                result.diagnostics["root_rejection"] = matches[0]
            if local_rejection:
                require(any(row.get("kind") == "merge_value_reject" and row.get("stage") == "local_join_rejected"
                            and rejects_as(row, local_rejection) and row.get("parent_attempt") is not None
                            for row in diagnostic_rows),
                        f"未观察到内层区域拒绝 {local_rejection}，见 {log}")
            if prefix_rejection:
                prefixes = [row for row in diagnostic_rows if row.get("kind") == "partial_commit_prefix"
                            and rejects_as(row, prefix_rejection) and row.get("fixed_records", 0) > 0]
                require(len(prefixes) == 1, f"期望 {prefix_rejection} 后固化一次合并记录，见 {log}")
                prefix = prefixes[0]
                started = [row for row in diagnostic_rows if row.get("kind") == "merge_root_start"
                           and row["origin"]["function"] == prefix["function"] and row["origin"]["pc"] < prefix["pc"]]
                require(len(started) == 1, f"失败点之前的区域被重新执行或未运行，见 {log}")
                require(any(path.get("merge_records", 0) >= prefix["fixed_records"] for path in paths),
                        f"固化的合并记录未到达完成路径，见 {target}")
    except (CheckError, OSError, ValueError, KeyError, TypeError) as error:
        result.errors.append(str(error))
    return result


def run_profile(scene, shape, profile, binary, directory, seconds):
    directory.mkdir(parents=True, exist_ok=True)
    results = {mode: run_mode(scene, shape, profile, mode, binary, directory, seconds) for mode in MODES}
    off, recursive, flat = (results[mode] for mode in MODES)
    if scene["reverse_region_ready"]:
        for mode in ("recursive", "flat"):
            forward = results[mode]
            reverse = run_mode(scene, shape, profile, mode, binary, directory, seconds, reverse=True)
            forward.reverse_diagnostics = reverse.diagnostics
            forward.errors.extend(reverse.errors)
            forward.assertions.extend(reverse.assertions)
            if forward.observations != reverse.observations:
                forward.errors.append("同一 IR 的正序和逆序观测或守卫分组不同")
    for merged in (recursive, flat):
        if merged.observations is not None and off.observations is not None and not off.errors:
            difference = semantic_difference(off.observations[0], merged.observations[0])
            if difference:
                merged.errors.append(difference)
        elif not merged.errors:
            merged.errors.append("无法与关闭合并的基线比较")
    if recursive.observations is not None and flat.observations is not None:
        observations = slice(None) if scene["expect_paths_merged"] is not None else slice(1)
        if recursive.observations[observations] != flat.observations[observations]:
            for merged in (recursive, flat):
                merged.errors.append("平铺与递归的观测结果或守卫分组不一致")

    for mode, result in results.items():
        if result.errors:
            result.status = "FAIL"
        elif mode != "off" and scene["status"] == "xfail":
            result.status = "XFAIL" if result.assertions else "XPASS"
        else:
            result.status = "FAIL" if result.assertions else "PASS"
    return results


def run_scene(scene, source, binaries, plugin, directory, seconds):
    status, errors = "TODO", []
    if scene["status"] != "todo":
        directory.mkdir(parents=True, exist_ok=True)
        try:
            compile_result = run(["sail", "-plugin", str(plugin), "-isla", str(source),
                                  str(PROPERTY / "include/config.sail"), "-o", "model"], seconds, cwd=directory)
            log = directory / "sail.log"
            log.write_text(compile_result.stdout + compile_result.stderr, encoding="utf-8")
            require(compile_result.returncode == 0, f"Sail 编译失败，见 {log}")
        except (CheckError, OSError) as error:
            status, errors = "FAIL", [str(error)]
    shape = source.with_suffix(".shape")
    for width, binary in binaries.items():
        for profile in PROFILES:
            if scene["status"] == "todo" or errors:
                results = {mode: ModeResult(status=status, errors=errors.copy()) for mode in MODES}
            else:
                results = run_profile(scene, shape, profile, binary, directory / f"B{width}-{profile}", seconds)
            yield scene, f"B{width}", profile, results


def summary(records):
    rows = ["| 场景 | 位向量 | 配置 | off | recursive | flat |",
            "| --- | --- | --- | --- | --- | --- |"]
    for scene, width, profile, results in records:
        cells = []
        for result in results.values():
            count = "" if result.count is None else f"（{result.count} 条）"
            cells.append(result.status + count)
        rows.append("| " + " | ".join([scene["id"], width, profile, *cells]) + " |")
    return "\n".join(rows)


def details(records):
    shown_todos = set()
    for scene, width, profile, results in records:
        if scene["status"] == "todo" and scene["id"] not in shown_todos:
            shown_todos.add(scene["id"])
            yield f"{scene['id']} / TODO\n{scene['reason']}"
        for mode, result in results.items():
            if result.errors or result.assertions or result.status == "XPASS":
                suffix = "\n请移除已通过的 xfail 标记" if result.status == "XPASS" else ""
                messages = "\n".join([*result.errors, *result.assertions])
                if scene["reason"] and result.status in ("FAIL", "XFAIL"):
                    messages += f"\n{scene['reason']}"
                yield f"{scene['id']} / {width} / {profile} / {mode} / {result.status}\n{messages}{suffix}".rstrip()


def write_results(directory, records):
    rows = []
    for scene, width, profile, results in records:
        for mode, result in results.items():
            rows.append({"scenario": scene["id"], "bitvector": width, "profile": profile, "mode": mode,
                         "status": result.status, "paths": result.count, "diagnostics": result.diagnostics,
                         "reverse_diagnostics": result.reverse_diagnostics,
                         "errors": result.errors, "shape_differences": result.assertions})
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "results.json").write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def write_report(path, scenes, table, diagnostics):
    sections = ["# 路径合并场景运行", "", table]
    if diagnostics:
        sections += ["", "## 运行说明", "", "```text", "\n\n".join(diagnostics), "```"]
    for scene, source in scenes:
        sections += ["", f"## {scene['id']} · {scene['title']}", "", scene["intent"]]
        if scene["status"] != "todo" and scene["expect_paths_merged"] is not None:
            sections += ["", f"期望完成路径数为 off {scene['expect_paths_unmerged']}，"
                         f"recursive 和 flat 各 {scene['expect_paths_merged']}。"]
        for key, label in [("must_merge", "必须合并"), ("must_not_merge", "须保留独立路径"), ("reason", "原因")]:
            if scene[key]:
                sections += ["", f"**{label}**　{scene[key]}"]
        sections += ["", "```sail", scene["source"].rstrip(), "```"]
        shape = source.with_suffix(".shape")
        if shape.is_file():
            sections += ["", "**期望守卫形状**", "", "```smtlib", shape.read_text(encoding="utf-8").rstrip(), "```"]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(sections) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--path-merge-filter", default=".", help="场景编号正则")
    parser.add_argument("--property-bin-dir", type=Path, default=ROOT / "target/debug")
    parser.add_argument("--plugin", type=Path, default=ROOT / "isla-sail/plugin.cmxs")
    parser.add_argument("--scenarios-dir", type=Path, default=HERE / "scenarios")
    parser.add_argument("--output-dir", type=Path, default=ROOT / "output/path-merge-scenarios")
    parser.add_argument("--markdown", type=Path, help="写出含 Sail 源码的 Markdown")
    parser.add_argument("--bitvector", choices=("64", "129", "both"), default="64")
    parser.add_argument("--timeout", type=int, default=30, help="每条外部命令的墙钟外限，单位秒")
    args = parser.parse_args()
    try:
        selector = re.compile(args.path_merge_filter)
        require(args.timeout > 0, "--timeout 必须为正数")
        scenes = []
        for source in sorted(args.scenarios_dir.resolve().glob("*.sail")):
            if selector.search(source.stem):
                try:
                    scenes.append((read_scene(source), source))
                except (CheckError, ValueError, OSError) as error:
                    raise CheckError(f"{source.name} 的元数据无效\n{error}") from error
        require(scenes, "没有匹配的场景")
        widths = ("64", "129") if args.bitvector == "both" else (args.bitvector,)
        binaries = {}
        for width in widths:
            binary = args.property_bin_dir.resolve() / ("isla-property" if width == "64" else "isla-property129")
            if any(scene["status"] != "todo" for scene, _ in scenes):
                require(binary.is_file(), f"找不到 property 程序 {binary}")
                require(args.plugin.is_file(), f"找不到 Sail 插件 {args.plugin}")
            binaries[width] = binary
        directory = args.output_dir.resolve()
        plugin = args.plugin.resolve()
        records = [record for scene, source in scenes
                   for record in run_scene(scene, source, binaries, plugin, directory / scene["id"], args.timeout)]
        write_results(directory, records)
        table = summary(records)
        diagnostics = list(details(records))
        print(table)
        if diagnostics:
            print("\n" + "\n\n".join(diagnostics))
        if args.markdown:
            write_report(args.markdown, scenes, table, diagnostics)
        return int(any(result.status in ("FAIL", "XPASS") for _, _, _, results in records for result in results.values()))
    except (CheckError, OSError, re.error) as error:
        print(error, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
