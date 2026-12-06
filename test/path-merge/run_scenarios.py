#!/usr/bin/env python3
"""用 property 的完成路径核对 path merge 场景。"""

import argparse
import itertools
import json
import os
import re
import shlex
import subprocess
import sys
import tomllib
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
PROPERTY = HERE.parent / "property"
MODES = ("off", "recursive", "flat")
PROFILES = ("default", "long")
BITVECTORS = ("64", "129")
THREAD_MATRIX = (1, 2, 4)
REMOVED_PATH_MERGE_OPTIONS = {
    "min_arm_instructions", "arm_cost_ratio_percent", "min_error_leaves",
    "max_fragments", "step_budget", "max_merge_depth",
}
LOOP_COUNTERS = ("symbolic_loop_decisions", "decided_read_ite_refs")
LOOP_CHECKS = (*LOOP_COUNTERS, "round_guard", "read_data_ite")
KEBAB_NAME = re.compile(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*")
NAME = re.compile(r"[A-Za-z_]\w*\Z", re.ASCII)
SCALAR = r"(?:true|false|#[bx][0-9a-fA-F]+)"
TERM = re.compile(rf"{SCALAR}|[A-Za-z_][\w!]*", re.ASCII)
DEFAULTS = {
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
    "ordered_primitives": [],
    "register_reads": {},
    "assertion_inputs": None,
    "sequential_ram": False,
    "reverse_region_ready": False,
    "assertion_failures": [],
    "initialized_registers": [],
    "merge_concrete_values": None,
    "expect_local_rejections": None,
    "expect_rejections": [],
    "expect_root_rejections": None,
    "expect_prefix_rejection": None,
    "expect_merge_records": None,
    "report_native_checks": None,
    "path_merge": {},
    "const_primops": {},
    "expected_outcomes": [],
    "root_rejection": None,
    "join_probes": [],
    "excluded_inputs": [],
    "loop_entries": None,
    "refutation_windows": None,
    "capability_xfails": None,
    "finite_merge": False,
    "thread_matrix": False,
    **dict.fromkeys(LOOP_CHECKS),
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


def is_count(value):
    return type(value) is int and value >= 0


def is_name(value):
    return isinstance(value, str) and NAME.fullmatch(value) is not None


def access_kind(event):
    if "register" in event:
        return ("WriteReg" if event.get("operation") == "write" else "ReadReg", event["register"])
    if "primitive" in event:
        return ("Abstract", event["primitive"])
    return (event["operation"], None)


def selected_accesses(scene):
    return {access_kind(event) for row in scene.get("expected_outcomes", ()) for event in row.get("accesses", ())}


def validate_exact_expectations(scene):
    inputs = scene["inputs"]
    local = scene["expect_local_rejections"]
    require(local is None or (isinstance(local, list) and all(
        isinstance(row, dict) and row.keys() == {"function", "pc", "reason"}
        and is_name(row["function"]) and is_count(row["pc"]) and is_name(row["reason"]) for row in local)),
        "expect_local_rejections 须逐条登记内层拒绝的函数、PC 和原因")
    rejections = scene["expect_rejections"]
    required = {"reason", "count"}
    optional = {"subreason", "function", "pc", "stage", "handling", "profile"}
    require(isinstance(rejections, list) and all(
        isinstance(row, dict) and required <= row.keys() <= required | optional
        and is_name(row["reason"]) and is_count(row["count"])
        and all(is_name(row[key]) for key in ("subreason", "function", "stage", "handling") if key in row)
        and (("function" in row) == ("pc" in row))
        and ("pc" not in row or is_count(row["pc"]))
        and (row["count"] == 0 or "pc" in row)
        and ("profile" not in row or row["profile"] in PROFILES) for row in rejections),
        "expect_rejections 须登记原因、次数和命中站点，可按子原因、阶段、处理方式及配置检查")
    root_rejections = scene["expect_root_rejections"]
    require(root_rejections is None or is_count(root_rejections), "expect_root_rejections 须为非负整数")
    prefix = scene["expect_prefix_rejection"]
    require(prefix is None or (
        isinstance(prefix, dict) and prefix.keys() == {"function", "root_pc", "pc", "reason", "fixed_records"}
        and is_name(prefix["function"]) and is_count(prefix["root_pc"]) and is_count(prefix["pc"])
        and prefix["root_pc"] < prefix["pc"] and prefix["reason"] == "UnknownDeferredMode"
        and is_count(prefix["fixed_records"]) and scene["expect_merge_records"] is not None),
        "expect_prefix_rejection 须指定区域起点、UnknownDeferredMode 站点、固化数及完成路径记录规格")
    records = scene["expect_merge_records"]
    if records is not None:
        require(isinstance(records, dict) and records.keys() == {"off", "merged"},
                "expect_merge_records 须分别登记 off 与 merged")
        for rows in records.values():
            require(isinstance(rows, list) and all(
                isinstance(row, dict) and row.keys() == {"inputs", "count"} and is_count(row["count"])
                and isinstance(row["inputs"], list) and row["inputs"] and all(
                    isinstance(values, list) and len(values) == len(inputs)
                    and all(is_count(value) and value < 1 << width for value, width in zip(values, inputs.values()))
                    for values in row["inputs"]) for row in rows),
                "每条完成路径须登记覆盖的输入元组和合并记录数")


def validate_call_expectations(scene):
    entries = scene["loop_entries"]
    if entries is not None:
        require(isinstance(entries, list) and entries and all(
            isinstance(entry, dict) and entry.keys() == {"function", "arg", "values"}
            and is_name(entry["function"]) and is_count(entry["arg"])
            and isinstance(entry["values"], list) and entry["values"]
            and all(type(value) is int or value == "symbolic" for value in entry["values"])
            for entry in entries), "loop_entries 须分别登记函数名、参数下标和整数或 symbolic 取值")
        require(len({(entry["function"], entry["arg"]) for entry in entries}) == len(entries),
                "loop_entries 不得重复登记同一函数的同一参数")



def validate_probe_groups(groups, domain, name, mode):
    require(isinstance(groups, list), f"探针 {name} 的 {mode} 须列出各次调用的输入集合")
    for group in groups:
        if group == ["*"]:
            continue
        require(isinstance(group, list) and group and all(
            isinstance(row, list) and all(is_count(value) for value in row) and tuple(row) in domain
            for row in group) and len(set(map(tuple, group))) == len(group),
            f"探针 {name} 的 {mode} 含空集合、越界或重复输入")


def validate_join_probes(scene, domain):
    probes = scene["join_probes"]
    require(isinstance(probes, list), "join_probes 须为探针列表")
    names = set()
    for entry in probes:
        require(isinstance(entry, dict) and {"probe", "off", "merged"} <= entry.keys()
                and entry.keys() <= {"probe", "off", "merged", "long"} and is_name(entry["probe"]),
                "join_probes 须登记函数名、off、merged，可另登记 long")
        name = entry["probe"]
        require(name not in names, f"重复登记探针 {name}")
        names.add(name)
        for mode, groups in entry.items():
            if mode == "probe":
                continue
            validate_probe_groups(groups, domain, name, mode)


def has_loop_checks(scene):
    return any(scene.get(key) is not None for key in (*LOOP_CHECKS, "loop_entries", "refutation_windows"))


def validate_loop_metadata(scene):
    if not has_loop_checks(scene):
        return
    require(scene["status"] == "ready", "循环场景须运行全部模式，使用 capability_xfails 登记逐格缺口")
    windows = scene["refutation_windows"]
    require(windows is None or (isinstance(windows, list) and windows
            and all(isinstance(counts, list) and counts and all(is_count(n) for n in counts) for counts in windows)),
            "refutation_windows 须逐窗登记每次反证访问的根数")
    for key in LOOP_COUNTERS:
        require(scene[key] is None or is_count(scene[key]), f"{key} 须为非负整数")
    read_ite = scene["read_data_ite"]
    if read_ite is not None:
        inputs = scene["inputs"]
        require(isinstance(read_ite, dict) and read_ite.keys() == {"input", "bit", "address", "bytes", "zero", "one"}
                and is_name(read_ite["input"]) and read_ite["input"] in inputs and is_count(read_ite["bit"])
                and read_ite["bit"] < inputs[read_ite["input"]] and valid_hex(read_ite["address"])
                and is_count(read_ite["bytes"]) and read_ite["bytes"] > 0 and scene["decided_read_ite_refs"] == 0
                and all(valid_scalar(read_ite[key]) and read_ite[key].startswith("#")
                        and scalar(read_ite[key])[0] == read_ite["bytes"] * 8 for key in ("zero", "one"))
                and scalar(read_ite["zero"]) != scalar(read_ite["one"]),
                "read_data_ite 须指定读取的地址、字节数、输入位及该位两侧的数据")
    round_guard = scene["round_guard"]
    if round_guard is not None:
        inputs = scene["inputs"]
        require(isinstance(round_guard, dict) and round_guard.keys() == {"function", "arg", "input", "rounds"}
                and is_name(round_guard["function"]) and is_count(round_guard["arg"])
                and is_name(round_guard["input"]) and round_guard["input"] in inputs
                and isinstance(round_guard["rounds"], list) and round_guard["rounds"],
                "round_guard 须指定函数名、轮次参数下标、输入寄存器和逐轮守卫")
        width = inputs[round_guard["input"]]
        rounds = round_guard["rounds"]
        require(all(isinstance(sample, dict) and {"value", "bits"} <= sample.keys() <= {"value", "bits", "shared_bits"}
                    and type(sample["value"]) is int and isinstance(sample["bits"], list)
                    and all(is_count(bit) and bit < width for bit in sample["bits"])
                    and len(set(sample["bits"])) == len(sample["bits"]) for sample in rounds)
                and len({sample["value"] for sample in rounds}) == len(rounds),
                "round_guard 的轮次值须互异，每轮的 bits 须为有效且互异的输入位下标")
        for sample in rounds:
            if "shared_bits" in sample:
                shared = sample["shared_bits"]
                require(isinstance(shared, list) and len(shared) >= 2
                        and all(is_count(bit) and bit in sample["bits"] for bit in shared)
                        and len(set(shared)) == len(shared), "round_guard 的 shared_bits 须列出至少两个互异的已登记位")


def finite_merge_capability(scene):
    return scene.get("finite_merge", False) or (not has_loop_checks(scene) and scene.get("capability_xfails") is not None)


def validate_capability_xfails(scene, domain):
    markers = scene["capability_xfails"]
    require(markers is None or (isinstance(markers, list) and markers),
            "capability_xfails 须为非空场景格列表")
    if markers is None:
        return
    loops = has_loop_checks(scene)
    require(scene["status"] == "ready" and (loops or scene["expected_outcomes"]),
            "capability_xfails 须运行全部模式，非循环场景还须登记完整的 expected_outcomes")
    by_cell = {}
    for marker in markers:
        require(isinstance(marker, dict) and {"mode", "checks"} <= marker.keys()
                and marker.keys() <= {"mode", "checks", "profile", "bitvector"},
                "capability_xfails 每项须登记 mode 和 checks，可指定 profile 与 bitvector")
        mode, checks = marker["mode"], marker["checks"]
        require(mode in MODES,
                "无效的 capability_xfails 模式")
        require("profile" not in marker or marker["profile"] in PROFILES, "无效的 capability_xfails 配置")
        width = marker.get("bitvector")
        require(width is None or (type(width) is int and str(width) in BITVECTORS),
                "capability_xfails 的 bitvector 须为 64 或 129")
        require(isinstance(checks, dict) and checks,
                "capability_xfails.checks 须选择实际执行的断言，并说明能力缺口")
        for bitvector, profile in itertools.product((str(width),) if width is not None else BITVECTORS,
                                                     (marker["profile"],) if "profile" in marker else PROFILES):
            available = {f"join_probes.{entry['probe']}" for entry in scene["join_probes"]}
            require(checks.keys() <= available, "capability_xfails.checks 须选择该格实际执行的断言"
                    f"（{bitvector}/{profile}/{mode}）{sorted(checks.keys() - available)}")
            for check, spec in checks.items():
                require(isinstance(spec, dict) and spec.keys() == {"groups", "reason"}
                        and isinstance(spec["reason"], str) and spec["reason"].strip(),
                        "探针差距须登记原因和已知分组")
                name = check.removeprefix("join_probes.")
                validate_probe_groups(spec["groups"], domain, name, mode)
                target = next(entry for entry in scene["join_probes"] if entry["probe"] == name)
                expected = expected_probe_groups(scene, target, mode, profile)
                known = expand_probe_groups(spec["groups"], domain)
                require(sorted(known) != sorted(expected) and probe_coverage(known) == probe_coverage(expected),
                        f"探针 {name} 登记的差距须只改变分组且保持逐输入次数")
            cell = by_cell.setdefault((bitvector, profile, mode), {})
            require(not cell.keys() & checks.keys(), "同一场景格的能力断言不得重复 xfail")
            cell.update(checks)
    scene["capability_xfails"] = by_cell


def read_scene(path):
    source = path.read_text(encoding="utf-8")
    header = re.match(r"\A// --- TOML\n((?://[^\n]*\n)*)// ---\n", source)
    require(header, "需要 // --- TOML 元数据块")
    metadata = tomllib.loads("\n".join(line[2:].removeprefix(" ") for line in header[1].splitlines()))
    unknown = metadata.keys() - DEFAULTS.keys()
    require(not unknown, f"未知元数据字段：{', '.join(sorted(unknown))}")
    group = path.parent.name
    require(KEBAB_NAME.fullmatch(path.stem), "场景文件名无效")
    require(KEBAB_NAME.fullmatch(group), "场景分组目录名无效")
    scene = {**DEFAULTS, "id": path.stem, "group": group, **metadata}
    native_checks = scene["report_native_checks"]
    require(native_checks is None or (isinstance(native_checks, dict) and native_checks.keys() == {"line", "count"}
            and is_count(native_checks["line"]) and 0 < native_checks["line"] <= len(source.splitlines())
            and is_count(native_checks["count"])), "report_native_checks 须指定场景源码行号和非负期望次数")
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
    for key in ("sequential_ram", "reverse_region_ready", "finite_merge", "thread_matrix"):
        require(type(scene[key]) is bool, f"{key} 须是布尔值")
    ordered_primitives = scene["ordered_primitives"]
    require(isinstance(ordered_primitives, list) and all(map(is_name, ordered_primitives))
            and len(ordered_primitives) == len(set(ordered_primitives)),
            "ordered_primitives 须列出互不重复的原语名")
    reads = scene["register_reads"]
    require(isinstance(reads, dict) and all(NAME.fullmatch(name) and type(count) is int and count >= 0
                                            for name, count in reads.items()),
            "register_reads 须是寄存器名到非负读取次数的表")
    merge_concrete = scene["merge_concrete_values"]
    require(merge_concrete is None or type(merge_concrete) is bool, "merge_concrete_values 须是布尔值")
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
    if group == "parallel" or scene["thread_matrix"]:
        removed = overrides.keys() & REMOVED_PATH_MERGE_OPTIONS
        require(not removed, f"线程矩阵使用了已删除的路径合并选项 {sorted(removed)}")
    rejection = scene["root_rejection"]
    require(rejection is None or (isinstance(rejection, dict)
            and rejection.keys() == {"function", "branch_pc", "pc", "stage", "reason"}
            and all(isinstance(rejection[key], str) and NAME.fullmatch(rejection[key])
                    for key in ("function", "stage", "reason"))
            and all(type(rejection[key]) is int and rejection[key] >= 0 for key in ("branch_pc", "pc"))),
            "root_rejection 须登记根入口、拒绝指令、阶段和原因")
    domain = set(input_domain(scene)) if expected or scene["join_probes"] or scene["excluded_inputs"] else set()
    excluded = scene["excluded_inputs"]
    require(isinstance(excluded, list) and all(isinstance(row, list) and all(is_count(value) for value in row)
                                                and tuple(row) in domain for row in excluded)
            and len(set(map(tuple, excluded))) == len(excluded), "excluded_inputs 须列出互不重复的不可达输入")
    domain.difference_update(map(tuple, excluded))
    validate_join_probes(scene, domain)
    if expected:
        seen = set()
        for row in expected:
            event_key = "accesses" if access_spec else "writes"
            keys = {"input", "values", event_key}
            require(isinstance(row, dict) and keys <= row.keys() <= keys | {"exception", "initialized", "terminal"},
                    f"逐输入规格须包含 input、values 和 {event_key}")
            values, events = row["values"], row[event_key]
            require(isinstance(row["input"], list) and all(type(value) is int for value in row["input"]),
                    "规格输入须为整数列表")
            key = tuple(row["input"])
            require(key in domain and key not in seen, f"规格输入越界或重复 {key}")
            seen.add(key)
            initialized = row.get("initialized", {})
            require(isinstance(initialized, dict)
                    and all(is_name(name) and type(value) is bool for name, value in initialized.items()),
                    f"规格输入 {key} 的 initialized 须为寄存器名到布尔值的表")
            require(isinstance(values, dict)
                    and values.keys() == {name for name in (observe, *registers) if initialized.get(name, True)}
                    and all(valid_scalar(value) for value in values.values()),
                    f"规格输入 {key} 须列出全部观测寄存器的布尔值或位向量")
            if "terminal" in row:
                terminal = row["terminal"]
                require("exception" not in row and terminal in ("exit", "assertion_failure"),
                        f"规格输入 {key} 的 terminal 须为 exit 或 assertion_failure，且与 exception 互斥")
                require((terminal == "assertion_failure") == (list(key) in scene["assertion_failures"]),
                        f"规格输入 {key} 的 terminal 与 assertion_failures 不一致")
            for name in initialized:
                if name not in scene["initialized_registers"]:
                    scene["initialized_registers"] = [*scene["initialized_registers"], name]
            require(isinstance(events, list), f"规格输入 {key} 的 {event_key} 须为列表")
            for event in events:
                require(isinstance(event, dict), f"规格输入 {key} 的事件须为表")
                if access_spec and "register" in event:
                    read = event.keys() == {"register", "data"}
                    write = event.keys() == {"register", "data", "operation"} and event["operation"] == "write"
                    require((read or write) and is_name(event["register"]) and valid_scalar(event["data"]),
                            f"规格输入 {key} 的寄存器事件须指定寄存器名和数据，写入还须指定 operation=write")
                    continue
                if access_spec and "primitive" in event:
                    require(event.keys() == {"primitive", "args"} and is_name(event["primitive"])
                            and isinstance(event["args"], list)
                            and all(valid_scalar(value) or value == "#b" for value in event["args"]),
                            f"规格输入 {key} 的抽象原语事件须指定名称和标量实参值")
                    continue
                fields = {"address", "bytes", "data"}
                if access_spec:
                    fields.add("operation")
                attributes = {"kind", "tag", "exclusive", "ifetch", "region"}
                require(fields <= event.keys() <= fields | attributes
                        and all(isinstance(event.get(k, ""), str) for k in ("kind", "region"))
                        and ("tag" not in event or valid_scalar(event["tag"]))
                        and all(type(event.get(k, False)) is bool for k in ("exclusive", "ifetch"))
                        and (not access_spec or event["operation"] in ("read", "write"))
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
    validate_exact_expectations(scene)
    validate_call_expectations(scene)
    validate_loop_metadata(scene)
    validate_capability_xfails(scene, domain)
    require(not finite_merge_capability(scene) or (scene["status"] == "ready" and scene["expected_outcomes"]),
            "合并能力场景须运行全部模式并登记完整的 expected_outcomes")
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


def equivalence(guard, actual, expected, seconds):
    return replay(guard, f"(assert (xor {actual} {expected}))\n(check-sat)", seconds)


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


def input_conditions(scene, path, domain):
    terms = [register_term(path["register_values"], name) for name in scene["inputs"]]
    require(all(TERM.fullmatch(term) for term in terms), "场景输入须为可重放的位向量")
    return [smt_and([f"(= {term} (_ bv{value} {width}))"
                     for term, value, width in zip(terms, values, scene["inputs"].values())])
            for values in domain]


def path_outcomes(path, scene, domain, seconds):
    terminal = path.get("terminal")
    registers = path["register_values"]
    names = [name for name in (scene["observe"], *scene["registers"]) if name in registers]
    state_terms = [register_term(registers, name) for name in names]
    if terminal in (None, "assertion_failure"):
        names.insert(0, "prop")
        state_terms.insert(0, path["return_value"])
    if terminal == "uncaught_exception":
        state_terms.append(path["exception"]["payload"])
        names.append("exception_payload")
    for name in scene["initialized_registers"]:
        state_terms.append(register_term(path["register_initialized"], name))
        names.append(f"initialized({name})")
    require(all(TERM.fullmatch(term) for term in state_terms),
            "场景观测须为可重放的布尔值或位向量，请在 Sail 中投影复合值")
    guard = path["guard_smtlib"]
    conditions = input_conditions(scene, path, domain)
    replies = replay(guard, "".join(query(cond) for cond in conditions), seconds).splitlines()
    require(len(replies) == len(domain) and set(replies) <= {"sat", "unsat"}, f"Z3 守卫结果异常 {replies}")
    reachable = [(values, cond) for values, cond, reply in zip(domain, conditions, replies) if reply == "sat"]
    require(reachable, "导出的可满足路径在观测输入域中没有对应取值")

    selected = selected_accesses(scene)
    memory = path["memory_events"]
    memory_guards = path["memory_event_guards"]
    require(len(memory_guards) == len(memory), "访存事件与逐事件守卫数量不符")
    events = [(event, predicate, "memory") for event, predicate in zip(memory, memory_guards)]
    events += [(event, event["guard_smtlib"], "ReadReg") for event in path["register_reads"]
               if event["register"] in scene["register_reads"] or ("ReadReg", event["register"]) in selected]
    if any(kind == "WriteReg" for kind, _ in selected):
        events += [({**event, "operation": "write"}, event["guard_smtlib"], "WriteReg")
                   for event in path["register_write_events"] if ("WriteReg", event["register"]) in selected]
    events += [(event, event["guard_smtlib"], "Abstract") for event in path["abstract_calls"]]

    guard_terms = []
    for index, (_, predicate, _) in enumerate(events):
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
        active_events = []
        terms = state_terms.copy()
        for (event, _, kind), active in zip(events, evaluated):
            if active != "true":
                continue
            fields = {key: value for key, value in event.items() if key not in ("guard_smtlib", "trace_index")}
            if kind == "memory":
                require(fields["kind"] is not None, "场景的访存 kind 须为具体值")
                keys = [key for key in ("address", "data", "tag") if fields[key] is not None]
                terms.extend(fields[key] for key in keys)
            elif kind == "Abstract":
                keys = [index for index, arg in enumerate(fields["args"]) if arg != "#b"]
                fields["args"] = fields["args"].copy()
                terms.extend(fields["args"][index] for index in keys)
            else:
                keys = ["data"]
                terms.append(fields["data"])
            active_events.append((event.get("trace_index"), kind, fields, keys))
        require(all(TERM.fullmatch(term) for term in terms),
                "生效事件的观测值须为可重放的布尔值或位向量")
        guard_equalities = [f"(= {term} {value})" for term, value in zip(guard_terms, evaluated)]
        projections.append((active_events, guard_equalities))
        requests.append((smt_and([cond, *guard_equalities]), terms))

    # 只取生效事件的值，再证明事件是否生效及其观测值都由输入唯一决定。
    mismatches = []
    outcomes = {}
    for ((values, cond), (_, terms), (active_events, equalities), observed) in zip(
            reachable, requests, projections, model_values(guard, requests, seconds)):
        equalities.extend(f"(= {term} {value})" for term, value in zip(terms, observed))
        mismatches.append(f"(and {cond} (not {smt_and(equalities)}))")
        event_values = iter(observed[len(state_terms):])
        active_accesses = []
        for trace_index, kind, event, keys in active_events:
            target = event["args"] if kind == "Abstract" else event
            for key in keys:
                target[key] = next(event_values)
            require(is_count(trace_index), "生效事件缺少执行次序")
            active_accesses.append((trace_index, event))
        trace = [event for _, event in sorted(active_accesses, key=lambda entry: entry[0])]
        outcomes[values] = {"值": dict(zip(names, observed)),
                            "事件": InputEvents(comparable_events(scene, trace, detailed=True), trace)}
        if terminal is not None:
            outcomes[values]["终态"] = terminal
        if terminal == "uncaught_exception":
            outcomes[values]["异常构造子"] = path["exception"]["constructor"]
    result = replay(guard, f"(assert (or {' '.join(mismatches)}))\n(check-sat)", seconds)
    require(result == "unsat", f"观测或事件生效条件无法证明唯一（{result}）。把自由选择或访存读值登记为输入")
    for values, outcome in outcomes.items():
        counts = Counter(access_kind(event) for event in outcome["事件"].trace)
        for name, count in scene["register_reads"].items():
            actual = counts["ReadReg", name]
            require(actual == count, f"输入 {values} 的 ReadReg({name}) 期望 {count} 次，实际 {actual} 次")
    return outcomes


def expected_probe_groups(scene, entry, mode, profile):
    key = "off" if mode == "off" else ("long" if profile == "long" and "long" in entry else "merged")
    domain = sorted(set(input_domain(scene)) - set(map(tuple, scene["excluded_inputs"])))
    return expand_probe_groups(entry[key], domain)


def expand_probe_groups(groups, domain):
    return [tuple(sorted(domain)) if group == ["*"] else tuple(sorted(map(tuple, group))) for group in groups]


def probe_coverage(groups):
    return Counter(itertools.chain.from_iterable(groups))


def join_probe_differences(paths, scene, mode, seconds, *, profile="default", reachability=None, expected_failures=None):
    names = {entry["probe"] for entry in scene["join_probes"]}
    domain = input_domain(scene)
    occurrences = {}
    delivered = []
    for index, path in enumerate(paths):
        events = path.get("join_probes", [])
        if reachability is None:
            conditions = input_conditions(scene, path, domain)
            replies = replay(path["guard_smtlib"], "".join(query(cond) for cond in conditions), seconds).splitlines()
            require(len(replies) == len(domain) and set(replies) <= {"sat", "unsat"}, "Z3 路径守卫判定异常")
            reachable = [values for values, reply in zip(domain, replies) if reply == "sat"]
        else:
            reachable = reachability[index]
        trace = {values: {} for values in reachable}
        delivered.append(trace)
        if not events:
            continue
        guard = path["guard_smtlib"]
        conditions = input_conditions(scene, path, reachable)
        guarded = []
        queries = []
        active = []
        for event in events:
            name, occurrence = event["probe"], event["occurrence"]
            require(name in names and is_count(occurrence), f"无效的探针事件 {event}")
            previous, covered = occurrences.setdefault(occurrence, (name, set()))
            require(previous == name, f"探针执行标识对应不同函数：{previous}、{name}")
            members = set()
            active.append((name, occurrence, covered, members))
            predicate = event["guard_smtlib"]
            if predicate == "false":
                continue
            if predicate == "true":
                members.update(reachable)
                continue
            alias = f"isla_join_probe_guard_{len(guarded)}"
            guard += f"\n(define-fun {alias} () Bool {predicate})"
            guarded.append((name, members))
            queries.extend(query(f"(and {condition} {test})") for condition in conditions
                           for test in (alias, f"(not {alias})"))
        if queries:
            replies = replay(guard, "".join(queries), seconds).splitlines()
            require(len(replies) == len(queries) and set(replies) <= {"sat", "unsat"}, "Z3 探针守卫判定异常")
            pairs = iter(replies)
            for name, members in guarded:
                for values in reachable:
                    enabled, disabled = next(pairs), next(pairs)
                    if enabled == "sat":
                        require(disabled == "unsat", f"探针 {name} 的生效守卫对输入 {values} 不唯一")
                        members.add(values)
        for name, occurrence, covered, members in active:
            covered.update(members)
            for values in members:
                sequence = trace[values].setdefault(name, [])
                require(occurrence not in sequence, f"探针 {name} 在同一交付迹上对输入 {values} 重复交付同一次调用")
                sequence.append(occurrence)
    groups = {name: [] for name in sorted(names)}
    for name, covered in occurrences.values():
        if covered:
            groups[name].append(tuple(sorted(covered)))
    differences = {}
    for entry in scene["join_probes"]:
        name = entry["probe"]
        actual = groups[name]
        actual.sort()
        expected = expected_probe_groups(scene, entry, mode, profile)
        check = f"join_probes.{name}"
        if actual != sorted(expected):
            differences[check] = f"探针 {name} 的输入划分期望 {expected}，实际 {actual}"
            known = (expected_failures or {}).get(check)
            if known is None:
                continue
            expected = expand_probe_groups(known["groups"], set(domain) - set(map(tuple, scene["excluded_inputs"])))
            require(actual == sorted(expected), f"{differences[check]}，已登记差距为 {expected}")
        # 只比较同一输入上同一位置的先后；独立臂和执行迹的枚举顺序任意。
        for trace in delivered:
            for values, calls in trace.items():
                actual_sequence = [tuple(sorted(occurrences[occurrence][1])) for occurrence in calls.get(name, ())]
                expected_sequence = [group for group in expected if values in group]
                require(actual_sequence == expected_sequence,
                        f"探针 {name} 输入 {values} 的调用轮次期望 {expected_sequence}，实际 {actual_sequence}")
    return groups, differences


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
        require(members, "失败断言守卫须有可达输入")
        reached.update(members)
    return reached


def summarize_paths(paths, scene, seconds, *, reachability=None):
    domain = input_domain(scene)
    outcomes, partition = {}, []
    for path in paths:
        values = path_outcomes(path, scene, domain, seconds)
        if reachability is not None:
            reachability.append(tuple(values))
        if path.get("terminal") is None:
            group = tuple(sorted(values))
            partition.append(group)
        for key, value in values.items():
            require(key not in outcomes or outcomes[key] == value, f"同一输入 {key} 有不同的终态、值或事件")
            outcomes[key] = value
    failures = [key for key, value in outcomes.items() if value.get("终态") == "assertion_failure"]
    require(sorted(failures) == sorted(map(tuple, scene["assertion_failures"])), f"断言错误输入与预期不一致 {failures}")
    return outcomes, sorted(partition)


def bits(term):
    return int(term[2:], 2 if term.startswith("#b") else 16)


def scalar(term):
    if term in ("true", "false"):
        return term
    if term == "#b":
        return (0, 0)
    return (len(term[2:]) * (1 if term.startswith("#b") else 4), bits(term))


@dataclass
class InputEvents:
    comparison: tuple = field(repr=False)
    trace: list = field(compare=False)


def canonical_access(event, detailed):
    kind, name = access_kind(event)
    if kind in ("ReadReg", "WriteReg"):
        value = scalar(event["data"])
        return (kind, name, tuple(event.get("accessors", ())), value) if detailed else (kind, name, value)
    if kind == "Abstract":
        return (kind, name, tuple(map(scalar, event["args"])))
    address, data = (event[key] for key in ("address", "data"))
    tag = event.get("tag")
    memory_kind = event.get("kind", "()")
    attributes = (None if tag is None else scalar(tag), "()" if memory_kind == "(_ unit)" else memory_kind,
                  event.get("exclusive", False), event.get("ifetch", False), event.get("region", "default"))
    if data.startswith("#"):
        require(scalar(data)[0] == 8 * event["bytes"], "访存数据位宽与字节数不符")
    if detailed:
        return (kind, scalar(address), event["bytes"], scalar(data), *attributes)
    return (kind, bits(address) if address.startswith("#") else int(address, 16), event["bytes"],
            bits(data) if data.startswith("#") else int(data, 16), *attributes)


def comparable_events(scene, trace, *, detailed=False):
    accesses = tuple(canonical_access(event, detailed) for event in trace)
    writes_by_byte = {}
    reads_after_writes = Counter()
    ordered_calls = {}
    for event in accesses:
        kind = event[0]
        if kind == "write" or (kind == "read" and scene.get("sequential_ram", False)):
            address, size, data = event[1:4]
            if detailed:
                address, data = address[1], data[1]
            # RAM 的低地址对应数据的低字节，地址按 64 位回绕。
            for offset in range(size):
                byte_address = (address + offset) % (1 << 64)
                if kind == "read":
                    reads_after_writes[event, offset, len(writes_by_byte.get(byte_address, ()))] += 1
                else:
                    byte = (data >> (offset * 8)) & 0xff
                    writes_by_byte.setdefault(byte_address, []).append((byte, *event[4:]))
        elif kind == "Abstract" and event[1] in scene["ordered_primitives"]:
            ordered_calls.setdefault(event[1], []).append(event[2])
    return Counter(accesses), writes_by_byte, reads_after_writes, ordered_calls


def verify_expected_outcomes(scene, outcomes):
    expected = {tuple(row["input"]): row for row in scene["expected_outcomes"]}
    if not expected:
        return
    require(expected.keys() == outcomes.keys(),
            f"规格与执行的输入域不同，缺少 {sorted(expected.keys() - outcomes.keys())}，"
            f"多出 {sorted(outcomes.keys() - expected.keys())}")
    selected = selected_accesses(scene)
    for inputs, row in expected.items():
        outcome = outcomes[inputs]
        exception = row.get("exception")
        if exception is not None:
            require(outcome.get("终态") == "uncaught_exception"
                    and outcome["异常构造子"] == exception["constructor"]
                    and scalar(outcome["值"]["exception_payload"]) == scalar(exception["payload"]),
                    f"输入 {inputs} 的未捕获异常与规格不同 {outcome}")
        elif "terminal" in row:
            require(outcome.get("终态") == row["terminal"],
                    f"输入 {inputs} 的终态期望 {row['terminal']}，实际 {outcome.get('终态')}")
        else:
            require("终态" not in outcome and outcome["值"]["prop"] == "true",
                    f"输入 {inputs} 应到达返回 true 的正常出口，实际 {outcome}")
        for name, value in row["values"].items():
            actual = outcome["值"].get(name)
            require(actual is not None and scalar(actual) == scalar(value), f"输入 {inputs} 的 {name} 期望 {value}，实际 {actual}")
        for name, initialized in row.get("initialized", {}).items():
            actual = outcome["值"][f"initialized({name})"]
            require(actual == str(initialized).lower(),
                    f"输入 {inputs} 的 {name} 的初始化状态期望 {initialized}，实际 {actual}")
        trace = outcome["事件"].trace
        actual = comparable_events(scene, (event for event in trace
                                           if "register" not in event or access_kind(event) in selected))
        if "accesses" in row:
            expected_events = comparable_events(scene, row["accesses"])
            label = "访问顺序与次数"
        else:
            expected_events = comparable_events(scene, ({**write, "operation": "write"} for write in row["writes"]))
            label = "写入序列与次数"
        require(actual == expected_events, f"输入 {inputs} 的{label}期望 {expected_events}，实际 {actual}")


def semantic_difference(baseline, other):
    for inputs in sorted(baseline.keys() | other.keys()):
        if baseline.get(inputs) != other.get(inputs):
            return f"输入 {inputs} 的语义不同\n关闭合并 {baseline.get(inputs)}\n开启合并 {other.get(inputs)}"
    return None


@dataclass
class ModeResult:
    status: str = "FAIL"
    observations: tuple | None = None
    errors: list = field(default_factory=list)
    assertions: list = field(default_factory=list)
    diagnostics: dict | None = None
    reverse_diagnostics: dict | None = None
    capability_failures: dict = field(default_factory=dict)
    expected_failures: dict = field(default_factory=dict)
    shape_capture: tuple | None = None
    threads: int | None = None


def reason_key(reason):
    # 旧日志用下划线分词，固化诊断也可携带枚举限定名。
    return (reason or "").rsplit("::", 1)[-1].replace("_", "").casefold()


def rejects_as(row, reason):
    return reason_key(row.get("reason")) == reason_key(reason)


def config_text(scene, profile, mode, *, threads=None):
    enabled = mode != "off"
    includes = [str(ROOT / "configs/plain.toml")]
    if profile == "long":
        includes.append(str(HERE / "long.toml"))
    options = {"enabled": enabled, "strategy": mode if enabled else "recursive"}
    if scene["merge_concrete_values"] is not None:
        options["merge_concrete_values"] = scene["merge_concrete_values"]
    if scene["assertion_inputs"] is not None:
        options["arm_error_leaf"] = True
    diagnostics = {}
    if threads == 1:
        diagnostics["progress"] = True
    if enabled and scene["report_native_checks"] is not None:
        diagnostics["probe_query_timings"] = True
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


def verify_local_rejections(rows, expected):
    actual = [(row["at"]["function"], row["at"]["pc"], row["reason"]) for row in rows
              if row.get("kind") == "merge_value_reject" and row.get("stage") == "local_join_rejected"
              and row["parent_attempt"] is not None]
    require(Counter((fn, pc, reason_key(reason)) for fn, pc, reason in actual) == Counter(
        (row["function"], row["pc"], reason_key(row["reason"])) for row in expected),
        f"内层区域拒绝期望 {expected}，实际 {actual}")


def verify_rejections(rows, expectations, profile, *, mismatches=None, recover_truncated=False):
    summaries = [row for row in rows if row.get("kind") == "merge_value_summary"]
    require(all(is_count(row.get("details_suppressed")) for row in summaries), "拒绝诊断的截断计数无效")
    applicable = [(index, spec) for index, spec in enumerate(expectations, 1)
                  if spec.get("profile", profile) == profile]
    rejections = []
    for row in rows:
        kind = row.get("kind")
        record = row.get("failure") if kind == "merge_root_end" else row
        if kind in ("merge_root_end", "merge_value_reject", "partial_commit_prefix") and record:
            if record.get("rejection_id") is not None:
                handling = row["outcome"] if kind == "merge_root_end" else kind
                rejections.append((record, handling))
    if any(row["details_suppressed"] for row in summaries):
        require(recover_truncated and all(spec["count"] == 0 and spec.keys() <= {"reason", "count", "profile"}
                                          for _, spec in applicable), "拒绝诊断被截断")
        final = [row.get("rejection_counts") for row in summaries if row.get("trigger") == "final"]
        require(len(final) == 1 and isinstance(final[0], dict)
                and all(key and is_count(count) and count > 0 for key, count in final[0].items()),
                "拒绝诊断被截断，缺少完整的最终去重计数")
        # 最终计数按子原因统计。逐个恢复事件 ID 后，才能按所观测的一级原因计数。
        observed = {}
        for row, _ in rejections:
            event, reason, subreason = row.get("rejection_id"), row.get("reason"), row.get("subreason")
            require(is_count(event) and isinstance(reason, str) and reason and isinstance(subreason, str) and subreason,
                    "拒绝诊断被截断，保留事件缺少有效的编号或原因")
            record = reason_key(reason), subreason
            require(observed.setdefault(event, record) == record, "拒绝诊断被截断，同一事件的原因不一致")
        require(Counter(subreason for _, subreason in observed.values()) == Counter(final[0]),
                "拒绝诊断被截断，保留的事件与最终去重计数不符")
    counts = []
    for index, spec in applicable:
        matching = {
            row["rejection_id"] for row, handling in rejections
            if rejects_as(row, spec["reason"])
            and ("subreason" not in spec or reason_key(row["subreason"]) == reason_key(spec["subreason"]))
            and ("function" not in spec or (row["at"]["function"], row["at"]["pc"]) == (spec["function"], spec["pc"]))
            and ("stage" not in spec or row.get("stage") == spec["stage"])
            and ("handling" not in spec or handling == spec["handling"])
        }
        count = len(matching)
        if count != spec["count"]:
            key = f"expect_rejections.{index}"
            difference = f"{key} 期望 {spec}，实际 {count} 次"
            if mismatches is None:
                raise CheckError(difference)
            mismatches[key] = difference
        counts.append(count)
    return counts


def count_root_rejections(rows, attempts):
    starts, ends = [], {}
    for row in rows:
        kind = row.get("kind")
        if kind == "merge_root_start":
            require(is_count(row.get("attempt")), "根区域起始诊断缺少有效的尝试编号")
            starts.append(row["attempt"])
        elif kind == "merge_root_end":
            attempt, outcome = row["attempt"], row["outcome"]
            require(is_count(attempt) and attempt not in ends and outcome in (
                "success", "dead", "separate", "segmented", "partial_commit_prefix", "rejected"),
                "根区域终结诊断重复或未完成")
            ends[attempt] = outcome
    require(bool(starts) == bool(attempts) and len(starts) == len(ends) <= attempts and set(starts) == ends.keys(),
            "根区域诊断缺少配对的起始和终结或与执行计数矛盾")
    return sum(outcome == "rejected" for outcome in ends.values())


def verify_prefix_rejection(rows, expected):
    prefixes = [row for row in rows if row.get("kind") == "partial_commit_prefix"]
    require(len(prefixes) == 1, f"期望恰一次前缀固化，实际 {prefixes}")
    prefix = prefixes[0]
    function, root_pc, pc = (expected[key] for key in ("function", "root_pc", "pc"))
    require((prefix["function"], prefix["pc"], prefix["fixed_records"]) == (
        function, pc, expected["fixed_records"]) and rejects_as(prefix, expected["reason"]),
        f"前缀固化期望 {expected}，实际 {prefix}")
    started = [(row["origin"]["pc"], row["attempt"]) for row in rows
               if row.get("kind") == "merge_root_start" and row["origin"]["function"] == function
               and row["origin"]["pc"] < pc]
    require(started == [(root_pc, prefix["attempt"])],
            f"固化之前的根区域应在 {function}@{root_pc} 启动一次并交付固化，实际 {started}")



def verify_read_data_ite(rows, paths, spec, observations, seconds):
    counts = {key: observations.get(key) for key in
              ("read_ite_samples", "read_ite_symbolic_samples", "read_ite_observed", "read_ite_incomplete_samples")}
    require(all(map(is_count, counts.values())) and list(counts.values()) == [1, 1, 1, 0],
            f"期望一次完整符号读且恰有一个 ITE，实际 {counts}")
    reads = [(path, event) for path in paths for event in path["memory_events"] if event["operation"] == "read"]
    require(len(reads) == 1, f"期望恰一次读取，实际 {len(reads)} 次")
    path, read = reads[0]
    require(valid_scalar(read["address"]) and read["address"].startswith("#")
            and bits(read["address"]) == int(spec["address"], 16)
            and is_count(read["bytes"]) and read["bytes"] == spec["bytes"]
            and re.fullmatch(r"k!\d+", read["data"]),
            f"期望在 {spec['address']} 符号读取 {spec['bytes']} 字节，实际 {read}")
    choices = [row for row in rows if row.get("kind") == "read_ite"]
    require(len(choices) == 1, f"期望读取依赖恰一个 ITE，实际 {choices}")
    choice = choices[0]
    arms = (choice["then"], choice["else"])
    require(all(valid_scalar(arm) and arm.startswith("#") for arm in arms)
            and Counter(map(scalar, arms)) == Counter(map(scalar, (spec["zero"], spec["one"]))),
            f"读数据 ITE 的两臂期望 {spec['zero']} 与 {spec['one']}，实际 {arms}")
    x = register_term(path["register_values"], spec["input"])
    bit = spec["bit"]
    selector = f"(= ((_ extract {bit} {bit}) {x}) #b1)"
    if scalar(arms[0]) == scalar(spec["zero"]):
        selector = f"(not {selector})"
    require(equivalence(path["guard_smtlib"], choice["condition"], selector, seconds) == "unsat",
            f"读数据 ITE 条件期望 {selector}，实际 {choice['condition']}")


def call_arguments(observations, function, index):
    calls = observations.get("calls")
    require(observations.get("calls_truncated") is False and isinstance(calls, list),
            "缺少完整的循环调用观测")
    samples = []
    for call in calls:
        require(isinstance(call, dict) and isinstance(call.get("function"), str), "循环调用记录缺少函数名")
        if call["function"] != function:
            continue
        args = call.get("args")
        require(isinstance(args, list) and index < len(args) and isinstance(args[index], dict),
                f"{function} 缺少第 {index} 个调用参数的观测")
        arg = args[index]
        kind, value = arg.get("kind"), arg.get("value")
        if kind == "symbolic":
            require(is_count(arg.get("symbol")), f"{function} 的符号参数缺少编号")
            value = "symbolic"
        elif kind == "guarded":
            selector, choices = arg.get("selector"), arg.get("choices")
            require(is_count(selector) and selector < 1 << 32 and is_count(choices) and choices == 2,
                    f"{function} 的带守卫参数观测无效")
            value = "guarded"
        elif kind == "integer":
            require(isinstance(value, str) and re.fullmatch(r"-?[0-9]+", value), f"{function} 的整数参数观测无效")
            value = int(value)
        elif kind == "bits":
            require(isinstance(value, str) and re.fullmatch(r"0b[01]+", value)
                    and is_count(arg.get("width")) and arg["width"] == len(value) - 2,
                    f"{function} 的位向量参数观测无效")
            value = int(value, 2)
        else:
            raise CheckError(f"{function} 的第 {index} 个参数缺少可识别的整数、位向量、符号或带守卫观测")
        samples.append((call, value))
    require(samples, f"没有观测到调用 {function}")
    return samples


def verify_loop_observations(scene, result, seconds=30):
    observations = result.diagnostics.get("loop_observations")
    require(isinstance(observations, dict), "缺少循环执行观测")
    for key in LOOP_COUNTERS:
        expected = scene[key]
        if expected is None:
            continue
        actual = observations.get(key)
        require(is_count(actual), f"{key} 观测须为非负整数")
        if key == "symbolic_loop_decisions":
            sites = observations.get("loop_decision_sites")
            require(isinstance(sites, list) and sites and all(
                isinstance(site, dict) and isinstance(site.get("function"), str) and is_count(site.get("pc"))
                and type(site.get("in_region")) is bool and is_count(site.get("visits"))
                and is_count(site.get("symbolic")) and site["visits"] > 0 and site["symbolic"] <= site["visits"]
                for site in sites), "缺少实际访问的循环判定位置或次数")
            require(actual == sum(site["symbolic"] for site in sites), "符号循环判定总数与逐位置记录不符")
        elif key == "decided_read_ite_refs":
            counts = ("read_ite_samples", "read_ite_symbolic_samples", "read_ite_observed",
                      "read_ite_explicit_conditions", "read_ite_incomplete_samples")
            require(all(is_count(observations.get(name)) for name in counts), "访问 ITE 观测计数缺失或无效")
            require(observations["read_ite_samples"] > 0
                    and observations["read_ite_symbolic_samples"] <= observations["read_ite_samples"]
                    and observations["read_ite_explicit_conditions"] <= observations["read_ite_samples"]
                    and observations["read_ite_incomplete_samples"] == 0 and actual <= observations["read_ite_observed"],
                    "缺少完整的读及 ITE 遍历观测，或计数不一致")
        if actual != expected:
            result.capability_failures[key] = f"{key} 期望 {expected}，实际 {actual}"
    entry_errors = []
    for entry in scene["loop_entries"] or ():
        values = [value for _, value in call_arguments(observations, entry["function"], entry["arg"])]
        nonconcrete = ["symbolic" if value == "guarded" else value for value in values]
        if Counter(nonconcrete) != Counter(entry["values"]):
            entry_errors.append(f"loop_entries {entry['function']} 的参数 {entry['arg']} "
                                f"期望 {entry['values']}，实际 {values}")
    if entry_errors:
        if has_loop_checks(scene):
            result.capability_failures["loop_entries"] = "\n".join(entry_errors)
        else:
            result.errors.extend(entry_errors)
    if scene["round_guard"] is not None:
        verify_round_guards(scene, result, observations, seconds)
    return observations


def verify_round_guards(scene, result, observations, seconds):
    spec = scene["round_guard"]
    function, input_name = spec["function"], spec["input"]
    expected_rounds = {row["value"]: row for row in spec["rounds"]}
    series = {}
    for call, round_id in call_arguments(observations, function, spec["arg"]):
        parent = call.get("parent_instance")
        snapshot = call.get("path_assertions")
        require(type(round_id) is int and round_id in expected_rounds and is_count(parent)
                and isinstance(snapshot, dict), f"{function} 缺少有效的轮次、父调用或入口断言")
        series.setdefault(parent, []).append(round_id)
        actual, declarations, inputs = (snapshot.get(key) for key in ("atoms", "declarations", "inputs"))
        require(isinstance(actual, list) and all(isinstance(item, str) for item in actual)
                and isinstance(declarations, str) and isinstance(inputs, dict),
                f"{function} 第 {round_id} 轮入口断言格式无效")
        expected_width = scene["inputs"][input_name]
        observed_input = inputs.get(input_name)
        require(isinstance(observed_input, dict) and observed_input.get("width") == expected_width
                and isinstance(observed_input.get("term"), str) and re.fullmatch(r"k!\d+", observed_input["term"]),
                f"{function} 第 {round_id} 轮缺少自由输入 {input_name}")
        term = observed_input["term"]
        expected_round = expected_rounds[round_id]
        extracts = {bit: f"((_ extract {bit} {bit}) {term})" for bit in expected_round["bits"]}
        bit_atoms = {bit: f"(= {extract} #b1)" for bit, extract in extracts.items()}
        expected = list(bit_atoms.values())
        expected_atoms = expected
        actual_guard = smt_and(actual)
        normalized = [" ".join(item.split()) for item in actual]
        shared = expected_round.get("shared_bits")
        if shared is not None:
            aliases = [atom for atom in normalized if re.fullmatch(r"k!\d+", atom)]
            require(len(aliases) == 1, f"round_guard {function} 第 {round_id} 轮期望位 {shared} 共用一个布尔量，"
                    f"实际 {actual}")
            alias, = aliases
            definition = smt_and([bit_atoms[bit] for bit in shared])
            expected_atoms = [atom for bit, atom in bit_atoms.items() if bit not in shared]
            expected_atoms.extend([alias, f"(= {alias} {definition})"])
            # 守卫定义引入一个局部布尔量，投影掉该量后核对输入守卫的逻辑等价性。
            actual_guard = f"(exists (({alias} Bool)) {actual_guard})"
        if not re.search(rf"\(declare-fun\s+{re.escape(term)}\s", declarations):
            declarations += f"\n(declare-const {term} (_ BitVec {expected_width}))"
        equivalent = equivalence(declarations, actual_guard, smt_and(expected), seconds)
        require(equivalent in ("sat", "unsat"), f"{function} 第 {round_id} 轮守卫等价检查结果为 {equivalent}")
        # 保留重复项供计数，只忽略合取顺序、排版与等号两边的位置。
        reversed_atoms = {f"(= #b1 {extract})": bit_atoms[bit] for bit, extract in extracts.items()}
        if equivalent != "unsat" or Counter(reversed_atoms.get(item, item) for item in normalized) != Counter(expected_atoms):
            result.assertions.append(
                f"round_guard {function} 第 {round_id} 轮守卫期望 {expected_atoms or ['true']}，实际 {actual or ['true']}，"
                f"等价反例检查 {equivalent}")
    for parent, rounds in series.items():
        if rounds != list(expected_rounds):
            result.assertions.append(f"round_guard {function} 父调用 {parent} 的轮次期望 {list(expected_rounds)}，实际 {rounds}")


def report_native_checks(spec, source, ir, stderr):
    ir_files, = (shlex.split(line)[1:] for line in ir.read_text(encoding="utf-8").splitlines()
                 if line.startswith("files "))
    file_id, = (i for i, path in enumerate(ir_files) if Path(path).name == source.name)
    events = [json.loads(line)["event"] for line in stderr.splitlines()
              if line.startswith('{"kind":"probe_query_event",')]
    require(events and not any(event["type"] == "truncated" for event in events),
            f"第 {spec['line']} 行期望 {spec['count']} 次，实际无法计数，诊断缺失或被截断")
    return sum(event["source"]["file"] == file_id and event["source"]["line1"] == spec["line"]
               for event in events if event["type"] == "check")


def record_diagnostic(result, name, observe):
    try:
        result.diagnostics[name] = observe()
    except (CheckError, OSError, KeyError, ValueError, TypeError) as error:
        result.errors.append(f"{name} {error}")


def run_mode(scene, source, profile, mode, binary, directory, seconds, *, reverse=False, expected_failures=None,
             capture_shape=False, threads=None):
    result = ModeResult(threads=threads)
    model = (directory.parent if threads is None else directory.parent.parent) / "model.ir"
    output_name = f"{mode}-reverse" if reverse else mode
    target = directory / f"{output_name}.paths.{"jsonl" if capture_shape else "json"}"
    stats = directory / f"{output_name}.stats.json"
    config = directory / f"{mode}.toml"
    enabled = mode != "off"
    assertion_inputs = scene["assertion_inputs"]
    local_rejections = scene["expect_local_rejections"] if enabled else None
    prefix_rejection = scene["expect_prefix_rejection"] if enabled else None
    rejection_specs = scene["expect_rejections"] if enabled else []
    root_rejection = scene["root_rejection"] if enabled else None
    root_rejection_count = scene["expect_root_rejections"] if enabled else None
    read_data_ite = scene["read_data_ite"] if enabled else None
    record_specs = scene["expect_merge_records"]
    expected_records = None if record_specs is None else record_specs["merged" if enabled else "off"]
    observes_exception = any("exception" in row for row in scene["expected_outcomes"])
    loop_observations = enabled and has_loop_checks(scene)
    log = directory / f"{output_name}.log"
    try:
        target.unlink(missing_ok=True)
        stats.unlink(missing_ok=True)
        config.write_text(config_text(scene, profile, mode, threads=threads), encoding="utf-8")
        command = [str(binary), "-A", str(model), "-C", str(config)]
        detailed = (local_rejections is not None or prefix_rejection or root_rejection or rejection_specs
                    or root_rejection_count is not None or read_data_ite)
        diagnostic_level = "detail" if detailed else (
            "summary" if loop_observations else None)
        command.extend(["-p", "prop", "-T", str(threads if threads is not None else 2),
                   "--dump-paths", str(target), "--scenario-observations",
                   "--scenario-stats", str(stats),
                   *(["--dump-paths-jsonl"] if capture_shape else []),
                   *(arg for probe in scene["join_probes"] for arg in ("--join-probe", probe["probe"])),
                   *(["--sequential-ram"] if scene["sequential_ram"] else []),
                   *(["--merge-diagnostics", diagnostic_level] if diagnostic_level else []),
                   *(["--observe-assertion-failures"] if scene["assertion_failures"] else []),
                   *(["--observe-uncaught-exceptions"] if observes_exception else []),
                   *(["--reverse-region-ready"] if reverse else [])])
        if assertion_inputs is not None:
            assertions = directory / f"{output_name}.assertions.json"
            assertions.unlink(missing_ok=True)
            command.extend(["--dump-assertions", str(assertions)])
        process = run(command, seconds, cwd=directory, env={**os.environ, "ISLA_STATS": "1"})
        log.write_text(process.stdout + process.stderr, encoding="utf-8")
        require(process.returncode == 0 and "ok" in process.stdout.splitlines(),
                f"property 执行或性质失败（退出 {process.returncode}），见 {log}")
        result.diagnostics = {}
        if stats.is_file():
            record_diagnostic(result, "stats", lambda: json.loads(stats.read_text(encoding="utf-8")))
            observed_stats = result.diagnostics.pop("stats", {})
            if isinstance(observed_stats, dict):
                result.diagnostics.update(observed_stats)
            else:
                result.errors.append("stats 统计 JSON 须为对象")
        if threads == 1:
            claimed = process.stderr.splitlines().count("[REGION_ARM] worker_claimed")
            result.diagnostics["worker_claimed"] = claimed
            if claimed != 0:
                result.errors.append(f"worker_claimed 期望 0 次，实际 {claimed} 次")
        with target.open(encoding="utf-8") as stream:
            paths = [json.loads(line) for line in stream] if capture_shape else json.load(stream)
        require(isinstance(paths, list) and all(isinstance(path, dict) for path in paths),
                f"路径 JSON 须为对象列表，见 {target}")
        failures = [path for path in paths if path.get("terminal") is not None]
        known = {"assertion_failure", "uncaught_exception"} if observes_exception else {"assertion_failure"}
        known.update(row["terminal"] for row in scene["expected_outcomes"] if "terminal" in row)
        require(all(path["terminal"] in known for path in failures), "未知场景错误终态")
        reachability = []
        result.observations = summarize_paths(paths, scene, seconds, reachability=reachability)
        verify_expected_outcomes(scene, result.observations[0])
        if scene["join_probes"]:
            actual, differences = join_probe_differences(
                paths, scene, mode, seconds, profile=profile, reachability=reachability, expected_failures=expected_failures)
            result.diagnostics["join_probes"] = actual
            for entry in scene["join_probes"]:
                probe = entry["probe"]
                check = f"join_probes.{probe}"
                if check not in differences:
                    continue
                expected_groups = expected_probe_groups(scene, entry, mode, profile)
                if probe_coverage(expected_groups) == probe_coverage(actual[probe]):
                    result.capability_failures[check] = differences[check]
                else:
                    result.errors.append(differences[check])
        if enabled and scene["report_native_checks"] is not None:
            spec = scene["report_native_checks"]
            record_diagnostic(result, "report_native_checks", lambda: report_native_checks(
                spec, source, model, process.stderr))
            if "report_native_checks" in result.diagnostics and result.diagnostics["report_native_checks"] != spec["count"]:
                result.errors.append(f"report_native_checks 第 {spec['line']} 行期望 {spec['count']} 次，"
                                     f"实际 {result.diagnostics['report_native_checks']} 次")
        if assertion_inputs is not None:
            failures = assertion_partition(json.loads(assertions.read_text(encoding="utf-8")), scene, seconds)
            require(failures == set(map(tuple, assertion_inputs)), f"失败断言输入不符，实际 {sorted(failures)}")
            normal_inputs = {values for values, outcome in result.observations[0].items() if "终态" not in outcome}
            require(failures.isdisjoint(normal_inputs), "失败断言输入也到达了正常出口")
        if record_specs is not None:
            actual = [
                {"inputs": [list(inputs) for inputs in sorted(values)], "count": path.get("merge_records")}
                for path, values in zip(paths, reachability) if path.get("terminal") is None]
            result.diagnostics["merge_records"] = actual
            expected = [{"inputs": sorted(record["inputs"]), "count": record["count"]} for record in expected_records]
            if (not all(is_count(record["count"]) for record in actual)
                    or sorted(actual, key=lambda record: (record["inputs"], record["count"]))
                    != sorted(expected, key=lambda record: (record["inputs"], record["count"]))):
                result.errors.append(f"expect_merge_records 期望 {expected}，实际 {actual}")
        if loop_observations:
            loop_result = ModeResult(diagnostics=result.diagnostics)
            record_diagnostic(result, "loop_observations", lambda: verify_loop_observations(scene, loop_result, seconds))
            result.errors.extend([*loop_result.errors, *loop_result.assertions, *loop_result.capability_failures.values()])
        if enabled and scene["refutation_windows"] is not None:
            windows = {}
            for line in process.stderr.splitlines():
                if line.startswith('{"kind":"loop_refutation_roots"'):
                    row = json.loads(line)
                    require(is_count(row["window"]) and is_count(row["count"]),
                            f"refutation_windows 期望非负整数的窗口编号和根数，实际 {row}")
                    windows.setdefault(row["window"], []).append(row["count"])
            actual = sorted(sorted(counts) for counts in windows.values())
            result.diagnostics["refutation_windows"] = actual
            expected = sorted(sorted(counts) for counts in scene["refutation_windows"])
            if actual != expected:
                result.errors.append(f"refutation_windows 期望 {expected}，实际 {actual}")
        if detailed:
            try:
                diagnostic_rows = [json.loads(line) for line in process.stderr.splitlines() if line.startswith('{"')]
            except ValueError as error:
                result.errors.append(f"merge_diagnostics {error}")
                return result
            if rejection_specs:
                mismatches = {}
                record_diagnostic(result, "expect_rejections", lambda: verify_rejections(
                    diagnostic_rows, rejection_specs, profile, mismatches=mismatches, recover_truncated=True))
                result.errors.extend(mismatches.values())
            if root_rejection_count is not None:
                record_diagnostic(result, "expect_root_rejections",
                                  lambda: count_root_rejections(diagnostic_rows, result.diagnostics["region_attempts"]))
                actual = result.diagnostics.get("expect_root_rejections")
                if actual is not None and actual != root_rejection_count:
                    result.errors.append(f"expect_root_rejections 期望 {root_rejection_count}，实际 {actual}")
            if read_data_ite:
                record_diagnostic(result, "read_data_ite", lambda: verify_read_data_ite(
                    diagnostic_rows, paths, read_data_ite, result.diagnostics["loop_observations"], seconds))
            if root_rejection:
                matching = [row for row in diagnostic_rows if matches_root_rejection(row, root_rejection)]
                if len(matching) != 1:
                    result.errors.append(f"root_rejection 期望恰一次 {root_rejection}，实际 {matching}")
            if local_rejections is not None:
                record_diagnostic(result, "expect_local_rejections",
                                  lambda: verify_local_rejections(diagnostic_rows, local_rejections))
            if prefix_rejection:
                record_diagnostic(result, "expect_prefix_rejection",
                                  lambda: verify_prefix_rejection(diagnostic_rows, prefix_rejection))
        if capture_shape:
            result.shape_capture = paths, reachability
    except (CheckError, OSError, ValueError, KeyError, TypeError) as error:
        result.errors.append(str(error))
    return result


def run_profile(scene, source, profile, binary, directory, seconds, *, bitvector="64", capture_shape=False,
                threads=None):
    if threads is not None:
        directory /= f"T{threads}"
    directory.mkdir(parents=True, exist_ok=True)
    markers = scene["capability_xfails"] or {}
    results = {mode: run_mode(scene, source, profile, mode, binary, directory, seconds,
                              expected_failures=markers.get((bitvector, profile, mode)), capture_shape=capture_shape,
                              threads=threads)
               for mode in MODES}
    for mode, result in results.items():
        result.expected_failures = markers.get((bitvector, profile, mode), {})
    off, recursive, flat = (results[mode] for mode in MODES)
    finite_capability = finite_merge_capability(scene)
    if scene["reverse_region_ready"]:
        for mode in ("recursive", "flat"):
            forward = results[mode]
            reverse = run_mode(scene, source, profile, mode, binary, directory, seconds, reverse=True,
                               expected_failures=forward.expected_failures, threads=threads)
            forward.reverse_diagnostics = reverse.diagnostics
            forward.errors.extend(reverse.errors)
            forward.assertions.extend(reverse.assertions)
            forward.capability_failures.update(reverse.capability_failures)
            if (forward.observations is not None and reverse.observations is not None
                    and forward.observations[0] != reverse.observations[0]):
                forward.errors.append("同一 IR 的正序和逆序逐输入观测不同")
    for merged in (recursive, flat):
        if merged.observations is not None and off.observations is not None and not off.errors:
            difference = semantic_difference(off.observations[0], merged.observations[0])
            if difference:
                merged.errors.append(difference)
        elif not merged.errors:
            merged.errors.append("无法与关闭合并的基线比较")
    if (not recursive.errors and not flat.errors and recursive.observations is not None and flat.observations is not None
            and recursive.observations[0] != flat.observations[0]):
        for merged in (recursive, flat):
            merged.errors.append("平铺与递归的逐输入观测不同")

    for mode, result in results.items():
        if result.errors:
            result.status = "FAIL"
        elif has_loop_checks(scene):
            result.status = capability_status(result)
        elif finite_capability:
            result.status = capability_status(result, stale_is_error=False)
        elif result.capability_failures:
            result.status = capability_status(result)
        elif mode != "off" and scene["status"] == "xfail":
            result.status = "XFAIL" if result.assertions else "XPASS"
        else:
            result.status = "FAIL" if result.assertions else "PASS"
    return results


def capability_status(result, *, stale_is_error=True):
    failures = result.capability_failures.keys()
    expected = result.expected_failures.keys()
    if result.errors or result.assertions or failures - expected:
        return "FAIL"
    if stale_is_error and expected - failures:
        return "XPASS"
    return "XFAIL" if failures else "PASS"


def run_scene(scene, source, binaries, plugin, directory, seconds, *, shape_check=False, bless=False):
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
    records = []
    matrix = THREAD_MATRIX if scene["group"] == "parallel" or scene["thread_matrix"] else (None,)
    for width, binary in binaries.items():
        for profile in PROFILES:
            for threads in matrix:
                if scene["status"] == "todo" or errors:
                    results = {mode: ModeResult(status=status, errors=errors.copy(), threads=threads) for mode in MODES}
                else:
                    results = run_profile(scene, source, profile, binary, directory / f"B{width}-{profile}", seconds,
                                          bitvector=width, capture_shape=shape_check, threads=threads)
                    if threads == 1:
                        baseline = results
                    elif threads is not None:
                        verify_thread_equivalence(baseline, results)
                records.append((scene, f"B{width}", profile, results))
    if shape_check and scene["status"] != "todo" and not errors:
        verify_shapes(scene, source, directory, records, seconds, bless)
    yield from records


def verify_thread_equivalence(baseline, results):
    for mode, result in results.items():
        serial = baseline[mode]
        if serial.observations is None or result.observations is None:
            result.errors.append("无法与 -T 1 的逐输入观测比较")
        elif serial.observations[0] != result.observations[0]:
            result.errors.append(f"-T 1 与 -T {result.threads} 的逐输入观测不同")
        elif serial.observations[1] != result.observations[1]:
            result.errors.append(f"-T 1 与 -T {result.threads} 的完成路径输入划分不同")
        if ((serial.diagnostics or {}).get("join_probes") != (result.diagnostics or {}).get("join_probes")):
            result.errors.append(f"-T 1 与 -T {result.threads} 的汇合探针输入划分不同")
        if result.errors:
            result.status = "FAIL"


def verify_shapes(scene, source, directory, records, seconds, bless):
    from shape_expectations import Comparison, ShapeError, events, parse, render_file, select_mode, verify_labels
    from shape_observation import build_tree, draft_tree, prepare, render_cells, select_edges

    target = source.with_suffix(".shape.kdl")
    allowed = tuple(dict.fromkeys((scene["observe"], *scene["registers"])))
    actual_source = source.read_text(encoding="utf-8")
    all_results = {(width, profile, mode, result.threads): result for _, width, profile, results in records
                   for mode, result in results.items()}

    def fail(cell, message):
        result = all_results[cell]
        thread = f"/T{cell[3]}" if cell[3] is not None else ""
        result.errors.append(f"形状 {source.stem} {cell[0]}/{cell[1]}/{cell[2]}{thread} > {message}")
        result.status = "FAIL"

    observe = allowed
    if not bless:
        try:
            modes, observe = parse(target.read_text(encoding="utf-8"), scene["id"])
            expected_registers = set(allowed)
            observed_registers = set(observe)
            require(observed_registers == expected_registers,
                    f"形状 observe 须等于场景登记的寄存器，缺少 {sorted(expected_registers - observed_registers)}，"
                    f"多出 {sorted(observed_registers - expected_registers)}")
            verify_labels(modes, actual_source)
        except (CheckError, OSError, ShapeError) as error:
            for cell in all_results:
                fail(cell, str(error))
            return

    def edge_observer(path, reachable):
        conditions = input_conditions(scene, path, reachable)
        return select_edges(path, reachable, conditions, model_values, replay, query, seconds)

    cells = {}
    for key, result in all_results.items():
        if result.status not in {"PASS", "XFAIL"}:
            continue
        try:
            paths, reachability = result.shape_capture
            cells[key] = prepare(paths, reachability, result.observations[0], edge_observer)
        except (CheckError, ValueError, KeyError) as error:
            fail(key, str(error))

    if not cells:
        return
    try:
        labels, labeled_source, malformed = render_cells(cells, actual_source, generate=bless)
    except (CheckError, ValueError) as error:
        for cell in cells:
            fail(cell, str(error))
        return

    domain = sorted(set(input_domain(scene)) - set(map(tuple, scene["excluded_inputs"])))
    comparison = Comparison(scene["inputs"], domain, seconds, replay, query, equivalence, output_dir=directory)
    generated = {}
    for key, cell in cells.items():
        width, profile, mode, threads = key
        try:
            require(key not in malformed, malformed.get(key))
            result = all_results[key]
            actual = build_tree(cell, labels, comparison.guards, result.shape_capture[0], observe)
            if bless:
                # 逐输入终态、值、事件、探针及登记缺口已由原有判定核对。
                joins = [node for node in events(actual) if node.kind == "join"]
                outcomes = result.observations[0]
                normal_inputs = sum("终态" not in outcome for outcome in outcomes.values())
                require(mode == "off" or not scene["must_merge"] or normal_inputs <= 1 or joins,
                        f"必须合并但没有实际汇合，{scene['must_merge']}")
                require(mode != "off" or not joins, "关闭合并时出现实际汇合")
                key_mode = profile, mode
                expected = generated.get(key_mode)
                if expected is None:
                    expected = draft_tree(actual, comparison.guards, outcomes)
                comparison.check(expected, actual, f"mode {mode} 的共用形状期望")
                generated[key_mode] = expected
            else:
                expected, context = select_mode(modes, profile, mode)
                comparison.check(expected, actual, context)
        except (CheckError, OSError, ValueError, KeyError) as error:
            fail(key, str(error))

    if bless and generated:
        if any(result.threads is not None and result.status not in {"PASS", "XFAIL"} for result in all_results.values()):
            return
        content = render_file(scene["id"], observe, generated)
        try:
            modes, _ = parse(content, scene["id"])
            verify_labels(modes, labeled_source)
        except ShapeError as error:
            for key in cells:
                fail(key, f"生成的初稿无效 {error}")
            (directory / target.name).write_text(content, encoding="utf-8")
            return
        if labeled_source != actual_source:
            source.write_text(labeled_source, encoding="utf-8")
        target.write_text(content, encoding="utf-8")


def stale_capability_checks(result):
    if result.errors or result.assertions:
        return {}
    return {check: reason for check, reason in result.expected_failures.items()
            if check not in result.capability_failures}


def summary(records):
    rows = ["| 场景 | 位向量 | 配置 | off | recursive | flat |",
            "| --- | --- | --- | --- | --- | --- |"]
    for scene, width, profile, results in records:
        cells = [result.status for result in results.values()]
        threads = results[MODES[0]].threads
        config = profile if threads is None else f"{profile} / T{threads}"
        rows.append("| " + " | ".join([scene["id"], width, config, *cells]) + " |")
    stale = [
        f"- XPASS {scene['id']} / {width} / {profile} / {mode}"
        f"{f' / T{result.threads}' if result.threads is not None else ''} / {check}（{reason}）"
        for scene, width, profile, results in records
        for mode, result in results.items()
        for check, reason in sorted(stale_capability_checks(result).items())
    ]
    if stale:
        rows.extend(["", "## 应删除的登记", "", *stale])
    return "\n".join(rows)


def details(records):
    shown_todos = set()
    for scene, width, profile, results in records:
        if scene["status"] == "todo" and scene["id"] not in shown_todos:
            shown_todos.add(scene["id"])
            yield f"{scene['id']} / TODO\n{scene['reason']}"
        for mode, result in results.items():
            if result.errors or result.assertions or result.capability_failures or result.status == "XPASS":
                checks = list(result.capability_failures.values())
                for check, reason in sorted(result.expected_failures.items()):
                    if check in result.capability_failures:
                        checks.append(f"{check} 的预期缺口为 {reason}")
                suffix = "\n请移除已通过的 xfail 标记" if result.status == "XPASS" and not result.expected_failures else ""
                messages = "\n".join([*result.errors, *result.assertions, *checks])
                if scene["reason"] and result.status in ("FAIL", "XFAIL"):
                    messages += f"\n{scene['reason']}"
                threads = f" / T{result.threads}" if result.threads is not None else ""
                yield f"{scene['id']} / {width} / {profile} / {mode}{threads} / {result.status}\n{messages}{suffix}".rstrip()


def write_results(directory, records):
    rows = []
    for scene, width, profile, results in records:
        for mode, result in results.items():
            row = {"scenario": scene["id"], "bitvector": width, "profile": profile, "mode": mode,
                   "status": result.status, "diagnostics": result.diagnostics,
                   "reverse_diagnostics": result.reverse_diagnostics,
                   "errors": result.errors, "shape_differences": result.assertions}
            if result.threads is not None:
                row["threads"] = result.threads
            if has_loop_checks(scene) or finite_merge_capability(scene) or result.capability_failures:
                row["capability_failures"] = result.capability_failures
                row["expected_capability_failures"] = result.expected_failures
                row["stale_capability_checks"] = stale_capability_checks(result)
            rows.append(row)
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "results.json").write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def write_report(path, scenes, table, diagnostics):
    sections = ["# 路径合并场景运行", "", table]
    if diagnostics:
        sections += ["", "## 运行说明", "", "```text", "\n\n".join(diagnostics), "```"]
    for scene, source in scenes:
        sections += ["", f"## {scene['id']} · {scene['title']}", "", scene["intent"]]
        for key, label in [("must_merge", "必须合并"), ("must_not_merge", "须保留独立路径"), ("reason", "原因")]:
            if scene[key]:
                sections += ["", f"**{label}**　{scene[key]}"]
        sections += ["", "```sail", scene["source"].rstrip(), "```"]
        shape = source.with_suffix(".shape.kdl")
        if shape.is_file():
            sections += ["", "**交付形状**", "", '```kdl',
                         shape.read_text(encoding="utf-8").rstrip(), '```']
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(sections) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--path-merge-filter", default=".", help="场景名称或分组/场景名称正则")
    parser.add_argument("--property-bin-dir", type=Path, default=ROOT / "target/debug")
    parser.add_argument("--plugin", type=Path, default=ROOT / "isla-sail/plugin.cmxs")
    parser.add_argument("--scenarios-dir", type=Path, default=HERE / "scenarios")
    parser.add_argument("--output-dir", type=Path, default=ROOT / "output/path-merge-scenarios")
    parser.add_argument("--markdown", type=Path, help="写出含 Sail 源码的 Markdown")
    parser.add_argument("--bless", nargs="+", help="生成指定场景的形状初稿及缺少的源码标签")
    parser.add_argument("--bitvector", choices=(*BITVECTORS, "both"), default="64")
    parser.add_argument("--timeout", type=int, default=30, help="每条外部命令的墙钟外限，单位秒")
    args = parser.parse_args()
    try:
        selector = re.compile(args.path_merge_filter)
        require(args.timeout > 0, "--timeout 必须为正数")
        scenes = []
        names = set()
        for source in sorted(args.scenarios_dir.resolve().glob("*/*.sail")):
            if (selector.search(source.stem) or selector.search(f"{source.parent.name}/{source.stem}")) and (
                    args.bless is None or source.stem in args.bless):
                require(source.stem not in names, f"场景名重复：{source.stem}")
                names.add(source.stem)
                try:
                    scene = read_scene(source)
                    if scene["status"] != "todo":
                        require(scene["expected_outcomes"], "执行场景须登记完整的 expected_outcomes")
                        require(scene["join_probes"], "执行场景须登记实际续接处的 join_probes")
                    scenes.append((scene, source))
                except (CheckError, ValueError, OSError) as error:
                    raise CheckError(f"{source.name} 的元数据无效\n{error}") from error
        require(scenes, "没有匹配的场景")
        if args.bless:
            require(set(args.bless) == names, f"--bless 未匹配场景 {sorted(set(args.bless) - names)}")
        widths = BITVECTORS if args.bitvector == "both" else (args.bitvector,)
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
                   for record in run_scene(scene, source, binaries, plugin, directory / scene["id"], args.timeout,
                                           shape_check=True, bless=bool(args.bless))]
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
