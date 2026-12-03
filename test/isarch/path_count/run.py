#!/usr/bin/env python3
"""isarch 路径数回归。

scenarios/<组>/<名>.sail 是指向 test/path-merge 场景的软链接；同名 .shape.kdl 登记三个数：

    unmerged N   不开合并时的终态路径数
    merged N     开合并后的终态路径数
    expanded N   开合并后按守卫结构展开的路径数（分支相加、串行相乘，不逐条枚举）

本脚本给场景套一个最小的指令入口，用 `isarch solve-state` 各跑一次不合并与合并，
读取结果摘要里的 path-count 并与登记值比较。
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SCENARIOS = HERE / "scenarios"
SOURCES = ROOT / "test/path-merge/scenarios"
CLAUSE = "PATHCOUNT"
KEYS = ("unmerged", "merged", "expanded")
PRESERVE = ("execute", "encdec_forwards", "encdec_compressed_forwards", "assembly_forwards",
            "ext_decode", "ext_decode_compressed")
BASE_CONFIG = """pc = "PC"

[[toolchain]]
name = "default"

[mmu]
page_table_base = "0"
page_size = "4096"
s2_page_table_base = "0"
s2_page_size = "4096"

[threads]
base = "0"
top = "4096"
stride = "4096"

[symbolic_addrs]
base = "4096"
top = "8192"
stride = "16"

[registers.defaults]
cur_privilege = "Machine"
"""


class Unsupported(Exception):
    """场景无法经 isarch 入口得到可比的路径数。"""


def metadata(source):
    header = re.match(r"\A// --- TOML\n((?://[^\n]*\n)*)// ---\n", source)
    if not header:
        raise Unsupported("缺少 TOML 元数据块")
    return tomllib.loads("\n".join(line[2:].removeprefix(" ") for line in header[1].splitlines()))


def wrapper(source):
    """prop 的参数变成指令字段，由 isarch 按符号操作数给出。"""
    signature = re.search(r"^function prop\((.*?)\)\s*->", source, re.M | re.S)
    if not signature:
        raise Unsupported("没有可识别的 prop 函数")
    parameters = [p.strip() for p in signature[1].split(",") if p.strip() and p.strip() != "()"]
    types = []
    for parameter in parameters:
        match = re.fullmatch(r"\w+\s*:\s*(bits\(\d+\))", parameter)
        if not match:
            raise Unsupported(f"不支持的 prop 参数：{parameter}")
        types.append(match[1])
    names = [f"a{i}" for i in range(len(types))]
    widths = [int(t[5:-1]) for t in types]
    if sum(widths) > 30:
        raise Unsupported(f"prop 参数共 {sum(widths)} 位，放不进指令字")
    payload = {0: "unit", 1: types[0] if types else ""}.get(len(types), f"({', '.join(types)})")
    pattern = f"{CLAUSE}({', '.join(names) if names else '()'})"
    # 操作数依次拼进指令字（低两位固定 11），译码按相同切片取回，编码回环可核对。
    parts = [f"sail_zeros({30 - sum(widths)})"] if sum(widths) < 30 else []
    word = " @ ".join([*parts, *names, "0b11"])
    low, slices = 2 + sum(widths), []
    for width in widths:
        low -= width
        slices.append(f"bv[{low + width - 1} .. {low}]")
    decoded = f"{CLAUSE}({', '.join(slices) if slices else '()'})"
    lines = ['$include "scenario.sail"', ""]
    if not re.search(r"^register PC\b", source, re.M):
        lines.append("register PC : bits(64)")
    if not re.search(r"^(let|type) xlen\b", source, re.M):
        lines.append("let xlen : int(64) = 64")
    lines += [
        f"union instruction = {{{CLAUSE} : {payload}}}",
        f"function encdec_forwards({pattern} : instruction) -> bits(32) = {word}",
        "function encdec_compressed_forwards(_ : instruction) -> bits(16) = 0x0000",
        'function assembly_forwards(_ : instruction) -> string = "pathcount"',
        f"function ext_decode(bv : bits(32)) -> instruction = {decoded}",
        f"function ext_decode_compressed(_ : bits(16)) -> instruction = ext_decode(0x00000003)",
        "val execute : instruction -> bool",
        f"function execute({pattern}) = prop({', '.join(names)})",
    ]
    return "\n".join(lines) + "\n"


def config(scene, merging, mode=None):
    text = BASE_CONFIG
    if scene.get("const_primops"):
        text += "\n[const_primops]\n" + "".join(
            f"{json.dumps(k)} = {json.dumps(v)}\n" for k, v in scene["const_primops"].items())
    if merging:
        options = dict(scene.get("path_merge", {}))
        if "merge_concrete_values" in scene:
            options["merge_concrete_values"] = scene["merge_concrete_values"]
        if "assertion_inputs" in scene:
            options["arm_error_leaf"] = True
        if mode:
            options["prefix_compact"] = False
        text += "\n[execution_limits.path_merge]\n" + "".join(
            f"{k} = {json.dumps(v)}\n" for k, v in options.items())
        if mode:
            text += f'\n[execution_limits.path_merge.enumeration]\nenabled = true\nmode = "{mode}"\n'
        if mode == "count":
            # 只限制每个守卫类内的位片组合，守卫类本身仍全部计数。
            text += "class_cap = 1\nenumeration_threads = 1\n"
    return text


def command(argv, cwd, seconds, log, env=None):
    with open(log, "w", encoding="utf-8") as out:
        try:
            return subprocess.run(argv, cwd=cwd, stdout=out, stderr=subprocess.STDOUT, env=env,
                                  timeout=seconds).returncode
        except subprocess.TimeoutExpired:
            raise Unsupported(f"超过 {seconds} 秒限时，见 {log}")


def build(scenario, directory, args):
    source = scenario.read_text(encoding="utf-8")
    directory.mkdir(parents=True, exist_ok=True)
    # Sail 的 $include 只按相对路径查找，在构建目录里链接到场景。
    link = directory / "scenario.sail"
    link.unlink(missing_ok=True)
    link.symlink_to(scenario.resolve())
    # 场景按相对路径引用同目录的 .inc 公共片段。
    for shared in scenario.resolve().parent.glob("*.inc"):
        linked = directory / shared.name
        linked.unlink(missing_ok=True)
        linked.symlink_to(shared)
    (directory / "entry.sail").write_text(wrapper(source), encoding="utf-8")
    argv = ["sail", "-plugin", str(args.plugin), "-isla"]
    for name in PRESERVE:
        argv += ["-isla-preserve", name]
    argv += ["entry.sail", str(ROOT / "test/property/include/config.sail"), "-o", "model"]
    if command(argv, directory, args.timeout, directory / "sail.log"):
        raise Unsupported(f"Sail 编译失败，见 {directory / 'sail.log'}")
    return metadata(source)


def run(scene, directory, merging, args, mode=None):
    """返回结果摘要里的路径计数。超时等不完整执行直接报错，绝不把部分结果当总数。"""
    work = directory / (mode or ("merged" if merging else "off"))
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)
    (work / "config.toml").write_text(config(scene, merging, mode), encoding="utf-8")
    argv = [str(args.isarch), "-A", str(directory / "model.ir"), "-C", "config.toml", "-T", str(args.threads),
            "--path-merging" if merging else "--no-path-merging", "solve-state", f"--clause={CLAUSE}"]
    log = work / "isarch.log"
    env = {**os.environ, "ISLA_ENUM_MEASURE": "1"} if mode == "count" else None
    code = command(argv, work, args.timeout, log, env)
    result = work / "output" / f"rv64_z{CLAUSE}.json"
    if not result.is_file():
        raise Unsupported(f"isarch 退出码 {code}，没有结果文件，见 {work / 'isarch.log'}")
    summary = json.loads(result.read_text(encoding="utf-8"))["summary"]
    # exit、异常和断言失败是计数内的终态；超时和中止会丢路径。
    lost = {key: summary[key] for key in (
        "execution-timeouts", "smt-timeouts", "model-query-timeouts", "pending-batches", "stop_reason",
        "solver_timeout_dropped_paths") if summary.get(key)}
    if lost:
        raise Unsupported(f"执行不完整：{lost}")
    counts = summary["path-count"]
    if mode == "count":
        reports = [json.loads(line.split(" ", 1)[1]) for line in log.read_text().splitlines()
                   if line.startswith("[MERGE_ENUMERATION_MEASURE] ")]
        complete = [report for report in reports if report["phase"] == "complete"]
        if any(report["path_truncated"] for report in complete):
            raise Unsupported(f"守卫类计数被截断，见 {log}")
        counts["counted_classes"] = sum(report["counted_classes"] for report in complete)
        counts["counted_terminals"] = len(complete)
    return counts


def measure(scene, directory, args):
    unmerged = run(scene, directory, False, args)
    merged = run(scene, directory, True, args)
    return {"unmerged": unmerged["terminal-paths"], "merged": merged["terminal-paths"],
            "expanded": int(merged["expanded-paths"])}


def read_expected(path):
    rows = [line.split() for line in path.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.lstrip().startswith("//")]
    if [row[0] for row in rows] != list(KEYS) or any(len(row) != 2 or not row[1].isdigit() for row in rows):
        raise ValueError(f"{path} 须依次且只含 {'、'.join(KEYS)} 三行")
    return {key: int(value) for key, value in rows}


def describe(counts):
    return "，".join(f"{key} {counts[key]}" for key in KEYS)


def check(scenario, args):
    name = f"{scenario.parent.name}/{scenario.stem}"
    directory = args.output / name
    try:
        want = read_expected(scenario.with_suffix(".shape.kdl"))
        actual = measure(build(scenario, directory, args), directory, args)
    except (Unsupported, ValueError, OSError) as error:
        return name, "FAIL", str(error), None
    if actual != want:
        return name, "FAIL", f"期望 {describe(want)}；实测 {describe(actual)}", actual
    return name, "PASS", describe(actual), actual


def bless(source, args):
    """按实测写入三个数。链接已存在时只改数值。"""
    name = f"{source.parent.name}/{source.stem}"
    directory = args.output / name
    try:
        actual = measure(build(source, directory, args), directory, args)
    except (Unsupported, OSError) as error:
        return name, "SKIP", str(error), None
    link = SCENARIOS / name
    link.parent.mkdir(parents=True, exist_ok=True)
    target = link.with_suffix(".sail")
    if not target.exists():
        target.symlink_to(os.path.relpath(source, target.parent))
    link.with_suffix(".shape.kdl").write_text("".join(f"{key} {actual[key]}\n" for key in KEYS), encoding="utf-8")
    return name, "BLESS", describe(actual), actual


def compare_bound(scenario, args):
    name = f"{scenario.parent.name}/{scenario.stem}"
    directory = args.output / name
    try:
        scene = build(scenario, directory, args)
        bound = run(scene, directory, True, args, "bound")
        exact = run(scene, directory, True, args, "count")
        for key in ("terminal-paths", "expanded-paths"):
            if bound[key] != exact[key]:
                raise Unsupported(f"两种模式的 {key} 不一致，见 {directory}")
        upper = int(bound["upper-paths"])
        counted = exact["counted_classes"]
        detail = (f"上界 {upper}，守卫类 {counted}，峰值 {bound['peak-classes']}，"
                  f"查询 {bound['queries']}，count 覆盖 {exact['counted_terminals']}/{exact['terminal-paths']} 个终态")
        if upper < counted:
            status = "FAIL"
        elif exact["counted_terminals"] != exact["terminal-paths"]:
            status = "PARTIAL"
        else:
            status = "EQUAL" if upper == counted else "UPPER"
        return name, status, detail, None
    except (Unsupported, KeyError, ValueError, OSError) as error:
        return name, "FAIL", str(error), None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isarch", type=Path, default=ROOT / "target/release/isarch")
    parser.add_argument("--plugin", type=Path, default=ROOT / "isla-sail/plugin.cmxs")
    parser.add_argument("--output", type=Path, default=ROOT / "target/isarch-path-count")
    parser.add_argument("--filter", default="", help="只运行名称匹配该正则的场景")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=120)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--bless", action="store_true", help="按实测结果登记 path-merge 场景")
    mode.add_argument("--compare-bound", action="store_true", help="关闭前缀压缩，对照上界与已枚举的守卫类数")
    args = parser.parse_args()
    for key in ("isarch", "plugin", "output"):
        setattr(args, key, getattr(args, key).resolve())
    for key in ("isarch", "plugin"):
        if not getattr(args, key).is_file():
            parser.error(f"找不到 --{key}：{getattr(args, key)}")
    root = SOURCES if args.bless else SCENARIOS
    selected = [p for p in sorted(root.glob("*/*.sail"))
                if re.search(args.filter, f"{p.parent.name}/{p.stem}")]
    if not selected:
        parser.error("没有匹配的场景")
    worker = compare_bound if args.compare_bound else bless if args.bless else check
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(lambda path: worker(path, args), selected))
    for name, status, detail, _ in results:
        print(f"{status} {name}: {detail}")
    differ = [(name, counts) for name, _, _, counts in results if counts and counts["expanded"] != counts["unmerged"]]
    if not args.compare_bound:
        print(f"展开数与不合并路径数不同的场景：{len(differ)}")
        for name, counts in differ:
            print(f"  {name}: {describe(counts)}")
    counts = {status: sum(r[1] == status for r in results) for status in sorted({r[1] for r in results})}
    print("汇总：" + "，".join(f"{k} {v}" for k, v in counts.items()))
    return 1 if counts.get("FAIL") else 0


if __name__ == "__main__":
    sys.exit(main())
