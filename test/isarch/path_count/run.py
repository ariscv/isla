#!/usr/bin/env python3
"""精确核对 isarch 守卫结构展开数和可行守卫类的递推结果。"""

import argparse
import json
import os
import re
import subprocess
import sys
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SCENARIOS = HERE / "scenarios"
CLAUSE = "PATHCOUNT"
KEYS = ("expanded", "bound")
REMOVED_FIELDS = {"expect_paths_unmerged", "expect_paths_merged", "unmerged", "merged"}
PMP_CASES = (
    ("riscv/m-aligned-load-pmp-one", 1, 254),
    ("riscv/m-aligned-load-pmp-two", 2, 1361),
)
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
    scene = tomllib.loads("\n".join(line[2:].removeprefix(" ") for line in header[1].splitlines()))
    if obsolete := REMOVED_FIELDS.intersection(scene):
        raise ValueError(f"场景元数据含已删除的字段：{'、'.join(sorted(obsolete))}")
    return scene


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


def config(scene):
    text = BASE_CONFIG
    if scene.get("const_primops"):
        text += "\n[const_primops]\n" + "".join(
            f"{json.dumps(k)} = {json.dumps(v)}\n" for k, v in scene["const_primops"].items())
    options = dict(scene.get("path_merge", {}))
    if "assertion_inputs" in scene:
        options["arm_error_leaf"] = True
    text += "\n[execution_limits.path_merge]\n" + "".join(
        f"{k} = {json.dumps(v)}\n" for k, v in options.items())
    return text + '\n[execution_limits.path_merge.enumeration]\nenabled = true\nmode = "bound"\n'


def command(argv, cwd, seconds, log):
    with open(log, "w", encoding="utf-8") as out:
        try:
            return subprocess.run(argv, cwd=cwd, stdout=out, stderr=subprocess.STDOUT,
                                  timeout=seconds).returncode
        except subprocess.TimeoutExpired:
            raise Unsupported(f"超过 {seconds} 秒限时，见 {log}")


def build(scenario, directory, args):
    source = scenario.read_text(encoding="utf-8")
    scene = metadata(source)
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
    return scene


def run(directory, args, ir, config_text, clause, seconds, options=(), encoding=()):
    """读取一次完整执行的 isarch 结果。"""
    directory.mkdir(parents=True, exist_ok=True)
    result = directory / "output" / f"rv64_z{clause}.json"
    result.unlink(missing_ok=True)
    (directory / "config.toml").write_text(config_text, encoding="utf-8")
    argv = [str(args.isarch), "-A", str(ir), "-C", "config.toml", "-T", str(args.threads),
            "--path-merging", *options, "solve-state", f"--clause={clause}", *encoding]
    log = directory / "isarch.log"
    code = command(argv, directory, seconds, log)
    if code or not result.is_file():
        raise Unsupported(f"isarch 退出码 {code}，见 {log}")
    output = json.loads(result.read_text(encoding="utf-8"))
    summary = output["summary"]
    # exit、异常和断言失败是计数内的终态；超时和中止会丢路径。
    lost = {key: summary[key] for key in (
        "execution-timeouts", "smt-timeouts", "model-query-timeouts", "pending-batches", "stop_reason",
        "solver_timeout_dropped_paths") if summary.get(key)}
    if lost:
        raise Unsupported(f"执行不完整：{lost}")
    return output


def measure(scene, directory, args):
    output = run(directory / "bound", args, directory / "model.ir", config(scene), CLAUSE, args.timeout)
    counts = output["summary"]["path-count"]
    return {"expanded": int(counts["expanded-paths"]), "bound": int(counts["upper-paths"])}


def read_expected(path):
    rows = [line.split() for line in path.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.lstrip().startswith("//")]
    if [row[0] for row in rows] != list(KEYS) or any(len(row) != 2 or not row[1].isdigit() for row in rows):
        raise ValueError(f"{path} 须依次且只含 expanded、bound 两项固定值")
    return {key: int(value) for key, value in rows}


def describe(counts):
    return "，".join(f"{key} {counts[key]}" for key in KEYS)


def check(scenario, args):
    name = f"{scenario.parent.name}/{scenario.stem}"
    directory = args.output / name
    try:
        want = read_expected(scenario.with_suffix(".shape.kdl"))
        actual = measure(build(scenario, directory, args), directory, args)
    except (Unsupported, KeyError, ValueError, OSError) as error:
        return name, "FAIL", str(error)
    if actual != want:
        return name, "FAIL", f"期望 {describe(want)}，实测 {describe(actual)}"
    return name, "PASS", describe(actual)


def check_pmp(case, args):
    """固定 M 态及对齐，关闭其余 PMP 表项，在缺省压缩下精确展开守卫。"""
    name, entries, expected = case
    directory = args.output / name
    try:
        frozen = args.frozen or next((base / "output/frozen-v3-atomic-20261202" for base in (ROOT, *ROOT.parents)
                                      if (base / "output/frozen-v3-atomic-20261202/load.toml").is_file()), None)
        if frozen is None:
            raise Unsupported("缺少冻结的 RISC-V 输入，请通过 --frozen 指定目录")
        base = (frozen / "load.toml").read_text(encoding="utf-8")
        if args.frozen is None:
            # 内置冻结输入中的合并表属于历史版本。模型和诊断继续使用原配置。
            model_config, region_config = base.split("\n[execution_limits.path_merge]\n", 1)
            diagnostics = "[execution_limits.path_merge.diagnostics]"
            _, diagnostic_config = region_config.split(diagnostics, 1)
            long_profile = (ROOT / "test/path-merge/long.toml").read_text(encoding="utf-8")
            base = f"{model_config}\n\n{long_profile}{diagnostics}{diagnostic_config}"
        constraints = ["= ((_ extract 17 17) mstatus.bits) #b0", "= ((_ extract 2 0) x1) #b000"]
        constraints.extend(f"= ((_ extract 4 3) pmpcfg_n[{index}].bits) #b00" for index in range(entries, 16))
        text = base.replace('sys_pmp_count = "64 : %i64"', 'sys_pmp_count = "16 : %i64"')
        text = text.replace('allowed = ["Machine", "Supervisor", "User"]', 'allowed = ["Machine"]')
        text = text.replace("initial = [\n", "initial = [\n" + "".join(f"    {json.dumps(c)},\n" for c in constraints), 1)
        text += ('\n[execution_limits.path_merge.enumeration]\nenabled = true\nmode = "count"\n'
                 'class_cap = 1\n')
        timeout = max(300, args.timeout)
        output = run(directory, args, (frozen / "rv64d.ir").resolve(), text, "LOAD", timeout + 30,
                     ("--tastic", "default", "--solver-on-unknown", "panic",
                      "--program-timeout", str(timeout)), ("--instruction-bits=0x0000b103", f"--timeout={timeout}s"))
        counts = [item["merge_enumeration"] for item in output["gen"]]
        if any(count["path_truncated"] for count in counts):
            raise Unsupported("守卫类枚举被截断")
        actual = sum(count["counted_classes"] for count in counts)
    except (Unsupported, KeyError, ValueError, OSError) as error:
        return name, "FAIL", str(error)
    if actual != expected:
        return name, "FAIL", f"期望 {expected} 个守卫类，实测 {actual}"
    return name, "PASS", f"守卫类 {actual}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))
    parser.add_argument("--isarch", type=Path, default=target / "release/isarch")
    parser.add_argument("--plugin", type=Path, default=ROOT / "isla-sail/plugin.cmxs")
    parser.add_argument("--output", type=Path, default=target / "isarch-path-count")
    parser.add_argument("--frozen", type=Path, help="冻结 RISC-V 输入的目录，包含 rv64d.ir 和 load.toml")
    parser.add_argument("--filter", default="", help="只运行名称匹配该正则的场景")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=120)
    args = parser.parse_args()
    for key in ("isarch", "plugin", "output"):
        setattr(args, key, getattr(args, key).resolve())
    selected = [p for p in sorted(SCENARIOS.glob("*/*.sail"))
                if re.search(args.filter, f"{p.parent.name}/{p.stem}")]
    pmp_cases = [case for case in PMP_CASES if re.search(args.filter, case[0])]
    if not selected and not pmp_cases:
        parser.error("没有匹配的场景")
    if not args.isarch.is_file():
        parser.error(f"找不到 --isarch：{args.isarch}")
    if selected and not args.plugin.is_file():
        parser.error(f"找不到 --plugin：{args.plugin}")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pmp = [pool.submit(check_pmp, case, args) for case in pmp_cases]
        results = list(pool.map(lambda path: check(path, args), selected))
        results.extend(job.result() for job in pmp)
    for name, status, detail in results:
        print(f"{status} {name}: {detail}")
    failures = sum(status == "FAIL" for _, status, _ in results)
    print(f"汇总：PASS {len(results) - failures}，FAIL {failures}")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
