#!/usr/bin/env python3
"""用 solve-state 的真实加载、执行和收集入口核对符号断言。"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]


def run(binary, work):
    model = work / "model"
    subprocess.run([
        "sail", "-plugin", str(ROOT / "isla-sail/plugin.cmxs"), "-isla",
        "--isla-preserve", "encdec_forwards", "--isla-preserve", "ext_decode",
        "--isla-preserve", "assembly_forwards", str(Path(__file__).with_name("symbolic-assertion.sail")),
        str(ROOT / "test/property/include/config.sail"), "-o", str(model),
    ], cwd=work, check=True)
    failures = []
    for clause, opcode in [("CHECK", 3), ("DIRECT", 19)]:
        for mode in ["--no-path-merging", "--path-merging"]:
            for y in [None, 0, 1]:
                case = work / f"{clause}-{mode}-{y}"
                case.mkdir()
                command = [str(binary), "-A", str(model.with_suffix(".ir")), "-C", str(ROOT / "configs/plain.toml"),
                           "-T", "1", mode, "--path-cache-only", "--path-cache-write", "cache",
                           "--path-cache-format", "json", "solve-state", "--clause", clause]
                if y is not None:
                    command.append(f"--instruction-bits=0x{opcode | (y << 2):08x}")
                result = subprocess.run(command, cwd=case, capture_output=True, text=True, timeout=60)
                manifest = case / "cache/manifest.json"
                if result.returncode != 0 or not manifest.exists():
                    raise RuntimeError(f"{case.name} 运行失败（退出 {result.returncode}）：{result.stderr}")
                cache = json.loads(manifest.read_text())
                batch = json.loads((case / f"output/rv64_z{clause}.json").read_text())
                # 普通失败由 collector 过滤；带错误标记的叶子保存在缓存。两者均须有独立输入域。
                counts = (cache["normal_paths"],
                          cache["execution_error_paths"] + batch["summary"]["assertion-filtered-paths"])
                expected = (int(y != 0), int(y != 1))
                print(case.name, counts, flush=True)
                if counts != expected:
                    failures.append(f"{case.name} 期望 {expected}，实际 {counts}")
    if failures:
        raise AssertionError("\n".join(failures))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isarch", type=Path, default=ROOT / "target/release/isarch")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        run(args.isarch.resolve(), Path(folder))
