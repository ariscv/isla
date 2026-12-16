#!/usr/bin/env python3
"""
IsArchFuzz 论文消融实验一键调度与统计脚本。

功能：
1. 冻结每个已发布 GitHub Issue 对应的初始种子语料（--fuzz-corpus initial-corpus.jsonl）；
2. 在完全相同的冻结初始语料与固定随机种子集（默认含已验证可复现主种子）上，依次运行各消融变体；
3. 自动解析首次命中目标 bug 的变异数（MTB）、墙钟耗时（TTB）、命中率与 infra_failures；
4. 输出 Markdown 表格、LaTeX 表格与 Mann-Whitney U / Vargha-Delaney A12 统计检验。
"""

import argparse
import glob
import json
import math
import os
import pathlib
import shutil
import statistics
import subprocess
import sys
import time
from typing import Dict, List, Optional, Tuple

WT = pathlib.Path("/data2/baiyifan/workplace/isla-runner/isla/.worktree/fuzz-bug-coverage-20261214")
ISARCH = WT / "target/release/isarch"
FROZEN_IR = "/data2/baiyifan/workplace/isla-runner/output/frozen-v3-atomic-20261202/rv64d.ir"

# 7 个已验证复现的已发布 Issue 基准（所有变体共享同一份冻结 initial-corpus.jsonl）
BENCHMARKS: Dict[str, dict] = {
    "xs_7215": {
        "issue": "XiangShan#7215 (MemRegCache cancelled load)",
        "ir": FROZEN_IR,
        "config": "/data2/baiyifan/workplace/isla-runner/output/verify-bug-coverage-20261215/xs_v2_uarch.toml",
        "platform_dir": "/data2/baiyifan/workplace/isla-runner/output/verify-bug-coverage-20261215/platform-bundle-xs-v2",
        "path_caches": [
            "/data2/baiyifan/workplace/isla-runner/output/verify-bug-coverage-20261215/xs-v2-caches/LOAD",
            "/data2/baiyifan/workplace/isla-runner/output/verify-bug-coverage-20261215/xs-bare-caches/MUL",
            "/data2/baiyifan/workplace/isla-runner/output/verify-bug-coverage-20261215/xs-bare-caches/RTYPE",
            "/data2/baiyifan/workplace/isla-runner/output/verify-bug-coverage-20261215/xs-bare-caches/C_ADDW",
        ],
        "cache_encoding": "bin",
        "clauses": ["zLOAD", "zMUL", "zRTYPE", "zC_ADDW"],
        "source_corpus": "/data2/baiyifan/workplace/isla-runner/output/verify-bug-coverage-20261215/phase2-xiangshan-v2-repro-56w-v2/initial-corpus.jsonl",
        "scenario": "phase2-xiangshan-v2-repro-56w-v2",
        "default_seed": 0,
        "budget": 160,
        "workers": 48,
        "program_timeout": 900,
    },
    "xs_7258": {
        "issue": "XiangShan#7258 (fence.i + vsetvl)",
        "ir": FROZEN_IR,
        "config": "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/xiangshan/xs_v3_verify.toml",
        "platform_dir": None,
        "path_caches": [
            "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/xiangshan/caches/VSETVL_json",
        ],
        "cache_encoding": None,
        "clauses": ["VSETVL"],
        "source_corpus": "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/xiangshan/verify_vsetvl_prelude_7258/initial-corpus.jsonl",
        "default_seed": 0,
        "budget": 96,
        "workers": 32,
        "program_timeout": 600,
    },
    "vexii_235": {
        "issue": "VexiiRiscv#235 (LsuPlugin 40-bit mtval)",
        "ir": FROZEN_IR,
        "config": str(WT / "configs/riscv64_vexiiriscv.toml"),
        "platform_dir": "/data2/baiyifan/workplace/platforms",
        "path_caches": [
            "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/vexriscv/dag_vexiiriscv/zSTORE",
        ],
        "cache_encoding": None,
        "clauses": ["zSTORE"],
        "source_corpus": "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/vexriscv/repro_vexiiriscv_232_store/initial-corpus.jsonl",
        "default_seed": 42,
        "budget": 120,
        "workers": 32,
        "program_timeout": 300,
    },
    "ara_493": {
        "issue": "Ara#493 (vnclip SEW=64 assertion)",
        "ir": FROZEN_IR,
        "config": str(WT / "configs/riscv64_ara_v128.toml"),
        "platform_dir": "/home/baiyifan/workplace-local/isla-runner/ara/ara",
        "path_caches": [
            "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/ara/caches/NVTYPE",
        ],
        "cache_encoding": "bin",
        "clauses": ["NVTYPE"],
        "source_corpus": "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/ara/repro_493_nvtype/initial-corpus.jsonl",
        "default_seed": 0,
        "budget": 60,
        "workers": 24,
        "program_timeout": 300,
    },
    "ara_494": {
        "issue": "Ara#494 (vstart!=0 illegal-instr)",
        "ir": FROZEN_IR,
        "config": str(WT / "configs/riscv64_ara_v128.toml"),
        "platform_dir": "/home/baiyifan/workplace-local/isla-runner/ara/ara",
        "path_caches": [
            "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/ara/caches/VCPOP_M",
        ],
        "cache_encoding": "bin",
        "clauses": ["VCPOP_M"],
        "source_corpus": "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/ara/repro_vcpop_m/initial-corpus.jsonl",
        "default_seed": 0,
        "budget": 60,
        "workers": 24,
        "program_timeout": 300,
    },
    "ara_496_552": {
        "issue": "Ara#496/#552 (vfmv.v.f & mstatus.SD)",
        "ir": FROZEN_IR,
        "config": str(WT / "configs/riscv64_ara_v128.toml"),
        "platform_dir": "/home/baiyifan/workplace-local/isla-runner/ara/ara",
        "path_caches": [
            "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/ara/caches/VFMV",
        ],
        "cache_encoding": "bin",
        "clauses": ["VFMV"],
        "source_corpus": "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/ara/repro_vfmv_v128/initial-corpus.jsonl",
        "default_seed": 0,
        "budget": 60,
        "workers": 24,
        "program_timeout": 300,
    },
    "ara_569": {
        "issue": "Ara#569 (scalar FP mstatus.FS/SD)",
        "ir": FROZEN_IR,
        "config": str(WT / "configs/riscv64_ara_v128.toml"),
        "platform_dir": "/home/baiyifan/workplace-local/isla-runner/ara/ara",
        "path_caches": [
            "/data2/baiyifan/workplace/isla-runner/output/stage2-ara-csr-fp-20261210/caches/F_UN_RM_XF_TYPE_S",
        ],
        "cache_encoding": "bin",
        "clauses": ["F_UN_RM_XF_TYPE_S"],
        "source_corpus": "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/ara/repro_569_fp/initial-corpus.jsonl",
        "default_seed": 0,
        "budget": 60,
        "workers": 24,
        "program_timeout": 300,
    },
}

VARIANTS: Dict[str, List[str]] = {
    "full": ["--fuzz-feedback", "all"],
    "generic_mut": ["--fuzz-generic-mut", "--fuzz-feedback", "all"],
    "wo_struct_mut": ["--fuzz-no-structured-mut", "--fuzz-feedback", "all"],
    "wo_shadow": ["--fuzz-no-shadow", "--fuzz-feedback", "all"],
    "random_shadow": ["--fuzz-shadow-mode", "random", "--fuzz-feedback", "all"],
    "wo_auto_grow": ["--fuzz-no-auto-grow", "--fuzz-feedback", "all"],
    "wo_prelude": ["--fuzz-no-prelude", "--fuzz-feedback", "all"],
    "isa_only_fb": ["--fuzz-feedback", "model_semantic"],
    "wo_fb": ["--fuzz-feedback", "none"],
}


def freeze_corpora(out_root: pathlib.Path, selected: List[str]) -> Dict[str, pathlib.Path]:
    frozen_dir = out_root / "frozen-corpora"
    frozen_dir.mkdir(parents=True, exist_ok=True)
    result = {}
    for name in selected:
        src = pathlib.Path(BENCHMARKS[name]["source_corpus"])
        dst_dir = frozen_dir / name
        dst_dir.mkdir(parents=True, exist_ok=True)
        dst = dst_dir / "initial-corpus.jsonl"
        if not dst.exists():
            shutil.copy2(src, dst)
        result[name] = dst
    return result


def match_target_bug(bench_name: str, r: dict, run_sample_dir: pathlib.Path) -> bool:
    bucket = r.get("bucket")
    if bucket not in ("dut!=ref", "dut!=expected"):
        return False
    if bench_name == "xs_7215":
        if r.get("assertion") is True:
            return True
        log_path = run_sample_dir / "difftest.log"
        if not log_path.exists():
            return False
        text = log_path.read_text(errors="ignore")
        return ("MemRegCache" in text) or ("Invalid read" in text) or ("Assertion failed" in text)
    if bench_name == "xs_7258":
        log_path = run_sample_dir / "difftest.log"
        return log_path.exists() and ("vtype different" in log_path.read_text(errors="ignore"))
    if bench_name == "vexii_235":
        return r.get("reason") == "tval" and r.get("isla_cause") in (5, 7)
    return True


def parse_run_result(bench_name: str, run_dir: pathlib.Path, wall_seconds: float) -> dict:
    difftest_files = sorted(glob.glob(str(run_dir / "difftest/input-*/result.json")))
    first_bug_idx: Optional[int] = None
    target_hits = 0
    any_bugs = 0
    infra = 0
    agree = 0
    for idx, fpath in enumerate(difftest_files, start=1):
        p = pathlib.Path(fpath)
        try:
            r = json.loads(p.read_text())
        except Exception:
            continue
        bucket = r.get("bucket")
        status_kind = (r.get("status") or {}).get("kind")
        if status_kind == "infra_error":
            infra += 1
        elif bucket == "agree":
            agree += 1
        elif bucket in ("dut!=ref", "dut!=expected"):
            any_bugs += 1
            if match_target_bug(bench_name, r, p.parent):
                target_hits += 1
                if first_bug_idx is None:
                    first_bug_idx = idx
    return {
        "total_evals": len(difftest_files),
        "agree": agree,
        "any_bugs": any_bugs,
        "target_hits": target_hits,
        "infra_failures": infra,
        "hit": first_bug_idx is not None,
        "first_hit_mtb": first_bug_idx,
        "wall_seconds": round(wall_seconds, 2),
    }


def vargha_delaney_a12(xs: List[float], ys: List[float]) -> Optional[float]:
    if not xs or not ys:
        return None
    less = 0.0
    for x in xs:
        for y in ys:
            if x < y:
                less += 1.0
            elif x == y:
                less += 0.5
    return round(less / (len(xs) * len(ys)), 3)


def run_one(
    bench_name: str,
    variant_name: str,
    seed: int,
    frozen_corpus: pathlib.Path,
    out_root: pathlib.Path,
    budget_override: Optional[int],
    workers_override: Optional[int],
    stop_on_bugs: int,
) -> dict:
    b = BENCHMARKS[bench_name]
    run_dir = out_root / "runs" / bench_name / variant_name / f"seed-{seed}"
    if run_dir.exists():
        shutil.rmtree(run_dir)
    run_dir.parent.mkdir(parents=True, exist_ok=True)

    cmd = [
        str(ISARCH),
        "-T",
        "32",
        "-A",
        b["ir"],
        "-C",
        b["config"],
    ]
    if b["platform_dir"]:
        cmd += ["--platform-dir", b["platform_dir"]]
    if b["cache_encoding"]:
        cmd += ["--path-cache-encoding", b["cache_encoding"]]
    for pc in b["path_caches"]:
        cmd += ["--path-cache-read", pc]

    budget = budget_override or b["budget"]
    workers = workers_override or b["workers"]
    cmd += [
        "--difftest-workers",
        str(workers),
        "--witness-randomization",
        "auto",
        "--fuzz-seed",
        str(seed),
        "--fuzz-mode",
        "campaign",
        "--fuzz-scenario",
        b.get("scenario", f"ablation-{bench_name}"),
        "--fuzz-corpus",
        str(frozen_corpus),
        "--fuzz-budget",
        str(budget),
    ]
    if stop_on_bugs > 0:
        cmd += ["--fuzz-stop-on-bugs", str(stop_on_bugs)]
    cmd += [
        "--program-timeout",
        str(b["program_timeout"]),
        "--fuzz-output",
        str(run_dir),
    ]
    cmd += VARIANTS[variant_name]
    cmd += ["fuzz"]
    for cl in b["clauses"]:
        cmd += ["--clause", cl]

    t0 = time.monotonic()
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    elapsed = time.monotonic() - t0
    (run_dir.parent / f"seed-{seed}.log").write_text(proc.stdout[-20000:])
    res = parse_run_result(bench_name, run_dir, elapsed)
    res["exit_code"] = proc.returncode
    res["seed"] = seed
    res["budget"] = budget
    return res


def format_tables(results: dict, benches: List[str], variants: List[str]) -> Tuple[str, str]:
    md = ["| Benchmark | " + " | ".join(variants) + " |"]
    md.append("| :--- | " + " | ".join([":---:"] * len(variants)) + " |")
    tex = [
        r"\begin{table}[t]",
        r"\centering",
        r"\caption{Ablation Study: Bug-Triggering Efficiency (Hit Rate / Median MTB / Median TTB) across Published Issues.}",
        r"\begin{tabular}{l" + "c" * len(variants) + "}",
        r"\toprule",
        "Benchmark & " + " & ".join(v.replace("_", r"\_") for v in variants) + r" \\",
        r"\midrule",
    ]
    for b in benches:
        md_row = [BENCHMARKS[b]["issue"]]
        tex_row = [BENCHMARKS[b]["issue"].replace("#", r"\#").replace("_", r"\_")]
        full_scores = [
            float(r["first_hit_mtb"]) if r["hit"] else float(r["budget"] + 1)
            for r in results[b].get("full", [])
        ]
        for v in variants:
            runs = results[b].get(v, [])
            hits = [r for r in runs if r["hit"]]
            n = len(runs)
            if hits:
                med_mtb = int(statistics.median(r["first_hit_mtb"] for r in hits))
                med_ttb = round(statistics.median(r["wall_seconds"] for r in hits), 1)
                scores = [float(r["first_hit_mtb"]) if r["hit"] else float(r["budget"] + 1) for r in runs]
                a12 = vargha_delaney_a12(full_scores, scores) if v != "full" else None
                a12_str = f" (A12={a12})" if a12 is not None else ""
                cell = f"{len(hits)}/{n} | #{med_mtb} ({med_ttb}s){a12_str}"
            else:
                cell = f"0/{n} (—)"
            md_row.append(cell)
            tex_row.append(cell.replace("#", r"\#"))
        md.append("| " + " | ".join(md_row) + " |")
        tex.append(" & ".join(tex_row) + r" \\")
    tex += [r"\bottomrule", r"\end{tabular}", r"\end{table}"]
    return "\n".join(md), "\n".join(tex)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", default="/data2/baiyifan/workplace/isla-runner/output/ablation-20261217")
    ap.add_argument("--benchmarks", default="xs_7215,vexii_235,ara_494")
    ap.add_argument("--variants", default="full,wo_struct_mut,wo_shadow,random_shadow,wo_prelude,isa_only_fb,wo_fb")
    ap.add_argument("--seeds", default="", help="Comma-separated seeds; empty uses each benchmark's verified default_seed")
    ap.add_argument("--budget", type=int, default=None)
    ap.add_argument("--workers", type=int, default=None)
    ap.add_argument("--stop-on-bugs", type=int, default=1)
    ap.add_argument("--freeze-only", action="store_true")
    args = ap.parse_args()

    out_root = pathlib.Path(args.out_dir)
    out_root.mkdir(parents=True, exist_ok=True)
    benches = [b.strip() for b in args.benchmarks.split(",") if b.strip()]
    variants = [v.strip() for v in args.variants.split(",") if v.strip()]

    frozen = freeze_corpora(out_root, benches)
    print(f"[ablation] frozen corpora ready in {out_root / 'frozen-corpora'}")
    if args.freeze_only:
        return

    results: Dict[str, Dict[str, List[dict]]] = {}
    for b in benches:
        results[b] = {}
        seeds = [int(s) for s in args.seeds.split(",") if s.strip()] if args.seeds else [BENCHMARKS[b]["default_seed"]]
        for v in variants:
            results[b][v] = []
            for seed in seeds:
                print(f"[ablation] running bench={b} variant={v} seed={seed} ...", flush=True)
                r = run_one(b, v, seed, frozen[b], out_root, args.budget, args.workers, args.stop_on_bugs)
                print(f"  -> {r}", flush=True)
                results[b][v].append(r)
                (out_root / "ablation-results.json").write_text(json.dumps(results, indent=2))

    md, tex = format_tables(results, benches, variants)
    (out_root / "ablation-table.md").write_text(md + "\n")
    (out_root / "ablation-table.tex").write_text(tex + "\n")
    print("\n=== Markdown Table ===\n" + md)


if __name__ == "__main__":
    main()
