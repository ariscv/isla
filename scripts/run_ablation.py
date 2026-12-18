#!/usr/bin/env python3
"""
IsArchFuzz 顶会标准消融实验调度、精确度量与统计分析脚本。

改进要点（对标 USENIX Security / CCS / MICRO 2024-2026 CPU Fuzzing 范式）：
1. 精确 TTB：优先读取 difftest-results.jsonl 中首次命中目标 bug 的 `campaign_elapsed_seconds`
   （彻底剔除 IR/缓存加载的固定启动开销与 --fuzz-stop-on-bugs 后的并发 worker drain 耗时）；
2. 精确 MTB：按 difftest-results.jsonl 实际完成顺序统计有效评估数 `first_hit_valid_mtb`
   （排除 unreplayable / infra_error / cancelled），同时保留 `first_hit_total_mtb`；
3. 支持固定墙钟时间协议（--time-limit -> --fuzz-time-limit）与固定预算协议；
4. 完整实现双侧 Mann-Whitney U 精确检验（小样本精确组合枚举，大样本带 tie 校正正态近似）
   与 Vargha-Delaney A12 效应量，并对未命中样本做右删失（right-censored）处理；
5. 原生解析标准 Verilator RTL 覆盖率（line / toggle / total points）随墙钟时间的累计增长曲线。
"""

import argparse
import glob
import itertools
import json
import math
import os
import pathlib
import re
import shutil
import statistics
import subprocess
import sys
import time
from typing import Dict, List, Optional, Tuple

WT = pathlib.Path("/data2/baiyifan/workplace/isla-runner/isla/.worktree/fuzz-bug-coverage-20261214")
ISARCH = WT / "target/release/isarch"
FROZEN_IR = "/data2/baiyifan/workplace/isla-runner/output/frozen-v3-atomic-20261202/rv64d.ir"

VEXII_DAG = "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/vexriscv/dag_vexiiriscv"
ARA_CACHES = "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/ara/caches"
ABLA_ROOT = "/data2/baiyifan/workplace/isla-runner/output/ablation-20261217"

BENCHMARKS: Dict[str, dict] = {
    "xs_7215": {
        "issue": "XiangShan#7215 (MemRegCache cancelled load)",
        "ir": FROZEN_IR,
        "config": "/data2/baiyifan/workplace/isla-runner/output/verify-bug-coverage-20261215/xs_v2_uarch.toml",
        "platform_dir": "/data2/baiyifan/workplace/xiangshan-v2/platform-bundle",
        "path_caches": [
            "/data2/baiyifan/workplace/isla-runner/output/verify-bug-coverage-20261215/xs-v2-caches/LOAD",
            f"{ABLA_ROOT}/xs7215-fresh-caches/zMUL",
            f"{ABLA_ROOT}/xs7215-fresh-caches/zRTYPE",
            f"{ABLA_ROOT}/xs7215-fresh-caches/zC_ADDW",
        ],
        "cache_encoding": "bin",
        "clauses": ["zLOAD", "zMUL", "zRTYPE", "zC_ADDW"],
        "source_corpus": f"{ABLA_ROOT}/xs7215-v2-corpus/initial-corpus.jsonl",
        "scenario": "xs7215-v2",
        "default_seed": 0,
        "budget": 300,
        "workers": 48,
        "program_timeout": 900,
    },
    "xs_7258": {
        "issue": "XiangShan#7258 (fence.i + vsetvl)",
        "ir": FROZEN_IR,
        "config": f"{ABLA_ROOT}/xs_v3_ablation.toml",
        "platform_dir": None,
        "path_caches": [
            "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/xiangshan/caches/VSETVL_json",
        ],
        "cache_encoding": None,
        "clauses": ["VSETVL"],
        "source_corpus": "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/xiangshan/verify_vsetvl_prelude_7258/initial-corpus.jsonl",
        "scenario": "ablation-xs7258",
        "default_seed": 0,
        "budget": 64,
        "workers": 32,
        "program_timeout": 600,
    },
    "vexii_multi_cov": {
        "issue": "VexiiRiscv 10-clause RTL Coverage & #235",
        "ir": FROZEN_IR,
        "config": f"{ABLA_ROOT}/sim-cov/vexiiriscv_cov.toml",
        "platform_dir": "/data2/baiyifan/workplace/platforms",
        "path_caches": [
            f"{VEXII_DAG}/zBTYPE",
            f"{VEXII_DAG}/zDIV",
            f"{VEXII_DAG}/zECALL",
            f"{VEXII_DAG}/zFENCEI",
            f"{VEXII_DAG}/zITYPE",
            f"{VEXII_DAG}/zJALR",
            f"{VEXII_DAG}/zLOAD",
            f"{VEXII_DAG}/zMUL",
            f"{VEXII_DAG}/zRTYPE",
            f"{VEXII_DAG}/zSTORE",
        ],
        "cache_encoding": "bin",
        "clauses": [
            "zBTYPE", "zDIV", "zECALL", "zFENCEI",
            "zITYPE", "zJALR", "zLOAD", "zMUL", "zRTYPE", "zSTORE",
        ],
        "source_corpus": f"{ABLA_ROOT}/vexii-multi10-corpus/initial-corpus.jsonl",
        "scenario": "vexii-multi-10",
        "default_seed": 0,
        "budget": 10000,
        "workers": 32,
        "program_timeout": 600,
        "collect_rtl_cov": True,
        "runner_subdir": "vexiiriscv",
    },
    "difuzzrtl_vexii_cov": {
        "issue": "DifuzzRTL 48-seed Baseline (VexiiRiscv 10-clause RTL Cov)",
        "ir": FROZEN_IR,
        "config": f"{ABLA_ROOT}/sim-cov/vexiiriscv_cov.toml",
        "platform_dir": "/data2/baiyifan/workplace/platforms",
        "path_caches": [
            f"{VEXII_DAG}/zBTYPE",
            f"{VEXII_DAG}/zDIV",
            f"{VEXII_DAG}/zECALL",
            f"{VEXII_DAG}/zFENCEI",
            f"{VEXII_DAG}/zITYPE",
            f"{VEXII_DAG}/zJALR",
            f"{VEXII_DAG}/zLOAD",
            f"{VEXII_DAG}/zMUL",
            f"{VEXII_DAG}/zRTYPE",
            f"{VEXII_DAG}/zSTORE",
        ],
        "cache_encoding": "bin",
        "clauses": [
            "zBTYPE", "zDIV", "zECALL", "zFENCEI",
            "zITYPE", "zJALR", "zLOAD", "zMUL", "zRTYPE", "zSTORE",
        ],
        "source_corpus": f"{ABLA_ROOT}/prior-work-corpora/difuzzrtl-vexii-48/initial-corpus.jsonl",
        "scenario": "vexii-multi-10",
        "default_seed": 0,
        "budget": 10000,
        "workers": 32,
        "program_timeout": 600,
        "collect_rtl_cov": True,
        "runner_subdir": "vexiiriscv",
    },
    "drvfuzz_vexii_cov": {
        "issue": "DRVFuzz (USENIX'26 SDModel) 48-seed Baseline (VexiiRiscv RTL Cov)",
        "ir": FROZEN_IR,
        "config": f"{ABLA_ROOT}/sim-cov/vexiiriscv_cov.toml",
        "platform_dir": "/data2/baiyifan/workplace/platforms",
        "path_caches": [
            f"{VEXII_DAG}/zBTYPE",
            f"{VEXII_DAG}/zDIV",
            f"{VEXII_DAG}/zECALL",
            f"{VEXII_DAG}/zFENCEI",
            f"{VEXII_DAG}/zITYPE",
            f"{VEXII_DAG}/zJALR",
            f"{VEXII_DAG}/zLOAD",
            f"{VEXII_DAG}/zMUL",
            f"{VEXII_DAG}/zRTYPE",
            f"{VEXII_DAG}/zSTORE",
        ],
        "cache_encoding": "bin",
        "clauses": [
            "zBTYPE", "zDIV", "zECALL", "zFENCEI",
            "zITYPE", "zJALR", "zLOAD", "zMUL", "zRTYPE", "zSTORE",
        ],
        "source_corpus": f"{ABLA_ROOT}/prior-work-corpora/drvfuzz-vexii-48/initial-corpus.jsonl",
        "scenario": "vexii-multi-10",
        "default_seed": 0,
        "budget": 10000,
        "workers": 32,
        "program_timeout": 600,
        "collect_rtl_cov": True,
        "runner_subdir": "vexiiriscv",
    },
    "ara_multi_494": {
        "issue": "Ara 8-clause Vector Pool (#494 vstart!=0)",
        "ir": FROZEN_IR,
        "config": str(WT / "configs/riscv64_ara_v128.toml"),
        "platform_dir": "/home/baiyifan/workplace-local/isla-runner/ara/ara",
        "path_caches": [
            f"{ARA_CACHES}/VFUNARY1",
            f"{ARA_CACHES}/VSETIVLI",
            f"{ARA_CACHES}/VSETVLI",
            f"{ARA_CACHES}/VSETVL",
            f"{ARA_CACHES}/VFMVFS",
            f"{ARA_CACHES}/VFMVSF",
            f"{ARA_CACHES}/VCPOP_M",
            f"{ARA_CACHES}/VFIRST_M",
        ],
        "cache_encoding": "bin",
        "clauses": [
            "VFUNARY1", "VSETIVLI", "VSETVLI", "VSETVL",
            "VFMVFS", "VFMVSF", "VCPOP_M", "VFIRST_M",
        ],
        "source_corpus": f"{ABLA_ROOT}/ara-multi8-corpus/initial-corpus.jsonl",
        "scenario": "ara-multi-8",
        "default_seed": 0,
        "budget": 300,
        "workers": 24,
        "program_timeout": 600,
    },
    "vexii_235": {
        "issue": "VexiiRiscv#235 (LsuPlugin 40-bit mtval)",
        "ir": FROZEN_IR,
        "config": f"{ABLA_ROOT}/sim-cov/vexiiriscv_cov.toml",
        "platform_dir": "/data2/baiyifan/workplace/platforms",
        "path_caches": [f"{VEXII_DAG}/zSTORE"],
        "cache_encoding": None,
        "clauses": ["zSTORE"],
        "source_corpus": "/data2/baiyifan/workplace/isla-runner/output/multi-cpu-20261216/vexriscv/repro_vexiiriscv_232_store/initial-corpus.jsonl",
        "scenario": "ablation-vexii_235",
        "default_seed": 42,
        "budget": 120,
        "workers": 32,
        "program_timeout": 300,
        "collect_rtl_cov": True,
        "runner_subdir": "vexiiriscv",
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
        if not src.exists():
            raise FileNotFoundError(f"Missing source corpus for {name}: {src}")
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
    if bench_name in ("vexii_235", "vexii_multi_cov"):
        if r.get("reason") == "tval" and r.get("isla_cause") in (5, 7):
            return True
        dut_o = (r.get("dut") or {}).get("outcome") or {}
        ref_o = (r.get("reference") or {}).get("outcome") or {}
        return (
            dut_o.get("cause") in (5, 7)
            and ref_o.get("cause") == dut_o.get("cause")
            and dut_o.get("tval") != ref_o.get("tval")
        )
    if bench_name == "ara_multi_494":
        # Ara#494: vstart != 0 causes illegal instruction trap on ref (cause=2) while Ara retires, or vice versa
        dut_o = (r.get("dut") or {}).get("outcome") or {}
        ref_o = (r.get("reference") or {}).get("outcome") or {}
        sample = r.get("sample") or {}
        vstart = (sample.get("pre_registers") or {}).get("vstart")
        vstart_nonzero = isinstance(vstart, dict) and "1" in str(vstart.get("bits", ""))
        return vstart_nonzero and (
            (dut_o.get("kind") == "retired" and ref_o.get("cause") == 2)
            or (ref_o.get("kind") == "retired" and dut_o.get("cause") == 2)
        )
    return True


_COV_LINE_RE = re.compile(r"^C '([^']+)' (\d+)\s*$")
_TOHOST_RE = re.compile(r"tohost\s*=\s*(\d+)")


def rtl_root_cause_signature(r: dict, sample_dir: pathlib.Path) -> tuple:
    """Hardware root-cause signature for mismatch deduplication (excludes clause_id)."""
    dut = r.get("dut") or {}
    ref = r.get("reference") or {}
    dut_o = dut.get("outcome") or {}
    ref_o = ref.get("outcome") or {}
    dut_tohost: Optional[int] = None
    ara_log = sample_dir / "ara" / "run.log"
    if ara_log.is_file():
        m = _TOHOST_RE.search(ara_log.read_text(errors="ignore"))
        if m:
            dut_tohost = int(m.group(1))
    return (
        r.get("bucket"),
        dut_o.get("kind"),
        dut_o.get("cause"),
        ref_o.get("kind"),
        ref_o.get("cause"),
        dut.get("failed_check"),
        ref.get("failed_check"),
        dut_tohost,
    )


def parse_verilator_cov_file(path: pathlib.Path) -> Tuple[set, set]:
    """Parse Verilator coverage.dat into (hit_line_points, hit_toggle_points)."""
    lines_hit = set()
    toggles_hit = set()
    try:
        text = path.read_text(errors="ignore")
    except Exception:
        return lines_hit, toggles_hit
    for row in text.splitlines():
        m = _COV_LINE_RE.match(row)
        if not m:
            continue
        cnt = int(m.group(2))
        if cnt <= 0:
            continue
        key = m.group(1)
        if "v_toggle/" in key or "\x01t\x02toggle" in key:
            toggles_hit.add(key)
        else:
            lines_hit.add(key)
    return lines_hit, toggles_hit


def parse_rtl_coverage_curve(
    run_dir: pathlib.Path,
    runner_subdir: str,
    ordered_samples: List[Tuple[int, float]],
    checkpoints: List[int],
) -> dict:
    """Compute cumulative Verilator RTL line/toggle coverage over wall-clock checkpoints."""
    cum_lines = set()
    cum_toggles = set()
    curve_time: Dict[str, dict] = {}
    cp_idx = 0
    files_found = 0
    for sample_id, elapsed in ordered_samples:
        while cp_idx < len(checkpoints) and elapsed > checkpoints[cp_idx]:
            t = checkpoints[cp_idx]
            curve_time[str(t)] = {
                "line": len(cum_lines),
                "toggle": len(cum_toggles),
                "total": len(cum_lines) + len(cum_toggles),
            }
            cp_idx += 1
        cov_path = run_dir / "difftest" / f"input-{sample_id:06d}" / runner_subdir / "coverage.dat"
        if cov_path.is_file():
            files_found += 1
            lh, th = parse_verilator_cov_file(cov_path)
            cum_lines.update(lh)
            cum_toggles.update(th)
            try:
                cov_path.unlink()
            except OSError:
                pass
    while cp_idx < len(checkpoints):
        t = checkpoints[cp_idx]
        curve_time[str(t)] = {
            "line": len(cum_lines),
            "toggle": len(cum_toggles),
            "total": len(cum_lines) + len(cum_toggles),
        }
        cp_idx += 1
    return {
        "cov_files": files_found,
        "final_line": len(cum_lines),
        "final_toggle": len(cum_toggles),
        "final_total": len(cum_lines) + len(cum_toggles),
        "by_seconds": curve_time,
    }


def parse_run_result(
    bench_name: str,
    run_dir: pathlib.Path,
    wall_seconds: float,
    cov_checkpoints: Optional[List[int]] = None,
    time_limit: Optional[int] = None,
) -> dict:
    b = BENCHMARKS[bench_name]
    runner_subdir = b.get("runner_subdir", "vexiiriscv")
    results_jsonl = run_dir / "difftest-results.jsonl"
    rows: List[Tuple[int, dict, pathlib.Path]] = []
    if results_jsonl.is_file():
        for line in results_jsonl.read_text(errors="ignore").splitlines():
            if not line.strip():
                continue
            try:
                r = json.loads(line)
            except Exception:
                continue
            sid = int(r.get("sample_id", 0))
            sample_dir = run_dir / "difftest" / f"input-{sid:06d}"
            rows.append((sid, r, sample_dir))
    else:
        for fpath in sorted(glob.glob(str(run_dir / "difftest/input-*/result.json"))):
            p = pathlib.Path(fpath)
            try:
                r = json.loads(p.read_text())
            except Exception:
                continue
            sid = int(r.get("sample_id", 0))
            rows.append((sid, r, p.parent))

    first_valid_mtb: Optional[int] = None
    first_total_mtb: Optional[int] = None
    first_ttb: Optional[float] = None
    valid_evals = 0
    total_evals = 0
    target_hits = 0
    any_bugs = 0
    unique_rtl_bug_sigs = set()
    infra = 0
    unreplayable = 0
    agree = 0
    ordered_samples: List[Tuple[int, float]] = []

    for sid, r, sample_dir in rows:
        elapsed = r.get("campaign_elapsed_seconds")
        if time_limit is not None and time_limit > 0 and elapsed is not None and float(elapsed) > float(time_limit):
            if b.get("collect_rtl_cov"):
                cov_path = sample_dir / runner_subdir / "coverage.dat"
                if cov_path.is_file():
                    try:
                        cov_path.unlink()
                    except OSError:
                        pass
            continue
        total_evals += 1
        bucket = r.get("bucket")
        status_kind = (r.get("status") or {}).get("kind")
        if elapsed is not None:
            ordered_samples.append((sid, float(elapsed)))
        if bucket in ("dut!=ref", "dut!=expected") and match_target_bug(bench_name, r, sample_dir):
            valid_evals += 1
            any_bugs += 1
            target_hits += 1
            unique_rtl_bug_sigs.add(rtl_root_cause_signature(r, sample_dir))
            if first_valid_mtb is None:
                first_valid_mtb = valid_evals
                first_total_mtb = total_evals
                if elapsed is not None:
                    first_ttb = round(float(elapsed), 3)
            continue
        if status_kind == "infra_error":
            infra += 1
            continue
        if status_kind in ("unreplayable", "cancelled"):
            unreplayable += 1
            continue
        valid_evals += 1
        if bucket == "agree":
            agree += 1
        elif bucket in ("dut!=ref", "dut!=expected"):
            any_bugs += 1
            unique_rtl_bug_sigs.add(rtl_root_cause_signature(r, sample_dir))

    campaign_stop = run_dir / "campaign-stop.json"
    campaign_seconds = None
    stop_reason = None
    if campaign_stop.is_file():
        try:
            cs = json.loads(campaign_stop.read_text())
            campaign_seconds = round(float(cs.get("campaign_seconds", 0.0)), 3)
            stop_reason = cs.get("stop_reason")
        except Exception:
            pass

    out = {
        "total_evals": total_evals,
        "valid_evals": valid_evals,
        "agree": agree,
        "any_bugs": any_bugs,
        "unique_rtl_bugs": len(unique_rtl_bug_sigs),
        "target_hits": target_hits,
        "infra_failures": infra,
        "unreplayable": unreplayable,
        "hit": first_valid_mtb is not None,
        "first_hit_valid_mtb": first_valid_mtb,
        "first_hit_total_mtb": first_total_mtb,
        "first_hit_ttb": first_ttb,
        "campaign_seconds": campaign_seconds,
        "stop_reason": stop_reason,
        "wall_seconds": round(wall_seconds, 2),
    }

    if b.get("collect_rtl_cov"):
        cps = cov_checkpoints or [30, 60, 120, 180, 240, 300]
        out["rtl_cov"] = parse_rtl_coverage_curve(
            run_dir, runner_subdir, ordered_samples, cps
        )
    return out


def vargha_delaney_a12(xs: List[float], ys: List[float], higher_is_better: bool = False) -> Optional[float]:
    if not xs or not ys:
        return None
    wins = 0.0
    for x in xs:
        for y in ys:
            if (x > y) if higher_is_better else (x < y):
                wins += 1.0
            elif x == y:
                wins += 0.5
    return round(wins / (len(xs) * len(ys)), 3)


def mann_whitney_u_pvalue(xs: List[float], ys: List[float]) -> Optional[float]:
    """Two-sided Mann-Whitney U p-value (exact permutation for n1+n2<=16, tie-corrected normal approx otherwise)."""
    n1, n2 = len(xs), len(ys)
    if n1 == 0 or n2 == 0:
        return None
    combined = [(v, 0) for v in xs] + [(v, 1) for v in ys]
    combined.sort(key=lambda t: t[0])
    # Assign average midranks
    ranks = [0.0] * (n1 + n2)
    i = 0
    tie_counts: List[int] = []
    while i < n1 + n2:
        j = i + 1
        while j < n1 + n2 and combined[j][0] == combined[i][0]:
            j += 1
        avg_rank = (i + 1 + j) / 2.0
        for k in range(i, j):
            ranks[k] = avg_rank
        if j - i > 1:
            tie_counts.append(j - i)
        i = j

    r1_obs = sum(ranks[k] for k in range(n1 + n2) if combined[k][1] == 0)
    u1_obs = r1_obs - n1 * (n1 + 1) / 2.0
    u_obs = min(u1_obs, n1 * n2 - u1_obs)

    if n1 + n2 <= 16:
        total = 0
        extreme = 0
        for idxs in itertools.combinations(range(n1 + n2), n1):
            total += 1
            r1 = sum(ranks[k] for k in idxs)
            u1 = r1 - n1 * (n1 + 1) / 2.0
            u = min(u1, n1 * n2 - u1)
            if u <= u_obs + 1e-12:
                extreme += 1
        return round(min(1.0, extreme / total), 4)

    n = n1 + n2
    tie_term = sum(t * (t * t - 1) for t in tie_counts) / (n * (n - 1)) if n > 1 else 0.0
    var_u = (n1 * n2 / 12.0) * ((n + 1) - tie_term)
    if var_u <= 0.0:
        return 1.0
    mean_u = n1 * n2 / 2.0
    z = (abs(u_obs - mean_u) - 0.5) / math.sqrt(var_u)
    p = math.erfc(max(0.0, z) / math.sqrt(2.0))
    return round(min(1.0, p), 4)


def run_one(
    bench_name: str,
    variant_name: str,
    seed: int,
    frozen_corpus: pathlib.Path,
    out_root: pathlib.Path,
    budget_override: Optional[int],
    time_limit: Optional[int],
    workers_override: Optional[int],
    stop_on_bugs: int,
    cov_checkpoints: Optional[List[int]],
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
    if time_limit and time_limit > 0:
        cmd += ["--fuzz-time-limit", str(time_limit)]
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

    env = os.environ.copy()
    if b.get("collect_rtl_cov"):
        env["ISLA_ALWAYS_DUMP_COV"] = "1"
        env["ISLA_COV_FEEDBACK_LINE_ONLY"] = "1"
    t0 = time.monotonic()
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
    elapsed = time.monotonic() - t0
    (run_dir.parent / f"seed-{seed}.log").write_text(proc.stdout[-25000:])
    res = parse_run_result(bench_name, run_dir, elapsed, cov_checkpoints, time_limit=time_limit)
    res["exit_code"] = proc.returncode
    res["seed"] = seed
    res["budget"] = budget
    res["time_limit"] = time_limit
    return res


def format_tables(results: dict, benches: List[str], variants: List[str]) -> Tuple[str, str]:
    md = ["| Benchmark | " + " | ".join(variants) + " |"]
    md.append("| :--- | " + " | ".join([":---:"] * len(variants)) + " |")
    tex = [
        r"\begin{table}[t]",
        r"\centering",
        r"\caption{Ablation Study: Hit Rate, Median Valid MTB, Exact Campaign TTB, $\hat{A}_{12}$ and Mann-Whitney U $p$-value.}",
        r"\begin{tabular}{l" + "c" * len(variants) + "}",
        r"\toprule",
        "Benchmark & " + " & ".join(v.replace("_", r"\_") for v in variants) + r" \\",
        r"\midrule",
    ]
    for b in benches:
        md_row = [BENCHMARKS[b]["issue"]]
        tex_row = [BENCHMARKS[b]["issue"].replace("#", r"\#").replace("_", r"\_")]
        is_cov = bool(BENCHMARKS[b].get("collect_rtl_cov"))

        if is_cov:
            full_vals = [float((r.get("rtl_cov") or {}).get("final_total", 0)) for r in results[b].get("full", [])]
            for v in variants:
                runs = results[b].get(v, [])
                vals = [float((r.get("rtl_cov") or {}).get("final_total", 0)) for r in runs]
                lines = [int((r.get("rtl_cov") or {}).get("final_line", 0)) for r in runs]
                toggles = [int((r.get("rtl_cov") or {}).get("final_toggle", 0)) for r in runs]
                evals = [int(r.get("valid_evals", 0)) for r in runs]
                if vals:
                    med_tot = int(statistics.median(vals))
                    med_l = int(statistics.median(lines))
                    med_t = int(statistics.median(toggles))
                    med_e = int(statistics.median(evals))
                    stat_str = ""
                    if v != "full" and full_vals:
                        a12 = vargha_delaney_a12(full_vals, vals, higher_is_better=True)
                        pval = mann_whitney_u_pvalue(full_vals, vals)
                        stat_str = f" (A12={a12}, p={pval})"
                    cell = f"{med_tot} (L:{med_l}/T:{med_t}, n={med_e}){stat_str}"
                else:
                    cell = "—"
                md_row.append(cell)
                tex_row.append(cell.replace("#", r"\#"))
        else:
            full_runs = results[b].get("full", [])
            full_ttb = [
                float(r["first_hit_ttb"]) if (r["hit"] and r["first_hit_ttb"] is not None)
                else float(r.get("time_limit") or r.get("campaign_seconds") or r["wall_seconds"])
                for r in full_runs
            ]
            for v in variants:
                runs = results[b].get(v, [])
                hits = [r for r in runs if r["hit"]]
                n = len(runs)
                v_ttb = [
                    float(r["first_hit_ttb"]) if (r["hit"] and r["first_hit_ttb"] is not None)
                    else float(r.get("time_limit") or r.get("campaign_seconds") or r["wall_seconds"])
                    for r in runs
                ]
                stat_str = ""
                if v != "full" and full_ttb and v_ttb:
                    a12 = vargha_delaney_a12(full_ttb, v_ttb, higher_is_better=False)
                    pval = mann_whitney_u_pvalue(full_ttb, v_ttb)
                    stat_str = f" (A12={a12}, p={pval})"
                if hits:
                    med_mtb = int(statistics.median(r["first_hit_valid_mtb"] for r in hits))
                    ttbs = [r["first_hit_ttb"] for r in hits if r["first_hit_ttb"] is not None]
                    med_ttb = round(statistics.median(ttbs), 1) if ttbs else round(
                        statistics.median(r["wall_seconds"] for r in hits), 1
                    )
                    cell = f"{len(hits)}/{n} | #{med_mtb} ({med_ttb}s){stat_str}"
                else:
                    cell = f"0/{n} (—){stat_str}"
                md_row.append(cell)
                tex_row.append(cell.replace("#", r"\#"))
        md.append("| " + " | ".join(md_row) + " |")
        tex.append(" & ".join(tex_row) + r" \\")
    tex += [r"\bottomrule", r"\end{tabular}", r"\end{table}"]
    return "\n".join(md), "\n".join(tex)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", default="/data2/baiyifan/workplace/isla-runner/output/ablation-20261217")
    ap.add_argument("--benchmarks", default="xs_7258,xs_7215,vexii_multi_cov,ara_multi_494")
    ap.add_argument("--variants", default="full,generic_mut,wo_struct_mut,wo_shadow,random_shadow,wo_prelude,isa_only_fb,wo_fb")
    ap.add_argument("--seeds", default="", help="Comma-separated seeds; empty uses each benchmark's default_seed")
    ap.add_argument("--budget", type=int, default=None)
    ap.add_argument("--time-limit", type=int, default=None, help="Fixed wall-clock campaign time limit (seconds)")
    ap.add_argument("--workers", type=int, default=None)
    ap.add_argument("--stop-on-bugs", type=int, default=1)
    ap.add_argument("--cov-checkpoints", default="30,60,120,180,240,300")
    ap.add_argument("--freeze-only", action="store_true")
    args = ap.parse_args()

    out_root = pathlib.Path(args.out_dir)
    out_root.mkdir(parents=True, exist_ok=True)
    benches = [b.strip() for b in args.benchmarks.split(",") if b.strip()]
    variants = [v.strip() for v in args.variants.split(",") if v.strip()]
    cov_cps = [int(x) for x in args.cov_checkpoints.split(",") if x.strip()]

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
                r = run_one(
                    b, v, seed, frozen[b], out_root,
                    args.budget, args.time_limit, args.workers, args.stop_on_bugs, cov_cps,
                )
                print(f"  -> {r}", flush=True)
                results[b][v].append(r)
                (out_root / "ablation-results.json").write_text(json.dumps(results, indent=2))

    md, tex = format_tables(results, benches, variants)
    (out_root / "ablation-table.md").write_text(md + "\n")
    (out_root / "ablation-table.tex").write_text(tex + "\n")
    print("\n=== Markdown Table ===\n" + md)


if __name__ == "__main__":
    main()
