#!/usr/bin/env python3
"""
IsArchFuzz 消融实验调度、精确度量与统计分析脚本。

核心纪律：
1. 路径可复现：从脚本位置解析仓库根（REPO_ROOT），禁止硬编码历史工作树或个人目录；
   外部资产通过 --assets-manifest / --assets-root / --platforms-dir 或环境变量注入，
   并在运行前核验二进制、Git 提交及关键输入摘要。
2. 精确 TTB/MTB：按 difftest-results.jsonl 实际完成顺序统计有效评估数，
   仅有效评估进入 RTL 覆盖率时间序列；失败运行（exit_code != 0 或缺少结果）单独列出，
   不混入正常零命中统计。
3. 正向覆盖点分类：仅将 Verilator v_line 归入 line，v_toggle 归入 toggle，
   显式排除 v_branch / v_user 等非 line 通道。
4. 防误删保护：先完成全部参数与资产校验再执行；默认拒绝覆盖已有运行目录（除非
   显式传 --overwrite），默认保留原始 coverage.dat（除非显式传 --cleanup-cov）。
"""

import argparse
import glob
import hashlib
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

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


def _default_isarch() -> pathlib.Path:
    env_bin = os.environ.get("ISARCH_BIN")
    if env_bin:
        return pathlib.Path(env_bin)
    return REPO_ROOT / "target" / "release" / "isarch"


def _build_benchmarks(
    assets_root: Optional[pathlib.Path],
    platforms_dir: Optional[pathlib.Path],
    frozen_ir: Optional[pathlib.Path],
) -> Dict[str, dict]:
    ar = str(assets_root) if assets_root else ""
    pd = str(platforms_dir) if platforms_dir else ""
    ir = str(frozen_ir) if frozen_ir else (f"{ar}/rv64d.ir" if ar else "")
    vexii_dag = f"{ar}/vexriscv/dag_vexiiriscv" if ar else ""
    ara_caches = f"{ar}/ara/caches" if ar else ""

    return {
        "xs_7215": {
            "issue": "XiangShan#7215 (MemRegCache cancelled load)",
            "ir": ir,
            "config": f"{ar}/xs_v2_uarch.toml" if ar else str(REPO_ROOT / "configs/riscv64_xiangshan.toml"),
            "platform_dir": f"{pd}/xiangshan-v2/platform-bundle" if pd else None,
            "path_caches": [
                f"{ar}/xs-v2-caches/LOAD",
                f"{ar}/xs7215-fresh-caches/zMUL",
                f"{ar}/xs7215-fresh-caches/zRTYPE",
                f"{ar}/xs7215-fresh-caches/zC_ADDW",
            ] if ar else [],
            "cache_encoding": "bin",
            "clauses": ["zLOAD", "zMUL", "zRTYPE", "zC_ADDW"],
            "source_corpus": f"{ar}/xs7215-v2-corpus/initial-corpus.jsonl" if ar else "",
            "scenario": "xs7215-v2",
            "default_seed": 0,
            "budget": 300,
            "workers": 48,
            "program_timeout": 900,
        },
        "xs_7258": {
            "issue": "XiangShan#7258 (fence.i + vsetvl)",
            "ir": ir,
            "config": f"{ar}/xs_v3_ablation.toml" if ar else str(REPO_ROOT / "configs/riscv64_xiangshan.toml"),
            "platform_dir": None,
            "path_caches": [f"{ar}/xiangshan/caches/VSETVL_json"] if ar else [],
            "cache_encoding": None,
            "clauses": ["VSETVL"],
            "source_corpus": f"{ar}/xiangshan/verify_vsetvl_prelude_7258/initial-corpus.jsonl" if ar else "",
            "scenario": "ablation-xs7258",
            "default_seed": 0,
            "budget": 64,
            "workers": 32,
            "program_timeout": 600,
        },
        "vexii_multi_cov": {
            "issue": "VexiiRiscv 10-clause RTL Coverage & #235",
            "ir": ir,
            "config": f"{ar}/sim-cov/vexiiriscv_cov.toml" if ar else str(REPO_ROOT / "configs/riscv64_vexiiriscv.toml"),
            "platform_dir": pd or None,
            "path_caches": [
                f"{vexii_dag}/{cl}"
                for cl in ["zBTYPE", "zDIV", "zECALL", "zFENCEI", "zITYPE", "zJALR", "zLOAD", "zMUL", "zRTYPE", "zSTORE"]
            ] if vexii_dag else [],
            "cache_encoding": "bin",
            "clauses": [
                "zBTYPE", "zDIV", "zECALL", "zFENCEI",
                "zITYPE", "zJALR", "zLOAD", "zMUL", "zRTYPE", "zSTORE",
            ],
            "source_corpus": f"{ar}/vexii-multi10-corpus/initial-corpus.jsonl" if ar else "",
            "scenario": "vexii-multi-10",
            "default_seed": 0,
            "budget": 10000,
            "workers": 32,
            "program_timeout": 600,
            "collect_rtl_cov": True,
            "runner_subdir": "vexiiriscv",
        },
        "difuzzrtl_vexii_cov": {
            "issue": "DifuzzRTL 48-seed Initial-Corpus Control (VexiiRiscv 10-clause RTL Cov)",
            "ir": ir,
            "config": f"{ar}/sim-cov/vexiiriscv_cov.toml" if ar else str(REPO_ROOT / "configs/riscv64_vexiiriscv.toml"),
            "platform_dir": pd or None,
            "path_caches": [
                f"{vexii_dag}/{cl}"
                for cl in ["zBTYPE", "zDIV", "zECALL", "zFENCEI", "zITYPE", "zJALR", "zLOAD", "zMUL", "zRTYPE", "zSTORE"]
            ] if vexii_dag else [],
            "cache_encoding": "bin",
            "clauses": [
                "zBTYPE", "zDIV", "zECALL", "zFENCEI",
                "zITYPE", "zJALR", "zLOAD", "zMUL", "zRTYPE", "zSTORE",
            ],
            "source_corpus": f"{ar}/prior-work-corpora/difuzzrtl-vexii-48/initial-corpus.jsonl" if ar else "",
            "scenario": "vexii-multi-10",
            "default_seed": 0,
            "budget": 10000,
            "workers": 32,
            "program_timeout": 600,
            "collect_rtl_cov": True,
            "runner_subdir": "vexiiriscv",
        },
        "drvfuzz_corpus_vexii_cov": {
            "issue": "DRVFuzz 48-seed Initial-Corpus Control (VexiiRiscv RTL Cov)",
            "ir": ir,
            "config": f"{ar}/sim-cov/vexiiriscv_cov.toml" if ar else str(REPO_ROOT / "configs/riscv64_vexiiriscv.toml"),
            "platform_dir": pd or None,
            "path_caches": [
                f"{vexii_dag}/{cl}"
                for cl in ["zBTYPE", "zDIV", "zECALL", "zFENCEI", "zITYPE", "zJALR", "zLOAD", "zMUL", "zRTYPE", "zSTORE"]
            ] if vexii_dag else [],
            "cache_encoding": "bin",
            "clauses": [
                "zBTYPE", "zDIV", "zECALL", "zFENCEI",
                "zITYPE", "zJALR", "zLOAD", "zMUL", "zRTYPE", "zSTORE",
            ],
            "source_corpus": f"{ar}/prior-work-corpora/drvfuzz-vexii-48/initial-corpus.jsonl" if ar else "",
            "scenario": "vexii-multi-10",
            "default_seed": 0,
            "budget": 10000,
            "workers": 32,
            "program_timeout": 600,
            "collect_rtl_cov": True,
            "runner_subdir": "vexiiriscv",
        },
        "drvfuzz_vexii_cov": {
            "issue": "DRVFuzz (USENIX'26 SDModel) Algorithm Baseline (VexiiRiscv RTL Cov)",
            "ir": ir,
            "config": f"{ar}/sim-cov/vexiiriscv_cov.toml" if ar else str(REPO_ROOT / "configs/riscv64_vexiiriscv.toml"),
            "platform_dir": pd or None,
            "path_caches": [
                f"{vexii_dag}/{cl}"
                for cl in ["zBTYPE", "zDIV", "zECALL", "zFENCEI", "zITYPE", "zJALR", "zLOAD", "zMUL", "zRTYPE", "zSTORE"]
            ] if vexii_dag else [],
            "cache_encoding": "bin",
            "clauses": [
                "zBTYPE", "zDIV", "zECALL", "zFENCEI",
                "zITYPE", "zJALR", "zLOAD", "zMUL", "zRTYPE", "zSTORE",
            ],
            "source_corpus": f"{ar}/prior-work-corpora/drvfuzz-vexii-48/initial-corpus.jsonl" if ar else "",
            "scenario": "vexii-multi-10",
            "default_seed": 0,
            "budget": 10000,
            "workers": 32,
            "program_timeout": 600,
            "collect_rtl_cov": True,
            "runner_subdir": "vexiiriscv",
            "default_extra_args": ["--fuzz-drvfuzz-mode", "hybrid"],
        },
        "ara_multi_494": {
            "issue": "Ara 8-clause Vector Pool (#494 vstart!=0)",
            "ir": ir,
            "config": str(REPO_ROOT / "configs/riscv64_ara_v128.toml"),
            "platform_dir": f"{pd}/ara" if pd else None,
            "path_caches": [
                f"{ara_caches}/{cl}"
                for cl in ["VFUNARY1", "VSETIVLI", "VSETVLI", "VSETVL", "VFMVFS", "VFMVSF", "VCPOP_M", "VFIRST_M"]
            ] if ara_caches else [],
            "cache_encoding": "bin",
            "clauses": [
                "VFUNARY1", "VSETIVLI", "VSETVLI", "VSETVL",
                "VFMVFS", "VFMVSF", "VCPOP_M", "VFIRST_M",
            ],
            "source_corpus": f"{ar}/ara-multi8-corpus/initial-corpus.jsonl" if ar else "",
            "scenario": "ara-multi-8",
            "default_seed": 0,
            "budget": 300,
            "workers": 24,
            "program_timeout": 600,
        },
        "vexii_235": {
            "issue": "VexiiRiscv#235 (LsuPlugin 40-bit mtval)",
            "ir": ir,
            "config": f"{ar}/sim-cov/vexiiriscv_cov.toml" if ar else str(REPO_ROOT / "configs/riscv64_vexiiriscv.toml"),
            "platform_dir": pd or None,
            "path_caches": [f"{vexii_dag}/zSTORE"] if vexii_dag else [],
            "cache_encoding": None,
            "clauses": ["zSTORE"],
            "source_corpus": f"{ar}/vexriscv/repro_vexiiriscv_232_store/initial-corpus.jsonl" if ar else "",
            "scenario": "ablation-vexii_235",
            "default_seed": 42,
            "budget": 120,
            "workers": 32,
            "program_timeout": 300,
            "collect_rtl_cov": True,
            "runner_subdir": "vexiiriscv",
        },
    }


BENCHMARKS: Dict[str, dict] = _build_benchmarks(
    pathlib.Path(os.environ["ISLA_ASSETS_ROOT"]) if os.environ.get("ISLA_ASSETS_ROOT") else None,
    pathlib.Path(os.environ["ISLA_PLATFORMS_DIR"]) if os.environ.get("ISLA_PLATFORMS_DIR") else None,
    pathlib.Path(os.environ["ISLA_FROZEN_IR"]) if os.environ.get("ISLA_FROZEN_IR") else None,
)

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
    "drvfuzz_hybrid": ["--fuzz-drvfuzz-mode", "hybrid", "--fuzz-feedback", "all"],
    "drvfuzz_only": ["--fuzz-drvfuzz-mode", "only", "--fuzz-feedback", "all"],
}


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def git_head_commit() -> Optional[str]:
    try:
        out = subprocess.check_output(
            ["git", "-C", str(REPO_ROOT), "rev-parse", "HEAD"],
            stderr=subprocess.DEVNULL,
            text=True,
        )
        return out.strip()
    except Exception:
        return None


def load_assets_manifest(
    manifest_path: Optional[pathlib.Path],
    benchmarks: Dict[str, dict],
) -> None:
    if manifest_path is None:
        return
    data = json.loads(manifest_path.read_text())
    for name, overrides in data.items():
        if name in benchmarks:
            benchmarks[name].update(overrides)
        else:
            benchmarks[name] = overrides


def sha256_path(path: pathlib.Path) -> Optional[str]:
    if path.is_file():
        return sha256_file(path)
    if path.is_dir():
        h = hashlib.sha256()
        for child in sorted(p for p in path.rglob("*") if p.is_file()):
            rel = child.relative_to(path).as_posix()
            h.update(rel.encode("utf-8"))
            h.update(b"\0")
            h.update(sha256_file(child).encode("ascii"))
            h.update(b"\n")
        return h.hexdigest()
    return None


U64_MAX = (1 << 64) - 1
PROGRAM_TIMEOUT_MAX_SECS = U64_MAX // 1000


def is_valid_u64(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and 0 <= value <= U64_MAX


def is_valid_positive_u64(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and 1 <= value <= U64_MAX


def is_valid_u64_seed(value: object) -> bool:
    return is_valid_u64(value)


def is_valid_program_timeout(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and 1 <= value <= PROGRAM_TIMEOUT_MAX_SECS


def build_variant_args(bench_cfg: dict, variant_name: str) -> List[str]:
    variant_args = list(VARIANTS[variant_name])
    extra = list(bench_cfg.get("default_extra_args", []))
    if not extra:
        return variant_args
    # 若 variant 已启用互斥单一策略（generic_mut 或任意 only 模式），不得强行叠加 benchmark 默认 hybrid 参数。
    has_exclusive = "--fuzz-generic-mut" in variant_args
    for flag in ("--fuzz-drvfuzz-mode", "--fuzz-divefuzz-mode", "--fuzz-simfuzz-mode"):
        if flag in variant_args:
            idx = variant_args.index(flag)
            if idx + 1 < len(variant_args) and variant_args[idx + 1].lower() == "only":
                has_exclusive = True
    if has_exclusive or "--fuzz-drvfuzz-mode" in variant_args:
        return variant_args
    return extra + variant_args


def validate_cli_strategy_args(cli_args: List[str]) -> List[str]:
    errors: List[str] = []
    generic_mut = "--fuzz-generic-mut" in cli_args
    if "--fuzz-mab" in cli_args:
        errors.append("无效参数 --fuzz-mab，请使用 --fuzz-mab-mode <off|ucb1|eps-greedy>")

    def _mode_value(flag: str) -> Optional[str]:
        val: Optional[str] = None
        for idx, tok in enumerate(cli_args):
            if tok == flag:
                if idx + 1 >= len(cli_args):
                    errors.append(f"{flag} 缺少参数值")
                else:
                    val = cli_args[idx + 1].strip().lower()
            elif tok.startswith(flag + "="):
                val = tok.split("=", 1)[1].strip().lower()
        return val

    drvfuzz_mode = _mode_value("--fuzz-drvfuzz-mode")
    divefuzz_mode = _mode_value("--fuzz-divefuzz-mode")
    simfuzz_mode = _mode_value("--fuzz-simfuzz-mode")
    mab_mode = _mode_value("--fuzz-mab-mode")
    shadow_mode = _mode_value("--fuzz-shadow-mode")
    path_jump_mode = _mode_value("--fuzz-path-jump-mode")

    valid_modes = {
        "--fuzz-drvfuzz-mode": (drvfuzz_mode, {"off", "only", "hybrid"}),
        "--fuzz-divefuzz-mode": (divefuzz_mode, {"off", "only", "hybrid"}),
        "--fuzz-simfuzz-mode": (simfuzz_mode, {"off", "only", "hybrid"}),
        "--fuzz-mab-mode": (mab_mode, {"off", "ucb1", "eps-greedy", "eps_greedy"}),
        "--fuzz-shadow-mode": (shadow_mode, {"native", "random"}),
        "--fuzz-path-jump-mode": (path_jump_mode, {"off", "near75_far25", "near75_far25_guided", "guided"}),
    }
    for flag, (val, allowed) in valid_modes.items():
        if val is not None and val not in allowed:
            errors.append(f"{flag} 模式非法: {val!r}，允许值为 {sorted(allowed)}")

    mab_enabled = mab_mode in ("ucb1", "eps-greedy", "eps_greedy")
    path_jump_enabled = path_jump_mode in ("near75_far25", "near75_far25_guided", "guided")

    exclusive: List[str] = []
    if generic_mut:
        exclusive.append("--fuzz-generic-mut")
    if drvfuzz_mode == "only":
        exclusive.append("--fuzz-drvfuzz-mode only")
    if divefuzz_mode == "only":
        exclusive.append("--fuzz-divefuzz-mode only")
    if simfuzz_mode == "only":
        exclusive.append("--fuzz-simfuzz-mode only")

    if len(exclusive) > 1:
        errors.append(f"互斥的单一策略模式不得同时启用: {' / '.join(exclusive)}")
    if exclusive:
        only_mode = exclusive[0]
        if drvfuzz_mode == "hybrid":
            errors.append(f"{only_mode} 不得与 --fuzz-drvfuzz-mode hybrid 同时启用")
        if divefuzz_mode == "hybrid":
            errors.append(f"{only_mode} 不得与 --fuzz-divefuzz-mode hybrid 同时启用")
        if simfuzz_mode == "hybrid":
            errors.append(f"{only_mode} 不得与 --fuzz-simfuzz-mode hybrid 同时启用")
    if mab_enabled and exclusive:
        errors.append(f"--fuzz-mab-mode {mab_mode} 不得与 {exclusive[0]} 同时启用")
    if path_jump_enabled and exclusive:
        errors.append(f"--fuzz-path-jump-mode {path_jump_mode} 不得与 {exclusive[0]} 同时启用")
    return errors


def validate_inputs(
    isarch_bin: pathlib.Path,
    benchmarks: Dict[str, dict],
    selected_benches: List[str],
    selected_variants: List[str],
    out_root: pathlib.Path,
    seeds_arg: str,
    overwrite: bool,
    freeze_only: bool,
    budget_override: Optional[int] = None,
    time_limit: Optional[int] = None,
    workers_override: Optional[int] = None,
    stop_on_bugs: int = 1,
    cov_checkpoints: Optional[List[int]] = None,
) -> dict:
    errors: List[str] = []
    if not selected_benches:
        errors.append("benchmarks 列表不能为空")
    elif len(set(selected_benches)) != len(selected_benches):
        errors.append(f"benchmarks 列表含重复项: {selected_benches}")
    if not freeze_only and not selected_variants:
        errors.append("variants 列表不能为空")
    elif not freeze_only and len(set(selected_variants)) != len(selected_variants):
        errors.append(f"variants 列表含重复项: {selected_variants}")
    if budget_override is not None and not is_valid_positive_u64(budget_override):
        errors.append(f"--budget 必须为 u64 正整数 [1, {U64_MAX}]: {budget_override}")
    if time_limit is not None and not is_valid_u64(time_limit):
        errors.append(f"--time-limit 必须为 u64 非负整数 [0, {U64_MAX}]: {time_limit}")
    if workers_override is not None and not is_valid_positive_u64(workers_override):
        errors.append(f"--workers 必须为 u64 正整数 [1, {U64_MAX}]: {workers_override}")
    if not is_valid_u64(stop_on_bugs):
        errors.append(f"--stop-on-bugs 必须为 u64 非负整数 [0, {U64_MAX}]: {stop_on_bugs}")
    if cov_checkpoints is not None and any(not is_valid_positive_u64(cp) for cp in cov_checkpoints):
        errors.append(f"--cov-checkpoints 必须全为 u64 正整数 [1, {U64_MAX}]: {cov_checkpoints}")
    parsed_seeds: Optional[List[int]] = None
    if seeds_arg:
        try:
            parsed_seeds = [int(s) for s in seeds_arg.split(",") if s.strip()]
            if not parsed_seeds:
                errors.append("--seeds 不能为空")
            else:
                if any(not is_valid_u64_seed(s) for s in parsed_seeds):
                    errors.append(f"--seeds 超出 u64 范围 [0, {U64_MAX}]: {parsed_seeds}")
                if len(set(parsed_seeds)) != len(parsed_seeds):
                    errors.append(f"--seeds 含重复值: {parsed_seeds}")
        except ValueError:
            errors.append(f"--seeds 含非法整数: {seeds_arg}")
    for b in selected_benches:
        if b not in benchmarks:
            errors.append(f"未知 benchmark: {b}")
    for v in selected_variants:
        if v not in VARIANTS:
            errors.append(f"未知 variant: {v}")
    if not freeze_only:
        if not isarch_bin.is_file():
            errors.append(f"缺少 isarch 可执行文件: {isarch_bin}")
        elif not os.access(isarch_bin, os.X_OK):
            errors.append(f"isarch 文件缺少可执行权限: {isarch_bin}")

    provenance = {
        "repo_root": str(REPO_ROOT),
        "git_commit": git_head_commit(),
        "isarch_bin": str(isarch_bin),
        "isarch_sha256": sha256_file(isarch_bin) if isarch_bin.is_file() else None,
        "benchmarks": {},
    }

    for b in selected_benches:
        if b not in benchmarks:
            continue
        cfg = benchmarks[b]
        src = pathlib.Path(cfg.get("source_corpus") or "")
        if not cfg.get("source_corpus") or not src.is_file():
            errors.append(f"[{b}] 缺少 source_corpus: {src}")
        if freeze_only:
            provenance["benchmarks"][b] = {
                "source_corpus": str(src),
                "source_corpus_sha256": sha256_file(src) if src.is_file() else None,
            }
            continue
        ir_path = pathlib.Path(cfg.get("ir") or "")
        cfg_path = pathlib.Path(cfg.get("config") or "")
        if not cfg.get("ir") or not ir_path.is_file():
            errors.append(f"[{b}] 缺少 IR 文件: {ir_path}")
        if not cfg.get("config") or not cfg_path.is_file():
            errors.append(f"[{b}] 缺少配置文件: {cfg_path}")
        if cfg.get("platform_dir") and not pathlib.Path(cfg["platform_dir"]).is_dir():
            errors.append(f"[{b}] 缺少 platform_dir: {cfg['platform_dir']}")
        if not cfg.get("clauses"):
            errors.append(f"[{b}] clauses 不能为空")
        eff_budget = budget_override if budget_override is not None else cfg.get("budget")
        eff_workers = workers_override if workers_override is not None else cfg.get("workers")
        prog_timeout = cfg.get("program_timeout")
        if not is_valid_positive_u64(eff_budget):
            errors.append(f"[{b}] budget 必须为 u64 正整数 [1, {U64_MAX}]: {eff_budget}")
        if not is_valid_positive_u64(eff_workers):
            errors.append(f"[{b}] workers 必须为 u64 正整数 [1, {U64_MAX}]: {eff_workers}")
        if not is_valid_program_timeout(prog_timeout):
            errors.append(f"[{b}] program_timeout 必须为整数秒 [1, {PROGRAM_TIMEOUT_MAX_SECS}]: {prog_timeout}")
        if cfg.get("collect_rtl_cov") and cov_checkpoints is not None and not cov_checkpoints:
            errors.append(f"[{b}] 启用 RTL 覆盖采集时 cov_checkpoints 不能为空")
        path_cache_digests: Dict[str, Optional[str]] = {}
        for pc in cfg.get("path_caches", []):
            pc_path = pathlib.Path(pc)
            if not pc_path.exists():
                errors.append(f"[{b}] 缺少路径缓存: {pc}")
            else:
                path_cache_digests[str(pc_path)] = sha256_path(pc_path)
        if not cfg.get("path_caches"):
            errors.append(f"[{b}] path_caches 为空，请提供 --assets-root 或 --assets-manifest")
        seeds = parsed_seeds if parsed_seeds is not None else [cfg.get("default_seed")]
        if not seeds or any(not is_valid_u64_seed(s) for s in seeds):
            errors.append(f"[{b}] 缺少有效 u64 seed: {seeds}")
        elif len(set(seeds)) != len(seeds):
            errors.append(f"[{b}] seed 列表含重复值: {seeds}")
        for v in selected_variants:
            if v not in VARIANTS:
                continue
            merged_variant_args = build_variant_args(cfg, v)
            for cli_err in validate_cli_strategy_args(merged_variant_args):
                errors.append(f"[{b}/{v}] {cli_err}")
            if not overwrite and all(is_valid_u64_seed(s) for s in seeds):
                for seed in seeds:
                    run_dir = out_root / "runs" / b / v / f"seed-{seed}"
                    if run_dir.exists():
                        errors.append(f"目标目录已存在（拒绝覆盖，需显式 --overwrite）: {run_dir}")
        provenance["benchmarks"][b] = {
            "ir": str(ir_path),
            "ir_sha256": sha256_file(ir_path) if ir_path.is_file() else None,
            "config": str(cfg_path),
            "config_sha256": sha256_file(cfg_path) if cfg_path.is_file() else None,
            "source_corpus": str(src),
            "source_corpus_sha256": sha256_file(src) if src.is_file() else None,
            "path_caches": list(cfg.get("path_caches", [])),
            "path_cache_digests": path_cache_digests,
        }

    if errors:
        raise ValueError("参数或输入资产校验失败:\n  - " + "\n  - ".join(errors))
    return provenance


def freeze_corpora(
    out_root: pathlib.Path,
    selected: List[str],
    benchmarks: Optional[Dict[str, dict]] = None,
    overwrite: bool = False,
) -> Dict[str, pathlib.Path]:
    bm = benchmarks if benchmarks is not None else BENCHMARKS
    frozen_dir = out_root / "frozen-corpora"
    frozen_dir.mkdir(parents=True, exist_ok=True)
    result = {}
    for name in selected:
        src = pathlib.Path(bm[name]["source_corpus"])
        if not src.exists():
            raise FileNotFoundError(f"Missing source corpus for {name}: {src}")
        dst_dir = frozen_dir / name
        dst_dir.mkdir(parents=True, exist_ok=True)
        dst = dst_dir / "initial-corpus.jsonl"
        src_sha = sha256_file(src)
        if dst.exists():
            dst_sha = sha256_file(dst)
            if dst_sha != src_sha:
                if overwrite:
                    shutil.copy2(src, dst)
                else:
                    raise ValueError(
                        f"[{name}] 已存在的冻结 corpus 摘要 ({dst_sha}) 与当前源 ({src_sha}) 不一致，拒绝静默复用（需 --overwrite）: {dst}"
                    )
        else:
            shutil.copy2(src, dst)
        result[name] = dst
    return result


def match_target_bug(bench_name: str, r: dict, run_sample_dir: pathlib.Path) -> bool:
    bucket = r.get("bucket")
    if bucket not in ("dut!=ref", "dut!=expected"):
        return False
    if bench_name == "xs_7215":
        # 必须 DUT 结局为 assertion_crash 且具备独立有效参考观测，
        # 优先匹配结构化断言原因并使用明确目标断言格式，拒绝调试日志或非断言态误报。
        dut_o = (r.get("dut") or {}).get("outcome") or {}
        ref_o = (r.get("reference") or {}).get("outcome") or {}
        if not isinstance(dut_o, dict) or dut_o.get("kind") != "assertion_crash":
            return False
        if not _valid_side_observation(r.get("reference"), allow_dut_fault=False):
            return False
        if ref_o.get("kind") not in ("retired", "sync_trap", "interrupt"):
            return False
        dut_obj = r.get("dut") or {}
        dut_ev = dut_obj.get("evidence") or {}
        reason_text = str(dut_o.get("reason") or "").strip()
        ev_assertion = str(dut_obj.get("assertion_line") or dut_ev.get("assertion_line") or "").strip()

        def _is_assertion_line(line: str) -> bool:
            return bool(
                re.search(
                    r"(?:^|\s)(?:%Error(?:-[A-Z][A-Z0-9_]*)?:[^\r\n]*Assertion failed|Assertion failed(?::| in ))",
                    line,
                )
            )

        def _line_matches_7215(line: str) -> bool:
            if not _is_assertion_line(line):
                return False
            if "MemRegCache" in line and "read a invalid entry" in line:
                return True
            if "Invalid read" in line and ("RegCache" in line or "MemBlock" in line):
                return True
            return False

        structured = [
            line.strip()
            for raw in (reason_text, ev_assertion)
            for line in raw.splitlines()
            if line.strip() and line.strip().lower() != "assertion"
        ]
        if structured:
            return any(_line_matches_7215(c) for c in structured)
        log_path = run_sample_dir / "difftest.log"
        log_text = log_path.read_text(errors="ignore") if log_path.exists() else ""
        return any(_line_matches_7215(line) for line in log_text.splitlines())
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


def classify_verilator_cov_point(key: str) -> Optional[str]:
    """正向分类 Verilator 覆盖点类型：仅返回 'line' / 'toggle'，排除 branch/user 等其他通道。"""
    if "v_toggle/" in key or "\x01t\x02toggle" in key:
        return "toggle"
    if "v_line/" in key or "\x01t\x02line" in key:
        return "line"
    return None


def parse_verilator_cov_file(path: pathlib.Path) -> Tuple[bool, set, set]:
    """Parse Verilator coverage.dat into (valid, hit_line_points, hit_toggle_points).
    区分合法零覆盖文件与空文件/损坏文件：空文件或含不可解析行均返回 valid=False。
    """
    lines_hit = set()
    toggles_hit = set()
    try:
        text = path.read_text(errors="strict")
    except Exception:
        return False, lines_hit, toggles_hit
    non_empty = [row for row in text.splitlines() if row.strip()]
    if not non_empty:
        return False, lines_hit, toggles_hit
    saw_header = False
    saw_entry = False
    for row in non_empty:
        if row.startswith("#"):
            if "SystemC::Coverage" in row:
                saw_header = True
            continue
        m = _COV_LINE_RE.match(row)
        if not m:
            return False, set(), set()
        saw_entry = True
        cnt = int(m.group(2))
        if cnt <= 0:
            continue
        key = m.group(1)
        kind = classify_verilator_cov_point(key)
        if kind == "toggle":
            toggles_hit.add(key)
        elif kind == "line":
            lines_hit.add(key)
    if not (saw_header or saw_entry):
        return False, set(), set()
    return True, lines_hit, toggles_hit


def parse_rtl_coverage_curve(
    run_dir: pathlib.Path,
    runner_subdir: str,
    ordered_samples: List[Tuple[int, float]],
    checkpoints: List[int],
    cleanup_cov: bool = False,
) -> dict:
    """Compute cumulative Verilator RTL line/toggle coverage over wall-clock checkpoints."""
    cum_lines = set()
    cum_toggles = set()
    curve_time: Dict[str, dict] = {}
    cp_idx = 0
    files_found = 0
    files_corrupt = 0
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
            ok, lh, th = parse_verilator_cov_file(cov_path)
            if ok:
                files_found += 1
                cum_lines.update(lh)
                cum_toggles.update(th)
            else:
                files_corrupt += 1
            if cleanup_cov:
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
        "cov_files_corrupt": files_corrupt,
        "final_line": len(cum_lines),
        "final_toggle": len(cum_toggles),
        "final_total": len(cum_lines) + len(cum_toggles),
        "by_seconds": curve_time,
    }


def _valid_side_observation(side: object, allow_dut_fault: bool = True) -> bool:
    if not isinstance(side, dict):
        return False
    outcome = side.get("outcome")
    if not isinstance(outcome, dict):
        return False
    kind = outcome.get("kind")
    if kind == "retired":
        return True
    if kind in ("sync_trap", "interrupt"):
        return is_valid_u64(outcome.get("cause"))
    if allow_dut_fault and kind == "hang":
        return True
    if allow_dut_fault and kind == "assertion_crash":
        reason = outcome.get("reason")
        return isinstance(reason, str) and bool(reason.strip())
    return False


def parse_run_result(
    bench_name: str,
    run_dir: pathlib.Path,
    wall_seconds: float,
    cov_checkpoints: Optional[List[int]] = None,
    time_limit: Optional[int] = None,
    benchmarks: Optional[Dict[str, dict]] = None,
    cleanup_cov: bool = False,
) -> dict:
    bm = benchmarks if benchmarks is not None else BENCHMARKS
    b = bm[bench_name]
    runner_subdir = b.get("runner_subdir", "vexiiriscv")
    results_jsonl = run_dir / "difftest-results.jsonl"
    rows: List[Tuple[int, dict, pathlib.Path]] = []
    corrupt_rows = 0
    invalid_rows = 0
    if results_jsonl.is_file():
        for line in results_jsonl.read_text(errors="ignore").splitlines():
            if not line.strip():
                continue
            try:
                r = json.loads(line)
            except Exception:
                corrupt_rows += 1
                continue
            if not isinstance(r, dict):
                corrupt_rows += 1
                continue
            sid_raw = r.get("sample_id")
            if not is_valid_u64(sid_raw):
                invalid_rows += 1
                continue
            sample_dir = run_dir / "difftest" / f"input-{sid_raw:06d}"
            rows.append((sid_raw, r, sample_dir))
    else:
        for fpath in sorted(glob.glob(str(run_dir / "difftest/input-*/result.json"))):
            p = pathlib.Path(fpath)
            try:
                r = json.loads(p.read_text())
            except Exception:
                corrupt_rows += 1
                continue
            if not isinstance(r, dict):
                corrupt_rows += 1
                continue
            sid_raw = r.get("sample_id")
            if not is_valid_u64(sid_raw):
                invalid_rows += 1
                continue
            rows.append((sid_raw, r, p.parent))

    first_valid_mtb: Optional[int] = None
    first_total_mtb: Optional[int] = None
    first_ttb: Optional[float] = None
    valid_evals = 0
    total_evals = 0
    duplicate_rows = 0
    seen_sample_ids = set()
    target_hits = 0
    any_bugs = 0
    unique_rtl_bug_sigs = set()
    infra = 0
    unreplayable = 0
    agree = 0
    ordered_samples: List[Tuple[int, float]] = []

    for sid, r, sample_dir in rows:
        if sid in seen_sample_ids:
            duplicate_rows += 1
            continue
        seen_sample_ids.add(sid)
        elapsed = r.get("campaign_elapsed_seconds")
        elapsed_valid = (
            elapsed is not None
            and not isinstance(elapsed, bool)
            and isinstance(elapsed, (int, float))
            and math.isfinite(float(elapsed))
            and float(elapsed) >= 0.0
        )
        if time_limit is not None and time_limit > 0 and elapsed_valid and float(elapsed) > float(time_limit):
            if cleanup_cov and b.get("collect_rtl_cov"):
                cov_path = sample_dir / runner_subdir / "coverage.dat"
                if cov_path.is_file():
                    try:
                        cov_path.unlink()
                    except OSError:
                        pass
            continue
        total_evals += 1
        bucket = r.get("bucket")
        status_obj = r.get("status")
        status_kind = status_obj.get("kind") if isinstance(status_obj, dict) else None
        if status_kind == "infra_error":
            infra += 1
            continue
        if status_kind in ("unreplayable", "cancelled"):
            unreplayable += 1
            continue
        if (
            status_kind != "completed"
            or bucket not in ("agree", "dut!=ref", "dut!=expected")
            or not elapsed_valid
            or not _valid_side_observation(r.get("dut"), allow_dut_fault=True)
            or not _valid_side_observation(r.get("reference"), allow_dut_fault=False)
        ):
            invalid_rows += 1
            continue
        # 仅将有效评估纳入 RTL 覆盖率时间序列。
        ordered_samples.append((sid, float(elapsed)))
        if bucket in ("dut!=ref", "dut!=expected") and match_target_bug(bench_name, r, sample_dir):
            valid_evals += 1
            any_bugs += 1
            target_hits += 1
            unique_rtl_bug_sigs.add(rtl_root_cause_signature(r, sample_dir))
            if first_valid_mtb is None:
                first_valid_mtb = valid_evals
                first_total_mtb = total_evals
                first_ttb = round(float(elapsed), 3)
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
    stop_file_corrupt = False
    if campaign_stop.is_file():
        try:
            cs = json.loads(campaign_stop.read_text())
            if not isinstance(cs, dict):
                stop_file_corrupt = True
            else:
                raw_sec = cs.get("campaign_seconds")
                raw_reason = cs.get("stop_reason")
                sec_ok = (
                    isinstance(raw_sec, (int, float))
                    and not isinstance(raw_sec, bool)
                    and math.isfinite(float(raw_sec))
                    and float(raw_sec) >= 0.0
                )
                reason_ok = isinstance(raw_reason, str) and bool(raw_reason.strip())
                if not sec_ok or not reason_ok:
                    stop_file_corrupt = True
                else:
                    campaign_seconds = round(float(raw_sec), 3)
                    stop_reason = raw_reason
        except Exception:
            stop_file_corrupt = True

    rtl_cov = None
    coverage_evidence_valid = True
    if b.get("collect_rtl_cov"):
        cps = cov_checkpoints or [30, 60, 120, 180, 240, 300]
        rtl_cov = parse_rtl_coverage_curve(
            run_dir, runner_subdir, ordered_samples, cps, cleanup_cov=cleanup_cov
        )
        coverage_evidence_valid = (
            valid_evals > 0
            and rtl_cov["cov_files_corrupt"] == 0
            and rtl_cov["cov_files"] >= valid_evals
        )

    invalid_reason = None
    if corrupt_rows > 0:
        invalid_reason = "corrupt-results"
    elif duplicate_rows > 0:
        invalid_reason = "duplicate-sample-id"
    elif invalid_rows > 0:
        invalid_reason = "invalid-record"
    elif stop_file_corrupt:
        invalid_reason = "corrupt-campaign-stop"
    elif total_evals == 0:
        invalid_reason = "no-valid-results"
    elif valid_evals == 0:
        invalid_reason = "no-valid-evals"
    elif not coverage_evidence_valid:
        invalid_reason = "missing-or-corrupt-coverage-evidence"

    out = {
        "total_evals": total_evals,
        "valid_evals": valid_evals,
        "corrupt_rows": corrupt_rows,
        "duplicate_rows": duplicate_rows,
        "invalid_rows": invalid_rows,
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
        "has_results": total_evals > 0 and corrupt_rows == 0 and duplicate_rows == 0 and invalid_rows == 0,
        "coverage_evidence_valid": coverage_evidence_valid,
        "invalid_reason": invalid_reason,
    }

    if rtl_cov is not None:
        out["rtl_cov"] = rtl_cov
    return out


def is_valid_run(r: dict) -> bool:
    return (
        r.get("exit_code", 0) == 0
        and bool(r.get("has_results", False))
        and int(r.get("valid_evals", 0)) > 0
        and int(r.get("corrupt_rows", 0)) == 0
        and int(r.get("duplicate_rows", 0)) == 0
        and int(r.get("invalid_rows", 0)) == 0
        and bool(r.get("coverage_evidence_valid", True))
        and r.get("invalid_reason") is None
    )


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
    isarch_bin: Optional[pathlib.Path] = None,
    benchmarks: Optional[Dict[str, dict]] = None,
    overwrite: bool = False,
    cleanup_cov: bool = False,
) -> dict:
    bm = benchmarks if benchmarks is not None else BENCHMARKS
    if bench_name not in bm:
        raise KeyError(f"未知 benchmark: {bench_name}")
    if variant_name not in VARIANTS:
        raise KeyError(f"未知 variant: {variant_name}")

    b = bm[bench_name]
    exe = isarch_bin if isarch_bin is not None else _default_isarch()
    budget = budget_override if budget_override is not None else b.get("budget")
    workers = workers_override if workers_override is not None else b.get("workers")
    # 显式覆盖删除旧目录前，先完成所有参数、资产与最终合并 CLI 策略组合校验。
    if not exe.is_file():
        raise FileNotFoundError(f"缺少 isarch 可执行文件: {exe}")
    if not os.access(exe, os.X_OK):
        raise PermissionError(f"isarch 文件缺少可执行权限: {exe}")
    if not is_valid_u64_seed(seed):
        raise ValueError(f"[{bench_name}] seed 超出 u64 范围 [0, {U64_MAX}]: {seed}")
    if not frozen_corpus.is_file():
        raise FileNotFoundError(f"缺少冻结 corpus 文件: {frozen_corpus}")
    if not b.get("ir") or not pathlib.Path(b["ir"]).is_file():
        raise FileNotFoundError(f"[{bench_name}] 缺少 IR 文件: {b.get('ir')}")
    if not b.get("config") or not pathlib.Path(b["config"]).is_file():
        raise FileNotFoundError(f"[{bench_name}] 缺少配置文件: {b.get('config')}")
    if not b.get("clauses"):
        raise ValueError(f"[{bench_name}] clauses 不能为空")
    if not is_valid_positive_u64(budget):
        raise ValueError(f"[{bench_name}] budget 必须为 u64 正整数 [1, {U64_MAX}]: {budget}")
    if not is_valid_positive_u64(workers):
        raise ValueError(f"[{bench_name}] workers 必须为 u64 正整数 [1, {U64_MAX}]: {workers}")
    if time_limit is not None and not is_valid_u64(time_limit):
        raise ValueError(f"[{bench_name}] time_limit 必须为 u64 非负整数 [0, {U64_MAX}]: {time_limit}")
    if not is_valid_u64(stop_on_bugs):
        raise ValueError(f"[{bench_name}] stop_on_bugs 必须为 u64 非负整数 [0, {U64_MAX}]: {stop_on_bugs}")
    if not is_valid_program_timeout(b.get("program_timeout")):
        raise ValueError(
            f"[{bench_name}] program_timeout 必须为整数秒 [1, {PROGRAM_TIMEOUT_MAX_SECS}]: {b.get('program_timeout')}"
        )
    if cov_checkpoints is not None and any(not is_valid_positive_u64(cp) for cp in cov_checkpoints):
        raise ValueError(f"[{bench_name}] cov_checkpoints 必须全为 u64 正整数 [1, {U64_MAX}]: {cov_checkpoints}")
    for pc in b.get("path_caches", []):
        if not pathlib.Path(pc).exists():
            raise FileNotFoundError(f"[{bench_name}] 缺少路径缓存: {pc}")

    run_dir = out_root / "runs" / bench_name / variant_name / f"seed-{seed}"
    cmd = [
        str(exe),
        "-T",
        "32",
        "-A",
        b["ir"],
        "-C",
        b["config"],
    ]
    if b.get("platform_dir"):
        cmd += ["--platform-dir", b["platform_dir"]]
    if b.get("cache_encoding"):
        cmd += ["--path-cache-encoding", b["cache_encoding"]]
    for pc in b.get("path_caches", []):
        cmd += ["--path-cache-read", pc]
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
    variant_args = build_variant_args(b, variant_name)
    cli_errors = validate_cli_strategy_args(variant_args)
    if cli_errors:
        raise ValueError(f"[{bench_name}/{variant_name}] CLI 策略组合冲突: " + "; ".join(cli_errors))
    cmd += variant_args
    cmd += ["fuzz"]
    for cl in b["clauses"]:
        cmd += ["--clause", cl]

    if run_dir.exists():
        if not overwrite:
            raise FileExistsError(f"目标运行目录已存在（拒绝覆盖，需传 --overwrite）: {run_dir}")
        shutil.rmtree(run_dir)
    run_dir.parent.mkdir(parents=True, exist_ok=True)

    env = os.environ.copy()
    if b.get("collect_rtl_cov"):
        env["ISLA_ALWAYS_DUMP_COV"] = "1"
        env["ISLA_COV_FEEDBACK_LINE_ONLY"] = "1"
    t0 = time.monotonic()
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
    elapsed = time.monotonic() - t0
    (run_dir.parent / f"seed-{seed}.log").write_text(proc.stdout[-25000:])
    res = parse_run_result(
        bench_name,
        run_dir,
        elapsed,
        cov_checkpoints,
        time_limit=time_limit,
        benchmarks=bm,
        cleanup_cov=cleanup_cov,
    )
    res["exit_code"] = proc.returncode
    res["run_valid"] = is_valid_run(res)
    res["seed"] = seed
    res["budget"] = budget
    res["time_limit"] = time_limit
    res["cmd"] = cmd
    return res


def format_tables(
    results: dict,
    benches: List[str],
    variants: List[str],
    benchmarks: Optional[Dict[str, dict]] = None,
) -> Tuple[str, str]:
    bm = benchmarks if benchmarks is not None else BENCHMARKS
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
    failed_notes: List[str] = []

    for b in benches:
        md_row = [bm[b]["issue"]]
        tex_row = [bm[b]["issue"].replace("#", r"\#").replace("_", r"\_")]
        is_cov = bool(bm[b].get("collect_rtl_cov"))

        if is_cov:
            full_valid = [r for r in results[b].get("full", []) if is_valid_run(r)]
            full_vals = [float((r.get("rtl_cov") or {}).get("final_total", 0)) for r in full_valid]
            for v in variants:
                all_runs = results[b].get(v, [])
                runs = [r for r in all_runs if is_valid_run(r)]
                failed = len(all_runs) - len(runs)
                if failed:
                    failed_notes.append(f"- `{b}` / `{v}`: {failed}/{len(all_runs)} runs failed")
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
                    fail_suffix = f" [failed={failed}]" if failed else ""
                    cell = f"{med_tot} (L:{med_l}/T:{med_t}, n={med_e}){stat_str}{fail_suffix}"
                elif failed:
                    cell = f"FAILED ({failed}/{len(all_runs)})"
                else:
                    cell = "—"
                md_row.append(cell)
                tex_row.append(cell.replace("#", r"\#"))
        else:
            full_runs = [r for r in results[b].get("full", []) if is_valid_run(r)]
            full_ttb = [
                float(r["first_hit_ttb"]) if (r["hit"] and r["first_hit_ttb"] is not None)
                else float(r.get("time_limit") or r.get("campaign_seconds") or r["wall_seconds"])
                for r in full_runs
            ]
            for v in variants:
                all_runs = results[b].get(v, [])
                runs = [r for r in all_runs if is_valid_run(r)]
                failed = len(all_runs) - len(runs)
                if failed:
                    failed_notes.append(f"- `{b}` / `{v}`: {failed}/{len(all_runs)} runs failed")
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
                fail_suffix = f" [failed={failed}]" if failed else ""
                if n == 0 and failed:
                    cell = f"FAILED ({failed}/{len(all_runs)})"
                elif hits:
                    med_mtb = int(statistics.median(r["first_hit_valid_mtb"] for r in hits))
                    ttbs = [r["first_hit_ttb"] for r in hits if r["first_hit_ttb"] is not None]
                    med_ttb = round(statistics.median(ttbs), 1) if ttbs else round(
                        statistics.median(r["wall_seconds"] for r in hits), 1
                    )
                    cell = f"{len(hits)}/{n} | #{med_mtb} ({med_ttb}s){stat_str}{fail_suffix}"
                else:
                    cell = f"0/{n} (—){stat_str}{fail_suffix}"
                md_row.append(cell)
                tex_row.append(cell.replace("#", r"\#"))
        md.append("| " + " | ".join(md_row) + " |")
        tex.append(" & ".join(tex_row) + r" \\")
    tex += [r"\bottomrule", r"\end{tabular}", r"\end{table}"]
    if failed_notes:
        md.append("")
        md.append("### Failed Runs (Excluded from Statistics)")
        md.extend(failed_notes)
    return "\n".join(md), "\n".join(tex)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--out-dir",
        default=os.environ.get("ISLA_OUT_DIR", ""),
        help="Output directory (defaults to <repo>/ablation-runs/<timestamp>)",
    )
    ap.add_argument("--isarch", default=str(_default_isarch()), help="Path to isarch binary")
    ap.add_argument("--assets-root", default=os.environ.get("ISLA_ASSETS_ROOT", ""), help="Root directory for external IR/cache/corpus assets")
    ap.add_argument("--platforms-dir", default=os.environ.get("ISLA_PLATFORMS_DIR", ""), help="Root directory for hardware platforms")
    ap.add_argument("--frozen-ir", default=os.environ.get("ISLA_FROZEN_IR", ""), help="Override frozen Sail IR path")
    ap.add_argument("--assets-manifest", default="", help="Optional JSON manifest overriding benchmark asset paths")
    ap.add_argument("--benchmarks", default="xs_7258,xs_7215,vexii_multi_cov,ara_multi_494")
    ap.add_argument("--variants", default="full,generic_mut,wo_struct_mut,wo_shadow,random_shadow,wo_prelude,isa_only_fb,wo_fb")
    ap.add_argument("--seeds", default="", help="Comma-separated seeds; empty uses each benchmark's default_seed")
    ap.add_argument("--budget", type=int, default=None)
    ap.add_argument("--time-limit", type=int, default=None, help="Fixed wall-clock campaign time limit (seconds)")
    ap.add_argument("--workers", type=int, default=None)
    ap.add_argument("--stop-on-bugs", type=int, default=1)
    ap.add_argument("--cov-checkpoints", default="30,60,120,180,240,300")
    ap.add_argument("--overwrite", action="store_true", help="Explicitly allow overwriting existing run directories")
    ap.add_argument("--cleanup-cov", action="store_true", help="Explicitly remove raw coverage.dat after parsing")
    ap.add_argument("--freeze-only", action="store_true")
    args = ap.parse_args()

    out_root = (
        pathlib.Path(args.out_dir)
        if args.out_dir
        else REPO_ROOT / "ablation-runs" / time.strftime("%Y%m%d-%H%M%S")
    )
    isarch_bin = pathlib.Path(args.isarch)
    benchmarks = _build_benchmarks(
        pathlib.Path(args.assets_root) if args.assets_root else None,
        pathlib.Path(args.platforms_dir) if args.platforms_dir else None,
        pathlib.Path(args.frozen_ir) if args.frozen_ir else None,
    )
    if args.assets_manifest:
        load_assets_manifest(pathlib.Path(args.assets_manifest), benchmarks)

    benches = [b.strip() for b in args.benchmarks.split(",") if b.strip()]
    variants = [v.strip() for v in args.variants.split(",") if v.strip()]
    cov_cps = [int(x) for x in args.cov_checkpoints.split(",") if x.strip()]

    # 在创建或触碰任何运行目录前一次性校验所有参数和外部资产。
    provenance = validate_inputs(
        isarch_bin,
        benchmarks,
        benches,
        variants,
        out_root,
        args.seeds,
        overwrite=args.overwrite,
        freeze_only=args.freeze_only,
        budget_override=args.budget,
        time_limit=args.time_limit,
        workers_override=args.workers,
        stop_on_bugs=args.stop_on_bugs,
        cov_checkpoints=cov_cps,
    )

    out_root.mkdir(parents=True, exist_ok=True)
    frozen = freeze_corpora(out_root, benches, benchmarks=benchmarks, overwrite=args.overwrite)
    for b_name, f_path in frozen.items():
        if b_name in provenance["benchmarks"]:
            provenance["benchmarks"][b_name]["frozen_corpus"] = str(f_path)
            provenance["benchmarks"][b_name]["frozen_corpus_sha256"] = sha256_file(f_path)
    (out_root / "provenance.json").write_text(json.dumps(provenance, indent=2))
    print(f"[ablation] frozen corpora ready in {out_root / 'frozen-corpora'}")
    if args.freeze_only:
        return

    results: Dict[str, Dict[str, List[dict]]] = {}
    for b in benches:
        results[b] = {}
        seeds = [int(s) for s in args.seeds.split(",") if s.strip()] if args.seeds else [benchmarks[b]["default_seed"]]
        for v in variants:
            results[b][v] = []
            for seed in seeds:
                print(f"[ablation] running bench={b} variant={v} seed={seed} ...", flush=True)
                r = run_one(
                    b, v, seed, frozen[b], out_root,
                    args.budget, args.time_limit, args.workers, args.stop_on_bugs, cov_cps,
                    isarch_bin=isarch_bin,
                    benchmarks=benchmarks,
                    overwrite=args.overwrite,
                    cleanup_cov=args.cleanup_cov,
                )
                print(f"  -> {r}", flush=True)
                results[b][v].append(r)
                (out_root / "ablation-results.json").write_text(json.dumps(results, indent=2))

    md, tex = format_tables(results, benches, variants, benchmarks=benchmarks)
    (out_root / "ablation-table.md").write_text(md + "\n")
    (out_root / "ablation-table.tex").write_text(tex + "\n")
    print("\n=== Markdown Table ===\n" + md)


if __name__ == "__main__":
    main()
