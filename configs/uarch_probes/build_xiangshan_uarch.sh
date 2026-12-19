#!/usr/bin/env bash
set -euo pipefail

# 编译带分层微架构探针与 toggle 覆盖率的香山 Verilator 仿真器。
# 默认固定 EMU_THREADS=4，可通过环境变量覆写。
XS_DIR="${1:-${XS_DIR:-}}"
if [[ -z "${XS_DIR}" ]]; then
  echo "用法: $0 <XS_DIR>（或设置 XS_DIR 环境变量）" >&2
  exit 1
fi
EMU_THREADS="${EMU_THREADS:-4}"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROBE_F="${SCRIPT_DIR}/xiangshan_uarch.f"

cd "${XS_DIR}"
make emu \
  EMU_THREADS="${EMU_THREADS}" \
  WITH_DRAMSIM3=0 \
  EXTRA_VERILATOR_FLAGS="-F ${PROBE_F}"
