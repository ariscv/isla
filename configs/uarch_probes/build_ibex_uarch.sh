#!/usr/bin/env bash
set -euo pipefail

# 编译带通用顺序流水线微架构探针与 toggle 覆盖率的 Ibex Simple System Verilator 仿真器。
IBEX_DIR="${1:-${IBEX_DIR:-${PLATFORMS_DIR:+${PLATFORMS_DIR}/ibex}}}"
if [[ -z "${IBEX_DIR}" ]]; then
  echo "用法: $0 <IBEX_DIR>（或设置 IBEX_DIR / PLATFORMS_DIR 环境变量）" >&2
  exit 1
fi
JOBS="${JOBS:-16}"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

BASE="${IBEX_DIR}/build/lowrisc_ibex_ibex_simple_system_0"
ORIG="${BASE}/sim-verilator"
UARCH="${BASE}/sim-verilator-uarch"

if [[ ! -f "${ORIG}/lowrisc_ibex_ibex_simple_system_0.vc" ]]; then
  echo "缺少原始构建目录: ${ORIG}" >&2
  exit 1
fi

rm -rf "${UARCH}"
mkdir -p "${UARCH}"
ln -s "${ORIG}/src" "${UARCH}/src"

cat > "${UARCH}/ibex_simple_system_main_uarch.cc" << 'EOF'
// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <cstdlib>
#include "ibex_simple_system.h"
#include "verilated.h"
#if VM_COVERAGE
#include "verilated_cov.h"
#endif

int main(int argc, char **argv) {
  SimpleSystem simple_system("TOP.ibex_simple_system.u_ram.u_ram",
                             SimpleSystem::kRAM_SizeBytes / 4);

  int rc = simple_system.Main(argc, argv);
#if VM_COVERAGE
  if (const char *cov = std::getenv("ISLA_COVERAGE_FILE"); cov && cov[0]) {
    Verilated::threadContextp()->coveragep()->write(cov);
  }
#endif
  return rc;
}
EOF

sed "s|src/lowrisc_ibex_ibex_simple_system_0/ibex_simple_system_main.cc|ibex_simple_system_main_uarch.cc|" \
  "${ORIG}/lowrisc_ibex_ibex_simple_system_0.vc" > "${UARCH}/lowrisc_ibex_ibex_simple_system_0.vc"

cd "${UARCH}"
verilator -f lowrisc_ibex_ibex_simple_system_0.vc \
  --coverage-toggle \
  "${SCRIPT_DIR}/ibex.vlt" \
  "${SCRIPT_DIR}/ibex_bind.sv" \
  -DDISABLE_PRIM_CDC_RAND_DELAY --trace --trace-fst --trace-structs --trace-params --trace-max-array 1024 \
  -CFLAGS "-std=c++17 -Wall -DVM_TRACE_FMT_FST -DTOPLEVEL_NAME=ibex_simple_system -O2" \
  -LDFLAGS "-pthread -lutil -lelf" -Wall --unroll-count 72

make -j"${JOBS}" -f Vibex_simple_system.mk
