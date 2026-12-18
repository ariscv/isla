#!/usr/bin/env bash
set -euo pipefail

# 编译带通用顺序流水线微架构探针与 toggle 覆盖率的 VexRiscv Verilator 仿真器。
VEX_DIR="${1:-${VEX_DIR:-${PLATFORMS_DIR:+${PLATFORMS_DIR}/vexriscv}}}"
if [[ -z "${VEX_DIR}" ]]; then
  echo "用法: $0 <VEX_DIR>（或设置 VEX_DIR / PLATFORMS_DIR 环境变量）" >&2
  exit 1
fi
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

cd "${VEX_DIR}/src/test/cpp/regression"
verilator -cc --Mdir obj_dir_uarch --coverage-toggle \
  "${SCRIPT_DIR}/vexriscv.vlt" \
  "${VEX_DIR}/VexRiscv.v" \
  "${SCRIPT_DIR}/vexriscv_bind.sv" \
  --top-module VexRiscv \
  -Wno-WIDTH -Wno-UNOPTFLAT -Wno-CMPCONST --x-assign unique -O3 \
  -CFLAGS '-DREGRESSION_PATH=\".//\" -DIBUS_SIMPLE -DIBUS_DATA_WIDTH=32 -DDBUS_LOAD_DATA_WIDTH=32 -DDBUS_STORE_DATA_WIDTH=32 -DDBUS_SIMPLE -DREDO=10 -pthread -Wno-unused-result -Wno-parentheses -Wno-misleading-indentation -Wno-catch-value -Wno-float-conversion -DTHREAD_COUNT=4 -O3 -DTIMER_INTERRUPT -DEXTERNAL_INTERRUPT -DRUN_HEX=\"program.hex\" -DCOMPRESSED -DDHRYSTONE -DSTALL=1 -DCSR -DISA_TEST -DMUL -DDIV -DDEBUG_PLUGIN -DDEBUG_PLUGIN_STD -DTRACE_START=0' \
  -LDFLAGS -pthread \
  --exe main.cpp

make -C obj_dir_uarch -f VVexRiscv.mk -j8 VVexRiscv
