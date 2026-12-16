ALL=ADDIW AES32DSI AES32DSMI AES32ESI AES32ESMI AES64DS AES64DSM \
AES64ES AES64ESM AES64IM AES64KS1I AES64KS2 AMO BITYPE BREV8 BTYPE \
CLMUL CLMULH CLMULR CLZ CLZW CPOP CPOPW CSRImm CSRReg CTZ CTZW C_ADD \
C_ADDI C_ADDI16SP C_ADDI4SPN C_ADDIW C_ADDW C_AND C_ANDI C_BEQZ \
C_BNEZ C_EBREAK C_FLD C_FLDSP C_FLW C_FLWSP C_FSD C_FSDSP C_FSW \
C_FSWSP C_ILLEGAL C_J C_JAL C_JALR C_JR C_LBU C_LD C_LDSP C_LH \
C_LHU C_LI C_LUI C_LW C_LWSP C_MUL C_MV C_NOP C_NOT C_NTL C_OR \
C_SB C_SD C_SDSP C_SEXT_B C_SEXT_H C_SH C_SLLI C_SRAI C_SRLI \
C_SUB C_SUBW C_SW C_SWSP C_XOR C_ZEXT_B C_ZEXT_H C_ZEXT_W DIV \
DIVW EBREAK ECALL FCVTMOD_W_D FCVT_BF16_S FCVT_S_BF16 FENCE \
FENCEI FENCE_TSO FLEQ_D FLEQ_H FLEQ_S FLI_D FLI_H FLI_S FLTQ_D \
FLTQ_H FLTQ_S FMAXM_D FMAXM_H FMAXM_S FMINM_D FMINM_H \
FMINM_S FMVH_X_D FMVP_D_X FROUNDNX_D FROUNDNX_H FROUNDNX_S \
FROUND_D FROUND_H FROUND_S FVFMATYPE FVFMTYPE FVFTYPE FVVMATYPE \
FVVMTYPE FVVTYPE FWFTYPE FWVFMATYPE FWVFTYPE FWVTYPE FWVVMATYPE \
FWVVTYPE F_BIN_F_TYPE_D F_BIN_F_TYPE_H F_BIN_RM_TYPE_D \
F_BIN_RM_TYPE_H F_BIN_RM_TYPE_S F_BIN_TYPE_F_S F_BIN_TYPE_X_S \
F_BIN_X_TYPE_D F_BIN_X_TYPE_H F_MADD_TYPE_D F_MADD_TYPE_H \
F_MADD_TYPE_S F_UN_F_TYPE_D F_UN_F_TYPE_H F_UN_RM_FF_TYPE_D \
F_UN_RM_FF_TYPE_H F_UN_RM_FF_TYPE_S F_UN_RM_FX_TYPE_D \
F_UN_RM_FX_TYPE_H F_UN_RM_FX_TYPE_S F_UN_RM_XF_TYPE_D \
F_UN_RM_XF_TYPE_H F_UN_RM_XF_TYPE_S F_UN_TYPE_F_S F_UN_TYPE_X_S \
F_UN_X_TYPE_D F_UN_X_TYPE_H ILLEGAL ITYPE JAL JALR LOAD LOADRES \
LOAD_FP LPAD MASKTYPEI MASKTYPEV MASKTYPEX MMTYPE MOVETYPEI \
MOVETYPEV MOVETYPEX MRET MUL MULW MVVCOMPRESS MVVMATYPE MVVTYPE \
MVXMATYPE MVXTYPE NISTYPE NITYPE NTL NVSTYPE NVTYPE NXSTYPE \
NXTYPE ORCB PAUSE REM REMW REV8 RFVVTYPE RFWVVTYPE RIVVTYPE \
RMVVTYPE RORI RORIW RTYPE RTYPEW SFENCE_INVAL_IR SFENCE_VMA \
SFENCE_W_INVAL SHA256SIG0 SHA256SIG1 SHA256SUM0 SHA256SUM1 \
SHA512SIG0 SHA512SIG0H SHA512SIG0L SHA512SIG1 SHA512SIG1H \
SHA512SIG1L SHA512SUM0 SHA512SUM0R SHA512SUM1 SHA512SUM1R \
SHIFTIOP SHIFTIWOP SINVAL_VMA SLLIUW SM3P0 SM3P1 SM4ED SM4KS \
SRET STORE STORECON STORE_FP UNZIP UTYPE VABS_V VAESDF VAESDM \
VAESEF VAESEM VAESKF1_VI VAESKF2_VI VAESZ_VS VANDN_VV VANDN_VX \
VBREV8_V VBREV_V VCLMULH_VV VCLMULH_VX VCLMUL_VV VCLMUL_VX \
VCLZ_V VCPOP_M VCPOP_V VCTZ_V VEXTTYPE VFIRST_M VFMERGE VFMV \
VFMVFS VFMVSF VFNCVTBF16_F_F_W VFNUNARY0 VFUNARY0 VFUNARY1 \
VFWCVTBF16_F_F_V VFWMACCBF16_VF VFWMACCBF16_VV VFWUNARY0 \
VGHSH_VV VGMUL_VV VICMPTYPE VID_V VIMCTYPE VIMSTYPE VIMTYPE \
VIOTA_M VISG VITYPE VLRETYPE VLSEGFFTYPE VLSEGTYPE VLSSEGTYPE \
VLXSEGTYPE VMSBF_M VMSIF_M VMSOF_M VMTYPE VMVRTYPE VMVSX VMVXS \
VREV8_V VROL_VV VROL_VX VROR_VI VROR_VV VROR_VX VSETIVLI VSETVL \
VSETVLI VSHA2MS_VV VSM3C_VI VSM3ME_VV VSM4K_VI VSRETYPE \
VSSEGTYPE VSSSEGTYPE VSXSEGTYPE VVCMPTYPE VVMCTYPE VVMSTYPE \
VVMTYPE VVTYPE VWSLL_VI VWSLL_VV VWSLL_VX VXCMPTYPE VXMCTYPE \
VXMSTYPE VXMTYPE VXSG VXTYPE WFI WMVVTYPE WMVXTYPE WRS WVTYPE \
WVVTYPE WVXTYPE WXTYPE XPERM4 XPERM8 ZBA_RTYPE ZBA_RTYPEUW \
ZBB_EXTOP ZBB_RTYPE ZBB_RTYPEW ZBKB_PACKW ZBKB_RTYPE ZBS_IOP \
ZBS_RTYPE ZCMOP ZICBOM ZICBOP ZICBOZ ZICOND_RTYPE ZIMOP_MOP_R \
ZIMOP_MOP_RR ZIP ZVABDTYPE ZVKSHA2TYPE ZVKSM4RTYPE ZVWABDATYPE 

# FD/浮点相关的 clause 先单独放在这里，默认 solve 不跑。
FD_FLOAT=C_FLD C_FLDSP C_FLW C_FLWSP C_FSD C_FSDSP C_FSW C_FSWSP \
FCVTMOD_W_D FCVT_BF16_S FCVT_S_BF16 FLEQ_D FLEQ_H FLEQ_S FLI_D \
FLI_H FLI_S FLTQ_D FLTQ_H FLTQ_S FMAXM_D FMAXM_H FMAXM_S \
FMINM_D FMINM_H FMINM_S FMVH_X_D FMVP_D_X FROUNDNX_D FROUNDNX_H \
FROUNDNX_S FROUND_D FROUND_H FROUND_S FVFMATYPE FVFMTYPE FVFTYPE \
FVVMATYPE FVVMTYPE FVVTYPE FWFTYPE FWVFMATYPE FWVFTYPE FWVTYPE \
FWVVMATYPE FWVVTYPE F_BIN_F_TYPE_D F_BIN_F_TYPE_H F_BIN_RM_TYPE_D \
F_BIN_RM_TYPE_H F_BIN_RM_TYPE_S F_BIN_TYPE_F_S F_BIN_TYPE_X_S \
F_BIN_X_TYPE_D F_BIN_X_TYPE_H F_MADD_TYPE_D F_MADD_TYPE_H \
F_MADD_TYPE_S F_UN_F_TYPE_D F_UN_F_TYPE_H F_UN_RM_FF_TYPE_D \
F_UN_RM_FF_TYPE_H F_UN_RM_FF_TYPE_S F_UN_RM_FX_TYPE_D \
F_UN_RM_FX_TYPE_H F_UN_RM_FX_TYPE_S F_UN_RM_XF_TYPE_D \
F_UN_RM_XF_TYPE_H F_UN_RM_XF_TYPE_S F_UN_TYPE_F_S F_UN_TYPE_X_S \
F_UN_X_TYPE_D F_UN_X_TYPE_H LOAD_FP RFVVTYPE RFWVVTYPE STORE_FP \
VFMERGE VFMV VFMVFS VFMVSF VFNCVTBF16_F_F_W VFNUNARY0 VFUNARY0 \
VFUNARY1 VFWCVTBF16_F_F_V VFWMACCBF16_VF VFWMACCBF16_VV VFWUNARY0

# 内存符号化支持尚不完整，默认 solve 先跳过实际访存、缓存块、fence/TLB 类 clause。
MEMORY=AMO LOAD LOADRES STORE STORECON \
C_LBU C_LD C_LDSP C_LH C_LHU C_LW C_LWSP C_SB C_SD C_SDSP C_SH \
C_SW C_SWSP C_FLD C_FLDSP C_FLW C_FLWSP C_FSD C_FSDSP C_FSW C_FSWSP \
LOAD_FP STORE_FP VLRETYPE VLSEGFFTYPE VLSEGTYPE VLSSEGTYPE VLXSEGTYPE \
VMTYPE VSRETYPE VSSEGTYPE VSSSEGTYPE VSXSEGTYPE ZICBOM ZICBOP ZICBOZ \
FENCE FENCEI FENCE_TSO SFENCE_INVAL_IR SFENCE_VMA SFENCE_W_INVAL SINVAL_VMA

ACTIVE_ALL=$(filter-out $(FD_FLOAT) $(MEMORY),$(ALL))
FD_NONMEM_RV64 = $(filter-out $(MEMORY) FMVH_X_D FMVP_D_X,$(FD_FLOAT))

# 进度计数器：make solve 开始时重置为 0，每个 solve-% 启动时用 flock 原子自增取号，
# 配合下面的 TOTAL 打印形如 [3/243] solve-REM 的进度（类似 ninja/cmake 的 [n/total]）。
COUNTER=output/.solve_progress_counter
# isarch 多线程执行的工作线程数（-T），默认 64；单测可 `make solve-X THREADS=110` 覆盖
THREADS ?= 64
# solve 使用的 IR；默认的 ./rv64d.ir 已是 VLEN=128、ELEN=64，其 SHA-256 与
# 对应生成来源见 ir/provenance/manifest.json。
IR_FILE ?= ./rv64d.ir
# solve 使用的 ISA 配置；默认与既有行为一致。内存符号化验收用：
# `make solve-C_LD SOLVE_CONFIG=./configs/riscv64_difftest_mem.toml`
SOLVE_CONFIG ?=
ISA_CONFIG ?= ./configs/riscv64_difftest.toml
# itrace 默认关闭；需要调试时使用 `make solve-XXX ITRACE=1` 开启。
ITRACE ?= 0
FTRACE ?= 0
BTRACE ?= 0
CARGO_TRACE_FEATURE = $(if $(filter 1 yes true on,$(ITRACE) $(FTRACE) $(BTRACE)),--features tracetool,)
# 使用官方 Z3 5.4.0.0（提交 d6c9b4fbb）。
# Cargo 构建脚本从此前缀选择共享库并写入 RUNPATH。
Z3_PREFIX ?= $(HOME)/.local/opt/z3-official-d6c9b4fbb
# 命令行不传 --tastic 时由 Isla 使用 default；make 为已有 Clause 写明具体策略。
# 浮点计算使用 qffp；其余（含浮点访存）保留 qfaufbv。命令行 TASTIC=... 可覆盖。
TASTIC ?=
$(addprefix solve-,$(ALL)): TASTIC = qfaufbv
$(addprefix solve-,$(filter-out $(MEMORY),$(FD_FLOAT))): TASTIC = qffp
# 可显式指定独立执行限制 TOML。缺省使用主 ISA 配置中的设置。
PATH_MERGE_CONFIG ?=
EXECUTION_LIMITS_CONFIG ?=
solve-VXTYPE: OUTER_TIMEOUT = 90m
solve-VXTYPE: SOLVE_TIMEOUT = 85m
solve-ZVABDTYPE: ISA_CONFIG = ./configs/riscv64_difftest_vabs_v.toml
solve-ZVWABDATYPE: ISA_CONFIG = ./configs/riscv64_difftest_vabs_v.toml
solve-VFMERGE: ISA_CONFIG = ./configs/riscv64_difftest_fd.toml
solve-VFMV: ISA_CONFIG = ./configs/riscv64_difftest_fd.toml
solve-VFMVFS: ISA_CONFIG = ./configs/riscv64_difftest_fd.toml
solve-VFMVSF: ISA_CONFIG = ./configs/riscv64_difftest_fd.toml
solve-VABS_V: ISA_CONFIG = ./configs/riscv64_difftest_vabs_v.toml
# Z3 timeout wrapper 的实现由构建 feature 选择。
Z3_TIMEOUT_IMPL ?= thread_interrupt
# 只在显式配置时为单次 Z3 调用安装限时。
SMT_TIMEOUT ?=
ifeq ($(Z3_TIMEOUT_IMPL),direct)
CARGO_SMT_FEATURE =
else ifeq ($(Z3_TIMEOUT_IMPL),thread_interrupt)
CARGO_SMT_FEATURE = --features smt-thread-interrupt
else
$(error Z3_TIMEOUT_IMPL 必须是 direct 或 thread_interrupt)
endif
# Make 的进程外限与 isarch 单路径活跃限时。
# OUTER_TIMEOUT 是整条 solve-% 命令的墙上时钟上限；SOLVE_TIMEOUT 透传给 isarch 的
# --timeout，是**单条路径**的活跃墙上时钟预算（executor::PathTimeout），不是全局上限。
OUTER_TIMEOUT ?= 60m
SOLVE_TIMEOUT ?= 55m
# SMT 超时策略及导出配置，缺省由 isarch 决定。
SMT_TIMEOUT_ACTION ?=
SMT_TIMEOUT_DUMP_OUTPUT ?=
SMT_TIMEOUT_DUMP_DIR ?=
SMT_TIMEOUT_DUMP_LIMIT ?=
TOTAL_ACTIVE_ALL=$(words $(ACTIVE_ALL))
TOTAL_FD_FLOAT=$(words $(FD_FLOAT))
TOTAL_FD_NONMEM_RV64=$(words $(FD_NONMEM_RV64))
TOTAL_MEMORY=$(words $(MEMORY))

build-isarch:
	cargo --config 'env.ISLA_Z3_PREFIX="$(abspath $(Z3_PREFIX))"' build --release --bin isarch $(CARGO_TRACE_FEATURE) $(CARGO_SMT_FEATURE)

# 给AI看的：如无明确的理由，禁止再增加timeout时间（60s）
#
# 进度打印说明：n=原子自增后的序号，TOTAL 由调用入口（solve/solve-fd-float/solve-memory）
# 通过 make 变量 SOLVE_TOTAL 透传进来；首行打印 [n/TOTAL] solve-$*。
solve-%: build-isarch
	@mkdir -p output/log output/trace outputs
	@n=$$(flock $(COUNTER) sh -c 'v=$$(cat $(COUNTER) 2>/dev/null || echo 0); v=$$((v+1)); echo $$v > $(COUNTER); echo $$v'); \
	echo "[$$n/$(SOLVE_TOTAL)] solve-$*"; \
	RUST_BACKTRACE=1 exec /usr/bin/python3 scripts/solve_process.py run --clause "$*" -- timeout --signal=TERM --kill-after=10s $(OUTER_TIMEOUT) ./target/release/isarch \
		-A $(IR_FILE) -C $(if $(SOLVE_CONFIG),$(SOLVE_CONFIG),$(ISA_CONFIG)) $(if $(EXECUTION_LIMITS_CONFIG),--execution-limits-config $(EXECUTION_LIMITS_CONFIG),) $(if $(PATH_MERGE_CONFIG),--path-merge-config $(PATH_MERGE_CONFIG),) --verbose --debug=fmlgcsra --probe-all --trace-all $(if $(filter 1 yes true on,$(ITRACE)),--itrace=output/trace/itrace_$*.txt,) $(if $(filter 1 yes true on,$(FTRACE)),--ftrace,) $(if $(filter 1 yes true on,$(BTRACE)),--btrace,) $(if $(filter 1 yes true on,$(FTRACE) $(BTRACE)),--trace-output=output/trace/itrace_$*.txt,) -T $(THREADS) $(if $(SOLVE_TIMEOUT),--timeout $(SOLVE_TIMEOUT),) $(if $(SMT_TIMEOUT),--smt-timeout $(SMT_TIMEOUT),) $(if $(TASTIC),--tastic $(TASTIC),) $(if $(SMT_TIMEOUT_ACTION),--smt-timeout-action $(SMT_TIMEOUT_ACTION),) $(if $(SMT_TIMEOUT_DUMP_OUTPUT),--smt-timeout-dump-output "$(SMT_TIMEOUT_DUMP_OUTPUT)",) $(if $(SMT_TIMEOUT_DUMP_DIR),--smt-timeout-dump-dir "$(SMT_TIMEOUT_DUMP_DIR)",) $(if $(SMT_TIMEOUT_DUMP_LIMIT),--smt-timeout-dump-limit $(SMT_TIMEOUT_DUMP_LIMIT),) solve-state --clause=$* \
		> output/log/$*.log 2>&1

SOLVE_TARGETS=$(addprefix solve-,$(ACTIVE_ALL))
FD_FLOAT_SOLVE_TARGETS=$(addprefix solve-,$(FD_FLOAT))
FD_NONMEM_SOLVE_TARGETS = $(addprefix solve-,$(FD_NONMEM_RV64))
MEMORY_SOLVE_TARGETS=$(addprefix solve-,$(MEMORY))

# FD/浮点 clause 需要启用 F/D 扩展的专用配置（sys_enable_fdext + mstatus FS=Dirty）。
$(FD_FLOAT_SOLVE_TARGETS): ISA_CONFIG := ./configs/riscv64_difftest_fd.toml

.PHONY: build-isarch solve solve-fd-float solve-fd-nonmem solve-memory
# 自动清理由每条 recipe 的 solve_process.py 负责；可选文件仅提供显式 PID 手动入口。
-include scripts/run_ctrl_c.mk

# solve-pre 作为所有 solve-XXX 的【真前置依赖】：make 的拓扑顺序保证它先跑完（重置进度
# 计数器、建目录），其后才并行跑各 solve-%，避免计数器竞态，且不阻塞并行。
$(SOLVE_TARGETS) $(FD_FLOAT_SOLVE_TARGETS) $(MEMORY_SOLVE_TARGETS): solve-pre
solve-pre:
	@mkdir -p output/log output/trace outputs && echo 0 > $(COUNTER)
.PHONY: solve-pre

# 各入口把对应的 SOLVE_TOTAL 作为 target-specific 变量传给依赖的 solve-% pattern rule，
# 然后【直接依赖】目标——单 make 进程并行跑（-j 正常生效、jobserver 不丢），无需递归 make。
# （此前用“递归 make 注入 SOLVE_TOTAL”的写法会断 jobserver、降级串行，故弃用。）
solve: SOLVE_TOTAL := $(TOTAL_ACTIVE_ALL)
solve: $(SOLVE_TARGETS)
solve-fd-float: SOLVE_TOTAL := $(TOTAL_FD_FLOAT)
solve-fd-float: $(FD_FLOAT_SOLVE_TARGETS)
solve-fd-nonmem: SOLVE_TOTAL := $(TOTAL_FD_NONMEM_RV64)
solve-fd-nonmem: $(FD_NONMEM_SOLVE_TARGETS)
solve-memory: SOLVE_TOTAL := $(TOTAL_MEMORY)
solve-memory: $(MEMORY_SOLVE_TARGETS)
