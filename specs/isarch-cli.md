# isarch CLI 规范

## 概述

`isarch` 是 RISC-V 指令符号执行探索工具，通过子命令模式组织功能。

## 用法

```
isarch [全局选项] <子命令> [子命令参数]
```

## 全局选项

| 选项 | 说明 |
|------|------|
| `-A/--arch <file>` | 架构 IR 文件路径（必需） |
| `-C/--config <file>` | ISA 配置文件路径 |
| `-T/--threads <n>` | 工作线程数 |
| `-R/--register <name>=<value>` | 寄存器初始化 |
| `-I/--initial <name>=<value>` | 初始状态寄存器 |
| `-D/--debug <flags>` | 调试标志。`f`=FORK，`m`=MEMORY，`l`=LITMUS，`g`=GRAPH，`p`=PROBE，`c`=CACHE，`s`=SYM_EXEC，`r`=PATH_RESULT，`a`=ARCH_INFO |
| `--no-model-reg-init` | 跳过寄存器初始化 |
| `--verbose` | 详细输出 |
| `--init-isa-with-config` | 使用配置默认值初始化 ISA |
| `-g/--graphviz` | Graphviz 输出格式（tree 命令） |
| `--timeout <n>` | 超时时间（秒） |

## 枚举符号前态

枚举寄存器可以在同一节配置允许成员：

```toml
[symbolic_registers]
cur_privilege = { allowed = ["User", "Supervisor"] }

[symbolic_registers.mstatus]
pin_mask = "0xfffffffffff3ffff"
pin_value = "0x0000000a00000000"
```

此例让当前特权级在 U/S 中求解，mstatus 仅 SUM[18]、MXR[19] 自由，其余位保持指定值。
`allowed` 也支持 `[symbolic_registers.cur_privilege]` 子表写法；成员名须与 IR 中的 Sail 名称完全一致。
集合为空、重复、成员拼错、成员属于另一枚举、目标不是枚举、与任何位约束混用都会报错。
与 `--prestate` 或 `[registers.defaults]` 同名仍报错，不能用具体默认值为这个寄存器补译码上下文。
使用 `--instruction-bits` 时，独立译码采用允许集合的首项作为具体上下文；需要选择能译出目标指令的首项。
这只服务固定机器字的译码，执行时仍对整个允许集合求解。各执行样本的编码和汇编沿用已有模型检查。
约束沿用 `setup_pre_state` 之后、checkpoint 之前的符号寄存器注入，执行值与输出前态共用同一个符号；没有改 IR。
未使用 `allowed` 的配置保持原有行为。

通用符号探索直接指定 clause，不传固定机器码：

```sh
isarch -A <ir> -C <config> --path-merging solve-state --clause=LOAD
isarch -A <ir> -C <config> --path-merging solve-state --clause=STORE
```

`symbolic_args_from_types` 为指令全部字段建立自由符号变量，包括 rs1、rd/rs2、立即数和访问宽度；
`setup_pre_state` 已为 x1–x31 建立独立初态符号，x0 遵循模型的常零语义。
无需额外声明某个通用寄存器，也不传固定通用寄存器的 `--prestate` 或附加地址掩码。
`--instruction-bits` 仍供用户明确要求固定机器码时使用，通用探索脚本不依赖它。
探索优先启用路径合并，
重复分叉使用现有 `branch_region_limits` 预算；预算截断必须报告为探索不完整。
当符号下标引起算子重试拆分时，默认沿用求解模型的候选顺序；该顺序不能用来跨进程标识路径。
需要重复导出及 fuzz 第 0 步认证时，在导出和判定共用的执行配置中启用路径合并：

```toml
[execution_limits]
strict = false
path_merging = true
```

## 子命令

### `list-instructions`

列出架构中所有可用指令。

```
isarch -A <ir> -C <config> list-instructions
```

输出格式：

```
共 N 个 clause，M 条指令：

  [CLAUSE_NAME] asm1, asm2, ...
  [CLAUSE_NAME] (无汇编名称)
```

- clause 名称使用 `zencode::decode` 解码后的原始名称（如 `ADDIW` 而非 `zADDIW`）
- 每个 clause 的助记符按字母序排列
- 无助记符的 clause 显示 `(无汇编名称)`

退出码：0 成功，1 失败。

### `tree <instruction>`

显示指定指令的执行路径树。

```
isarch -A <ir> -C <config> tree <instruction>
isarch -A <ir> -C <config> -g tree <instruction>  # Graphviz DOT 输出
```

- `<instruction>`：指令名称（必需）
- `-g`：生成 Graphviz DOT 格式输出到 `out/` 目录

退出码：0 成功，1 缺少参数或执行失败。

### `debug-instruction [<clause>]`

调试指令汇编名称列举功能。替代原 `--features debug_instruction` + `test_instruction_list_main`。

```
isarch -A <ir> -C <config> debug-instruction
isarch -A <ir> -C <config> debug-instruction zRTYPE
```

- `<clause>`：可选，clause 构造子名称（默认 `zRTYPE`）

输出：列举指定 clause 的所有汇编名称，通过日志输出。

退出码：0 成功。

### `debug-clause-args [<clause>]`

调试 clause 参数提取功能。替代原 `--features debug_clause_args` + `test_clause_args_main`。

```
isarch -A <ir> -C <config> debug-clause-args
isarch -A <ir> -C <config> debug-clause-args zSTORE
```

- `<clause>`：可选，clause 构造子名称（默认行为：先测试 zRTYPE 的符号化参数，再测试 zSTORE 的 InstructionMap）

输出：符号化参数和 InstructionMap 信息，通过日志输出。

退出码：0 成功。

### `debug-clause-args-yaml`

导出所有指令 clause 参数为 YAML 文件。替代原 `--features debug_clause_args_yaml` + `test_clause_args_yaml_main`。

```
isarch -A <ir> -C <config> debug-clause-args-yaml
```

输出：在 `profiles/riscv/` 目录下为每个 clause 生成 `args_<clause>.yaml` 文件。

退出码：0 成功。

## 退出码

| 码 | 含义 |
|----|------|
| 0  | 成功 |
| 1  | 错误（参数缺失、未知子命令、执行失败等） |

## 错误处理

- 无子命令：打印用法信息，退出码 1
- 未知子命令：打印错误信息和用法，退出码 1
- `tree` 缺少必需参数：打印错误信息，退出码 1

## 废弃的 Feature Flags

以下 feature flags 在重构后被子命令替代，不再需要：

- `debug_instruction` → `debug-instruction` 子命令
- `debug_clause_args` → `debug-clause-args` 子命令
- `debug_clause_args_yaml` → `debug-clause-args-yaml` 子命令

## 集成测试

### 目录结构

```
test/isarch/cli/
├── test_isarch_cli.sh                  # 测试入口脚本（编排所有子命令测试）
└── list-instructions/                  # list-instructions 子命令的测试资源
    ├── extract_sail_clauses.py         # 预期结果管理工具
    ├── update_expected.sh              # 从 sail-riscv 更新预期结果
    ├── _bootstrap_data.py              # 一次性引导工具（历史参考）
    ├── expected_data/                  # 预期数据源（按 sail-riscv 扩展组织的 Python 模块）
    │   ├── __init__.py                 #   聚合所有模块，提供 get_all_instructions()
    │   ├── i.py                        #   I 扩展（20 clauses）
    │   ├── m.py                        #   M 扩展
    │   └── ...                         #   其他扩展模块
    └── expected/                       # 生成的预期结果文件
        ├── clause_names.txt            #   clause 名称列表
        ├── assembly_names.txt          #   clause → 助记符映射
        └── summary.txt                #   汇总统计
```

### 预期数据管理

预期数据以 Python 模块形式硬编码在 `expected_data/` 中，按 sail-riscv 的扩展目录组织。每个模块定义 `INSTRUCTIONS` 字典：

```python
# expected_data/i.py
INSTRUCTIONS = {
    "RTYPE": ["add", "and", "or", "sll", "slt", "sltu", "sra", "srl", "sub", "xor"],
    "LOAD": ["lb", "lbu", "ld", "ldu", "lh", "lhu", "lw", "lwu"],
    ...
}
```

`__init__.py` 聚合所有模块并提供 `get_all_instructions()` 函数，返回合并后的 `{clause_name: [asm_names]}` 字典。

### extract_sail_clauses.py 子命令

#### `generate`

从 `expected_data/` 生成 `expected/*.txt` 文件：

```
python3 extract_sail_clauses.py generate
```

- 读取 `expected_data/` 包中的硬编码数据
- 生成 `clause_names.txt`、`assembly_names.txt`、`summary.txt`

#### `verify <actual_output_file>`

对 isarch `list-instructions` 实际输出做集合比较：

```
python3 extract_sail_clauses.py verify <actual_output_file>
```

验证语义为 **actual ⊆ expected**（实际输出不应超出预期范围），配合显式 allowlist 处理已知差异：

| 场景 | 判定 |
|------|------|
| 实际输出完全为空 | **失败** |
| 实际助记符超出预期范围 | **失败** |
| 实际 clause 不在预期数据中 | **失败** |
| 预期有助记符但实际完全为空（不在 `_ALLOWED_EMPTY_CLAUSES` 中） | **失败** |
| 缺失助记符且不在 allowlist 中 | **失败** |
| 预期 clause 在实际输出中不存在（不在 allowlist 中） | **失败** |
| 缺失部分助记符但在 `_ALLOWED_PARTIAL_MISSING_CLAUSES` 中 | **info**（允许部分缺失，但必须非空） |
| 预期有助记符但实际完全为空（在 `_ALLOWED_EMPTY_CLAUSES` 中） | **info**（IR 无法解析任何助记符） |
| 预期 clause 在实际输出中不存在（在 allowlist 中） | **info**（可能被配置过滤） |

##### Allowlist 说明

`expected_data` 来自 sail-riscv 笛卡尔积解析，是助记符的上界；CLI 实际输出经 IR 合法性过滤是子集。allowlist 记录两类已知差异：

**`_ALLOWED_PARTIAL_MISSING_CLAUSES`** — 允许部分助记符缺失，但必须至少命中一个：

```
AMO, LOAD, STORE, LOADRES, STORECON, LOAD_FP, STORE_FP,
DIV, DIVW, MUL, REM, REMW,
VLRETYPE, VLSEGFFTYPE, VLSEGTYPE, VLSSEGTYPE, VLXSEGTYPE,
VMVRTYPE, VSRETYPE, VSSEGTYPE, VSSSEGTYPE, VSXSEGTYPE,
ZBA_RTYPEUW, ZCMOP, ZIMOP_MOP_R, ZIMOP_MOP_RR
```

原因：sail 笛卡尔积生成的组合多于 IR 合法性过滤后的实际输出。例如 LOAD 在 sail 中生成 lb/lbu/ld/ldu/lh/lhu/lw/lwu，但 CLI 只输出 ld。

**`_ALLOWED_EMPTY_CLAUSES`** — 允许完全无输出（CLI 显示"无汇编名称"）：

```
ZBA_RTYPE,
C_ADD, C_ADDI, C_ADDI16SP, C_ADDI4SPN,
C_FLW, C_FLWSP, C_FSW, C_FSWSP,
C_JAL, C_JALR, C_JR, C_LDSP, C_LUI, C_LWSP, C_MV
```

原因：这些 clause 的助记符解析需要 IR 不支持的上下文信息，导致无法枚举任何助记符。

退出码：0 验证通过，1 验证失败。

#### `update-from-sail <sail_riscv_dir>`

从 sail-riscv 源码解析并重新生成 `expected_data/` Python 模块：

```
python3 extract_sail_clauses.py update-from-sail <sail_riscv_dir>
```

- 扫描 `<sail_riscv_dir>/model/` 下所有 `.sail` 文件
- 提取 `union clause instruction` 定义获取 clause 名称
- 解析 `mapping clause assembly` 获取助记符表达式
- 对表达式求值（支持 `mapping` 函数查找、`dec_bits_N` 计算、`^` 拼接的笛卡尔积）
- 排除非指令 clause（`STOP_FETCHING`、`THREAD_START`）
- 按扩展目录分组生成 Python 模块

如果有表达式无法解析，脚本以退出码 1 失败并报告所有未解析的表达式，避免静默覆盖既有数据。

### update_expected.sh

从 sail-riscv 目录更新预期结果的入口脚本：

```
./update_expected.sh [sail_riscv_dir]
```

执行两步：
1. `extract_sail_clauses.py update-from-sail` — 从 sail-riscv 源码重新生成 `expected_data/`
2. `extract_sail_clauses.py generate` — 从 `expected_data/` 生成 `expected/*.txt`

### 测试用例

`test_isarch_cli.sh` 中的 `list-instructions` 相关测试：

| 测试 | 说明 |
|------|------|
| `t_list_instructions` | 基本退出码检查 |
| `t_list_instructions_clause_count` | clause 数量不低于预期 |
| `t_list_instructions_key_clauses` | 关键 clause（RTYPE, ITYPE, BTYPE 等）必须存在 |
| `t_list_instructions_assembly_names` | 调用 `extract_sail_clauses.py verify` 做集合级比较 |

### 数据流

```
sail-riscv/model/*.sail
        │
        ▼  update-from-sail
expected_data/*.py (INSTRUCTIONS 字典)
        │
        ▼  generate
expected/*.txt (clause_names.txt, assembly_names.txt)
        │
        ▼  verify
isarch list-instructions 实际输出
```

### 设计决策

1. **硬编码而非运行时解析**：expected_data 硬编码在 Python 模块中，避免运行时解析 sail 文件的脆弱性（guard 约束、笛卡尔积过度膨胀等问题）
2. **actual ⊆ expected 语义**：expected_data 来自 sail-riscv 的笛卡尔积解析，是助记符的上界；CLI 实际输出经 IR 合法性过滤是子集，因此验证只检查实际输出不超出预期范围
3. **zencode 解码**：`list_instructions` 输出时对 clause 名做 `zencode::decode`，使输出与 sail-riscv 源码中的原始名称一致（如 `ADDIW` 而非 `zADDIW`）
4. **按扩展目录组织**：expected_data 按 sail-riscv 的扩展目录分模块，便于增量更新和 review

### `fuzz`

与 `solve-state` 共用全部探索参数、指令与前态设置。每个进程针对一个场景，先用当前模型完整认证 corpus，再用常驻快档判定 mutant。

```sh
isarch [原 J1 探索参数] \
  --fuzz-mode judge-only --fuzz-scenario <场景配置id> \
  --fuzz-corpus <samples.jsonl> --fuzz-inputs <mutants.jsonl> \
  --fuzz-output <绝对路径的新目录> fuzz --clause <指令>
```

回放 P1b 使用 `--fuzz-mode replay-log --fuzz-mutations <mutations.json>`；原始输入从同目录 `judge-batches.json` 定位，也可用 `--fuzz-inputs` 显式指定。`--fuzz-seed` 指定随机数初值（默认 0），`--fuzz-batch-size` 指定批量大小（默认 256）。默认使用模型执行器；`campaign --executor difftest` 连接 emu 和独立 NEMU。

路径引导使用 `--fuzz-mode campaign --fuzz-budget 2000`。形态 A 固定父类，在活动输入字段的 8 位切片中换满足约束的值；形态 B 在同一条完成路径的规范向量目录中选择距离近的类，仅放开差异守卫及关联约束涉及的位。默认 `--fuzz-feedback coverage` 用实际类的 PTE 字段桶及未知不一致签名接纳 corpus entry，并在批次边界更新父输入和目标类的评分；`--fuzz-feedback none` 保留既有轮转基线。字段桶复用已有 Python 分页覆盖接口，评分公式见 [第 5 步](../agents/path_merge_call_support/fuzz-step5.md)。默认 5% 对照从 `--fuzz-mutations` 与原始输入构成的 replay-log 记录池抽样，统一在 A/B 之后生成；不提供对照池时显式设 `--fuzz-control-percent 0`。新 corpus entry 必须先认证；验收使用 `--fuzz-certify-all` 对全部接纳输入做两档逐字段比较。

`--fuzz-avoid-known-ppn-overflow` 默认关闭。开启后，分页 A/B 优先令活动叶 PTE[53:46]=0；若目标类要求超宽，则撤下本次偏好，保留取值并在 `ppn-preference-summary.json` 计数。它不约束编码空间对照，不改变模型和窄规则；详见 [第 8 步](../agents/path_merge_call_support/fuzz-step8.md)。

生成遵循 `-T`，每个目标类的排重历史按编号处理；批内先预约目标，输出与线程完成顺序无关。普通 `--executor model` 不连接硬件。`--executor difftest` 对要送硬件的输入先做完整认证，再提交有界执行池。默认 `--difftest-backend rust`：Rust 直接生成并编译 ELF、启动 emu、分类完整日志、观察独立 NEMU 和判定三方结果。原生链路不启动 Python，也不写读 `certified.jsonl`。

默认 `--difftest-workers 4`；本机最多 4 个 emu。`--difftest-host local` 为默认本机执行；远端使用 `--difftest-host scheduler`，由仓库已有 scheduler 处理 SSH、节点 owner、核数预约、external_cores、资源保护、取消和产物保留，Rust 不维护远端槽位或 SSH 脚本。原 `--difftest-hosts` 列表配置已删除。

远端参数：

| 参数 | 含义 |
| --- | --- |
| `--difftest-scheduler` | 已有 scheduler/scripts/run_remote.py；默认从仓库祖先目录定位 |
| `--difftest-scheduler-config` | 已有 nodes.conf；默认入口同级仓库的节点配置 |
| `--difftest-node` | scheduler 节点名，默认 public-4090server，也可选 preston |
| `--difftest-remote-bundle` | 节点已部署的 emu 运行包，默认 ~/isla-runner/emu-bundle-3f20ac89e |
| `--difftest-scheduler-cores` | 每次 emu 声明的资源核数，默认 4；QoS 按配置扣除外部负载 |

建议独立单例调度调用使用 `--difftest-workers 1`；每次调用建立独立 scheduler run，节点独占由 scheduler 管理，不能绕过其他 controller 的 owner 锁。要由同一个主控并发派发多条通用任务，可用 scheduler 的 `--batch` 与 queue-depth；不把 Rust 工作线程数当成远端可用核数。节点资源策略以 scheduler 当前 nodes.conf、QoS 和动态负载统计为准，Rust 不解释或覆盖这些字段。本轮实机运行时 4090 使用 48 核与 external_cores=12；并行会话随后迁为 reserved_cores 加动态负载统计，本任务未改写或回滚 T1 的配置。

ELF 始终在本机构建；Rust 向 scheduler 的显式 command-task 提交 ELF、观察器、命令、核数和环境，节点调用已有 run-emu.sh，不需要交叉编译器。执行后使用既有 manage_data fetch 取回完整日志和 native-nemu-trace.jsonl；保留 scheduler run、退出证据、归档及节点任务，不自动 delete/prune。默认单例 `--difftest-timeout 120` 秒，允许 1..600，由 scheduler 原监督器施加；`--difftest-max-cycles 100000` 设置 emu 周期上限。取消使用 scheduler 的 stop 文件协议，并等待入口结束，不使用自写 remote.sh。

`--testcase-compiler` 指定本机 RISC-V GCC，默认 riscv64-unknown-elf-gcc；`--testcase-entry-mode mprv|s` 选择入口，默认 mprv，s 要求 Supervisor 样本。

显式提供 `--difftest-profile/lock/files/observer`，分别指定平台描述、平台锁、工具路径 JSON 和独立 NEMU 观察器。本机工具路径 JSON 需要字符串字段 `emu`、`nemu`；scheduler 以节点运行包中的工具为准。平台锁只核对平台描述的关联，不以 isarch 或 emu 实物身份代替当前模型认证。观察器负责在被测指令前 fork 独立 NEMU；Rust 为每次运行单独设置 `XIANGSHAN_DIFF_SO`、`PAYLOAD_PC`、`EXIT_LOW`、`EXIT_HIGH`，并保留 `native-nemu-trace.jsonl`。

scheduler 远端运行需要可搬移的观察器，其 NEMU 依赖应使用 basename `riscv64-nemu-interpreter-so` 和 `$ORIGIN` 搜索路径。scheduler 的显式 links 在 attempt 内提供指向节点 NEMU 的链接。观察器源码在 `src/isarch/fuzz/difftest/nemu_observer.c`，复用原有观察器并补上 NEMU 批量执行内部的起点检查，避免同步跨过被测指令而漏采样；构建示例：

```sh
gcc -shared -fPIC -O2 -o observer.so src/isarch/fuzz/difftest/nemu_observer.c \
  -Wl,--no-as-needed -L <NEMU所在目录> -l:riscv64-nemu-interpreter-so \
  '-Wl,-rpath,$ORIGIN' -ldl
```

`--difftest-backend python` 显式选择保留的备份链路，只支持本机、mprv 入口和最多 4 个并发。`--difftest-worker` 默认指向当前仓库的 `tools/fuzz/paging_worker.py`；仅该后端使用 `DIFFTEST_XIANGSHAN_DIR` 和 `PT_DECODE_DIR` 查找旧模块与解码器，外层保留原有的 30 秒构建和清理余量。Rust 后端不会因执行失败自动切换到 Python。

闭环额外输出 `difftest-results.jsonl`、`findings.jsonl`、`findings-summary.json`，每个输入的 ELF、原始日志和结构化 `result.json` 位于 `difftest/input-编号/`。保留原始不一致数量，再统计窄规则 `R-XS-001` 命中数；未过滤分歧只记录，不自动认定为缺陷。分组依据为目标类、不同字段和阶段。`feedback-observations.jsonl`、`feedback-summary.json`、`schedule-scores.jsonl` 记录反馈和批次评分，`corpus-added.jsonl` 保存完整类身份、输入标识、血缘和认证样本。`hardware-timing.jsonl` 单列每例 emu 耗时；根目录硬件结果保留确定性的语义字段，完整原始结果仍在逐例目录。

所有 fuzz 模式都将路径 DAG 写到 `dag/`，重读检查结果写到 `dag-manifest.json`。格式见 [DAG 导出](../agents/path_merge_call_support/fuzz-dag-export.md)，本轮实验与限制见 [第 3 步记录](../agents/path_merge_call_support/fuzz-step3.md)。

输出 `judged.jsonl` 为 judged v1，`classified.jsonl` 为完整 samples v1；类目录、变异记录、认证、覆盖和统计另存。旧缺 `fcsr` 的 P1b 输入通过 replay-log 从父 corpus entry 补齐并审计。完整命令、文件说明与四场景验收见 [第 2 步记录](../agents/path_merge_call_support/fuzz-step2.md)，也可运行 `isarch fuzz --help`。
