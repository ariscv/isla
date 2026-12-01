# Isla

`isarch fuzz` 支持路径引导 campaign、corpus 认证、只判定与历史变异记录回放，支持确定性并行生成与 `--executor difftest` 三方闭环，并导出路径 DAG。默认用类内字段桶和不一致签名驱动 corpus 增长与调度，`--fuzz-feedback none` 切回轮转基线；公式与评估见 [第 5 步](agents/path_merge_call_support/fuzz-step5.md)。第 4 步的接口、验收与复现见 [闭环记录](agents/path_merge_call_support/fuzz-step4.md)。用法见 [命令说明](specs/isarch-cli.md#fuzz)，回放见 [第 2 步](agents/path_merge_call_support/fuzz-step2.md)，路径引导实验见 [第 3 步](agents/path_merge_call_support/fuzz-step3.md)。

`--path-cache-read` 跳过探索。省略 `--fuzz-corpus` 时，从缓存按 `class_cap=1` 为每个成功遍历的守卫类生成一份初始 corpus entry，并完整认证后进入 fuzz loop；提供它时直接复用并认证已有 corpus。用法与缓存版本见 [命令说明](specs/isarch-cli.md#fuzz)。

差分执行默认使用 Rust 原生后端：本机构建 ELF，emu 可在本机或由已有 scheduler 运行于远端节点，日志分类、独立 NEMU 三方判定及 R-XS-001 均在 Rust 内完成；`--difftest-backend python` 显式选择保留的备份。scheduler QoS、可搬移观察器和参数见 [差分命令说明](specs/isarch-cli.md#fuzz)。

历史版本的可选 `--fuzz-avoid-known-ppn-overflow`（默认关闭）使分页 A/B 优先清零活动叶 PTE[53:46]；目标类要求超宽时保留并计数，编码空间对照不受影响。该选项现已废弃，当前 CLI 明确拒绝使用。旧版本的设计和对比保留在 [第 8 步](agents/path_merge_call_support/fuzz-step8.md)。

历史 E2 符号前态闭环使用 `tools/fuzz/run_campaign.py --e2-experiment <第6a步导出根目录>`：按场景选择完整 corpus、同组配置和 U/S、SUM、MXR profile，使用 `sv39-load-e2` 等新场景配置 id 重新认证；编码空间对照也从 E2 corpus 重新生成。该 Python 入口仅作历史备份，当前 fuzz 全流程使用 Rust `isarch`。旧四场景执行、指标和复现见 [第 7 步](agents/path_merge_call_support/fuzz-step7.md)。

![Ubuntu-20.04](https://github.com/rems-project/isla/actions/workflows/ubuntu_22_04.yml/badge.svg)

Isla is a symbolic execution engine for
[Sail](https://github.com/rems-project/sail), 
and a tool (sometimes known more specifically as `isla-axiomatic`) 
that uses that to evaluate the relaxed-memory behavior of instruction
set architectures (ISAs) specified in Sail, including Armv8-A and RISC-V, with respect to arbitrary axiomatic memory models
specified in a subset of the cat language used by the
[herd7](http://diy.inria.fr/doc/herd.html) tools. For example, for a classic message-passing test on Armv8-A, Isla finds the following candidate execution satisfying the final condition of the test, with the instruction behaviour taken from symbolic evaluation of the full Armv8-A ISA definition.


![Message passing example](doc/MP.png?raw=true)

There is an online web interface for `isla-axiomatic` here:

[https://isla-axiomatic.cl.cam.ac.uk](https://isla-axiomatic.cl.cam.ac.uk)

Isla has also been used for test generation, generating simplified
semantics (summaries) for concrete opcodes, and there are many other
possible use cases.

符号执行可在同一条路径中保留符号位宽，发布执行迹和路径缓存时按可行位宽收束。[运行值数据模型](specs/data-model.md)

## Build

Get Rust and its dependencies, probably the easiest is with [rustup](https://rustup.rs/).

Then build isla and friends, currently tested with (stable) Rust 1.70:
```
cargo build --release
```

### Z3

Isla 需要 Z3 5.4.0.0 或更高版本的共享库。原生 x86-64 GNU/Linux 构建默认读取
`~/.local/opt/z3-official-d6c9b4fbb/lib/libz3.so`。请先安装[官方 Z3 源码](https://github.com/Z3Prover/z3)
提交 `d6c9b4fbb31cb76e35cc325dd7e64b7c26c7d70f`，或在 Cargo 中指定已有安装的绝对前缀。

```sh
cargo test --workspace --no-fail-fast -- --test-threads=1
cargo --config 'env.ISLA_Z3_PREFIX="/path/to/installed/z3"' test -p isla-lib --lib
make build-isarch Z3_PREFIX=/path/to/installed/z3
```

常用的自定义前缀也可以写入本机的 `.cargo/config.toml`。

```toml
[env]
ISLA_Z3_PREFIX = "/path/to/installed/z3"
```

该配置只用于构建。构建脚本读取该前缀中共享库的版本，并把库目录写入可执行文件的
RUNPATH。目录及版本有误会在构建时报告。直接运行测试和 `isarch` 时无需设置
`LD_LIBRARY_PATH` 或 `LD_PRELOAD`。可用 `ldd target/release/isarch` 核对所加载的库。
运行 `isla-axiomatic` 或重放 Sail property 时还需在 `PATH` 中提供 `z3` 命令。
工作区测试中的 RISC-V 编解码集成测试需要在 Isla 根目录放置兼容的 `rv64d.ir`
（可以链接到已生成的 IR）。
Sail 场景需要 Sail 和 `make isla-sail` 生成的插件，文件名以 `nested_merge_` 开头的 property
由 `ruby test/run_tests.rb --property-filter '^nested_merge_'` 运行。

## Model snapshots

Isla executes IR produced by Sail. To avoid having to generate this IR,
there are pre-compiled snapshots of our ISA models available in the
following repository:

[https://github.com/rems-project/isla-snapshots](https://github.com/rems-project/isla-snapshots)

To generate this IR in the correct format a tool is available in the
isla-sail directory. Building this requires various arcane OCaml
incantations, but mostly one can follow the Sail install guide
[here](https://github.com/rems-project/sail/blob/sail2/INSTALL.md),
followed by the instructions [here](isla-sail/README.md). It will only
work with the latest HEAD of the `sail2`branch in the Sail repository.

## Litmus test format conversion

For litmus tests in the `.litmus` format used by
[herd7](https://github.com/herd/herdtools7) and [rmem](http://www.cl.cam.ac.uk/users/pes20/rmem) there is another OCaml
tool based on parsing code from herd7 in the isla-litmus
directory, which translates that format into a simple
[TOML](https://github.com/toml-lang/toml) representation. This OCaml
program is standalone and does not depend on any libraries, and should
build with dune >= 1.2.


## Example

After compiling Isla, to compute the footprint of an add instruction
using the ARM 9.4 snapshot above, the following command can be used:

```
target/release/isla-footprint -A armv9p4.ir -C configs/armv9p4.toml -i "add x0, x1, #3" -s
```

The arguments are the compiled Sail model, a configuration file
controlling the initial state and other options, and the instruction
we want to run. The `-s` flag performs some basic dead-code
elimination to simplify the generated footprint. We get a trace
of the instruction as a mix of SMTLIB definitions of the semantics,
interspersed with statements describing the input and outputs of the
instruction, here `read-reg` and `write-reg`.

```
  (declare-const v3371 (_ BitVec 64))
  (read-reg |R1| nil v3371)
  (define-const v3457 (bvadd ((_ extract 63 0) ((_ zero_extend 64) v3371)) #x0000000000000003))
  (write-reg |R0| nil v3457))
```

## Example: Running isla-axiomatic

To run a relaxed litmus test,
first ensure an up-to-date snapshot is obtained from [isla-snapshots](https://github.com/rems-project/isla-snapshots)

A quick and simple test is just to run the Arm `MP+dmb.sy+ctrl` litmus test,
against the same model the web interface uses:

```
target/release/isla-axiomatic -A /path/to/isla-snapshots/armv8p5.ir -C configs/armv8p5.toml -m web/client/dist/aarch64.cat web/client/dist/aarch64/MP+dmb.sy+ctrl.toml
```

For more information, see the full [documentation](https://github.com/rems-project/isla/blob/master/doc/axiomatic.adoc).

## Manual

There is a guide to the various Isla command line options and features
[here](https://github.com/rems-project/isla/blob/master/doc/manual.adoc).

The `isla-axiomatic` tool has a seperate manual
[here](https://github.com/rems-project/isla/blob/master/doc/axiomatic.adoc),
and a guide to its support for virtual memory and address translation
[here](https://github.com/rems-project/isla/blob/master/doc/translation.adoc).

## 模型异常终态过滤

`[execution_limits].filter_model_exceptions = ["Error_internal_error", "Error_reserved_behavior"]` 会在指定 Sail 异常抛出时结束该路径，默认集合为空。CLI 使用重复的 `--filter-model-exception <构造子名>` 并整体覆盖 TOML 集合。现场丢弃计数见 `[MODEL_EXCEPTION_THROW_FILTER]`，位置见 `--merge-diagnostics detail`。旧缓存仍按构造子过滤异常终态。见 [完整用法与边界](specs/isarch-cli.md#过滤模型异常终态)。

配置 `filter_match_failures = true` 或加 `--filter-match-failures` 可在 Sail IR 的 `exit match` 处丢弃路径。缺省关闭。

## solve-state 执行统计

设置 `ISLA_STATS=1` 时，solve-state 收尾向 stderr 输出一行 `[MERGE_STATS] {json}` 和一行 `[FORK_STATS] {json}`。
前者记录菱形合并尝试、成功和拒绝原因，后者记录实际分叉次数最多的前 30 个函数／源码位置。
不设置时不打印统计。计数覆盖本次求解的全部 clause、批次及续执行；合并关闭时尝试次数为零。
字段及限定验证见 [执行统计记录](agents/execution_stats/status.md)。

`--memory-stats` 独立开启内存估算，每 15 秒向 stderr 输出 `[MEMORY_STATS] {json}`，并在探索结束输出一次。默认关闭时不分配统计状态、不遍历容器、不计时、不加统计锁。
快照包含活动任务数、已采样任务数、各任务采样年龄、执行帧／检查点估算字节、求解器保存点深度与逐层表容量、缓存模型引用数、排队任务及已保留终态估算，以及 `/proc/self/status` 的 VmRSS／VmHWM。
活动任务按执行实例计数，包含 collector 内嵌套调用时尚未释放的父实例；逻辑 TaskId 可重复。活动任务在执行循环协作采样，长 SMT 调用期间沿用旧样本；队列仅覆盖 `MultiRuntime`，使用最近一次持队列锁的快照并输出年龄。未采样任务不按零字节计算，需结合覆盖数理解。
估算使用 Rust 容器 capacity 与嵌套值／表达式 payload；队列和终态集合各自按 Arc 地址去重共享检查点。活动任务之间、各类别之间可能重叠，不能相加当作 RSS。
Z3 内部 AST／solver／model、分配器及哈希表控制区、闭包捕获的调用帧、区域工作栈、部分共享缓存和自定义内存回调不在估算内；完整缺口随每行快照的 `excluded` 输出。模型字段统计引用数，不估算 Z3 模型大小。

## solve-state 内存符号化模型（isarch）

`solve-state` 对符号内存的建模由环境变量 `ISLA_RISCV_MEMORY_MODEL` 控制：

* `array`（默认）：用 SMT 字节数组 `(Array (_ BitVec 64) (_ BitVec 8))` 建模
  内存（`src/isarch/memory_model.rs`）。同一条执行路径内同地址读写保持一致：
  读值逐字节等于数组内容（小端），符号写把数组逐字节 `Store` 后重定义为新
  常量；符号读写地址全域自由（见下方"语义分层"）。
* `fresh`：退回 `isla-lib` `Memory` 的默认行为，每次符号读新建独立的位向量
  变量，同地址读写之间没有一致性关系。

### 语义分层：内存层只管内容，可访问性交给模型 PMA/PMP

默认（W9 语义）**全符号化**：符号读写地址全域自由，读值/写效来自字节数组，
内存层不做任何可访问性判断。

* **Isla 内存层只管内容**：符号读写地址全域自由，读值/写效来自字节数组，
  内存层不做任何可访问性判断；
* **可访问性/trap 完全交给模型自身的 PMA/PMP**（PMA 地图：默认沿用 IR 固化
  的 `pma_regions`——ROM [0x1000,0x2000) 只读、MMIO [0x02000000,0x04000000)、
  RAM [0x80000000,0x100000000)；W10 起可经 `[[pma_regions]]` 配置替换，见
  下文专节）：可访问 → 正常访存（成功路径，带访存事件）；
  不可访问 → 访存 trap / access fault（`ret_val` 为异常类）。**fault 路径是
  合法且有价值的测试输出，不会被内存层抹掉**——两类路径在结果 JSON 中并存。

`[[memory_regions]]` 支持三种区域类型，语义各司其职：

| `region_type` | 语义 | 作用 |
| --- | --- | --- |
| `concrete` | 固定内容快照 | 具体地址命中时初值/读值来自快照，内容不进数组；沿用 `Memory` 的 `Concrete` 种类约定，不承诺作为统一可写 RAM |
| `symbolic` | **纯声明**元数据 | 只表示"这一段明确是 RAM、内容未知"（由字节数组提供内容），**不产生任何地址或内容约束**（W9 起降级为纯声明；W8 曾配合开关圈地址，该机制已删除） |
| `excluded` | **判死区域** | 声明"这一段不关心，遇到了是 unsat"，详见下节 |

`MemoryBuilder` 拒绝重叠区域（含判死区域之间、判死与 concrete/symbolic、
以及与内置 CLINT 的重叠），手工构造的重叠 `Region` 未纳入保证。

> 历史限制（W10 前版本适用，已被 `[[pma_regions]]` 修订）：曾认为"模型的
> PMA 地图固化在 IR，声明 sym_ram = [0x80000000,0x90000000) 只是模型 RAM
> 的子集，落在 [0x90000000,0x100000000) 的访问按模型 PMA 不 trap，要精确
> 边界需重新生成 IR"。W10 起用 `[[pma_regions]]` 把 `zpma_regions` 寄存器
> 替换为配置地图即可消除该限制，无需改 IR（见下节）。

### 判死区域：`region_type = "excluded"`

配置声明某些区域"**不关心**"：任何访问（读或写，判死对两者一视同仁）与
判死区域重叠——哪怕只有一个字节——该执行路径即判死（Unsat），不产生访存
事件：

* **符号地址**：数组内存模型回调追加 `NOT(与判死区域并集重叠)` 约束
  （`smt_excluded_constraint`，`isla-lib/src/memory.rs`），并沿用 W7 的
  "回调追加约束后立即 `check_sat`"机制——地址解进判死区域（含被路径既有
  断言如模型 PMA 分支钉进去）时立即以 `BadRead`/`BadWrite` 判死、尽早剪枝；
* **具体地址**：`Memory` 的具体地址分派识别判死区域，直接返回
  `BadRead`/`BadWrite`，不经 solver。

零判死区域 = 零约束零开销，与默认全符号化完全一致；concrete/symbolic
区域行为不受判死配置影响。判死语义是"路径过滤器"而非可访问性判断：判死
只删掉**落到这片区域**的路径，区域之外的 PMA trap/access fault 路径照常
与成功路径并存输出。

示例（`configs/riscv64_difftest_mem_excluded.toml`，把模型 PMA 的 MMIO 段
[0x02000000,0x04000000) 判死）：

```toml
[[memory_regions]]
name = "mmio_hole"
base = "0x02000000"
size = "0x02000000"          # [0x02000000, 0x04000000)
region_type = "excluded"

# mmio_hole 包住默认 CLINT [0x02000000,0x020c0000)，区域不允许重叠，须关闭：
clint_enabled = false
```

### 配置化 PMA 地图：`[[pma_regions]]`

PMA 的配置类型、别名、解析、校验、Sail IR 编码与符号 size 注入位于
`src/isarch/target/riscv/`，通用配置库不解释 PMA。
配置只使用顶层 `[[pma_regions]]`。注入地图时，IR 须包含 11 字段的 `PMA` record，旧 IR 的 10 字段布局会报错。
includes 中的 PMA 数组由后加载文件整体替换，不按 region 名合并。

同一张表内可选填 `atomic`、`atomic_support`、`backing`：

```toml
[[pma_regions]]
name = "ram"
base = "0x80000000"
size = "0x7ff80000000"
attr = "ram"
atomic = true
backing = "memory"
```

`atomic=false` 编码为 `AMONone`＋`RsrvNone`；`atomic=true` 未写明细时采用
`AMOArithmetic`，CAS 宽度必须另写。`atomic_support` 可取 `none`、`swap`、
`logical`、`arithmetic`、`cas_w`、`cas_d`、`cas_q`。各 CAS 等级包含经典 AMO，
并限制 CAS 最大宽度。`atomic=false` 与允许 AMO／reservation 的显式明细冲突时拒绝配置。
未写 `atomic` 和 `atomic_support` 的旧平台默认 `AMOCASQ`，保留其已启用 AMO 的
原接纳范围；指令译码仍负责检查扩展启用。新编码需要含 `PMA.atomic_support` 的新 IR。
`backing` 可省略或取 `memory`、`device_bus`、`denied`，只记录接线，
不注入 Sail 字段，也不据此过滤 testcase。旧别名的“别名底座→明细覆盖”顺序保持不变。
Sail 的 cacheable／coherent 执行效果仍有模型能力缺口。

Isla 的顺序 reservation 模型需用严格 IR 入口加
`--variable ISLA_RESERVATION=true` 生成。两个寄存器 `reservation_valid`（bool）和
`reservation_addr`（模型物理地址位宽）由 target 主动符号化并随样本导出／重放，
无需放入不支持 bool 的 `[symbolic_registers]`。默认按精确地址匹配；平台可在
`[const_primops]` 写 `sys_reservation_set_size = "64 : %i64"`，将匹配粒度设为
64 字节 block（香山配置采用此值）。大小必须为 1..4096 的二次幂，否则启动报错。
该模型不模拟其他 hart 的干扰或任意 SC 失败；其他后端默认仍使用外部 reservation
接口。香山 DRAM 采用 `atomic_support = "cas_q"`，MMIO 采用 `atomic = false`。配置与 IR 应配套使用。

以下 W10／W17 示例可直接使用。符号 size 输出仍为
`pma_regions.<name>.size`，路径缓存的 `pma_sizes` 和 schema 保持原格式。

把模型 PMA 地图写入 IR 顶层寄存器 `zpma_regions`（`%list(%struct zPMA_Region)`，
模型的 `zpmaCheck`/`zmatching_pma` 逐项遍历）——启动时按配置构造
list-of-records 值注入 `default_registers`，权限语义由同版模型 IR 执行。
region 布局与 IR record 对齐：**base+size（非 base+end）**；配置列表按 base
降序注入（与 IR 固化列表次序一致）。与 `[[memory_regions]]` 的关系是**正交
两层**：

| 层 | 配置 | 管什么 |
| --- | --- | --- |
| 内容层 | `[[memory_regions]]`（concrete/symbolic/excluded） | "存什么、哪些不关心"：字节数组内容、判死过滤 |
| 属性层 | `[[pma_regions]]` | "哪里可访问、属性、trap 边界"：模型 PMA 逻辑自身执行 |

字段：`base`、`size`（必填，size>0 且 base+size 不溢出）；属性二选一——
`attr` 别名，或明细字段（可覆盖别名/基线的个别位）：

| 字段 | 取值 | 无 attr 时的基线 |
| --- | --- | --- |
| `attr` | `"ram"` / `"rom"` / `"mmio"` / `"hole"` | — |
| `readable`/`writable`/`executable`/`cacheable`/`coherent`/`read_idempotent`/`write_idempotent`/`supports_cbo_zero`/`include_in_device_tree` | bool | 全 false，唯 `include_in_device_tree=true` |
| `misaligned` | `"no_fault"` / `"access_fault"` / `"alignment_fault"` | `no_fault` |
| `reservability` | `"eventual"` / `"non_eventual"` / `"none"` | `none` |
| `atomic` | bool | 未声明 |
| `atomic_support` | `none` / `swap` / `logical` / `arithmetic` / `cas_w` / `cas_d` / `cas_q` | 旧平台 `cas_q`；显式 atomic=true 时 `arithmetic`，false 时 `none` |
| `backing`（可选元数据） | `"memory"` / `"device_bus"` / `"denied"` | 未声明 |

注意 `supports_cbo_zero` 是单个 z（IR 里 `zsupports_cbo_zzero` 的双 z 是
Sail zencode）。别名映射（ram/mmio 镜像 IR 固化默认 region 属性）：

| attr | r/w/x | cacheable | idempotent(r/w) | cbo_zzero | misaligned | reservability | in_dev_tree |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `ram` | T/T/T | T | T/T | T | no_fault | eventual | T |
| `rom` | T/F/F | T | T/T | F | no_fault | none | F |
| `mmio` | T/T/F | F | F/F | F | alignment_fault | none | F |
| `hole` | F/F/F | F | F/F | F | no_fault | none | F |

自校验（对齐 MemoryBuilder 硬失败风格，isarch 不经过模型 `zcheck_mem_layout`，
排序/重叠须在配置解析做）：size=0、base+size 溢出、任意两区域重叠（与 TOML
书写顺序无关）都会在配置加载时报错退出；既无 `attr` 也无任何明细字段同样
报错。**未配置 `[[pma_regions]]` 时不注入任何值**，`zpma_regions` 沿用 IR
固化默认（ROM/MMIO/RAM 三段），行为与 W9 及之前逐项一致。

示例（`configs/riscv64_difftest_mem_excluded_pma.toml`，RAM-only 地图，
W14 起对齐重放 emu 实际有效 RAM [0x80000000,0x80000000000) 8TB）：

```toml
[[pma_regions]]
name = "ram"
base = "0x80000000"
size = "0x7FF80000000"        # [0x80000000, 0x80000000000)，=2^43-2^31
attr = "ram"
```

> **W14 修订注记**：W10 初版示例 size=0x10000000（[0x80000000,0x90000000)），
> 依据是"重放环境 DRAM 256MB（emu 默认）"。W13 对账证伪：所借用 emu
> （isla-xiangshanv2 @f86f50b83）源码 SoC.scala:335 `memRange`、
> Parameters.scala:568 `SimMemSize=8190GB "same as PMA (0x80000000,
> 0x80000000000)"，探针实测 0x90000000..0x1000000000 放行、0x80000000000
> 顶界 fault——**"DRAM 256MB"结论对该 emu 不适用**（该宏属 difftest csrc
> 侧），地图 size 以 SimMemSize/实测为准。语义后果：旧地图把 @0x90000000
> 等（8TB 内、256MB 外）的合法写判成 fault，与 emu 退休行为错位。
>
> **W15 勘误**：W13/W14 写下的 size=0x7FFF80000000（12 位十六进制）多一个
> F，base+size=2^47，实际地图成了 [0x80000000,2^47)（128TB），并非声称的
> 8TB 顶界——8TB 顶界对应 11 位值 0x7FF80000000（=SimMemSize 8190GiB=
> 2^43−2^31）。W14 报的"高址非单调 fault/放行"异常（如 2^47 fault 而
> 2^43+ε 放行）全因于此（当时 top_exact 等探针钉的是 2^47，被误读为
> 2^43）；对 Sail `range_subset` 环绕语义逐条手算，W15 复测全部探针
> （含 2^43±ε、2^44、2^46、2^47−1、2^63）实测与手算一致，Isla 求值无误。

配置后地图外的访存按 `zpmaCheck` 走 access-fault 路径而非成功路径；
写事件地址全部落入配置区域，成功与 fault 两类路径仍并存输出。

### PMA 边界符号化：`size = "symbolic"`（W17/S2）

把单个 region 的 `size` 声明为符号边界：注入时对 IR 字段 `zsizze` 声明
64 位符号常量，`zrange_subset` 的无符号比较随边界取值分叉——同一钉址
访存可同时产出"界内→Retire_Success+写事件"与"界外→AccessFault"两类
路径，各路径 JSON 的 pre-state 以 `pma_regions.<name>.size` 键输出该路径
模型下的边界具体值（未约束该符号的路径不输出，与 pre-state 过滤规则一致）。

```toml
[[pma_regions]]
name = "ram"
base = "0x80000000"          # base 保持具体（地图列表按 base 降序遍历）
size = "symbolic"            # 或具体十六进制（W10 行为不变）
size_bounds = ["0x1000", "0x80000000000"]   # 可选：闭区间取值域
attr = "ram"
```

- `size_bounds` 可省略，默认闭区间 `[0x1000, 0x80000000000]`（4KiB..
  2^43，上界锚定 W13 实测的 emu RAM 顶界），防全 64 位空间稀释求解。
- 自校验：`size_bounds` 必须二元/下界>0/下界≤上界/base+上界不溢出；
  具体尺寸搭配 `size_bounds` 报错。属性字段（attr 等）本期不做符号化。
- 重叠检查按符号域上界保守处理：任意模型取值下相邻 region 都不重叠。
- 注入时机与具体路径不同：符号常量必须活在本次求解的 solver 里（配置
  期无 solver），故不走 `default_registers`，而是在 solve-state 启动、
  checkpoint 之前把整张地图赋给执行帧的 `zpma_regions`（镜像符号 PMP
  的装配方式），取值域约束（bvule）对全部路径生效。
- 全具体配置（不含 `size = "symbolic"`）时走 W10 配置期注入，行为与
  既有版本逐项一致。

示例配置：`configs/riscv64_difftest_mem_excluded_pma_sym.toml`。

> **Oracle 提醒（S4 未来职责）**：符号边界路径输出的"地图假设"（某地址
> 在该模型的边界取值下界内/界外）与固定平台（emu 实际 RAM）重放的匹配，
> 属 pipeline 预分类/重放阶段的职责，本仓库当前不处理。

### 寄存器符号化：`[symbolic_registers]`（W21）

原则：**所有 CSR 原则上都应符号化，只有无探索意义的 bitfield 可钉死**。
`[registers.defaults]` 的具体值对 CSR 的效果是双重的：执行帧初值被钉死，
且 encdec/assembly 物化门（`try_get_assembly_*` 用独立 solver + 原始
寄存器表执行 `zencdec/zassembly`）读到的是这个具体值——这正是 G8 判定
的 FD 物化全灭根因（`mstatus=0x600` 令 `currentlyEnabled(Ext_Zcd)` 的
`mstatus[FS]≠0` 守卫具体假，C_FLD/C_FSD/C_FLDSP/C_FSDSP 已执行完的路径
被 encdec=None 整批丢弃）。

`[symbolic_registers]` 把 CSR 从 defaults 摘除、改挂符号声明，注入时机
镜像 W17 符号 PMA：solve-state 启动、`setup_pre_state` 之后、checkpoint
之前，对每个声明的 CSR 按其 IR 类型（`bits(w)` 或单 `bits(w)` 字段的
struct，如 mstatus `struct zMstatus { zbits: %bv64 }`，w≤64；枚举用 `allowed`）
复用或声明 solver 符号常量，附加配置约束，覆盖执行帧并同步 pre_state
记录（输出走 pre_state 主通道，模型值直接出现在 isa-state）。物化门则
按当前路径模型把符号 CSR 具象化后评估（`concretize_symbolic_csrs`），
守卫的真实性由路径模型承载。

```toml
[symbolic_registers]
satp = "symbolic"              # 字符串形式：整寄存器符号化，无位约束

[symbolic_registers.mstatus]   # 表形式：位级钉死 + 位组域 + 派生位等价
pin_mask  = "0x0000183C00000000"   # MBE(37)|SBE(36)|UXL(44:43)|SXL(35:34)
pin_value = "0x0000100800000000"   # 小端 + XLEN=64（UXL/SXL=0b10）
nonzero_groups = [[13, 14]]        # FS[14:13] != Off
derive_bit = { bit = 63, groups = [[14, 13], [10, 9], [16, 15]] }  # SD 派生
```

- `pin_mask/pin_value`：注入后断言 `(sym & mask) == value`，钉死位不产生
  探索分支。选择"符号后 Assert"而非"构造期混具体段（MixedBits）"的理由：
  `Val::Symbolic` 是执行器最普适的值形状（执行期 CSR 写回、subrange、
  比较路径零风险；MixedBits 在部分 primop 无显式臂且 primop 层本轮禁改），
  且与 W17（符号声明 + bvule 断言）机制同构。
- `nonzero_groups`：每组断言"组内位按位或 ≠ 0"。用于表达"该位组有探索
  意义的取值域"——solve-state 绕过 decode，clause execute 本体不读 FS，
  纯符号时模型任意值取 0 会让 encdec 守卫恒假；FS≠0 域约束是 decode
  守卫语义的最小复刻（FS=Off 的路径本就会被 encdec 物化门丢弃，合法）。
- `derive_bit`（W22）：派生位等价约束，**双向**断言
  `target 位 == OR(每组组内全 1)`——任一组全 1 则 target 必 1，target 为 1
  则必有某组全 1。用于只读镜像位：mstatus.SD ⇔ FS=Dirty ∨ VS=Dirty ∨
  XS=Dirty。W21 曾钉 SD=0，与 FS/VS/XS 可取 Dirty 矛盾；且重放侧 CSR 写
  经 WARL（IR `zlegalizze_mstatus`）按同一投影重算 SD，前态不自洽的模型值
  会被 emu 改写、重放不可比——派生等价保证模型值架构自洽。派生位与组内
  位不得与 pin_mask 重叠，派生位不得出现在组内（自引用退化）。
- 钉死位选择（mstatus/RV64）：MBE/SBE=大小端必须小端（模型与 emu 重放均
  LE）、UXL/SXL=64 位（W22：模型 XLEN 固定 64，其他取值是矛盾状态；编码同 misa.MXL，64 位=0b10）；SD 由
  derive_bit 派生（W22，原 W21 钉 0）；FS/VS/MPP/SPP/MPIE/MIE/SPIE/
  SIE/TVM/MXR/SUM/MPRV/TSR/TW/XS 等保持符号。
- 冲突硬失败（防歧义）：与 `[registers.defaults]` 同名（解析期）、与
  `[pmp]` 规则注入的 pmpcfg/pmpaddr（isarch_main 复查）、与 CLI
  `--prestate` 同名（启动期）；未知寄存器名（不在 symtab）解析期报错。
- 未声明任何符号 CSR 时全链路零开销（门直接用原寄存器表）。

验收（FD 恢复，W21）：`configs/riscv64_difftest_mem_excluded_pma_csr_sym.toml`
下 C_FLD/C_FLDSP 各 gen=32（24 AccessFault+8 Retire_Success）、
C_FSD/C_FSDSP 各 gen=24（16+8），与 G8 日志"已执行但被物化丢弃"的分布
逐项一致；isa-state 的 mstatus 模型值全部 FS≠0 且钉死位全 0。对照观察：
zSTORE（非 FD clause）新旧配置 gen=128（104 AF+24 RS）、fork 数 514、
耗时 6s 逐项一致——符号化声明对不读 FS 门的 clause 无分布影响。

W22 修订复验（SD 派生 + UXL/SXL=0b10）：FD 四 clause gen=20/20/15/15、
zSTORE gen=80，ME:RS 比例逐项保持（3:1/2:1/13:3）；隔离实验证明 SD 派生
对分布零影响（仅加派生时与 W21 逐项一致），缩量全部来自 UXL/SXL 钉死
折叠矛盾 XLEN 态（W21 样本 24 例中 15 例 SXL∈{00,01}）；全部模型值
SD/FS/UXL/SXL/MBE/SBE 自洽违例 0、物化 100%。见 W22 验收产物 RESULT.txt。

全 CSR 逐项审计（misa/satp/mcountinhibit/mcyclecfg/minstretcfg/
mtimecmp/stimecmp/PMP 族：符号化/部分钉死/保持钉死三档建议 + PMP 与
satp 两个两难）见 W21 验收产物目录中的 `csr-audit.md`（路径登记于
议题状态文档，见上仓 `agents/` 对应议题）。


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

通用符号探索使用 `solve-state --clause=LOAD` 或 `--clause=STORE`，不传 `--instruction-bits`，
也不固定通用寄存器的 `--prestate`。指令的寄存器索引、立即数等字段由原生接口建立符号变量；
`setup_pre_state` 已将 x1–x31 的初值全量符号化，无需额外声明某个通用寄存器。
`solve-state`（含 DAG 导出）和 `isla-execute-function` 缺省尝试自适应区域合并，并启用循环区域分析。用 `[execution_limits.path_merge] enabled = false` 或 `--no-path-merging` 显式关闭。通用探索省略分支、路径、回跳、比例及区域额度即不限。加载 workaround 时，其中显式设置的额度仍可生效。显式有限预算触发的截断或具体化会缩小探索范围。
区域合并步数、嵌套深度、片段数均缺省不限，`-1` 与省略等价。步数也可由 `--region-step-budget` 覆盖 TOML。[CLI 规范](specs/isarch-cli.md)
慢 SMT 查询可用 `--slow-query-dump-dir queries --slow-query-threshold 20s --slow-query-dump-limit 5` 导出完整公式与统计，默认关闭；用法和边界见 [CLI规范](specs/isarch-cli.md#慢-smt-查询导出)。
当符号下标引起算子重试拆分时，沿用求解器原生无偏的模型候选顺序，严禁强加任何确定性重试偏好；跨进程由判定阶段的标准语义识别。完整语法及边界见 [CLI 规范](specs/isarch-cli.md)。

### 值域 signposting：`[[value_hints]]`（P1）

solve-state 自由求解存在系统性**取值退化**（W24 campaign + B2/B3 归因）：
成功路径地址恒对齐（45/45）、基址退化 x0/低位、源数据初值全零/任意——
错位/边界类 bug（如 XiangShan #1574 错位 SC、#6486 发错数据）在生成层
不可见。`[[value_hints]]` 把"哪一类寄存器的取值域需要定向探索"声明为
配置，求解时按候选值分批钉值（机制 (b)：复用 fixed_prestate 注入通道，
E 线已证定向钉值有效），批间不共享假设、每批独立求解。

```toml
[[value_hints]]
target = "base"                          # 维度：base/data/vector_ctx
patterns = ["misaligned", "pma_boundary_pm1"]
clauses = ["zSTORE"]                     # 作用域，缺省全局

[[value_hints]]
target = "data"
patterns = ["nonzero_pattern"]
values = ["0x1234"]                      # 模式与显式数值可并存（并集）
```

- 维度类别（默认寄存器集合）：`base` → x1..x31（访存基址）；`data` →
  vr0..vr31 + f0..f31（向量/浮点源数据；标量源数据与基址同属 GPR，机制
  (b) 无法分开钉，钉 base 已顺带给标量源数据非零非恒等值）；`vector_ctx`
  → vl/vstart。
- 内置模式名（锚点从 concrete `[[pma_regions]]` 或 `[[memory_regions]]`
  非判死区域推导）：`pma_boundary_pm1`（各边界±1）、`misaligned`（锚定
  最低区域基址的奇偏移，对 2/4/8/16B 访问宽度全部错位）、`low_hole`
  （区域地图之下低位）、`aligned`（基址/+8/+16/+4KiB）、
  `nonzero_pattern`（0xA5 步进 / 0x00FF 掩码 / 全 1 极值三选，批内按
  寄存器序号 XOR 步进保持源间可区分——错源类 bug 签名依赖可区分源）、
  `vector_bounds`（vl ∈ {0,1,8,16,128} + vstart ∈ {0,1}；只支持
  vector_ctx 维度。VLMAX 相对值依赖 vtype，钉值机制只能钉常量，典型
  VLMAX 锚点 8/16/128 与边界 0/1 是其常量近似）。
- 调度：每个 clause 首批恒为**自由批**（保留无提示档对照，signposting
  不压缩纯符号路径），其后为作用域内全部候选批（按标签去重），批计数
  进日志（`solve_state: <clause> 求解批 i/n: <label>`）；产出合并写入
  同一 `output/<arch>_<clause>.json`，hint 批用例带 `value-hint` 标签
  字段（自由批不写该字段，无 hints 配置的 JSON 与既有逐项一致）。
- 硬失败（对齐 `[[pma_regions]]` 风格）：未知维度/模式名、空候选
  （patterns 与 values 全缺）、候选值超出寄存器宽度、hint 与
  `--prestate` 重复钉值寄存器、需要锚点的模式找不到任何具体区域。
- 已知局限（机制 (b) 固有，演进方向为 (a) 求解调度层按批追加
  `== 候选值` 约束）：基址与标量源数据同属 GPR 无法分开钉；
  VLMAX/VLMAX±1 这类依赖 vtype 的相对界值只能取常量近似。

### encdec 守卫过滤（P3）

solve-state 的求解域是模型的 `execute` 函数，而指令合法性由 encdec
映射的 `when` 守卫（如 `valid_load_encdec`）约束——两者域不一致时，
自由求解会选中 execute 域内合法但 encdec 域外的参数组合（B2 实证：
RV64 不存在的 `ldu` = `LOAD(is_unsigned=true, width=8)`，生成 16 条、
重放全死循环）。物化门已有的 `zencdec_forwards` 单查挡不住它：真实
物化环境中载荷的 `%i64` 字段以 64 位 Bits 形态从 model 取回（实测
`0x8000_0000_0000_0009` 一类未约束垃圾值），`when` 守卫对这种形态的
求值会放行；而 `zext_decode`（encdec 映射的 backwards 方向，守卫在
此方向正常生效）对同一编码正确译出 ILLEGAL。

旧 `gen` 的用例具体化阶段在 asm/encdec 之外增加译码回环。该检查只影响旧 `gen`，路径缓存和投影样本沿用先前保存的原路径约束。
`zencdec_forwards`
产出的编码经 `zext_decode`（16 位走 `zext_decode_compressed`）译回，
构造子与原指令一致才落盘；不一致（编码被守卫拒绝）丢弃该路径并计数
`encdec-guard-reject`（JSON 顶层 `skip` 字段 + SYM_EXEC 日志，零拒绝时
`skip` 不序列化、输出与既有逐字节一致）。回环译码自身执行出错按
"查不到不编造"丢弃路径并记诊断，不静默放行。

环境变量 `ISLA_RISCV_ALLOW_RESERVED_ENCODINGS`：

* `0` 或未设（默认）：过滤启用，非法编码变体（ldu 类）不进旧 `gen`。
* `1`：跳过回环校验，保留编码照常产出——用于故意测试保留编码的场景
  （如非法编码的译码/trap 行为对照）；
* 其他值硬失败（panic，与 `ISLA_RISCV_MEMORY_MODEL` 同风格）。

验收（zLOAD，pma 配置 600s 时间盒）：过滤开启 ldu 0 条（基线 16）、
`skip: {"encdec-guard-reject": 16}`，其余助记符分布与 (test-ins,
encdec) 逐项集合与无过滤基线完全一致；开关打开时 ldu 恢复产出。

### 钉死 PMP 寄存器：`[registers.defaults]`（W14）

solve-state 中未给默认值的寄存器初值为符号变量。PMP 族寄存器
（IR：`register zpmpcfg_n : %fvec(64, %struct zPmpcfg_ent)`、
`register zpmpaddr_n : %fvec(64, %bv64)`，注意是 fvec 族寄存器、
不存在独立 `pmpcfg0` 等符号）符号化时，`pmpCheck` 的"PMP 拒绝"分支
可满足，图内对齐写会产出假 AccessFault（W13：定向 92 fault/120 路径，
green 全量 107/2479）。

不能只钉 A=OFF：IR 里 `let sys_pmp_count = 16`（Sail `config
memory.pmp.count`，非 primop，`[const_primops]` 的 `sys_pmp_count=0`
是死配置），`pmpCheck` 循环结构性生效，全 OFF 空匹配后 U/S 态
fallthrough 必产 AccessFault（pmp_control.sail 循环尾部）。正确钉法＝
全 64 项 NAPOT-全1-RWX（entry0 匹配全地址空间且 RWX，pmpCheck 恒
None），与 emu 重放侧自配的 `pmpaddr0=-1/pmpcfg0=0x1f` 语义一致：

```toml
[registers.defaults]
# PMP 关闭态：NAPOT 全地址空间 RWX（cfg 字节 0x1f = L0|A=11|RWX）
"pmpcfg_n" = "[ { bits = 0x1f } ; 64 ]"
"pmpaddr_n" = "[ 0xffffffffffffffff ; 64 ]"
```

值语法：`[ v ; n ]` 复制向量（Val 解析器）；位向量字面量按十六进制
位数×4 定宽，`0x1f`=8bit、16 位十六进制=64bit，`plausible` 要求精确
位宽。验证口径：图内对齐写（如 sd@0x840b3200）重解为 Retire_Success，
地图外（<0x80000000 或 ≥8TB）仍全 fault。

零配置（未声明 `[[memory_regions]]`）的语义是彻底全符号化：符号读写的
地址全域自由、数组内容全部符号化，不隐式补任何默认区域。若需要声明常规
RAM 区域（如 difftest 重放兜底），两种显式方式二选一：

* 配置 `[[memory_regions]]` 的 `symbolic` 区域（纯声明，参考
  `configs/riscv64_difftest_mem.toml` 的 `sym_ram`）；
* 或设置环境变量 `ISLA_RISCV_DEFAULT_SYM_RAM=1`，在未配置任何 symbolic
  区域时自动补 `0x80000000` 起 256MB 的符号 RAM（与 `sym_ram` 对齐）。
  默认关闭——隐式区域会改变"零配置 = 全符号化"的设计语义，因此只在
  用户显式要求时生效。

路径结果 JSON（`output/<arch>_<clause>.json`）中的内存相关字段：

* `memory-events`：本路径的 ReadMem/WriteMem 访存事件，按**真实执行顺序**排列
  （轨迹本身是逆时间序，收集层已整体反转）。地址/数值使用最终求解模型
  具体化为 `N'hHEX` 字符串；必需分量求值失败时整例不进入 `gen`。
* `pre-memory` / `post-memory`：按事件顺序重放得到的稀疏内存快照，元素为
  `{address, bytes, value}` 连续段（段长不超过 8 字节，`value` 是段内字节按
  小端拼成位向量的十六进制）。规则：
  * `pre-memory`：每个被触碰字节在**首次被触碰时**的内容——首触是读则取该
    读值对应字节；首触是写则初值自由，`value` 为 null（不编造）。
  * `post-memory`：重放结束后的最终字节内容；只读未写的字节取最后一次读值
    （数组模型下与写数据一致）。
  * 地址、读值或写数据取值失败时整例进入 `diagnostics`，不输出不完整内存快照。

`WriteMem` 的 `value` 是返回布尔值，`data` 才是写入位串，`exclusive`
标明独占写。普通写发出事件即更新数组，与布尔值无关；独占写仅在布尔值
为 true 时更新，false 时不更新；结果未知时整例失败。
异常路径上的 `post-memory` 描述这些事件的重放结果，不单独证明硬件提交。

路径终值物化（最终 `check_sat` + 取模型）的两层策略（W6）：

* 若路径最后一次 `check_sat` 已返回 Sat 且其后没有新增断言，直接复用
  solver 中仍持有的那次模型，跳过重复求解（数组模型的读写约束是在最后
  一次 check 之后直接 Assert 的，重解代价可能远高于执行期查询）。
* 需要重解时，沿用路径剩余时间和 `--smt-timeout`。可在 `[execution_limits.solver]`
  显式设置正整数 `model_timeout_ms`，取适用时限中的最小值。超时在 `diagnostics`
  记录不完整路径，`summary.status` 为 `partial`。Z3 查询中断需要
  `smt-thread-interrupt` feature（`make solve-%` 默认启用）。

历史问题（W6/W7 已定位，W8 落定分层，W9 移除白名单机制）：配置显式
`symbolic` 区域（如 `riscv64_difftest_mem.toml` 的 `sym_ram`）且无条件
生成"地址圈进 Symbolic 并集"的区域地址约束时，约束链与模型内 PMA/PMP
路径约束联立会把带真实访存事件的完成路径判成 Unsat（根因：PMA 首析取
分支把地址钉进 ROM [0x1000,0x2000)，与 sym_ram OR 链不相交）。W8 曾以
`ISLA_RISCV_CONSTRAIN_ADDR_TO_REGIONS` 开关（定向重放档）承载该机制；
W9 按新语义整体删除该开关与白名单链——symbolic 区域降级为纯声明，需要
"路径过滤"的场景改用 excluded 判死区域（NOT 链 + W7 立即判死，
BadRead/BadWrite 尽早剪枝）。排查残留 Unsat 可设
`ISLA_RISCV_DUMP_UNSAT_DIR=<目录>`，被丢弃的 Unsat 完成路径会导出求解器
断言集（`<目录>/unsat_<clause>_t<tid>.smt2`）。

压缩指令（如 C_LD/C_SD）的 clause 返回 `ExecuteAs(转换后的指令)` 后，
`solve-state` 参照模型外层模式（`postlude/step.sail` 的
`ExecuteAs(other_inst) => execute(other_inst)`）继续执行转换后的指令：收集阶段
把（转换后的指令、该路径 solver 的 checkpoint）入队，本轮全部路径完成后由外层
循环统一用多线程池执行下一轮（转换出的 LOAD/STORE 自身会大量 fork，须并行；
嵌套或串行执行都会显著变慢）。续执行以 checkpoint 重放重建 Z3 会话，数组内存
模型的状态链（DefineConst 序列）随轨迹重放延续；调用帧用初始符号寄存器/初始
内存重建（模型中 ExecuteAs 仅由解码 clause 产生，返回前无访存/寄存器副作用），
访存事件进入同一条路径的轨迹并一起物化。

## Project structure

* __isla-lib__ Is a Rust library which contains the core symbolic
  execution engine and an API to interact with it.

* __isla-axiomatic__ Contains rust code to handle various aspects
  which are specific to checking axiomatic concurrency models on top
  of isla-lib, such as parsing litmus tests, analysing instruction
  footprints, and defining a high-level interface to run litmus tests.

* __isla-cat__ Is a translator from (a fragment of) the cat memory
  models used by herdtools into SMTLIB definitions. It has its own
  README [here](isla-cat/README.md).

* __isla-litmus__ Is an (optional) OCaml utility that maps the
  `.litmus` files that herdtools uses into a format we can read.

* __isla-sail__ Is an (optional) OCaml utility that maps Sail
  specifications into the IR we can symbolically execute.

* __web__ Contains a server and client for a web interface to the
  axiomatic concurrency tool

* __src__ Defines multiple small executable utilities based on
  isla-lib


## People

- [Alasdair Armstrong](http://alasdair.io/") (University of Cambridge)
- [Brian Campbell](http://homepages.inf.ed.ac.uk/bcampbe2/) (University of Edinburgh)
- [Ben Simner](https://www.cl.cam.ac.uk/~bs630/) (University of Cambridge)
- [Thibaut Perami](https://www.cst.cam.ac.uk/people/tp496) (University of Cambridge)
- [Peter Sewell](https://www.cl.cam.ac.uk/~pes20/) (University of Cambridge)

## Funding

This software was developed by the University of Cambridge Computer
Laboratory (Department of Computer Science and Technology), in part
under DARPA/AFRL contract FA8650-18-C-7809 ("CIFV"), in part funded by
EPSRC Programme Grant EP/K008528/1 "REMS: Rigorous Engineering for
Mainstream Systems", in part funded from the European Research Council
(ERC) under the European Union’s Horizon 2020 research and innovation
programme (grant agreement No 789108, "ELVER"), in part supported by
the UK Government Industrial Strategy Challenge Fund (ISCF) under the
Digital Security by Design (DSbD) Programme, to deliver a DSbDtech
enabled digital platform (grant 105694), in part funded by an Arm
iCASE doctoral studentship (18000005, Simner), and in part funded by
Google.

### 组合执行轨迹

`isarch solve-state` 支持三类可组合轨迹（构建时启用 `itrace`、`ftrace` 或 `btrace` feature）：

- `--itrace=FILE`：逐指令轨迹，指令来自实际执行的 IR。
- `--ftrace --trace-output=FILE`：函数调用和返回，复用 SMT Function 事件。
- `--btrace --trace-output=FILE`：全部静态条件分支清单，以及各路径实际经过的条件分支；包括没有产生新任务的确定分支。
- `--ftrace --btrace --trace-output=FILE`：只输出函数和分支，不保存普通逐指令记录。还需要指令时，使用 `--itrace=FILE --ftrace --btrace`。

组合共用同一个文件；同时指定 `--itrace` 与 `--trace-output` 时路径必须一致。多 clause 自动附加 clause 文件名后缀。路径签名、指令数量、执行函数集合、耗时和诊断是公共路径信息。`branch sites` 是包括未执行分支的静态清单；`branch_edge` 才表示实际经过的边，两者都使用运行时 IR 的函数/PC 坐标。路径签名不保证全局唯一，不能单凭它证明覆盖完整。

Make 入口默认关闭轨迹。例如 `make solve ALL=MRET THREADS=1 FTRACE=1 BTRACE=1`，追加 `ITRACE=1` 可同时输出逐指令记录。

三种工具在代码中平级隶属 `isla-lib/src/tracetool/`：`itrace.rs` 处理逐指令记录，`ftrace.rs` 投影函数事件，`btrace.rs` 处理静态分支清单和实际边。公共 `TraceOptions`、`TraceHandler`、`TracePerPath`、`TraceCompletedPath` 通过 `tracetool` 入口提供；路径组合、writer 和共享序列分别位于 `common.rs`、`writer.rs`、`sequence.rs`。执行器共用 `trace_path`，三种工具不各建一套 writer。

逐指令记录及摘要仍归 itrace 所有（`itrace::ItracePerInstr`、`itrace_records`），其他工具可以复用这些数据。公共 `TracePerPath` 组合各工具的记录，`TraceHandler` 统一提交和输出；复用不改变数据归属，各工具保留自己的采集入口。

### solve-state 的部分符号化初态

在 `-C` 指定的 ISA TOML 末尾添加，例如：

```toml
[initial_state]
x1 = 42
x2 = "?"
x3 = "x"
mstatus = "0b11_?????????"
fcsr = "0b000_?????"
```

`0b` 位模式从右向左对应 bit 0、bit 1……；`0/1` 固定对应位，`?` 和 `x` 都保留为稳定的符号位，`_` 仅用于分隔。模式可以短于寄存器宽度，未写出的高位继续符号化；超过寄存器宽度报错。上述 `mstatus` 只固定 bit 10:9，不解释这些位的架构含义。具体值支持非负整数和十进制／`0x` 字符串，例如 `"0xffffffffffffffff"`。整寄存器具体值将高位补零。

当前支持位向量寄存器及 Sail 的单字段位向量结构，向量寄存器按已有 `vlen` 定宽。配置中的寄存器会加入本次初态符号化和见证输出；不在 `[initial_state]` 中的寄存器继续沿用原流程。`registers.defaults` 仍用于初始化，但本配置在 solve-state 重新符号化之后施加约束。禁止配置 `x0` 或 `PC`。

`?` 和 `x` 目前求解语义相同，不增加关注度或输出过滤机制；同一位多次读取保持一致。执行语义仍可以约束这些符号位，完整见证输出仍会从最终模型取得具体值。

初态约束使用 `[constraints].initial`，复用 `[constraints].reset` 的 SMT 表达式解析器和寄存器／字段引用语法：

```toml
[symbolic_registers.cur_privilege]
allowed = ["Machine", "Supervisor", "User"]

[constraints]
initial = [
    "= ((_ extract 35 34) mstatus.bits) #b10",
    "= ((_ extract 33 32) mstatus.bits) #b10",
    "or (= ((_ extract 12 11) mstatus.bits) #b00) (= ((_ extract 12 11) mstatus.bits) #b01) (= ((_ extract 12 11) mstatus.bits) #b11)",
]
```

`initial` 默认为空。isarch 在普通寄存器、固定前态、符号寄存器和符号 PMA 全部注入后，
对执行寄存器中的同一组符号施加这些约束，再进行首次可满足性检查、编码预检和不适用判定。
初态矛盾沿用初态不可满足报错，不会标记为不适用。`reset` 仍只在模型调用寄存器复位时生效。
结构体字段须显式写出，例如 `mstatus.bits`。向量元素用从零开始的常量下标，例如
`pmpcfg_n[0].bits`。约束读取执行寄存器的当前初值，尚未初始化的寄存器会按 IR 类型建立符号值。
需要覆盖具体初值时，可用 `symbolic_registers` 声明。表达式也可读取已初始化的具体 Sail 顶层
`let`，例如 `sys_pmp_grain` 的 `%i64` 值在 SMT 表达式中使用 64 位位向量表示。

`configs/riscv64*.toml` 为本批模型声明 S/U 可用、H 不可用，以及 VLEN=128、ELEN=64 下的
`vtype`／`vl` 普通域与 vill 域；每条规则的注释给出 Sail 源位置。换模型或更改静态参数时须同步配置，
isarch 不再探测模型扩展能力或内置这些合法值。`domain-manifest` 只记录配置来源和声明数量。
编码／译码映射名（如 `encdec_forwards`）的配置迁移登记为后续工作。

isarch 在执行前检查正常／压缩编码映射。只有当前配置、初态和输入约束下的合法编码域可证为空时，才输出 `summary.status = "not-applicable"` 和 `reason = "no-encoding-in-current-config"`；该结论仅适用于本次配置和输入域，不表示这个 clause 在所有环境都不适用。前态自身矛盾、求解 Unknown、超时和模型异常均报错。RISC-V 平台熵接口的无函数体声明仅由 isarch 接入，每次调用声明新的自由 16 位值；模型已有函数体继续执行原实现。

### 探索期间的求解器超时

线程中断构建下，isarch 和 `make solve-*` 缺省不设单次 Z3 调用限时。需要时显式传 `--smt-timeout`，Make 对应 `SMT_TIMEOUT`。

探索路径遇到 Z3 未判定、超时或资源耗尽时缺省立即 panic，isarch 返回非零。诊断列出 IR 函数、PC、Sail 位置、查询用途、耗时、限额和路径深度。可以用 `[execution_limits.solver] on_unknown = "dead"` 或 `--solver-on-unknown=dead` 显式丢弃受影响的路径并继续。`error` 已删除，原配置请改用 `panic`。

逐路径 `--timeout` 缺省也在最终路径到限时 panic。需要保留旧的到限记录并继续探索时，设置 `[execution_limits] on_path_timeout = "dead"` 或 `--on-path-timeout=dead`。区域尝试到限或整体查询无法判定时，执行器撤销推演，让普通分叉重新判定。区域拒绝分别记录有限域推导不足、模式限制、路径超时，以及 `SpeculativeRejectReason::UnknownZ3`、`SpeculativeRejectReason::Z3Timeout`、`SpeculativeRejectReason::Z3ResourceExhausted` 三类 Z3 查询结果。嵌套区域可按原因保留外层两个片段，例如 `--partial-commit-z3-resource-exhausted=true` 仅处理 Z3 资源耗尽。[配置示例](specs/isarch-cli.md#探索路径的限时与求解失败)

显式丢弃真实求解失败的路径时，isarch 收尾报告首个 Sail 位置和用途，返回 **66**，在运行摘要和路径缓存 manifest 写入 `valid=false`、`invalid_reasons` 及丢弃记录。judge、`--check-samples` 和 fuzz 拒绝加载该缓存。程序外限、信号、资源失败及样本验收查询沿用各自处理。

### 求解策略

直接运行 `isarch` 时，不传 `--tastic` 使用 Z3 的 `default` 策略；也可显式选择
`--tastic qffp`、`--tastic qfaufbv` 或 `--tastic smt`。策略仍需通过当前 Z3 的随机种子参数能力检查。
本工作区链接的官方 Z3 已包含浮点与枚举组合的策略修复，`default` 和显式 `qffp` 均可使用；
仅更换 PATH 中的 `z3` 不会更换 Isla 实际链接的共享库。

`scripts/run.mk` 为 `ALL` 中各 Clause 写明策略：非访存浮点 Clause 使用 `qffp`，其余使用 `qfaufbv`。
`make solve-FLEQ_S` 会显式传 `--tastic qffp`，`make solve-MRET`、`make solve-LOAD` 传 `--tastic qfaufbv`。
可用 `make solve-FLEQ_S TASTIC=smt` 临时覆盖，未新增缺少策略的报错规则。

### 本工作区的官方 Z3 链接版本

`make build-isarch` 和 `make solve-*` 默认使用用户前缀
`~/.local/opt/z3-official-d6c9b4fbb` 中的官方 Z3，源码提交为
`d6c9b4fbb31cb76e35cc325dd7e64b7c26c7d70f`（版本 5.4.0.0）。所有 Isla 程序首次创建 Z3 上下文时检查运行时版本，
低于 5.4.0.0 会 panic，并报告实际版本和最低版本。需先将该官方构建安装到此前缀，
或用 `make build-isarch Z3_PREFIX=/path/to/installed/z3` 指定实际安装位置。
Cargo 构建脚本同时设置链接搜索路径和运行时 RUNPATH；直接检查 `target/release/isarch --version`
可确认实际加载版本。CLI 的默认策略和 Make 的各 Clause 策略保持独立。

### 指令 JSON 的三种表示

`solve-state` 每条记录保留 `test-ins`（助记符）和 `test-ins-encdec`（原定宽编码），
并增加 `instruction-representations`：`mnemonic`、`encoding.bits`（精确二进制位串）、
`encoding.hex`、`encoding.bytes-le`（按内存顺序的小端字节）及 `insn.text`（精确 `.insn`）。
例如编码 `32'hee1750d7` 对应 `.insn 4, 0xee1750d7`、字节 `d75017ee`。
16/32位完整编码的 `status` 为 `complete`；缺失、含未具体化位或未支持位宽明确标为 `incomplete`。

助记符保留模型给出的文本。非法 BF16 寄存器布局可能被 Clang 拒绝，
此时可用精确 `.insn` 或 `encoding.bytes-le` 生成的 `.byte` 保留原指令；
机器码能汇编并不代表它在模型中合法退休，仍须检查 `ret_val`。
`ExecuteAs` 是中间执行结果；生成器继续执行其载荷后才输出最终返回值和寄存器后态，
记录中的编码和助记符仍属于原请求指令。

### 分开探索与类枚举（全符号实验入口）

`--path-cache-write <新目录> --path-cache-only solve-state --clause=<clause>` 只保存完成路径的符号 DAG、merge 守卫及执行摘要，不生成具体样例或枚举类。可选快档事实全部记为未证明，完整 judge 仍使用原求解。用 `--path-cache-read` 配合样本输出或 fuzz 入口可在后续独立枚举。启用投影枚举后，`class_cap` 与 `path_cap` 缺省均不限，`sample_stride` 缺省为 1。缓存仍受原错误摘要约束，partial 不能当完整探索。异常和未完成路径保留原摘要，不被改写为正常后态。

单 binary 后端且 `sample_stride=1` 时使用 schema 2 流式落盘，`max_output_bytes` 缺省不限。显式字节限额和同名 `.stop` 文件的停止原因写入汇总。预测缺省精确计数，显式设置 `predict_probes` 和 `predict_domain_cap` 后可使用近似探测。配置及代表输出见 [投影枚举与样本输出](specs/isarch-cli.md#投影枚举与样本输出)。


路径缓存使用 schema 7，支持带守卫的不同位宽值及错误叶共享前缀。每份前缀随首次引用它的段保存，后续段引用该段号。schema 4–6 的 JSON 和二进制仍可读取。fork ID 为 64 位。schema 3 的 JSON 可用 `--path-cache-encoding=json` 读取，须省略 `--path-cache-crosscheck`。schema 3 的二进制及 schema 1/2 需要重新生成。每条路径和导出的样本都带 `terminal`：`Normal` 的 `result` 是正常返回值；`SailException { throw_location }` 的 `result` 是模型异常值。后者保存原约束及异常发生时的状态，能由 judge／corpus 重新认证，不表示正常指令退休。没有明确 Sail 异常的 Poison、执行器错误及求解失败仍按失败统计。

### 分段合并的可选配置

分段去重线的候选及诊断使用 `[execution_limits.path_merge]` 的功能字段、其 `diagnostics` 子表或对应 CLI 参数。下例的两个开关缺省关闭。布尔参数使用 `=true`／`=false`，CLI 覆盖 TOML。例如：

```toml
[execution_limits.path_merge]
defer_exit_check = true
witness_eval = true
```

运行时加 `--region-progress=true` 可打开进度诊断，加 `--region-defer-exit-check=false` 可覆盖上述候选配置。完整字段、导出目录约束与 CLI 对照见 [isarch CLI](specs/isarch-cli.md#分段合并候选与诊断配置)。原分支新增的功能／诊断环境变量已移除。

区域合并默认用守卫保留不同的具体字符串和机器整数。字符串相等比较直接生成符号布尔值，需要具体操作数的指令按守卫重试。可用 `--merge-concrete-values=false` 或在 `[execution_limits.path_merge]` 设置 `merge_concrete_values = false` 关闭。

精确有限域识别默认开启，只在长度、索引等消费者需要具体值时枚举。已确认的候选可以直接复用，有穷上界内的每个候选仍受完整路径约束。结构层不能确定上界时，有 SMT 的执行沿用模型枚举，无 SMT 的执行报告缺少具体值。候选数量没有隐式上限。可用 `--finite-domain-enumeration=false` 或在 `[execution_limits.path_merge]` 设置 `finite_domain_enumeration = false` 关闭。旧字段 `finite_domain_max` 会产生配置错误。

对可由候选赋值求出布尔常量的断言，默认使用 Isla 直接求值。无法判定时沿用 Z3 化简。可在 `[execution_limits.path_merge]` 设置 `finite_domain_ground_eval = false` 关闭直接求值。

在 `[execution_limits.path_merge]` 中，符号标量统一具体化（`symbolic_scalar_resolver`）、扩展循环逐轮折叠（`loop_fold_shapes`）和历史释放（`prefix_compact`）默认开启。各项可在 TOML 中独立设为 `false`，也可通过对应 CLI 参数关闭。符号标量统一具体化允许延后区域把读长范围交给出口证明。[循环配置](specs/isarch-cli.md#分段合并候选与诊断配置) · [标量具体化配置](specs/isarch-cli.md#区域合并具体值)

延后区域复用在共同前缀得到的标量候选上界。 [标量具体化配置](specs/isarch-cli.md#区域合并具体值)

`partial_commit_prefix` 和九个部分提交原因开关默认开启。在允许的切点可保留已认证的子合并，从拒绝指令继续执行。可用 `--partial-commit-prefix=false` 关闭已认证前缀的恢复。[前缀固化配置](specs/isarch-cli.md#探索路径的限时与求解失败)

在 `[execution_limits.path_merge]` 中，`arms_as_tasks` 缺省为 `false`，设为 `true` 可尝试并行执行区域 B 臂。`[execution_limits.path_merge.parallel]` 的 `min_arm_instructions` 缺省为 32，按区域中的 IR 指令和直接被调函数的指令数估算。设为 0 可取消指令数门槛。`arm_cost_ratio_percent` 缺省为 200。每个函数的区域入口 PC 先串行取样，预计 B 正文 CPU 大于入口与 A 导入开销的 2 倍时才尝试派发。两个门槛均设为 0 可强制尝试并行。任务规模过小或没有可用线程时，当前执行线程继续处理。

`[execution_limits.path_merge.parallel].min_error_leaves` 设置根错误叶并行认证的最小叶数。缺省为 `isize::MAX`（64 位平台为 `9223372036854775807`），实际走串行认证。两轮本机 LOAD（`-T 64`、600 秒）中，P-G 开启后用串行认证，相对关闭 P-G 的 CPU 比值由 1.19–1.20 降至 1.00–1.02，`translateDataAddr@6` 成功根分别增加 1 个和 2 个。开启 `arms_as_tasks` 后，可显式设 `min_error_leaves = 64`，在求解配置支持且有空闲线程时对达到阈值的根并行认证。

纯包装调用后的定长汇合默认开启。使用 `--width-closed-continuation=false`，或在 `[execution_limits.path_merge]` 设置 `width_closed_continuation = false` 可关闭。执行器保留各臂位宽，在变长局部值用完或收束为定长后汇合。指令需要访问寄存器、内存，或生成模型事件时，延续在该指令前结束。

Jump 的条件恒值折叠默认开启，可用 `--prune-constant-branches=false` 或在 `[execution_limits.path_merge]` 设置 `prune_constant_branches = false` 关闭。求值后，执行器先用表达式结构和已启用的有限域前缀识别恒真／恒假，再作分支限制决策。能判定时只执行可达侧，未知时沿用原规则。不查询 SMT、不取模型，也不重复求值 IR；普通执行、defer、跳过分支检查及无 SMT 均适用。启用执行统计时，`folded_true_conditions`／`folded_false_conditions` 记录包括回滚尝试在内的折叠次数。

区域合并默认在实际到达时检查普通被调函数的传递 `SpeculativeRejectReason::StateEffect`。直接原语仍在执行前检查，`SpeculativeRejectReason::CalleeStateWrite` 和未实现 extern 仍拒绝。可用 `--defer-call-effect-checks=false` 或在 `[execution_limits.path_merge]` 设置 `defer_call_effect_checks = false` 关闭。

延迟 Z3 作用域使用 `lazy_z3_scope = true` 或 `--region-lazy-z3-scope=true`，默认关闭；只有同时启用 `defer_exit_check` 且正在 defer 推演内才生效，未启用 defer 时静默无效。它延迟临时条件的 Z3 push/pop，实际查询仍使用完整条件，不再读取 `ISLA_REGION_LAZY_Z3_SCOPE`。开启后可能占用更多内存：历史 STORE 两分钟探针峰值约 10.4 GiB（关闭侧约 8.9 GiB），PMP=2 的有限 judge 曾达约 68.8 GiB，62 GiB 上限不足；这些是特定窗口的测量，不是内存上界。

区域嵌套和片段数均缺省不限，显式 `-1` 与省略等价。有限深度对照可用 `[execution_limits.path_merge] max_merge_depth = 16` 或 `--region-max-merge-depth=16`。`--merge-diagnostics=summary|detail` 输出每次区域尝试的累计深度分布与最大深度。保存点深度不限，调用深度另计。正整数 `max_fragments` 限制每次根区域尝试因局部汇合失败保留的片段，超限计为 `SpeculativeRejectReason::FragmentLimit`，后续可走普通分叉。

`defer_range_proofs` 和 `defer_ctor_checks` 默认开启。进入延后推演时，仍需证明的范围和构造子标签条件登记为出口义务。比如五位符号值零扩展后减一，取值范围是 `[-1, 30]`，窄化到 i64 无需查询或登记义务。有 SMT 时，出口在原到达域下检查反例，未获 UNSAT 的区域会回滚。无 SMT 时沿用义务登记流程，候选仍未认证。可在 `[execution_limits.path_merge]` 中设为 `false`，也可用 `--region-defer-range-proofs=false` 或 `--region-defer-ctor-checks=false` 覆盖。

局部未初始化槽位和 Poison 载荷的消除默认开启，可用 `--merge-poison-slots=false` 或在 `[execution_limits.path_merge]` 设置 `merge_poison_slots = false` 关闭。普通局部槽的默认初始化结果为 Poison，且静态证明旧内容不会被读取时，才跳过合并。可正常初始化的槽保留带守卫的值。联合载荷须先证明不活动，且后续读取必须受标签检查保护。返回值、地址被引用的槽位、全局状态和其余活跃槽沿用原合并规则。
### 无 SMT 候选 DAG 实验

以下开关默认关闭，供定位求解成本使用。它们不修改 Sail 模型或区域步数预算。

- `--skip-branch-checks`：符号分支两臂都作为候选，保留完整守卫，不登记为已证明 SAT；其它查询照常。
- `--skip-bool-proofs`：停止可选布尔恒值证明，保留符号表达式；必需安全查询照常。
- `--no-smt`：仅支持 `solve-state --path-cache-only --path-cache-write <新目录>`，停止所有 check。必需检查先做结构化推理，未证明时加入显式安全前提并计入 `assumed_safe_checks`；无法取得执行所需具体值的路径按原因及源码位置终止。
- `--no-smt --no-smt-keep-bool-proofs`：第三种实验，只恢复可选布尔恒值证明，包括 defer 内的该类查询。分支、区域臂／出口、断言、终态及必需 General／RangeProof 的真实查询仍关闭；不能再指定 `--skip-bool-proofs`。

全局模式仍使用 Z3 的 AST 构造、化简及作用域操作。`--memory-stats` 附带输出 `no_smt_summary`，逐位置列出结构证明、假定安全和未验证断言计数；无法继续的路径另输出 `no_smt_terminated_path`。这两种全局模式的产物都是 `uncertified`，探索摘要保持 partial，manifest 不写 complete，不能直接用普通缓存读回入口生成样例或开始 fuzz。终态计数包括不可行候选，不能作为已认证覆盖数。

这些开关也可放在 `[execution_limits.solver]`：`skip_branch_checks`、`skip_bool_proofs`、`no_smt`、`no_smt_keep_bool_proofs`，默认均为 `false`。CLI 保留上述裸 flag，并支持 `--no-smt=false` 等显式布尔值覆盖 TOML。不读取对应环境变量。

```toml
[execution_limits.solver]
no_smt = true
# 可选第三种：no_smt_keep_bool_proofs = true
```


### 平铺合并实验策略

在 `[execution_limits.path_merge]` 中，`strategy = "recursive" | "flat"` 选择就绪片段的栈或 FIFO 队列。缺省为 `recursive`。两者共用区域准入、汇合、循环和出口检查。CLI 使用 `--merge-strategy` 覆盖此字段。

`ordered_events` 缺省为 `false`，CLI 使用 `--ordered-events=true|false`。无序时，区域臂读取本臂最新的寄存器和变量值，前态读足迹按寄存器与字段合并。若需要保留寄存器访问偏序，可显式设为 `true`。两种策略都使用此配置。

区域步数、嵌套深度与片段数缺省不限。循环的可配置步数预算及切段规则由两个组织者共用。旧 `[execution_limits]` 下的策略字段和旧 `region_options` 配置位置报错。

缺省启用三条通用等价改写 `data-ite-eq`、`mask-and` 和 `sign-bound`。可用 `--bv-rewrite=mask-and,sign-bound` 选择规则，或用 `--bv-rewrite=false` 关闭。TOML 在 `[execution_limits.solver]` 下接受 `bv_rewrite = true`、`false` 或规则名列表，空列表也可关闭。CLI 的显式值覆盖 TOML。加 `--memory-stats` 可查看进程累计命中次数。
