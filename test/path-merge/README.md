# 路径合并场景测试

[scenarios/](scenarios/) 按功能分子目录，各目录内每个 `.sail` 文件定义一个独立场景。文件开头的 Sail 注释是 TOML 元数据，下面是可编译的 Sail。用同名的 `.off.shape` 和 `.shape` 分别登记关闭合并与开启合并的守卫形状。这些场景复用 property 的 Sail 插件、`--expect-paths`、`--dump-paths` 和 [守卫检查器](../property/include/check_paths.rb)。既有内层合并用例、原命令和设计依据见 [内层合并验收](../property/README-nested-merge.md)及[骨架审核](REVIEW.md)。

## 运行

从上层目录运行。需要 Python 3.11+、Ruby、Sail 和官方 Z3。Make 构建 Sail 插件和两种位宽的 property 程序。缺省把结果写入 Isla 工作树的 `output/path-merge-scenarios/`。

```sh
make -C isla test-path-merge
make -C isla test-path-merge PATH_MERGE_FILTER='^(load-same|load-address|load-conditional|four-register-reads)$' \
  PATH_MERGE_OUTPUT_DIR="$PWD/isla/output/path-merge-event-guards"
```

Make 用 `--bitvector both` 运行 B64 和 B129，将 `PATH_MERGE_FILTER` 透传给 `--path-merge-filter`，匹配不含后缀的场景文件名。直接调用 `python3 test/path-merge/run_scenarios.py` 时缺省运行 B64，可用 `--bitvector 129` 单选 B129。`--scenarios-dir` 可指定包含功能分组子目录的独立场景目录，`--plugin` 可指定已构建的兼容插件。每次 property 执行固定 `-T 2`。`--timeout` 给每条外部命令设墙钟外限，缺省为 30 秒。

每个场景编译一次 IR，再以通用缺省（`default`）和长跑配置（`long`）各运行 `off`、`recursive` 和 `flat`。长跑配置沿用 STORE 长跑的十项部分提交选项与 `arm_error_leaf`、`defer_exit_check`、`lazy_z3_scope`、`witness_eval`，四项策略在通用配置中缺省关闭。两套配置都继承代码缺省的 `width_closed_continuation=true`。场景的 `path_merge` 表逐项覆盖配置。译址结果场景显式选择即时认证，以复验位宽断言和译址出口的汇合。 [长跑配置](long.toml) · [通用缺省](../../isla-lib/src/config/path_merge.rs) · [译址结果](scenarios/width/translate-result.sail)

| 有效选项 | property B64 | property B129 | isarch `solve-state` 符号 DAG |
| --- | --- | --- | --- |
| 路径合并的启用来源 | 运行器逐模式写入 `enabled`，入口也接受 `--path-merging` | 同 B64 | 缺省开启，可由配置、命令行和局部规则控制 |
| `region_loop_analysis` | 跟随合并开关 | 同 B64 | 跟随合并开关 |
| `region_global_state` | 库缺省 `false` | 同 B64 | 跟随合并开关，参与区域访问记录初始化 |
| 求解器选项 | 从配置复制 `incremental_choice_dag`、`coi_query_slicing`；其余采用求解器缺省 | 同 B64 | 应用完整的求解配置，含未知结果策略、无 SMT、有限域和位向量改写 |
| 断言与过滤 | 缺省悲观断言；夹具采用 plain 配置，按场景导出失败断言或未捕获异常 | 同 B64 | 乐观断言；按配置过滤模式匹配失败和指定模型异常，可应用函数或源码范围规则 |
| 顺序 RAM | 由场景 `sequential_ram` 启用 64 位地址的顺序数组；安装参数中的独占写选项为 `false` | 同 B64 | 在构造出的初始内存上缺省安装顺序数组，独占写选项为 `true`；`ISLA_RISCV_MEMORY_MODEL=fresh` 关闭数组 |

入口设置和区域初始化见源码。 [property B64](../../src/property.rs) · [property B129](../../src/property129.rs) · [路径收集与 RAM](../../src/property/paths.rs) · [isarch 求解配置](../../src/isarch_main.rs) · [符号 DAG 执行限额](../../isla-lib/src/executor/execution_limits.rs) · [区域访问记录](../../isla-lib/src/executor/region_merge.rs) · [isarch 顺序内存](../../src/isarch/memory_model.rs)

纯 JSON 夹具可用同一个 Z3 运行，无需编译 Sail 或 property。

```sh
python3 -m unittest discover -s test/path-merge
```

[按层级计算掩码](scenarios/values/symbolic-level-mask.sail) 在三种合并模式下均要求一条完成路径，并逐一检查四种输入层级的掩码结果。[观察抽象原语的变长实参](scenarios/values/symbolic-bitwidth-abstract.sail) 将同一个掩码传给抽象原语，抽象事件只保存已具体化位宽的实参，四种位宽各需一条完成路径。

## 新增场景

用 `value-concrete-diff-bits.sail` 的 [完整样例](scenarios/values/value-concrete-diff-bits.sail) 起步。按功能选择子目录，使用全局唯一的短英文名，小写词之间用连字符。源码通常 5–20 行，使用 Sail 标准库和 property 的共用配置。

1. 把输入位写到专用寄存器。在 TOML 的 `inputs` 中按位宽登记这些寄存器。符号条件和影响观测的自由选择都应有对应输入。场景会穷举登记的有限输入域，通常只需几位。
2. 在 `prop` 中执行候选代码，把它的返回值写入 `out_value`，再返回布尔性质。可以用无分叉的独立规格校验候选返回值。复合值在 Sail 里投影成可区别各结果的整数、布尔值或位向量。把要比较的后态寄存器写入 `registers`。这些寄存器在每条完成路径上都应已初始化。
3. 对照 Sail 分支和输入限制写出路径分组。若某模式的完成路径数大于 1 且小于登记的输入域大小，必须为该模式提供形状文件。off 使用 `.off.shape`，recursive 和 flat 共用 `.shape`。先用 `(declare-const path_x (_ BitVec 1))` 声明观测输入，再为每条期望路径写一行谓词，排列不限。形状规格也包含导出的错误终态，完成路径数单独计算。省略形状文件且期望完成路径数等于正常输入数时，运行器核对每个正常输入各占一条完成路径，已登记的错误终态另行核对。 [透明异常包装的 off 形状](scenarios/control/transparent-exception-wrapper.off.shape) · [透明异常包装的合并形状](scenarios/control/transparent-exception-wrapper.shape)
4. 从 Sail 推出每个输入的返回值、所选寄存器的后态和访存序列，并用 `expected_outcomes` 核对。涉及读操作时使用 `accesses`，登记读写、地址、字节数和数据。可在同一列表中登记寄存器读写和抽象原语。场景期望与各模式对照共用下表的事件顺序规则。 [单臂读取的逐输入结果](scenarios/state-events/load-conditional.sail)

| 字段 | 意义及默认值 |
| --- | --- |
| `id`、`group` | 分别来自文件名（不含后缀）和直接上级目录名。显式填写时须一致。 |
| `title`、`intent` | 审阅标题和一句话能力要求。默认使用场景名和通用说明，新增用例宜写具体要求。 |
| `inputs` | 观测寄存器名到正位宽的表。默认 `{}`，即没有外部输入。 |
| `observe`、`registers` | 候选返回值寄存器默认 `out_value`。其他后态寄存器默认空列表。 |
| `assertion_inputs` | 失败断言应覆盖的完整输入取值列表。每个取值按 `inputs` 的顺序填写。省略时沿用普通性质判定。 |
| `expect_paths_unmerged`、`expect_paths_merged` | 关闭合并和开启合并的可满足完成路径数。两项均须显式填写，`symbolic_loop_report` 场景例外。 |
| `must_merge`、`must_not_merge` | 应该合并或分开保留的语义原因。都默认留空，部分分组可同时填两项。 |
| `modes` | 默认 `["off", "recursive", "flat"]`，三种都运行。 |
| `ordered_events` | 默认 `false`。`path_merge.ordered_events` 优先于场景顶层字段，执行器和判据共用同一有效值。为 `true` 时要求合并器保留次序，判据比较完整的事件交错，并优先于 `ordered_memory_events`。为 `false` 时，寄存器读写按读写种类、名字、字段路径和值计数，其余事件按 `ordered_memory_events` 的规则比较。 |
| `ordered_memory_events` | 默认 `true`，保留访存与抽象调用的顺序。两个开关均为 `false` 时，以每次抽象调用为边界，分别比较每段访存的多重集合。抽象调用的次序和每笔访存所属的段均参与比较。 |
| `register_reads` | 寄存器名到预期读次数的表，默认空表。对每条路径的每个可达输入检查所列寄存器的生效读次数，并与 off 比较字段路径和读值。 |
| `sequential_ram` | 开启顺序 RAM，关闭合并时也用同一数组模型。缺省关闭。 |
| `initialized_registers` | 比较所列寄存器的逐输入初始化位。也可在 `expected_outcomes` 的每个输入行写 `initialized = { R = false }`，运行器会自动观测该寄存器，无需读取其值。 |
| `assertion_failures` | 断言失败对应的完整输入列表，顺序与 `inputs` 相同。失败叶独立导出，完成路径计数只统计正常返回。 |
| `reverse_region_ready` | 另用同一份 IR 逆序选择每次同时就绪的片段，比较守卫划分和观测。缺省关闭。 |
| `merge_concrete_values` | 省略时使用执行器缺省值。内层不兼容和最少路径场景显式关闭，保留不同字符串造成的状态不兼容。 |
| `expect_local_rejection` | 递归和平铺模式均须观察到指定枚举原因的内层区域拒绝。通过 property 共用的 `--merge-diagnostics detail` 读取拒绝诊断。 |
| `expect_rejections` | 在合并模式核对拒绝次数，按 `rejection_id` 去重。每项填写 `reason` 和 `count`，正次数还须填写 `function` 和 `pc`。可指定 `subreason`、诊断 `stage`、`handling` 或 `profile`。省略站点的零次数断言覆盖该个原因在整个场景的出现次数。处理方式可匹配根区域的结果（如 `rejected`）或日志事件（如 `partial_commit_prefix`）。 |
| `expect_root_rejections` | 在合并模式核对整根区域被拒绝、退回普通执行的次数。运行器要求最终诊断快照，并配对根区域的起始与终结记录。执行计数确认没有区域尝试时，根区域拒绝次数为零。仅终结结果为 `rejected` 的尝试计数。 |
| `expect_prefix_rejection` | 支持 `UnknownDeferredMode`。递归和平铺都启用延后检查和前缀提交，验证指定拒绝后的固化诊断、完成路径中的合并记录及失败点之前的区域运行次数。 |
| `expect_native_checks` | 在 recursive 和 flat 中核对指定源码行的原生 Z3 查询次数。填写从 1 开始的 `line` 和非负 `count`。运行器开启查询诊断，并要求记录完整。 |
| `path_merge` | 逐项覆盖两套配置的标量选项。`enabled` 和 `strategy` 由运行模式指定。 |
| `const_primops` | 原语名到 Isla 值字符串的表，写入顶层 `[const_primops]`。 |
| `expected_outcomes` | 按 `inputs` 顺序枚举全部有限输入，逐项指定输出、后态寄存器值和 `accesses` 或 `writes`。访存需给出十六进制地址、字节数和十六进制数据，`accesses` 还须逐笔指定 `operation`（`read` 或 `write`）。`writes` 简写核对全部生效写入，两侧应用同一顺序规则。未捕获异常还需指定构造子和标量载荷。显式退出填写 `terminal = "exit"`，断言失败填写 `terminal = "assertion_failure"` 并登记 `assertion_failures`。两者都能核对终态寄存器和事件。 |
| `root_rejection` | 核对目标入口函数、分叉 PC、拒绝 PC、阶段和原因。已标记 `xfail` 的场景在出现叶数或形状差距时核对该诊断。 |
| `loop_entries` | 所有组均可使用。在 recursive 和 flat 中，按 `function` 和从零开始的 `arg` 核对 `values` 实参多重集合。整数要求对应的具体值。`"symbolic"` 表示非具体值，接受 SMT 符号值与带守卫的备选，因为二者能表示相同的运行时数据选择。 |
| `long_merged` | 长跑配置的合并形状有不同规格时使用。填写 `paths` 和 `tail_calls`，并提供 `.long.shape`。off 与通用配置仍使用各自原有规格。 |
| `tail_function`、`tail_function_calls` | 所有组均可统计尾段函数实际进入次数。缺省各模式期望与其完成路径数相同，也可写 `tail_function_calls = { off = 4, merged = 1 }`。可以给继续执行的代码加一层纯 Sail 函数调用，使其进入次数可观测。 |
| `status`、`reason` | 默认 `ready`。标 `todo` 或 `xfail` 时填写原因。 |

访存事件比较地址、宽度、读写数据、标签及访问类型。遇到抽象内存的读值时，把能决定该字节的自由量登记为输入。符号访存读值场景把高七位限制为零，将最低位作为输入。单臂读取场景检查 `x=1` 恰好有一笔读，`x=0` 的访存序列为空。四片段读寄存器场景检查四个路径组的每个可达输入都恰好读一次 `R`。[符号访存读值](scenarios/state-events/symbolic-memory-read.sail) · [单臂读取](scenarios/state-events/load-conditional.sail) · [四片段读寄存器](scenarios/join-grouping/four-register-reads.sail)

在 `accesses` 中，用 `{ register = "R", data = "#b1" }` 登记读寄存器，用
`{ register = "R", operation = "write", data = "#b1" }` 登记实际执行的寄存器赋值。
抽象原语用 `{ primitive = "audit_observe", args = ["#b", "#b000000001"] }` 登记，位向量的字面量指定位宽与值，
`#b` 表示零位宽。所有输入行共同选择 `accesses` 核对的读写种类、寄存器名和原语名。
例如某行未列出被其他行选中的寄存器写入，则该输入预期不执行该写入。复合值可在 Sail 中投影为标量。
模式对照始终比较全部生效访存和抽象调用，并观测场景登记的寄存器读写。即使 `accesses` 只列读操作或为空，合并模式多出一笔 RAM 写也会报错。原始执行迹保留在路径 JSON 中以供排查。

### 循环观测

在 `recursive` 和 `flat` 模式下，运行器通过 `--merge-diagnostics summary` 和 `--scenario-stats` 核对循环观测。`off` 仍作为逐输入语义和事件的对照。通用调用观测也包括区域试探期间实际执行的传参。

| 字段 | 断言 |
| --- | --- |
| `symbolic_loop_decisions` | 已访问的循环判定位置上，仍以符号值判断的次数。期望零时也须有实际访问记录。 |
| `decided_read_ite_refs` | 读地址和读回值中，以当前显式活动条件可判定的 ITE 数。须有实际读样本和完整遍历。具体读值也可得到零，因此需要结合样本和条件计数解释结果。 |
| `round_guard` | 指定 `function`、从零开始的轮次参数 `arg`、输入寄存器 `input` 和逐轮 `rounds`。每轮填写轮次值 `value` 和必须为 1 的位下标 `bits`，空数组表示 `true`。合并模式下，每个父调用必须按顺序观察到所列各轮。Z3 对入口守卫与期望的异或证不可满足，同时入口断言展开顶层合取后必须恰好是所列位等式。 |
| `symbolic_loop_report` | 只读 IR 的静态报告，登记 `function`、`line`、`symbol`。两种位宽、两种配置和三种模式都运行 `--merge-diagnostics loop-report`，校验诊断和完成记录。此类场景没有执行路径数。 |

将已知能力缺口登记到具体模式和检查项。可以省略 `profile` 或 `bitvector`，覆盖该维度的所有取值。同一格的同一个检查项只登记一次。

```toml
[[capability_xfails]]
mode = "recursive"
profile = "long"
bitvector = 64
checks = { loop_entries = "循环次数实参仍为符号值" }
```

循环场景可登记的检查项还包括 `expect_paths`、已有守卫规格的 `shape`、`tail_function` 和表中的直接观测字段。有限循环场景的 `off` 必须通过。任一未登记的断言失败、语义差异、观测缺失或工具故障使该格 FAIL。已登记的检查转为通过时，该格为 XPASS，即便另一项已登记的检查仍有缺口。若两种合并策略仅因已登记且实测命中的叶数差距得到不同分组，各自按所在格的断言判断。

### 合并能力观测

`merge-everything` 和使用 `capability_xfails` 的其他非循环场景要求完整的 `expected_outcomes`。逐输入规格核对所有生效的 RAM 读写。`merge-everything` 缺省按多重集合比较 RAM 读写。形状文件包括正常完成路径和显式退出、断言失败等独立终态的守卫。`expect_paths_unmerged` 与 `expect_paths_merged` 只数正常完成路径。

只有该格的编译、执行、观测与逐输入语义核对均通过时，以下差距才可登记为 XFAIL。

| 检查项 | 判据 |
| --- | --- |
| `expect_paths` | 完成路径数。 |
| `shape` | 该格的显式守卫规格。 |
| `tail_function` | 指定续接函数的实际进入次数，包括试探中已执行的调用。 |
| `expect_rejections.N` | `expect_rejections` 中从 1 开始编号的第 N 条。该项须适用于目标格的配置。 |
| `expect_root_rejections` | 整根区域拒绝次数。 |

例如，`checks = { expect_paths = "提前返回的两臂仍分别交付", "expect_rejections.1" = "两臂仍未找到汇合点" }` 登记两个独立差距。`merge-everything` 的 `off` 格也可登记路径数、守卫形状和续接次数，只要逐输入语义通过，就能继续与合并模式对照。某格实际差距全部消失后自动转为 PASS。

拒绝明细达到输出上限时，按一级原因核对零次的规格仍需完整证据。运行器以保留的拒绝明细和根区域终结记录恢复事件编号，并要求按子原因去重后的计数与最终快照一致。带站点、阶段、处理方式或子原因的规格要求完整明细。

## 路径 JSON

运行器使用 `--dump-paths <文件> --scenario-observations` 导出观测。同一条路径中的新增字段与外层 `guard_smtlib` 共用 SMT-LIB 符号。

- `memory_event_guards[i]` 是 `memory_events[i]` 的生效条件，两数组等长，均按执行迹顺序记录。既有 `memory_events` 对象的字段保持原样。
- `register_reads` 按执行迹顺序列出主迹的 `ReadReg`，每项有 `register`、`accessors`、`data` 和 `guard_smtlib`。寄存器读反映执行器发布的访问事件，默认合并策略可折叠重复访问。
- 守卫为 `true` 时，该事件在这条路径的全部可达输入上生效。其余条件可以是由外层 SMT-LIB 声明并约束的布尔别名。条件访存并集中，每一笔读写都有自己对应的条件。
- `register_initialized` 保存寄存器的布尔初始化位，可引用同一守卫文本中的符号。
- `terminal: "assertion_failure"` 标记启用断言观测时导出的失败叶。失败叶同样保存到达条件和失败前的访存事件。
- `terminal: "uncaught_exception"` 标记 Sail 把仍带异常的 `arbitrary` 传到顶层的终态。`exception` 保存构造子和载荷，守卫、寄存器及先前事件照常导出。正常路径数与异常终态分开统计。

设置 `assertion_inputs` 的场景另用 `--dump-assertions` 导出失败断言。Z3 验证失败叶各自可达、守卫互斥，且正常出口与失败域分开。失败断言场景的普通出口只覆盖 `x=1`，一条独立失败叶覆盖 `x=0`。 [失败断言](scenarios/control/assert-leaf.sail)

## 读结果

每格显示模式结果和实际完成路径数。Z3 对每个输入核对可完成性及各事件是否生效，证明返回值、选定寄存器和生效事件的观测在该输入下唯一。场景期望、同一输入的多条路径、off 与合并、平铺与递归、正序与逆序就绪均使用同一顺序规则。自由量未登记导致非唯一时，该场景报 FAIL。平铺与递归、正序与逆序就绪还比较守卫划分，忽略路径输出顺序。D8 通过 `--reverse-region-ready` 验证同一棵树的相反就绪次序。

| 结果 | 含义 |
| --- | --- |
| PASS | 性质、观测、路径数和适用的守卫断言均通过。 |
| FAIL | 编译、执行、求解、语义、两策略分组一致性或普通场景断言失败。 |
| XFAIL | 场景格只在标记的能力检查上失败。既有场景的标记适用于合并模式的路径数或形状。 |
| XPASS | 循环场景的已标记检查通过，或者使用旧式 `status = "xfail"` 的整个合并模式通过。 |
| TODO | 仅显示原因，跳过编译和执行。 |

整次运行存在 FAIL 或 XPASS 时退出 1。入口参数或必需工具文件有误时退出 2。Markdown 可用于逐场景审阅，其中包含源码、预期、实测和诊断。

输出目录按场景保留 Sail 日志和 IR，按位宽、配置、模式保留配置、日志、路径和计数 JSON。`results.json` 汇总每次被测执行的区域尝试数和原生 Z3 检查数。有逐格能力检查的场景还保存每格已登记的能力缺口和实测断言差异。计数覆盖执行器及完成路径的可行性检查，Python 和 Ruby 重放的 Z3 调用在独立进程中。

## 场景索引

### 值种类（`values/`）

- [读回不同布尔值](scenarios/values/boolean.sail)
- [调用方匹配被调函数汇合后的结果](scenarios/values/callee-result-match.sail)
- [合并后继续消费不同的具体字符串](scenarios/values/concrete-diff-string.sail)
- [读回不同具体整数](scenarios/values/distinct-int.sail)
- [辨别不同位宽](scenarios/values/distinct-width.sail)
- [比较不同枚举成员](scenarios/values/enum.sail)
- [读回相同具体整数](scenarios/values/equal-int.sail)
- [比较相同具体字符串](scenarios/values/equal-string.sail)
- [复用同一个符号值](scenarios/values/equal-symbol.sail)
- [单臂初始化寄存器](scenarios/values/init-slot.sail)
- [读取等长列表的首项](scenarios/values/list.sail)
- [区分常量位和符号位](scenarios/values/mixed-bits.sail)
- [读回具体与符号整数](scenarios/values/mixed-int.sail)
- [辨别 Some 和 None](scenarios/values/option-tag.sail)
- [读取结构体的两个字段](scenarios/values/struct.sail)
- [抽象事件的变长实参按可行位宽拆分](scenarios/values/symbolic-bitwidth-abstract.sail)
- [超级页层级决定掩码位宽](scenarios/values/symbolic-level-mask.sail)
- [区分两个符号表达式](scenarios/values/two-symbols.sail)
- [区分 union 的相同标签与相同负载](scenarios/values/union-equal.sail)
- [区分 union 的相同标签与不同负载](scenarios/values/union-payload.sail)
- [比较同一标签的不同字符串](scenarios/values/union-string.sail)
- [区分 union 的不同标签与单位负载](scenarios/values/union-tag.sail)
- [读取同一构造子的负载宽度](scenarios/values/union-width.sail)
- [合并两个不同的等宽位向量](scenarios/values/value-concrete-diff-bits.sail)
- [读取定长向量的元素](scenarios/values/vector.sail)

### 控制结构（`control/`）

- [失败断言是独立错误出口](scenarios/control/assert-leaf.sail)
- [零至三次迭代后只推演一次公共尾段](scenarios/control/bounded-loop-common-tail.sail)
- [调用方捕获臂内异常](scenarios/control/caught-exception.sail)
- [位向量比较作为区域入口守卫](scenarios/control/comparison-guarded-merge.sail)
- [单菱形的共同后继](scenarios/control/diamond.sail)
- [臂内提前返回](scenarios/control/early-return.sail)
- [单臂赋值](scenarios/control/implicit-else.sail)
- [循环提前返回并保留此前写入](scenarios/control/loop-early-store-return.sail)
- [合并两层菱形分叉](scenarios/control/nested-diamond.sail)
- [只在外层一臂再分叉](scenarios/control/one-inner.sail)
- [单臂调用纯函数](scenarios/control/pure-call.sail)
- [臂内调用读寄存器函数](scenarios/control/read-call.sail)
- [三路 match 共用后继](scenarios/control/three-match.sail)
- [透明包装转发且祖先只捕获 E](scenarios/control/transparent-exception-wrapper.sail)
- [两臂执行不同次数的有界循环](scenarios/control/unequal-loops.sail)
- [臂内调用写寄存器函数](scenarios/control/write-call.sail)

### 状态与事件（`state-events/`）

- [保留不同数量的访存事件](scenarios/state-events/different-memory-events.sail)
- [两臂写不同寄存器](scenarios/state-events/disjoint-writes.sail)
- [分支内同名 let](scenarios/state-events/let-scope.sail)
- [两臂从不同地址读取](scenarios/state-events/load-address.sail)
- [只在一个分支读取](scenarios/state-events/load-conditional.sail)
- [两臂从同地址读取](scenarios/state-events/load-same.sail)
- [覆盖局部变量](scenarios/state-events/local-reassign.sail)
- [两笔写的顺序相反](scenarios/state-events/memory-order.sail)
- [交换独立寄存器的写序后合为一条](scenarios/state-events/register-order.sail)
- [寄存器读与 RAM 读写交错](scenarios/state-events/register-ram-order.sail)
- [从两臂读取不同寄存器](scenarios/state-events/register-read.sail)
- [同一寄存器接收两种值](scenarios/state-events/same-register-diff-value.sail)
- [两种错误来源汇合并保留设备和故障状态](scenarios/state-events/shared-fault.sail)
- [不同地址写相同字节](scenarios/state-events/store-address.sail)
- [同地址写不同字节](scenarios/state-events/store-same.sail)
- [保留符号访存读值](scenarios/state-events/symbolic-memory-read.sail)
- [不可达重置原语的准入](scenarios/state-events/unreachable-reset.sail)

### 汇合点分组（`join-grouping/`）

- [五个片段汇合](scenarios/join-grouping/five-fragments.sail)
- [五个叶子的 a、b、c 按守卫合为一组](scenarios/join-grouping/five-labels.sail)
- [改变五片段到达次序后守卫分组一致](scenarios/join-grouping/five-leaves-ready-order.sail)
- [四个片段的字符串按守卫合为一组](scenarios/join-grouping/four-fragments.sail)
- [四个叶子各自读 R 后合为一组](scenarios/join-grouping/four-register-reads.sail)
- [三个 I64 片段 3、符号值、7](scenarios/join-grouping/i64-bridge.sail)
- [外层两臂的标签集合分别是 {b,c} 和 {c,d}](scenarios/join-grouping/overlap.sail)
- [P("a")、Q(())、P("c") 的分组](scenarios/join-grouping/union-bridge.sail)
- [交换 union 分支的嵌套次序后保持相同划分](scenarios/join-grouping/union-other-tree.sail)

### 位宽与切片（`width/`）

- [乘加端点的同宽切片](scenarios/width/affine-slice.sail)
- [独立选择层号和每级位数](scenarios/width/chosen-slice-size.sail)
- [层号递减循环中的组合下标](scenarios/width/descending-index.sail)
- [按映射位宽切片并比较两种扩展](scenarios/width/extend-width.sail)
- [直接返回 mapping 正向映射的整数](scenarios/width/mapping-width.sail)
- [直接返回 match 选出的整数](scenarios/width/match-width.sail)
- [从 Bare 提前返回到翻译结果](scenarios/width/translate-result.sail)
- [同一个宽度同时用于切片和整数比较](scenarios/width/two-consumers.sail)
- [解包后检查长度、拼接并扩展至固定宽度](scenarios/width/union-width-append.sail)
- [调用者只检查 Ok 标签](scenarios/width/union-width-tag.sail)
- [按模式选择 VPN 每级位数后切片](scenarios/width/vpn-index.sail)

### 带符号长度的访存（`symbolic-width/`）

- [符号访存宽度下的设备读写](scenarios/symbolic-width/device-access-width.sail)
- [按正字节宽度读取并重新汇合到公共尾段](scenarios/symbolic-width/positive-width-common-tail.sail)
- [按地址低位拆成一、二或四次子写后汇合](scenarios/symbolic-width/split-store-loop.sail)
- [读取一或两字节](scenarios/symbolic-width/symbolic-read-size.sail)
- [符号写宽 RAM 写与设备寄存器写](scenarios/symbolic-width/symbolic-store-or-device.sail)
- [写入一或两字节](scenarios/symbolic-width/symbolic-write-size.sail)
- [译址提前返回与带守卫写入](scenarios/symbolic-width/translate-store-exit.sail)

### 不兼容与最少路径（`incompatible/`）

- [出口切除独立的断言](scenarios/incompatible/coi-independent-assertion.sail)
- [双臂各产生两个到达片段，同标签的片段合为两组](scenarios/incompatible/fewest-paths-equivalent-fragments.sail)
- [四层嵌套中保留深层合并与外层分组](scenarios/incompatible/four-level-middle-incompatible.sail)
- [三种不同标签分为三组](scenarios/incompatible/no-over-merge-distinct-labels.sail)
- [符号下标向量跨分支读写和寄存器出口](scenarios/incompatible/overlay-vector.sail)
- [已完成内层汇合后，恢复执行一次需要模型的格式化原语](scenarios/incompatible/prefix-kept-after-midregion-failure.sail)
- [两个顺序区域在第二个字符串活跃时的分组](scenarios/incompatible/sequential-top-level-product.sail)
- [顶层区域汇合后立即覆盖字符串](scenarios/incompatible/top-level-dead-string-split.sail)
- [内层字符串不兼容，外层仍合并兼容片段](scenarios/incompatible/two-level-inner-incompatible.sail)

### 循环（`loops/`）

- [三级上界、按数据提前退出（pt_walk 形状）：不拆、出口合并](scenarios/loops/bounded-early-exit.sail)
- [段数与写入数据同时不同：只按段数拆，数据仍合并](scenarios/loops/control-and-data.sail)
- [按结果标签分支后，已定的成功／失败合并条件不再留在 RAM 里](scenarios/loops/decided-merge-condition.sail)
- [有限深度的递归展开与出口汇合](scenarios/loops/finite-recursion.sail)
- [常量四轮循环，每轮内的分支照常汇合](scenarios/loops/fixed-loop-body-merge.sail)
- [倒序首笔地址不同的两片保留各自读取](scenarios/loops/loop-split-descending-first-read.sail)
- [循环拆片后的提前退出与跨段 RAM 读写](scenarios/loops/loop-split-shared-exit.sail)
- [升序拆片共用首笔表读取](scenarios/loops/loop-split-shared-first-read.sail)
- [外层常量两轮，内层次数由每轮一个输入位决定](scenarios/loops/nested-inner-count.sail)
- [下一轮读上轮写入的数据，据此提前退出](scenarios/loops/prior-write-controls-exit.sail)
- [首轮改写剩余次数，后轮按新取值退出](scenarios/loops/reassigned-loop-control.sail)
- [同一个段数控制两个循环，并在出口作为写入数据](scenarios/loops/reused-control-and-exit-data.sail)
- [四轮“检查→写→读表”，任一轮检查失败即退出：每轮守卫精确包含前轮检查](scenarios/loops/round-guard-no-growth.sail)
- [四个 arm 控制结构相同、只差写入常量：合并成一条，不拆](scenarios/loops/same-control-diff-data.sail)
- [段数由地址低位决定：入口按段数拆开，出口再合并](scenarios/loops/split-count-then-remerge.sail)
- [自由布尔形参可使循环一直继续](scenarios/loops/unbounded-symbolic-count.sail)
- [同一界限下，while 可零轮而 repeat 先执行一轮](scenarios/loops/while-zero-repeat-first.sail)

[符号模式和整数位宽的开关对照](../../agents/path_merge_scenarios_20261119/review-satp.md) · [property 的内层合并索引与独立运行命令](../property/README-nested-merge.md)
