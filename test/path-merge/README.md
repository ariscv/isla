# 路径合并场景测试

[scenarios/](scenarios/) 按能力分组。每个场景包含 Sail 源码、文件头的 TOML 规格和同名的 `.shape.kdl` 期望。运行器编译 Sail，运行 property 并核对逐输入终态、访问事件、汇合点探针和结果形状。内层合并的设计依据见[内层合并验收](../property/README-nested-merge.md)及[骨架审核](REVIEW.md)。

## 运行

从上层目录运行。需要 Python 3.11+、ckdl、Sail 和官方 Z3。Make 构建 Sail 插件和两种位宽的 property 程序。缺省把结果写入 Isla 工作树的 `output/path-merge-scenarios/`。

```sh
python3 -m venv isla/.tmp/venv
isla/.tmp/venv/bin/python -m pip install ckdl
make -C isla test-path-merge PATH_MERGE_PYTHON="$PWD/isla/.tmp/venv/bin/python"
make -C isla test-path-merge PATH_MERGE_FILTER='^(load-same|load-address|load-conditional|four-register-reads)$' \
  PATH_MERGE_PYTHON="$PWD/isla/.tmp/venv/bin/python" \
  PATH_MERGE_OUTPUT_DIR="$PWD/isla/output/path-merge-event-guards"
```

Make 用 `--bitvector both` 运行 B64 和 B129，将 `PATH_MERGE_FILTER` 透传给 `--path-merge-filter`，匹配不含后缀的场景文件名。从工作树用 `.tmp/venv/bin/python test/path-merge/run_scenarios.py` 直接运行时缺省执行 B64，可用 `--bitvector 129` 单选 B129。`--scenarios-dir` 可指定包含功能分组子目录的独立场景目录，`--plugin` 可指定已构建的兼容插件。每次 property 执行固定 `-T 2`。`--timeout` 给每条外部命令设墙钟外限，缺省为 30 秒。

每个场景编译一次 IR，再以通用缺省（`default`）和长跑配置（`long`）各运行 `off`、`recursive` 和 `flat`。长跑配置沿用 STORE 长跑的十项部分提交选项与 `arm_error_leaf`、`defer_exit_check`、`lazy_z3_scope`、`witness_eval`，四项策略在通用配置中缺省关闭。两套配置都继承代码缺省的 `width_closed_continuation=true`。场景的 `path_merge` 表逐项覆盖配置。译址结果场景显式选择即时认证，以复验位宽断言和译址出口的汇合。 [长跑配置](long.toml) · [通用缺省](../../isla-lib/src/config/path_merge.rs) · [译址结果](scenarios/widths/translate-result.sail)

| 有效选项 | property B64 | property B129 | isarch `solve-state` 符号 DAG |
| --- | --- | --- | --- |
| 路径合并的启用来源 | 运行器逐模式写入 `enabled`，入口也接受 `--path-merging` | 同 B64 | 缺省开启，可由配置、命令行和局部规则控制 |
| `region_loop_analysis` | 跟随合并开关 | 同 B64 | 跟随合并开关 |
| `region_global_state` | 库缺省 `false` | 同 B64 | 跟随合并开关，参与区域访问记录初始化 |
| 求解器选项 | 采用求解器缺省 | 同 B64 | 应用完整的求解配置，含未知结果策略、无 SMT、有限域和位向量改写 |
| 断言与过滤 | 缺省悲观断言；夹具采用 plain 配置，按场景导出失败断言或未捕获异常 | 同 B64 | 乐观断言；按配置过滤模式匹配失败和指定模型异常，可应用函数或源码范围规则 |
| 顺序 RAM | 由场景 `sequential_ram` 启用 64 位地址的顺序数组；安装参数中的独占写选项为 `false` | 同 B64 | 在构造出的初始内存上缺省安装顺序数组，独占写选项为 `true`；`ISLA_RISCV_MEMORY_MODEL=fresh` 关闭数组 |

入口设置和区域初始化见源码。 [property B64](../../src/property.rs) · [property B129](../../src/property129.rs) · [路径收集与 RAM](../../src/property/paths.rs) · [isarch 求解配置](../../src/isarch_main.rs) · [符号 DAG 执行限额](../../isla-lib/src/executor/execution_limits.rs) · [区域访问记录](../../isla-lib/src/executor/region_merge.rs) · [isarch 顺序内存](../../src/isarch/memory_model.rs)

纯 JSON 夹具可用同一个 Z3 运行，无需编译 Sail 或 property。

```sh
.tmp/venv/bin/python -m unittest discover -s test/path-merge
```

[按层级计算掩码](scenarios/widths/symbolic-level-mask.sail) 在三种模式下均核对掩码写回探针覆盖的输入，并逐一检查四种输入层级的掩码结果。[观察抽象原语的变长实参](scenarios/widths/symbolic-bitwidth-abstract.sail) 将同一个掩码传给抽象原语，逐输入检查四种实参位宽。合并模式要求调用后的续接覆盖全部输入，仍按位宽拆开的实现差距单独登记。

## 新增场景

用 `value-concrete-diff-bits.sail` 的 [完整样例](scenarios/values/value-concrete-diff-bits.sail) 起步。按功能选择子目录，使用全局唯一的短英文名，小写词之间用连字符。源码通常 5–20 行，使用 Sail 标准库和 property 的共用配置。

1. 把输入位写到专用寄存器。在 TOML 的 `inputs` 中按位宽登记这些寄存器。符号条件和影响观测的自由选择都应有对应输入。场景会穷举登记的有限输入域，通常只需几位。
2. 在 `prop` 中执行候选代码，把它的返回值写入 `out_value`，再返回布尔性质。可以用无分叉的独立规格校验候选返回值。复合值在 Sail 里投影成可区别各结果的整数、布尔值或位向量。把要比较的后态寄存器写入 `registers`。这些寄存器在每条完成路径上都应已初始化。
3. 从 Sail 控制流推出终态守卫、预期分组和正常完成路径数。生成形状初稿后核对每次分叉、汇合和结束。
4. 从 Sail 推出每个可达输入的终态、返回值、所选寄存器的后态和事件，并用 `expected_outcomes` 核对。涉及读操作时使用 `accesses`，登记读写、地址、字节数和数据。可在同一列表中登记寄存器读写和抽象原语。场景期望与各模式对照共用下表的事件顺序规则。 [单臂读取的逐输入结果](scenarios/memory/load-conditional.sail)
5. 在预期的汇合点插入不改变状态的 Sail 函数调用，在 `join_probes` 写出各模式下每次调用应覆盖的输入。必要时在臂内或循环体内另加探针，核对哪些输入在到达汇合点前仍应分开。

| 字段 | 意义及默认值 |
| --- | --- |
| `id`、`group` | 自动来自文件名和直接上级目录名。 |
| `finite_merge` | 显式登记有限合并能力，缺省为 false。循环观测由各自的元数据字段启用。 |
| `title`、`intent` | 审阅标题和一句话能力要求。默认使用场景名和通用说明，新增用例宜写具体要求。 |
| `inputs` | 观测寄存器名到正位宽的表。默认 `{}`，即没有外部输入。 |
| `observe`、`registers` | 候选返回值寄存器默认 `out_value`。其他后态寄存器默认空列表。 |
| `assertion_inputs` | 失败断言应覆盖的完整输入取值列表。每个取值按 `inputs` 的顺序填写。省略时沿用普通性质判定。 |
| `expect_paths_unmerged`、`expect_paths_merged` | 执行场景必填。分别精确核对 off 和两种合并模式的正常完成路径数，不符即 FAIL。 |
| `must_merge`、`must_not_merge` | 应该合并或分开保留的语义原因。都默认留空，部分分组可同时填两项。 |
| `modes` | 默认 `["off", "recursive", "flat"]`，三种都运行。 |
| `ordered_primitives` | 默认空列表。额外核对每个登记原语自己的实参序列。 |
| `register_reads` | 寄存器名到预期读次数的表，默认空表。对每条路径的每个可达输入检查所列寄存器的生效读次数，并与 off 比较字段路径和读值。 |
| `sequential_ram` | 开启顺序 RAM，关闭合并时也用同一数组模型。缺省关闭。 |
| `initialized_registers` | 比较所列寄存器的逐输入初始化位。也可在 `expected_outcomes` 的每个输入行写 `initialized = { R = false }`，运行器会自动观测该寄存器，无需读取其值。 |
| `assertion_failures` | 断言失败对应的完整输入列表，顺序与 `inputs` 相同。失败叶独立导出，完成路径计数只统计正常返回。 |
| `reverse_region_ready` | 另用同一份 IR 逆序选择每次同时就绪的片段，两种就绪顺序均与写死的探针分组和逐输入结果比较。缺省关闭。 |
| `merge_concrete_values` | 省略时使用执行器缺省值。内层不兼容和最少路径场景显式关闭，保留不同字符串造成的状态不兼容。 |
| `report_native_checks` | 精确核对 recursive 和 flat 中指定源码行的原生 Z3 查询次数。填写从 1 开始的 `line` 和期望次数 `count`。次数不符或缺少完整诊断即 FAIL。 |
| `path_merge` | 逐项覆盖两套配置的标量选项。`enabled` 和 `strategy` 由运行模式指定。 |
| `const_primops` | 原语名到 Isla 值字符串的表，写入顶层 `[const_primops]`。 |
| `expected_outcomes` | 判据。按 `inputs` 顺序枚举全部可达输入，并写出 `values`、`accesses` 和终态。正常路径须返回 true。显式退出填 `terminal = "exit"`，断言失败填 `terminal = "assertion_failure"` 并登记 `assertion_failures`。未捕获异常用 `exception` 指定构造子和标量载荷。未初始化的寄存器用 `initialized = { R = false }`，此时省略其 `values` 值。 |
| `long_merged` | 可用 `paths` 覆盖长跑配置中两种合并模式的正常完成路径数。实测须精确相等。 |
| `join_probes` | 判据。一次函数调用对应一个输入集合，每模式列出全部调用。详见下节。 |
| `excluded_inputs` | 列出 Sail 前提明确排除的有限输入。运行器仍求解这些输入，执行可达时直接 FAIL。 |
| `status`、`reason` | 默认 `ready`。标 `todo` 或 `xfail` 时填写原因。 |

访问事件按多重集合核对，保留每种事件的实参、返回值和次数。内存写按小端拆成字节，逐地址核对每个字节的写入序列。在顺序 RAM 模式下，还核对每次读取之前同址的写入次数。

访存事件逐笔比较操作、地址、字节数、数据和属性。普通 RAM 的缺省属性为 unit 类型、无标签、非独占、非取指及 `default` 区域，其他访问可在规格里填写 `kind`、`tag`、`exclusive`、`ifetch`、`region`。旧式 `writes` 列表也会检出额外的 RAM 读或抽象调用。遇到抽象内存的读值时，把能决定该字节的自由量登记为输入。符号访存读值场景把高七位限制为零，将最低位作为输入。单臂读取场景检查 `x=1` 恰好有一笔读，`x=0` 的访存序列为空。四片段读寄存器场景检查四个路径组的每个可达输入都恰好读一次 `R`。[符号访存读值](scenarios/memory/symbolic-memory-read.sail) · [单臂读取](scenarios/memory/load-conditional.sail) · [四片段读寄存器](scenarios/effects/four-register-reads.sail)

在 `accesses` 中，用 `{ register = "R", data = "#b1" }` 登记读寄存器，用
`{ register = "R", operation = "write", data = "#b1" }` 登记实际赋值。抽象原语用
`{ primitive = "audit_observe", args = ["#b", "#b000000001"] }` 登记，`#b` 表示零位宽。
逐输入规格要求全部 RAM 读写和抽象调用，以及任一输入行登记的同类寄存器事件。某行省略这些事件即期望该输入上没有该事件。复合值可在 Sail 中投影为标量。

### 汇合点探针

下面的例子声明 `x` 为一位输入。两臂在同一处续接，off 模式分别到达一次，recursive 和 flat 都应只到达一次。

```toml
inputs = { path_x = 1 }
join_probes = [
  { probe = "probe_join_after_if", off = [[[0]], [[1]]], merged = [["*"]] },
]
```

一个探针函数对应一个静态调用位置。若要区分两个位置，分别命名。在 Sail 中定义 `function probe_join_after_if() -> unit = ()`，并在分支之后调用。也可登记已有的续接函数，或对每个独立的观测位置使用不同的无副作用函数。每个最内层数组是一组输入值，顺序由 `inputs` 决定。`["*"]` 表示全部可达输入，`[]` 表示本模式没有调用。可在探针条目中用 `long` 写出长跑配置的合并规格。

property 使用 `--join-probe <函数>` 从交付的路径导出事件。每次真正执行的调用分配一个标识，后续分叉共享此标识。同标识跨路径的生效守卫取并集，每条路径上的守卫由路径守卫与事件守卫合取。回滚或被拒的试探没有交付事件。Z3 证明对每个输入探针是否生效，再按输入集合比较调用的多重集合，忽略输出顺序及标识值。同一输入反复经过该位置时，按规格中包含该输入的分组顺序逐轮核对。独立臂的枚举顺序任意。只有跨过所测位置、改变该位置调用分组的汇合移动才可定位；两个探针之间还需区分的共同操作应有独立探针。 [内外两层探针](scenarios/branches/nested-diamond.sail)

### 判据和诊断

场景的判据包括正常完成路径数、逐输入观测、`join_probes`、`.shape.kdl` 和场景登记的其他期望。运行器对每种输入证明终态、数据和选定事件，并检查全部叶子守卫不重叠且覆盖场景合法输入域。

已知探针差距按模式登记，可进一步指定配置和位宽。每项填写原因和已知的输入分组 `groups`。逐输入终态、数据、事件和调用次数须全部正确。若出现第三种分组，即使每个输入的调用次数仍然相同，该格也会 FAIL。

```toml
[[capability_xfails]]
mode = "recursive"
profile = "long"
bitvector = 64
checks = { "join_probes.probe_join_after_if" = { reason = "两臂各执行一次公共续接", groups = [[[0]], [[1]]] } }
```

以下字段登记后均为判据。实际不符即 FAIL，错误会列出字段、期望和实际观测。

- `expect_rejections` 按已登记的原因与站点等条件，精确核对去重后的拒绝次数。`expect_root_rejections` 核对被拒根区域总数，`expect_local_rejections` 核对内层拒绝的函数、PC、原因和重数。`root_rejection` 和 `expect_prefix_rejection` 核对指定的根区域拒绝和前缀固化。
- `expect_merge_records` 按覆盖的输入集合和记录数精确核对正常完成路径，保留重数并忽略路径输出顺序。
- `loop_entries` 精确核对所列调用的参数值和重数，符号值与带守卫值均记作 `symbolic`。`symbolic_loop_decisions` 和 `decided_read_ite_refs` 精确核对计数并要求完整观测。`read_data_ite` 核对读取地址、宽度、ITE 两臂和选择条件的等价性。
- `round_guard` 精确核对轮次与各轮入口断言。可用 `shared_bits` 指定哪几位须共用一个布尔量。运行器精确核对该布尔量的定义，并用 Z3 证明投影后的守卫等价。
- `refutation_windows` 用嵌套数组精确登记每个窗口历次访问的根数。比较忽略窗口与访问的排列顺序，保留重数。

## 形状规格

形状使用 KDL 2.0。文件头写 `shape 场景名`，`observe` 列出需要核对的寄存器。模式用 `mode off`、`mode merged`，递归与平铺不同时分别使用 `mode recursive`、`mode flat`。长跑的差异用 `profile="long"` 覆盖。两个位宽共用同一份期望。

- `fork` 包含 `arm`，每臂的 SMT-LIB 条件使用 `inputs` 的寄存器名，并用双引号包住。臂顺序不参与比较。
- 实际参与汇合后被交付守卫判定不可达的来股保留在形状里，条件写 `"false"`。
- `join` 位于续接的第一条语句。同一位置连续的二元汇合归并为多臂汇合。部分臂汇合时用 `group`，组内指定各来股的条件。各组落出后可以接下一个汇合。
- `ret` 和 `throw` 跳到函数出口或捕获处。子节点描述该股恢复后的独立续接。空块表示挂起，等待目标处的汇合。
- `leaf` 位于所在序列末尾，写 `kind` 和 `guard`，正常出口再写 `return`。`observe` 须列全场景登记的观测寄存器，叶子须为该交付路径上存在的每个观测寄存器写一个 `reg`。
- 有 Sail 位置的节点写 `at="函数:行"`，在该行的注释中登记相应的 `@fork`、`@join`、`@ret`、`@throw` 或 `@leaf` 标签。同一行有多个位置时按执行顺序列出标签。函数出口用 `函数:end`，生成的无源码位置用 `函数:#n`。

运行器通过 Z3 匹配臂条件。叶子值与原始符号项比较，要求在交付守卫下对所有自由符号都等价。叶子守卫双向核对，反向覆盖包括声明位宽内的每个输入。`unknown` 或超时会导致失败，发现不等价时报告节点路径及反例。

`reg` 可选填 `ite-depth="1"`，属性值为双引号内的非负十进制整数。层数从值等价检查使用的同一个原始符号项计算。展开 property 导出的观测别名、`define-const`、零参 `define-fun` 和 `let`，不调用 Z3。对 `ite` 取条件、真臂和假臂的最大层数再加一，其他应用取子项的最大层数，变量和常量为零。共享绑定只计算一次。值等价与层数相等都通过时，该事实才通过。层数不等即 FAIL，需查明原因，层数的增减本身不预设含义。

用如下命令生成指定场景的初稿，初稿通过已有语义检查、探针和叶子证明后才写出。

```sh
.tmp/venv/bin/python test/path-merge/run_scenarios.py --bitvector both --bless nested-diamond
```

审阅初稿时对照 Sail、逐输入期望、探针分组以及必须合并或保留独立流的要求。普通运行只读取期望。

## 路径 JSON

运行器使用 `--dump-paths <文件> --dump-paths-jsonl --scenario-observations` 导出观测。同一条路径中的新增字段与外层 `guard_smtlib` 共用 SMT-LIB 符号。

- `control_events` 按控制节点编号排列，`parents` 指向来边。`function` 与 `location` 标明指令所在位置，汇合的 `resume` 标明续接。实际双臂汇合的 `choose_left` 引用同条 JSONL 路径的 SMT 布尔选择条件。运行器用交付守卫和这些条件求出各来股的输入域。
- `memory_event_guards[i]` 是 `memory_events[i]` 的生效条件，两数组等长，均按执行迹顺序记录。既有 `memory_events` 对象的字段保持原样。
- `register_reads` 按执行迹顺序列出主迹的 `ReadReg`，每项有 `register`、`accessors`、`data` 和 `guard_smtlib`。寄存器读反映执行器发布的访问事件，默认合并策略可折叠重复访问。
- 守卫为 `true` 时，该事件在这条路径的全部可达输入上生效。其余条件可以是由外层 SMT-LIB 声明并约束的布尔别名。条件访存并集中，每一笔读写都有自己对应的条件。
- `join_probes` 中每项保存 `probe`、`occurrence` 和相对于外层路径的 `guard_smtlib`。空列表省略。
- `register_initialized` 保存寄存器的布尔初始化位，可引用同一守卫文本中的符号。
- `terminal: "assertion_failure"` 标记启用断言观测时导出的失败叶。失败叶同样保存到达条件和失败前的访存事件。
- `terminal: "uncaught_exception"` 标记 Sail 把仍带异常的 `arbitrary` 传到顶层的终态。`exception` 保存构造子和载荷，守卫、寄存器及先前事件照常导出。正常路径数与异常终态分开统计。

设置 `assertion_inputs` 的场景另用 `--dump-assertions` 导出失败断言。Z3 验证失败叶各自可达、其守卫并集覆盖指定的失败输入，且正常出口与失败域分开。失败断言场景的普通出口只覆盖 `x=1`，一条独立失败叶覆盖 `x=0`。 [失败断言](scenarios/terminals/assert-leaf.sail)

## 读结果

每格显示模式结果和实际完成路径数。Z3 对每个输入核对可完成性及各事件是否生效，证明返回值、选定寄存器和生效事件的观测在该输入下唯一。场景期望、同一输入的多条路径、off 与合并、平铺与递归、正序与逆序就绪均使用同一顺序规则。自由量未登记导致非唯一时，该场景报 FAIL。各模式的探针独立对比同一份适用规格。五片段场景通过 `--reverse-region-ready` 验证同一棵树的相反就绪次序。

| 结果 | 含义 |
| --- | --- |
| PASS | 逐输入语义、探针和 KDL 形状均通过。 |
| FAIL | 编译、执行、求解、语义、两策略分组一致性或普通场景断言失败。 |
| XFAIL | 场景格只在标记的能力检查上失败。有限场景只接受登记过的精确探针输入分组。 |
| XPASS | 循环场景的已标记检查通过，或者使用旧式 `status = "xfail"` 的整个合并模式通过。 |
| TODO | 仅显示原因，跳过编译和执行。 |

实测通过的 `capability_xfails` 检查在汇总的「应删除的登记」中逐项标为 XPASS。有限合并能力场景仍报告格内其他检查的结果及尚未补齐的能力。

整次运行存在 FAIL 或 XPASS 时退出 1。入口参数或必需工具文件有误时退出 2。Markdown 可用于逐场景审阅，其中包含源码、预期、实测和诊断。

输出目录按场景保留 Sail 日志和 IR，按位宽、配置、模式保留配置、日志、路径和计数 JSON。`results.json` 汇总每次被测执行的区域尝试数和原生 Z3 检查数。有逐格能力检查的场景还保存每格已登记的能力缺口和实测断言差异。计数覆盖执行器及完成路径的可行性检查，Python 重放的 Z3 调用在独立进程中。

## 场景索引

| 场景 | 能力 | 合并要求 | 场景目的 |
| --- | --- | --- | --- |
| [callee-result-match](scenarios/branches/callee-result-match.sail) | 分支 | 应合并 | 调用方匹配被调函数汇合后的结果 |
| [comparison-guarded-merge](scenarios/branches/comparison-guarded-merge.sail) | 分支 | 按探针和形状 | 位向量比较作为区域入口守卫 |
| [diamond](scenarios/branches/diamond.sail) | 分支 | 应合并 | 单菱形的共同后继 |
| [five-fragments](scenarios/branches/five-fragments.sail) | 分支 | 应合并 | 五个深浅不一、效应各异的片段在同一汇合点合为一组 |
| [five-leaves-ready-order](scenarios/branches/five-leaves-ready-order.sail) | 分支 | 应合并 | 改变五片段到达次序后守卫分组一致 |
| [implicit-else](scenarios/branches/implicit-else.sail) | 分支 | 应合并 | 单臂赋值 |
| [join-preserves-independent-assumption](scenarios/branches/join-preserves-independent-assumption.sail) | 分支 | 应合并 | 出口保留独立断言 |
| [nested-diamond](scenarios/branches/nested-diamond.sail) | 分支 | 应合并 | 合并两层菱形分叉 |
| [no-join-unreachable-loop](scenarios/branches/no-join-unreachable-loop.sail) | 分支 | 按探针和形状 | 不可达的无出口循环挡住静态汇合 |
| [one-inner](scenarios/branches/one-inner.sail) | 分支 | 应合并 | 只在外层一臂再分叉 |
| [pure-call](scenarios/branches/pure-call.sail) | 分支 | 应合并 | 单臂调用纯函数 |
| [six-branches-carry-state](scenarios/branches/six-branches-carry-state.sail) | 分支 | 按探针和形状 | 六个分支逐次更新同一组数据 |
| [three-match](scenarios/branches/three-match.sail) | 分支 | 应合并 | 三路 match 共用后继 |
| [union-tree-payload-arm-first](scenarios/branches/union-tree-payload-arm-first.sail) | 分支 | 应合并 | P("a")、Q(())、P("c") 的分组 |
| [union-tree-unit-arm-first](scenarios/branches/union-tree-unit-arm-first.sail) | 分支 | 应合并 | P("a")、Q(())、P("c") 的分组 |
| [unsatisfiable-region-exit](scenarios/branches/unsatisfiable-region-exit.sail) | 分支 | 按探针和形状 | 互斥假设使区域出口不可满足 |
| [arm-cycle-noop](scenarios/effects/arm-cycle-noop.sail) | 状态与事件 | 按探针和形状 | 分支内推进外部周期的合并对照 |
| [arm-cycle-tick](scenarios/effects/arm-cycle-tick.sail) | 状态与事件 | 按探针和形状 | 分支内推进外部周期 |
| [conditional-branch-announcement](scenarios/effects/conditional-branch-announcement.sail) | 状态与事件 | 按探针和形状 | 单臂公告分支目标后汇合 |
| [cycle-count-survives-fork](scenarios/effects/cycle-count-survives-fork.sail) | 状态与事件 | 按探针和形状 | 普通分叉保留入口周期数 |
| [disjoint-writes](scenarios/effects/disjoint-writes.sail) | 状态与事件 | 应合并 | 两臂写不同寄存器 |
| [four-register-reads](scenarios/effects/four-register-reads.sail) | 状态与事件 | 应合并 | 四个结果组各自读取 R |
| [guarded-cycle-count-progress](scenarios/effects/guarded-cycle-count-progress.sail) | 状态与事件 | 按探针和形状 | 跨分支累加并读回完整周期数 |
| [guarded-vector-read-assertion](scenarios/effects/guarded-vector-read-assertion.sail) | 状态与事件 | 按探针和形状 | 通过检查的寄存器向量写入保持读取断言 |
| [init-slot](scenarios/effects/init-slot.sail) | 状态与事件 | 应合并 | 单臂初始化寄存器 |
| [opposite-register-write-order](scenarios/effects/opposite-register-write-order.sail) | 状态与事件 | 按探针和形状 | 交换独立寄存器写序 |
| [reached-print-in-arm](scenarios/effects/reached-print-in-arm.sail) | 状态与事件 | 按探针和形状 | 实际到达打印效应的分支 |
| [read-call](scenarios/effects/read-call.sail) | 状态与事件 | 应合并 | 臂内调用读寄存器函数 |
| [register-order](scenarios/effects/register-order.sail) | 状态与事件 | 应合并 | 交换两个独立寄存器的写入次序 |
| [register-read](scenarios/effects/register-read.sail) | 状态与事件 | 应合并 | 从两臂读取不同寄存器 |
| [same-register-diff-value](scenarios/effects/same-register-diff-value.sail) | 状态与事件 | 应合并 | 同一寄存器接收两种值 |
| [short-circuited-reserved-call](scenarios/effects/short-circuited-reserved-call.sail) | 状态与事件 | 应合并 | 具体为假的条件短路掉有状态原语 |
| [write-call](scenarios/effects/write-call.sail) | 状态与事件 | 应合并 | 臂内调用写寄存器函数 |
| [affine-base-index](scenarios/loops/affine-base-index.sail) | 循环 | 按探针和形状 | 观察仿射下标写回后的寄存器值和 ITE 层数 |
| [bounded-early-exit](scenarios/loops/bounded-early-exit.sail) | 循环 | 应合并 | 三级上界、按数据提前退出（pt_walk 形状）：不拆、出口合并 |
| [bounded-loop-common-tail](scenarios/loops/bounded-loop-common-tail.sail) | 循环 | 应合并 | 零至三次迭代之后执行公共尾段 |
| [bounded-loop-writes-ram-prefix](scenarios/loops/bounded-loop-writes-ram-prefix.sail) | 循环 | 按探针和形状 | 有界循环改写 RAM 前缀 |
| [control-and-data](scenarios/loops/control-and-data.sail) | 循环 | 部分合并 | 段数与写入数据同时不同：只按段数拆，数据仍合并 |
| [descending-index](scenarios/loops/descending-index.sail) | 循环 | 应合并 | 层号递减时的组合下标 |
| [finite-recursion](scenarios/loops/finite-recursion.sail) | 循环 | 应合并 | 有限深度的递归展开与出口汇合 |
| [fixed-loop-body-merge](scenarios/loops/fixed-loop-body-merge.sail) | 循环 | 应合并 | 常量四轮循环，每轮内的分支照常汇合 |
| [loop-arm-explicit-exit](scenarios/loops/loop-arm-explicit-exit.sail) | 循环 | 按探针和形状 | 循环内显式终止 |
| [loop-arm-nonreturning-call](scenarios/loops/loop-arm-nonreturning-call.sail) | 循环 | 按探针和形状 | 循环内调用无正常返回的函数 |
| [loop-arm-uncaught-exception](scenarios/loops/loop-arm-uncaught-exception.sail) | 循环 | 按探针和形状 | 循环内未捕获异常到达占位返回 |
| [loop-early-exit-late-write](scenarios/loops/loop-early-exit-late-write.sail) | 循环 | 应合并 | 循环提前退出与第三轮寄存器写入 |
| [loop-early-exit-ram](scenarios/loops/loop-early-exit-ram.sail) | 循环 | 应合并 | 逐轮写 RAM 并按位提前退出 |
| [loop-early-store-return](scenarios/loops/loop-early-store-return.sail) | 循环 | 应合并 | 两次迭代的循环里任一次可提前返回 |
| [loop-exit-ram-tail](scenarios/loops/loop-exit-ram-tail.sail) | 循环 | 应合并 | 循环退出后共用 RAM 回读尾段 |
| [loop-first-set-return](scenarios/loops/loop-first-set-return.sail) | 循环 | 按探针和形状 | 循环按最低置位提前返回 |
| [loop-local-table-proof](scenarios/loops/loop-local-table-proof.sail) | 循环 | 部分合并 | 各轮独立的表读与有限比较 |
| [loop-register-readback](scenarios/loops/loop-register-readback.sail) | 循环 | 应合并 | 逐轮写后读与循环寄存器后态 |
| [loop-split-descending-first-read](scenarios/loops/loop-split-descending-first-read.sail) | 循环 | 应合并 | 倒序首笔地址不同的两片保留各自读取 |
| [loop-split-shared-exit](scenarios/loops/loop-split-shared-exit.sail) | 循环 | 部分合并 | 循环拆片后的提前退出与跨段 RAM 读写 |
| [loop-split-shared-first-read](scenarios/loops/loop-split-shared-first-read.sail) | 循环 | 应合并 | 升序拆片共用首笔表读取 |
| [nested-inner-count](scenarios/loops/nested-inner-count.sail) | 循环 | 部分合并 | 外层常量两轮，内层次数由每轮一个输入位决定 |
| [prior-write-controls-exit](scenarios/loops/prior-write-controls-exit.sail) | 循环 | 应合并 | 下一轮读上轮写入的数据，据此提前退出 |
| [reassigned-loop-control](scenarios/loops/reassigned-loop-control.sail) | 循环 | 部分合并 | 首轮改写剩余次数，后轮按新取值退出 |
| [reused-control-and-exit-data](scenarios/loops/reused-control-and-exit-data.sail) | 循环 | 应合并 | 同一个段数控制两个循环，并在出口作为写入数据 |
| [round-guard-no-growth](scenarios/loops/round-guard-no-growth.sail) | 循环 | 部分合并 | 四轮“检查→写→读表”，任一轮检查失败即退出：每轮守卫精确包含前轮检查 |
| [same-control-diff-data](scenarios/loops/same-control-diff-data.sail) | 循环 | 应合并 | 四个 arm 控制结构相同、只差写入常量：合并成一条，不拆 |
| [shared-flag-value-arms](scenarios/loops/shared-flag-value-arms.sail) | 循环 | 按探针和形状 | 多轮标志值共享上一轮结果 |
| [shifted-bounds-share-iterations](scenarios/loops/shifted-bounds-share-iterations.sail) | 循环 | 应合并 | 相同轮数的不同起点共享一次展开 |
| [slice-by-segment-count](scenarios/loops/slice-by-segment-count.sail) | 循环 | 应合并 | 按段数拆片，使用具体端点写入切片后汇合 |
| [slot-select-start-split](scenarios/loops/slot-select-start-split.sail) | 循环 | 应合并 | 按具体起点拆片，片内逐槽加一后汇合 |
| [split-count-then-remerge](scenarios/loops/split-count-then-remerge.sail) | 循环 | 部分合并 | 段数由地址低位决定：入口按段数拆开，出口再合并 |
| [split-store-loop](scenarios/loops/split-store-loop.sail) | 循环 | 应合并 | 按地址低位拆成 1、2、4 次子写的循环 |
| [unequal-loops](scenarios/loops/unequal-loops.sail) | 循环 | 应合并 | 两臂执行不同次数的有界循环 |
| [unsigned-field-endpoint](scenarios/loops/unsigned-field-endpoint.sail) | 循环 | 按探针和形状 | 无符号字段控制循环轮数 |
| [while-zero-repeat-first](scenarios/loops/while-zero-repeat-first.sail) | 循环 | 应合并 | 同一界限下，while 可零轮而 repeat 先执行一轮 |
| [arm-store-one-byte](scenarios/memory/arm-store-one-byte.sail) | 内存 | 按探针和形状 | 分支内出现零字节写的合并对照 |
| [arm-store-zero-bytes](scenarios/memory/arm-store-zero-bytes.sail) | 内存 | 按探针和形状 | 分支内出现零字节写 |
| [device-access-width](scenarios/memory/device-access-width.sail) | 内存 | 应合并 | 符号访存宽度下的设备读写 |
| [different-memory-events](scenarios/memory/different-memory-events.sail) | 内存 | 应合并 | 保留不同数量的访存事件 |
| [event-only-conditional-write](scenarios/memory/event-only-conditional-write.sail) | 内存 | 按探针和形状 | 没有 RAM 回调的条件写 |
| [load-address](scenarios/memory/load-address.sail) | 内存 | 应合并 | 两臂从不同地址读取 |
| [load-conditional](scenarios/memory/load-conditional.sail) | 内存 | 应合并 | 只在一个分支读取 |
| [load-same](scenarios/memory/load-same.sail) | 内存 | 应合并 | 两臂从同地址读取 |
| [memory-order](scenarios/memory/memory-order.sail) | 内存 | 应合并 | 两笔写的顺序相反 |
| [misaligned-access-boundary](scenarios/memory/misaligned-access-boundary.sail) | 内存 | 按探针和形状 | 跨边界非对齐访存保留异常前的访问 |
| [misaligned-access-policy](scenarios/memory/misaligned-access-policy.sail) | 内存 | 应合并 | PBMT 覆盖静态非对齐策略的补充对照 |
| [misaligned-access-regions](scenarios/memory/misaligned-access-regions.sail) | 内存 | 应合并 | 非对齐访存的 PMA 和 PBMT 策略 |
| [misaligned-access-split](scenarios/memory/misaligned-access-split.sail) | 内存 | 应合并 | DRAM 非对齐访存的字节与对齐块拆分 |
| [overlapping-writes-readback](scenarios/memory/overlapping-writes-readback.sail) | 内存 | 按探针和形状 | 重叠写按字节保序后共用读回 |
| [positive-width-common-tail](scenarios/memory/positive-width-common-tail.sail) | 内存 | 应合并 | 按正字节宽度读取后回到公共尾段 |
| [ram-read-after-decided-guard](scenarios/memory/ram-read-after-decided-guard.sail) | 内存 | 应合并 | 按结果标签分支后，已定的成功／失败合并条件不再留在 RAM 里 |
| [read-address-constant](scenarios/memory/read-address-constant.sail) | 内存 | 按探针和形状 | 活臂按符号地址访存的合并对照 |
| [read-address-symbolic](scenarios/memory/read-address-symbolic.sail) | 内存 | 按探针和形状 | 活臂按符号地址访存 |
| [read-width-constant](scenarios/memory/read-width-constant.sail) | 内存 | 按探针和形状 | 活臂读取一或两字节的合并对照 |
| [read-width-symbolic](scenarios/memory/read-width-symbolic.sail) | 内存 | 按探针和形状 | 活臂读取一或两字节 |
| [register-ram-order](scenarios/memory/register-ram-order.sail) | 内存 | 应合并 | 两臂读回同一 RAM 初值并写入各自地址 |
| [shared-fault](scenarios/memory/shared-fault.sail) | 内存 | 应合并 | 物理检查失败与设备拒绝返回同一错误 |
| [store-address](scenarios/memory/store-address.sail) | 内存 | 应合并 | 不同地址写相同字节 |
| [store-same](scenarios/memory/store-same.sail) | 内存 | 应合并 | 同地址写不同字节 |
| [symbolic-memory-read](scenarios/memory/symbolic-memory-read.sail) | 内存 | 应合并 | 保留符号访存读值 |
| [symbolic-read-width-high-byte](scenarios/memory/symbolic-read-width-high-byte.sail) | 内存 | 按探针和形状 | 读取不同位宽的高字节 |
| [symbolic-store-or-device](scenarios/memory/symbolic-store-or-device.sail) | 内存 | 应合并 | 区域内按符号写宽写 RAM，另一臂写寄存器 |
| [translation-error-skips-store](scenarios/memory/translation-error-skips-store.sail) | 内存 | 应合并 | 译址 Err 提前返回，Ok 臂按符号写宽写内存 |
| [unconditional-variable-width-read](scenarios/memory/unconditional-variable-width-read.sail) | 内存 | 应合并 | 读取一或两字节 |
| [unconditional-variable-width-write](scenarios/memory/unconditional-variable-width-write.sail) | 内存 | 应合并 | 写入一或两字节 |
| [write-width-constant](scenarios/memory/write-width-constant.sail) | 内存 | 按探针和形状 | 活臂写入一或两字节的合并对照 |
| [write-width-symbolic](scenarios/memory/write-width-symbolic.sail) | 内存 | 按探针和形状 | 活臂写入一或两字节 |
| [zero-byte-store-preserves-ram](scenarios/memory/zero-byte-store-preserves-ram.sail) | 内存 | 按探针和形状 | 零字节写保留 RAM 旧值 |
| [arm-reference-distinct](scenarios/references/arm-reference-distinct.sail) | 引用 | 按探针和形状 | 活跃寄存器引用汇合后读取 |
| [arm-reference-same](scenarios/references/arm-reference-same.sail) | 引用 | 按探针和形状 | 两臂在汇合点保留不同的寄存器引用的合并对照 |
| [callee-indirect-register-write](scenarios/references/callee-indirect-register-write.sail) | 引用 | 按探针和形状 | 经调用写入寄存器引用 |
| [early-return-guarded-reference-format](scenarios/references/early-return-guarded-reference-format.sail) | 引用 | 按探针和形状 | 提前返回、寄存器引用和符号字符串组合 |
| [guarded-register-reference-write](scenarios/references/guarded-register-reference-write.sail) | 引用 | 按探针和形状 | 活跃寄存器引用汇合后写入 |
| [indexed-reference-caller](scenarios/references/indexed-reference-caller.sail) | 引用 | 按探针和形状 | 按下标选择引用后只进入一次读者 |
| [indirect-write-in-callee](scenarios/references/indirect-write-in-callee.sail) | 引用 | 按探针和形状 | 分支内调用经引用写寄存器的函数 |
| [reference-index-constant](scenarios/references/reference-index-constant.sail) | 引用 | 按探针和形状 | 符号下标选择不同的寄存器引用的合并对照 |
| [reference-index-symbolic](scenarios/references/reference-index-symbolic.sail) | 引用 | 按探针和形状 | 符号下标选择不同的寄存器引用 |
| [register-index-rounds](scenarios/references/register-index-rounds.sail) | 引用 | 按探针和形状 | 按寄存器组下标拆片，三轮读写共用一个选择 |
| [register-write-direct](scenarios/references/register-write-direct.sail) | 引用 | 按探针和形状 | 经寄存器引用间接写的合并对照 |
| [register-write-indirect](scenarios/references/register-write-indirect.sail) | 引用 | 按探针和形状 | 经寄存器引用间接写 |
| [scoped-register-reference-read](scenarios/references/scoped-register-reference-read.sail) | 引用 | 按探针和形状 | 内层局部引用解引用后汇合 |
| [scoped-register-reference-write](scenarios/references/scoped-register-reference-write.sail) | 引用 | 按探针和形状 | 分支内引用失活后汇合 |
| [union-guarded-register-reference](scenarios/references/union-guarded-register-reference.sail) | 引用 | 按探针和形状 | union 汇合同时保留标签和引用载荷 |
| [union-reference-distinct](scenarios/references/union-reference-distinct.sail) | 引用 | 按探针和形状 | 同一 union 构造子的不同寄存器引用 |
| [union-reference-same](scenarios/references/union-reference-same.sail) | 引用 | 按探针和形状 | 同一 union 构造子的不同寄存器引用的合并对照 |
| [concrete-diff-string](scenarios/strings/concrete-diff-string.sail) | 字符串 | 应合并 | 合并后继续消费不同的具体字符串 |
| [early-return-reference-width-format](scenarios/strings/early-return-reference-width-format.sail) | 字符串 | 按探针和形状 | 提前返回与按输入位宽格式化引用读值 |
| [equal-string](scenarios/strings/equal-string.sail) | 字符串 | 应合并 | 比较相同具体字符串 |
| [format-merged-symbolic-bits](scenarios/strings/format-merged-symbolic-bits.sail) | 字符串 | 按探针和形状 | 格式化合并后的符号位向量 |
| [format-width-constant](scenarios/strings/format-width-constant.sail) | 字符串 | 按探针和形状 | 格式化需要完整的具体值候选的合并对照 |
| [format-width-symbolic](scenarios/strings/format-width-symbolic.sail) | 字符串 | 按探针和形状 | 格式化需要完整的具体值候选 |
| [formatted-string-predicate](scenarios/strings/formatted-string-predicate.sail) | 字符串 | 按探针和形状 | 按格式化字符串的相等条件分组 |
| [four-fragments](scenarios/strings/four-fragments.sail) | 字符串 | 应合并 | 四个片段按兼容性汇合 |
| [four-level-middle-incompatible](scenarios/strings/four-level-middle-incompatible.sail) | 字符串 | 部分合并 | 四层嵌套，中间层失败，内外两侧都有已合并内容 |
| [group-live-labels-before-last-use](scenarios/strings/group-live-labels-before-last-use.sail) | 字符串 | 应合并 | 字符串最后一次使用后合并结果 |
| [guarded-zero-format-preserves-prefix-write](scenarios/strings/guarded-zero-format-preserves-prefix-write.sail) | 字符串 | 应合并 | 内层汇合后格式化已约束的符号位，整体合并为一条路径 |
| [inner-join-format-guarded-zero](scenarios/strings/inner-join-format-guarded-zero.sail) | 字符串 | 按探针和形状 | 内层汇合后格式化符号位 |
| [inner-join-format-literal-zero](scenarios/strings/inner-join-format-literal-zero.sail) | 字符串 | 按探针和形状 | 内层汇合后格式化符号位的合并对照 |
| [inner-live-string-labels](scenarios/strings/inner-live-string-labels.sail) | 字符串 | 按探针和形状 | 内外分支的字符串汇合后共用续接 |
| [nested-live-string-labels](scenarios/strings/nested-live-string-labels.sail) | 字符串 | 按探针和形状 | 四层分支的字符串汇合后共用续接 |
| [overlapping-string-label-sets](scenarios/strings/overlapping-string-label-sets.sail) | 字符串 | 应合并 | 外层两臂的标签集合分别是 {b,c} 和 {c,d} |
| [overwrite-dead-string-at-join](scenarios/strings/overwrite-dead-string-at-join.sail) | 字符串 | 按探针和形状 | 顶层区域汇合后立即覆盖字符串 |
| [print-concatenated-symbolic-string](scenarios/strings/print-concatenated-symbolic-string.sail) | 字符串 | 按探针和形状 | 拼接并打印符号字符串 |
| [reverse-string-mapping](scenarios/strings/reverse-string-mapping.sail) | 字符串 | 按探针和形状 | 符号名字作为反向映射输入 |
| [sequential-live-string-groups](scenarios/strings/sequential-live-string-groups.sail) | 字符串 | 按探针和形状 | 两个顺序区域汇合时复用相同的 s2 取值 |
| [sequential-live-string-labels](scenarios/strings/sequential-live-string-labels.sail) | 字符串 | 按探针和形状 | 顺序区域传递字符串后共用续接 |
| [three-distinct-live-label-groups](scenarios/strings/three-distinct-live-label-groups.sail) | 字符串 | 部分合并 | 标签两两不同的片段不得过度合并 |
| [three-live-string-labels](scenarios/strings/three-live-string-labels.sail) | 字符串 | 按探针和形状 | 三种字符串标签汇合后共用续接 |
| [two-level-inner-incompatible](scenarios/strings/two-level-inner-incompatible.sail) | 字符串 | 部分合并 | 内层不能合并，外层仍合并 |
| [union-same-tag-distinct-string](scenarios/strings/union-same-tag-distinct-string.sail) | 字符串 | 应合并 | 比较同一标签的不同字符串 |
| [union-string-payload-strict](scenarios/strings/union-string-payload-strict.sail) | 字符串 | 按探针和形状 | 同一联合标签的不可合并字符串载荷 |
| [after-inner-join-exit](scenarios/terminals/after-inner-join-exit.sail) | 终态 | 按探针和形状 | 汇合内层分支后退出 |
| [after-inner-join-fallthrough](scenarios/terminals/after-inner-join-fallthrough.sail) | 终态 | 按探针和形状 | 汇合内层分支后退出的合并对照 |
| [arm-assertion-literal-true](scenarios/terminals/arm-assertion-literal-true.sail) | 终态 | 按探针和形状 | 分支内断言仍依赖符号输入的合并对照 |
| [arm-assertion-symbolic-false](scenarios/terminals/arm-assertion-symbolic-false.sail) | 终态 | 按探针和形状 | 分支内断言仍依赖符号输入 |
| [arm-call-nonreturning](scenarios/terminals/arm-call-nonreturning.sail) | 终态 | 按探针和形状 | 分支调用无正常返回的函数 |
| [arm-call-returning](scenarios/terminals/arm-call-returning.sail) | 终态 | 按探针和形状 | 分支调用无正常返回的函数的合并对照 |
| [arm-early-return](scenarios/terminals/arm-early-return.sail) | 终态 | 应合并 | 臂内提前返回 |
| [assert-leaf](scenarios/terminals/assert-leaf.sail) | 终态 | 部分合并 | 失败断言是独立错误出口 |
| [assertion-with-normal-join](scenarios/terminals/assertion-with-normal-join.sail) | 终态 | 保留独立流 | 臂内符号断言失败与正常路径汇合 |
| [callee-arm-exception-caught](scenarios/terminals/callee-arm-exception-caught.sail) | 终态 | 应合并 | 调用方捕获臂内异常 |
| [callee-branch-returns-unit](scenarios/terminals/callee-branch-returns-unit.sail) | 终态 | 按探针和形状 | 调用后的异常检查的合并对照 |
| [callee-branch-throws-uncaught](scenarios/terminals/callee-branch-throws-uncaught.sail) | 终态 | 按探针和形状 | 调用后的异常检查 |
| [caught-exception-at-caller](scenarios/terminals/caught-exception-at-caller.sail) | 终态 | 按探针和形状 | 调用方捕获异常后汇合 |
| [conditional-arm-call-returns-unit](scenarios/terminals/conditional-arm-call-returns-unit.sail) | 终态 | 按探针和形状 | 异常占位返回的合并对照 |
| [conditional-arm-call-throws-uncaught](scenarios/terminals/conditional-arm-call-throws-uncaught.sail) | 终态 | 按探针和形状 | 异常占位返回 |
| [direct-arm-exit](scenarios/terminals/direct-arm-exit.sail) | 终态 | 按探针和形状 | 一臂直接退出 |
| [direct-arm-fallthrough](scenarios/terminals/direct-arm-fallthrough.sail) | 终态 | 按探针和形状 | 一臂直接退出的合并对照 |
| [early-return-or-call](scenarios/terminals/early-return-or-call.sail) | 终态 | 按探针和形状 | 提前返回与调用后返回 |
| [early-return-with-state](scenarios/terminals/early-return-with-state.sail) | 终态 | 按探针和形状 | 显式分支中提前返回并写寄存器 |
| [exit-with-normal-join](scenarios/terminals/exit-with-normal-join.sail) | 终态 | 保留独立流 | 显式退出与三个正常臂共享分支 |
| [guarded-assertion-with-normal-join](scenarios/terminals/guarded-assertion-with-normal-join.sail) | 终态 | 保留独立流 | 分支将断言失败输入隔离成叶子 |
| [mixed-terminal-guards](scenarios/terminals/mixed-terminal-guards.sail) | 终态 | 按探针和形状 | 三类错误终态与两个正常分支共用入口 |
| [nested-early-return](scenarios/terminals/nested-early-return.sail) | 终态 | 按探针和形状 | 嵌套分支从内层提前返回 |
| [nonreturning-call-with-normal-join](scenarios/terminals/nonreturning-call-with-normal-join.sail) | 终态 | 保留独立流 | 不返回的调用与三个正常臂共享分支 |
| [transparent-exception-wrapper](scenarios/terminals/transparent-exception-wrapper.sail) | 终态 | 应合并 | 透明包装转发异常，祖先只捕获 E |
| [boolean](scenarios/values/boolean.sail) | 值 | 应合并 | 读回不同布尔值 |
| [distinct-int](scenarios/values/distinct-int.sail) | 值 | 应合并 | 读回不同具体整数 |
| [enum](scenarios/values/enum.sail) | 值 | 应合并 | 比较不同枚举成员 |
| [equal-int](scenarios/values/equal-int.sail) | 值 | 应合并 | 读回相同具体整数 |
| [equal-symbol](scenarios/values/equal-symbol.sail) | 值 | 应合并 | 复用同一个符号值 |
| [i64-bridge](scenarios/values/i64-bridge.sail) | 值 | 应合并 | 三个 I64 片段 3、符号值、7 |
| [integer-return-from-mapping](scenarios/values/integer-return-from-mapping.sail) | 值 | 应合并 | 直接返回 mapping 正向映射的整数 |
| [integer-return-from-match](scenarios/values/integer-return-from-match.sail) | 值 | 应合并 | 直接返回 match 选出的整数 |
| [let-scope](scenarios/values/let-scope.sail) | 值 | 应合并 | 分支内同名 let |
| [list](scenarios/values/list.sail) | 值 | 应合并 | 读取等长列表的首项 |
| [live-value-undefined](scenarios/values/live-value-undefined.sail) | 值 | 按探针和形状 | 汇合后仍读未指定值 |
| [live-value-zero](scenarios/values/live-value-zero.sail) | 值 | 按探针和形状 | 汇合后仍读未指定值的合并对照 |
| [local-reassign](scenarios/values/local-reassign.sail) | 值 | 应合并 | 覆盖局部变量 |
| [mixed-bits](scenarios/values/mixed-bits.sail) | 值 | 应合并 | 区分常量位和符号位 |
| [mixed-int](scenarios/values/mixed-int.sail) | 值 | 应合并 | 读回具体与符号整数 |
| [option-tag](scenarios/values/option-tag.sail) | 值 | 应合并 | 辨别 Some 和 None |
| [overlay-vector](scenarios/values/overlay-vector.sail) | 值 | 应合并 | 符号下标向量跨分支读写和寄存器出口 |
| [struct](scenarios/values/struct.sail) | 值 | 应合并 | 读取结构体的两个字段 |
| [two-symbols](scenarios/values/two-symbols.sail) | 值 | 应合并 | 区分两个符号表达式 |
| [union-equal](scenarios/values/union-equal.sail) | 值 | 应合并 | 区分 union 的相同标签与相同负载 |
| [union-same-tag-distinct-payload](scenarios/values/union-same-tag-distinct-payload.sail) | 值 | 应合并 | 区分 union 的相同标签与不同负载 |
| [union-tag](scenarios/values/union-tag.sail) | 值 | 应合并 | 区分 union 的不同标签与单位负载 |
| [value-concrete-diff-bits](scenarios/values/value-concrete-diff-bits.sail) | 值 | 应合并 | 合并两个不同的等宽位向量 |
| [vector-element-read](scenarios/values/vector-element-read.sail) | 值 | 应合并 | 读取定长向量的元素 |
| [vector-index-constant](scenarios/values/vector-index-constant.sail) | 值 | 按探针和形状 | 向量原语消费符号下标的合并对照 |
| [vector-index-symbolic](scenarios/values/vector-index-symbolic.sail) | 值 | 按探针和形状 | 向量原语消费符号下标 |
| [affine-slice](scenarios/widths/affine-slice.sail) | 位宽 | 应合并 | 层号乘加得到同宽切片 |
| [chosen-slice-size](scenarios/widths/chosen-slice-size.sail) | 位宽 | 应合并 | 独立选择层号与每级位数 |
| [distinct-width](scenarios/widths/distinct-width.sail) | 位宽 | 应合并 | 辨别不同位宽 |
| [extend-width](scenarios/widths/extend-width.sail) | 位宽 | 应合并 | 按映射位宽切片并比较两种扩展 |
| [integer-slice-symbolic-width](scenarios/widths/integer-slice-symbolic-width.sail) | 位宽 | 应合并 | 以符号位宽切片有符号整数 |
| [prefix-count-symbolic-width](scenarios/widths/prefix-count-symbolic-width.sail) | 位宽 | 应合并 | 以前缀置位数构造两种宽度的向量元素 |
| [symbolic-bitwidth-abstract](scenarios/widths/symbolic-bitwidth-abstract.sail) | 位宽 | 应合并 | 抽象调用的变长实参随守卫交付 |
| [symbolic-level-mask](scenarios/widths/symbolic-level-mask.sail) | 位宽 | 按探针和形状 | 超级页层级决定掩码位宽 |
| [translate-result](scenarios/widths/translate-result.sail) | 位宽 | 应合并 | 从 Bare 提前返回到翻译结果 |
| [two-consumers](scenarios/widths/two-consumers.sail) | 位宽 | 应合并 | 同一个宽度同时用于切片和整数比较 |
| [union-payload-length-and-data](scenarios/widths/union-payload-length-and-data.sail) | 位宽 | 按探针和形状 | 同一 union 构造子汇合后保留载荷位宽 |
| [union-payload-length-test](scenarios/widths/union-payload-length-test.sail) | 位宽 | 应合并 | 读取同一构造子的负载宽度 |
| [union-payload-width-distinct](scenarios/widths/union-payload-width-distinct.sail) | 位宽 | 按探针和形状 | 同一 union 构造子的不同载荷位宽 |
| [union-payload-width-same](scenarios/widths/union-payload-width-same.sail) | 位宽 | 按探针和形状 | 同一 union 构造子的不同载荷位宽的合并对照 |
| [union-width-append](scenarios/widths/union-width-append.sail) | 位宽 | 应合并 | 检查负载长度，再拼接和扩展 |
| [union-width-tag](scenarios/widths/union-width-tag.sail) | 位宽 | 应合并 | 调用者只检查 Ok 标签 |
| [vpn-index](scenarios/widths/vpn-index.sail) | 位宽 | 应合并 | 按模式选择 VPN 每级位数后切片 |
