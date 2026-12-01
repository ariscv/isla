# 路径合并场景测试

[scenarios/](scenarios/) 按功能分子目录，各目录内每个 `.sail` 文件定义一个独立场景。文件开头的 Sail 注释是 TOML 元数据，下面是可编译的 Sail。用同名的 `.off.shape` 和 `.shape` 分别登记关闭合并与开启合并的守卫形状。运行器用 Sail 插件编译夹具，用 property 的 `--join-probe` 和 `--dump-paths` 测量实际续接，用形状文件和 [守卫检查器](../property/include/check_paths.rb) 生成交付形状诊断。既有内层合并用例、原命令和设计依据见 [内层合并验收](../property/README-nested-merge.md)及[骨架审核](REVIEW.md)。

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
| 求解器选项 | 采用求解器缺省 | 同 B64 | 应用完整的求解配置，含未知结果策略、无 SMT、有限域和位向量改写 |
| 断言与过滤 | 缺省悲观断言；夹具采用 plain 配置，按场景导出失败断言或未捕获异常 | 同 B64 | 乐观断言；按配置过滤模式匹配失败和指定模型异常，可应用函数或源码范围规则 |
| 顺序 RAM | 由场景 `sequential_ram` 启用 64 位地址的顺序数组；安装参数中的独占写选项为 `false` | 同 B64 | 在构造出的初始内存上缺省安装顺序数组，独占写选项为 `true`；`ISLA_RISCV_MEMORY_MODEL=fresh` 关闭数组 |

入口设置和区域初始化见源码。 [property B64](../../src/property.rs) · [property B129](../../src/property129.rs) · [路径收集与 RAM](../../src/property/paths.rs) · [isarch 求解配置](../../src/isarch_main.rs) · [符号 DAG 执行限额](../../isla-lib/src/executor/execution_limits.rs) · [区域访问记录](../../isla-lib/src/executor/region_merge.rs) · [isarch 顺序内存](../../src/isarch/memory_model.rs)

纯 JSON 夹具可用同一个 Z3 运行，无需编译 Sail 或 property。

```sh
python3 -m unittest discover -s test/path-merge
```

[按层级计算掩码](scenarios/values/symbolic-level-mask.sail) 在三种模式下均核对掩码写回探针覆盖的输入，并逐一检查四种输入层级的掩码结果。[观察抽象原语的变长实参](scenarios/values/symbolic-bitwidth-abstract.sail) 将同一个掩码传给抽象原语，逐输入检查四种实参位宽。合并模式要求调用后的续接覆盖全部输入，仍按位宽拆开的实现差距单独登记。

## 新增场景

用 `value-concrete-diff-bits.sail` 的 [完整样例](scenarios/values/value-concrete-diff-bits.sail) 起步。按功能选择子目录，使用全局唯一的短英文名，小写词之间用连字符。源码通常 5–20 行，使用 Sail 标准库和 property 的共用配置。

1. 把输入位写到专用寄存器。在 TOML 的 `inputs` 中按位宽登记这些寄存器。符号条件和影响观测的自由选择都应有对应输入。场景会穷举登记的有限输入域，通常只需几位。
2. 在 `prop` 中执行候选代码，把它的返回值写入 `out_value`，再返回布尔性质。可以用无分叉的独立规格校验候选返回值。复合值在 Sail 里投影成可区别各结果的整数、布尔值或位向量。把要比较的后态寄存器写入 `registers`。这些寄存器在每条完成路径上都应已初始化。
3. 从 Sail 控制流推出每个终态的输入守卫，用完整的输入行表示。若需要对比历史交付形状，可另附 `.off.shape`、`.shape` 或 `.long.shape` 供诊断。
4. 从 Sail 推出每个可达输入的终态、返回值、所选寄存器的后态和事件，并用 `expected_outcomes` 核对。涉及读操作时使用 `accesses`，登记读写、地址、字节数和数据。可在同一列表中登记寄存器读写和抽象原语。场景期望与各模式对照共用下表的事件顺序规则。 [单臂读取的逐输入结果](scenarios/state-events/load-conditional.sail)
5. 在预期的汇合点插入不改变状态的 Sail 函数调用，在 `join_probes` 写出各模式下每次调用应覆盖的输入。必要时在臂内或循环体内另加探针，核对哪些输入在到达汇合点前仍应分开。

| 字段 | 意义及默认值 |
| --- | --- |
| `id`、`group` | 分别来自文件名（不含后缀）和直接上级目录名。显式填写时须一致。 |
| `title`、`intent` | 审阅标题和一句话能力要求。默认使用场景名和通用说明，新增用例宜写具体要求。 |
| `inputs` | 观测寄存器名到正位宽的表。默认 `{}`，即没有外部输入。 |
| `observe`、`registers` | 候选返回值寄存器默认 `out_value`。其他后态寄存器默认空列表。 |
| `assertion_inputs` | 失败断言应覆盖的完整输入取值列表。每个取值按 `inputs` 的顺序填写。省略时沿用普通性质判定。 |
| `expect_paths_unmerged`、`expect_paths_merged` | 可选的历史完成路径数，写入诊断与实测数对照。 |
| `must_merge`、`must_not_merge` | 应该合并或分开保留的语义原因。都默认留空，部分分组可同时填两项。 |
| `modes` | 默认 `["off", "recursive", "flat"]`，三种都运行。 |
| `ordered_events` | 默认 `false`。执行器和判据均采用有效的 `path_merge.ordered_events`，顶层字段提供默认值。为 `true` 时比较完整的事件交错。为 `false` 时按多重集合核对读、写、寄存器事件和带实参的抽象调用。写入另按每个字节地址核对数据及内存标签等访问属性的序列，重叠写按小端拆字节，只比较同一字节的写入先后。顺序 RAM 还核对每个读字节之前的同址写入次数。 |
| `ordered_primitives` | 默认空列表。在 `ordered_events = false` 时，额外核对每个登记原语自己的实参序列。 |
| `register_reads` | 寄存器名到预期读次数的表，默认空表。对每条路径的每个可达输入检查所列寄存器的生效读次数，并与 off 比较字段路径和读值。 |
| `sequential_ram` | 开启顺序 RAM，关闭合并时也用同一数组模型。缺省关闭。 |
| `initialized_registers` | 比较所列寄存器的逐输入初始化位。也可在 `expected_outcomes` 的每个输入行写 `initialized = { R = false }`，运行器会自动观测该寄存器，无需读取其值。 |
| `assertion_failures` | 断言失败对应的完整输入列表，顺序与 `inputs` 相同。失败叶独立导出，完成路径计数只统计正常返回。 |
| `reverse_region_ready` | 另用同一份 IR 逆序选择每次同时就绪的片段，两种就绪顺序均与写死的探针分组和逐输入结果比较。缺省关闭。 |
| `merge_concrete_values` | 省略时使用执行器缺省值。内层不兼容和最少路径场景显式关闭，保留不同字符串造成的状态不兼容。 |
| `report_native_checks` | 输出 recursive 和 flat 中指定源码行的原生 Z3 查询次数。填写从 1 开始的 `line` 和非负参考值 `count`。性能回归另行观测，查询次数和诊断完整度均只供参考。 |
| `path_merge` | 逐项覆盖两套配置的标量选项。`enabled` 和 `strategy` 由运行模式指定。 |
| `const_primops` | 原语名到 Isla 值字符串的表，写入顶层 `[const_primops]`。 |
| `expected_outcomes` | 判据。按 `inputs` 顺序枚举全部可达输入，并写出 `values`、`accesses` 和终态。正常路径须返回 true。显式退出填 `terminal = "exit"`，断言失败填 `terminal = "assertion_failure"` 并登记 `assertion_failures`。未捕获异常用 `exception` 指定构造子和标量载荷。未初始化的寄存器用 `initialized = { R = false }`，此时省略其 `values` 值。 |
| `long_merged` | 长跑配置使用独立交付诊断时，填写参考 `paths` 并提供 `.long.shape`。 |
| `join_probes` | 判据。一次函数调用对应一个输入集合，每模式列出全部调用。详见下节。 |
| `excluded_inputs` | 列出 Sail 前提明确排除的有限输入。运行器仍求解这些输入，执行可达时直接 FAIL。 |
| `status`、`reason` | 默认 `ready`。标 `todo` 或 `xfail` 时填写原因。 |

访存事件逐笔比较操作、地址、字节数、数据和属性。普通 RAM 的缺省属性为 unit 类型、无标签、非独占、非取指及 `default` 区域，其他访问可在规格里填写 `kind`、`tag`、`exclusive`、`ifetch`、`region`。旧式 `writes` 列表也会检出额外的 RAM 读或抽象调用。遇到抽象内存的读值时，把能决定该字节的自由量登记为输入。符号访存读值场景把高七位限制为零，将最低位作为输入。单臂读取场景检查 `x=1` 恰好有一笔读，`x=0` 的访存序列为空。四片段读寄存器场景检查四个路径组的每个可达输入都恰好读一次 `R`。[符号访存读值](scenarios/state-events/symbolic-memory-read.sail) · [单臂读取](scenarios/state-events/load-conditional.sail) · [四片段读寄存器](scenarios/join-grouping/four-register-reads.sail)

在 `accesses` 中，用 `{ register = "R", data = "#b1" }` 登记读寄存器，用
`{ register = "R", operation = "write", data = "#b1" }` 登记实际赋值。抽象原语用
`{ primitive = "audit_observe", args = ["#b", "#b000000001"] }` 登记，`#b` 表示零位宽。
逐输入规格要求全部 RAM 读写和抽象调用，以及任一输入行登记的同类寄存器事件。某行省略这些事件即期望该输入上没有该事件。抽象原语的向量实参按槽顺序写成数组，寄存器引用写成 `{ ref = "R" }`，位向量和布尔槽逐输入重放。其他复合值可在 Sail 中投影为标量。

### 汇合点探针

下面的例子声明 `x` 为一位输入。两臂在同一处续接，off 模式分别到达一次，recursive 和 flat 都应只到达一次。

```toml
inputs = { path_x = 1 }
join_probes = [
  { probe = "probe_join_after_if", off = [[[0]], [[1]]], merged = [["*"]] },
]
```

一个探针函数对应一个静态调用位置。若要区分两个位置，分别命名。在 Sail 中定义 `function probe_join_after_if() -> unit = ()`，并在分支之后调用。也可登记已有的续接函数，或对每个独立的观测位置使用不同的无副作用函数。每个最内层数组是一组输入值，顺序由 `inputs` 决定。`["*"]` 表示全部可达输入，`[]` 表示本模式没有调用。可在探针条目中用 `long` 写出长跑配置的合并规格。

property 使用 `--join-probe <函数>` 从交付的路径导出事件。每次真正执行的调用分配一个标识，后续分叉共享此标识。同标识跨路径的生效守卫取并集，每条路径上的守卫由路径守卫与事件守卫合取。回滚或被拒的试探没有交付事件。Z3 证明对每个输入探针是否生效，再按输入集合比较调用的多重集合，忽略输出顺序及标识值。同一输入反复经过该位置时，按规格中包含该输入的分组顺序逐轮核对。独立臂的枚举顺序任意。只有跨过所测位置、改变该位置调用分组的汇合移动才可定位；两个探针之间还需区分的共同操作应有独立探针。 [内外两层探针](scenarios/control/nested-diamond.sail)

### 判据和诊断

有限场景由逐输入观测、终态守卫与 `join_probes` 决定结果。运行器对每种输入证明终态、数据和选定事件，按终态合计交付域。`expect_paths_*`、形状文件、交付叶数和内部计数供诊断。

已知探针差距按模式登记，可进一步指定配置和位宽。每项填写原因和已知的输入分组 `groups`。逐输入终态、数据、事件和调用次数须全部正确。若出现第三种分组，即使每个输入的调用次数仍然相同，该格也会 FAIL。

```toml
[[capability_xfails]]
mode = "recursive"
profile = "long"
bitvector = 64
checks = { "join_probes.probe_join_after_if" = { reason = "两臂各执行一次公共续接", groups = [[[0]], [[1]]] } }
```

`expect_rejections`、`expect_root_rejections`、`expect_local_rejections`、`root_rejection`、`expect_prefix_rejection`和 `expect_merge_records` 是诊断参考。循环诊断保留 `loop_entries`、`round_guard`、`read_data_ite`、`decided_read_ite_refs`、`symbolic_loop_decisions` 和 `refutation_windows`。内部事件次数、符号编号和诊断缺失均不影响判定。`symbolic_loop_report` 是只读 IR 的独立场景，按函数、源码位置和依赖符号核对静态报告。

## 路径 JSON

运行器使用 `--dump-paths <文件> --scenario-observations` 导出观测。同一条路径中的新增字段与外层 `guard_smtlib` 共用 SMT-LIB 符号。

- `memory_event_guards[i]` 是 `memory_events[i]` 的生效条件，两数组等长，均按执行迹顺序记录。既有 `memory_events` 对象的字段保持原样。
- `register_reads` 按执行迹顺序列出主迹的 `ReadReg`，每项有 `register`、`accessors`、`data` 和 `guard_smtlib`。寄存器读反映执行器发布的访问事件，默认合并策略可折叠重复访问。
- 守卫为 `true` 时，该事件在这条路径的全部可达输入上生效。其余条件可以是由外层 SMT-LIB 声明并约束的布尔别名。条件访存并集中，每一笔读写都有自己对应的条件。
- `join_probes` 中每项保存 `probe`、`occurrence` 和相对于外层路径的 `guard_smtlib`。空列表省略。
- `register_initialized` 保存寄存器的布尔初始化位，可引用同一守卫文本中的符号。
- `terminal: "assertion_failure"` 标记启用断言观测时导出的失败叶。失败叶同样保存到达条件和失败前的访存事件。
- `terminal: "uncaught_exception"` 标记 Sail 把仍带异常的 `arbitrary` 传到顶层的终态。`exception` 保存构造子和载荷，守卫、寄存器及先前事件照常导出。正常路径数与异常终态分开统计。

设置 `assertion_inputs` 的场景另用 `--dump-assertions` 导出失败断言。Z3 验证失败叶各自可达、其守卫并集覆盖指定的失败输入，且正常出口与失败域分开。失败断言场景的普通出口只覆盖 `x=1`，一条独立失败叶覆盖 `x=0`。 [失败断言](scenarios/control/assert-leaf.sail)

## 读结果

每格显示模式结果和实际完成路径数。Z3 对每个输入核对可完成性及各事件是否生效，证明返回值、选定寄存器和生效事件的观测在该输入下唯一。场景期望、同一输入的多条路径、off 与合并、平铺与递归、正序与逆序就绪均使用同一顺序规则。自由量未登记导致非唯一时，该场景报 FAIL。各模式的探针独立对比同一份适用规格。五片段场景通过 `--reverse-region-ready` 验证同一棵树的相反就绪次序。

| 结果 | 含义 |
| --- | --- |
| PASS | 逐输入语义和适用的探针规格均通过。 |
| FAIL | 编译、执行、求解、语义、两策略分组一致性或普通场景断言失败。 |
| XFAIL | 场景格只在标记的能力检查上失败。有限场景只接受登记过的精确探针输入分组。 |
| XPASS | 循环场景的已标记检查通过，或者使用旧式 `status = "xfail"` 的整个合并模式通过。 |
| TODO | 仅显示原因，跳过编译和执行。 |

实测通过的 `capability_xfails` 检查在汇总的「应删除的登记」中逐项标为 XPASS。有限合并能力场景仍报告格内其他检查的结果及尚未补齐的能力。

整次运行存在 FAIL 或 XPASS 时退出 1。入口参数或必需工具文件有误时退出 2。Markdown 可用于逐场景审阅，其中包含源码、预期、实测和诊断。

输出目录按场景保留 Sail 日志和 IR，按位宽、配置、模式保留配置、日志、路径和计数 JSON。`results.json` 汇总每次被测执行的区域尝试数和原生 Z3 检查数。有逐格能力检查的场景还保存每格已登记的能力缺口和实测断言差异。计数覆盖执行器及完成路径的可行性检查，Python 和 Ruby 重放的 Z3 调用在独立进程中。

## 场景索引

合并能力回归在 [merge-everything](scenarios/merge-everything/)，拒绝形状及其成功对照在 [merge-failures](scenarios/merge-failures/)，跨分支状态保存在 [global-state](scenarios/global-state/)。[混合终态](scenarios/merge-everything/mixed-terminal-guards.sail)、[重叠写后读回](scenarios/merge-everything/overlapping-writes-readback.sail) 和[按位宽格式化引用读值](scenarios/merge-everything/early-return-reference-width-format.sail) 展示了完整的逐输入规格。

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

- [出口保留独立断言](scenarios/incompatible/coi-independent-assertion.sail)
- [双臂各产生两个到达片段，同标签的片段合为两组](scenarios/incompatible/fewest-paths-equivalent-fragments.sail)
- [四层嵌套中保留深层合并与外层分组](scenarios/incompatible/four-level-middle-incompatible.sail)
- [三种不同标签分为三组](scenarios/incompatible/no-over-merge-distinct-labels.sail)
- [符号下标向量跨分支读写和寄存器出口](scenarios/incompatible/overlay-vector.sail)
- [内层汇合后格式化符号值并共享调用方续接](scenarios/incompatible/prefix-kept-after-midregion-failure.sail)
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
