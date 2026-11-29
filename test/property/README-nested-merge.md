# Sail 内层合并验收

每个性质比较 [共用 Sail 模型](include/nested_merge.sail)的返回值与独立位向量规格。递归和平铺均使用缺省的具体值合并。字符串在汇合点保留原守卫，`string_tag` 比较时直接计算符号布尔值。S1 还检查合并路径守卫覆盖所有合法的 `a` 和 `z`。

| 场景 | 关闭合并 | 递归与平铺预期 |
| --- | ---: | ---: |
| S1 | 9 | 1 |
| S2 | 9 | 1 |
| S3 | 9 | 1 |
| S4 | 12 | 1 |
| S5 | 9 | 1 |
| S6 边界 | 4 | 1 |
| S6 | 8 | 1 |
| S1 控制 | 9 | 1 |
| 错误规格 | — | 均应找到反例 |

关闭具体值合并时的字符串分组仍由 [四片段字符串分组](../path-merge/scenarios/join-grouping/four-fragments.sail)和 Rust 的 `region_merge_grouped_arrivals_keep_guards_and_register_traces` 检查。

`ruby test/run_tests.rb --property-filter '^nested_merge_'` 按 B64 和 B129 分别运行每个文件的递归、平铺及关闭合并配置。可用 `--property-bin-dir <目录>` 指定预先编译的两个 property 程序。需要 Sail、Isla Sail 插件和 PATH 中的 Z3。

`<basename>.<variant>.opts` 为每次执行提供独立 CLI 参数，`<basename>` 包含 `.sat` 或 `.unsat` 后缀。参数可用 `-C <配置>` 指定继承 `configs/plain.toml` 的 TOML 文件。旧有用例仍可使用 `<basename>.opts`。

`--expect-paths N` 核对可满足的最终完成路径数，计数失败退出 2 并列出路径。`--print-paths` 打印路径摘要。`--dump-paths <文件>` 导出 JSON，包含求解器声明与守卫断言 `guard_smtlib`、`return_value`、`merge_records` 和整寄存器写入 `register_writes`。形状文件开头声明观测寄存器和有限位宽，接着每行一个期望守卫。框架调用 Z3 核对每条路径可满足的输入集合，并比较完整集合列表。配置专用的 `.shape` 优先于同名公共文件，也可用 `ruby test/property/include/check_paths.rb <JSON> <shape>` 单独核对。

加 `--scenario-observations` 时还可导出访存和寄存器读的生效守卫。字段定义和逐输入重放入口见[场景运行器](../path-merge/README.md#路径-json)。

### 预期失败标记

`<basename>.<variant>.xfail` 用一行说明预期失败的原因。性质成立且路径断言不符时报告 XFAIL，计入成功退出。路径断言和性质均通过时报告 XPASS，整组返回非零，要求移除标记。性质不符、执行或求解出错、超时和守卫重放错误均照常失败。递归和平铺都检查路径数。S1 额外检查整域守卫。

`isla-property` 和 `isla-property129` 默认不设探索限额。显式配置仍通过 `-C` 传给执行任务。`--expect-paths` 的计数不符退出码为 2。该选项的参数无效、路径未完成或导出失败时退出 3。

## 验收记录（2026-11-18）

Isla 基于 `bebb68fd`，测试与框架提交 `fbbbc6ba`。Sail 0.20.1（`446fb477`）、Z3 `d6c9b4fbb`，B64 与 B129 均用 debug 程序、`-T 2`。两种位向量实现的路径计数和判定一致。

| 场景 | 不合并实测 | 递归实测 | 平铺实测 | 语义 | 计数与指定形状 |
| --- | ---: | ---: | ---: | --- | --- |
| S1 | 9 | 6 | 6 | 通过 | 两种合并策略均失败，预期 2 |
| S2 | 9 | 1 | 1 | 通过 | 通过 |
| S3 | 9 | 9 | 9 | 通过 | 两种合并策略均失败，预期 3 |
| S4 | 12 | 8 | 8 | 通过 | 两种合并策略均失败，预期 2 |
| S5 | 9 | 6 | 6 | 通过 | 两种合并策略均失败，预期 2 |
| S6 边界 | 4 | 2 | 2 | 通过 | 通过 |
| S6 | 8 | 4 | 4 | 通过 | 两种合并策略均失败，预期 2 |
| S1 控制 | 9 | 1 | 1 | 通过 | 通过 |
| 错误规格 | 9 | 6 | 6 | 均找到反例 | — |

S1 关闭合并时，Z3 验证了 9 个单点守卫。递归和平铺各留下 6 条，三个 a 各有两条，分别覆盖 z=1 和 z∈{2,3}。c2 与 c3 已合并，外层 a 的三个取值未在各自组内合并。[共享区域核心](../../isla-lib/src/executor/region_engine.rs#L231)先折叠同一臂的所有片段。不兼容时保留原片段，缺少把两臂按状态兼容性分组后合并的步骤。

旧基线 `966486b7` 只接入本次 property 测试基础设施，复用同一批 IR。S1 不合并 9 条，递归仍为 6 条，Z3 得到相同的六组输入。旧基线未提供平铺策略。语义检查全部通过，错误规格均找到反例。S1 在新旧版本均未达到 2 条，本用例尚未区分是否有内层失败局部化。

原 property 用例在扩展前后各运行 282 项，每种位宽各 139 通过、2 失败。两项既有失败是 `linearize_slice.unsat.sail` 和 `source_region_foreach_match.unsat.sail`，前后结果逐项一致。本次新增用例共 54 项，34 通过、20 因形状或计数断言失败。
