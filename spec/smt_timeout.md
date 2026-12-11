# Z3 timeout wrapper 与 thread-interrupt 规范

## 目标

direct wrapper 保持 commit `2b90ece465874524e4b60c639efbf90b976add69` 的 SMT 语义。可选的 `smt-thread-interrupt` 仅为受保护的 Z3 调用增加软中断 deadline，其余逻辑与 direct 相同。

## 构建实现

| 构建 | feature | 行为 |
| --- | --- | --- |
| direct | 默认 | 直接调用 Z3。传入 `--smt-timeout` 或为 `solve-state` 配置 `execution_limits.solver.model_timeout_ms` 时，提示使用 `--features smt-thread-interrupt` 并退出。 |
| thread-interrupt | `smt-thread-interrupt` | 对有时限的 CheckSat、CheckSatAssuming 和 ModelEval 调用安装 watchdog。到期后调用 `Z3_interrupt` 并等待该调用自行返回。 |

不再提供 `--z3-interrupt-grace`。thread-interrupt 是软中断：若 Z3 不响应 `Z3_interrupt`，调用线程仍会等待。

库入口从未调用 `configure_z3_timeout` 或显式传入 `None` 时，查询不限时。启用
`smt-thread-interrupt` 后可用正值设置一次逻辑查询的总限时。完整检查及其前缀证伪、
见证搜索、析取试片和模型核验共享查询入口设定的截止时间。探针已有的局部限时继续约束该探针。
独立的模型具体化仍在受保护的求值边界使用配置的限时。

`solve-state` 会复用已有的终值求解模型。需要重新求解时，在已配置的终值限时、路径剩余时间
和单次调用限时中取最短时间。

## 调用边界

feature 差异集中于 `timeout_Z3_*` 调用边界。公共 `Solver`/`Model` 保持 direct Z3 的逻辑模型；`get_var` 和 `get_exp` 不直接选择 feature，而是通过统一的模型求值路径进入对应 wrapper。

当前受保护的 operation：

- `Z3_solver_check`
- `Z3_solver_check_assumptions`
- `Z3_model_eval`

`Z3_solver_get_model`、`Z3_model_to_string`、`Z3_solver_to_string` 和
`Z3_benchmark_to_smtlib_string` 不属于软中断调用边界，直接使用 `z3-sys` API。

isarch 在查询限时到期后默认导出 SMT2 与 Z3 统计，再 panic。`silent` 模式保留结构化的
`ExecError::Smt(SmtError::Z3Timeout)`，其中包含源位置、到期时执行的操作、查询总限时、耗时和按需生成的
SMT2 文本。整场停止与查询超时重叠时传播 `ProgramStopped`。库嵌入方可以调用
`configure_smt_timeout_dump` 启用同一导出策略。

## 路径级 SMT 用时统计与超时诊断

每次受保护调用都会把 `(operation, source location, wall, 是否被中断)` 记进线程局部的
`timeout::SmtCallStats`（调用次数、累计耗时、最慢一次、被中断次数与耗时）。统计与 feature
无关、始终开启；`executor::run_loop` 在每条路径开始执行时清零，因此它就是"这条路径的"统计。

路径撞上 `--timeout` 预算（`executor::PathTimeout`）时，executor 用
`timeout::PathTimeoutDiagnostic` 把统计和预算一起输出到 `SYM_EXEC` 日志（itrace 构建下同时
记进 trace），并给出原因判定：

| 判定 | 触发条件 | 含义 |
| --- | --- | --- |
| `SmtOperationTimeouts` | 被中断调用的累计耗时 ≥ 路径预算的 50% | 少数操作打满 `--smt-timeout`，放宽 `--timeout` 无效 |
| `SlowSmtSolving` | SMT 累计耗时 ≥ active_wall 的 70% | 时间由正常求解累积而成，确实需要更多路径预算 |
| `ExecutorWork` | 其余 | 瓶颈在 executor 解释执行，不在求解器 |

direct 构建的调用没有软中断限时，判定只会落在后两类。

## CLI 与验证

- `--smt-timeout` 配置正数限时，需启用线程中断。输出选项见 [SMT 超时导出](../specs/isarch-cli.md#smt-超时导出)。
- `scripts/run.mk` 的 `Z3_TIMEOUT_IMPL` 仅接受 `direct` 或 `thread_interrupt`。
- 重点回归测试为 `cargo test --test smt_contract` 和 `cargo test --test smt_thread_interrupt --features smt-thread-interrupt`。
