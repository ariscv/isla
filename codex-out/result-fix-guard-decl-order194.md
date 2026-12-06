# 修复路径缓存事件守卫的声明顺序

## 根因

- 旧版 `STORECON` 的调试器复现与 4090 历史日志均在校验事件守卫时报告 `缓存引用未声明的常量 v52757`。段 8 的局部事件索引 77,295 读取寄存器 4,512，读取值为 `v125`。索引 77,353 才定义守卫引用的 `v52757`。旧版 `LOADRES` 也有同类问题，段 64 的局部事件索引 66,998 的读取守卫引用了索引 67,003 才定义的 `v45801`。索引从 0 开始。 [STORECON 轨迹](diagnostic/storecon-positions/gdb.log#L174176) · [LOADRES 轨迹](diagnostic/loadres-positions/gdb.log#L236756) · [4090 历史日志](../../isla-exit-obligations-sat-lowering192-20261206/codex-out/measurements/exit-obligation-sat-192-STORECON-baseline/evidence/raw.log#L175438)
- 根事务提交与汇合组交付共用 `project_register_reads`。原有投影按寄存器、访问器、读取序号和值寻找较早位置，在满足事件可见性条件后将来源守卫并入该位置。SMT 定义可以出现在两次读取之间，故较晚读取的守卫可能越过其定义。`TracePlan` 按原位置写入守卫，`PathValidator` 按共享前缀、段内事件的顺序逐项检查引用。 [读取投影](../isla-lib/src/smt/transaction.rs) · [守卫导出](../isla-lib/src/executor/path_cache/trace.rs) · [声明校验](../isla-lib/src/executor/path_cache/validate.rs)

## 修复

发布投影在原有事件可见性条件之外，检查来源守卫中的常量及函数能否在候选位置引用。检查直接遍历共享的守卫层，沿用 SMT 依赖遍历和事件声明识别。较早位置缺少任一依赖时保留该来源的读取位置，因而保留原有 SMT 声明、断言和事件顺序。缓存 v12 的结构校验继续在每个事件位置检查全部引用。 [实现](../isla-lib/src/smt/transaction.rs) · [回归测试](../isla-lib/src/smt/transaction_tests.rs)

## 本机验收

- 修复前，模型无关回归在发布校验报 `缓存引用未声明的常量 v1`。修复后，同一测试通过。它检查前置守卫的同值读取仍可合并，依赖后置定义的读取保留在原位置。JSON 和二进制分别序列化、反序列化后均通过读回校验，从检查点恢复并重建的段完全一致，SMT 重放返回 `Sat`。现有测试已覆盖两种格式，沿用该测试。 [红测](tdd-red.log) · [绿测](tdd-green.log)
- `cargo fmt --all --check` 和 `git diff --check` 均通过。 [格式检查](fmt-check.log)
- `isla-lib`、`isla-axiomatic`、`isla-cat`、`isla-elf`、`isla-mml` 和 `isla-sexp` 使用简报指定的离线缓存，以 `--release --locked --offline -- --test-threads=8` 测试。25 个测试目标含文档测试共 1,932 项通过、0 项失败、28 项忽略。作为测试隔离机制启动的 10 次子进程也均通过，计数只取其所属目标的汇总结果。 [T1 发布测试](t1-release-final.log)
- 矩阵从工作树内的独立上层目录调用 `make -C isla test-path-merge`。复用前序启动的八分片，以各自的输出目录并行运行。214 个场景共 2,568 格全部通过。B64 和 B129 的通用缺省与长跑配置各覆盖关闭、平坦合并和递归合并三种模式，每种组合各 214 格。 [矩阵汇总](path-merge/summary.json) · [分片退出码](matrix.log)
- `make solve-MRET` 使用冻结 RV64D IR、兼容配置和 8 个求解线程，进程耗时 5.89 秒，退出码 0，状态 `finished`，得到 1 条正常终态、0 个错误和 0 条未完成路径。选择 8 个线程与本机发布测试线程数一致，减少共享主机上的资源占用。 [构建与冒烟](mret-make.log) · [进程记录](mret/MRET-140.json) · [求解结果](mret/rv64_zMRET.json)

## 4090 验收

两次调度均使用 `public-4090server`、`cores=1`、`-T 32`、程序限时 120 秒和调度外限 180 秒。复用冻结 RV64D IR、兼容配置和 Z3 5.4.0。复测直接复制首轮提交的发布可执行文件，避免重新构建带来的变量。两份文件均与本机发布构建移除调试节后的文件逐字节一致，SHA-256 为 `1190f70a3444a5d6af289bd6beb1dfd107eaa1ca19498c4efca18105af312fc9`。 [首轮任务参数](fix-guard-decl-order194-STORECON/task.json) · [复测任务参数](fix-guard-decl-order194-STORECON-retry/task.json)

- 首轮作业 `9df50acf8a1a4e0b98b52f71ff2c8723` 用时 121.669 秒，程序限时退出码 124。写出的 v12 DAG 为 `partial`，有 8 条未完成路径、0 条正常终态、0 个执行错误，原始日志无 panic，`oom_kill=0`。发布取证脚本因完整性断言结束，未进入读回。保留原始证据后，按同一参数提交独立复测。 [首轮队列终态](fix-guard-decl-order194-STORECON/queue-status.json) · [首轮求解结果](fix-guard-decl-order194-STORECON/evidence/result.json)
- 复测作业 `bf1e79dc75b74d2f9e545f2855a7bf72` 成功，调度耗时 135.968 秒。求解与发布耗时 106.002 秒，退出码 0，v12 清单为 `complete`、`checked`，有 8 条正常终态、0 条模型异常、0 个执行错误和 0 条未完成路径。发布日志无 panic，`oom_kill=0`。远端文件大小与清单取证一致，`segments.bin` 有 61 段及 78,000,232 字节，`paths.bin` 有 8 条路径及 239,439,147 字节。 [复测队列终态](fix-guard-decl-order194-STORECON-retry/queue-status.json) · [发布结果](fix-guard-decl-order194-STORECON-retry/evidence/result.json) · [DAG 清单](fix-guard-decl-order194-STORECON-retry/evidence/dag-manifest.json)
- 同一作业用同一可执行文件读回二进制缓存，耗时 28.469 秒，退出码 0。61 段、8 条路径均通过结构校验，并与重建后数据完全一致（`dto_equal=true`）。读回状态为 `finished`，0 个错误、0 条未完成路径，日志无 panic。 [读回结果](fix-guard-decl-order194-STORECON-retry/evidence/readback.json) · [读回日志](fix-guard-decl-order194-STORECON-retry/evidence/readback.log) · [本地取证校验](fix-guard-decl-order194-STORECON-retry/verified.json)
