# LOAD 整场停止与化简中断

**最终版在本机 T64 的真实 LOAD 中，600 秒到限后 51.56 秒完成退出，退出码 124。** 进程启动后约 648.8 秒首次观察到正式 manifest，外限为 700 秒。发布的 partial 缓存保留 0 条正常终态，另有 7 条在途路径记为 `ProgramStop`。最终版这次没有观察到原生化简中的上下文收到中断。`paths.bin` 和 `segments.bin` 只有文件头，从这份缓存无法抽取正常路径。[最终 manifest](artifacts/load-600-rollback/cache/LOAD/manifest.json) · [最终退出记录](artifacts/load-600-rollback/exit.json) · [发布观测](artifacts/load-600-rollback/publication.json)

**最终版 900 秒复验未通过。** 1000 秒外限到达时仍未发布 manifest。监督进程在 1010.38 秒回收作业，外层 `timeout` 返回 124 并由监督进程清理残余进程组。没有 isarch 的独立退出记录。 [900 秒队列项](artifacts/load-900-rollback/batch.json) · [监督记录](artifacts/load-900-rollback/scheduler-result.json)

## 真实 LOAD

表内运行均由共享 scheduler 固定到本机 `public-Super-Server`。复用 1125b 的 `rv64d.ir`、`scenario-B-retry.toml` 和 LOAD 实参，依简报把 T48 调为 T64 并调整整场限时，逐路径限时仍为 7200 秒。使用同一官方 Z3 5.4.0、默认 tactic、release 优化和缺省 Cargo features。编译时关掉调试信息，减小数据盘占用。初测只能观察上下文中断，900 秒定位和最终复验用独立的动态库观测中断入口。生产执行器没有增加开关。初测和定位使用 `2a1ef51e`，其中定位运行在 4 个化简上下文上观察到中断。两次最终版使用 `3dd72355`。[原输入来源](../isla-long-1125b-20261125/artifacts/input-provenance.txt) · [最终队列项](artifacts/load-600-rollback/batch.json) · [观测器](artifacts/observer-900.c)

| 运行 | 进程总耗时 / 外限（秒） | 正常 / 未完成 | 中断时在化简的上下文 | 缓存写出阶段（秒） | 证据 |
| --- | ---: | ---: | --- | ---: | --- |
| 600 秒初测 | 674.41 / 700 | 6 / 5 | 未逐调用分类 | 58.01 | [实参](artifacts/load-600/argv.json) · [退出](artifacts/load-600/exit.json) · [manifest](artifacts/load-600/cache/LOAD/manifest.json) · [调度](artifacts/load-600/scheduler-result.json) |
| 900 秒定位 | 959.96 / 1000 | 6 / 5 | 4 个 | 54.74 | [实参](artifacts/load-900/argv.json) · [退出](artifacts/load-900/exit.json) · [manifest](artifacts/load-900/cache/LOAD/manifest.json) · [调度](artifacts/load-900/scheduler-result.json) |
| 600 秒最终版 | 651.56 / 700 | 0 / 7 | 0 个 | 42.51 | [实参](artifacts/load-600-rollback/argv.json) · [退出](artifacts/load-600-rollback/exit.json) · [manifest](artifacts/load-600-rollback/cache/LOAD/manifest.json) · [调度](artifacts/load-600-rollback/scheduler-result.json) |
| 900 秒最终版 | 外限 1000，监督进程 1010.38 | 未发布 | 未观察到 | 无记录 | [原始日志](artifacts/load-900-rollback/raw.log) · [监督进程](artifacts/load-900-rollback/output/process/LOAD_STOP_SIMPLIFY_900_ROLLBACK-1079471.json) · [调度](artifacts/load-900-rollback/scheduler-result.json) |

最终版 900 秒运行的最后一次执行探针在 896.18 秒返回，最后可读的周期快照中，7 个已提交任务有 0 个完成。日志末尾在写第 19 次周期快照里的 `merge_timing_site`，最后一行截断。没有 `SS_INTERRUPT`、程序停止汇总或缓存写出阶段记录。该时间点没有线程栈，无法从最后一行确定其余线程在做什么。这一档表明，600 秒通过后，真实 LOAD 在其他到限时刻仍可能耗尽收尾窗。两个实验均保留原有诊断，结果已足以区分化简中断能力和整场发布的可靠性，本轮据此结束实测。若继续定位，可在外限前采集各线程栈，并对照缓存写出阶段的时刻。[900 秒原始日志](artifacts/load-900-rollback/raw.log) · [外限记录](artifacts/load-900-rollback/output/status.timeout.log)

另外，终态保护版 `14cedf53` 在一次真实 600 秒复验中触发保存点断言，627.57 秒以 SIGABRT 退出，没有发布缓存。执行器在内层指令提前返回时遗留了保存点，外层随即回滚错误的事务。最终版 `3dd72355` 先撤销被中断指令的事务，恢复帧后再让所属区域回滚。完整保留此次失败记录。[失败日志](artifacts/load-600-final/raw.log) · [失败退出](artifacts/load-600-final/exit.json)

对发布了缓存的运行均检查了 `manifest.json`、`paths.bin`、`segments.bin`，manifest 的停止原因均为 `program-timeout`。前三行有独立的子进程退出记录，确认程序主动退出 124。最后一行只有外限记录。上表总耗时包含落盘与退出，写出阶段按程序内部计时。共享机 CPU 与存储负载会影响墙钟。所有真实 LOAD 都开启与 1125b 相同的诊断。900 秒定位与最终版的中断计数取自动态库的调用观测。此前两小时 LOAD 的最后一次采栈距到限约 600 秒，本次结论覆盖实际观测到的中断窗口。[最终阶段日志](artifacts/load-600-rollback/output/path-cache-stages.jsonl) · [历史报告](../../agents/fuzz_strategy_20261112/exp/fullsym-timeout/iter/result-long-1125b.md)

## Z3 的实际返回值

在 `d6c9b4fbb` 的同一共享库中，用 25 万层位向量加法直接调用 C API，另一线程在约 5 毫秒后开始发送中断。普通化简从 740.01 毫秒降到 7.35 毫秒，带参数化简从 1238.25 毫秒降到 5.32 毫秒。两次中断均返回原输入指针、错误码 0。源码中 `api_ast.cpp::simplify` 安装取消处理器，`rewriter_def.h::resume_core` 检查资源状态，`th_rewriter.cpp::operator()(expr*, expr_ref&)` 在资源取消时捕获异常并恢复原式。仍上抛的 Z3 异常会由 C API 映射为错误码并调用错误处理器。Isla 的处理器允许探索中的 `Z3_EXCEPTION/canceled` 回到调用点，其他错误沿用失败退出。[原生化简探针](artifacts/native-simplify.cpp) · [原始数值](artifacts/native-simplify.log) · [Z3 化简器源码](https://github.com/Z3Prover/z3/blob/d6c9b4fbb31cb76e35cc325dd7e64b7c26c7d70f/src/ast/rewriter/th_rewriter.cpp#L1138-L1148)

原生 `Z3_substitute` 的 `expr_safe_replace` 遍历没有取消检查。未发中断用 913.14 毫秒，连续收到 174 次中断仍用 886.36 毫秒，逐层核对全部 25 万层均已代入、错误码 0。因此，受整场控制的普通应用复用 Isla 的逐节点代入，依赖扫描、子图重建和有限域枚举都可在中途放弃。量词保留 Z3 的变量绑定和模式处理。[代入探针](artifacts/native-substitute.cpp) · [原始数值](artifacts/native-substitute.log) · [Z3 代入源码](https://github.com/Z3Prover/z3/blob/d6c9b4fbb31cb76e35cc325dd7e64b7c26c7d70f/src/ast/rewriter/expr_safe_replace.cpp#L47-L104) · [Rust 子图遍历](isla-lib/src/smt/finite_domain/rewrites.rs)

## 停止语义与登记开销

求解、两种原生化简、模型求值和原生代入共用活动上下文登记。全局表只在线程首次使用、销毁及整场中断时加锁。每次调用使用本线程的槽锁，RAII 守卫在离开 FFI 后清除指针。中断线程与清除操作互斥，Context 销毁前不会遗留在途中断。化简只有在返回后确认未停止才替换 AST。有限域的根结果和枚举结果只接收完整计算。遍历中独立完成的子节点可复用。普通任务从重放检查点到返回执行结果受保护，已经交付的错误终态和收集器保留原有处理方式。[登记与注销](isla-lib/src/smt/z3_timeout.rs) · [化简写回](isla-lib/src/smt.rs) · [任务边界](isla-lib/src/executor.rs)

热路径基准在同一线程上对同一小型加法反复调用原生化简，每组 10 万次，开关探索作用域交错各三组。三组中位数从 3081.02 到 3157.71 ns/次，实测差值 +76.69 ns/次（+2.49%）。该值是登记前后两组调用的实测差值，会随共享机负载波动。登记双方都执行同一个新版本的原生化简，因此该数值只衡量登记。应用节点代入的总开销和整场吞吐未在这一微基准中测量。[计时方法](isla-lib/src/smt/rewrite_tests.rs) · [六组数据](artifacts/validation-rollback/bench.log)

## 红绿测试与回归

- 基线 `4a98d3ce` 在 5 毫秒到限后仍用约 35 毫秒完成化简并替换输入。最终版原生默认化简、带参数化简和 Rust 子图代入分别于 5.256467ms、5.226586ms、5.102674ms 返回未完成。对应测试还核对了同时代入、共享子图和量词的结果。[基线红测](artifacts/red.log) · [最终测试](artifacts/validation-rollback/native.log)
- 端到端夹具只在指定比较的化简调用中等待中断。基线进入该调用后耗尽夹具的 100 秒等待窗，未生成 manifest。最终版在同一夹具中观测到中断，程序计时 94.173 秒，退出 124，manifest 记录 0 条正常终态、1 条未完成。开发期间的 18 秒短窗曾截断候选版的落盘，最终按仓库夹具的 100 秒收尾窗复验。一轮中间验证在等待 Cargo 构建锁时耗尽 180 秒外限，下列回归结果来自修复后完整的独立运行。[基线入口日志](artifacts/fixture-red-final/fixture/partial.log) · [基线退出](artifacts/fixture-red-final/scheduler-result.json) · [最终日志](artifacts/validation-rollback/fixture/partial.log) · [最终 manifest](artifacts/validation-rollback/fixture/partial/manifest.json)
- 全库 `cargo test --release -p isla-lib --lib` 通过 1 项，0 项为仓库标记的忽略项，过滤 1 项已知 `i128_to_i64_uses_known_arithmetic_domain_without_a_solver_check`。补测确认到限前已交付的错误叶仍保留原结果。`cargo fmt --all -- --check`、`git diff --check` 和 `smt-thread-interrupt` feature 编译检查通过。[库测试](artifacts/validation-rollback/lib.log) · [错误叶红测](artifacts/red-leaf.log) · [feature 检查](artifacts/check-thread-interrupt-final.log)
- Sail I1–I6 的 B64 关闭合并、递归合并、平铺合并共 18 项全部通过，路径数与参照一致。`make solve-MRET` 冒烟通过。[逐场景结果](artifacts/validation-rollback/sail.log) · [MRET](artifacts/validation-rollback/mret.log) · [验证命令](artifacts/validation-rollback/verify.sh)

## 剩余停止边界

- 量词子树仍调用原生 `Z3_substitute`。登记能阻止启动和丢弃迟到结果，但一笔已经进入的量词代入只能在 FFI 自行返回后收口。Rust 的宽节点参数收集和 `Z3_update_term` 也以单个节点为检查粒度。[子图代入](isla-lib/src/smt/finite_domain/rewrites.rs)
- 大检查点的事件重放、有限域选择图的建立与可达性扫描、宽节点的单步运算和 AST 引用释放仍有不轮询的区段。原生求解器的 `assert/push/pop` 涉及内部化和作用域维护，诊断中的求解器、模型及 AST 转文本也没有本次化简探针所验证的毫秒级保证。[选择图与枚举](isla-lib/src/smt/finite_domain/arithmetic.rs) · [求解器操作](isla-lib/src/smt/query.rs) · [重放与诊断](isla-lib/src/smt.rs)
- 到限后需要完成的缓存序列化、同步和 manifest 发布继续受外限约束。早期 900 秒定位和最终版 600 秒运行分别有 54.74 和 42.51 秒花在缓存写出，这部分时间计入整场收尾。此次验收针对 partial 发布，缓存读回样本的语义验证另有既有流程。[最终阶段计时](artifacts/load-600-rollback/output/path-cache-stages.jsonl)
