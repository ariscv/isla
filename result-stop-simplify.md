# LOAD 到限后的 partial manifest

## 第二轮结论

**最终版 `2fc1f112` 通过 900 秒真实 LOAD 的 60 秒发布验收。** 正式 partial manifest 首次在第 911.03 秒可见，距 900 秒限时 11.03 秒，程序在第 916.39 秒主动退出 124。[发布观测](artifacts/stop2/release/publication.json) · [manifest](artifacts/stop2/release/cache/LOAD/manifest.json) · [子进程退出](artifacts/stop2/release/exit.json)

最终版保留 6 条正常终态，另将 5 条在途路径记为 `ProgramStop`。第 895 秒的全线程栈显示 5 个执行线程都在原生化简，观测器在 5 个不同上下文上记录到了化简中断。第 903 秒的文件描述符观测已能看到分片、pending manifest 和缓存目录在同步。包含发布后目录同步在内，程序内部计得写出阶段 13.11 秒。第二个独立监视器也在第 911.09 秒看到了正式 manifest。[895 秒栈](artifacts/stop2/release/stacks-895.log) · [900 秒栈](artifacts/stop2/release/stacks-900.log) · [903 秒同步对象](artifacts/stop2/release/stacks-903.log) · [原生中断记录](artifacts/stop2/release/raw.log) · [发布阶段](artifacts/stop2/release/output/path-cache-stages.jsonl) · [独立监视](artifacts/stop2/release/kernel-watch.json)

两项回归测试复现了旧行为。发出停止信号后，旧版仍会再输出一组周期快照和一份区域回边明细。两项在候选版转绿。最终累计统计、区域进度栈清理、缓存格式和已交付的路径仍走原流程。本轮 900 秒实验共用相同的 IR、配置和 T64 实参，均由 scheduler 在本机执行。[基线红测](artifacts/stop2/red.log) · [候选绿测](artifacts/stop2/green.log) · [实参](artifacts/stop2/diag/argv.json)

| 版本与运行 | 900 秒后首次看到正式 manifest | 正常 / ProgramStop | 退出 |
| --- | ---: | ---: | --- |
| 基线 `3dd72355`，诊断场 | 1000 秒外限内未发布 | 无 manifest | 外层 timeout 返回 124，监督进程清理残余进程组 |
| 基线 `3dd72355`，同盘重试 | 50.80 秒 | 6 / 5 | isarch 于 960.89 秒退出 124 |
| 中间修复版 `cab4b9b7` | 1000 秒外限内未发布 | 无 manifest | 监督进程清理残余进程组 |
| 最终版 `2fc1f112` | 11.03 秒 | 6 / 5 | isarch 于 916.39 秒退出 124 |

### 到限时线程在做什么

- 诊断场在第 898 秒取得 10 个线程的栈。当时有一个执行线程还在 `Z3_solver_check_assumptions`。第 902 秒同样取得全部 10 个线程的栈，7 个执行线程全部在诊断计数或 stderr 输出路径上，周期诊断线程在 `merge_timing::write_snapshot → write`。快照代码在持有两张统计表的锁和 stderr 锁时逐字段输出 JSON，足以拖住其他线程。[898 秒栈](artifacts/stop2/diag/stacks-898.log) · [902 秒栈](artifacts/stop2/diag/stacks-902.log)
- 第 956.62 秒的最后一次完整栈显示，主线程在 `MultiRuntime::wait_until_finished`，最后一个执行线程在 `region_progress::AttemptGuard::drop → stderr → write`。此时内核把该线程标为 D，等待点为 `handle_reserve_ticket`。从第 888 秒开始的独立内核采样也反复看到写入等待。此时尚无缓存阶段记录。较后的 GDB 附加只留下线程枚举；观测器自身写盘也曾拖延采样。后续场改为先经内存管道收栈，由专门线程保存，GDB 超时后恢复目标进程。原生中断观测器也向同一 stderr 写入命中记录，可能增加少量 I/O 等待。[最后完整栈](artifacts/stop2/diag/stacks-937.log) · [实际采样时刻与线程状态](artifacts/stop2/diag/workers-937.json) · [内核采样](artifacts/stop2/diag/kernel-watch.json) · [调度退出](artifacts/stop2/diag/scheduler-result.json)
- 同盘重试在第 899 秒看到 5 个执行线程都在 `Z3_simplify`。第 903 秒五者都已离开 Z3，进入区域退出诊断的 stderr 路径，原生观测器记录到一个中断命中化简。该次成功发布。这两个基线实验的到限后取样均把主要等待指向诊断 I/O。[重试 899 秒栈](artifacts/stop2/disk-retry/stacks-899.log) · [903 秒栈](artifacts/stop2/disk-retry/stacks-903.log) · [原始日志](artifacts/stop2/disk-retry/raw.log) · [发布](artifacts/stop2/disk-retry/publication.json) · [独立退出](artifacts/stop2/disk-retry/exit.json)
- 同盘 64 KiB 探针测得创建并写入 14.64 秒，文件同步 30.46 秒，随后目录同步小于 1 毫秒。当时 Btrfs 的数据块已分配空间使用约 92%，元数据使用约 75%。磁盘仍有空间，分配等待和同步延迟都实际存在。按简报保留原盘重试，避免改变验收条件。[探针与磁盘状态](artifacts/stop2/disk-before.json)

### 中间修复版的复验

第一版修复已使上面两项定点测试通过，但真实 LOAD 仍超时。第 899 秒，周期报告线程还在通过 stderr 逐字段输出另一类 JSON，6 个工作线程在等待自己的查询明细输出。第 904.89 秒采样时，有线程在 Z3 上下文析构、提交事务的 `Z3_solver_assert`、Rust 事务回滚和表达式释放中。第 930 和 957 秒均见同一个执行线程在文件描述符 2 上写入 5 字节，内核等待点是 `handle_reserve_ticket`。日志最后几行是已验证前缀和延迟查询的退出摘要。取栈时 GDB 遇到 D 状态线程，在 10 秒内无法停止所有线程；最后有用户态调用帧的记录是第 904.89 秒。无法从这一次栈单独确定原生清理耗时。[899 秒](artifacts/stop2/final/stacks-899.log) · [904.89 秒](artifacts/stop2/final/stacks-903.log) · [957 秒内核记录](artifacts/stop2/final/workers-957.json) · [日志](artifacts/stop2/final/raw.log) · [监督记录](artifacts/stop2/final/scheduler-result.json)

### 修复与验证

`cab4b9b7` 将诊断 JSON 行与整组快照先拼在内存，再写到 stderr；写盘时不持有供执行线程更新的统计锁。周期线程在停止后退出，正在组装的周期快照可以整组丢弃。区域退出先恢复根槽和深度，再检查停止状态，跳过回边明细。查询计数与最终累计统计继续保留。正常运行仍按原格式输出。[周期快照](isla-lib/src/executor/stats/merge_diagnostics.rs) · [计时行](isla-lib/src/executor/stats/merge_timing.rs) · [区域退出](isla-lib/src/executor/stats/region_progress.rs) · [逐事件日志](isla-lib/src/log.rs)

`2fc1f112` 把延迟查询、已验证前缀以及周期内存与执行统计也接入逐行输出。新增测试在旧版复现，修复后三项一起通过。复验在工作线程已处于内核不可中断等待时读取系统调用与文件去向，避免全停式 GDB 附加进一步拉长等待。[新红测](artifacts/stop2/red2.log) · [三项绿测](artifacts/stop2/green2.log) · [最终观测方法](artifacts/stop2/observe3.py)

全库未过滤已知项，结果为 1445 通过、1 失败、27 忽略。唯一失败项为 `i128_to_i64_uses_known_arithmetic_domain_without_a_solver_check`，基线单独运行也在同一有限域断言失败。Sail I1–I6 三种模式共 18 项通过，MRET 冒烟通过。已运行 `cargo fmt --all`、格式检查和差异空白检查。[全库结果](artifacts/stop2/verify2/lib.log) · [基线失败](artifacts/stop2/base-known-test.log) · [Sail](artifacts/stop2/verify2/sail.log) · [MRET](artifacts/stop2/verify2/mret.log) · [命令](artifacts/stop2/verify2/verify.sh)

60 秒按 900 秒限时到正式文件名首次可见的墙钟差计算。程序退出和调度器回收分别记时。已经进入内核的写入或同步调用只能等文件系统返回，磁盘挂起时仍无法承诺固定发布上界。缓存保留原有持久化顺序。第一轮记录和其他尚未证明毫秒级可中断的原生调用见下文。

---

## 第一轮记录（实现版本 3dd72355）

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

## 合并本地 isarch 后的复验（2026-11-25）

**已在 `perf/stop-simplify-20261125` 合入本地 `isarch` 的 `8a78be14`。功能回归全部通过，900 秒 LOAD 的 60 秒发布门槛两轮均未达标。** 首轮保存了 6 条正常终态，在到限后 82.33 秒发布。第二轮写完分片后卡在文件系统同步，外限内只有 `manifest.pending`。两轮 scheduler 作业均已回收。 [首轮调度记录](artifacts/stop-rebase/load/scheduler-result.json) · [重跑调度记录](artifacts/stop-rebase/load-retry/scheduler-result.json)

### 冲突处理

- 首次读先尝试复用终端选择，普通表达式继续走小式子化简。停止检查安排在写回前。到限的绑定保留原 AST 和 `pending`，之后仍可重新化简。新增测试覆盖终端选择和普通表达式两条路径。 [常量绑定](isla-lib/src/smt/const_binding.rs) · [终端选择](isla-lib/src/smt/rewrite.rs) · [首次读定向日志](artifacts/stop-rebase/verify/fr.log)
- 有限域保留每组 32 个布尔根的批量化简，以及联合重写中共享布尔子式真值的优化。批量化简中断时整次结果返回未完成，枚举回调返回 `false`，原候选集合继续保留。联合重写也只收录完整结果，通用代入沿用可停止的逐节点遍历。新增测试用 25 万层表达式验证批量化简到限时能退出。 [批量化简](isla-lib/src/smt/finite_domain/batch.rs) · [枚举](isla-lib/src/smt/finite_domain/arithmetic.rs) · [联合重写](isla-lib/src/smt/finite_domain/rewrites.rs) · [停止定向日志](artifacts/stop-rebase/verify/ss.log)

### 功能验收

| 项目 | 结果 |
| --- | --- |
| `cargo fmt --all`、格式检查、Git 差异检查 | 通过 |
| `cargo test --locked --offline --release -j16 -p isla-lib --lib`，8 个测试线程 | 1468 通过，27 忽略，按简报过滤已知的 `i128_to_i64_uses_known_arithmetic_domain_without_a_solver_check`。 [日志](artifacts/stop-rebase/verify/lib.log) |
| FD、FR、SS 的原有回归与本次合并补测 | FD 74 通过、1 忽略，FR 18 通过、1 忽略，SS 5 通过。停止夹具观测到原生化简中断后发布 partial。 [FD](artifacts/stop-rebase/verify/fd.log) · [FR](artifacts/stop-rebase/verify/fr.log) · [SS](artifacts/stop-rebase/verify/ss.log) · [停止夹具](artifacts/stop-rebase/verify/fixture.log) |
| Sail I1–I6、MRET | B64 下关闭合并、递归合并和平铺合并共 18 项通过。T64 的 `make solve-MRET` 冒烟退出 0。 [Sail](artifacts/stop-rebase/verify/sail.log) · [MRET](artifacts/stop-rebase/verify/mret.log) |

合并父提交为 `1281e552` 和 `8a78be14`，受测源码树为 `5cdfa126ebd464e999aec7ec1de48bdc3e9c9194`。用 rustc 1.93.1、Z3 5.4.0（`d6c9b4fbb`）和缺省 Cargo features 构建 release 二进制。 [版本记录](artifacts/stop-rebase/verify/provenance.txt) · [构建](artifacts/stop-rebase/verify/build.log) · [定向命令](artifacts/stop-rebase/verify/verify-targeted.sh) · [运行命令](artifacts/stop-rebase/verify/verify-runtime.sh)

### 900 秒 LOAD

两轮均由 scheduler 的 `t1` 会话固定在 `public-Super-Server`，使用同一合并版二进制、T64、默认 tactic 和原 900 秒验收的 RV64D IR、`scenario-B-retry.toml` 与诊断开关。整场限时 900 秒，逐路径限时 7200 秒，外限 1000 秒。沿用同一数据盘和缓存发布流程。监视器每约 80 毫秒检查正式文件名，发布时刻按子进程启动后的墙钟计算。两轮观测只读取文件和进程状态。 [IR 来源](../isla-long-1125b-20261125/artifacts/input-provenance.txt) · [实参](artifacts/stop-rebase/load/argv.json) · [监视器](artifacts/stop-rebase/load/observe.py) · [首轮队列项](artifacts/stop-rebase/load/batch.json) · [重跑队列项](artifacts/stop-rebase/load-retry/batch.json)

| 运行 | 到限后发布正式 manifest | 正常终态 / ProgramStop | 退出证据 |
| --- | ---: | --- | --- |
| 首轮 | 82.33 秒 | 6 / 3，执行错误 0 | isarch 于 989.61 秒主动退出 124。 [发布时间](artifacts/stop-rebase/load/publication.json) · [manifest](artifacts/stop-rebase/load/cache/LOAD/manifest.json) · [进程退出](artifacts/stop-rebase/load/exit.json) |
| 同盘重跑 | 1000 秒外限内未发布 | 正常终态日志 6 条，停止汇总 3 条在途路径 | 外限返回 124，监督进程清理残余进程组。 [日志](artifacts/stop-rebase/load-retry/raw.log) · [进程观测](artifacts/stop-rebase/load-retry/final-process-observation.txt) · [调度记录](artifacts/stop-rebase/load-retry/scheduler-result.json) |

首轮约在第 915.86 秒开始写缓存，两个分片的程序计时合计 0.06 秒，缓存写出阶段合计 70.72 秒。此前通过的 SS 版本在相同量级的分片上，缓存写出阶段耗时 13.11 秒。重跑于第 937.23 秒写完两个分片，第 976 秒左右主线程仍在内核 `barrier_all_devices` 等待，分片、`manifest.pending` 和缓存目录的文件描述符仍开着。第二轮据此保留为发布未达标。60 秒门槛需要在数据盘同步延迟缓解后同参复验。若验收要求覆盖持续的同步等待，需要另行确定缓存持久化策略。 [首轮阶段计时](artifacts/stop-rebase/load/output/path-cache-stages.jsonl) · [此前 SS 阶段计时](artifacts/stop2/release/output/path-cache-stages.jsonl) · [重跑阶段计时](artifacts/stop-rebase/load-retry/output/path-cache-stages.jsonl) · [重跑进程观测](artifacts/stop-rebase/load-retry/final-process-observation.txt)
