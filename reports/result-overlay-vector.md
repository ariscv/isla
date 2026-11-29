# 符号下标向量的写日志实验

本机 90 秒 LD 窗口内，向量读、写、汇合和出口展开合计产生的 `DefineConst` 从 **7,559 降至 414，减少 18.26 倍**，达到 LOAD 的 10 倍目标。SD 从 3,781 降至 851，减少 4.44 倍。完整配置跑到 600 秒时，LOAD 成功根持平，STORE 从 41 增至 44。LOAD 两版均在收尾外限前未发布缓存清单，最终错误总数仍未验证。[逐场测量][measure]

## 90 秒同窗

| 指标 | LOAD 基线 | LOAD 候选 | STORE 基线 | STORE 候选 |
| --- | ---: | ---: | ---: | ---: |
| 符号读产生的定义 | 321 | 258 | 193 | 130 |
| 符号写产生的定义 | 1,286 | 6 | 708 | 4 |
| 区域汇合产生的定义 | 5,952 | 22 | 2,880 | 13 |
| 出口展开产生的定义 | 0 | 128 | 0 | 704 |
| **向量定义合计** | **7,559** | **414** | **3,781** | **851** |
| 全程序新建或在汇合计划中登记的定义 | 15,285 | 8,140 | 8,915 | 5,985 |
| 求解器实际安装的定义，含重放 | 24,671 | 16,332 | 83,718 | 63,260 |
| `Z3_simplify` 调用 | 721,223 | 579,431 | 87,282 | 69,816 |

探针按 Rust 调用位置计数，并用线程内作用域避免将嵌套操作重复相加。读写行含原有范围检查，每次在该负载产生两个定义。基线首次 64 槽均匀读的选择部分单独产生 63 个，第一次写产生 128 个。下一轮写产生 576 个，一次汇合产生 512 个。该窗口观察到的符号下标普通向量均来自 `tlb` 寄存器，在 `lookup_TLB` 中读取，在 `add_to_TLB` 中写入。相同的初始槽经逐槽写入后产生 64 个不同的符号表示。两版 LOAD 均观察到三读三写，STORE 均为两读两写。[基线 LOAD][bls] · [候选 LOAD][cls] · [基线 STORE][bss] · [候选 STORE][css]

LOAD 的第二次 `ztranslate@5` 附加原生查询由 **8.246 秒增至 9.736 秒**。第一次为 1.237 → 2.277 秒。该探针分别查询命中和未命中条件，记录两次耗时之和。原简报的 1.74／10.92 秒属于历史运行。共享机计时有波动，本次没有观察到第二次查询提速。全程序化简调用还包含有限域重写等工作，本次计数没有为每个定义单独归因，不能据此确认每个定义平均触发 1.2 次化简。[查询与计数口径][measure]

## 实现与语义验证

- 普通向量遇到可兼容的符号写时，保存基值并追加下标、守卫和元素。读从最近一次写开始检查，命中覆盖旧值。均匀基值只查一个槽，任意非均匀基值仍按槽选择。两臂共用基值时保留日志公共前缀，把分支守卫加到差异项。第 33 项触发等价的逐槽展开。标量、结构体和带标签联合沿用已有表示，这样一条实现即可覆盖混合载荷。本轮没有引入 SMT 数组、模型专用逻辑或探索开关。[向量实现][core]
- 第一个候选把 LOAD 的向量定义降到 3,238 个，其中 3,200 个消耗在出口。一次正常区域发布用了 128 个定义，四个未认证错误叶各用了 704 个，另有两次读取足迹各用 128 个。错误叶的写日志两两相等，但对应不同逻辑臂，前一叶的临时定义已经回滚。最终实现等到需要交付该叶时，在该叶的符号作用域中按原顺序发布寄存器写入，保留活动断言和周期计数。正常写事件和后续读取共用同一个已展开值。[作用域探针][identity] · [错误叶红测][ered] · [错误叶绿测][egreen]
- 在 64 槽严格合并夹具中，均匀读、连续写、两臂汇合、汇合后读取四阶段的定义数由 `[63, 256, 64, 126]` 降为 `[0, 0, 1, 5]`，合计 **509 → 6**。独立 Z3 进程对真实 SMT 事件检查，输入范围可满足，候选与逐输入预期不相等的反例不可满足。另测了非均匀基值的 40 次写入、不同下标位宽、嵌套向量、错误下标、事务回滚以及迹、抽象事件、寄存器、缓存和样本出口。[严格基线][red] · [候选计数][cost] · [向量测试][union] · [边界测试][boundary]
- release 测试中 `isla-lib` 通过 1,445 项，忽略 26 项，按简报过滤已知 `i128_to_i64` 一项。`isla` 通过 303 项，`isarch` 通过 26 项。区域臂专组 29 项通过、1 项忽略。当时的七个不兼容场景 的关闭合并、递归合并、平铺合并共 21 项通过。新增向量覆盖场景 分别产生 2、1、1 条路径。MRET T64 生成 2 条用例。`cargo fmt --all -- --check` 和 `git diff --check` 均通过。[回归日志][validation] · [Sail 夹具][sail] · [复验命令][verify]

## 完整配置 600 秒

| 进程运行到 600 秒 | LOAD 基线 | LOAD 候选 | STORE 基线 | STORE 候选 |
| --- | ---: | ---: | ---: | ---: |
| 启动根 | 54 | 54 | 46 | 48 |
| 成功根 | 47 | 47 | 41 | 44 |
| 部分提交根 | 2 | 2 | 0 | 0 |
| StateEffect 拒绝根 | 0 | 0 | 5 | 4 |
| 仍在途的根 | 5 | 5 | 0 | 0 |

LOAD 已记录的认证正常终态均为 6 个，已记录的错误终态均为 0。基线到外限 690 秒、最终候选到外限 720 秒仍无 manifest，无法签收全部错误数。STORE 两场都因程序限时以 124 退出，均发布已检查的部分缓存。各有 4 条正常路径、0 个执行错误、0 次 SMT 超时，未完成路径由 5 条降至 4 条。根、终态和缓存内的路径按各自统计口径列出。[同窗汇总][summary] · [基线 LOAD][bll] · [候选 LOAD][cll] · [候选 STORE 清单][manifest]

## 版本与复现

工作树使用私有分支 `perf/overlay-vector-20261125`，Isla 基线 `4a98d3ce`，受测产品源码对应 `3fad5f2f`。受测版本包含最终的错误叶周期计数修复。基线和候选都使用本机 `-T 64`、Rust 1.93.1、官方 Z3 `d6c9b4fbb` 和同一份冻结 `rv64d.ir`。短窗固定一条 LD（`0x00033383`）或 SD（`0x00733023`），固定 Sv39 与 S/U 权限，令 PMP 总数和可用数均为 0，关闭平台 PMP。程序限时 90 秒，外限 115 秒，比较进程启动后第 90 秒的快照。600 秒长窗恢复完整 `scenario-B-retry.toml` 和整条 LOAD／STORE，使用无探针 release。早期 645 秒外限及周期计数修复前的运行另存于逐场测量中。完整参数、输出及检查脚本保留在本工作树的 `artifacts/`。[运行脚本][runner] · [场景与来源][measure]

[measure]: ../artifacts/probe/results.md
[bls]: ../artifacts/probe/baseline90-short-LOAD/window.json
[cls]: ../artifacts/probe/cycle-short-LOAD/window.json
[bss]: ../artifacts/probe/baseline90-short-STORE/window.json
[css]: ../artifacts/probe/cycle-short-STORE/window.json
[core]: ../isla-lib/src/primop_util/overlay_vector.rs
[identity]: ../artifacts/probe/identity-short-LOAD/raw.log
[ered]: ../artifacts/validation/error-overlay-red.log
[egreen]: ../artifacts/validation/error-overlay-cycle.log
[red]: ../artifacts/validation/red-strict.log
[cost]: ../artifacts/validation/final/cost.log
[union]: ../isla-lib/src/executor/tests/union_vector_tests.rs
[boundary]: ../isla-lib/src/executor/tests/region_consumer_tests.rs
[validation]: ../artifacts/validation/final
[sail]: ../test/path-merge/scenarios/incompatible/overlay-vector.sail
[verify]: ../artifacts/validation/verify-snapshot.sh
[summary]: ../artifacts/probe/summary.json
[bll]: ../artifacts/probe/baseline-final-long-LOAD/meta.json
[cll]: ../artifacts/probe/cycle-long-LOAD/meta.json
[manifest]: ../artifacts/probe/cycle-long-STORE/cache/manifest.json
[runner]: ../artifacts/probe/run.py
