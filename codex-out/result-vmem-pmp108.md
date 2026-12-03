# 标量及压缩访存的译址与 PMP 分档

600 秒内，17 项标量和压缩访存中，基线 `5a8dc9db` 完成 **1 项**，候选 `1a605a70` 完成 **4 项**。两版均完成 C_SH。候选新增的三项全部产出完整、通过认证的 DAG，正常路径各 1 条，执行错误为 0。其余 13 项在同一程序时限内仍有未完成路径。[逐项核对](vmem108/grid-summary.json)

| 新增完成的指令 | 基线在 600 秒到限时的未完成数 | 候选墙钟 | CPU 秒（基线／候选） | 峰值 RSS，MiB（基线／候选） |
|---|---:|---:|---:|---:|
| C_LW | 1 | 503.3 秒 | 838.8／562.7 | 3,784／4,216 |
| C_SW | 1 | 581.7 秒 | 679.4／615.7 | 3,834／3,884 |
| C_SWSP | 5 | 447.9 秒 | 649.5／485.7 | 3,864／3,863 |

执行器现在用已有的事务等式保存复杂循环继续条件。C_LW 完成相同的 32 次 PMP 扫描，汇合独占时间从 173.70 秒降至 28.20 秒，缩短到原来的 16.2%。C_SD 的瓶颈随后移到译址查询，仍剩 1 条。此次实测支持局部扫描加速和三条指令跨过时限，尚未观察到整条指令十倍加速。

**建议暂缓合入。** 两个 crate 的测试和 2,472 项路径合并矩阵均为零失败。冻结 LOAD 在两次正式 600 秒对照中的峰值 RSS 均升至基线的 2.5–2.6 倍，未通过“冻结对照无明显、可重复回退”的内存要求。冻结 SD 的两次结果方向相反。另将同一冻结 LOAD 延长到 1,800 秒，候选在 1,793.1 秒完整通过认证，基线仍剩 1 条。延长档的峰值 RSS 为基线 9,042 MiB、候选 9,151 MiB。

**统计范围**包括 14 项 `C_*` 指令，以及 LOAD_FP、STORE_FP、LOADRES。AMO 由独立任务负责，仅保留之前的旁证，两版均在 600 秒到限时剩 164 条。原 28 项清单按用户要求跳过 VLSSEGTYPE、VSXSEGTYPE、VMTYPE、VLRETYPE、VLSEGFFTYPE、VLSEGTYPE、VLXSEGTYPE、VSRETYPE、VSSEGTYPE、VSSSEGTYPE。收到范围更新时，本任务的向量作业均已结束，队列中待撤回 0 项。最终分档和优化结论仅采用上述标量数据。

## 600 秒逐项结果

到达程序时限的格内数字为未完成数。后三列依次列基线／候选。采样点取末次在途快照中出现最多的一组函数、IR PC 和执行阶段。并发任务可能停在不同位置。汇合列按独占耗时累计排序。原生查询数取进程最终计时汇总。

| 指令 | 基线 | 候选 | 最后活动采样点 | 累计最慢汇合 | 原生查询 |
|---|---:|---:|---|---|---:|
| C_LW | 1 | 完成（503.3 秒） | `pmpRangeMatch@6 finish_arrivals`／`已完成` | `pmpCheck@80`／`execute@807` | 11／14 |
| C_SD | 1 | 1 | `pmpCheck@80 fold_exit_frontiers`／`misaligned_pma_check@8 admission` | `pmpCheck@80`／`pmpCheck@80` | 11／13 |
| C_FLD | 1 | 1 | `misaligned_pma_check@26 admission`／`pmpMatchAddr@25 admission` | `pmpCheck@80`／`pmpCheck@80` | 13／14 |
| C_FLDSP | 1 | 1 | `pmpRangeMatch@16 finish_arrivals`／`pmpMatchAddr@15 finish_arrivals` | `pmpCheck@80`／`pmpCheck@80` | 13／13 |
| C_FSD | 1 | 1 | `translateDataAddr@6 fold_exit_frontiers`／`pmpCheck@80 fold_exit_frontiers` | `pmpCheck@80`／`pmpCheck@80` | 13／13 |
| C_FSDSP | 1 | 1 | `pmpMatchAddr@15 finish_arrivals`／`mmio_read@2 finish_arrivals` | `pmpCheck@80`／`pmpCheck@80` | 13／13 |
| C_LD | 1 | 1 | `privLevel_bits_forwards@22 admission`／`pt_walk@243 finish_arrivals` | `pmpCheck@80`／`pmpCheck@80` | 10／10 |
| C_LDSP | 1 | 1 | `vmem_read_addr@149 fold_exit_frontiers`／`phys_access_check@15 admission` | `pmpCheck@80`／`pmpCheck@80` | 11／11 |
| C_LH | 1 | 1 | `effectivePrivilege@17 admission`／`pt_walk@243 finish_arrivals` | `pmpCheck@80`／`pmpCheck@80` | 12／12 |
| C_LHU | 1 | 1 | `pmpMatchAddr@15 finish_arrivals`／`bool_bit_backwards@9 finish_arrivals` | `pmpCheck@80`／`pmpCheck@80` | 11／11 |
| C_SDSP | 1 | 1 | `translateDataAddr@6 fold_exit_frontiers`／`vmem_write_addr@121 fold_exit_frontiers` | `pmpCheck@80`／`pmpCheck@80` | 10／13 |
| C_SH | 完成（367.3 秒） | 完成（486.7 秒） | `已完成`／`已完成` | `pmpCheck@80`／`pmpCheck@80` | 13／13 |
| C_SW | 1 | 完成（581.7 秒） | `pmpCheck@80 fold_exit_frontiers`／`已完成` | `pmpCheck@80`／`pmpCheck@80` | 14／14 |
| C_SWSP | 5 | 完成（447.9 秒） | `range_subset@13 finish_arrivals`／`已完成` | `pmpCheck@80`／`pmpCheck@80` | 13／13 |
| LOADRES | 7 | 11 | `vmem_read_addr@28 finish_arrivals`／`vmem_read_addr@28 finish_arrivals` | `vmem_read_addr@28/SpeculativeRejectReason::ProgramStopped`／`vmem_read_addr@28/SpeculativeRejectReason::ProgramStopped` | 261／221 |
| LOAD_FP | 3 | 3 | `pmpCheck@80 fold_exit_frontiers`／`pmpMatchAddr@73 instruction` | `pmpCheck@80`／`pmpCheck@80` | 61／60 |
| STORE_FP | 3 | 3 | `pmpCheck@80 fold_exit_frontiers`／`pmpRangeMatch@6 finish_arrivals` | `pmpCheck@80`／`pmpCheck@80` | 67／64 |

逐项墙钟、CPU、RSS、查询用途和耗时、探索和缓存捕获时间、普通分叉、完成汇合、执行错误及 DAG 认证见[逐项数据](vmem108/comparison.tsv)。

## 压缩访存和冻结指令

基线在同一台 public-Super-Server 上从 120 秒开始探测。下表中的扫描和匹配分别是 `pmpCheck@80` 和 `pmpRangeMatch@11` 已成功汇合的次数。截止时仍在运行的嵌套调用可能只计入匹配列。

| 指令 | 访问字节 | 拆片可选数目 | 普通分叉 | 未完成 | 扫描 | 匹配 | CPU 秒 | 峰值 MiB |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| C_LW | 4 | 1、2、4 | 1 | 1 | 4 | 527 | 121.5 | 447 |
| 冻结 LOAD | 8 | 1、2、4、8 | 0 | 1 | 5 | 664 | 125.5 | 444 |
| C_SD | 8 | 1、2、4、8 | 1 | 1 | 6 | 820 | 137.5 | 1,397 |
| 冻结 SD | 8 | 1、2、4、8 | 0 | 1 | 7 | 1,164 | 213.8 | 1,563 |

`zca_insts.sail:57` 和 `:109` 将压缩寄存器映射成普通寄存器，并通过 `ExecuteAs` 进入 LOAD 或 STORE。自由编码还要检查 `currentlyEnabled(Ext_Zca)`。冻结普通指令固定了寄存器、立即数和编码，冻结 LOAD 编码实际是 LD。原模板还有初始约束和配置差异。因此简报中约 1,130 秒的历史 LOAD 完成时间无法作为 C_LW 的等量对照。四个 120 秒探针均在访存探索时到限。

拆片后每个地址可能再走页表，物理访问再次检查 PMP。模型在 `pmp_control.sail:118–131` 逐项扫描 64 项，首次部分命中或完整命中决定是否提前返回。基线 C_LW 的 600 秒窗口完成 32 次扫描和 4,096 次匹配，C_SD 完成 66 次和 8,448 次。扫描汇合独占时间累计 173.7 秒和 217.7 秒，均为 0 次原生查询。C_LW 最长的单次已记录查询位于 `vmem_utils.sail:173`，耗时 45.0 秒。两项从开始转换到捕获缓存分别为 0.088 和 0.099 秒。

为分清编码差异和访存差异，另在基线上统一基址 x8、目的或数据寄存器 x9、零偏移和访问宽度。直接给原模板传压缩编码时，两条指令均译为 C_ILLEGAL。`src/isarch/exec.rs:168` 的独立译码使用具体初始寄存器，原模板的符号 `misa` 在正式执行阶段才生效。在单独的诊断模板中移除该符号声明，对四个作业都传 `--prestate=misa={bits=0x8000000000140104}`，使 C、I、S、U 位取相同具体值。C_LW／LW 的编码为 `0x4004`／`0x00042483`，C_SD／SD 为 `0xe004`／`0x00943023`。

这四项都成功进入访存，120 秒到限时均为 0 次普通分叉、0 个错误、1 条未完成。C_LW／LW 分别完成 25／15 次 PMP 扫描，C_SD／SD 分别完成 34／35 次。对齐输入后，两种编码都把时间花在同一个访存循环中，压缩版没有表现出一致的额外耗时。原模板中 C_LW、C_SD 的一次普通分叉及冻结 LOAD 的宽度差异，可以解释为什么直接比较历史总时间会混入不同的工作量。这四个受限初态的探针只用于诊断。[定位数据](vmem108/comparison.tsv)

C_SD 的两个写地址分段分别耗时 192.1 和 187.2 秒，均未发查询，两段化简各占约 73–76 秒。独立的 120 秒 CPU 栈有 7,427 个样本，其中 1,280 个在原生化简调用链，648 个经过汇合计划发布、常量首次读取和 `simplify_small`。另一次每 13 次化简采一例的探针得到 17,002 例，共 6.91 线程 CPU 秒，其中 `OR(OR,OR)` 占 1.47 秒，`NOT(AND)` 占 0.65 秒。探针样本只用于定位。真实 PMP 循环还会积累多个退出帧，其复合返回类型和函数调用超出了 `loop_fold::exits_always_compatible` 的静态证明范围。首次命中顺序决定结果，合并退出帧需要保存相应的守卫和状态。

候选 120 秒档在 C_LW 完成 32 次扫描，C_SD 完成 49 次，约为基线 4 次、6 次的八倍。600 秒档的 C_LW 恰好在两版都记录到 32 次成功扫描，扫描独占时间从 173.70 秒降到 28.20 秒（6.16 倍）。候选随后完成正常路径。C_SD 两版分别记录 66、75 次扫描，独占时间从 217.73 秒降到 54.45 秒，但候选在 `vmem_utils.sail:230` 的一次通用查询耗时 113.64 秒，两版均到限。C_LD、C_LDSP 在本轮到限前完成的扫描从 87 次降至 55、52 次，改善幅度因输入和执行阶段而异。

## 冻结 SD 和 LOAD

两轮均在 public-Super-Server 使用同一 IR、同一配置和固定编码。每行依次为基线／候选。首轮 SD 的启动相隔 21 秒，LOAD 相隔 62 秒。复测时两版再次重叠运行。墙钟包括程序到限后的收尾。四组 600 秒作业均各剩 1 条，正常完成路径和执行错误均为 0。

| 指令与批次 | 墙钟秒 | CPU 秒 | 峰值 RSS（MiB） | 成功 PMP 扫描 | 原生查询数 | 查询累计秒 |
|---|---:|---:|---:|---:|---:|---:|
| SD 首轮 | 613.2／611.7 | 948.5／802.3 | 3,472／8,966 | 67／75 | 9／11 | 7.8／85.8 |
| SD 复测 | 608.6／612.7 | 781.7／846.6 | 8,886／3,718 | 75／73 | 11／9 | 73.4／1.4 |
| LOAD 首轮 | 614.1／613.5 | 928.2／783.7 | 3,543／8,901 | 68／75 | 9／11 | 2.8／99.3 |
| LOAD 复测 | 621.1／608.9 | 988.3／745.5 | 3,452／9,076 | 65／75 | 9／13 | 1.7／145.2 |

SD 两轮的 CPU 与峰值内存高低均反转。冻结 LOAD 的候选两轮均推进到 75 次扫描，候选 CPU 更少，600 秒窗口峰值 RSS 却可重复地增加到约 2.5–2.6 倍。两版在时限内执行到的查询也不同。按函数、回边 PC、轮次和全部具体整数匹配，并用日志字节位置关联进程 RSS，两轮共有 10 对 LOAD 轮次、10 对 SD 轮次。相同 LOAD 轮次上候选 RSS 高约 4%–11%，SD 高约 4%–8%。例如首轮 LOAD 的两个第 2 轮各从 57.9、60.1 秒缩短至 38.9、38.2 秒，四次均无原生查询。这里的回边对照只覆盖日志记录并能唯一配对的轮次。证据中基线和候选的四个数依次为该轮墙钟秒、原生查询数、采样时刻（自启动起的秒数）和采样 RSS（MiB）。[同轮数据](vmem108/frozen-rounds.json)

### 冻结 LOAD 延长到 1,800 秒

为查明峰值与执行进度的关系，两版在本机相隔约 9 秒启动，使用同一固定编码和配置，只延长程序时限。候选在 1,793.099 秒完成 1 条正常路径，DAG 完整、通过认证，执行错误为 0。基线到限时仍剩 1 条，最后在途快照位于 `vmem_read_addr@149 fold_exit_frontiers`。

| 延长档指标 | 基线 | 候选 |
|---|---:|---:|
| 含收尾墙钟秒 | 1,818.665 | 1,793.099 |
| CPU 秒 | 2,304.986 | 2,195.835 |
| 峰值 RSS，MiB | 9,042 | 9,151 |
| 成功汇合 | 105,182 | 105,183 |
| 完成的 PMP 扫描／匹配 | 75／9,600 | 75／9,600 |
| PMP 扫描汇合独占秒 | 272.34 | 151.51 |
| 原生查询数／累计秒 | 14／414.89 | 14／519.88 |

在相同的扫描与匹配数量下，候选的扫描汇合独占时间下降 44.4%。两版都进入高内存阶段，整个延长档的峰值相差 109 MiB（+1.2%）。候选在 `vmem_utils.sail:173` 上一次已完成的查询用时 280.93 秒。基线到限使完整运行耗时和完整观测公式无法配对比较。

延长档前 600 秒的采样峰值为 3,493／3,668 MiB（+5.0%），末次快照为 63／69 次扫描、各 9 次原生查询。相比之下，两轮正式 600 秒档的候选都已到 75 次扫描，并在到限前升到约 9 GiB。这说明 600 秒峰值对执行到哪个阶段敏感。验收仍保留前两轮观测到的内存回退。前 600 秒的峰值按 0.25 秒一次的进程 RSS 采样计算，整次作业的峰值取子进程资源统计。[分窗数据](vmem108/frozen-windows.json)

## 实现和功能验收

基线为 `5a8dc9db`，候选功能提交为 `1a605a70`。两份二进制分别保存在 `vmem108/bin/base`、`vmem108/bin/candidate`。候选从通过定点测试的工作树源码构建，随后将同一份实现和测试一起提交。

循环在确认提前返回臂后，把继续臂的完整到达条件交给下一轮。原先的 `DefineConst` 缩短了 Rust 表达式，Z3 首次读取绑定时仍会内联此前各轮。候选在已有前缀压缩边界检查返回选择器的原生表达式。复杂守卫通过现有 `abbreviate_guard` 保存为一个新布尔量与完整到达条件的等式，下一轮直接引用这个量。布尔常量及独立分支原子沿用原来的补集表示。当前轮的出口选择器、首次命中顺序、拆片取值和时间预算保持原有语义。[循环实现](../isla-lib/src/executor/region_merge.rs#L3284) · [事务守卫等式](../isla-lib/src/smt.rs#L3756)

回归测试复用首次命中即返回的扫描程序，逐层展开普通定义，只把原生声明当成叶子。16 轮测试在基线先报错，观察到 14 个继续条件，输入数依次为 2 至 15。候选在同一测试中将每轮输入数约束在 3 以内，并通过 Z3 检查全部 16 个布尔输入的路径覆盖和首次命中返回值关系。[回归测试](../isla-lib/src/executor/tests/region_loop_segment_tests.rs#L546)

| 验收项 | 结果 |
|---|---|
| `cargo test --release --offline --locked -p isla-lib` | 1,783 通过，0 失败，28 项按仓库标记忽略。含 54 项集成测试和 3 项文档测试。 |
| `cargo test --release --offline --locked -p isla` | 407 通过，0 失败，1 项按仓库标记忽略。含 38 项集成测试。 |
| `make -C isla test-path-merge` | Sail 插件和两种位宽的 property 程序构建一次，按场景拆成八片。206 个场景 × B64/B129 × 缺省/长跑 × 关闭/递归/平铺合并，共 2,472 项全部 PASS。逐项核对键的并集，无遗漏、重复、XFAIL 或 XPASS。每条外部命令的墙钟外限为 120 秒，以容纳共享主机竞争。 |

C_SH 是两版都能完成的真实指令。主批次基线与候选分别耗时 367.33、486.74 秒，CPU 367.13、484.85 秒，RSS 1,476、1,444 MiB。首轮均完成 13 次 PMP 扫描，扫描独占时间从 16.03 秒降至 10.84 秒。基线有一次 72 秒的通用查询和一次 217 秒的未分类查询。候选同位置的通用查询用时 157 秒。另一次本机重测基线与候选分别耗时 490.26、430.51 秒，CPU 489.74、429.90 秒。该重测的启动相隔 309 秒，约 181 秒重叠。四次均正常完成，两个批次的整体耗时快慢顺序相反。

离线读取主批次的两份 C_SH 缓存，各重建 7 段、1 条正常路径。两版均包含 8 次 8 字节读、1 次 2 字节写和 2 次 1 字节写。进一步展开普通定义，对相邻新声明与不含自身的无条件等式作代入，按声明次序重命名自由量，并对布尔常量、双重否定、交换律和幂等律等作等价化简。基线消去 86 个辅助等式，候选消去 905 个。两版剩余的 550 条不同断言逐式结构相等，自由声明排序与类型、枚举、153 个前态字段、152 个后态字段、执行结果和 11 项访存的完整观测公式（含活动条件、地址和数据）也全部相等。此项检查使用实际表达式，覆盖本次两版完整的 C_SH DAG。[检查脚本](vmem108/scripts/formulas.py) · [比较结果](vmem108/semantic/formulas.json)

每项 600 秒对照使用各自构建的 release 二进制、同一 `rv64d.ir` 和 screen7 为该指令登记的模板。冻结对照使用 `frozen-v3-atomic-20261202/{load,sd}.toml` 及固定编码 `0x0000b103`、`0x0020b023`。作业由共享 daemon 的 default 会话调度，经 `scheduler.native.commands.validate` 校验，求解进程使用 `-T 32` 和 32 GiB 内存上限。4090 隔离期间，将当时排队的 8 个双节点条目和新条目限定在 public-Super-Server，纯排队无进展外限调至 60 分钟。调度器于 13:27 UTC 恢复 4090 派发后，保留已排队条目和同机对照，便携的观测公式复核清单按 4090、本机的顺序登记。逐项日志汇总读取本机工作树。按实测 CPU 使用量调整过部分排队作业的核数预约。原编号取消的 LOADRES、LOAD_FP、STORE_FP 用 `base-sized` 保存同输入重测。

原始输入链接、可重放命令及结果在 `vmem108/<版本>/<指令>/{task.json,evidence/}`。原生查询数取最终 `merge_timing_summary.all_smt`。详细查询日志在达到采样上限时只覆盖一部分。汇合独占时间和查询时间为各线程累加，不能与进程墙钟直接相加。仅把 DAG 的 `complete`、`checked`、未完成数 0 同时成立的作业计作完成。超时作业产出的部分 DAG 只支持进度比较。

## 复现

从工作树根目录复核主批次时，可从 `codex-out/vmem108/base/C_LW/task.json` 取得基线二进制、IR、模板和动态库路径。对应的 `evidence/result.json` 中，`argv` 是实际执行的完整参数。候选使用 `candidate/C_LW` 中的清单。两者均用 `--program-timeout 600 solve-state --clause=C_LW --timeout 7200s`。基线触发 600 秒程序时限，候选提前完成。固定编码冻结 SD 的实际子句为 `STORE`，LOAD 的实际子句为 `LOAD`。矩阵的八片结果已逐键核对。[矩阵核对结果](vmem108/matrix-summary.json)

下列命令可作为本机 32 GiB 作业的命令体，从已有的两份完整 C_SH 缓存复查观测公式。

```sh
export CARGO_TARGET_DIR="$PWD/target" TMPDIR="$PWD/.tmp"
evidence_dir="$PWD/codex-out/vmem108"
for version in base candidate; do
    "$evidence_dir/bin/$version" export-dag "$evidence_dir/semantic/$version" \
        --path-cache-read "$evidence_dir/$version/C_SH/cache/dag" --path-cache-encoding bin
done
python3 -B "$evidence_dir/scripts/formulas.py"
```

## 作业收尾

共享队列中本任务共 111 个条目，含范围调整前已结束的向量作业。108 个已运行至终态，调度器记录 30 个成功、75 个到限、3 个错误。3 个错误分别为预期的红测和两次固定压缩编码的 C_ILLEGAL 译码诊断。启用 C 扩展后的配对探针均成功进入访存。另有 3 个预约在派发前撤回。最终取数作业成功，队列中本任务待执行和运行中的条目均为 0。
