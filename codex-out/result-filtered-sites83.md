# 冻结 SD／LOAD 模型异常过滤调查

## 结论

**本轮未达到 `manifest=complete` 且过滤臂为 0 的验收目标。** frozen-v3 的 600 秒基线中，SD 记录 144 条过滤臂，LOAD 记录 177 条。同机复验的 v3、v4 在两条指令上均记录 177 条。记录全来自 `sys/vmem_pte.sail:151–153`，普通路径过滤均为 0，旧探针的 `sys/vmem.sail:214` 未再出现。六项 600 秒任务均在程序限时落盘 `partial` manifest。

三处 PTE 异常在冻结初态与 Sail 顺序语义的交集中均为 `Unsat`。延迟检查期间，执行器可以先推演尚未判定可行性的臂，在抛出时就累计过滤计数。该计数包括后来回滚的区域推演，无法作为硬件可达前态的数量。香山 MinimalConfig 实际支持 VU、VS 和客户机翻译，属于当前冻结 Sail 模型的覆盖缺口。[可达性检查](privilege-site-check.smt2) · [Z3 输出](privilege-site-check.txt)

`frozen-v4` 中的两份 TOML 只增加指向本报告的注释。复验前用 `tomllib` 验证了两份文件各自与 frozen-v3 解析得到的配置完全相等。已有初态域已排除这三处 PTE 异常的可达条件，进一步缩小初态会影响合法访存。两份配置继续使用 frozen-v3 的 `rv64d.ir`。[SD](frozen-v4/sd.toml) · [LOAD](frozen-v4/load.toml)

## 异常位置与可达性

Sail 源码取冻结 IR 生成记录中的 `2a559c1b83ee3897199cf449df152c1d53fcf2d9`。下文引用的六个 Sail 源文件经 Git 核对与该提交一致。香山源码取 `3f20ac89e9310aa36a4cbc29160bdf6f1a878671`。`MinimalConfig` 继承 `BaseConfig` 的核参数，`HasHExtension=true`、`EnableSv48=true`、`EnableTlbDebug=false`。`CsrCfg` 使用 `wrapper.CSR`，内部实例化 `NewCSR`。下文香山 CSR 结论依据该实例的实现。[冻结 IR 生成记录](../../../output/frozen-v3-atomic-20261202/generation.json) · [Configs.scala:70、93–99](../../../difftest-xiangshan/xiangshan/src/main/scala/top/Configs.scala#L70) · [Parameters.scala:60、75–78](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/Parameters.scala#L60) · [FuConfig.scala:11、312–315](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/FuConfig.scala#L312) · [wrapper/CSR.scala:65](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/wrapper/CSR.scala#L65)

### `sys/vmem_pte.sail:151`，Machine

对 SD 和 LOAD，`effectivePrivilege` 在 `MPRV=0` 时取 `cur_privilege`，在 `MPRV=1` 时用 `(MPP, 0)` 解码。有效特权为 Machine 的条件是 `MPRV=0 ∧ cur_privilege=Machine` 或 `MPRV=1 ∧ MPP=0b11`。两类均可正常访存。`translationMode` 对 Machine 直接返回 `Bare`，`translateAddrWithPBMT` 随即返回物理地址。只有非 Bare 分支才将同一个 `effPriv` 传给 `translate`，经 TLB 命中或页表遍历到达 `check_PTE_permission`。因此 Machine 有效特权与到达第 151 行的前置条件互斥。`satp.MODE` 取 Sv39 或 Sv48 时结论相同。[sys_control.sail:11–14](../../../sail-riscv/model/sys/sys_control.sail#L11) · [types.sail:70–78](../../../sail-riscv/model/core/types.sail#L70) · [vmem.sail:147、198–214、251、353–359、384–418](../../../sail-riscv/model/sys/vmem.sail#L384) · [vmem_pte.sail:145–153](../../../sail-riscv/model/sys/vmem_pte.sail#L145)

香山 `NewCSR` 在正常访存用当前 PRVM 或生效的 MPRV 所选的 MPP 产生 `dmode`。`wrapper.CSR` 把该值连到 TLB，普通 Load/Store 的翻译使能要求 `info.mode < ModeM`，一阶段和二阶段的 PTE 权限检查也受翻译使能控制。有效特权为 Machine 时绕过翻译是硬件的控制流条件。保留 `MPRV=1、MPP=M`、M 态与非 Bare `satp` 共存的合法初态。[NewCSR.scala:1590–1602](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/NewCSR.scala#L1590) · [wrapper/CSR.scala:313–317](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/wrapper/CSR.scala#L313) · [TLB.scala:87–90、138–151、575、588](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/cache/mmu/TLB.scala#L138)

### `sys/vmem_pte.sail:152、153`，VirtualUser／VirtualSupervisor

第 152 行要求 `priv=VirtualUser`，第 153 行要求 `priv=VirtualSupervisor`。在冻结 Sail 访存中，两者都要求 `MPRV=0` 且 `cur_privilege` 分别等于相应虚拟态。`MPRV=1` 路径把虚拟位传成 `0b0`，结果只有 U、S 或 M。v3 的 `[symbolic_registers.cur_privilege].allowed` 已把初态限制为 Machine、Supervisor、User，`misa.bits` 的掩码也已清 H 位。状态来自符号寄存器枚举域约束，路径检查可以重用这份前态；明细日志显示两处均只在区域臂计数。[sys_control.sail:11–14](../../../sail-riscv/model/sys/sys_control.sail#L11) · [types.sail:70–78](../../../sail-riscv/model/core/types.sail#L70) · [target.rs:2147–2193](../src/isarch/target.rs#L2147) · [冻结 SD 初态:98–111](../../../output/frozen-v3-atomic-20261202/sd.toml#L98)

香山 `misa.H` 是复位为 1 的只读位。`MRET` 在 MPP 为 U 或 S 时可以从 MPV 恢复虚拟态，得到 VU 或 VS。普通数据访存也能从 M 态通过 `MPRV=1、MPP=U/S、MPV=1` 得到虚拟有效特权，前提是 NMIE 允许 MPRV 生效。`vsatp` 或 `hgatp` 选择分页模式时，TLB 支持对应的翻译和权限检查。因此这两类硬件状态可达，Sail 的虚拟访存覆盖缺口需要单独处理。冻结配置已定义非虚拟的调查范围，这个范围内观测到的第 152、153 行计数没有可满足的 Sail 前态。[MachineLevel.scala:681、578–593](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/MachineLevel.scala#L681) · [MretEvent.scala:49–69](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/CSREvents/MretEvent.scala#L49) · [NewCSR.scala:1590–1602](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/NewCSR.scala#L1590) · [TLB.scala:124–151、575–588](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/cache/mmu/TLB.scala#L124)

### 旧 `sys/vmem.sail:214` 与 MPP 保留编码

在有效特权低于 M、SXL 为 RV64 时，`satpMode_of_bits` 返回 `None` 才触发第 214 行。Sail RV64 能识别模式 `0、8、9、10`。香山的 `satp.MODE` WARL 域为 `0、8、9`，遇到不支持的模式时整次 `satp` 写入被忽略。frozen-v3 已在 `constraints.initial` 限制 `satp[63:60]`，通过 `mstatus` 位掩码将 SXL 固定为 RV64。SD 和 LOAD 都没有记录到第 214 行。[vmem.sail:198–214](../../../sail-riscv/model/sys/vmem.sail#L198) · [types.sail:372–380](../../../sail-riscv/model/core/types.sail#L372) · [CSRDefines.scala:165–174](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/CSRDefines.scala#L165) · [SupervisorLevel.scala:146–158](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/SupervisorLevel.scala#L146)

`MPP=0b10` 属于另一条入口。若 MPRV 生效，Sail 的 `privLevel_bits` 会在 `core/types.sail:78` 报非法映射，早于 PTE 检查。香山 MPP 使用 `PrivMode`，复位为 U，`isLegal` 只接受 `00、01、11`。正常的 CSR 写入按该合法性检查选择更新，保留编码 `10` 留住原 MPP 值。进入 M 陷阱时 MPP 取原 PRVM，`MRET` 后回写 U。frozen-v3 已排除 `10`，本轮该位置也没有记录。[types.sail:72–78](../../../sail-riscv/model/core/types.sail#L72) · [MachineLevel.scala:578](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/MachineLevel.scala#L578) · [CSRDefines.scala:278–284](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/CSRDefines.scala#L278) · [CSRFields.scala:169、500–508](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/CSRFields.scala#L500) · [CSRModule.scala:51–62](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/CSRModule.scala#L51) · [TrapEntryMEvent.scala:127–129](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/CSREvents/TrapEntryMEvent.scala#L127) · [MretEvent.scala:64–69](../../../difftest-xiangshan/xiangshan/src/main/scala/xiangshan/backend/fu/NewCSR/CSREvents/MretEvent.scala#L64)

## 过滤计数的含义

冻结配置启用 `defer_exit_check`。延迟模式先做结构与有限域恒假检查，未能判定的分支可在保留守卫的情况下继续推演。`discard_path` 在抛出点按是否处于区域内直接累计，再返回 `Run::Dead`。计数接口明确写明包含后来回滚的区域推演。发布 manifest 时，未完成路径使 `completeness` 为 `partial`。若正常完成且过滤计数非零，发布值为 `filtered`。[smt/dedup.rs:39–74](../isla-lib/src/smt/dedup.rs#L39) · [region_merge.rs:431–454、1483–1494](../isla-lib/src/executor/region_merge.rs#L431) · [model_exception.rs:62–89](../isla-lib/src/executor/model_exception.rs#L62) · [stats.rs:277–291](../isla-lib/src/executor/stats.rs#L277) · [path_cache.rs:726–741](../src/isarch/path_cache.rs#L726)

在同一台 `public-4090server` 上另做两项 LOAD 60 秒诊断。原配置记录 15 条臂，每处 5 条，日志有 9 次返回的原生查询。仅诊断时关闭延迟检查得到 0 条，日志有 186 次返回的原生查询，截止时停在首个翻译区域的 `pmpCheck`，因此这次零计数也受进度差异影响。两项都由程序限时结束，manifest 均为 `partial`。三个 PTE 异常前态的不可满足性由控制流与独立 Z3 检查确定。[汇总证据](verified-evidence.json)

## 600 秒验收

工作树已位于 `check/filtered-sites-20261202`，使用预建工作树的基线 `69d0691d538b2fda2b2480c2537ad1ee07da52a0`。基线包含公共规则要求的 `9749c271`，release 构建使用 NVMe 上的指定目录。各轮均使用同一二进制、同一冻结 IR、SD `0x0020b023`、LOAD `0x0000b103`、`-T 32`、程序限时 600 秒和 scheduler 外限 660 秒。scheduler 保持每任务 32 GiB。采用简报指定的冻结直接入口以保留 IR、TOML 和指令编码配对。

| 600 秒试验 | 节点 | 进程秒 | 探索秒 | 写出 RSS（GiB） | 151／152／153 | 过滤臂／过滤路径 | manifest |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| 基线 SD v3 | `public-4090server` | 606.808 | 601.189 | 1.994 | 48／48／48 | 144／0 | `partial` |
| 基线 LOAD v3 | `public-Super-Server` | 607.361 | 602.746 | 2.861 | 59／59／59 | 177／0 | `partial` |
| 同机 SD v3 | `public-Super-Server` | 608.442 | 603.601 | 2.888 | 59／59／59 | 177／0 | `partial` |
| 同机 SD v4 | `public-Super-Server` | 608.448 | 604.212 | 2.934 | 59／59／59 | 177／0 | `partial` |
| 同机 LOAD v3 | `public-Super-Server` | 609.106 | 603.108 | 2.910 | 59／59／59 | 177／0 | `partial` |
| 同机 LOAD v4 | `public-Super-Server` | 606.619 | 602.241 | 2.861 | 59／59／59 | 177／0 | `partial` |

同机复验使用 128 核 `public-Super-Server` 同时接收同一指令的 v3、v4 各一项。4090 节点的 48 核额度及共享负载可能让第二项排队。两组先 SD 后 LOAD，由 scheduler 关闭该批的派发冷却后成对启动，SD 起跑差约 21 毫秒，LOAD 约 0.6 毫秒。v4 与 v3 的进程墙钟相差约 `+0.006` 秒和 `−2.487` 秒，统计的是限时后落盘的进程时长。本轮没有全量完成耗时可用于比较。

六项 600 秒任务均返回 124，summary 为 `program-timeout`，各有 1 条未完成路径、0 条已发布正常路径，明细日志各有 9 次返回的原生查询。审计脚本逐项核对 manifest、summary、scheduler 结果与完整日志中的异常位置计数。`cargo fmt --check` 通过，构建和各轮 scheduler controller 均已退出。[基线任务](baseline-batch.json) · [复验任务](comparison-batch.json) · [审计脚本](audit-filtered-sites83.py) · [汇总证据](verified-evidence.json)

## 阻塞点

当前计数在抛出时登记，缺少区分不可满足推演臂与存在可达前态的异常所需的认证结果。恢复 `complete` 和零过滤的可行后续工作是对异常守卫做可行性判定，将已证不可满足的臂按正常死臂处理，并让可满足的异常在结果中可见。对香山 VU／VS 硬件状态，需要补 Sail 的虚拟访存覆盖。全量完成耗时则需要独立的充分预算复测。上述工作分别涉及执行器、Sail 或运行预算，超出本轮调查及 TOML 范围。
