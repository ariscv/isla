# L2、L3 阶段进展

## 阶段 0：范围与接口核对（2026-11-12）

- 已完整阅读任务书、方案、L1 报告及仓库约定；保留全部现有 L1 未提交改动，不执行 Git 写操作。
- 已核对 Python 的 classify_log、run_probe、observe_run、MismatchTable 和 R-XS-001 的精确条件；原生后端将复用 L1 的构建接口及 difftest 的进程组、父进程死亡信号和子收割者机制。
- 本机 128 核但负载约 140；Cargo 按要求 -j 16，本机 emu 不超过 4。public-4090server SSH 可用（48 核、负载约 12），已有指定运行包。
- 历史结果正在只读清点。后续先冻结测试数据并记录失败，再实现分类、观察和本机/SSH 宿主；每阶段保持可编译并追加此文件。

## 阶段 1：TDD 与历史证据冻结

- 只读清点固定差分目录共 6056 份结果：agree 4569、R-XS-001 分歧 1476、timeout 3、cancelled 8。
- 分层冻结 256 份原始证据，另存 8 份取消结果。首个缺实现的失败记录在 `probe/l2l3/tdd-red.log`。
- 已实现 Rust 日志分类、独立 NEMU 观察及 MismatchTable；使用 L1 的实际 PTE 地址与 RiscvPte，只补窄规则需要的结构、权限及 A/D 位条件。
- 首轮两个定向测试通过；历史测试运行期间我压缩了正在读取的测试数据，造成 JSON 读取失败。这是本轮操作错误，不能算分类差异；停止改动证据后会完整重跑。原始日志保留，压缩只改变保存格式。

## 阶段 2：原生链路接入与首轮判定验证

- 默认执行器已接入 Rust 原生构建、运行和判定；Python worker 保留为显式 `--difftest-backend python`，没有自动切换。
- 宿主配置支持本机与 SSH 列表及各自配额；本机硬上限 4，public-4090server 16，preston 6。远端由独立运行目录、控制心跳、进程组及退出确认管理，取回日志、追踪和控制证据后删除本次目录。
- 首轮可编译，5 项测试通过。历史 256/256 逐字段一致，其中 R-XS-001 55 份、timeout 3 份；另 8 份取消结果完整一致。日志 `probe/l2l3/native-green.log`。
- 测试证据已固定为原 JSON 加 gzip 完整日志，占用约 40MB；初次压缩时的数据读取失败已通过完整重跑排除。
- 旧观察器 DT_NEEDED 使用本机绝对路径。实机验收用同一份 C 源码构建 basename 依赖及 $ORIGIN 路径版本，本机/远端均在单例目录提供 NEMU 链接；没有改 NEMU 或 emu。
- 修复版 emu 的 30 份双后端与 10 份强制 SSH 对照已开始，结果仍待完成。

## 阶段 3：实机首例定位与继续验收

- 首例原生本机与 SSH 都是 agree；Python 拒绝平台锁。定位为 serde_json 受依赖启用 preserve_order 影响，未递归排序；新增复用的 `io::canonical_json`，平台锁与精确输入分组统一采用规范序列化。
- 修复后的实机批次已继续，目前完成的所有本机原生/Python/SSH 对照均一致；尚未把进行中的 30 例记为通过。首轮失败保留在 `probe/l2l3/live-test.log`，继续批次日志 `probe/l2l3/live-test-second.log`。
- 新增窄规则反例（无效项、结构保留位、无高 PPN、权限成功）及原生监督器独立进程组取消/超时清理测试，正在运行全部 fuzz 相关回归。

## 阶段 4：观察器漏采样修复与完整复验

- 首轮实机在第 17 份失败（fixture 016，原件 step7/Sv39 LOAD input-000103）：Rust 为 agree/三方 both，旧 Python ELF 到 GOOD，但无 native trace。完整对照保存在 `probe/l2l3/live-results-before-observer-analysis.json`，没有删除或排除此样本。
- 日志显示旧 ELF 的参考 PC 从 0x80000130 跳到 trap_handler 0x80000168，跨过 payload 0x80000148；旧观察器只在 regcpy/guided_exec 钩子检查起点，批量执行内会漏采样。
- 在 Rust 差分模块目录新增现有 C 观察器的修订版 `nemu_observer.c`，只增加 difftest_exec 批内逐条起点检查，底层仍执行同样的 NEMU 指令；Rust 调度、分类和三方规则不转移到 C，旧 Python 脚本完全不改。
- 回归测试用假的 NEMU 一次执行两条指令，证实原观察器漏采、新观察器捕获；真实失败样本 016 的本机原生/Python 再次运行均 agree/both。默认完整 30 份仍包含 016，已开始全量复验。
- 完整库首轮 249 通过、7 项缺 IR 失败、2 项显式实机测试忽略。已把指定备份 ecfg4b 的 15MB IR 只读复制到当前树（忽略文件），这 7 项单独复验全部通过；接下来重跑完整库。
- `make solve-MRET` 已实际执行：首次缺 IR；补 IR 后进入求解但遇到模型译码 Poison（已有 solve 路径，非差分后端），保留日志，不能记通过；未修改模型绕过。

## 阶段 5：最终回归与跨场景补充

- 补 IR 后完整 `cargo test --lib -j 16`：257 通过、0 失败、2 个需要外部实机配置的测试默认忽略；两个实机测试均单独显式执行。日志 `probe/l2l3/all-lib-tests-final.log`。
- 修订后的观察器通过本地批内漏采样反例和真实 fixture 016 对照。修复版 emu 的完整 30 份双后端、10 份 SSH 全量复验正在进行，所有已完成项均一致。
- 检查抽样发现前 30 份均为 Sv39 LOAD；任务书虽未要求 30 份按场景均分，仍额外补四场景各 2 份真实样本（8 份双后端及 SSH），独立结果文件，避免把单场景验证说成全场景。
- 修订观察器下远端超时/取消再次通过，0 个对应进程组残留。release 二进制构建成功，新命令行参数出现在 --help；格式与空白检查通过。

## 阶段 6：指定实机验收完成

- 修复版 emu 的 30/30 份 Rust 原生与 Python 备份后端分类及三方字段完全一致，0 差异，包含原失败 fixture 016；70 次执行全部 agree/both（本机各 30 次、SSH 10 次）。最终日志 `probe/l2l3/live-test-final.log`，用时 738.40 秒。
- 10/10 份强制 SSH 与本机结果一致。修订观察器下，额外远端超时/取消测试通过并确认 0 进程组残留。
- 本机 emu 与 public-4090server 运行包的 emu SHA-256 同为 aef1fbaf…；NEMU 同为 9188e7dd…；实机配置与完整身份记录已保存到 `probe/l2l3/`。
- 四场景补充对照仍在完成最后几例；之后写最终报告和同步摘要。主验收已通过，MRET 的独立模型 Poison 失败仍保留。

## 阶段 7：报告与收尾完成

- 四场景补充 8/8 双后端、8/8 SSH 全部一致。合计 38 组对照、36 个不同输入、76 次本机和 18 次远端执行，0 差异；主验收 30 份及其 10 份 SSH 独立满足要求。
- 最终检查：完整库 257 通过、0 失败、2 项实机测试已显式运行通过；cargo fmt --check 与 git diff --check 通过；本机/远端对应运行进程均为 0，远端本任务随机运行目录均已清理。
- 最终报告已写入 `report-codex-l2l3.md`，并同步本议题状态、README、命令说明、findings、TODOs 和 RESULTS。保留原始失败记录和全部 L1 未提交内容，没有 Git 写操作。
- MRET 的模型译码 Poison 失败、完整 make solve 未测，以及 preston/硬断/跨进程配额等验证边界已在报告明确说明。实现与专项验收完成，本轮工作结束。

## scheduler 改接阶段 S0：约定与既有能力

- 用户要求替换自写 SSH/remote.sh，已完整读取 scheduler README、run_remote、nodes.conf、QoS、数据管理与 remote-run 技能；T1 节点配置、运行目录保持不动。
- 既有通用入口目前仍限定 isarch/-T/IR/config，不接受任意命令；监督器本身可以监督任意 timeout 子命令。拟添加显式、隔离的通用任务描述入口，继续复用缓存、QoS、owner、监督器与 manage_data fetch，旧 isarch/Make 路径不变。
- nodes.conf 当前 public-4090server 48 核减 external_cores 12，preston 32 核减 10；资源门槛与节点独占规则由 scheduler 负责，不再在 Rust 维护远端槽位。用户禁止改 T1 配置，优先于技能中更新 external_cores 的建议。
- 修改 scheduler 前已跑原有 148 项测试，出现 1 failure、1 error（网络恢复时限相关），日志 `probe/l2l3-scheduler/scheduler-baseline.log`；先复核该基线，不把原有失败藏入本轮结果。

## scheduler 改接阶段 S1：通用命令扩展与 Rust 替换

- scheduler 新增显式 command-task JSON（argv、cores、inputs、outputs、environment、links），默认 isarch/Make 路径不变；复用现有监督器、缓存、QoS、owner、资源保护和 manage_data fetch。新增 4 项测试先失败后通过，含输入/输出角色、核数核对、超时证据、模拟远端执行及完整产物取回后保留。
- 旧 148 项基线中的两个时限测试单独复现失败，尚未修改其逻辑或放宽时限；本轮全套回归正对照基线运行。
- Rust 已删除 remote.sh、自写 SSH/打包上传/远端清理、心跳和远端槽位分配；改为 scheduler 入口及 stop 文件协议，取数使用 manage_data，不删除节点任务或缓存。--difftest-hosts 旧列表配置替换为 local/scheduler 和 scheduler 节点名/配置/核数。
- Rust 调用契约测试先缺实现失败，当前编译验证中；下一步执行本机/4090 各 10 份实机对照，不重复验证 preston。

## scheduler 改接阶段 S2：指定实机完成

- 新实现本机/4090 各 10 份实机结果全部一致（四场景 3/3/2/2），包含 fixture 016；20 次 emu 全部 agree/both。未再验证 preston，未重复跑两台机器。
- 每份远端任务均由真实 scheduler 取得 owner 和资源预约、执行原监督器并确认退出，manage_data fetch 取回完整日志与追踪，节点产物保留。主日志 `probe/l2l3-scheduler/live-test.log`，逐例结果 `live-results.json`，本轮用时 456.83 秒。
- 完整库首轮 256 通过、0 失败、1 项显式实机测试默认忽略，历史 264 份一致；最终源码（补 scheduler 错误与未确认 attempt 拒绝）正在复验。
- 通用任务快速退出时必须补最后一次日志读取；已记录专门失败测试并修正，新测试过程中出现一次原有风格的时限波动，诊断复现已正确捕获错误并退出 1。最终 scheduler 全套测试正在复验；失败原件保留，不放宽时限。

## scheduler 改接阶段 S3：最终回归与共享仓库变更审计

- 最终 Rust 库 256 通过、0 失败、1 项实机测试默认忽略且已显式通过；历史 256 个执行样本及 8 个取消结果全部一致。debug isarch 构建与新参数 --help 通过。
- scheduler 最终 153 项通过（原有 148 项加本轮 5 项通用命令测试），含快速退出日志错误拒绝。基线的两次时限失败与新增测试一次时限波动日志均保留，没有放宽测试时限。
- 已逐例审计 10 个真实 job：execution_confirmed=true，entry/controller 退出均为 0，reserved=0，无未确认旧 attempt、solver/resource 错误，完整日志和 trace 已从归档取出。archive 与节点 attempt 均保留，未调用 delete/prune。
- 发现共享 scheduler 由并行会话加入热重载、代码快照和动态 CPU 准入，并把 nodes.conf 的 external_cores 改成 reserved_cores。本任务从未写 nodes.conf，不能把文件哈希变化误记为本任务修改；保留前后哈希和实机 invocation 配置，未回滚这些并行改动。
- 因共享源码随后变化，追加一次当前共享版本的全套兼容回归；文档按实际情况区分“实机当时配置”和“当前共享配置”，不把其他会话工作算成本轮实现。

## scheduler 改接阶段 S4：交付完成

- 共享仓库并行变更后的全套 scheduler 回归 185/185 通过，未修改其新增动态资源/热重载逻辑，也未回滚节点配置；本任务通用扩展及原有路径均已兼容验证。
- 最终静态核对：Rust 无 Command::new("ssh")、EmuHost::Ssh、RemoteLease 或 remote.sh；旧宿主列表/配额选项和专用测试已删除；cargo fmt、当前工作树及 scheduler 差异空白检查通过。
- 现行 report-codex-l2l3.md、status、README、命令说明、findings、TODOs、RESULTS 已更新；改接前报告作为明确的历史记录单独保存，旧直接SSH证据不计为现行验收。
- 最终交付：库测试256项，历史264份一致，scheduler185项，本机/4090各10份分类完全一致，全部10个job已确认退出和释放预约，日志与trace已取回且节点产物保留。未重跑preston，未清理或修改T1任务，未执行Git写操作，保留L1未提交改动。
