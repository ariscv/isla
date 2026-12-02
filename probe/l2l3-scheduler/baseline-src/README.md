# Make solve 的纯 Python + SSH 调度

直接运行原生 Make 时仍全部在本机执行。只有通过 `make_solve.py` 才启用分布式调度；不修改 `isla/` 的 Makefile、监督脚本或二进制。

调度到 `local=true` 节点的任务直接在请求的原 cwd（例如 `isla/`）执行原命令，使用 `sys.executable` 和原环境。跳过输入冻结、缓存、stage 与 SSH，不建立 `attempt/work/root`，不注入 `_runtime/` loader 或 TMPDIR。JSON、trace、process、status 和 outputs 等产物原地生成，完整 stdout/stderr 直接继承原 recipe 的日志重定向。本地仍受相同 QoS 预约、等待、释放与取消逻辑管理。远端继续使用 SSH、增量缓存和独立 attempt。

```bash
# 方式 A：从仓库根目录启动分布式调度。
python3 scheduler/scripts/make_solve.py -- \
  -C isla -f scripts/run.mk solve -j208 THREADS=32

# 方式 B：在 isla/ 中原生本机运行。
make -f scripts/run.mk solve
```

分布式入口也接受 `solve-memory`、`solve-fd-float`、`solve-fd-nonmem` 和单个 `solve-<clause>`。本地由原程序检查输入，远端分发前检查输入；目前工作区默认 `isla/rv64d.ir` 缺失，实际运行须准备 IR 或传入有效的 `IR_FILE=...`。

初始本地及模拟验证见 [RESULTS.md](RESULTS.md)，全面评审与修复见 [REVIEW.md](REVIEW.md)。2026-11-10 已完成三节点真实 C_ADD 求解，后续通用入口与验收见下节。

## 直接 isarch 与批量实测（2026-11-10）

```bash
python3 scheduler/scripts/run_remote.py --cwd <已存在的任务目录> --threads 32 --timeout 120m -- \
  <绝对路径/isarch> -A <绝对路径/模型.ir> -C <绝对路径/配置.toml> \
  -T 32 --path-merging --timeout 120m --smt-timeout 1m \
  --path-cache-write cache/CLAUSE --path-cache-format both solve-state --clause=CLAUSE
```

`--batch <JSON数组>` 接受每项 `{id, cwd, argv}`；默认保留 16 个排队请求，实际并发仍按 QoS。`--node` 可指定验收节点。`--run-dir` 必须是新目录；任务 cwd 在 workspace 内，输出参数使用其内的相对路径。路径缓存目录由 isarch 新建，调度器只创建父目录。默认外限 120m，入口核对线程需求，不改写 isarch 参数。

复用 Make 后端的主控、缓存、监督器和取消。local 原地运行；远端缓存二进制与其 ELF 依赖，通过同套 loader 执行。isarch 的 solve-state 不使用汇编工具，所用二进制须支持工具路径惰性解析；调度器不缓存工具链。只回传 summary、用例数、退出码、超时、错误行、持续日志尾部和最后 MERGE/FORK/ARM_UNSUPPORTED 快照；不 fetch JSON、样本或路径缓存，不逐文件回传大产物索引。快任务可能没有周期快照，保留空集合。`results.jsonl` 记录完成项，`progress.json`／`status.json`／`storage.json` 记录进行中状态。

入口默认清理继承的 ISLA_* 并设置 ISLA_STATS=1；批次可用 `environment.ISLA_EXPORT_SAMPLES` 指定 cwd 内相对样本输出。`--cache-root` 可重复，用于把旧本地缓存计入总量。任一节点空间低于 80GiB、三节点缓存／输出合计超过 150GiB、RSS 超 32GiB、日志 30 分钟不更新或发现执行错误时全停；du扫描遇临时文件消失时最多完整重扫3次，不采用失败扫描的部分计数；权限／I/O或SSH查询失败暂停该节点新派发并退避，保留诊断；完整报告确认磁盘不足仍全停。Ctrl-C、TERM 或创建 `<run>/stop` 取消本轮所有任务；不自动重跑 UNKNOWN。

```bash
python3 scheduler/scripts/manage_data.py --node preston --job-id <job-id> delete
python3 scheduler/scripts/manage_data.py --node preston prune-cache
```

先删除不再需要的已确认任务，再回收无 attempt 引用的缓存对象。prune-cache 持 owner 锁，有活动主控或未确认 attempt 时拒绝。完整操作步骤见项目 [remote-run skill](../.claude/skills/remote-run/SKILL.md)。

## 网络恢复（2026-11-12）

默认启用节点恢复。owner 预检在各节点后台独立进行，`ready.json` 表示主控可以收请求；节点是否可派发看 `preflight.json` 和 `status.json`，首次完整资源报告前仍不派发。单节点握手失败仅停派该节点，其他节点继续。以下配置放在 nodes.conf 的 `[native]` 后、`[[nodes]]` 前：

```toml
[native.resilience]
enabled = true
preflight_attempts = 3
preflight_timeout = 20
retry_backoff = 2
probe_interval = 10
grace_seconds = 180
rpc_timeout = 15
```

一轮预检最多3次，超时依次20／40／60秒，失败间隔2／4秒；仍失败后每10秒再做一轮。`rpc_timeout` 限制单次 attempt 查询及请求写入。远端 owner 按 controller 随机身份续租，其他主控仍不能共享节点；本地保留原管道持锁和原地执行方式。

远端监督器与 SSH 查询通道分离，任务仍由原监督器执行。每次查询更新 attempt 租约；断连不会立即杀任务，worker 在最后一次续租180秒后才转交 TERM 清理。主控保留原预约，在失联宽限内继续查询同一 attempt；恢复后沿用原结果。持续失联超过宽限后，把旧 attempt 留为 LOST，换 attempt_id 重排 job 到健康节点。旧节点确认其旧 attempt 清理完成前继续隔离；迟到结果只保存在旧 attempt 目录，不覆盖最终 clause 结果，迟到执行错误仍触发原停止规则。显式取消、RSS、磁盘、OOM 和真实求解错误保持原有保护。

连续所有执行节点不可用超过180秒才基础设施全停。资源查询失败仍沿用原来单节点暂停与退避规则，完整报告确认的资源门槛仍全停。超时任务是否继续仍由 `--continue-on-timeout` 决定，不因网络恢复放宽。

`infrastructure-events.jsonl` 逐条记录重试、节点恢复、失联和重排；`infrastructure-summary.json` 汇总事件数。`summary.json` 分开列出最终 job 的 outcomes、solver_errors、resource_problems 与 infrastructure；真实错误按 job 去重，包含迟到错误。LOST attempt 不写入 `results.jsonl`；SQLite 的 attempts 表及 `jobs/<job>/attempts/<id>/` 留存各次状态。结束时仍取不到证据的旧 attempt 列入 `infrastructure.unresolved_attempts`，不能据最终 job 成功推断它已清理。主控崩溃后的自动续跑仍未实现。

`enabled=false` 使用原预检／SSH EOF 取消／UNKNOWN 停止路径。此前 README 中“远端控制 EOF 立即取消、有限取证后 UNKNOWN”的描述适用于该旧路径；默认已由本节替代。入口异常退出也会正确记录 ended.return_code=125，避免预检失败留下0。

## 环境与节点

主控需要 Python ≥ 3.11、GNU Make、Bash、GNU timeout 和 SSH 客户端；节点需要 Linux、Python ≥ 3.10、Bash、GNU timeout。均只需普通用户权限，无 pip 包、容器、sudo 或常驻服务安装。首次连接前须在用户终端建立免密 SSH 和可信 known_hosts；程序启用严格主机密钥检查。

[nodes.conf](nodes.conf) 中的原生字段如下。旧 `[cluster]` 的容器字段只供历史入口使用，新入口不读取容器资源、UID 或镜像设置。

| 节点 | CPU 上限 | priority | weight | work_dir |
| --- | ---: | ---: | ---: | --- |
| public-Super-Server | 128 | 100 | 4 | `scheduler/runtime` |
| public-4090server | 48 | 50 | 1 | `~/isla-runner/scheduler/runtime` |
| preston（大小核，仅补位） | 32 | 10 | 1 | `~/isla-runner/scheduler/runtime` |

`work_dir` 优先于旧的 `remote_runtime`。本机相对路径以仓库根目录为基准，远端相对路径与 `~/` 在 SSH 用户主目录展开。本机 `work_dir` 仅保存节点管理锁等元数据，不作为任务 cwd；已有旧缓存与旧 attempt 保留，新的本地任务不使用它们。CPU 容量再受节点在线 CPU 和 affinity 限制。可选 `external_cores` 静态扣除其他工作负载占用；本版本不使用瞬时 CPU busy 或 loadavg 推算动态空闲。

任务通过 Make 的 `THREADS=32` 声明预计线程数；Make 将其传给 isarch 的 `-T 32`，`native/inputs.py` 自动提取为 `cores=32`。直接 argv 也支持 `--threads 32` 和 `--threads=32`。调度器按这份声明预约，不修改任务参数；声明是资源估计，不是线程数硬限制，`-j208` 只控制 Make 同时启动的 recipe 数。

先选最高优先级的可接单节点，同级按平滑加权轮询分配。当前顺序为本机（100）→4090（50）→preston（10）；不同优先级之间不按weight分摊，preston保留合法最小weight=1，仅补位。4090为48核，external_cores=12后可用36核；按T32半数门槛先预约32核后余4核，因此最多1个T32。preston为大小核处理器，32核扣10核（16:32外部Python约8核及系统余量）后最多1个T32，不追求占满。本机参数不变。接单门槛按每个任务动态计算：

```text
free_cores = cpus - external - reserved
threshold = max(1, cores // 2)
接单条件：节点 online，cores <= cpus，free_cores >= threshold
接单后：reserved += cores
```

| 声明线程数 cores | 动态门槛 threshold |
| ---: | ---: |
| 16 | 8 |
| 32 | 16 |
| 64 | 32 |

`//` 向下取整，1 线程和 3 线程任务的门槛均为 1。恰好达到门槛就允许派单，接单后仍预约完整 cores，可出现有限超售。例如 48 核节点可以接两个 T32 任务，预约余量显示为 -16。同一节点剩余 16 核时，可以接 T16 或 T32，不能接 T64；T64 还须满足节点总容量至少 64 核。

剩余核心低于本任务门槛时溢出给其他可接单节点；全部无法接单时 `reserve` 返回 None，任务保持 WAITING，任意任务完成释放容量后继续派发。`stop_free_cores` 已从 nodes.conf 移除，不再必填；旧配置中残留的同名字段只作兼容保留，不参与调度。

两种后端不能同时把同一组机器当作全部空闲。启用原生入口前应确认旧 HTCondor 无活动任务。

## Make 与输入

入口启动本轮 controller，再在用户 Makefile 后附加一个含 `-include scheduler/integration/solve.mk` 的 Makefile。只有 `solve-%` 使用适配 shell；编译和 `solve-pre`、`solve-kill` 等管理目标使用原 shell。原始 `mkdir`、`flock` 和 `[n/TOTAL]` 在主控执行；进度表示 recipe 已启动，不表示远端完成。proxy 一直等待真实退出证据，把任务退出码交给 Make；GNU Make 自身遇到任务失败通常返回 2。

适配器使用标准库 `shlex` 检查当前 recipe 的有限语法，再由 Bash 执行原文本并在 `exec` 函数处转交真实 argv。它接受当前计数器、进度、`RUST_BACKTRACE=1 exec python3 scripts/solve_process.py run` 和日志重定向结构。改成直接 isarch、`command exec`、其他监督器、动态 shell 参数或额外本地命令会被拒绝；显式 `SHELL`、`.SHELLFLAGS` 的各种赋值覆盖、`--eval`、从 stdin 读取 Makefile，以及 Make 参数内层的 `--` 也会被拒绝；继承 MAKEFLAGS/GNUMAKEFLAGS 的隐藏目录/文件参数同样拒绝。入口命令自身分隔 Make 参数的 `--` 正常使用。它不是通用 Bash 解析器。

排队时只识别原 cwd、监督命令和 `-T`，不读取输入内容或创建缓存。选中远端节点后，才从真实 argv 自动获取 isarch、IR、ISA 配置、workaround、编码片段配置、样本输入与输出参数。支持长参数的 `--key=value`，保留路径中的空格。少量 TOML 配置目录自动镜像；workaround 的 `file="...sail"` 是 IR 源位置，不会上传整个模型源码。只解释本任务实际使用 TOML 的已核实输出字段，未使用配置仍可镜像，但不影响本任务输出判定。配置符号链接保留逻辑目录名，冻结实际内容；输入和可写输出目录冲突会被拒绝。工作区外文件映射到 `_external/`；输出须位于 attempt 内。未知文件接口仍需增加角色识别，目录输入与未确认的配置 include 语义不在当前支持范围内。

远端输入按设备、inode、size、mtime、ctime 检查；变化时复制并校验内容，发布不可变对象。源工作文件不硬链接进缓存。本轮首次准备远端任务时发现的文件版本固定，后续运行感知修改。本地直接读取原文件，行为与原生 Make 相同。各节点以文件锁合并并发传输，只接收缺失对象；小 TOML 改动不会重传 IR 或二进制。这里的增量单位是文件版本，未实现同一大文件内部的 rsync 差量。

远端动态 ELF 的 loader 与 `ldd` 依赖会自动缓存，并在原 timeout 内通过缓存 loader 启动，不依赖远端绝对 Z3 RPATH。缓存ELF及真实isarch在preston／4090的glibc2.35上均已运行；跨版本loader／Z3的短clause验收通过。额外工具、动态打开的隐藏依赖不能由 `ldd` 自动证明完整。

## 状态、日志和结果

每轮入口在终端打印 `scheduler/runtime/native/runs/<run-id>/`。其中 `status.json` 为资源与状态摘要，`state.sqlite` 保存任务状态与状态事件，`jobs/<job-id>/` 保存参数和退出证据。本地额外保存启动/完成元数据，不复制产物或日志；远端另保存实时片段、最终 `tail.log` 与产物索引。

远端任务的数据位于 `<work_dir>/native/`：

```text
cache/<workspace-id>/objects/                 # 不可变共享对象
cache/<workspace-id>/generations/<id>/READY    # 已发布 generation
jobs/<job-id>/attempt-<id>/work/root/isla/     # 独立执行目录
jobs/<job-id>/attempt-<id>/work/stdout.log     # 完整日志
jobs/<job-id>/attempt-<id>/result.json         # 退出证据、索引和尾部
```

本地任务的 `output/log/<clause>.log` 是完整原生日志，直接实时写入，没有调度器首部、截断或尾部重放。本地结果已在原 cwd，无需 fetch；其调度证据见 run/jobs 下的 `result.json`。

远端任务在主控原有的 `output/log/<clause>.log` 接收最多 1 MiB 实时片段（每任务约 4 KiB/s）及最终 64 KiB 尾部，并标明两者可能重叠。它不是完整远端日志。完整 JSON、trace、样本和 SMT dump 留在节点；自动回传监督器 process JSON、状态行、退出码及产物路径/大小。主控不伪造本地监督器 PID，不给大 JSON 写空占位文件。日志配额按任务控制，当前没有额外的全 run 带宽整形。日志通道停止读取不会阻塞 worker 的取消处理；已确认退出但尾部存储失败时单独记 retrieval=pending，仍释放 CPU。

```bash
python3 scheduler/scripts/manage_data.py --node preston list
python3 scheduler/scripts/manage_data.py --node preston --job-id <job-id> summary
python3 scheduler/scripts/manage_data.py --node preston --job-id <job-id> fetch
python3 scheduler/scripts/manage_data.py --node preston --job-id <job-id> delete
```

`fetch` 默认保存到 `scheduler/runtime/native/retrieved/`，也可指定 `--destination <archive.tar.gz>`。归档保留完整结果；其中输入符号链接引用节点缓存，不是可搬移的输入包。取数不会重新求解，删除拒绝未确认结束的 attempt。

Ctrl-C/TERM 只取消本轮任务。本地 proxy 直接启动原监督器，继承原日志文件与完整环境；收到取消或检测到主控退出时，把 TERM 交给原监督器清理 timeout 和后代。proxy 意外退出时，controller 按保存的进程启动身份接管取消；主控异常退出时，包装入口结束本轮 Make，避免 proxy 等待 zombie 主控。部分主控 Python 缺少 pidfd 接口，接管助手使用原监督器同样要求的 `/usr/bin/python3` 验证身份并发信号。收取本地证据时按本次 clause 和 supervisor PID 精确读取 process JSON，保留历史状态行，不将同目录其他任务或旧结果计入完成证据。旧路径（resilience.enabled=false）：远端仍由 worker 监督，控制通道 EOF 或 60 秒租约失效也会触发清理。断线时短暂重连读取最终证据；无法确认则记录 UNKNOWN、返回 125、保留预约并隔离节点，不自动重跑。下一轮发现旧 attempt 未确认结束会拒绝该节点，须先查看节点 result.json 与进程证据。本地未确认任务另记录在 `<work_dir>/native/local-unknown/`，核实任务已结束后再人工处理该记录。SQLite 用于留存与核查，目前不提供主控崩溃后的自动续跑。

同一 cwd 有 Make 运行锁；每节点还持有主控独占锁，防止多个 controller 重复计算同一份容量。因此当前不同工作树也不能同时共享同一节点。此限制不影响单轮多机调度。原生模式不会申请这些锁。

## 验证与历史入口

```bash
python3 -m unittest discover -s scheduler/tests -v
```

测试使用 `scheduler/runtime/` 下的原生 Makefile 副本与短任务，覆盖两种模式、本地零缓存/零 stage/零 SSH、原地完整日志和产物、原环境、QoS、远端增量缓存、SSH 协议、退出码、租约、取消、取数及 ELF 运行库。实际验证范围和日志见 [RESULTS.md](RESULTS.md)，实现状态见 [NATIVE_STATUS.md](NATIVE_STATUS.md)。

旧容器部署与提交工具保留，历史记录见 [PLAN.md](PLAN.md)、[RESEARCH.md](RESEARCH.md)。读取旧 Condor 数据须显式使用 `manage_data.py --backend condor ...`；默认取数后端已经改为 native。旧验证不能作为原生三节点验收。

2026-11-11满载资源查询：transport.usage的15秒看门狗曾在preston真实F64验收时触发，导致全停；旧日志无法细分SSH启动／du等待原因。现最多等待60秒取得完整资源报告，deadline触发明确说明原因，仍全停、不复用旧值或部分计数、不自动重试。新增2项TDD，全套103项通过；后续真实满载复验见实测第62—63轮。


2026-11-11停止规则：普通合并拒绝的次数／占比仅作为观察，不自动停止；unknown_extern仍为错误。直接入口加`--continue-on-timeout`时，仅监督器确认的纯外部墙钟timeout/124记录后继续派发，其他执行／资源错误仍全停；不加该参数时保留原超时退出。启用后批次exit0只说明调度完成，必须逐项读取results.jsonl，timeout不等于finished。本项目remote_driver.py启用此参数，将超时待修及最后拒绝原因／源位置写known-slow.json，重启跳过其deferred项。


2026-11-11第70轮资源查询修订：资源查询改为每节点独立轮询；首次完整报告前不派新任务。查询异常或单次60秒超时时，仅暂停该节点的新预约，不取消运行任务、不释放其预约、不把节点改成执行身份未知；5／10／20／40／60秒退避，后续封顶60秒，连续5次失败写resource-warnings.json告警，仍不全停。完整报告恢复后清零失败并恢复该节点资源准入，但不会解除执行身份未知等其他隔离。storage.json的checks标记paused／last_error／next_check／last_success，旧资源数值仅作诊断，不能据其向暂停节点派单。各节点并行，单次SSH查询仍60秒有界，du总扫描45秒有界；超时诊断包含最后阶段，完整报告含timings。实际磁盘／总缓存门槛仍全停，其他执行错误规则不变。


2026-11-11节点偏好调整：preston降为低优先级补位，优先使用4090。当前controller仅启动时load_config并构造QoS，不支持热加载；修改nodes.conf不会改变已启动主控的内存配置。让当前批次自然结束，下次启动自动使用新顺序，不为切换配置取消运行任务。


2026-11-11第71轮停写保护修订：客户端日志可能在排队前创建，不能用文件mtime推断任务运行时长。仅实际Popen后且曾观察到字节输出的任务，按单调时钟计算1800秒无增长才停止；空日志由外部墙钟等保护。progress的running_seconds与log_idle_seconds为运行期指标，log_mtime仅供诊断。


### 独立运行的资源例外

默认RSS32GiB、停写30分钟的规则不变。确有授权的独立探针可通过单独的`--config`文件设置`[native].direct_resource_limits`，由本地及远端manifest共同执行：`rss_limit_bytes=0`表示取消RSS门槛，但必须设置正的`min_available_memory_bytes`；`stop_on_oom=true`监测Linux全机OOM计数增加；`log_stall_seconds=0`关闭单纯停写判据，须由外部监控结合CPU及外限管理。未设置时普通任务不受影响，不改共享nodes.conf。

第79轮专用配置以可用内存20GiB底线和OOM全停替代32GiB RSS门槛，两个节点独立执行；该资源例外不代表主队列默认值变化。范围、授权与测试见[探针记录](../agents/pathmerge_remote_20261110/round79-smt-timeout-probe.md)。
