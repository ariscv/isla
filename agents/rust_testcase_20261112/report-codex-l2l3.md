# L2、L3 实施与 scheduler 改接报告

结论：现行远端实现已统一调用仓库 scheduler，已删除自写 SSH、远端槽位表、remote.sh 及对应选项和测试。Rust 库 256 项、历史 264 份一致性、本机/4090 各 10 份实机验收通过；共享 scheduler 最后兼容回归 185 项通过。保留全部未提交 L1 内容，没有 Git 写操作。

## 现行实现与范围

L2 默认 Rust 后端直接复用 L1 构建，运行 emu 并分类完整日志；Python 仍为显式备份，不自动切换。L3 的三方 cause/一致方向、MismatchTable 与 R-XS-001 保持 Rust 实现，PTE 证据复用 L1 最小遍历和 RiscvPte，没有整体迁移 pt_decode。既有观察器批内起点修复保持不变。

本机仍直接运行 emu。远端改为：

1. Rust 写出显式 scheduler-task.json：命令、核数、ELF/观察器输入、环境、输出及预部署 NEMU 的链接。
2. 调用已有 scheduler/scripts/run_remote.py，指定原 nodes.conf 和节点名，不解析 SSH 地址或计算远端槽位。
3. scheduler 沿用 owner、QoS、外部负载/预留、缓存、原 solve_process 监督器、timeout、资源保护及取消流程。
4. Rust 只使用 scheduler 的 stop 文件请求取消，并等待入口结束；退出证据不确定或存在未确认旧 attempt 时不判为正常完成。
5. 通过已有 manage_data.py fetch 取回归档，只取出本次 job/attempt 的完整 stdout.log 和 native-nemu-trace.jsonl。scheduler run、归档、节点 job 和缓存都保留，不自动 delete/prune。

删除了 remote.sh、SSH 命令拼接、上传/清理逻辑、控制心跳、RemoteLease、逐宿主配额和槽位分配。删除旧 `--difftest-hosts` JSON 列表、SSH 地址/远端工作根等配置及旧 SSH 专用测试。本机有界工作池和进程树清理保留。

## scheduler 调研与最小通用扩展

已完整阅读 [scheduler README](../../../../scheduler/README.md)、run_remote.py、manage_data、nodes.conf、QoS、worker、controller 和 [remote-run 技能](../../../../.claude/skills/remote-run/SKILL.md)。旧 run_remote 仅接受 isarch，并依赖 -T、IR/config 和 isarch summary，无法直接运行节点已有 run-emu.sh；因此增加显式 `--command-task`，不放宽旧 isarch 参数推断。

通用任务必须声明 id、argv、cores、inputs、outputs，可声明 environment、links。命令和链接的 ~/ 在执行节点展开，不拼接业务 shell；输入来源为本机绝对文件路径，输入/输出名不能越界或占用内部目录，输入不能被输出覆盖。任务复用原缓存、QoS 和监督器；普通命令不要求 isarch summary，成功必须有退出证据且无日志/资源错误。快速退出时补读最后日志，不能漏掉末尾错误。

本轮对 scheduler 的功能改动仅在：

- 新增 `native/commands.py` 与 `tests/test_command_tasks.py`。
- `scripts/run_remote.py`：显式命令入口及 generic outcome；batch 条目也可指定完整 command_task。
- `native/controller.py`、`proxy.py`：转交显式任务与冻结输入；旧 isarch/Make 分支不变。
- `native/local.py`、`worker.py`：通用任务结束时完整读取日志。
- README：通用命令、核数、产物与取数说明。

没有实现另一套连接、队列准入或槽位算法。每个 Rust 单例调用建立独立 scheduler run；节点 owner 本来就禁止多 controller 共享，独立调用建议 `--difftest-workers 1`。同一主控的多任务并发可使用 scheduler 的 --batch/queue-depth；Rust 工作线程数不代表远端可用核数。

## 资源、节点与并行会话边界

本轮实际只在 public-4090server 验证，未在 preston 重跑。按相同入口改 `--difftest-node preston` 即使用其原节点配置与预部署运行包；未重新验证该节点实机行为。

实机时 nodes.conf 为 4090 48 核、external_cores=12；preston 为 32 核、external_cores=10。每个 emu 通过任务 cores=4 声明资源；准入与预约由 scheduler 计算，实际单例串行。10 个 run 都确认退出、预约归零，无未确认旧 attempt、solver/resource 错误，日志与追踪完整取回。

收尾时发现共享仓库另一个会话加入热重载、代码快照和动态 CPU 准入，并把节点静态值迁为 reserved_cores。该配置文件哈希因此变化，但本任务从未写 nodes.conf，也未回滚或改动 T1 运行目录。前后哈希与每次实机 invocation 配置保存在 `probe/l2l3-scheduler/`。当前策略由 scheduler 的动态他人负载、reserved_cores、max(预约,本轮实测) 和半数核门槛决定；Rust 不覆盖这些策略。并行会话成果不计作本轮实现，随后补跑共享版本全套测试 185 项通过。

遵照用户“不改 T1 配置”的要求，没有执行技能中更新 external_cores 的建议；取回日志与产物由本次用户要求明确授权。没有手动 SSH、夺取 owner、删锁、取消 T1 或清理其缓存。

## TDD、历史与库验收

修改 scheduler 前先跑原有测试：148 项中出现 1 failure、1 error，均为网络恢复测试时限；单独复核曾复现。原始日志为 scheduler-baseline.log 和 scheduler-baseline-recheck.log，未放宽时限或修改旧测试。

新通用任务测试先缺实现失败，随后通过，覆盖环境、输入角色、核数核对、超时证据、完整日志/产物取回及节点保留。新增“快速退出仍扫描错误”先失败，再补最后一次日志读取；期间有一次时限波动，诊断复现正确返回 1，原件保留。Rust 也先写调用契约测试，再实现 scheduler 宿主。

| 验收 | 最终结果 | 证据目录 probe/l2l3-scheduler/ |
| --- | --- | --- |
| 完整 Rust 库 | 256 通过、0 失败、1 项需外部实机配置而默认忽略 | all-lib-tests-final.log |
| 历史执行结果 | 256/256 一致：198 agree、55 R-XS-001、3 timeout | 同上及 tests/difftest_fixtures/ |
| 历史取消结果 | 8/8 一致 | 同上 |
| scheduler 扩展后全套 | 153/153，通过旧 148 项及新增 5 项 | scheduler-regression-final.log |
| 并行变更后的共享 scheduler | 185/185 | scheduler-shared-current-regression.log |
| isarch debug 构建与参数 | 通过 | build-isarch.log、isarch-help.log |
| cargo fmt / diff 空白检查 | 通过 | fmt-final.log、diff-check-final.log |

历史逐字段核对 bucket、agree、三方 cause、isla_consistent_side、mismatch.filtered、known_rule 和 group_key；金标准与判定逻辑未因本次调度改接而变更。删除了依赖旧 SSH/remote.sh 的测试，不能把此前直接 SSH 的结果算作本轮 scheduler 验证。

## 本轮实机：一轮、单远端节点

修复版 emu、配套 NEMU 和修订观察器沿用既有配置；ELF 全部在本机构建。用十个不同输入，逐例在本机和 scheduler 的 public-4090server 运行：

| 场景 | 本机 | scheduler 远端 | 分类差异 |
| --- | ---: | ---: | ---: |
| Sv39 LOAD | 3 | 3 | 0 |
| Sv39 STORE | 3 | 3 | 0 |
| Sv48 LOAD | 2 | 2 | 0 |
| Sv48 STORE | 2 | 2 | 0 |
| 合计 | 10 | 10 | 0 |

20 次执行全部 agree/both，包含原漏采样 fixture 016。实机只跑这一轮，没有再到 preston 交叉验证。日志 live-test.log，逐例 live-results.json，审计汇总 acceptance-summary.json；用时 456.83 秒。每个本地单例目录保留 scheduler-task.json、scheduler-run、scheduler-result.json、scheduler-artifacts.tar.gz、完整 difftest.log 和独立 NEMU 追踪。汇总列出全部 10 个真实 job/attempt 及节点保留路径；每份 entry/controller 都退出 0，reserved=0，未确认旧 attempt 数为 0。

这十次实机采用当时的配置；并行会话后来新增的动态 CPU/热重载策略只做了共享版本测试回归，没有以本轮结果冒充其真实高负载验收，也未因此重复跑第二轮 emu。

## 使用与复现

远端调用选项为：

```text
--difftest-host scheduler
--difftest-scheduler <仓库已有scheduler/scripts/run_remote.py>
--difftest-scheduler-config <已有nodes.conf>
--difftest-node public-4090server
--difftest-remote-bundle ~/isla-runner/emu-bundle-3f20ac89e
--difftest-scheduler-cores 4
--difftest-workers 1
```

本机默认 `--difftest-host local`；最大 4 个 emu。观察器仍使用 basename NEMU 依赖与 $ORIGIN，构建命令见 [命令说明](../../specs/isarch-cli.md#fuzz)。生产主线的构建、分类与三方判定在 Rust，Python 只用于用户指定的 scheduler 基础设施。

```sh
export CARGO_TARGET_DIR="$PWD/target"
export RUSTFLAGS="-L native=$HOME/.local/opt/z3-official-1fd1d3613/lib -C link-arg=-Wl,-rpath,$HOME/.local/opt/z3-official-1fd1d3613/lib"
cargo test --lib -j 16
L2L3_SCHEDULER_LIVE_CONFIG="$PWD/probe/l2l3-scheduler/live-config.json" \
  cargo test --lib -j 16 live_local_and_scheduler_ten_samples_agree -- --ignored --nocapture
cargo build --bin isarch -j 16
cargo fmt --check
git diff --check
```

scheduler 测试在其仓库根执行 `PYTHONDONTWRITEBYTECODE=1 python3 -m unittest discover -s scheduler/tests -v`。测试只创建各自临时目录，没有使用或更改 T1 的真实任务目录；真实任务不自动清理，后续显式管理仍使用原 manage_data。

## 文件与未测事项

当前工作树修改 `difftest.rs`、`difftest/host.rs`、`difftest/tests.rs`、options.rs、isarch_main.rs；删除 `difftest/remote.sh`，同步 README、命令说明与议题报告/状态。L1 的实现和未提交内容保留，L3 历史判定不改。scheduler 的通用扩展位于仓库根，需与本工作树代码一并评审；其余热重载/动态 CPU 修改属于并行会话，不是本轮扩展。

本轮未重跑 make solve/MRET；原有 MRET 的模型译码 Poison 失败不变，完整 make solve 仍未测。未验证 preston、新动态策略的真实满载、主机重启或硬断网。取消/未知执行的生命周期使用 scheduler 原机制，本轮不保留另一套 SSH 清理。旧方案与原观察器问题的历史证据见 [改接前报告](report-codex-l2l3-before-scheduler.md)，其中直接 SSH 方案已经废止。
