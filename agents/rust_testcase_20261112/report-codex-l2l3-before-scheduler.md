# L2、L3 实施与验收报告

结论：L2、L3 已接入 Rust 默认执行器并通过专项验收；历史 264 份结果一致，指定实机 30/30、SSH 10/10 一致，另有四场景补充对照通过。MRET 冒烟进入求解后遇到模型译码 Poison，不能记为通过；完整 `make solve` 未测。

## 完成内容

L2 直接复用 L1 的内存样本、汇编生成和构建接口，不再经过 Python 或 certified.jsonl 往返。原生后端负责 emu 启动、周期上限、完整日志保存、出口与哈希关联检查，以及 GOOD/BAD TRAP、ABORT、limit、framework-abort、timeout 分类。Python worker 保留为显式 `--difftest-backend python`，没有失败后自动切换。

宿主配置在 options.rs，支持本机及 SSH 列表、逐宿主配额和轮转分配。本机配额上限 4、public-4090server 上限 16、preston 上限 6；实际对照每批只用一个执行槽，补充批次与主批次重叠时本机/远端最多各 2 个 emu。ELF 在本机构建，SSH 上传 ELF 和观察器，调用运行包的 run-emu.sh，取回完整日志、NEMU 追踪与退出证据。复用进程组、父进程死亡信号、子收割者及独立子会话清理；远端另监测控制管道断开、心跳和期限，回收失败明确记录并保留取证目录。

L3 已迁移独立 NEMU 观察、Isla/XS/NEMU 三方判定、MismatchTable 的精确键/计数/代表样本，以及 R-XS-001 原有窄规则。PTE 地址复用 L1 最小遍历，字段解释复用 RiscvPte；只补结构合法性、超级页对齐、权限和 A/D 位判定，不移植完整 pt_decode。观察器环境按单次 Command 设置 XIANGSHAN_DIFF_SO、PAYLOAD_PC、EXIT_LOW、EXIT_HIGH，没有生产路径的进程级环境污染。

## 金标准与 TDD

只读清点指定备份固定目录 6056 份：4569 agree、1476 条 R-XS-001、3 timeout、8 cancelled。冻结 256 份完整案例与 gzip 原始日志，另保留 8 份取消结果；测试不启动 Python，也不要求原备份仍存在。

| 历史类别 | 对照数 | 不一致 |
| --- | ---: | ---: |
| agree | 198 | 0 |
| R-XS-001 | 55 | 0 |
| timeout | 3 | 0 |
| cancelled | 8 | 0 |
| 合计 | 264 | 0 |

逐字段核对 bucket、agree、三方 cause、isla_consistent_side、mismatch.filtered、known_rule 和完整 group_key，同时核对分类的出口、原因、哈希、命中次数等字段。额外反例覆盖错误 GOOD、重复出口、框架失败、limit、全部一致方向、引导 cause 与独立 NEMU cause 分离，以及结构错误不能套用窄规则。

先写测试的缺实现失败见 `probe/l2l3/tdd-red.log`、`host-tdd-red.log`。首轮历史测试期间我压缩了正在读取的数据，造成读取失败；这是本轮操作错误，记录保留，固定证据后完整重跑通过。此失败没有记作分类差异。

## 实机与远端结果

受测 emu 为任务书指定修复版，SHA-256 为 aef1fbaff6d4f867c0668f9c3598bc9a2b8c82372f7d6a9b085c901c71f8d809；本机与 public-4090server 运行包相同。NEMU SHA-256 为 9188e7dda30709962f0bfbc1dd87cea73d88a18c92c30892f93ed529c22def43，两端相同。观察器源码与编译命令见下文，完整身份记录在 `probe/l2l3/binary-sha256.txt` 和 `remote-binary-sha256.txt`。

| 对照 | 结果 | 证据 |
| --- | --- | --- |
| 指定 30 份本机 Rust/Python 后端 | 30/30 一致，全部 agree/both | `live-test-final.log`、`live-results.json` |
| 其中强制 SSH | 10/10 与本机一致 | 同上 |
| 四场景各 2 份补充对照 | 8/8 双后端、8/8 SSH 一致 | `live-mixed-test.log`、`live-mixed-results.json` |
| SSH 超时及取消 | 2/2 预期结果，0 进程组残留 | `remote-cleanup-test-final.log`、`remote-cleanup-results.json` |

指定 30 份都是 Sv39 LOAD，包含正常、页异常、访问异常及历史规则样本；另补 Sv39/Sv48、LOAD/STORE 各 2 份，不把单场景说成全场景。合计 38 组双后端对照、36 个不同输入，76 次本机执行和 18 次远端执行，0 分类差异；补充组中 2 份 Sv39 LOAD 与主批次重复。远端最终无本任务运行目录或对应 emu 残留，汇总为 `probe/l2l3/acceptance-summary.json`。

### 两个实际发现与修复

首次实机的 Python 后端拒绝测试生成的平台锁：当前 serde_json 保留插入顺序，Python 在哈希前递归排序。新增共享的 canonical_json，平台关联和精确键统一排序；固定测试后重新验收，没有放宽锁检查。

第二轮第 17 份（fixture 016，备份 step7 的 Sv39 LOAD input-000103）出现 Rust agree、Python worker-error。旧 ELF 到 GOOD，但观察器没有触发：参考 PC 从 0x80000130 跳到 trap_handler 0x80000168，跨过 payload 0x80000148；旧观察器只检查寄存器同步与 guided_exec 钩子。新增修订观察器，在 difftest_exec 批内逐条检查起点，底层仍执行同样的 NEMU 指令，Python 脚本不改。假 NEMU 回归明确证明旧版本漏采、新版本捕获；真实 016 单独复验和最终 30 份复验都通过，没有排除此样本。失败原件保存在 `live-results-before-observer-analysis.json` 与其输出目录。

这份 C 适配器仅负责既有 NEMU 的观测钩子；调度、样本生成、分类、三方判定与规则均在 Rust。SSH 另要求观察器不绑定本机绝对依赖路径，因此使用 basename NEMU 依赖和 $ORIGIN；同一动态库用于本机与远端。

## 复现命令与检查

Cargo 始终使用当前工作树 target 和 -j 16；Z3 设置沿用 L1：

```sh
export CARGO_TARGET_DIR="$PWD/target"
export RUSTFLAGS="-L native=$HOME/.local/opt/z3-official-1fd1d3613/lib -C link-arg=-Wl,-rpath,$HOME/.local/opt/z3-official-1fd1d3613/lib"
cargo test --lib -j 16
L2L3_LIVE_CONFIG="$PWD/probe/l2l3/live-config.json" cargo test --lib -j 16 live_fixed_emu_python_native_and_ssh_agree -- --ignored --nocapture
L2L3_LIVE_CONFIG="$PWD/probe/l2l3/live-config.json" L2L3_LIVE_MIXED=1 cargo test --lib -j 16 live_fixed_emu_python_native_and_ssh_agree -- --ignored --nocapture
L2L3_LIVE_CONFIG="$PWD/probe/l2l3/live-config.json" cargo test --lib -j 16 live_ssh_timeout_and_cancellation_clean_remote_processes -- --ignored --nocapture
cargo fmt --check
git diff --check
```

观察器构建（runtime 目录中的 NEMU 链接指向指定修复版配套动态库）：

```sh
gcc -shared -fPIC -O2 -Wall -Wextra -Werror -o probe/l2l3/runtime/observer.so \
  src/isarch/fuzz/difftest/nemu_observer.c -Wl,--no-as-needed \
  -L "$PWD/probe/l2l3/runtime" -l:riscv64-nemu-interpreter-so '-Wl,-rpath,$ORIGIN' -ldl
```

完整库最终 **257 通过、0 失败、2 个显式实机测试默认忽略**，其中 fuzz 普通测试 44 项通过；忽略的两项已分别显式运行通过。格式、差异空白检查和 release 构建通过，--help 可见新增参数。原有 Rust 告警未修改，没有给未使用变量加下划线。

完整库首轮 7 项因缺 rv64d.ir 失败。只读复制指定备份 ecfg4b 的 15MB IR 到当前树后，这 7 项单独及完整库都通过；IR SHA-256 为 97199a835168371fec2e4d0cae4145e186c4b1f74232e3d5d3dc4017c4b41b91，文件受忽略规则管理，没有改 IR。

实际执行的冒烟命令为 `CARGO_BUILD_JOBS=16 make solve-MRET THREADS=8 OUTER_TIMEOUT=60s SOLVE_TIMEOUT=55s Z3_TIMEOUT_IMPL=direct`。首次缺 IR；补 IR 后产生 3 条部分用例，退出 1，原因为 `Unreachable: zext_decode 译码回环返回非具体值: Poison`。日志在 `probe/l2l3/make-solve-MRET-with-ir.log`、`output/log/MRET.log`。没有修改模型绕过，也未执行全量 make solve。

## 改动文件与边界

- `src/isarch/fuzz/difftest.rs`：后端分派、宿主槽位、共享进程监督与清理测试。
- `src/isarch/fuzz/difftest/{classify,host,native,observe,tests}.rs`：分类、宿主、原生链路、三方规则与测试。
- `src/isarch/fuzz/difftest/remote.sh`、`nemu_observer.c`：远端进程监督、NEMU 批内观察起点。
- `src/isarch/fuzz/options.rs`、`src/isarch_main.rs`：默认 Rust、显式 Python、宿主配额、构建与周期参数。
- `src/isarch/fuzz/io.rs`、`oracle.rs`：规范序列化、判定职责注释。
- L1 的 `testcase.rs` 仅把既有出口原因常量开放给同级模块复用，生成和构建逻辑不改；原有未提交 L1 改动全部保留。
- `Cargo.toml`、`Cargo.lock`：直接使用锁中已有的 regex 版本。
- `tests/difftest_fixtures/`、`probe/l2l3/`：历史金标准、冻结脚本、反例观察器、实机与回归证据。
- `README.md`、`specs/isarch-cli.md`、本议题报告/进展/状态及 `agents/findings.md`、`specs/TODOs.md`、`docs/RESULTS.md`：使用说明与摘要。

没有 Git 写操作，没有改旧 Python、其他工作树、scheduler、emu 或 NEMU。只增加当前树的源码、测试与产物，单元测试临时目录测试后移除；远端只使用本任务随机运行目录。target 从约 2.8GB 增至 4.4GB，实机产物约 632MB、金标准约 40MB，新增占用低于 3GB，满足 20GB 上限。

未验证 preston 实机运行（配额和配置有测试）、跨进程共享配额、网络硬断与远端主机重启、所有 ld/sd 状态或真 S 态的 L2 实机运行；L1 已有真 S 态验收不冒充本轮复验。宿主配额作用于单个执行池，多个独立进程仍需调用方分配资源。必须使用修订且可搬移的观察器重建配置，旧观察器的批内漏采样限制没有被规则掩盖。本轮按任务书使用历史认证输入作回归金标准，没有重新认证 corpus，也没有性能收益结论。
