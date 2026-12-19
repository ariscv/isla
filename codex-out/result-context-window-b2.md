# Batch 2 活前导实现与验收

本批次以 `d70ddbb1` 为基线，在 `feat/context-window-b2-20261219` 实现 Level 1 零汇点活前导。仅同时启用 `fuzz-shadow`、`fuzz-prelude` 时可生成和认证。没有新增命令行参数。可用原有的阴影概率零配置关闭生成，也可用原有消融选项关闭前导或增量生长。

## 生成和证明

- `src/isarch/fuzz/shadow.rs` 保留死路径的 `val_can_retire` 和固定种子合成流程。架构夹具移入 `shadow/tests.rs`。新模块 `shadow/live.rs` 从目录中的显式目的槽位选取候选，通过 `zero_register_encoding`、`zero_register_name`、`materialize_node` 和原有编码检查点具体化。两种策略均优先分散子句和路径，混排额外优先选择不同模型构造子。合成结果没有认证位，也不删减主样本保护集合。
- `src/isarch/isa/riscv/fuzz_support.rs` 负责 RISC-V 准入。只允许 32 位、目的为零寄存器的基础整数运算和已启用的乘除子集。分别检查字长、保留位、M 与 Zmmul，拒绝压缩、PC 相对计算、控制流、系统、访存、浮点和向量等编码。主指令访问退休计数器、入口不对齐或顺序落点不一致均拒绝。
- `exec.rs`、`resident.rs`、`path_cache.rs` 和 `path_cache/publish.rs` 随每条路径保留子句路径总数、入口事件边界、探索完整性、异常过滤与来源凭据。加载时用当前 IR 和配置输入哈希、清单版本、执行摘要及本轮过滤记录收紧凭据。多缓存合并后按子句检查全体凭据、路径数量和签名唯一性。缺少凭据的旧缓存仍可供原用途使用，不能签发活前导证明。
- `LivePrefixProfile` 采用独立的必然退休判定。通用 ISA 默认拒绝，RISC-V 要求成功构造子和单位载荷。守卫值及符号构造子要求所有备选安全。核对完整执行迹、访存、全量写守卫和前后态。存在未追踪寄存器、读取程序计数器、控制转移、访存、未完成结果或无法解释的效果时保守拒绝。
- 对每条最终指令在全部驻留路径的完整检查点上绑定 `$encoding` 和主样本共同前态。不同路径的符号空间独立，因此逐路径检查。每条指令至少一个路径可满足，且每个可达路径均须证明写入或状态变化的反例不可满足。未知、取消和查询错误均不能通过。编码检查点仅用于生成。
- 安装起点按主地址减去全窗总字节数计算，按顺序逐条检查加法、位宽及顺序差值，末端必须正好进入主指令。模型已固化入口地址，故仅允许在完整执行迹未读程序计数器、写守卫及后态证明不变时同时平移入口地址与顺序落点。其余架构状态逐条保持不变。无法确定这对入口常量时拒绝。

## 认证、安装与调度

- `isla-lib/src/executor/samples.rs` 反序列化时消费并丢弃外部自报的 `main_certified`、`live_prefix_certified`、`actual_certified`、`installed`，兼容没有新字段的语料。`classifier.rs` 让快档、认证档和外部语料统一先认证主指令，再独立证明活前导。启用回放时还须通过平台预检。仅模型判定不会设置 `installed`。普通硬件入口要求全部证明有效。
- 屏障和活前导互斥，各自独立校验编码，再共用 2 至 6 条的安装检查。屏障生成随之改为两条，旧单条屏障仍可解码，但不能按新规则安装。地址检查包含减法下溢、四字节对齐、测试桩保留区、可执行 RAM、内存写和未跳分支目标。沿用现有测试桩安全空洞下界 `reserved[0] + 0x700`，链接时仍由现有断言检查实际 `.text.init` 末端，ELF 校验核对最终地址与字节。`installed` 表示安装预检通过，硬件是否实际完成由执行结果独立记录。
- 续跑或导入活动语料时，将不能重认证的活前导整条隔离到 `rejected-live-prefix.json` 的编号和原因清单，保留其他有效条目和原始历史。全部被拒时明确报错。普通主指令兼容性和语料格式错误仍按原约束处理。去重键只使用原路径输入和实际窗口字节，忽略拓扑及认证位。
- 路径跳转不继承活前导。回放改动内存后清空旧认证。SimFuzz 转硬件专用时只保留当前平台允许且长度合法的屏障。DRVFuzz 继续清除整个 Shadow。
- `campaign.rs` 区分不可回放、仅活前导和真实冲刷槽位。开始尝试时确定死路径或活前导，分别选择、计费和耗尽。活前导与改写主指令的候选必须先重新认证，死路径快速分支显式禁止活前导。只有经认证且安装的窗口能凭自身有效新颖度生长。首次信用随接纳记录保存，再次执行同一输入的增量随反馈日志保存，重新认证后才能恢复。初始长度为 2，正反馈允许追加 1 或 2 条，上限为 6，每次都重新认证整窗。

## 验收依据与复测过程

工作目录为 `/data2/baiyifan/workplace/isla-runner/.worktree/isla-context-window-b2-20261219`。下表各命令均在该目录运行，并在同一条 shell 命令内先设置 `export CARGO_TARGET_DIR=$PWD/target-b2-clean TMPDIR=$PWD/.tmp CARGO_BUILD_JOBS=4`。独立构建缓存与日志保留在本工作树，不纳入提交。

| 简报项 | 实际命令 | 最终结果 |
| --- | --- | --- |
| 1 | `cargo fmt --all --check` | 通过 |
| 2 | `cargo test -p isla-lib --lib` | 2449 通过，0 失败，19 忽略 |
| 3 | `cargo test -p isla --lib fuzz::` | 235 通过，0 失败，6 忽略 |
| 4 | `cargo test -p isla --lib --features fuzz-ablation fuzz:: -- --test-threads=1` | 249 通过，0 失败，6 忽略 |
| 5 | `cargo check --bin isarch` | 通过 |
| 6 | `cargo check --bin isarch --features fuzz-shadow` | 通过 |
| 7 | `cargo check --bin isarch --features fuzz-prelude` | 通过 |
| 8a | `cargo build --release --bin isarch --features fuzz-shadow,fuzz-prelude` | 通过 |
| 8b | `cargo check --bin isarch --features fuzz-ablation,fuzz-drvfuzz,fuzz-divefuzz,fuzz-simfuzz,fuzz-mab` | 通过 |

补充回归如下，数量与上表有交集，不相加。

- `cargo test -p isla --lib --features fuzz-ablation -- path_cache:: cache_fuzz_restore ladder_store_cache collector_filters_only_configured_model_exceptions --test-threads=1` 通过 19 项，0 失败。
- `cargo test -p isla --lib --features fuzz-ablation,fuzz-drvfuzz,fuzz-divefuzz,fuzz-simfuzz,fuzz-mab -- 活前导 跨路径阴影使用认证 block_mutation_preserves_ctis_prelude_and_switches_hardware_only sdmodel_mutation_injects_div_and_memory_boundaries --test-threads=1` 通过 12 项，0 失败。符号路径夹具和 Rocket 回放配置验证了跨子句取样、2 → 4 → 6 条逐轮安装预检、反序列化后拒绝直接安装及重新认证。独立反馈夹具检查取消执行、首次有效接纳、重复执行新增覆盖和重复覆盖，新增信用准确归属原窗口。
- `git diff --cached --check` 通过。构建保留项目现有的未使用变量、赋值及未使用代码等警告。测试框架原有忽略项未强制开启。

先写回归后实现时，首轮编译因缺少新接口等报错。首次发布构建还暴露了编码检查点集合的类型推断问题，已显式标注集合类型。追加反例测试复现了未对齐主地址准入、同子句不可达路径的缺陷凭据被遗漏，修正后均通过。首轮消融回归中，跨路径测试预期沿用父本拓扑，与基线实现中标记 `unverified_inherited` 的行为冲突，现精确检查该标记及所有继承字节。另有两个子进程在重建同名测试程序时报告文件不存在，改为串行重跑同一配置后通过。未跳过失败用例。

## 验证范围

本批次未修改路径合并算法。工作树缺少默认的 `rv64d.ir`，未运行完整的 `make solve`、实际硬件长跑或整机覆盖率对比。窗口生长和信用结算由可重复的符号模型、平台回放配置与反馈夹具分别验证，不能据此推断实机性能或覆盖率收益。
