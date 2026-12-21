# 外部行为验收测试套件（`test/fuzz/`）

独立外部行为验收套件（`cargo test --test fuzz_behavioral`），仅通过 `isla::isarch::fuzz` 稳定公共入口（`Session::new`、`fuzz::run`、`Platform::new`、`Selection::new`、`PlatformRunner`、`TargetScope`、`KnownBugPolicy`、`ThreeWayOracle`）驱动真实生产 campaign 链路，零 Verilator 仿真器依赖，零内部状态机直改。

## 设计边界与环境依赖

- **外部契约测试（`test/fuzz/`）**：通过真实公共入口与真实持久化产物（`corpus.jsonl`、`corpus-added.jsonl`、`ledger.jsonl`、`mutations.jsonl`、`feedback-observations.jsonl`、`feedback-summary.json`、`findings-summary.json`、`schedule-scores.jsonl`、`timing.json`、`statistics.json`、`difftest/input-*/result.json`）验证端到端外部行为。昂贵的硬件仿真器由纯 Rust 确定性 `MockPlatformRunner`（实现公共 `PlatformRunner` trait）替换。
- **内部单元测试（`src/isarch/fuzz/**`）**：覆盖纯算法、打分公式、`FeedbackScheduler` / `RoundProgress` / `StopProgress` / `ReplayScheduler` 不变量、`DagCatalog` 候选排序与 `128/129` 守卫临界值、`SemanticPriorTracker` 滑窗、`DataDiversityTracker` 边界掩码、`BalancerCore` / `DynamicConcurrencyGate` 并发门控、`input_key_on_path` 输入键不变性，以及 `Journal` / `PointTable` 内部快照恢复。
- **禁止伪造反例**：不保留靠覆写/反转生产输出制造失败的 `--simulate-broken` 分支；所有负向测试均修改真实输入、文件或配置（已提交日志篡改、崩溃尾部截断、含不存在子句的目标范围、全范围外外部语料、非法热重载控制 TOML、`Selection::new(..., 0)`）。
- **不污染生产二进制**：仅注册为 Cargo 集成测试 `[[test]] name = "fuzz_behavioral"`，不作为默认 `[[bin]]` 构建。
- **构建依赖**：difftest 路径测试会通过真实 `Platform::run_case` 汇编并链接最小 `_start: nop` ELF，需要本机已安装 RISC-V 汇编与链接工具链（`riscv64-unknown-elf-as`、`riscv64-unknown-elf-ld`）。

## 目录结构（6 大外部行为领域）

```text
test/fuzz/
├── README.md
├── suite.rs
├── support/
│   ├── mod.rs
│   ├── campaign.rs       # 纯 Rust 确定性 MockPlatformRunner + 真实 fuzz::run 驱动 + RAII TempDirGuard
│   ├── fixtures.rs       # 最小真实 ResidentPath<B64>、SharedState<B64> 与可回放 RISC-V Sample 构造器
│   ├── observations.rs   # 严格区分必需/可选产物的 JSON / JSONL 结构化读取器
│   └── registry.rs       # 统一夹具发现（非空、错误透传）与结构化 ScenarioResult
└── scenarios/
    ├── scheduling/       # 真实 campaign 防饿死（窗口分离 + 两次探底 + 在途保护）与 75/25 路径跳转及引导节流
    ├── target_scope/     # 目标范围隔离 + 负向输入 + fuzz-shadow 下真实 ShadowCatalog 辅助池 ADD 合成
    ├── feedback_admission/ # 反馈模式隔离（VectorUarch / 纯 Δcycle FcovData / DataDiversity）与语料准入
    ├── recovery/         # 窄范围续跑磁盘唯一最大 sample_id + 完整日志恢复、二次回放与篡改完整性拒绝
    ├── oracle_policy/    # 真实 MismatchRules + ThreeWayOracle 端到端 Filter/Guide/Seed 与 source_priv/空后态对照
    └── lifecycle/        # 真实 campaign 停机条件（max-rounds / stall-samples / stop-on-bugs）与控制文件热重载
```

## 运行方式

```bash
# 默认 features（验证目标范围隔离，且明确校验零 Shadow 合成）
CARGO_TARGET_DIR=/tmp_ssd/baiyifan/target-refactor-fuzz-tests \
  cargo test --test fuzz_behavioral

# 全量 features 含 fuzz-shadow（额外验证真实 ShadowCatalog 辅助池合成 32-bit RTYPE ADD）
CARGO_TARGET_DIR=/tmp_ssd/baiyifan/target-refactor-fuzz-tests \
  cargo test --test fuzz_behavioral \
  --features fuzz-ablation,fuzz-drvfuzz,fuzz-divefuzz,fuzz-mab,fuzz-simfuzz,fuzz-shadow
```
