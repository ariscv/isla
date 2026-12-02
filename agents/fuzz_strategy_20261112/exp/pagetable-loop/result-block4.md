# 块 4 固定闭环见证

每个有效 mutant 现在会在 `lineage.jsonl` 留下父输入、认证、硬件观察和入 corpus 的记录。`ablation-case lineage <run-dir>` 可以验证新增 corpus entry 是否实际被再次选作父。17 项消融单测通过，旧 STORE/T 归档还原了 **3474 → 3565**。

## 实现

- `mutant_sample_id`、`parent_entry`、`parent_sample_id` 和 `parent_generation` 标记父子关系。entry 下标从 0 开始。初始 entry 的代数是 0，新增 entry 的代数是其父代数加 1。反序列化缺少 `generation` 的 entry 时使用 0。
- `operator`、`target_identity` 和 `actual_identity` 记录请求的形态及目标类与实际类。`certified` 记录守卫唯一、后态唯一和 L1 通过。`observation` 记录主硬件观测的 `agree`、`bucket` 和已有的分歧签名。
- `feedback` 保存消融臂、是否有新信号及信号种类。`admitted`、`admitted_reason` 和 `new_entry_index` 对应实际加入动作。接纳原因沿用现有判定顺序，B1 先看新模型覆盖，B2/T 先看新 PERF 签名，其次登记新分歧。B0 的接纳数与 corpus 增量均为 0。
- 超时及不完整的主观察写入 `infrastructure_failure` 行，在有效预算和反馈之前结束处理。这里复用了初始观察已有的三方完整性检查。原门槛可能接纳缺少三方结果的记录。失败分类沿用硬件观察已提供的分类，补充 `incomplete_observation` 标识。
- 汇总命令只读运行目录并向标准输出写 JSON。代数采用 mutant 的代数，即 `parent_generation + 1`。`longest_ancestor_chain` 按 mutant、父、直至初始 corpus entry 的方向列出样本 ID。`witness` 取第一条复用链，包含已接纳父、已认证并观察的子和祖先链。没有完整链时，`witness_found=false`，`witness_reason` 区分没有有效 mutant、没有新增 entry、有新增但还没有有效子代。命令核对 entry 下标、父样本 ID、代数和运行计数。
- 缺少 `lineage.jsonl` 的旧归档从 `certified.jsonl` 回填，输出标记 `backfilled=true`。接纳和再次选父的证据来自 `new_feedback`、`corpus_entries`、`parent_entry` 和 `parent_sample_id`。只有旧记录能确定信号种类时才填入接纳原因。回填在内存中完成。

工作树为 `.worktree/fuzz-feat-witness-20261119`，分支为 `fuzz/feat/loop-witness-20261119`，基线为 `1509b7a5`。初始观察缓存的旧单测在自己的文件里直接构造 `Entry`，因此在 `ablation/baseline.rs` 的测试夹具补了一处 `generation: 0`。报告随该工作树交付，Git 改动保留为未提交。

## 验证

Rust 1.93.1，官方 Z3 5.4.0（`d6c9b4fbb`），独立构建目录 `../target-fuzz-witness-20261119`。在指定 Isla 工作树运行以下命令。

```bash
z3_lib_dir="$HOME/.local/opt/z3-official-d6c9b4fbb/lib"
cargo test --release --lib fuzz::ablation --target-dir ../target-fuzz-witness-20261119 \
  --config "build.rustflags=['-L','native=$z3_lib_dir','-C','link-arg=-Wl,-rpath,$z3_lib_dir']" -j 12
cargo build --release --bin ablation-case --bin isarch --target-dir ../target-fuzz-witness-20261119 \
  --config "build.rustflags=['-L','native=$z3_lib_dir','-C','link-arg=-Wl,-rpath,$z3_lib_dir']" -j 12
cargo fmt --check
git diff --check
```

- 消融单测 **17 项通过**，两份 release 二进制构建通过。格式和差异检查通过。编译器仍报告已有警告。
- 同路径的 `00` 和 `01` 构成邻类。B 形态选中 `01`，模拟认证结果在日志中记录为 `operator=B` 且 `actual_identity==target_identity`。随后现有选择函数选中该新增 entry，得到代数分别为 1、2 的两条 mutant 记录。测试核对了接纳与新增下标的一一对应、B0 零增量，以及超时和缺观察只增基础设施失败计数。
- 用实际构建的 `ablation-case lineage` 读取有链和无链的两份 fixture。前者返回 `witness_found=true`，后者返回 `false`、`no_admitted_entries` 且 B0 接纳数为 0。两次命令均未在 fixture 目录生成文件。

## STORE/T 旧归档回填

读取 runner 根目录下的 `agents/fuzz_strategy_20261112/exp/fuzz-loop/raw/scheduler/fetched/` 中 `fuzz-loop-store-314159-t-600s-20261119-024339-333719` 的 `T-seed-314159` 运行目录。

```bash
archive_root=../../agents/fuzz_strategy_20261112/exp/fuzz-loop/raw/scheduler/fetched
certified_log=$(rg --files --hidden -g certified.jsonl "$archive_root" | rg '/T-seed-314159/certified[.]jsonl$')
../target-fuzz-witness-20261119/release/ablation-case lineage "$(dirname "$certified_log")"
```

- `witness_found=true`、`source=certified.jsonl`、`backfilled=true`。按生成顺序，初始样本 **90 → 3474 → 3565**。按祖先方向，`longest_ancestor_chain=[3565,3474,90]`。
- 第 2 例 **3474** 的 `new_feedback=true`，corpus 从 64 增至 65，新增 entry 下标为 64。该 T 臂的主观察一致，因此可回填接纳原因为 `new_perf_signature`。
- 第 93 例 **3565** 引用 `parent_entry=64`、`parent_sample_id=3474`。其守卫和后态均唯一，主硬件观察为 `agree=true`。归档中的有效行是在通过 L1 后写入，回填据此填写 `l1=true`。
- 全归档有 126 个第一代、10 个第二代 mutant，11 个入 corpus，10 个使用了本轮新增父 entry。旧摘要记录了 24 次基础设施失败。

## 未验证项

B 使用人工 Sample、真实的邻类关系和模拟认证结果，覆盖选邻类及记录构造层。完整 B 求解、硬件重放和新 campaign 生成的真实闭环仍未验证。本机只执行了构建、单测和只读日志校验。
