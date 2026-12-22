# 竞争认证未决原因诊断

**原运行的 110 次未决均为 `IncompleteCoverage`。** 两份路径缓存由旧配置生成，加载时发现 `nompv` 的配置哈希不同，因而不能证明当前配置下的路径覆盖完整。分类器在扫描竞争路径之前就返回了。调高求解超时无法消除这项检查。若要保留 `nompv`，应使用同一份 `nompv` 配置在新目录重新生成 zLOAD、zSTORE 两份缓存。

## 证据

- 核对了 `/tmp_ssd/baiyifan/fuzz-kmhv2-pmp2-loadstore-1h-322d091d-nompv/run/` 下的 `campaign-stop.json`、`provenance.json` 和 `path-index.json`。204 次懒生成扣除 8 次不可满足、86 次延期和 0 次重复，正好有 110 次进入认证。没有变异或阴影链尝试，`certify.count = deferred_smt = 110`，平均 5.123 毫秒。旧日志未逐条保存原因，结论来自原版控制流、输入核对和短复现。
- 两份缓存的路径签名与运行索引逐项一致。zLOAD 有 77 条，zSTORE 有 46 条，清单均为完整、未过滤、位置独立。重算文件 SHA-256 后，IR 均为 `a90b19ce…`，缓存配置为 `f4b7e404…`，运行配置为 `73d5c885…`。两份 TOML 只有 `platform.harness.mstatus_clear_mask` 一行不同，从 `0x0000040001000000` 变为 `0x000004c001000000`，增加了第 38、39 位。
- 在 `322d091d`，`path_cache.rs::source_matches` 比较规范化后的输入哈希。二进制哈希差异会触发来源警告，但不参与这项判定。加载器将两份子句目录的 `coverage.source_matches` 都置为假。单路径仍可生成见证，竞争认证使用加载器保留的目录，`ClauseCoverage::permits` 必然失败。`classify_step` 在 `complete_at` 检查处直接返回 `Unknown(IncompleteCoverage)`，到不了状态冲突检查或逐路径求解。输入校验和安装入口准备仍会耗时。
- `531db9db..322d091d` 没有改动 `src/isarch/`。掩码在回放约束和入口校验中均要求对应位为零。没有发现需要修改掩码语义、放宽来源校验或修改求解器的证据。

## 短复现

使用原 IR、两份原缓存、Bitwuzla 和原场景名。用模型执行器隔离硬件开销，保留全部 123 条竞争路径，只限制懒生成种子数。原二进制 SHA-256 与运行记录一致。单种子配对仅改变配置和输出目录。

| 二进制 | 配置 | 种子数 | 认证均耗时 | 认证通过 | 延期 |
|---|---|---:|---:|---:|---:|
| `322d091d` | 生成缓存时的配置 | 1 | 38.173 秒 | 1 | 0 |
| `322d091d` | `nompv` | 1 | 3.383 毫秒 | 0 | 1 |
| `322d091d` | `nompv` | 2 | 4.183 毫秒 | 0 | 2 |
| 本次改动，模型执行 | `nompv` | 2 | 4.603 毫秒 | 0 | 2 |
| 本次改动，差分执行 | `nompv` | 2 | 4.544 毫秒 | 0 | 2 |

改后还使用原平台目录和反馈配置做了差分执行复现，保留了原运行的 528 个 RAM 事件约束。两个改后短跑都在 `campaign-stop.json` 和 `timing.json` 的活动汇总中得到 `"deferred_smt_reasons": {"IncompleteCoverage": 2}`，硬件执行次数为 0。短跑采用 2 个生产者、`--fuzz-class-limit 2`，未重跑原长任务。

## 改动与统计口径

在 `37454ad6` 基线上，生产者用 `BTreeMap<UnknownReason, usize>` 记录已计入 `deferred_smt` 的竞争认证未决原因，停机时逐项相加。JSON 的 `deferred_smt_reasons` 直接使用枚举名称，没有命中时输出 `{}`，空路径停机也保持一致。未增加开关、求解调用或共享锁。

保留原总数的统计口径。路径跳转和变异返回的 `Attempt::Deferred` 没有携带具体原因，只计入总数，因此混合工作负载的分桶之和可能小于总数。懒生成阶段的延期和阴影链未决仍分别由 `lazy_prestate.deferred` 和 `shadow_unknown` 记录。

## 验证

- 先加测试，确认原实现缺少原因对象和空路径停机计数。改后固定验证两条来源失配的见证累计到同一桶，来源匹配时双路径歧义拒绝不计入该桶，空路径输出零和空对象。
- `cargo test --offline -j 10 --lib --features fuzz-full -- isarch::fuzz::campaign:: isarch::fuzz::classifier:: 活前导缓存要求完整来源和全部子句路径 --test-threads=6` 通过 101 项。默认特性下另跑 5 项相关测试，全部通过。启用 Bitwuzla 的 `fuzz-full` 发布构建通过。
- 已运行 `cargo fmt` 并撤回无关排版。对 3 个改动的 Rust 文件逐一通过标准输入运行 `rustfmt --edition 2021 --check`，全部通过。`git diff --check` 通过。直接递归检查 `campaign.rs` 会报告未改动的 `campaign/output/journal/tests.rs:81` 既有格式差异，本次保留原样。
