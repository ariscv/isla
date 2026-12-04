# F15 评审问题修复报告

## 完成内容

1. 覆盖反馈仅将 `mismatch_category == "unknown"` 的未过滤分歧写入 `unknown_signatures`。`guide` 和 `seed` 下的已知硬件缺陷仍参与覆盖观察，但不再阻止同签名真实未知分歧入池。
2. `--fuzz-feedback none` 在同一实际类内按最小 `selections` 选择父本；相同次数按语料顺序稳定打破平局，保留既有类间轮转。
3. `rule_counts` 现在对所有带 `rule_id` 的分歧累加，独立于 `filtered`，故 `R-XS-001` 在 `filter`、`guide`、`seed` 均会计数。
4. Python 备份后端在读取旧格式结果时补齐分类：`R-XS-001`（以及旧内部规则名）归为 `known_bug` 并补 `filter` 策略；`R-DIFF-001`（以及旧内部规则名）归为 `allowed_mismatch`。显式 Python 后端会拒绝外部差分表及 `guide`/`seed` 策略。

## 自主选择

- 类内父本采用最少选择次数而非单纯游标。该选择能让新 seed 立即获得优先机会，同时对已有语料保持负载均衡和可复现的顺序。
- 旧 Python 已知规则补为 `filter`，因为旧后端不表达 `guide`/`seed` 策略；新策略在参数解析期显式拒绝，避免伪造后端不支持的语义。
- 无 `mismatch` 的 Python 一致结果原样保留；这不是旧格式分歧，且不应要求分类字段。

## 测试

- `cargo fmt --all --check`
- `cargo test --locked --offline --jobs 4 --lib isarch::fuzz:: -- --test-threads=8`
  - 结果：79 passed，0 failed，1 ignored（既有的现场 scheduler 配置测试），耗时 116.43 秒。
