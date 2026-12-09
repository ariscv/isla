# L2、L3 历史金标准

本目录冻结任务书指定备份中 step7、step8 的真实差分结果，不用当前分类代码重新生成期望值。`freeze.py` 只读原件并按访问类型、分页模式、特权级、失败原因与结果分层抽样，不参与生产执行。

- `inventory.json`：固定目录清点 6056 份；agree 4569、R-XS-001 分歧 1476、timeout 3、cancelled 8。仅表示这几个目录，不声称遍历整个备份。
- `manifest.json`：256 份原件的备份内路径及原始分类；198 份 agree、55 份 R-XS-001、3 份 timeout。
- `000.json` 等：原始认证样本、平台、ELF 符号、页表解码证据、完整 NEMU 追踪及旧 result.json。测试会由 Rust L1 重新恢复 PTE 地址，不把旧 decoded 作为新判定的输入。
- `000.log.gz` 等：未经筛选的完整旧日志，只压缩保存。测试依赖 gzip 解压，不调用 Python。
- `failures.json`：8 份取消结果，其 cause 未观察，保持 null。
- `observer.c` 保留旧版 `ecfg4b/nemu_native_observer.c`，用于重现批内漏采样。当前观察器逐步检查批内起点，也支持通过环境变量指定超时和最大步数。 [当前观察器](../../src/isarch/fuzz/platform/runners/nemu_observer.c)

测试逐字段比较日志分类和三方输出，包括 bucket、agree、三方 cause、isla_consistent_side、mismatch.filtered、known_rule 和完整 group_key。反例测试另覆盖 limit、ABORT、框架失败、错误 GOOD、重复出口、哈希不符、所有三方一致方向，以及结构错误不能套用窄规则。

原件哈希只用于运行文件的来源和一致性记录，不代替样本的模型认证。本批输入按任务书作为历史回归金标准，实机对照也使用这批输入，没有重新做符号求解或重新认证 corpus。
