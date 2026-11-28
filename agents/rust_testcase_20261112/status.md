# Rust testcase 迁移状态

2026-11-12：L1、L2、L3 实现与限定验收完成。按用户追加要求，远端已从自写 SSH 改为仓库已有 scheduler；remote.sh、远端槽位、旧选项与对应测试均删除。未执行 Git 写操作，保留全部 L1 未提交改动。

现行验证：Rust 库 256 通过，历史 264/264 一致；本机/4090 各十个真实样本分类一致，覆盖四场景并含原漏采样案例。scheduler 扩展后 153 项通过，随后并行会话变更后的共享版本 185 项通过。取回完整日志和追踪，全部节点产物保留，10 个 run 都确认退出且预约归零。

详见 [现行报告](report-codex-l2l3.md)、[阶段进展](l2l3-progress.md)、[使用说明](../../specs/isarch-cli.md#fuzz)。[L1 报告](report-codex-1.md) 保留原结论；[改接前报告](report-codex-l2l3-before-scheduler.md) 只作历史证据，不代表现行远端实现。

本任务未改 T1 配置和运行目录。共享 nodes.conf 随并行会话迁入动态 CPU/预留策略，未回滚；本轮实机采用变更前配置，不冒充动态满载验收。未再验证 preston，也未重跑此前因模型译码 Poison 失败的 MRET；完整 make solve 未测。
