# F3b 评审阻塞修复报告（fix-f3b-146）

## 完成内容

- 消费端重编样本编号时，同步回填 `sample`、`record`、`judged` 和 `certificate` 的顶层及嵌套 `sample.sample_id`。
- `prepared` 通道断连后，发送函数置全局停止标志并返回失败；生产者随即退出外层生产循环。
- 生产者使用 RAII 停止守卫。线程发生 panic 时，守卫先以 `SeqCst` 广播停止，再由原有 `join().unwrap()` 保留并向上传播 panic。正常退出会显式解除守卫。

选择 RAII 守卫而非 `catch_unwind`：守卫在栈展开期间执行，能在 panic 传播到线程 join 前确保其他生产者收到停止信号，且不改变既有 panic 传播行为。

## 新增回归测试

- 乱序完成后的固定编号回填，断言重新分配为 `0` 时六个顶层/嵌套位置均为 `0`。
- 接收端断连时，断言发送路径返回失败并广播 `prepared-disconnected`。
- 生产者 panic 时，断言 join 前已广播 `producer-panic`，避免其他生产者无限运行。

## 验收

- `cargo fmt --all --check`：通过。
- `cargo test --locked --offline --jobs 4 --lib isarch::fuzz:: -- --test-threads=8`：通过，69 passed、0 failed、1 ignored；耗时 110.09 秒。忽略项需要本机 `output/testcase-review-port/live-config.json`，为既有环境依赖。

测试过程中仅出现仓库既有未使用变量告警，未由本次修改引入。
