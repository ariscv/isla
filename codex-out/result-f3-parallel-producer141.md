# F3b：并行生产者改造报告

## 结论

已将 campaign 的生产闭环改为 `threads.max(1)` 条并行生产者：每条线程独占 `Context`、按路径签名惰性缓存 `SolverMutator`，并常驻快档/认证 `Solver`。调度锁只覆盖领取槽位与更新调度状态；变异、快档判定、覆盖特征提取和认证均在锁外执行。生产完成顺序不重排，主消费端统一分配连续的 `sample_id`，再提交硬件执行器。

有界 `prepared` 通道容量为 `max(difftest_workers * 2, producer_threads)`；预算耗尽不会取消已在途生产，连续 256 次候选耗尽则停止生产。已删除不再使用的 `GenerationPool` 线程池实现。

## 测试与构建

- `cargo fmt --all --check`：通过。
- `cargo test --locked --offline --jobs 4 --lib isarch::fuzz::campaign::tests -- --test-threads=1`：4 通过、0 失败。
  - 新增多生产者预算测试，使用 4 条生产者线程，验证输出样本编号严格为 `0..budget`。
  - 覆盖取消时硬件派发清理、候选耗尽和原有流式回填。
- 已启动完整命令 `cargo test --locked --offline --jobs 4 --lib isarch::fuzz:: -- --test-threads=8`；受本执行环境每个前台命令约 30 秒的硬终止限制，输出在多数用例通过后被中断，未取得最终退出码。
- `cargo build --release --locked --offline --bin isarch --jobs 16`：通过。

仓库既有无关告警仍存在，包括 `isla-lib` 的未使用参数和 `exec.rs` 的未使用赋值。

## 实机吞吐验证

按简报构造了 16 路、300 秒的完整命令，目标为 `codex-out/runs/f3b-load-w16-300/run`，并只读复用指定 BASE 的 LOAD 缓存、corpus 和资产。该环境会在命令返回后终止后台子进程；前台又限制为约 30 秒，因此 `timeout 420s` 实机任务尚未能存活到可采样阶段，目录中没有有效运行产物，不能虚构吞吐数字。

待可持续运行的终端中执行：

```sh
ROOT=/data2/baiyifan/workplace/isla-runner/.worktree/isla-f3-parallel-producer141-20261205
BASE=/data2/baiyifan/workplace/isla-runner/.worktree/isla-fuzz-loop-async128-20261204/codex-out
OUT=$ROOT/codex-out/runs/f3b-load-w16-300/run
/usr/bin/timeout --signal=TERM --kill-after=30s 420s "$ROOT/target/release/isarch" \
  -A "$BASE/assets/rv64d.ir" -C "$BASE/configs/load-pmp-e2-restricted.toml" -T 32 \
  --prestate x1=0x0000000020000000 --prestate satp=0x8000000000080200 \
  --path-cache-read "$BASE/runs/load-cache-e2-120/cache" --path-cache-encoding bin \
  --fuzz-corpus "$BASE/runs/load-initial-corpus-e2/run/initial-corpus.jsonl" \
  --program-timeout 300s --fuzz-mode campaign --fuzz-scenario f1-baseline130-load-e2 \
  --fuzz-control-percent 0 --fuzz-feedback coverage --executor difftest --difftest-workers 16 \
  --difftest-profile "$BASE/assets/profile.json" --difftest-lock "$BASE/assets/profile.lock.json" \
  --difftest-files "$BASE/assets/files-local.json" --difftest-observer "$BASE/assets/nemu_native_observer.so" \
  --fuzz-output "$OUT" fuzz --clause LOAD --instruction-bits 0x0000b103
```

完成后以 `timing.json` 的 campaign/hardware 时间和 `findings-summary.json` 的 `executed` 计算例/小时，并检查无残留 `isarch` 或 `emu`。
