# XiangShan `difftest` `EMU_FORK_SERVER` 补丁使用说明

本补丁（`xiangshan-difftest-emu-fork-server.patch`）仅修改 `difftest/src/test/csrc/emu/emu.cpp`，**不改任何 XiangShan RTL，不改 Verilator 源码，不需要重跑 Verilator**。

开启环境变量 `EMU_FORK_SERVER=1` 后，`emu` 在完成硬件冷复位（默认等到 `instrCnt >= 1`，或通过 `EMU_FORK_CYCLE=<N>` 指定周期）后驻留等待从 `stdin` 读取请求行；每收到一条请求，通过 `fork()` CoW 拉起子进程：
1. 若为 5 字段请求 `<image_path>|<workdir>|<payload_pc>|<exit_low>|<exit_high>\n`，子进程先 `chdir(workdir)`、将 `stdout/stderr` 重定向到 `difftest.log`，并设置 `PAYLOAD_PC` / `EXIT_LOW` / `EXIT_HIGH`（独立验证也兼容单字段 `<image_path>\n`）；
2. 调用现有 `dut_ptr->atClone()` 重建 Verilator 线程池；
3. 调用现有 `load_ram_image()` 将该用例 ELF/bin 覆写进子进程私有内存页；
4. 若启用 `difftest`，同步 `NEMU` 参考内存（`mem_init(..., DUT_TO_REF)`）；
5. 跑完该用例后退出并由父进程 `waitpid` 回收，并在父进程 `stdout` 输出 `FORK_CHILD_EXIT pid=<p> status=<s>`。

未设置 `EMU_FORK_SERVER=1` 时，`emu` 默认行为**完全不变**。

## 应用与编译（复用已有 `VSimTop__ALL.a`，约 20 秒）

```bash
# 1. 在目标 XiangShan checkout 的 difftest 子模块中打补丁
git -C <xiangshan>/difftest apply \
  <isla>/configs/patches/xiangshan-difftest-emu-fork-server.patch

# 2. 只重编 emu-fork.o 并链接为独立的 emu-fork（不覆盖原 emu）
cd <xiangshan>/build/verilator-compile
make -f VSimTop.mk -n emu.o   # 取得当前编译参数后，将 -o emu.o 改为 -o emu-fork.o 并执行
# 将链接命令中的 emu.o 替换为 emu-fork.o，-o emu 替换为 -o emu-fork 并执行
```

## 运行与自检

```bash
EMU_FORK_SERVER=1 EMU_FORK_CYCLE=2000 \
  <xiangshan>/build/verilator-compile/emu-fork --no-diff -i <dummy.elf> -C 20000 <<'EOF'
/abs/path/to/case1.elf
/abs/path/to/case2.elf
QUIT
EOF
```

- 看到 `FORK_READY` 表示父进程已完成冷复位并就绪；
- 每个子进程输出 `FORK_CHILD_START` 与 `FORK_CHILD_EXIT pid=... status=0`。

## 实测结果（`xiangshan-v2` `MinimalConfig`, `input-000000/program.elf`）

| 模式 | `instrCnt` | `cycleCnt` | `IPC` | 单用例墙钟 |
| --- | ---: | ---: | ---: | ---: |
| 冷启动 `emu` | `435` | `3,381` | `0.128660` | `3,015ms` |
| `emu-fork`（冷启一次 `1.76s`） | `435` | `3,381` | `0.128660` | **`1,162–1,210ms`（`2.55×`）** |

## 在 `isarch` 中启用（推荐模式）

`isarch` 的 `xiangshan` runner 默认关闭驻留模式（保证未打补丁的原版 `emu` 行为不变）。将 `[platform.dut].executable` 指向编译好的 `emu-fork` 后，通过以下任一方式开启推荐的 `EMU_FORK_SERVER` 常驻进程池模式（每个并发 worker 槽位按需懒加载 1 个常驻进程，并在 runner 析构时统一回收）：

- 在平台配置（如 `configs/riscv64_xiangshan.toml`）的 `[platform.runner_config]` 中设置 `fork_server = true`；
- 或在运行环境中设置 `ISLA_EMU_FORK_SERVER=1`。

> 接入 `isarch` 时推荐开启 `EMU_FORK_SERVER` 驻留模式（`fork_server = true` / `ISLA_EMU_FORK_SERVER=1`，与 VexiiRiscv 上游自带的常驻 `TestBenchServer` 思路一致），以消除每用例重复冷复位开销。
