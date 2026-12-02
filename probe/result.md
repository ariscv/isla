# 步骤 0 实测

结论：低地址 ELF 数据段可用，但真实样本的高地址会令带 NEMU 的 emu 在初始化阶段超时；L1 因此统一采用任务书预留的“数据表加循环”初始化内存。

版本：XiangShan `a13efc8775abb093e23727772a562f0605380685`。emu、NEMU 动态库的完整路径及每次命令见 `runs.json`；探针源码及链接脚本在 `data/`、`stores/`。

复现（在当前工作树执行）：

```sh
PYTHONDONTWRITEBYTECODE=1 python3 probe/run.py
```

构建使用 `riscv64-unknown-elf-gcc -nostdlib -nostartfiles -static -fno-pic -march=rv64gc -mabi=lp64d -Wl,-T,probe.ld -o program.elf program.S`。执行使用 `emu -i program.elf --diff riscv64-nemu-interpreter-so -C 100000`，并发 1。数据为 `0x123456789abcdef0`、`0xfedcba9876543210`；代码逐项读取比较，失配及异常均走 BAD。出口使用 `.4byte 0x0005006b`。

| 版本 | GOOD/运行数 | 退休指令数中位数 | 周期数中位数 | 墙钟秒（三次） | 墙钟秒中位数 |
| --- | --- | --- | --- | --- | --- |
| ELF 数据段 | 3/3 | 36 | 2253 | 2.469660, 3.272226, 2.420094 | 2.469660 |
| 逐字 li/sd | 3/3 | 63 | 2287 | 2.469721, 2.269921, 2.268233 | 2.269921 |

逐字初始化多退休 27 条指令，占该对照程序退休指令的 42.9%；多 34 周期。这个两字探针的共享主机墙钟波动较大，不能据此声称数据段加速。该轮失败：无。该轮只验证了两个低地址。

日志原文（`data/run-0.log`）：

```text
ELF file detected and loading image from extracted elf file
HIT GOOD TRAP at pc = 0x8000008c
Core-0 instrCnt = 36, cycleCnt = 2,253, IPC = 0.015979
```

上述低地址探针在改 Rust 前完成，最初据此选择了 ELF 数据段。L1 附加的真实高地址样本暴露出限制，补测后修订了初始化方式；保留此前数据，避免把局部成功误写成整个地址域均可用。

补测命令：

```sh
PYTHONDONTWRITEBYTECODE=1 python3 probe/high.py
```

补测把第二个地址改为真实样本里的 `0x501e4000000`，每种版本各一次，并发 1，带同一个 NEMU 动态库，墙钟超时 30 秒。

| 版本 | 结果 | 退休指令数 | 周期数 | 墙钟秒 |
| --- | --- | --- | --- | --- |
| 高地址 ELF 数据段 | 超时，无 GOOD/BAD | 未获得 | 未获得 | 31.512（含结束进程） |
| 高地址逐字 li/sd | GOOD | 62 | 2288 | 2.486 |

高地址数据段日志原文（`high/data/run.log`）：

```text
ELF file detected and loading image from extracted elf file
Loading 156 bytes at address 0x80000000 at offset 0x0
Loading 8 bytes at address 0x80200000 at offset 0x200000
Loading 8 bytes at address 0x501e4000000 at offset 0x50164000000
```

随后没有首条指令退休或出口记录，30 秒到时结束进程。真实样本 `sv39-load-0` 的数据段候选同样在 120 秒预算下超时（含结束进程共 125.734 秒），旧 ELF 为 agree/2.728 秒，见 `compare-data.json`。不能把此现象写成“ELF 没有装入数据”或“BAD”；可确认的是带 diff 的初始化未在预算内完成。

源码解释：XiangShan 的 `difftest/src/test/csrc/common/elfloader.cpp::readFromElf` 按最后一个段的结束地址计算映像长度；`ram.h::MmapMemory::clone` 把该长度交给克隆函数；`difftest/goldenmem.cpp::init_goldenmem` 调用 `nonzero_large_memcpy` 扫描这段区间。高地址把少量有效数据扩展为约 5 TiB 的扫描区间，这是最可能的耗时原因；本次没有用调试器证明准确停点，也没有修改 emu。

因此，低地址装载能力不足以支持本任务真实样本的稀疏高地址范围。最终只保留“数据表加循环”这一种内存初始化实现；寄存器也从代码窗口内的数据表装入。没有按地址切换实现，没有运行时兜底。未测：全部 DRAM 地址、未带 diff 的高地址数据段、精确的初始化热点剖析。

所有日志和数据均保存在当前工作树。
