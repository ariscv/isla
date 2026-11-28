# 步骤 0 与 L1 实施报告

结论：L1 已实现并通过限定验收；最终采用“数据表加循环”初始化内存，避开高地址 ELF 数据段导致的 emu 初始化超时。完整 `make solve` 未测，MRET 冒烟因当前工作树缺少 IR 而未进入求解。

## 步骤 0 的实测结论与数据

XiangShan 源码为 `a13efc8775abb093e23727772a562f0605380685`，emu 自报 `a13efc8775, dirty: 0`；GCC 为 14.2.0。使用该构建配套的 NEMU diff 动态库，所有 emu 运行均串行。工具完整路径、命令和原始日志见 [探针记录](../../probe/result.md)、`probe/runs.json`、`probe/high/runs.json`。

| 探针 | ELF 数据段 | 逐字 li/sd 对照 |
| --- | --- | --- |
| `0x80200000`、`0x80300008`，各 3 次 | 3/3 GOOD；36 条指令；墙钟中位 2.470 秒 | 3/3 GOOD；63 条指令；墙钟中位 2.270 秒 |
| 第二个地址改为 `0x501e4000000`，各补 1 次 | 30 秒预算超时，无出口；含回收 31.512 秒 | GOOD；62 条指令；2.486 秒 |

低地址探针先于 Rust 修改完成，最初支持采用数据段。L1 的额外高地址实机对照暴露出限制：旧 ELF agree/2.728 秒，数据段候选超时/125.734 秒。随后用独立高地址探针复现并修订选择；失败候选证据保存在 `probe/compare-data.json` 和 `probe/compare-data.log`。

高地址日志明确打印了各段的装载地址，随后未出现首条指令或出口记录。因此结论是“带 diff 的初始化未在预算内完成”，不能写成“数据段没装入”或“BAD”。源码显示 `readFromElf` 用最后一段结束地址计算映像长度，`init_goldenmem` 经 `MmapMemory::clone` 调用 `nonzero_large_memcpy` 扫描该长度；这能解释稀疏高地址为何扩大初始化开销，但本轮没有用调试器确认准确停点。

## L1 实现内容

公开入口位于 `isarch::fuzz::testcase`：`generate(&Sample, &Platform, EntryMode)` 生成汇编与链接脚本，`build_case` 或 `build` 输出 `program.S`、`xiangshan.ld`、`program.elf`，同时保存构建日志、符号表、反汇编和构建命令。编译使用 `std::process::Command`；`TestcaseOptions` 复用现有选项解析写法，默认编译器 `riscv64-unknown-elf-gcc`、入口 `mprv`，允许调用方覆盖编译器路径和选择 `s`。配套 nm/objdump 沿用旧实现按 GCC 前缀推导的约定。

固定启动、内存初始化循环、trap handler 框架和出口桩放在 `include_str!` 骨架中；寄存器值、被测指令编码、结果与内存检查由 Rust 输出。内存统一使用代码窗口内的地址/值表和单个写入循环，不按地址切换实现，不做运行时兜底。寄存器也从数据表装入，并在所有读取完成后才设置样本入口状态，避免 MPRV 令表读取经过样本页表；交换 `mscratch` 保护 t0 的初值。

默认 MPRV 模式支持 U/S 前态；真 S 态入口要求 Supervisor，支持 Sv39/Sv48 的代码取指映射，并在映射与样本或诱饵重叠时拒绝构建。保留 ld 结果在检查临时寄存器覆盖前的捕获，覆盖 rd=x31 等冲突情况。最终期望 cause/tval/rd 和内存值直接来自 `Sample`，没有迁移 L3 裁决规则。

PTE 地址调查：`Sample` 只有带类型的寄存器、逐字节前后内存和结果，没有 PTE 地址、访问角色或访存事件。`SamplePath` 的运行时信息也没有随 `Sample` 导出。现有 `target.rs::RiscvPte` 可复用 PPN/标志解释，但没有从 `Sample` 恢复实际页表地址的接口。因此新增最小遍历：从 SATP、有效地址和样本实际已知的内存字恢复读到的 PTE，遇到无效项、叶项或已证明的 hole 终止，不迁移整个 Python 解码器；每个实际 PTE 的下一槽按页内回绕规则放诱饵，避免覆盖原始内存。

## 测试清单与结果

在当前工作树执行；构建和测试均使用 `CARGO_TARGET_DIR="$PWD/target"`、Cargo `-j 16`。动态库参数为：

```sh
export CARGO_TARGET_DIR="$PWD/target"
export RUSTFLAGS="-L native=$HOME/.local/opt/z3-official-1fd1d3613/lib -C link-arg=-Wl,-rpath,$HOME/.local/opt/z3-official-1fd1d3613/lib"
cargo test --lib -j 16 fuzz::testcase
cargo test --lib -j 16 isarch::fuzz::
PYTHONDONTWRITEBYTECODE=1 python3 probe/compare.py
cargo fmt --check
git diff --check
```

- TDD：先冻结金标准并写测试，首次缺实现而失败；数据表循环与历史汇编字符串解析均有单独失败记录，再实现并通过。记录在 `probe/tdd-red.log`、`probe/table-red.log`、`probe/text-red.log`。
- 真实金标准：20/20，LOAD/STORE 各半，Sv39/Sv48 各半，正常 8、页异常 12。比较寄存器初值及实际装载表、指令编码、cause/tval/rd、全部内存检查字、实际 PTE 地址；检查/出口骨架与旧汇编一致。
- ELF：20/20 编译与出口检查通过；另有 7 份 Supervisor 样本的真 S 态 ELF 编译通过。两个反例“跳过内存检查直达 GOOD”“失败桩设置成功状态”均被拒绝。
- 新增单元测试：12/12 通过，含立即数边界、临时寄存器作为 rd、未知 STORE 初值填充、取指映射冲突、编译器选项覆盖和历史汇编格式。详见 `probe/final-tests.log`。
- fuzz 相关回归：34/34 通过，详见 `probe/fuzz-regression.log`。
- 最终实机：8/8 组新旧 ELF 分类一致，16 次运行全部 agree；其中 6 组 MPRV 含正常、页异常和高地址，另有 Sv39/Sv48 各 1 组真 S 态。逐例命令、耗时和分类见 `probe/compare.json`；完整 emu 日志在 `output/testcase-l1/`。
- `cargo fmt --check`、`git diff --check` 通过。新增文件没有未使用变量告警；构建仍有仓库原有告警，本轮未改动无关文件消除它们。

冒烟实际命令：

```sh
CARGO_BUILD_JOBS=16 CARGO_TARGET_DIR="$PWD/target" make solve-MRET THREADS=8 OUTER_TIMEOUT=60s SOLVE_TIMEOUT=55s Z3_TIMEOUT_IMPL=direct
```

release 构建成功；运行退出 1，日志原文为 `-A/--architecture file './rv64d.ir' does not exist`。见 `probe/make-solve-MRET.log`、`output/log/MRET.log` 和 `output/process/`。没有删除已有验收输出，也没有为冒烟复制大体积 IR。

## 未完成、未测与风险

L1 按任务书的限定验收完成；`make solve` 全量未测，MRET 因缺 IR 不能算通过。未重做这批历史样本的模型认证；它们作为指定备份的金标准输入使用，生成入口假定调用方已认证样本。

生产 fuzz 执行器目前仍走旧 worker。L2 的 emu 调度、日志分类接入，以及 L3 的三方判定和已知问题规则均未实施。`TestcaseOptions` 是 L1 调用接口，尚未把新选项接到主命令行或现有执行器，避免出现选项被接受却不影响旧 worker 的情况。

没有验证所有 DRAM 地址、全部页表形状和所有寄存器组合的实机行为。真 S 态遇到与样本冲突的取指映射会明确报错；没有改写样本来强行构建。高地址数据段的扫描热点只有源码依据和超时证据，没有精确剖析。

## 改动文件

- `src/isarch/fuzz/mod.rs`：注册公开模块与选项。
- `src/isarch/fuzz/options.rs`：L1 编译器和入口选项。
- `src/isarch/fuzz/testcase.rs`：汇编、链接脚本生成与编译。
- `src/isarch/fuzz/testcase/sample.rs`：平台绑定、最小 PTE 遍历、诱饵和期望数据。
- `src/isarch/fuzz/testcase/layout.rs`：出口布局检查。
- `src/isarch/fuzz/testcase/program.S`：固定汇编骨架。
- `src/isarch/fuzz/testcase/tests.rs`：12 项测试。
- `tests/testcase_fixtures/`：20 组真实输入、旧汇编、金标准、4 份平台描述、来源清单及冻结脚本。
- `probe/`：步骤 0 探针、实机对照脚本、结果和日志。
- `agents/rust_testcase_20261112/` 及 `agents/findings.md`、`specs/TODOs.md`、`docs/RESULTS.md`：本轮报告与摘要。

全部写入都在当前工作树；未执行 Git 写操作，未修改旧 Python 实现、其他工作树、scheduler 或 Sail 模型。原有 `codex-run1.log` 保留。
