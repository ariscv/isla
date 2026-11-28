# L1 金标准样本

20 份输入全部来自任务书指定备份的 `output/fuzz-step8/evaluation/off/`，没有手写替代真实输入。`golden.json` 的 `source` 保存备份内的原始路径。

LOAD、STORE 各 10 份，Sv39、Sv48 各 10 份；正常 8 份、页异常 12 份。每个场景 2 份正常、3 份异常，并包含 U/S 前态。`manifest.json` 记录每份样本的特权级和旧解码器给出的异常原因。

- `sample.json`：原始认证样本，完整保留类型字段和前后态。
- `old.S`：旧 Python `platform_case` 加 `paging_assembly` 的真实输出。
- `golden.json`：旧实现给出的寄存器初值、被测指令、cause/tval/rd、初始及期望内存字、实际 PTE 地址。
- 四份 `*-profile.json`：各场景原有平台描述；其中哈希只保留来源记录，不作为新模块的有效性门槛。

生成脚本 `generate.py` 只用于冻结金标准，读取旧实现而不修改它。它通过旧 `load_decoder(..., standard_paging=True)` 启用该批平台要求的标准页表分类。Rust 测试直接读取冻结文件，不启动 Python，也不依赖备份仍然存在。

测试逐项比较上述语义字段，并核对实际汇编中的寄存器数据表装载、内存地址/值表，以及完整结果检查、内存检查和出口骨架；不会因初始化方式改变而要求整份汇编逐字相同。ELF 构建测试需要配套的 RISC-V GCC、nm、objdump，缺少工具直接失败，不跳过测试。
