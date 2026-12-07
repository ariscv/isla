# isarch 路径数回归

每个 Sail 场景通过软链接复用 `test/path-merge/scenarios/` 的源码。同名期望表包含两个固定的守卫计数。

```kdl
expanded 304
bound 22
```

- `expanded` 对应 `path-count.expanded-paths`。按每条终态的守卫树展开，分支相加、串行相乘，再对各终态求和。结构展开保留互相矛盾的项。
- `bound` 对应 `path-count.upper-paths`。测试场景以完整枚举的可行守卫类数作为固定期望，要求 `bound` 精确相等。比如当 `x < 10` 后接 `x < 5` 时，结构展开有 4 项，其中 3 项可行。

Sail 和 RISC-V 场景均使用执行器的前缀压缩。

isarch 摘要还给出 `path-count.terminal-paths`。正常返回、`exit`、未捕获异常和已交付的执行错误计入终态。失败断言直接判死当前路径。路径合并的叶子树由 `test-path-merge` 的形状判定。场景元数据和路径数期望表拒绝已删除的路径数字段。

`bound` 由 `[execution_limits.path_merge.enumeration]` 的 `enabled = true` 和 `mode = "bound"` 启用。算法见 [BOUNDS.md](BOUNDS.md)。DAG 缓存读回时也输出 `[PATH_COUNT]`。结构展开直接读取守卫记录，`bound` 会重放每条已保存路径的检查点。缓存计数范围是缓存内保存的终态。

## 运行

```bash
make test-isarch-path-count
```

回归包含 M 态对齐 LOAD。`count` 放开一个 PMP 表项时展开出 254 个可行守卫类，放开两个时为 1,361。测试从上层仓库的 `output/frozen-v3-atomic-20261202/` 读取 `rv64d.ir` 和 `load.toml`，生成夹具时使用当前的[长跑配置](../../path-merge/long.toml)替换归档中的路径合并表。通过 `--frozen` 指定的目录应提供适用于当前版本的 `load.toml`。

完成构建后，可只跑指定场景。结果写入 `target/isarch-path-count/`，也可用 `--output` 指定目录。

```bash
python3 test/isarch/path_count/run.py --filter 'loops/'
python3 test/isarch/path_count/run.py --filter '^riscv/' --frozen <冻结输入目录>
```

脚本把 `prop` 参数放进 32 位指令 `PATHCOUNT` 的字段，低两位固定为 `11`。isarch 按符号操作数提供字段，译码按相同切片还原参数。
