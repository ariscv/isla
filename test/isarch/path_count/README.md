# isarch 总路径数回归

核对 isarch 的守卫枚举：合并执行后，各合并块组合出来的全部可能路径数。

## 目录

`scenarios/<组>/<名>.sail` 多为指向 `test/path-merge/scenarios/` 的软链接，场景内容只在原处维护。
同名 `<名>.shape.kdl` 只写一行：

```kdl
paths 22
```

含义是不合并时应有的路径总数。合并执行时，把各交付路径的 `counted_classes` 求和，须等于这个数。
`loops/loop-inner-branch-early-return` 是本目录自有场景：固定三轮循环，每轮内层分支后可提前返回。

## 运行

在 isla 根目录：

```bash
make test-isarch-path-count
```

只跑一部分：

```bash
python3 test/isarch/path_count/run.py --filter 'loops/'
```

输出在 `target/isarch-path-count/<组>/<名>/`。12 并发本机全量约 2 分钟（含增量构建）。

## 登记新场景

```bash
python3 test/isarch/path_count/run.py --bless --filter '<正则>'
```

只有当 isarch 不合并实跑的路径数等于场景元数据 `expect_paths_unmerged` 时才登记，期望值不取自合并结果。
含 `exit`、异常、断言失败等非正常终态的场景目前不登记。
`memory/overlapping-writes-readback`、`references/register-index-rounds`、`strings/early-return-reference-width-format`
没有登记 `expect_paths_unmerged`，其期望值按 path-merge 形状文件 `mode off` 的叶子数手工填写。

## 实现

脚本给场景套一个最小指令入口：`prop` 的参数作为指令 `PATHCOUNT` 的字段，由 isarch 按符号操作数给出。
操作数依次拼进 32 位指令字（低两位固定 `11`），译码按相同切片取回，所以能通过 isarch 的编码回环核对。参数总宽超过 30 位的场景不支持。

## 当前已知失败（isarch `5a8dc9db`）

| 场景 | 期望 | 实测 | `prefix_compact=false` |
| --- | ---: | ---: | --- |
| `loops/loop-inner-branch-early-return` | 22 | 12 | 22，循环记录压缩丢守卫 |
| `loops/loop-exit-ram-tail` | 4 | 2 | 仍为 2，原因未查 |
| `loops/loop-split-shared-exit` | 4 | 3 | 仍为 3，原因未查 |
| `references/register-index-rounds` | 2 | 5 | 仍为 5。合并执行按寄存器组下标取值拆片，守卫记录区分了下标；不合并执行时这里不分叉。期望值口径待定 |
