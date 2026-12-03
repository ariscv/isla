# isarch 路径数回归

## 三个数

| 名称 | 含义 |
| --- | --- |
| `unmerged` | 不开合并时的终态路径数 |
| `merged` | 开合并后的终态路径数 |
| `expanded` | 开合并后按守卫结构展开的路径数 |

终态包括正常返回、`exit`、未捕获异常和断言失败。

`expanded` 不逐条枚举：同一臂内先后发生的分叉相乘，一个分叉的两臂相加，各终态路径再求和
（`isla-lib/src/executor/merge_path_count.rs`）。它不检查条件能否同时成立，所以条件相互关联、
或某臂已经单独交付终态时，`expanded` 会大于 `unmerged`。

isarch 在结果摘要的 `path-count` 中输出 `terminal-paths` 和 `expanded-paths`。读 DAG 缓存时同样输出
（`[PATH_COUNT]` 日志行），只读守卫记录，不重放求解器：

```bash
isarch -A <ir> -C <toml> --path-cache-read <缓存目录> --path-cache-encoding bin solve-state --clause=<名>
```

缓存只保存交付路径，错误叶不在缓存里。本回归不测缓存读取。

## 目录

`scenarios/<组>/<名>.sail` 全部是指向 `test/path-merge/scenarios/` 的软链接，场景只在原处维护。
同名 `<名>.shape.kdl`：

```kdl
unmerged 22
merged 1
expanded 44
```

三个数是实测登记值；任一变化即失败。

## 运行

在 isla 根目录：

```bash
make test-isarch-path-count
```

只跑一部分：

```bash
python3 test/isarch/path_count/run.py --filter 'loops/'
```

运行结束时另列出 `expanded` 与 `unmerged` 不同的场景。输出在 `target/isarch-path-count/<组>/<名>/`。
12 并发本机全量约 2 分钟（含增量构建）。

## 登记

```bash
python3 test/isarch/path_count/run.py --bless --filter '<正则>'
```

按实测写入三个数。执行超时或结果不完整的场景不登记。

## 实现

脚本给场景套一个最小指令入口：`prop` 的参数作为指令 `PATHCOUNT` 的字段，由 isarch 按符号操作数给出。
操作数依次拼进 32 位指令字（低两位固定 `11`），译码按相同切片取回。参数总宽超过 30 位的场景不支持。
