.cat files in isla-cat:

| License      | Files                            | From      |
| ------------ | -------------------------------- | --------- |
| CeCILL-B     | isla-cat/catlib/cos.cat          | herdtools |
| CeCILL-B     | isla-cat/catlib/stdlib.cat       | herdtools |
| CeCILL-B     | isla-cat/tests/aarch64.cat       | herdtools |
| CeCILL-B     | isla-cat/tests/ppc.cat           | herdtools |
| CeCILL-B     | isla-cat/tests/riscv-defs.cat    | herdtools |
| CeCILL-B     | isla-cat/tests/riscv.cat         | herdtools |
| CeCILL-B     | isla-cat/tests/x86tso.cat        | herdtools |
| BSD 3-Clause | isla-cat/tests/aarch64.cat       | ARM       |
| BSD 3-Clause | isla-cat/tests/aarch64fences.cat | ARM       |

The isla-litmus (optional) utility is derived from RMEM and herdtools:

| License  | Files                  | From      |
| -------- | ---------------------- | --------- |
| CeCILL-B | isla-litmus/herd/\*.ml | herdtools |
| LGPL     | isla-litmus/\*.ml      | RMEM      |

The web interface contains MIT licensed javascript:

| License | Files                                  | From         |
| ------- | -------------------------------------- | ------------ |
| MIT     | web/client/src/js/panzoom.js           | panzoom      |
| MIT     | web/client/src/js/ast.js               | codemirror   |
| MIT     | web/client/src/js/gas.js               | codemirror   |
| MIT     | web/client/src/js/ocaml.js             | codemirror   |
| MIT     | web/client/src/js/herd.js              | codemirror   |
| MIT     | web/client/src/js/toml.js              | codemirror   |
| MIT     | web/client/src/js/placeholder.js       | codemirror   |
| MIT     | web/client/src/css/goldenlayout-\*.css | goldenlayout |
| MIT     | web/client/src/css/codemirror.css      | codemirror   |
| MIT     | web/client/src/css/midnight.css        | codemirror   |

These models provided by default on the web interface:

| License      | Files                                  | From      |
| ------------ | -------------------------------------- | --------- |
| BSD 3-Clause | web/client/dist/aarch64.cat            | ARM       |
| CeCILL-B     | web/client/dist/riscv.cat              | herdtools |

## 进程内 SAT 求解库

| 库 | 许可 | 官方源码归档 SHA-256 |
| --- | --- | --- |
| [CaDiCaL 3.1.0](https://github.com/arminbiere/cadical/releases/tag/rel-3.1.0) | [MIT](isla-lib/third_party/cadical/LICENSE) | `187fb83106e8d7964f1d409ebf056f3853105c2a8ec32427472eff734c9ccb01` |
| [Kissat 4.0.4](https://github.com/arminbiere/kissat/releases/tag/rel-4.0.4) | [MIT](isla-lib/third_party/kissat/LICENSE) | `bfe93eaa6323b48011e4b1fcf74b3f2e20f9de544767e728009e5b2018296193` |

`isla-lib/third_party` 只保留库源码、头文件、版本与许可。构建规则在 Cargo 的 `OUT_DIR` 中生成两个独立静态库。更新上游版本时请复核以下本地改动。

- CaDiCaL 的 `citten.c` 将两个与 Kissat 同名的内部函数限定在文件内。选项构造器会重写 `Options::table`，因此将该表设为线程局部变量。
- CaDiCaL 的 `compact.cpp` 仅改动一行，将 `ignore_clang_analyze_memory_leak_warning` 声明为 `thread_local`，避免并发压缩时写入同一指针。
- Kissat 的 `build.h` 使用固定构建标识。4.0.4 的 `kissat_set_terminate` 仅保存回调，`terminate.h` 在已有终止检查点调用它并登记终止标记。
