# Findings

## SMT 等价改写的缺省值

`BvRewrite::default()` 同时供 TOML 求解配置、区域选项和直接构造的求解配置使用。空规则列表显式解析为禁用值。普通求解和无 SMT 的结构判定共用 `Solver::translate_exp`，所以无需各自设置缺省。 [实现与验证](bv_rewrite_default_20261119/result.md)

## 寄存器向量选择与自约束符号读

- `primop_util::build_vector_ite` 在递归合并时拒绝不同构造子标签及 `SymbolicCtor`，返回 `IncompatibleMerge`。寄存器向量读写与普通向量读写应使用此接口，以便沿用索引拆分并保留错误标签解包路径；通用 `build_ite` 仍用于允许符号构造子的寄存器历史选择等场景。
- Review 33（`e88842f`）的 `Memory::read` 在回调声明 `constrains_symbolic_reads()` 时将普通符号读交给回调；这能保留写后读，但该版本未将具体区域初值导入数组。Review 34 在 `SeqMemory::symbolic_read` 中按区域优先级约束初始数组的被读字节；当前数组仍由 `Store` 链更新。`handles_concrete_reads()` 让普通具体读也查询当前数组，避免地址表示改变读值。取指保留原区域分派，事件地址保留原始位宽。

## 菱形推测的条件与错误路径

- `Solver::with_transaction_condition` 在现有推测事务内临时压入 Z3 作用域并加入臂条件，返回时弹出作用域并清除模型缓存。臂条件不进入可提交的 SMT 定义；普通推测断言仍使事务无效。`try_merge_diamond` 分别使用 `!cond` 与 `cond` 推测两臂。
- `LocalState::register_reads` 只在菱形推测期间启用。表达式求值器据此要求符号构造子解包的标签在当前臂条件下必然匹配；否则返回 `IncompatibleMerge`，由合流入口回滚并保留原生执行。
- `vector_access` 对普通向量和位向量的混合合法／越界索引返回 `SymbolicLength`。`executor/symbolic_length.rs` 按无符号索引边界拆分，合法侧继续使用符号索引，非法侧由消费者产生 `OutOfBounds`；不使用断言静默过滤非法候选。

## 数组索引、更新边界与符号解包

- `SeqMemory` 的数组索引宽度由 `install_seq_memory` 决定。读写先经 `array_address` 投影或零扩展，再用于初值、Select、Store 和字节偏移；区域排除仍使用原始地址表达式，ReadMem／WriteMem 仍由 Memory 保存原始地址。
- `vector_update` 与 `vector_access` 共用无符号边界分区，混合合法／非法域返回 `SymbolicLength`，不追加合法性断言。普通向量具体索引先用 `usize::try_from` 检查，再用 `get`／`get_mut` 检查容器边界。
- 切片更新在移位前检查 `update_length <= bits_length` 且 `index <= bits_length - update_length`。减法使用 `checked_sub`，索引保留原始 64／128 位宽；负数的补码超出无符号上界。混合域通过 `RetryCondition` 使用已有条件分叉和操作数缓存，非法侧重试返回 `OutOfBounds`。合法空更新保留原值，避免末尾零宽更新触发宿主整数移位溢出。
- 普通符号构造子 Unwrap 只有在标签必然匹配时成功；匹配／不匹配均可达时返回 `RetryCondition`。表达式缓存保存已求值的构造子，执行器复用 `fork_retry_operand` 保留成功侧与 Type 错误侧，不重复读取副作用。推测期间仍要求标签必然匹配，否则拒绝合流。
- `_TLB` 的事件规则以 `dc76449` 的裁决为准（F13 历史实跑确认）：普通标量访问、合流仍按解码名称精确过滤；REG_DEREF 和寄存器向量的具体选择保留 ReadReg／WriteReg，不使用 `_TLB` 特判。`core_TLB`、`_TLB_cache` 均保留事件。多候选符号寄存器向量仍通过 Abstract 记录索引、引用列表及候选值。此前“所有访问路径统一过滤”的描述已失效，不能用于断言当前行为。

## isarch 符号执行

- `isarch_exec.rs` 的 `run_symbolic_execute(...)` 通过 `execute_ir_function_with_checkpoint(...)` 启动 `zexecute`，只注入 `regs/lets`，没有注入 `Memory`。
- `LocalFrame` 原生持有 `Memory<B>`，提供 `set_memory(...)` 与 `task_with_checkpoint(...)`，可新增传入 `Memory` 的执行入口。
- `read_mem`/`write_mem` primop 直接调 `frame.memory()`，注入 Memory 后 Sail 访存自动走底层模型。
- `Memory::read_symbolic`/`write_symbolic` 产生 `Event::ReadMem`/`WriteMem`，可通过 `solver.trace()` 提取。
- `configs/riscv64.toml` 的 `[symbolic_addrs]` 可作为 symbolic memory region 来源。

## 符号值 concrete 化

- 对需要 concrete 宽度/次数的 primop 参数，`assert(a==1|a==2|...)` 不会自动 fork 出单值路径。
- 需在 Sail 侧用 `match a { 1=>(), 2=>(), ..., _=>assert(false) }` 显式拆分，再在 Rust 端用 `proven_symbolic_i128` 验证。

## VLEN 配置

### 机制

- `const_primops` 只能覆盖 IR 中 extern 函数调用，对 `let` 绑定无效。isla 侧 `default_lets` 机制（`config.rs:get_default_lets` → `init.rs:apply_const_primop_let_override`）在每个 `Def::Let` 求值后立即覆盖 let 值。
- sail-riscv 暂存区改动：`let vlen = sizeof(vlen)` → `let vlen = 2 ^ vlen_exp`，使 IR 中 `zvlen = pow2(zvlen_exp)` 保留依赖链（不被折叠为字面量）。
- IR 审计：函数体内 `zvlen_exp`/`zvlen` 全部引用 let 绑定（各 24 处），无折叠遗漏。

### 为什么不能在 IR 层面做 vlen_exp 变量化

- Sail 的证明义务（pow2 非负性、`to_bits` 范围、`range(1,vlen)` 返回类型等）设计为**编译期常量假设**。
- 将 vlen_exp 改为 register/extern 后，TYPE vlen（编译期 256）与 LET vlen（运行时变量）的语义裂隙导致 Z3 无法消解非线性算术证明（含 `2^vlen_exp` 的指数表达式）。
- 试过 `register : nat`（pow2 过但 to_bits 不过）、`val -> range(3,16)`（VLENB 过但 `get_num_elem -> range(1,vlen)` 不过）等 8 种方案，均因 Z3 非线性算术限制失败。

### 最终方案：预编译多 VLEN IR（2026-06-28）

- **sail-riscv 零改动**，编译多个固定 VLEN 的 IR 放 `isla/ir/`，测试时 `cp` 切换。

| 文件 | vlen_exp | VLEN | ELEN |
|------|----------|------|------|
| `ir/rv64d_v128_e64.ir` | 7 | 128 | 64 |
| `ir/rv64d_v256_e64.ir` | 8 | 256 | 64 |
| `ir/rv64d_v512_e64.ir` | 9 | 512 | 64 |

- **编译方法**：改 `sail-riscv/model/CMakeLists.txt:225` 的 `v256` → `v128`/`v512`，`make -C build-symbolic-vtest generated_isla_rv64d`。必须走 cmake（直接调 isla-sail 脚本会因 `[$1=="-v"]` 语法 bug 丢失 `--isla-preserve` 参数）。
- **config**：从 `[const_primops]` 移除 vlen_exp/elen_exp 条目（IR 已内嵌正确值）。
- **验证**：220/220 通过。

本文档用于沉淀可跨主题复用的代码知识，内容应以稳定的模块职责、调用关系、数据流和调试结论为主。
不应记录强依赖单次任务上下文的表述，例如“这次实现中”“后续准备”“待排查”“当前验证结果”等会话态信息。

## `isarch` 的符号执行入口

- `isla-lib/src/isarch_exec.rs` 的 `run_symbolic_execute(...)` 是 `isarch` 执行单条指令语义的核心入口。它负责创建 solver、构造符号化指令参数、准备初始内存、创建 checkpoint，并调用 executor 执行 `zexecute`。
- `run_symbolic_execute(...)` 的结果收集逻辑也位于 `isarch_exec.rs`。collector 会读取执行后的寄存器状态、汇编字符串、返回值，以及 `solver.trace()` 中的内存事件，并将它们整理成 JSON 输出。
- `isarch_exec.rs` 更适合作为“指令级符号执行适配层”，负责输入准备、结果整形和对外输出；通用执行语义不宜继续下沉到这里。
- `src/isarch.rs` 在启用 `debug_exec` feature 时，会在子命令分发前直接调用 `isla_lib::isarch_exec::test_exec_main(shared_state, regs, lets, &isa_config)`；因此当执行`make run`时候 `test_exec_main(...)` 是当前 `isarch` 调试执行路径的直接入口之一。

## executor、frame 与 memory 的职责边界

- `isla-lib/src/executor/frame.rs` 的 `LocalFrame` 原生持有 `Memory<B>`，并暴露了 `memory()`、`memory_mut()`、`set_memory()`、`task_with_checkpoint()` 等接口。
- `LocalFrame::new(...)` 默认创建空 `Memory`；`LocalFrame::new_call(...)` 会沿调用链复制当前 frame 的 memory，因此内存状态会随函数调用继续传递。
- `isla-lib/src/executor.rs` 中同时存在两组 checkpoint 入口，它们拆分的是两条正交职责：
  - `*_and_memory(...)` 这一维负责在创建初始 `LocalFrame` 后调用 `set_memory(...)`，把显式构造的 `Memory` 注入执行上下文；不带 `and_memory` 的版本则保持默认 memory。
  - `*_multi_thread(...)` 这一维负责把已经构造好的 task 交给 `start_multi(...)` 调度；非 `multi_thread` 版本则交给 `start_single(...)`。
- 因此 `execute_ir_function_with_checkpoint_and_memory_multi_thread(...)` 的职责应是两者叠加：既要注入 memory，也要走 `start_multi(...)`，而不是退回单线程调度。
- 这说明“是否携带显式内存模型进入执行”和“执行调度是单线程还是多线程”都是 executor 入口层的选择，而不是 `LocalFrame` 本身能力不足。

## Sail 访存 primop 与底层内存事件链

- `isla-lib/src/primop/memory.rs` 的 `read_mem(...)` / `write_mem(...)` 通过 `frame.memory().read/write` 访问底层内存模型，因此只要 `LocalFrame` 持有正确初始化的 `Memory`，Sail 访存 primop 就会走到统一的 memory 子系统。
- `isla-lib/src/memory.rs` 中，`Memory::read_symbolic(...)` 会向 trace 添加 `Event::ReadMem`，`Memory::write_symbolic(...)` 会向 trace 添加 `Event::WriteMem`。
- 因此，`solver.trace()` 是 `isarch` 观察访存行为的统一出口；上层如果要生成 `memory-events`、访存摘要或额外约束，优先应基于 trace 做整理，而不是改写 executor 主链路。
- 看到指令被解码为 `LOAD(...)` / `STORE(...)` 只能说明指令语义分发成功，不能直接推出底层已经产生 `ReadMem` / `WriteMem` 事件；是否真的发生访存，仍应以 trace 中是否出现对应事件为准。

## `symbolic_addrs` 的语义

- `isla-lib/src/config.rs` 会从配置文件的 `[symbolic_addrs]` 读取 `base`、`top`、`stride`，并写入 `ISAConfig` 的 `symbolic_addr_base`、`symbolic_addr_top`、`symbolic_addr_stride`。
- `configs/riscv64.toml` 已提供这一段配置，因此 RISC-V 的 `isarch` 路径可以直接复用它来初始化和约束符号地址。
- `isla-lib/src/isarch_exec.rs` 的 `build_symbolic_memory(...)` 会根据 `symbolic_addr_base..symbolic_addr_top` 向 `Memory` 添加 symbolic region。
- 同文件中的 `constrain_trace_memory_addresses(...)` 会遍历 trace 里的非取指 `ReadMem` 和所有 `WriteMem`，对地址补充如下求解约束：
  - `base <= addr < top`
  - 当 `stride > 1` 时，`(addr - base) % stride == 0`
- 这说明 `[symbolic_addrs]` 在当前实现中同时承担两层语义：
  - 用于声明 symbolic memory region 的范围
  - 用于收缩求解时实际访存地址的取值空间

## `memory-events` 的组织位置

- `isla-lib/src/isarch_exec.rs` 中的 `collect_memory_events(...)` 负责把 trace 中的 `ReadMem` / `WriteMem` 转换为面向 JSON 的 `memory-events` 结构。
- 这一层会补充对上层输出有用但不属于底层执行引擎职责的信息，例如：
  - 访存方向（`read` / `write`）
  - region 名称
  - 字节数
  - 地址表达式和模型值
  - 写入布尔结果、写入数据、排他属性、是否取指
- 因此，输出格式相关逻辑应优先留在 `isarch_exec.rs` 的 collector 中；`executor` 和 `memory` 更适合只维护通用执行与事件生产能力。
- `isla-lib/src/smt.rs` 的 `Event::is_exclusive()` 已统一封装了 `ReadMem` / `WriteMem` 的排他访问判断；上层若只需要事件级别的排他属性，应优先调用该 accessor，而不要依赖 `WriteOpts` 的 `Debug` 字符串格式。

## `frame.forks` 的含义

- executor 中的 `frame.forks` 表示“某条执行路径累计经历过多少次 executor 级别的 fork”，不是“当前一共有多少条完成路径”。
- 该计数主要反映符号 `Jump` 分支和 `Monomorphize` case split 带来的路径分裂深度，因此更适合用来判断路径复杂度，而不是直接当作源码分支数或结果条数。

## `executor::start_multi` 的并发模型

- `isla-lib/src/executor.rs` 的 `start_multi(...)` 不是 `async`/future 运行时模型，而是基于 `std::thread::scope(...)` 的 OS 线程并行。
- 当前实现不再使用 `crossbeam::deque` 的 work-stealing 作为 `start_multi(...)` 的主调度模型；它改成了“fork 点内联 spawn + 共享待处理队列”的结构：
  - `run_loop(...)` 在遇到符号 `Jump` 或 `Monomorphize` 时，不再直接往当前 worker 本地队列 `push`
  - 它会通过统一的 fork sink 把 child `Task` 提交给 `start_multi(...)` 的运行时
  - 若当前活跃线程数未达到上限，则在 fork 当下立刻 `scope.spawn(...)` 新线程执行 child task
  - 若线程数已到上限，则 child task 会进入一个共享待处理队列，等某个刚结束 task 的线程统一批量补 spawn
- `Task` 自身保存了冻结后的执行帧 `Frame`、SMT `Checkpoint`、fork 条件和路径权重 `Fraction`；线程之间共享的不是一个可并发访问的 solver，而是可克隆的 checkpoint。
- 多线程路径上的每个 task 都会在自己的线程里创建新的 Z3 `Context`，再用 `Solver::from_checkpoint(...)` 重建该任务对应的 solver 状态后继续执行。这说明它的并行基础是：
  - OS 线程
  - fork 点直接创建线程
  - `Arc`/`Mutex`/`Condvar`/原子变量的线程同步
  - 基于 checkpoint 回放的“每任务独立 solver 实例”
- `start_multi(...)` 的外层不再维护 `Poke`/`Idle`/`Kill` 式的协调循环；它只负责：
  - 构造共享运行时
  - 提交初始 tasks
  - 等待 `pending_tasks == 0` 后收敛退出

## `start_multi(...)` 并行度偏低的结构性原因

- `start_multi(...)` 默认通常只接收一个初始 `Task`，因此在第一次路径分裂发生之前，天然只会有一个执行线程真正工作；这个阶段不可能靠调度器把单一路径强行拆成多核。
- executor 的并行粒度是“路径级 task”，不是“指令级”或“单次 SMT 调用级”。如果某条路径在进入第一个可分裂的 `Jump` / `Monomorphize` 之前要做大量解释执行、求值或 SAT 检查，那么这段时间只能由单个线程推进。
- 当前实现已经把“fork 后先入本地队列，再等 steal”这个延迟链路去掉了；因此 fork 之后的并行度主要取决于两件事：
  - fork 发生得是否足够早
  - fork 产生的 task 是否足够粗粒度，值得独立占一个线程
- 当 fork 非常频繁且线程数已满时，child task 会先进入共享待处理队列；这些任务会在已有线程完成一次 path 后被统一批量补 spawn，因此仍然存在“超过线程上限的 task 需要排队”的自然限制。

## RISC-V STORE 路径的排查重点

- 在 `../sail-riscv/model/extensions/I/base_insts.sail` 中，`execute STORE(...)` 本身是较薄的一层包装，主要负责计算参数并调用 `vmem_write(...)`。
- 因此，若 STORE 类指令在 Isla 中出现大量 fork，更应该优先检查 VMEM 与访存检查链路，而不是只盯顶层 `execute STORE(...)` clause。
- 这条链路的关键热点包括：
  - `model/sys/vmem_utils.sail::vmem_write_addr`
  - `model/sys/vmem.sail::translateAddr`、`translate`、`pt_walk`
  - `model/sys/vmem_pte.sail::check_PTE_permission`、`update_PTE_Bits`
  - `model/sys/mem.sail::phys_access_check`、`checked_mem_write`
- 这些位置之所以容易放大路径数，是因为它们叠加了对齐处理、跨页拆分、页表遍历、权限检查、A/D 位更新、PMP/PMA/MMIO 检查等控制流；在符号地址或符号页表状态下会迅速展开为大量 IR `jump`。

## 与当前仓库实现相关的调试判断

- 如果某条访存类指令已经完成语义执行，但 `memory-events` 为空，应优先确认两个问题：
  - 是否真的进入了 `isla-lib/src/primop/memory.rs` 的 `read_mem(...)` / `write_mem(...)`
  - trace 中的 `ReadMem` / `WriteMem` 是否在建模或约束阶段被过滤掉
- 如果 fork 值很高而 `memory-events` 仍然很少，优先怀疑爆炸发生在 VMEM、地址翻译或权限检查链路，而不是 `Memory::write_symbolic(...)` 之后的事件收集逻辑。

## 关于内存符号化参考的例子
参考`isla-testgen`仓库，可能的位置在`../../isla-testgen`，如果没有及时提醒用户，或者去GitHub自行下载

## `make run` 与 `zSTORE` 产物的当前关系

- `Makefile` 的 `run` 目标当前固定执行：
  `cargo run --bin isarch --release -- -A ./rv64d.ir -C ./configs/riscv64.toml --verbose --probe-all --trace-all list-instructions`
  因此它的显式子命令是 `list-instructions`，不是某个单独的 `zSTORE` 执行命令。
- 根包 `Cargo.toml` 的默认 feature 包含 `debug_exec`，所以 `src/isarch.rs` 会在处理子命令前先调用 `isla_lib::isarch_exec::test_exec_main(...)`。
- `isla-lib/src/isarch_exec.rs` 的 `run_symbolic_execute(...)` 在成功完成某条指令后，会调用 `to_json(Some(format!("output/{}_{}.json", ...)))`，并由 `ToJSON::to_json(...)` 自动创建 `output/` 目录。
- 因此，如果一次运行里真的执行到了 `run_symbolic_execute("zSTORE", ...)`，按当前实现应当直接得到 `output/rv64d_zSTORE.json`；若运行后连 `output/` 目录都没有，优先说明该指令根本没有被送进 `run_symbolic_execute(...)`。
- `test_exec_main(...)` 里虽然定义了多个候选指令表，包括含有 `zSTORE` 的 `todo_instruction_table` 和 `["zSTORE", "zLOAD"]` 的 `excute_through_instruction_table`，但这些 `instruction_table.extend(...)` 语句当前都被注释掉了。
- 由于 `instruction_table` 初始化为空且未被填充，`for ins_name in instruction_table { ... }` 当前不会执行任何指令；这会导致 `make run` 虽然进入了 `test_exec_main(...)`，但不会产出 `zSTORE` 或 `zLOAD` 的 JSON 文件。

## 多线程 limit 机制入口透传（2026-07-09，历史实现记录）

> 本节记录 2026-07-09 的中间实现。后续重构已将计数状态收敛到每个 `Frame` 的
> `ExecutionLimitPathState`；请以当前源码和 `configs/workarounds/vvtype.toml` 为准。

- **入口硬编码缺口**：`isla-lib/src/executor.rs` 的 `execute_ir_function_with_checkpoint_multi_thread`（原 ~:2608）原本在函数体内硬编码 `let task_state = TaskState::new();`（无 limits），导致 `exec.rs` 调用方配置的 `ExecutionLimits` 无法传入多线程执行路径。已改为增加 `task_state: &TaskState<B>` 参数，由 `exec.rs` 构造带 limits 的 `TaskState` 透传。
- **机制本身在多线程下本就可用**，无需改造计数器：`Task.state: &'task TaskState<B>` 是共享引用（fork 时新 Task 携带同一引用，executor.rs fork 点 ~:1504 `state: task_state`），`TaskState.limits_state: Arc<ExecutionLimitsState>` 内含 `Arc<Mutex<HashMap>>` + `AtomicU32`（task.rs ~:143-144），天然 `Send + Sync`；`start_multi` 用 `thread::scope`，所有线程 join 后才返回，故参数 `task_state` 引用生命周期安全。
- **当前计数粒度**：计数状态存于每个 `Frame` 的 `ExecutionLimitPathState`，fork 时随 frame
  clone；`max_forks_per_path`、`max_forks_per_branch` 与 `region_fork_limits` 均为路径局部。
  其中 `max_forks_per_branch` 的 key 是路径内 `ControlFlowScope`，不是跨 worker 的全局配额。
- **dev-multithread 合并遗留的测试破坏**：合并把 `run_loop` 的 fork_sink 参数从 `&Worker` 改为泛型 `S: ForkSink`（trait 仅 impl 于 `SingleForkSink`/`MultiForkSink`），但 `executor.rs` 测试模块里 4 个 helper（`shared_state_and_bindings_from_ir`/`run_all_with_bindings`/`run_with_limits`/`run_all_with_shared_state`）仍传 `&queue`，导致 `cargo test --lib` 不编译（`cargo check` 不编 test 未暴露）。已将 4 处改为 `&SingleForkSink { queue: &queue }`（与 `start_single` ~:1991 同法，行为等价：push 到同一 LIFO queue）。
- **预存无关失败**：`primop::tests::replicate_bits_rejects_unconstrained_symbolic_count`（primop.rs:4214）失败，属 V 扩展 primop 行为/测试不匹配，与 limit 机制无关，不在本次改动范围。

## execution limits 外置 TOML 与 IR 哈希绑定（2026-08-04）

- `--execution-limits-config <path>` 在 `src/isarch_main.rs` 解析，覆盖 `isa_config.execution_limits`；`configs/riscv64_difftest.toml` 不再携带 `[execution_limits]`，`solve_execution_limits`（`src/isarch/exec.rs`）也不再有代码内硬编码 region，无 TOML 时执行限制完全关闭。
- `ExecutionLimitsConfig.strict=true` 要求同时配置 `ir_sha256`，执行前用 `-A` 指定文件的 SHA-256 校验；`strict=false` 时跳过。
- 原 `ir_sha256 = c48050ef…` 对应 `../sail-riscv/build-symbolic-vtest-system-gmp/model/rv64d.ir`，但该产物使用 `rv64d_v256_e64.json`，不是 VLEN=128。现已从当前 `../sail-riscv` 源码使用 `rv64d_v128_e64.json`、`SYMBOLIC=true`、`SYMBOLIC_EXTRA_OPS=true` 重新生成 `ir/rv64d_v128_e64.ir`；它与默认入口 `./rv64d.ir` 的 SHA-256 均为 `7c626989…`。Makefile 默认加载后者，VVTYPE strict 哈希接受这两个逐字节相同的产物。
- `vvtype.toml` 的 gather region 是 VRGATHER `181:6-187:7`、VRGATHEREI16 `190:6-196:7`，比旧硬编码值整体前移 5 行，说明它绑定的是更新后的 sail-riscv 源码；换 IR 时 region 坐标和 `ir_sha256` 必须一起改。
- `branch_region_limits` 是比 `regions` 更窄的 per-region `max_forks_per_branch` 覆盖，多个命中取最小值（`max_forks_per_branch_for_scope`）；未命中任何 override 时回落到 `regions` 过滤后的通用预算。`Monomorphize` 的 fork 经 `on_monomorphize_fork_at` 也走同一套 scope 预算，不再只受 path fork 限制。

## execution limits 的两种预算粒度与抽样采样（2026-08-05 / 08-07，含历史实验）

> 下文的路径数、vtype 覆盖和超时数据均来自启用方向偏置与输出层 `case_quota` 之前的中间实验，
> 不代表当前 `vvtype.toml` 的最终产出。当前配置额外包含 gather 重叠判断的方向偏置，以及
> `[execution_limits.case_quota]` 的非法用例输出配额。

目标口径：**每条具体汇编指令**（vadd.vv、vrgather.vv……）最终生成的 path 不超过 100 条，
超出的部分靠局部限制抽样采样。为此需要区分两种预算粒度：

- **per-scope 预算 `max_forks_per_branch`**：计数 key 是"路径 × `ControlFlowScope`"，
  `ControlFlowScope = (function_name, pc, call_context, source_location)`。一条路径**第一次**到达
  某 scope 时 fork 只把路径数 ×2（线性），**重复**到达同一 scope（循环体逐 lane）才是 2^n，
  所以预算 1 的效果就是"把 2^n 压回 2，线性分支点不受影响"。
- **region 预算 `region_fork_limits.max_forks_per_region`**（2026-08-07 新增）：计数 key 是 region 序号，
  整段源码区间内的所有分支点共享一条路径的 fork 次数。**per-scope 预算压不住 `match` 链**：
  Sail 的 `match` 在 IR 里是一串 `jump @not(eq_int(..))`，每个 arm 判定是不同的 pc、即不同 scope，
  各自都能用掉自己的第一次 fork（实测 `assert_sew` 一条路径 fork 3 次展开 4 路 SEW、
  `assert_lmul_pow` fork 6 次展开 7 路 LMUL）。region 预算 N 才能把 match 链抽样成 N+1 个取值，
  也能把"一个循环体里有多个分支点"的 ×2^k 压成 ×2。

其它要点：

- **没有 Sail 源码位置的分支点选不中**：路径规模最大的分支点是 `zbool_bit_forwards`
  （`prelude.sail:103` 的 `bool_bit` mapping，被 `bool_to_bit` 在 `get_fixed_rounding_incr` 里逐 lane 调用），
  它在 IR 里的 jump 标注是 IR 内部编号 `` `1042 ``（`SourceLoc::unknown_unique`），
  `location_string` 打出来是 `1042:0 - 0:0`，**任何 `regions` / `region_fork_limits` 都选不中它**。
  实测一次运行里它 fork 1304 次，是 vssra/vssrl 路径数（315/261）的唯一来源。
  因此 per-scope 预算必须**不配 `regions`**、让它全局生效；`configs/workarounds/vvtype.toml` 就是这么做的。
- **具体化抽样原本不按路径分叉**：`branch_sample` 的偏好只由 `(seed, scope, 路径内序号)` 决定，
  兄弟路径在同一 scope 上算出同一个方向，于是"抽样"退化成"把这个分支钉死成一个取值" ——
  这就是旧配置下 64 条输出的 `vtype` 全是 `0x15` 的原因。已修：`ExecutionLimitPathState` 增加
  `path_signature`，executor 在两处 fork 点（`Instr::Jump` 与 `Instr::Monomorphize`）分别按 true/false
  推进父/子路径的签名，`branch_sample` 把签名混进哈希。签名只依赖本路径的分叉序列，
  与线程数、调度顺序无关，`path_local_sampling_is_stable_across_worker_counts` 仍成立。
- 因此 region 预算 0 是有意义的配置：**不 fork、只抽样**，只要该分支点在若干次 fork 之后才到达，
  不同路径就会抽到不同取值。预算 0 只有在"任何 fork 之前就到达"时才会退化成单一取值。
- **限制是否命中只在 itrace 里可见**：`executor.rs::record_execution_limit` 只在 `tracetool` feature 下写
  `frame.itrace_path.record_summary(...)`，普通日志（`--debug=f` 的 `[FORK]`）只记录真正发生的 fork。
  所以"某个分支点没有 [FORK] 记录"有两种可能：条件是具体值，或者被限制具体化了，必须用 `ITRACE=1` 区分。
- `masked_select`（`vext_control.sail:293`）在本仓库的 sail-riscv 里是**无分支**实现（用 mask 位运算），
  所以 VV_VADD 这类 arm 的逐 lane 处理本身不会 fork，只有显式写 `if mask[i] == 0b1` 的 arm 才可能。
- VVTYPE 逐指令 path 数实测（THREADS=64）：旧配置（SEW/LMUL 被 0 预算钉死）每条 ≤12 但 vtype 只有
  `0x15` 一个取值；完全放开线性分支点后 28 组 vtype、但 vrgatherei16/vrgather/vssrl/vssra 分别到
  455/449/292/280，总数 >2200 条、40min 跑不完；加上 region 预算与签名修复后回到每条 ≤100。
- **已知缺口：`Monomorphize` 的 case split 是线性的，但复用了同一套 branch 预算**。
  `on_monomorphize_fork_at` 与 `on_branch_fork` 共用 `branch_forks[scope]`，而 monomorphize 的 k 路展开是
  "同一个 scope、同一个 Sym 连续剥值"：父任务取一个 model 值，子任务带着 `v != value` 回到**同一个 pc**
  重新执行同一条 `Monomorphize`。因此 k 个取值需要 k-1 次 fork，预算 1 会把它压成 2 个取值 —— 这在
  "只到达一次"的 monomorphize 点上属于限制线性增长。要彻底区分需要按 scope 记住上一次 monomorphize 的
  `Sym`（同 Sym = 同一次剥值，不同 Sym = 循环下一轮）。VVTYPE 当前 0 次 monomorphize fork，暂未触发。
- `scripts/run.mk` 的 `SOLVE_TIMEOUT`（`isarch --timeout`）经 `executor::PathTimeout` 使用
  `PathTimeSnapshot.active_wall`，是**单条路径**的活跃墙上时钟预算，不是整次运行的上限；
  拦住整体运行的是 Makefile 外层的 `timeout $(OUTER_TIMEOUT)`（超时后 `status=124`，记 `status.timeout.log`）。
  路径预算的检查点在两条 IR 指令之间，所以实际 `active_wall` 会略微超过预算（单条指令不会被抢占）。

## 路径超时诊断：SMT 用时构成与原因判定（2026-08-08，历史测量）

- 三个受保护的 Z3 调用（`Z3_solver_check`、`Z3_solver_check_assumptions`、`Z3_model_eval`）现在都会把
  `(operation, SourceLoc, wall, 是否被中断)` 记进线程局部的 `timeout::SmtCallStats`。统计始终开启
  （只有几个标量，相对 Z3 调用可以忽略），与 `smtperf` feature 的"最慢/最快样本列表"是两套东西。
  `executor::run_loop` 在每条路径开始时 `smt::reset_path_smt_stats()`，所以线程局部 == 路径局部
  （一个 worker 线程同一时刻只推进一条路径）。
- `SourceLoc` 由 `Solver::check_sat{,_with}` 的调用点透传进 wrapper，`Model` 侧的 `ModelEval` 没有调用点
  信息，记为 `SourceLoc::unknown()`。因此"最慢单次"能直接定位到 Sail 源码行。
- 路径撞上 `--timeout` 时 `executor::report_path_timeout` 输出 `timeout::PathTimeoutDiagnostic`，
  判定规则见 `spec/smt_timeout.md`：被中断调用累计 ≥ 预算 50% ⇒ `SmtOperationTimeouts`（放宽
  `--timeout` 无效）；SMT 累计 ≥ active_wall 70% ⇒ `SlowSmtSolving`（确实需要更多预算）；否则
  ⇒ `ExecutorWork`（瓶颈在解释执行）。输出走 `log::SYM_EXEC`（`--debug` 里的 `s`），itrace 构建下
  同时写进 trace summary。诊断里还带**控制流步数**和**按调用点聚合的最热求解位置**，前者用来排除
  死循环（死循环会到百万级），后者用来定位是哪一行 Sail 在反复求解。

## VVTYPE 单路径超时的真正根因：`proven_symbolic_i128` 的候选枚举（2026-08-08，历史测量）

- 实测（`--timeout 60s`）：控制流步数只有 **484~555**，说明**不是死循环**；但同一次超时里
  **1034 次求解中的 1034 次都来自同一个 Sail 位置** `vext_arith_insts.sail 177:40-177:83`，也就是
  `VV_VMAX` 逐 lane 的 `max(signed(vs2_val[i]), signed(vs1_val[i]))`。另一条路径是 2068 次 —— 正好 2 倍。
- 原因在 `isla-lib/src/primop.rs::proven_symbolic_i128`：它判断"这个符号 int 是否已被路径约束证明为
  唯一常量"的方式是**逐个候选值问 solver `sym != candidate` 是否 unsat**，候选集是 72 个常用值
  **再链上 `0..=512` 里剩下的所有整数**，合计约 515 个。对向量元素这种永远证明不出唯一值的符号量，
  515 次查询全部落空。`max_int`/`min_int` 会对**两个**参数各做一次 `concretize_proven_i128`，
  所以**一次 `max()` ≈ 1030 次 check-sat-assuming**，与实测的 1034 完全对上。
- 于是 VMIN/VMINU/VMAX/VMAXU 这四条（`vext_arith_insts.sail` 165/169/173/177）成了唯一会超时的 arm：
  一个 lane 就要 ~1030 次求解，num_elem=32~128 时一条路径要 3.3 万~13 万次。30m 预算内只跑完
  5248~11456 次（约 5~11 个 lane）。它们在 JSON 里条目最少（vmax.vv 只有 2 条）也是这个原因。
- 而且**越往后越慢**：60s 内平均 45ms/次，30m 内平均 366ms/次（公式随 lane 累积增长），所以单纯放宽
  `--timeout` 收益是次线性的。
- **已修（2026-08-10）**：`proven_symbolic_i128` 改成模型法——先 `check_sat` 取一个模型值 `v`
  （`Model::get_var`，模型没给它赋值即 `ModelVal::Arbitrary` 时直接判定"不唯一"），再查
  `sym != v` 是否 unsat。判定固定 1 次 check-sat + 1 次模型求值 + 1 次 check-sat-assuming，
  且不再受候选集范围限制（70000、-4096 这类以前证不出来的值现在也能具体化）。
  实测 `make solve-VVTYPE`：**52m/29 条超时 → 6m27s/0 条超时**，路径数 423、逐指令 ≤100 不变，
  vmin/vmax/vminu/vmaxu 从 2~6 条恢复到各 8 条（原来都死在超时上）。
  `scripts/run.mk` 里给 VVTYPE 单独放宽的 `OUTER_TIMEOUT` 也随之删掉，回到默认 40m。
- **对其它 clause 是中性的**（同参数 A/B，新旧两个二进制各跑一遍）：`DIVW` 旧 47s / 新 49s，
  都是 26 条路径、都通过；`AES64IM` 在 620s 上限内旧 1179 条 / 新 1181 条，两边都跑不完。
  说明这两类慢是**本来就有的**，不是这次改动引入的：
  - `DIV`/`DIVW` 的 `quotient >= 2 ^ 31`（`mext_insts.sail:128`）单次查询要 ~50s，单跑能过，
    但 `make solve -j` 并行下墙上时钟会冲过 60s 的 `--smt-timeout` 而失败；
  - `AES64IM` 这类是路径数天然多（>1179 条），与具体化无关。

## 未约束枚举字段的取值会把非法用例全记到同一条子指令上（2026-08-11，方向偏置与配额前的历史测量）

- 在 funct6 dispatch 之前就 `return Illegal_Instruction()` 的路径根本没有约束过 funct6，
  collector 里 `model.get_val(&fun_args[0])` 每次都会拿到 Z3 给的同一个成员（枚举第一个），
  于是这些非法用例全被标注成同一条子指令。VVTYPE 实测 vadd.vv 因此被顶到 196 条，
  其它子指令一条非法用例都分不到。
- 修法现为 `src/isarch/exec.rs::diversify_unconstrained_finite_domains`：仅对
  `Illegal_Instruction` 返回路径，按 `frame.path_signature()`（executor 在每个 fork 点分叉的
  路径签名）给符号 enum、模型标为 `Arbitrary` 的 bool/bitvector 字段挑候选值。enum 逐字段用
  `check_sat_with` 验证，bool/bitvector 的候选合并为一次检查；满足才 `Assert` 钉住。因此不改变
  任何路径语义，只影响"任意值"的取法，也不会为成功路径增加查询。位向量每条路径只尝试一个同宽
  候选，不枚举其完整空间。
  enum 多样化的历史实测为 vadd.vv 196 → 58，394 条非法用例散布到各条子指令上。
- 同一个道理适用于寄存器号等其它未约束字段；该函数现已覆盖这些位向量字段。单元测试已确认
  `Illegal_Instruction` 参数在最终 `Model::get_val` 前得到确定候选，并确认成功构造子会被排除；
  完整 VVTYPE 的寄存器分布仍待重新实测。

## sail-riscv 生成 VLEN=128 Isla IR 的方法（2026-08-05）

- `../sail-riscv/model/CMakeLists.txt:225` 把 IR/SMT/Coq 等 formal 目标的 config **写死**为 `config/rv${xlen}d_v256_e${xlen}.json`，所以 `cmake --build build --target generated_isla_rv64d` 产出的 `build/model/rv64d.ir` 恒为 **VLEN=256**（`vlen_exp=8`）。仓库根目录的 `rv64.ir` 就是这么来的。
- `config/CMakeLists.txt` 会为 XLEN∈{32,64} × ELEN_EXP∈{5,6} × VLEN_EXP∈{7,8,9} 生成 12 份 JSON 到 `build/config/`，其中 `rv64d_v128_e64.json` 即 `vlen_exp=7`(VLEN=128)、`elen_exp=6`(ELEN=64)、`support_level=Full`。改 VLEN 只需换 `--config`，**不必改 CMakeLists**。
- 绕过 CMake 直接调 isla-sail（`SR=<sail-riscv 绝对路径>`，工作目录必须是 `$SR/model`）：
  ```
  env PATH="<isla>/isla-sail:$PATH" isla-sail \
    --strict-var --strict-bitvector --strict-exponentials --require-version 0.20.1 \
    --memo-z3-path "$SR/build/model/sail_smt_cache" \
    --isla-preserve encdec_compressed_forwards --isla-preserve encdec_compressed_forwards_matches \
    --isla-preserve encdec_compressed_backwards --isla-preserve encdec_compressed_backwards_matches \
    --isla-output-dir "$SR/build/model" -o rv64d_v128_e64 \
    --config "$SR/build/config/rv64d_v128_e64.json" --all-modules riscv.sail_project
  ```
  耗时约 12 分钟；`-o` 换名可避免覆盖 `build/model/rv64d.ir`。原始命令行可用 `grep isla-sail build/model/CMakeFiles/generated_isla_rv64d.dir/build.make` 取得。
- **构建是确定性的**：用上述命令重新生成的 IR 与 `isla/ir/rv64d_v128_e64.ir` **逐字节一致**（`7c626989…`），与 `configs/workarounds/vvtype.toml` 的 `ir_sha256` 相符。校验 IR 版本时可直接对比 SHA-256，不必重新生成。
- IR 里判断 VLEN/ELEN 的位置：`let (zvlen_exp: %i64)` 与 `let (zelen_exp: %i64)` 中的 `zz5i64zDzKz5i(N)`，VLEN=2^N。

## 配置化 PMA 地图的 size 十六进制位数陷阱（2026-09-27，W15）

- `[[pma_regions]]` 的 size 是 64 位十六进制字符串，位数即语义：8TB 顶界 `0x80000000000`（11 位）减 base `0x80000000` 得 `0x7FF80000000`（11 位）。W13/W14 误写 12 位的 `0x7FFF80000000`（多一个 F），base+size=2^47，实际地图成 [0x80000000, 2^47)（128TB），与注释声称的 8TB 不符。已修正为 `0x7FF80000000`（configs/riscv64_difftest_mem_excluded_pma.toml、README 同步）。
- 判定依据：Sail `range_subset`（model/core/range_util.sail，IR `zrange_subset`）环绕三点比较；对任一 size 值，`x = A − base mod 2^64 ≤ b_end = size` 且 `a_end = x + 访宽 ≤ b_end` 决定 PMA 匹配。W14 全部 22 个钉址探针实测与"[2^31, 2^47)"手算 100% 吻合，Isla 求值无 bug；W14 报告的"高址非单调 fault"是探针误读——`top_exact`/`top_p100`/`tr_top` 钉的 `0x0000_8000_0000_0000` 是 2^47（16 位十六进制写法），不是 2^43。
- 复验（W15，`sb x0,0(x31)` 钉址 13 探针）：修正后 [2^31,2^43) 内（0x90000000、2^43−1、2^43−0x100）放行，2^43、2^43+1、2^43+0x100、1.5×2^43、2^44、2^46、2^47−1、2^47、2^63、图下界外全部 AccessFault，与手算一致（红 7 败→绿 13/13）。
- zSTORE 全量 solve-state 基线 24 OK/104 FAULT 在修正后计数不变，且 24 条写事件全部落入 8TB 内（修正前 20 条在"8TB 外"）；fault32 重放集无 ≥2^43 事件，零影响。

## `<_u`/`<_s` 比较算子的加载期改写与 128 位 %i 表示边界（2026-09-28，W20）

- **求值链**：Sail 把 `<_u/<=_u/>_u/>=_u/<_s/<=_s/>_s/>=_s` 编译为带体 IR 函数（`(operator <_u)` 编码名 `zz8operatorz0zI_uz9`，IR:7925-8004），函数体 = `zunsigned×2 + zlt_int`。`%i` 的表示是 i128（具体）/128 位 BV（符号，`lt_int` 发 `Bvslt` 有符号比较）。`sail_unsigned` 对符号量 `assert length<128`——无符号 128 位值没有 %i 表示；B129 具体路径 `unsigned()` 是 `i128::try_from(u128).unwrap()`，≥2^127 同样 panic。width=16 AMO（`X_pair` 128 位）× AMOMIN* 必炸（G3 ④缺陷）。
- **修复（d643e0e 之后）**：`insert_primops`（ir.rs）新增 symtab 查名（`zencode::encode("(operator <_u)")` 等 8 个）建立 `Name → Binary` 表，`insert_instr_primops` 在非 extern 分支把对这些函数的 `Call` 改写为 `PrimopBinary`，落到 primop.rs 的 `lt_bits_u/lteq_bits_u/gt_bits_u/gteq_bits_u` 与 `_s` 系列（内核 `BitsCmp::bits_compare`）。直接在原宽位向量发 `Bvult/Bvule/Bvugt/Bvuge/Bvslt/...`，语义等价：无符号零扩展到 128 后两值非负、`Bvslt` 与无符号序一致；有符号符号扩展保序。
- **配套**：`BV` trait 新增 `unsigned_cmp`（B64 按 u64、B129 按 `(tag,bits)` 字典序，tag 是第 129 位 MSB）；具体有符号比较走既有 `signed()`（B129 已正确处理 128/129）。`sail_signed` 放宽 length==128 为恒等返回（符号化 %i 本就是 128 位 BV，`SignExtend(0)`≡恒等）；`sail_unsigned` 保留 panic（无符号 128 位确无 %i 表示，诚实暴露），其余调用方（zrem 等）不受影响。
- **zAMO 端到端**（riscv64_difftest_mem_excluded_pma.toml + limits_b12 + 600s 盒 + -T 24）：rc=0、23s、670 gen JSON 落盘（修复前 rc=134、0 产物）。`amominu.q.aq x31,x31,(x15)` → Retire_Success + 16B 独占读写事件 + 2×8B post-memory，原 panic 形态复现通过。宽度 {b,h,w,d,q}、aq/rl/aqrl 变体、Addr_Align×4、Access_Fault×408、Retire_Success×258；min/max 家族 9 条（含 minu.q）。AMOCAS 0 条（预算内未探索到，非缺陷）。
- **环境坑**：/tmp 用户配额满时 `println` 写失败 panic→`panic="abort"`（release profile）→ SIGABRT 且 panic 信息也写不出（空 stderr），现象酷似引擎 abort；跑批产物目录放 /data1 下。产物：`/data1/baiyifan/tmp/isla-memimpl-w20-20260928/`。
## difftest-xiangshan pipeline 的 trap-aware PoC 结构（2026-09-18）

- `difftest-xiangshan/pipeline.py` 的 `make_assembly` 现按 `ret_val` 前缀（`Illegal_Instruction`/`Memory_Exception`，`expects_trap()`）区分两种模板；`prepare-json --ret-val-regex` 可按 ret_val 筛选条目并给每条注入 `source_file`。
- trap 模板三要素：初始化清零 `medeleg`（emu 默认 0x1444，bit2=1 会把 U-mode 非法指令委托到 stvec=0）；`mtvec=trap_handler`；payload 指令前必须用独立标签 `payload_ins:`——`payload:` 标签在标量设置之前，而 trap 的 mepc 是 payload 指令地址，两者在有 x1..x31 上下文的条目上不相等。
- oracle 分层：RTL vs NEMU 一致性由 difftest 内建；"未按 Isla 预期 trap"由全零哨兵非法指令暴露（payload 未 trap → 哨兵必 trap → handler 中 mepc≠payload_ins → 死循环 → 超时记 failure）；ABORT 类第一跑 stdout 已含 `different at`/REF dump，无需重跑 trace，只有 timeout 才值得 `--dump-commit-trace` 重跑定位停点。
- 区分"RTL 问题"与"difftest 工具问题"的复核手段：同 ELF 用 `--no-diff` 纯 RTL 复跑；纯 RTL GOODTRAP 而 --diff 停摆的是 NEMU 同步问题（#5279/#5426 范畴），纯 RTL 也停摆才是 RTL 活性问题。
- 结果增量记录在 `<cases>/results.ndjson`（每条一行、逐条 flush、支持续跑跳过已完成 id；追加前若残留半行先补换行隔断）。
- Isla `make solve` JSON 的 trap 条目特征：`Illegal_Instruction` 条目全部无 `vr*` 初值、上下文可由 vsetvli 重建；约一半 `vstart>VLMAX`（不可达 vstart，Sail 报 illegal 而 RTL/NEMU 不实现该检查，#6298）。

## DiffTest 满载 timeout 假象与空载复证纪律(2026-09-18)

- `difftest-xiangshan` 批量 DiffTest 以 `-j48` 满载 + `timeout 30s` 运行时,单条 emu 的初始化+执行会被 CPU 争抢拖慢:461 条 timeout 中 **399 条是满载假超时**(空载 `--diff` 复测全部 GOODTRAP),只有 62 条空载 `--no-diff`/`--diff` 双重仍挂才是真挂死。
- 因此 **timeout 类 failure 判定必须先空载复证再定案**;ABORT(returncode≠0)与"payload 已 commit 后哨兵暴露"类判定不受负载影响。
- 本次还确认 XiangShan 译码层存在 `vstartIllegal = isVArith && vstart≠0` 检查(`VecExceptionGen.scala:279`),但 `FuType.vecArith = vecOPI++vecOPF` 不含 vshf/vppu/vfix 等族:检查覆盖内的族超界 vstart 正常 EX_II,未覆盖的族会真正执行并因 vstart 重启机制挂死。


## 2026-10-30 JSON范围与IR同步修订

旧版本关于同名IR和本地workaround哈希的结论仅适用于其记录的提交。本轮IR从模型议题分支完整生成，来源见`ir/provenance/manifest.json`；运行JSON含执行范围摘要和输入哈希，正常结束不等于源码控制流覆盖。现行结果合同见`docs/json-results.md`。memory的终值查询超时只作为diagnostics，不进入可重放gen；其VVTYPE配置现由模型仓唯一维护，移除了旧本地副本。

## 专属区域分派与回绕排除语义

- `MemoryCallbacks::constrains_symbolic_reads/writes` 只允许回调接管普通内存。符号写可能命中 `Custom` 时，`check_concrete_overlap` 证明低 64 位唯一后调用设备 `write`；存在多个可能地址时返回 `SymbolicLength`，执行器通过已有地址拆分重试保存设备副作用。符号读对 `Custom`／`Constrained` 使用相同的专属分派原则，Constrained 继续调用 `read_constrained`，保留整区域读契约和生成器约束。
- 区域优先级仍由 Memory 的顺序分派决定。若较早的 Concrete 遮蔽较后的专属区域，且回调接管具体读，唯一符号地址读取仍查询当前数组，不能改读 Concrete 的旧快照。
- `smt_excluded_constraint` 以“起点在区域内，或到区域起点的模距离小于访问长度”表达逐字节重叠，约束规模不随访问长度增长；窄地址域先裁剪区域边界。回绕发生在传入地址的位宽上，区域仍按低 64 位匹配。SeqMemory 传入 `array_address` 投影后的数组索引，因此排除约束和实际 Select／Store 使用同一字节集合；事件仍保留原始地址。无排除区域返回 None，合法候选保留。
- `BV::sub_i128` 可先通过同宽零值加法构造补码操作数，再直接进行位向量减法，避免对有符号最小整数取负。B129 的专用减法保留第 129 位；`get_slice_int` 在 129 位结果上将整数符号填入 tag，低 128 位按算术右移后截断。

## 可选执行统计

- `executor::run_loop` 用统计 ForkSink 包裹现有提交接口，统一观察 Jump、Monomorphize 和 `executor/symbolic_length.rs` 的重试分叉。统计使用子任务已有的 `frame.function_name` 和 `fork_cond` 中的 `Event::Fork` SourceLoc；合并仅追加事件，没有提交子任务，因此不会误计。
- `try_merge_diamond` 可能依次尝试多个候选汇合点；调用失败数与候选拒绝原因计数是不同口径。两臂的 Decl 可以模拟，单臂新变量作用域不对称由 `merge_two_frames` 拒绝。
- `SharedState::execution_stats` 共享线程安全计数，`ISLA_STATS=1` 启用；solve-state 在 clause 执行前清零，全部批次和续执行结束后由 `src/isarch/solve_summary.rs` 输出。字段口径见 [执行统计](execution_stats/status.md)。

## 路径合并分支 HEAD 即失败的测试

复跑日期：2026-11-05。适用分支：`feat/postprocess-enumeration`；适用提交：`8f118db6d74dcddcc9a561c74e5a124c2044f7b8`（`git rev-parse HEAD`）。开始测量时工作树干净，未修改解释器或合并实现。以下五项逐条复跑，**全部仍失败**；每条均实际运行 1 个测试，`0 passed; 1 failed; 584 filtered out`，Cargo 退出码均为 `101`，无超时。

名称均带完整前缀 `executor::tests::`：

| 测试 | 失败摘要 | 单条总耗时（含 Cargo 构建／等待） |
| --- | --- | ---: |
| `executor::tests::review12_tests::internal_vector_init_after_merge` | `合并=false` 已出现两次 `Type("unsupported target width for @unsigned: 8", ...)`；正常路径为 0，预期 2；断言位置 `isla-lib/src/executor.rs:9357`。 | 35.539 秒 |
| `executor::tests::review13_tests::monomorphize_machine_integer_after_merge_does_not_crash` | 日志为 `合并=false，panic=false`，随后 `result.unwrap().iter().all(Result::is_ok)` 断言失败；位置 `executor.rs:8802`。输出未披露具体 `ExecError`，不能认定为解释器崩溃。 | 0.307 秒 |
| `executor::tests::review14_tests::internal_vector_update_retries_merged_index` | `合并=false` 出现两次 `Type("unsupported target width for @unsigned: 8", ...)`；断言正常路径 0、预期 2；位置 `executor.rs:8386`。 | 31.837 秒 |
| `executor::tests::review21_tests::review21_merged_overflow_path` | 两条结果均为 `Type("unsupported target width for @unsigned: 65", ...)`；断言得到 0、预期 1；位置 `executor.rs:5802`。 | 0.308 秒 |
| `executor::tests::review8_tests::adversarial_merge_machine_index_width` | `results.iter().all(\|r\| matches!(r, Ok(Run::Finished(_))))` 断言失败；位置 `executor.rs:11113`。输出未披露具体失败结果。 | 0.208 秒 |

前三项在 `合并=false` 阶段已失败，因此本轮结果只证明这些测试在该 HEAD 原本失败，不能据此归因于开启合并。测试自身执行均约 0.03 秒；第三项的较长总耗时包含与函数入口构建争用同一隔离目录的等待，不是执行器性能数据。

复跑命令（`<完整测试名>` 依次替换为表中名称）：

```sh
export RUSTFLAGS="-L $HOME/.local/opt/z3-official-1fd1d3613/lib -C link-arg=-Wl,-rpath,$HOME/.local/opt/z3-official-1fd1d3613/lib"
export LD_LIBRARY_PATH="$HOME/.local/opt/z3-official-1fd1d3613/lib:${LD_LIBRARY_PATH:-}"
export CARGO_TARGET_DIR=/tmp/claude-1005/-data1-baiyifan-workplace-isla-runner/a39d8bcc-3e1b-4db3-8d63-110f0b832032/scratchpad/target_b
timeout --signal=TERM --kill-after=5s 590s \
  cargo test -p isla-lib '<完整测试名>' --offline \
  --features smt-thread-interrupt -j 8 -- --exact --nocapture
```

主机可见 128 个 CPU，本轮构建限为 8 路，测试串行，每条外层最多 595 秒。复跑脚本、完整输出、精确命令与退出码位于 [函数基线目录](path_merge_call_support/baseline.md)、[复跑脚本](path_merge_call_support/run_failed_tests.py) 和 [结果索引](path_merge_call_support/logs/failed_tests.json)。逐项日志为该目录 `logs/review12_tests.log`、`review13_tests.log`、`review14_tests.log`、`review21_tests.log`、`review8_tests.log`。

## 路径合并分支 HEAD 即失败的测试：完整基线为 12 个（2026-11-05 修订）

上一节只列了 5 个 `merge` 过滤下的失败；对 `isla-lib` 全量测试（`cargo test -p isla-lib --offline --features smt-thread-interrupt`）的完整复跑显示，提交 6819246（含 `merge_policy` 配置层，尚无推演模式）上就有 12 个失败，它们与后续推演模式相关改动无关：

- `internal_vector_init_after_merge`、`monomorphize_machine_integer_after_merge_does_not_crash`、`internal_vector_update_retries_merged_index`、`review21_merged_overflow_path`、`adversarial_merge_machine_index_width`（上一节的 5 个）；
- `special_primop_retry_counts_call_once`（该测试默认关闭路径合并，实际结果数 1、预期 2）；
- `machine_integer_models_preserve_negative_i64_and_i128`、`read_register_vector_retries_strings`、`review17_hex_machine_integer_width`；
- 三个中文命名测试：`寄存器解引用与向量单项符号索引必须精确过滤`、`宽位转换在合并前后保留数值`、`合并后单态化不得采用任意默认值`。

适用提交：6819246 及其后的 C1–C4 合并（47e0cfc、677d21f、6809968、e828b0b），合并后全量为 626 通过、12 失败，失败集合与基线逐个相同。根因尚未调查；改动这些测试之前不应把它们算作新改动造成的回归。


## 守卫域可乘不等于片段／完整模型可拼接（2026-11-06）

适用 edee95d 加 ISLA_ENUM_COMPONENTS=1 诊断。现行 count 的 `counted_classes` 是上下文守卫赋值的完整叶子数；class_cap=1 仅保留每类一个片段见证，不能据此取得完整片段域。代码见 `executor/merge_enumeration.rs` 两级循环；新增诊断使用现成投影，不修改类计数。

在 Sv39 LOAD、Sv48 LOAD、Sv48 STORE 中，把原断言、展开的守卫／ITE 和自由输入位全部纳入时，每路径均连成一个分量。暂不纳入原断言的候选图可拆为多个组，但 Sv48 两场景各有 6 条路径的守卫边际域乘积大于实际类数，并有原 Z3 对具体缺失组合返回 UNSAT；STORE 本轮全部两两／全组抽样仍为 SAT，证实抽样不足以独立证明可乘。Sv39 全部 20 条路径乘积相等，可用完整有限集合基数证明这些固定路径的守卫域可乘；不外推到完整片段或处理器状态。

现有 sample v1 的 `SamplePath::materialize` 每类依据同一求解模型重建读写地址／数据、后态寄存器和结构化结果；`src/isarch/samples.rs::isa_state` 也以同类前态为依据。只替换守卫／片段而沿用另一类的完整状态，缺少正确性依据。详细数值、哈希、样本规模与设计见 [枚举说明](path_merge_call_support/enumeration.md) 和 [机器记录](path_merge_call_support/component-results.json)。


## F13：12 项既有失败的诊断与修正（41e231d 基线）

先逐项复现红测，再修正测试。12 项均为 **A（测试与现行设计不一致）**；B（合并实现错误）0 项，C（环境限制）0 项。首次失败提交统一为 `dc7644909bb13c714d250576ddfa60a52e794289`：其父 `e6f9d24d8d7705584de53dfd556c2c869dea27f3` 的 12 项逐个通过，该提交的 12 项逐个失败。用 `git archive` 导出历史源码、同一依赖锁与 Z3 环境实跑，未切换或修改 git 状态。历史快照只加独立 `[workspace]` 并补齐源码引用的 Sail 测试文件。日志在 `output/f13/history/{e6f9d24,dc76449}/`，逐项结果在 `output/f13/history/results.json`；当前基线红测在 `output/f13/diagnosis/`。此前 `6819246` 基线已有同一失败集合（见上节），不是 F3–F12 枚举工作引入。

设计依据为 `git show dc76449`：撤回 REG_DEREF 和具体寄存器向量选择中的 `_TLB` 过滤；`Op::Unsigned(n)` / `Op::Signed(n)` 的 n 是**目标**机器整数位宽，当前合同仅接受 64，而非源位向量宽度。`unsupported target width ... 65` 是解释器主动返回的 Type，不是 Z3 位宽限制。源 65/128/129 位输入仍须检查数值、范围和溢出。

| 测试（省略 executor::tests） | 分类 | 根因及处理 | 测试原引入提交 |
|---|---|---|---|
| boundary_regression_tests::寄存器解引用与向量单项符号索引必须精确过滤 | A | 旧期望过滤 `_TLB`；改为检验解引用、单候选向量均保留读写事件，并改名为“必须保留事件”。标量／合流过滤测试保留。 | 985e0a9 |
| review12_tests::internal_vector_init_after_merge | A | Unsigned(8) 在初始化前即 Type；目标改64，仍检查两条合法长度路径。 | 6dee70f |
| review12_tests::special_primop_retry_counts_call_once | A | Unsigned(1) 在重试前即 Type；目标改64，保留两种特殊调用及深度检查。 | 6dee70f |
| review14_tests::internal_vector_update_retries_merged_index | A | Unsigned(8) 使索引未形成；目标改64，保留合并开关与更新检查。 | 92fa4b8 |
| review14_tests::read_register_vector_retries_strings | A | Unsigned(8) 使读取前即失败；目标改64，保留字符串候选与合并开关。 | 92fa4b8 |
| review13_tests::monomorphize_machine_integer_after_merge_does_not_crash | A | Unsigned(8) 返回普通 Err，并非 panic；目标改64，仍检查单态化成功。 | 2555479 |
| review13_tests::machine_integer_models_preserve_negative_i64_and_i128 | A | I64 分支误用 Signed(8)；目标改64，保留 I128 以及 -128、-1 断言。 | 2555479 |
| review17_tests::review17_hex_machine_integer_width | A | Signed(8) 未进入格式化；目标改64，检查两个完整64位负数的十六进制结果。 | 6696872 |
| review21_tests::review21_merged_overflow_path | A | 误把源65/128/129传作目标；改64，仍逐项要求1正常＋1 Overflow，不接受 Type。 | 97e2b66 |
| review8_tests::adversarial_merge_machine_index_width | A | Unsigned(8) 未进入向量更新；目标改64，保留两种索引与合并开关。 | aab36f6 |
| review26_tests::合并后单态化不得采用任意默认值 | A | I64 分支误用 Unsigned(8)；目标改64，Bits/I128 与候选值1、2检查保留。 | 0ed2061 |
| review20_tests::宽位转换在合并前后保留数值 | A | wide_conversion 将源宽度误作目标；目标改64，源64/65/128/129测试矩阵保留。 | 2a995ea |

验收（先红后绿）：基线12项逐个失败，修正后12项逐个通过（`output/f13/fixed/results.json`）。本轮仅修改测试和本文档；生产执行器、枚举器与样本实现均未改动，没有删测试或新增 ignore。

- `cargo test -p isla-lib --offline --features smt-thread-interrupt --target-dir target_f8 -j4`：**739 通过、0 失败、6 忽略**；另有集成测试2通过、文档测试3通过。整条命令27.55秒，日志 `output/f13/full-test.log`。原12项已全部处理，无剩余失败或环境限制。
- 重建 `target_f8/release/isarch` 后，F9 原配置 Sv39 STORE（`-T 64`、枚举线程4、class_cap=512/path_cap=256）72.08秒退出0：**20路径、70类、4444组合**，逐路径和逐类计数均与F9一致；各分区类/组合数之和等于路径总数，每路径无重复守卫赋值。此比较不包含跨进程符号编号或代表值。明细见 `output/f13/acceptance/regression.json`，命令与配置同目录。
- `make solve-MRET`（独立 `output/f13/mret` 目录，`-f scripts/run.mk -o build-isarch` 复用本轮显式 target_f8 构建，`-T 64`）：2.42秒退出0，**4用例**。汇总与F12完全相同，仍为 `partial` / `unfinished-paths=1`（Poison 路径的既有现象），不是全路径完成；详见 `output/f13/mret/regression.json`。
- 已运行 `cargo fmt --all` 和 `git diff --check`。全部新增日志、缓存、历史快照及构建产物位于 `/data1`，无 git 写操作。

## 枚举与内存分支合流接口（2026-11-07）

- 合流基线为 `fff25fa` 与 `4d085b14`。完成路径的枚举与完整样本必须在 `src/isarch/exec.rs` 的编码候选筛选、有限域代表值钉选之前执行；新版结果收集器随后保留完整前后态及同一模型的具体返回值。`LocalFrame::new_call` 已同时复制寄存器、内存、预算、路径身份、纯定义区间和合并记录，可直接承载 ExecuteAs 续执行。
- 新版 SMT 在入口显式配置策略；枚举的固定种子应复用同一已配置策略，执行器和预测器不能另行配置 Qfaufbv。单独运行测试时也须显式初始化，不能依赖其他测试先运行。
- 混合位串作为内存地址时，区域重试必须先通过 `replace_mixed_bits` 得到完整地址的符号表达式，不能把某个拼接片段当作整个地址计算区域边界；其他消费者继续沿用各自原有操作数协议。
- 固定 ecfg3 的 Sv39 LOAD 新旧均728条；对方 `280ef32` 加入 `fcsr` 后，完整 samples v1 增加前态、后态、展示三个字段。其余原始字节一致，但完整文件 SHA 不同。原始 `4d085b14` 与合并版还均复现 MRET 在 qfaufbv 下译码 Poison、default 下4条的行为。证据与验收边界见 [合流状态](enum_on_memory_merge/status.md)。

## judge 与 J1 共用前态绑定（2026-11-07）

- `samples.rs` 的 `bind()` 只绑定前态寄存器、活动读取与 `pre_memory`，并检查可满足性；输入期望由原 `check()` 独立核对。judge 在事务中使用同一模型具体化输出，回滚后再以完整生成样本调用 `check()`，复用 J1 的后态取反检查。
- 规范守卫向量按 `guard_order` 的父链前序输出；非活动守卫恒记 false。唯一性反例只包含当前活动守卫的取反析取；比较全部裸守卫会被未执行分支中的自由读值误导。DFS 与 judge 共用归一化函数，相关红绿测试覆盖了此边界。详情见 [judge 说明](path_merge_call_support/judge-mode.md)。


## M0 完成路径检查点与常驻判定（2026-11-08）

- `smt.rs::checkpoint()` 保存轨迹和 `next_var`；`Solver::from_checkpoint()` 在新 Context 重放轨迹后恢复 `next_var`，可继续创建绑定所需的符号，不需要改 SMT 恢复机制。它没有保存 Z3 的学习状态，不能从耗时相同推导语义等价。
- `src/isarch/exec.rs` 的完成路径样本收集点位于有限域代表值钉选、编码筛选之前，适合保存检查点及 SamplePath；ExecuteAs 中间返回继续走原续执行，不作为终态保存。
- `SampleChecker::judge_only()` 直接复用 `SamplePath::judge()`；后者已经包含前态绑定、规范守卫和后态唯一性检查，无需先用输入期望跑 `check()`。J1 原入口保持独立。
- Sv39 STORE 的常驻原型在 32/1 线程下，380 个 corpus entry 与 1000 个变异体的完整 judge JSON 对照差异为 0，三个负对照均零接纳；这是本批范围的恢复等价证据。完整对照和测量详见 [M0 记录](path_merge_call_support/fuzz-m0.md)。


## fuzz 快档的静态事实与并行判定（2026-11-08）

- 规范守卫由输入确定，只能证明单条合并路径内的类唯一，不能据此推出不同完成路径互斥。`SampleChecker` 的重复接纳检查仍有必要；本轮快档扫描全部路径，没有凭样本标签提前停止。
- 活动内存读取的值能作为已知输入，前提是读取地址与活动条件也由完整前态决定；未活动读取的自由值不能直接记为已知。`sample_fast.rs` 在当前 DefineConst 和访存记录上分析条件依赖，结合当前路径约束证明充分条件。后态证明同时覆盖 result、后置寄存器、活动条件、地址、数据及触碰范围；证明不完整时调用原 judge。旧精确计数的守卫投影证明不直接代替后态证明。
- 对完整、无冲突字节的前态，原 bind 的逐字节析取可等价改为“候选基址＋整段读取数据”等式；所有字节必须存在，并保留 u64 地址回绕。已有 `check_sat_with` 能承载这种不创建定义的查询，不必复制完整事务符号表；快档测试核对了查询不改原路径定义／断言。
- 本场景官方 Z3 `1fd1d3613` 的并发绑定实测访问同一全局符号表锁；Context 创建只在启动发生。认证档每输入全线程等待，并把 serde 小片段直接写 File，后态证明与写出在唯一接纳路径上限制墙钟扩展。按输入排队并行、先整行序列化写出，均无需改变 Sail 语义。具体耗时和适用范围见 [第 1 步](path_merge_call_support/fuzz-step1.md)，不把此处测量外推到其他 Z3 构建或场景。


## fuzz 正式入口与历史记录回放（2026-11-08）

- `fuzz` 与 `solve-state` 共用匹配分支及探索参数，完成路径仍用 `ResidentPath`；直接复用 `SamplePath::judge/classify`，无需第二套判定器。认证与快档在线程内共用一次恢复的求解器。
- P1b 的变异记录不包含新读取填值与最终读取范围，精确回放还需 `judge-batches.json` 指向的原始 samples v1。历史父编号只作来源，当前 corpus entry 按认证后的路径／规范守卫类映射；不要直接拿旧文件编号索引新 corpus。四场景共 5000 条回放已逐字节核对输入。
- 规范守卫向量是稳定坐标；将 judged 的进程内编号换为向量下标并同步 assignment，可保持 v1 结构及跨进程字节稳定。本次四场景两轮共 60 个产物逐字节相同；详细范围与限制见 [第 2 步](path_merge_call_support/fuzz-step2.md)。

## 2026-11-08 fuzz 第 3 步的可复用接口

- `executor::merge_record` 已有 `guard_order`、`context`、`model_guards`；约束使用父链活动条件与原守卫的合取，读取规范向量复用打包接口。不要把非活动守卫的原始值当作类身份。
- 枚举器的 `Support::collect` 可按位展开 `DefineConst`，并保守处理未证明可逐位传播的运算；路径引导变异直接复用它，沿断言扩展相关输入位。已调整可见性，没有复制依赖算法。
- `SamplePath::materialize` 在同一模型中重算活动读取、动态地址、前态字节及后态。PTE 指向变化后应复用它生成输入，再调用已有 classify/judge，不能直接沿用父 corpus entry 的读取地址或后态。
- `Trace::to_vec()` 是逆执行顺序，DAG 导出需反向遍历；`write_events_in_context` 可复用原定义输出器及类型推断，保存原始 Def 次序。格式与限制见 [DAG 导出](path_merge_call_support/fuzz-dag-export.md)，实验见 [第 3 步](path_merge_call_support/fuzz-step3.md)。


## fuzz 并行生成与硬件进程管理（2026-11-08）

- `PathMutator` 的排重历史按目标规范守卫向量分离。批内先按编号预约目标，再把相同目标送到同一个队列，可以并行处理不同目标，同时保留线程数无关的输出；300 个跨批次输入已验证。
- 逐位随机极性选择的实际 Z3 查询占生成主要成本。相邻位组成桶，先证明整桶固定，再复用具体值，可减少被约束高位的逐位查询；不能直接采用未证明唯一的任意求解模型。
- 既有 `run_probe` 会把 emu 放进独立会话。只 kill Python 所在进程组不能清理 emu；worker 必须跟踪这些会话并清理 fork 后代。Rust 的父进程退出信号、Python 子进程收养及两层超时共同覆盖本轮取消与超时场景。
- `paging_fuzz.MismatchTable` 已负责调用窄规则；薄入口直接复用它，无需在 Rust 复制 PTE 条件。完整测量、适用范围与验收见 [第 4 步](path_merge_call_support/fuzz-step4.md)。

## fuzz 的字段覆盖、评分与确定性导出

- `src/isarch/fuzz/feedback.rs` 的 `CoverageFeedback` 使用实际 `ClassIdentity`、PTE 层级、字段和桶作为覆盖键；不一致签名使用实际目标类、字段及阶段。规则命中只绑定具体实例，同一签名后来出现未归类实例时仍可构成新颖性。
- `tools/fuzz/value_features.py` 直接复用已有 `paging_fuzz.Coverage` 和标准分页解码器，不在 Rust 重写 PTE 或 PPN 分桶。其字段范围数量是桶数上界，不能当成逐类可达桶总数。
- `campaign.rs` 在整批生成、认证及三方结果收齐后，按编号提交反馈和 corpus；调度次数仍用批次开始时的评分提交，再更新下一批评分。新 corpus entry 的身份是完整类身份与本轮输入标识，父引用单独保存，不以兼容类号为身份。
- fuzz 的 DAG 文件接口从版本 2 起把守卫 `record_id` 规范化为 `coordinate`；原始 SMT 定义及通用 `SamplePath::export_dag` 的版本 1 接口不变。仅内部追加编号受线程顺序影响时，不应改写原始表达式或定义顺序来获得确定性。

## 枚举符号前态与固定编码译码

- `[symbolic_registers.<name>].allowed` 的解析在 `isla-lib/src/config.rs::get_symbolic_registers`，成员类型核对及集合约束在 `src/isarch/target.rs::Target::apply_symbolic_csrs_to_registers`。它复用 `setup_pre_state` 已建立的符号，并通过 `EnumMember::from_name` 和 `smt_value` 构造成员等式的析取；执行寄存器与输出前态共用同一值。不在 `reg_list` 的声明仍通过已有 `symbolic` 抽象建立。
- 固定机器字的译码使用独立求解器，不能直接读执行求解器的符号寄存器。`src/isarch/exec.rs::decode_register_bindings` 对枚举允许集合显式取首项作为具体译码上下文，执行时保留完整集合。不能用同名 `registers.defaults` 或 `--prestate` 补译码值，这两种冲突仍报错。需选择能译出目标指令的首项；没有声明集合时沿用既有译码环境。
- 枚举类型成员必须按寄存器的 `Ty::Enum` 与 `IRTypeInfo.enums` 核对，仅在符号表里找到名字不足以证明它属于该枚举。配置的 `allowed` 与位约束互斥；空集合、重复或成员类型错误均拒绝。

## E2 符号前态闭环接线（2026-11-08）

- 只读 `replay_symbolic_prestate` 已有 `scenario_inputs/scenario_profile/bound_template`，分别选择完整 E2 导出、声明四场景 U/S 与 SUM/MXR 域、拒绝错配模板；worker 继续调用 `paging_replay.platform_case` 即可沿用 MPRV+MPP 入口，无需另写分页或汇编逻辑。
- E0 的 M1/M2/M5 记录绑定原父类和前态，不能直接拿到 E2 目录回放。应复用 `paging_fuzz.mutate` 从 E2 corpus 重新生成记录，再由当前模型认证。
- 原 `PathMutator` 的形态 A 仅挑位向量字段，形态 B 放开枚举则直接终止；放开特权枚举前态时需补有限枚举取值选择。枚举成员沿用 `EnumMember` 和 `shared.type_info.enums`，逐个候选做 SAT 查询，才能同时保留允许集合、目标守卫和确定性。实现与验收见 [第 7 步](path_merge_call_support/fuzz-step7.md)。

## fuzz 叶 PPN 软偏好与对照输入语义（2026-11-08）

- 叶 PPN 偏好须先只针对目标类检查可满足性，再加入父值绑定和历史排重；否则会把父 corpus entry 的超宽固定值或排重冲突误记成类要求。生成时条件开放叶高位，非叶仍复用原父值绑定。
- 当前分页 LOAD/STORE 中参与守卫判定的 64 位读取对应 PTE，普通数据读取只进入结果；复用已有按位依赖即可构造叶高位偏好。此结论不推广到任意程序。
- `SamplePath::bind` 只约束活动读取的初始内存；写入但不读取的初始字节在认证输出中可以为 null。M5 对照会初始化这些字节，不能以全 pre_memory 字节表示不同判定其语义失效；须由同一输入认证并严格核对实际读取值。详见 [第 8 步](path_merge_call_support/fuzz-step8.md)。

## 通用符号指令探索与符号重试路径号（2026-11-08）

- x1/x2 固定的根因是探索脚本从旧 `done.json` 继承 `--instruction-bits`。脚本现已显式构造纯 `--clause=LOAD/STORE` 命令，不再读取旧命令或注入 x1 配置；`setup_pre_state` 原生提供 x1–x31 的全量符号初态，指令字段由 `symbolic_args_from_types` 自由符号化。路径合并配合每类 32 个样本，实测 LOAD 的 rs1/rd、STORE 的 rs1/rs2 均覆盖全部 32 个编号；细分数据与验收失败原因见 [S1](path_merge_call_support/fuzz-seq-s1.md)。
- `symbolic_length::fork_symbolic_value` 枚举候选由 Z3 原生模型求解产生。按用户 2026-11-08 决策，严禁加入 `ordered_symbolic_retries` 这类逐位强制最小值的求解偏好，求解必须保持原生无偏；跨探索进程若有路径号差异应由标准判定语义处理，不人为干预求解器候选顺序。详见 [S1](path_merge_call_support/fuzz-seq-s1.md)。
- **$x0$ 架构级建模**：RISC-V 规范中 $x0 \equiv 0$。在 `regs.sail` 中将 `GPRs` 改为 31 维向量，移除 `register x0`。读 $x0$ 恒返回 0（`zero_reg`），写 $x0$ 直接丢弃（`()`）；$x1..x31$ 初态保持 100% 自由符号化。消除了动态符号寄存器索引读写 $x0$ 时因未约束变量导致的后态非唯一性拒绝。
- **CLINT 中断 CSR 初态**：在执行涉及定时器分发（`clint_dispatch`）的代码路径时，Sail 会修改 `mip[MTI]`。若 `mip` 等中断控制 CSR 未在 `isa.toml` 的 `[registers.defaults]` 中给定初态，高位未约束比特在求解后态唯一性取反时会被 Z3 赋予不同模型从而拒绝。在 TOML 中提供 `mip`、`mie`、`mtime` 等基础初值可保证后态确定性。


## 2026-11-09 执行帧 CoW 的回调隔离

冻结／恢复以外，LocalFrame::clone 与 new_call 也会复制内存；有状态 &self 回调必须在这四个入口隔离。默认关闭未知回调的共享，SeqMemory／ImmutablePageTables 显式确认纯读取。Clone 必须独立复制路径私有状态。详见 [实现与测试](cow-local-frame/status.md)。

## 模型异常终态过滤的收集边界（2026-11-17 独立候选）

适用本工作树 96c41a82 加本轮未提交改动。`Run::Finished` 的 `frame.get_exception()` 可在见证查询及 `ResidentPath` 保存前识别 Sail 异常；`ExecError` 不走此过滤。缓存 `SamplePath.result` 保存异常值，配合 `Terminal::SailException` 可重用同一构造子匹配策略。筛选缓存路径必须同时筛选 facts 与当前路径签名；原始 manifest 保留来源记录，不能用原始路径签名断言筛选后的路径数。见 [状态](model_exception_filter_20261117/status.md)。


## 2026-11-18：区域候选和诊断统一从显式配置读取

适用a286b00c＋dbfc6e70工作目录整合＋未提交segdedup-flags迁移：16项新增功能／诊断使用config::RegionOptions，TOML在[execution_limits.region_options]，isarch CLI逐字段覆盖，initialize_architecture在创建共享状态前冻结配置；求解热路径只读该配置，不读环境变量。4项新增测试内部通信仍保留。区域111／去重义务14／查询32通过；PMP=2本机310秒未进入resident，不能继承历史后态PASS。[状态](segdedup_flags_20261117/status.md)。

## 2026-11-18：execution_limits 配置分组迁移候选

适用本工作树 fe2c9e08 加本轮未提交差异。配置只保留 solver 与 path_merge 两个新增分组；RegionOptions 继续作为进程冻结的运行时快照，已不是TOML配置表。局部规则统一到 path_merge.regions，显式kind区分limit_filter/branch_limit/fork_limit/merge_policy；with_config仍先应用筛选范围并清除预置预算，再应用本配置的覆盖，策略编号仍按merge_policy子序列计数。默认运行时预算8192不变。 8192 是该冻结版本的缺省值。0c985a9f 经 220d30c1 进入后续版本，省略 `step_budget` 即不限。78份现存workaround及混合规则转换后运行时策略逐项一致；树外实际配置尚未应用补丁，不转署正式主线。[状态](config_layout_20261118/status.md)。


## 2026-11-18：无 SMT 字段合入统一配置布局

适用 perf/nosmt-memory-20261118 合入 ae8db4b3 后的候选。四字段 no_smt、skip_branch_checks、skip_bool_proofs、no_smt_keep_bool_proofs 只在 execution_limits.solver，RegionOptions::from_config 同时构造执行器与主入口的求解器快照；无旧表或别名。自动文本合并不会补全快照初始化和主入口读取，需要显式迁移。配置66、区域121/5忽略、去重义务18、共享历史5等限定回归通过；默认ITYPE与ae8db4b3基线48945字节相同，本机30秒LOAD真实check0、72候选全部uncertified。限时124、无缓存manifest或完整DAG，不移署旧PMP=2语义结论。父仓库报告：agents/fuzz_strategy_20261112/exp/fullsym-timeout/iter/result.md「无 SMT 与内存修复并入新配置结构」。

## 2026-11-18：Sail 异常在抛出处终止路径

Sail IR 先设置 `current_exception`，再用 `have_exception = true` 生效。执行器在第二次写入后用配置的完整构造子名匹配，直接返回 `Run::Dead`。普通执行结束，区域的直线与循环臂事务都复用 `commit_dead_transaction`。

区域对静态终止调用继续使用完整 CFG 判断。确认路径只能到达匹配构造子写入与异常标志写入的连续序列，或到达已证明的终止调用时，才执行该调用。显式 `exit match` 仍形成单独的拒绝。终态收集和旧缓存回读使用同一构造子匹配，现场诊断另记推演臂和普通路径。

## 2026-11-18：Sail match 失败在退出指令处丢弃

Sail IR 的 `exit match` 由解析器标记为 `ExitCause::MatchFailure`。`filter_match_failures` 分派在普通错误／区域拒绝之前，沿用抛出模型异常的计数、诊断和 `Run::Dead`。终止调用的静态准入识别同一退出类型。普通 `exit` 和断言仍使用各自的类型。

## 2026-11-18：共用 Jump 可以读取符号包装后的布尔恒值

适用 fc7cc763 的 fold-const 候选。`Solver::structural_bool` 虽定义于 `smt/no_smt.rs`，本身不检查 no_smt 模式，也不调用 SMT check 或使用路径前提/模型；普通SMT、defer及无SMT均可用。Jump 对已求值 `Val::Symbolic` 在执行限制决策前读取此接口，Some转Bool即可复用既有单臂跳转和追踪；None保留原符号判定。不得重跑可能记录读取的IR表达式。五种独立进程模式的恒真/恒假/未知测试通过，具体Bool原路径无需修改。生产实现无模型名或位置特判，也无新增 no_smt/skip_* 分叉。无SMT仍使用Z3 AST构造/化简，局部结构证明不改变整路径未认证标记。

性能不由局部剪枝数推出：五分钟LOAD已定位解包叶子归零，但正常终态685→128；待本轮全部结果收尾后以任务报告为准，当前不建议启用默认。

## 2026-11-12 Rust testcase 的内存初始化与 PTE 地址

`Sample` 不携带 PTE 地址或访问角色；只有带类型的寄存器和逐字节前后内存。L1 复用 `target::RiscvPte`，从 SATP、有效地址和实际内存足迹做最小遍历恢复 PTE 地址，期望结果直接取样本。20 份真实 LOAD/STORE、Sv39/Sv48 金标准与旧实现一致。

XiangShan a13efc87 能从 ELF 装入低地址数据段（两地址探针 3/3 GOOD），但高地址 `0x501e4000000` 会把初始映像长度扩展到约 5 TiB，带 diff 的独立探针在 30 秒内未进入执行，旧逐字写入约 2.49 秒 GOOD。源码的 `init_goldenmem` 经 `MmapMemory::clone` 调用 `nonzero_large_memcpy` 扫描映像区间，可解释初始化开销；准确停点未剖析。L1 因此固定采用代码窗口内的数据表和单个循环写内存；最终高地址对照恢复 agree。证据及边界见 [实施报告](rust_testcase_20261112/report-codex-1.md) 和 [探针](../probe/result.md)。

## 2026-11-12 Rust 差分执行与 NEMU 观察起点

差分执行默认已迁到 Rust，Python worker 保留为显式备份。L1 的 PTE 地址与 RiscvPte 足够表达三方规则所需证据，不必移植完整 pt_decode；264 份历史结果逐字段一致。serde_json 的 preserve_order 可能由依赖启用，平台关联及精确键必须用递归排序的 canonical_json，不能假定 Map 默认排序。

NEMU 观察器仅在 regcpy/guided_exec 检查 payload PC 会漏掉批内起点：真实旧 ELF 的同步 PC 从 0x80000130 跨过 payload 0x80000148 到 trap_handler 0x80000168，XS 到 GOOD 却无独立 trace。修订适配器在 difftest_exec 批内逐条检查，保持同样的指令执行；反例、原失败样本和最终 30 份对照均通过。远端观察器还必须避免本机绝对 DT_NEEDED，使用 basename NEMU 依赖及 $ORIGIN。范围、版本和证据见 [L2/L3 报告](rust_testcase_20261112/report-codex-l2l3.md)。

## 2026-11-12 Rust 远端差分统一使用 scheduler

现行远端已取消自写 SSH、remote.sh 和宿主槽位。Rust 通过 scheduler 显式 command-task 声明命令、核数、输入与环境；连接、QoS、外部负载/预留、监督、取消和产物生命周期由已有设施负责。完整日志和 NEMU 追踪必须用 manage_data fetch 取得，实时尾部不能用于完整分类，取数后节点产物保留。通用任务扩展显式分支保持原 isarch/Make 路径；快速退出也须补最后一次日志读取。新实现本机/4090 各10份全一致，历史264份一致；细节和共享仓库边界见 [现行报告](rust_testcase_20261112/report-codex-l2l3.md)。
