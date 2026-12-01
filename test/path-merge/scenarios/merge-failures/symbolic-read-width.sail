// --- TOML
// title = "活臂读取一或两字节"
// intent = "读宽由 y 选择，按小端读取。扩宽为 16 位后取低八位，两种宽度的读取事件不同。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// sequential_ram = true
// expect_rejections = [{ reason = "RetryOperand", subreason = "ReadWidth", count = 0 }, { reason = "UnknownDeferredMode", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00" }, accesses = [{ address = "0x1000", bytes = 2, data = "0xb2a1", operation = "write" }] },
//   { input = [0, 1], values = { out_value = "#x00" }, accesses = [{ address = "0x1000", bytes = 2, data = "0xb2a1", operation = "write" }] },
//   { input = [1, 0], values = { out_value = "#xa1" }, accesses = [{ address = "0x1000", bytes = 2, data = "0xb2a1", operation = "write" }, { address = "0x1000", bytes = 1, data = "0xa1", operation = "read" }] },
//   { input = [1, 1], values = { out_value = "#xa1" }, accesses = [{ address = "0x1000", bytes = 2, data = "0xb2a1", operation = "write" }, { address = "0x1000", bytes = 2, data = "0xb2a1", operation = "read" }] },
// ]
// join_probes = [
//   { probe = "probe_after_operand", off = [[[1, 0]], [[1, 1]]], merged = [[[1, 0], [1, 1]]] },
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
// ]
// [[capability_xfails]]
// mode = "recursive"
// checks = { "join_probes.probe_after_operand" = { reason = "一与二字节读取后分别执行扩展，外层续接已共享。", groups = [[[1, 0]], [[1, 1]]] } }
// [[capability_xfails]]
// mode = "flat"
// checks = { "join_probes.probe_after_operand" = { reason = "一与二字节读取后分别执行扩展，外层续接已共享。", groups = [[[1, 0]], [[1, 1]]] } }
// ---
// 此前用于检验宽度消费点是否拒绝。读宽由守卫决定，两套配置都须在续接前汇合。
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

val store = {c: "platform_write_mem"} : forall 'n, 'n in {0, 1, 2}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
val load = {c: "platform_read_mem"} : forall 'n, 'n in {1, 2}. (unit, int, bits(64), int('n)) -> bits(8 * 'n)

function probe_after_operand() -> unit = ()

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let _ = store((), 64, 0x0000000000001000, 2, 0xB2A1);
  let value = if x == 0b0 then 0x00 else {
    let 'width = if y == 0b0 then 1 else 2;
    let raw = load((), 64, 0x0000000000001000, width);
    probe_after_operand();
    sail_zero_extend(raw, 16)[7 .. 0]
  };
  finish(value)
}
