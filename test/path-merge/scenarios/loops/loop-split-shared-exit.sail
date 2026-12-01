// --- TOML
// sequential_ram = true
// title = "循环拆片后的提前退出与跨段 RAM 读写"
// intent = "段数由输入低位决定，译址成败由另一位决定。失败提前返回，成功依次读取上段写入并写回。两种段数各有成功与提前失败出口，四个结果共用写回。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// loop_entries = [{ function = "segment_order", arg = 0, values = [1, 2] }]
// must_merge = "两种具体段数与失败出口在共同返回点汇合，按输入保留返回值和 RAM 读写依赖。"
// must_not_merge = "译址分支仍在循环内，成功臂继续读取在该分支前取得的字节，不可按出口活跃性裁剪。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x11" }, accesses = [{ operation = "write", address = "0x9a00", bytes = 1, data = "0x10" }, { operation = "read", address = "0x9a00", bytes = 1, data = "0x10" }, { operation = "write", address = "0x9a00", bytes = 1, data = "0x11" }] },
//   { input = [1], values = { out_value = "#x12" }, accesses = [{ operation = "write", address = "0x9a00", bytes = 1, data = "0x10" }, { operation = "read", address = "0x9a00", bytes = 1, data = "0x10" }, { operation = "write", address = "0x9a00", bytes = 1, data = "0x11" }, { operation = "read", address = "0x9a00", bytes = 1, data = "0x11" }, { operation = "write", address = "0x9a00", bytes = 1, data = "0x12" }] },
//   { input = [2], values = { out_value = "#xff" }, accesses = [{ operation = "write", address = "0x9a00", bytes = 1, data = "0x10" }, { operation = "read", address = "0x9a00", bytes = 1, data = "0x10" }] },
//   { input = [3], values = { out_value = "#xff" }, accesses = [{ operation = "write", address = "0x9a00", bytes = 1, data = "0x10" }, { operation = "read", address = "0x9a00", bytes = 1, data = "0x10" }] },
// ]
// join_probes = [
//   { probe = "probe_join_loop_exit", off = [[[0]], [[1]]], merged = [[[0], [1]]] },
//   { probe = "finish_value", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// [[capability_xfails]]
// mode = "recursive"
// checks = { "join_probes.probe_join_loop_exit" = { reason = "正常回边组在 walk 的循环出口仍按 1／2 轮分别续接，调用方才合并。", groups = [[[0]], [[1]]] } }
// [[capability_xfails]]
// mode = "flat"
// checks = { "join_probes.probe_join_loop_exit" = { reason = "正常回边组在 walk 的循环出口仍按 1／2 轮分别续接，调用方才合并。", groups = [[[0]], [[1]]] } }
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
val load = {c: "platform_read_mem"} : (unit, int, bits(64), int(1)) -> bits(8)
register path_x : bits(2)
register out_value : bits(8)

struct segment_range = { first : int, last : int, step : int }

function segment_order(n : int) -> segment_range =
  struct { first = 0, last = n - 1, step = 1 }

function probe_join_loop_exit() -> unit = ()

function walk(x : bits(2)) -> bits(8) = {
  let addr = 0x0000000000009a00;
  let _ = store((), 64, addr, 1, 0x10);
  let 'n = if x[0] == bitzero then 1 else 2;
  let order = segment_order('n);
  var i : int = order.first;
  var done : bool = false;
  var data : bits(8) = 0x10;
  repeat {
    let translated = load((), 64, addr, 1);
    if x[1] == bitone then return 0xff;
    data = translated + 0x01;
    let _ = store((), 64, addr, 1, data);
    if i == order.last then done = true else i = i + order.step
  } until done;
  probe_join_loop_exit();
  data
}

function finish_value(value : bits(8)) -> bits(8) = value

function prop(x : bits(2)) -> bool = {
  path_x = x;
  out_value = finish_value(walk(x));
  true
}
