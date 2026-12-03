// --- TOML
// sequential_ram = true
// title = "倒序首笔地址不同的两片保留各自读取"
// intent = "段数与宽度来自同一返回元组，倒序时首段下标随段数改变，表读取仍按各片执行。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// loop_entries = [{ function = "read_table", arg = 0, values = [0, 1, 0] }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x11" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x11" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x22" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x11" }, { operation = "write", address = "0x9008", bytes = 2, data = "0x1111" }] },
//   { input = [1], values = { out_value = "#x11" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x11" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x22" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x22" }, { operation = "write", address = "0x9009", bytes = 1, data = "0x22" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x11" }, { operation = "write", address = "0x9008", bytes = 1, data = "0x11" }] },
// ]
// must_merge = "两个段数各自执行后，带守卫保留逐输入的返回字节、读写地址和数据，并在同一续点合成一条完成路径。"
// join_probes = [
//   { probe = "read_table", off = [[[0]], [[1]], [[1]]], merged = [[[0]], [[1]], [[1]]] },
//   { probe = "probe_join_after_loop", off = [[[0]], [[1]]], merged = [["*"]] },
//   { probe = "probe_join_caller", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val load = {c: "platform_read_mem"} : (unit, int, bits(64), int(1)) -> bits(8)
val store = {c: "platform_write_mem"} : forall 'b, 'b in {1, 2}. (unit, int, bits(64), int('b), bits(8 * 'b)) -> bool
register path_x : bits(1)
register out_value : bits(8)

struct segment_range = { first : int, last : int, step : range(-1, 1) }

function segment_order(n : int) -> segment_range =
  struct { first = n - 1, last = 0, step = 0 - 1 }

function split(x : bits(1)) -> {'n 'b, 'n in {1, 2} & 'b in {1, 2}. (int('n), int('b))} =
  if x == 0b0 then (1, 2) else (2, 1) // @fork choose-x-b0

function read_table(i : int) -> bits(8) =
  load((), 64, if i == 0 then 0x0000000000009000 else 0x0000000000009001, 1)

function probe_join_after_loop() -> unit = ()

function walk(x : bits(1)) -> bits(8) = {
  let ('n, 'bytes) = split(x);
  let order = segment_order('n); // @fork choose-order-segment-order @fork choose-order-segment-order-2 @join resume-order-segment-order
  var i : int = order.first;
  var finished : bool = false;
  var data : bits(8) = 0x00;
  repeat { // @join resume-repeat
    let translated = read_table(i);
    data = translated;
    let _ = store((), 64, 0x0000000000009008 + get_slice_int(64, i, 0), bytes, replicate_bits(translated, bytes));
    if i == order.last then finished = true else i = i + order.step
  } until finished;
  probe_join_after_loop();
  data
}

function probe_join_caller() -> unit = ()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let _ = store((), 64, 0x0000000000009000, 1, 0x11);
  let _ = store((), 64, 0x0000000000009001, 1, 0x22);
  let joined = walk(x);
  probe_join_caller();
  out_value = joined;
  true
}
