// --- TOML
// sequential_ram = true
// title = "两次迭代的循环里任一次可提前返回"
// intent = "先查第 0 位，再查第 1 位。命中即返回轮号加一，未命中的轮次各写一字节，三个正常出口共用一次写回。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// must_merge = "第 0 次、第 1 次提前返回与正常结束三种出口汇合；已提交的写事件带守卫。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x4000", bytes = 1, data = "0xaa" }, { operation = "write", address = "0x4001", bytes = 1, data = "0xaa" }] },
//   { input = [1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [2], values = { out_value = "#b10" }, accesses = [{ operation = "write", address = "0x4000", bytes = 1, data = "0xaa" }] },
//   { input = [3], values = { out_value = "#b01" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_result_value", off = [[[1], [3]], [[2]], [[0]]], merged = [["*"]] },
//   { probe = "probe_join_loop_fallthrough", off = [[[0]]], merged = [[[0]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : forall 'n, 'n == 1. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
register path_x : bits(2)
register out_value : bits(2)

function probe_join_loop_fallthrough() -> unit = ()

function write2(x : bits(2)) -> bits(2) = {
  foreach (i from 0 to 1) {
    if x[i] == bitone then return get_slice_int(2, i + 1, 0); // @fork choose-x-i
    let _ = store((), 64, 0x0000000000004000 + get_slice_int(64, i, 0), 1, 0xAA);
    ()
  };
  probe_join_loop_fallthrough();
  0b00
}

function write_result_value(value : bits(2)) -> unit = { out_value = value }

function prop(x : bits(2)) -> bool = {
  path_x = x;
  write_result_value(write2(x));
  out_value == (if x[0] == bitone then 0b01 else if x[1] == bitone then 0b10 else 0b00) // @fork choose-out-value-x @fork choose-out-value-x-2 @join resume-out-value-x
}
