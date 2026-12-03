// --- TOML
// title = "臂内提前返回"
// intent = "x=0 提前返回 0，另一臂正常返回 1。pick 的两个出口共享调用方的一次写回。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "返回调用点时两出口都交付一位结果。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1], values = { out_value = "#b1" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_result_value", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

function pick(x : bits(1)) -> bits(1) = {
  if x == 0b0 then return 0b0; // @fork choose-x-b0
  0b1
}

register path_x : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function prop(x : bits(1)) -> bool = {
  path_x = x;
  write_result_value(pick(x));
  out_value == x
}
