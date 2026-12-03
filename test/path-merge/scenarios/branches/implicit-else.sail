// --- TOML
// title = "单臂赋值"
// intent = "局部值起初为 0，仅 x=1 时改为 1，所以写回 x。两条控制流共用一次写回。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "按 x 选取入口值或赋值后的结果。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1], values = { out_value = "#b1" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_taken_arm", off = [[[1]]], merged = [[[1]]] },
//   { probe = "write_result_value", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function probe_join_taken_arm() -> unit = ()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  var v = 0b0;
  if x == 0b1 then { probe_join_taken_arm(); v = 0b1 }; // @fork choose-x-b1
  write_result_value(v); // @join resume-write-result-value-v
  out_value == x
}
