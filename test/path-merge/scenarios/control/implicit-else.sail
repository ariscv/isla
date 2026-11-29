// --- TOML
// title = "单臂赋值"
// intent = "局部值起初为 0，仅 x=1 时改为 1，所以写回 x。两条控制流共用一次写回。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "按 x 选取入口值或赋值后的结果。"
// status = "ready"
// tail_function = "write_result_value"
// tail_function_calls = { off = 2, merged = 1 }
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1], values = { out_value = "#b1" }, accesses = [] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function prop(x : bits(1)) -> bool = {
  path_x = x;
  var v = 0b0;
  if x == 0b1 then v = 0b1;
  write_result_value(v);
  out_value == x
}
