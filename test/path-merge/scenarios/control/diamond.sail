// --- TOML
// title = "单菱形的共同后继"
// intent = "两臂先给出 1−x，公共尾段取反写回 x。关闭合并时取反两次，合并后一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "共同后继只需要被选择的一位。"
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

function write_result_value(value : bits(1)) -> unit = { out_value = not_vec(value) }

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v = if x == 0b0 then 0b1 else 0b0;
  write_result_value(v);
  out_value == x
}
