// --- TOML
// title = "只在外层一臂再分叉"
// intent = "x=0 直接返回 0，x=1 时由 y 选择 0 或 1，结果为 x & y。内层两条边和外层三个叶各自共享后继。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// must_merge = "外层跳过内层时直接给出零。"
// status = "ready"
// loop_entries = [{ function = "inner_result", arg = 0, values = [1] }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b1" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_result_value", off = [[[0, 0], [0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
//   { probe = "inner_result", off = [[[1, 0]], [[1, 1]]], merged = [[[1, 0], [1, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function inner_result(arm : bits(1), value : bits(1)) -> bits(1) = value

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let result_value = if x == 0b0 then 0b0 else { // @fork choose-result-value-x
    let value = if y == 0b0 then 0b0 else 0b1; // @fork choose-value-y
    inner_result(0b1, value) // @join resume-inner-result-b1
  };
  write_result_value(result_value); // @join resume-write-result-value-result-value
  out_value == and_vec(x, y)
}
