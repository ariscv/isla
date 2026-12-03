// --- TOML
// title = "四个片段按兼容性汇合"
// intent = "x 选高位，y 选 left 或 right 并投影为低位。四个叶片段共用一次拼接。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "带守卫的字符串由 y 选择，结果高位由 x 选择，四个输入共用一条路径。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b10" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b11" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "project_label", off = [[[0, 0]], [[0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(2)

function project_label(high : bits(1), label : string) -> bits(2) =
  high @ (if label == "left" then 0b0 else 0b1) // @fork choose-high-label @join resume-high-label

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  var label : string = "init";
  let high : bits(1) = if x == 0b0 then { // @fork choose-high-x
    label = if y == 0b0 then "left" else "right"; // @fork choose-label-y @join resume-label-y
    0b0
  } else {
    label = if y == 0b0 then "left" else "right"; // @fork choose-label-y-2 @join resume-label-y-2
    0b1
  };
  out_value = project_label(high, label); // @join resume-out-value-project-label
  out_value == (x @ y)
}
