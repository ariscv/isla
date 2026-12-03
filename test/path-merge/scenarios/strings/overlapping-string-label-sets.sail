// --- TOML
// title = "外层两臂的标签集合分别是 {b,c} 和 {c,d}"
// intent = "四个叶子依次取 b、c、c、d。共同出口只比较一次标签，得到 0、1、1、2。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "按 x、y 选择字符串 b、c 或 d，两个 c 取同一值，四个输入共用一个出口。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b01" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b10" }, accesses = [] },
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

function project_label(label : string) -> bits(2) =
  if label == "b" then 0b00 else if label == "c" then 0b01 else 0b10 // @fork choose-label-b @fork choose-label-b-2

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let label = if x == 0b0 then { // @fork choose-label-x
    if y == 0b0 then "b" else "c" // @fork choose-y-b0
  } else {
    if y == 0b0 then "c" else "d" // @fork choose-y-b0-2
  };
  out_value = project_label(label); // @join resume-out-value-project-label
  out_value == (and_vec(x, y) @ xor_vec(x, y))
}
