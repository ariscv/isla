// --- TOML
// title = "五个叶子的三个不同字符串合成一组"
// intent = "x=0、1、2、3 各到一个叶子，4 至 7 同到第五个。一次标签投影分别返回 0、1、0、1、2。"
// inputs = { path_x = 3 }
// expect_paths_unmerged = 5
// expect_paths_merged = 1
// must_merge = "五个叶子的 a、b、c 可按原输入选择。所有八个输入覆盖同一条路径，字符串比较仍能区分三个值。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [2], values = { out_value = "#b00" }, accesses = [] },
//   { input = [3], values = { out_value = "#b01" }, accesses = [] },
//   { input = [4], values = { out_value = "#b10" }, accesses = [] },
//   { input = [5], values = { out_value = "#b10" }, accesses = [] },
//   { input = [6], values = { out_value = "#b10" }, accesses = [] },
//   { input = [7], values = { out_value = "#b10" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "project_label", off = [[[0]], [[1]], [[2]], [[3]], [[4], [5], [6], [7]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(3)
register out_value : bits(2)

function project_label(label : string) -> bits(2) =
  if label == "a" then 0b00 else if label == "b" then 0b01 else 0b10

function prop(x : bits(3)) -> bool = {
  path_x = x;
  let label = if x[2 .. 1] == 0b00 then {
    if x[0 .. 0] == 0b0 then "a" else "b"
  } else {
    if x[2 .. 2] == 0b1 then "c" else if x[0 .. 0] == 0b0 then "a" else "b"
  };
  out_value = project_label(label);
  out_value == (x[2 .. 2] @ and_vec(not_vec(x[2 .. 2]), x[0 .. 0]))
}
