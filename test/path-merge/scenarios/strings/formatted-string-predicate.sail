// --- TOML
// title = "按格式化字符串的相等条件分组"
// intent = "只按字符串相等的真假分组。0b01 对应 0xA1，其余三种输入对应 0xB2。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xb2" }, accesses = [] },
//   { input = [1], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [2], values = { out_value = "#xb2" }, accesses = [] },
//   { input = [3], values = { out_value = "#xb2" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[1]], [[0], [2], [3]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function prop(x : bits(2)) -> bool = {
  path_x = x;
  let text = bits_str(x);
  let value = if text == "0b01" then 0xA1 else 0xB2; // @fork choose-value-text
  finish(value) // @join resume-finish-value
}
