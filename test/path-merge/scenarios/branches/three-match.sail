// --- TOML
// title = "三路 match 共用后继"
// intent = "00、01 分别映射到 11、10，默认臂原样返回 10 或 11。三条控制流在写回前汇成一条。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// must_merge = "三臂都提供两位结果，默认臂保留 x。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b11" }, accesses = [] },
//   { input = [1], values = { out_value = "#b10" }, accesses = [] },
//   { input = [2], values = { out_value = "#b10" }, accesses = [] },
//   { input = [3], values = { out_value = "#b11" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_result_value", off = [[[0]], [[1]], [[2], [3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register out_value : bits(2)

function write_result_value(value : bits(2)) -> unit = { out_value = value }

function prop(x : bits(2)) -> bool = {
  path_x = x;
  let result_value : bits(2) = match x { 0b00 => 0b11, 0b01 => 0b10, _ => x }; // @fork choose-result-value-x @fork choose-result-value-x-2 @join resume-result-value-x
  write_result_value(result_value);
  out_value == xor_vec(x, not_vec(x[1 .. 1]) @ not_vec(x[1 .. 1]))
}
