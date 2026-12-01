// --- TOML
// id = "top-level-dead-string-split"
// group = "incompatible"
// title = "顶层区域汇合后立即覆盖字符串"
// intent = "核对两个输入的 out_value。严格模式下 label 的旧值仍受守卫保护，汇合后的第一条常量赋值覆盖该槽。"
// inputs = { path_a = 1 }
// merge_concrete_values = false # 非缺省配置
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1], values = { out_value = "#b1" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_a : bits(1)
register out_value : bits(1)

function probe_join_caller() -> unit = ()

function prop(a : bits(1)) -> bool = {
  path_a = a;
  var label : string = "init";
  var r : bits(1) = 0b0;
  if a == 0b0 then { label = "p"; r = 0b0 } else { label = "q"; r = 0b1 };
  label = "done";
  out_value = if label == "done" then r else not_vec(r);
  let scenario_result = out_value == a;
  probe_join_caller();
  scenario_result
}
