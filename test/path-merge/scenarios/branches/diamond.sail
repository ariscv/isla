// --- TOML
// title = "单菱形的共同后继"
// intent = "两臂先给出 1−x，公共尾段取反写回 x。关闭合并时取反两次，合并后一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "共同后继只需要被选择的一位。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1], values = { out_value = "#b1" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_taken_arm", off = [[[0]]], merged = [[[0]]] },
//   { probe = "write_result_value", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = not_vec(value) }

function probe_join_taken_arm() -> unit = ()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v = if x == 0b0 then { probe_join_taken_arm(); 0b1 } else 0b0; // @fork choose-v-x
  write_result_value(v); // @join resume-write-result-value-v
  out_value == x
}
