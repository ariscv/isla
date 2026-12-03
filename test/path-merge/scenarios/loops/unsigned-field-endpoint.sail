// --- TOML
// title = "无符号字段控制循环轮数"
// intent = "符号输入转换成整数，范围由三位位宽证明。每个输入都执行从零到该字段的循环。"
// inputs = { path_x = 3 }
// expect_paths_unmerged = 8
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1], values = { out_value = "#x02" }, accesses = [] },
//   { input = [2], values = { out_value = "#x03" }, accesses = [] },
//   { input = [3], values = { out_value = "#x04" }, accesses = [] },
//   { input = [4], values = { out_value = "#x05" }, accesses = [] },
//   { input = [5], values = { out_value = "#x06" }, accesses = [] },
//   { input = [6], values = { out_value = "#x07" }, accesses = [] },
//   { input = [7], values = { out_value = "#x08" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_loop_exit", off = [[[0]], [[1]], [[2]], [[3]], [[4]], [[5]], [[6]], [[7]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(3)
register out_value : bits(8)

function endpoint(x : bits(3)) -> range(0, 7) = unsigned(x)

function probe_join_loop_exit() -> unit = ()

function prop(x : bits(3)) -> bool = {
  path_x = x;
  let last = endpoint(x);
  var total : bits(8) = 0x00; // @fork choose-total-x00
  foreach (i from 0 to last) { // @fork choose-foreach-i @join resume-foreach-i
    total = total + 0x01
  };
  probe_join_loop_exit();
  out_value = total;
  total == get_slice_int(8, last + 1, 0) // @fork choose-total-get-slice-int @join resume-total-get-slice-int
}
