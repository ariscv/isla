// --- TOML
// title = "合并两层菱形分叉"
// intent = "两次内层选择分别给出 00/01 和 10/11，因此结果是 x @ y。每个内层后继合并后各进入一次，外层公共写回从四次降到一次。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 4
// must_merge = "四种结果都是两位位向量，且状态写入相同。"
// expect_paths_merged = 1
// loop_entries = [{ function = "inner_result", arg = 0, values = [0, 1] }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b10" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b11" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_left", off = [[[0, 0]], [[0, 1]]], merged = [[[0, 0], [0, 1]]] },
//   { probe = "probe_join_right", off = [[[1, 0]], [[1, 1]]], merged = [[[1, 0], [1, 1]]] },
//   { probe = "write_result_value", off = [[[0, 0]], [[0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(2)

function write_result_value(value : bits(2)) -> unit = { out_value = value }

function inner_result(arm : bits(1), value : bits(2)) -> bits(2) = value

function probe_join_left() -> unit = ()
function probe_join_right() -> unit = ()

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let result_value = if x == 0b0 then { // @fork choose-result-value-x
    let value = if y == 0b0 then 0b00 else 0b01; // @fork choose-value-y
    probe_join_left(); // @join resume-probe-join-left
    inner_result(0b0, value)
  } else {
    let value = if y == 0b0 then 0b10 else 0b11; // @fork choose-value-y-2
    probe_join_right(); // @join resume-probe-join-right
    inner_result(0b1, value)
  };
  write_result_value(result_value); // @join resume-write-result-value-result-value
  out_value == (x @ y)
}
