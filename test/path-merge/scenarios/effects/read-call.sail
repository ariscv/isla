// --- TOML
// title = "臂内调用读寄存器函数"
// intent = "R 初值为 y，两臂各读一次 R，x=1 时取反。结果 x xor y 在汇合后写回一次。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两臂都读取 R 一次，最终值可条件选择。"
// status = "ready"
// register_reads = { R = 1 }
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0" }, accesses = [{ register = "R", data = "#b0" }] },
//   { input = [0, 1], values = { out_value = "#b1" }, accesses = [{ register = "R", data = "#b1" }] },
//   { input = [1, 0], values = { out_value = "#b1" }, accesses = [{ register = "R", data = "#b0" }] },
//   { input = [1, 1], values = { out_value = "#b0" }, accesses = [{ register = "R", data = "#b1" }] },
// ]
// join_probes = [
//   { probe = "getR", off = [[[0, 0], [0, 1]]], merged = [[[0, 0], [0, 1]]] },
//   { probe = "write_result_value", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register R : bits(1)
function getR() -> bits(1) = R

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  R = y;
  let result_value = if x == 0b0 then getR() else not_vec(R); // @fork choose-result-value-x
  write_result_value(result_value); // @join resume-write-result-value-result-value
  out_value == xor_vec(x, y)
}
