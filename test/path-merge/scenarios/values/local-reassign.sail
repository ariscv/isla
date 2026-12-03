// --- TOML
// title = "覆盖局部变量"
// intent = "局部 v 起初为 y，x=0 时改为 1−y，x=1 时改为 0。覆盖后的 v 在共同后继写回一次。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "旧值已被覆盖且无外部写。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b1" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b0" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_result_value", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  var v = y;
  if x == 0b0 then v = not_vec(v) else v = 0b0; // @fork choose-x-b0
  write_result_value(v); // @join resume-write-result-value-v
  out_value == and_vec(not_vec(x), not_vec(y))
}
