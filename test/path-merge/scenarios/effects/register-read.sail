// --- TOML
// title = "从两臂读取不同寄存器"
// intent = "R 存 y，S 存 1−y。x=0 只读一次 R，x=1 只读一次 S。按寄存器选择得到 x xor y。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "读操作不改变后态，输出位宽相同。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0" }, accesses = [{ register = "R", data = "#b0" }] },
//   { input = [0, 1], values = { out_value = "#b1" }, accesses = [{ register = "R", data = "#b1" }] },
//   { input = [1, 0], values = { out_value = "#b1" }, accesses = [{ register = "S", data = "#b1" }] },
//   { input = [1, 1], values = { out_value = "#b0" }, accesses = [{ register = "S", data = "#b0" }] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register R : bits(1)
register S : bits(1)

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(1)

function probe_join_caller() -> unit = ()

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  R = y;
  S = not_vec(y);
  let joined = if x == 0b0 then R else S; // @fork choose-joined-x
  probe_join_caller(); // @join resume-probe-join-caller
  out_value = joined;
  out_value == xor_vec(x, y)
}
