// --- TOML
// title = "两臂写不同寄存器"
// intent = "先写 R←0、S←0，再依 x 选择 R←1 或 S←1，所以输出 R @ S 分别是 10、01。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两笔共同初始化后，每个输入恰好执行原分支的一笔写。x=0 写 R，x=1 写 S，另一寄存器保持入口值。"
// status = "ready"
// registers = ["R", "S"]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b10", R = "#b1", S = "#b0" }, initialized = { R = true, S = true }, accesses = [{ register = "R", operation = "write", data = "#b0" }, { register = "S", operation = "write", data = "#b0" }, { register = "R", operation = "write", data = "#b1" }] },
//   { input = [1], values = { out_value = "#b01", R = "#b0", S = "#b1" }, initialized = { R = true, S = true }, accesses = [{ register = "R", operation = "write", data = "#b0" }, { register = "S", operation = "write", data = "#b0" }, { register = "S", operation = "write", data = "#b1" }] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register R : bits(1)
register S : bits(1)

register path_x : bits(1)
register out_value : bits(2)

function probe_join_caller() -> unit = ()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  R = 0b0;
  S = 0b0;
  if x == 0b0 then R = 0b1 else S = 0b1; // @fork choose-x-b0
  probe_join_caller(); // @join resume-probe-join-caller
  out_value = R @ S;
  out_value == (not_vec(x) @ x)
}
