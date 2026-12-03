// --- TOML
// title = "交换两个独立寄存器的写入次序"
// intent = "两臂各写 R、S 一次。两个独立寄存器的写序可交换，各寄存器的一次写和两者终值 R=x、S=1−x 可以分别核对。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "忽略独立寄存器的写入次序，按 x 恢复两次写的效果，最终 R=x、S=1−x。"
// status = "ready"
// registers = ["R", "S"]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b01", R = "#b0", S = "#b1" }, initialized = { R = true, S = true }, accesses = [{ register = "R", operation = "write", data = "#b0" }, { register = "S", operation = "write", data = "#b1" }] },
//   { input = [1], values = { out_value = "#b10", R = "#b1", S = "#b0" }, initialized = { R = true, S = true }, accesses = [{ register = "S", operation = "write", data = "#b0" }, { register = "R", operation = "write", data = "#b1" }] },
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
  if x == 0b0 then { R = 0b0; S = 0b1 } else { S = 0b0; R = 0b1 }; // @fork choose-x-b0
  probe_join_caller(); // @join resume-probe-join-caller
  out_value = R @ S;
  out_value == (x @ not_vec(x))
}
