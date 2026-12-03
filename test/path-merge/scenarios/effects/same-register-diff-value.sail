// --- TOML
// title = "同一寄存器接收两种值"
// intent = "两臂分别写 X←01、11，每个输入各写一次再读一次。输出和 X 终值均为 x @ 1。"
// inputs = { path_x = 1 }
// registers = ["X"]
// must_merge = "分支内每个输入恰好写 X 一次，按 x 选择原写值 01 或 11，并从 X 读回该值。"
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b01", X = "#b01" }, initialized = { X = true }, accesses = [{ register = "X", operation = "write", data = "#b01" }, { register = "X", data = "#b01" }] },
//   { input = [1], values = { out_value = "#b11", X = "#b11" }, initialized = { X = true }, accesses = [{ register = "X", operation = "write", data = "#b11" }, { register = "X", data = "#b11" }] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(2)
register X : bits(2)

function probe_join_caller() -> unit = ()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  if x == 0b0 then X = 0b01 else X = 0b11; // @fork choose-x-b0
  probe_join_caller(); // @join resume-probe-join-caller
  out_value = X;
  out_value == (x @ 0b1)
}
