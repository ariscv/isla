// --- TOML
// title = "臂内调用写寄存器函数"
// intent = "x=0 经 put 写 R←0，x=1 直接写 R←1。每个输入恰写一次再读一次，R 和输出均为 x。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两臂都写同一个一位寄存器一次。"
// registers = ["R"]
// loop_entries = [{ function = "put", arg = 0, values = [0] }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0", R = "#b0" }, initialized = { R = true }, accesses = [{ register = "R", operation = "write", data = "#b0" }, { register = "R", data = "#b0" }] },
//   { input = [1], values = { out_value = "#b1", R = "#b1" }, initialized = { R = true }, accesses = [{ register = "R", operation = "write", data = "#b1" }, { register = "R", data = "#b1" }] },
// ]
// join_probes = [
//   { probe = "put", off = [[[0]]], merged = [[[0]]] },
//   { probe = "probe_join_caller", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register R : bits(1)
function put(b : bits(1)) -> unit = { R = b }

register path_x : bits(1)
register out_value : bits(1)

function probe_join_caller() -> unit = ()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  if x == 0b0 then put(0b0) else R = 0b1; // @fork choose-x-b0
  probe_join_caller(); // @join resume-probe-join-caller
  out_value = R;
  out_value == x
}
