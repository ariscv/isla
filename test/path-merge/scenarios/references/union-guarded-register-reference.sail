// --- TOML
// title = "union 汇合同时保留标签和引用载荷"
// intent = "x=0 和 x=1 选同一构造子内的不同引用，x=2 和 x=3 选空载荷。只有非空值读取选中寄存器。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// expect_rejections = [{ reason = "IncompatibleState", count = 0 }, { reason = "UnionPayload", count = 0 }]
// registers = ["R", "S"]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1", R = "#xa1", S = "#xb2" }, accesses = [{ register = "R", operation = "write", data = "#xa1" }, { register = "S", operation = "write", data = "#xb2" }, { register = "R", data = "#xa1" }] },
//   { input = [1], values = { out_value = "#xb2", R = "#xa1", S = "#xb2" }, accesses = [{ register = "R", operation = "write", data = "#xa1" }, { register = "S", operation = "write", data = "#xb2" }, { register = "S", data = "#xb2" }] },
//   { input = [2], values = { out_value = "#x00", R = "#xa1", S = "#xb2" }, accesses = [{ register = "R", operation = "write", data = "#xa1" }, { register = "S", operation = "write", data = "#xb2" }] },
//   { input = [3], values = { out_value = "#x00", R = "#xa1", S = "#xb2" }, accesses = [{ register = "R", operation = "write", data = "#xa1" }, { register = "S", operation = "write", data = "#xb2" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]], [[1]], [[2], [3]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register out_value : bits(8)
register R : bits(8)
register S : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

union payload = { Present : register(bits(8)), Absent : unit }

function prop(x : bits(2)) -> bool = {
  path_x = x;
  R = 0xA1;
  S = 0xB2;
  let chosen : payload =
    if x == 0b00 then Present(ref R) // @fork choose-x-b00
    else if x == 0b01 then Present(ref S) else Absent(); // @fork choose-x-b01
  let value : bits(8) = match chosen { Present(reference) => *reference, Absent() => 0x00 }; // @join resume-value-chosen
  finish(value)
}
