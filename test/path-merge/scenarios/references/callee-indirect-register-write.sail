// --- TOML
// title = "经调用写入寄存器引用"
// intent = "两臂各写 R 一次，x=1 经过被调函数内的引用，之后统一读回。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// registers = ["R"]
// # 跨调用的间接写原先被效应摘要拒绝；被调函数现在记入调用者的守卫写日志。
// expect_rejections = [{ reason = "StateEffect", subreason = "IndirectWriteDepth", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1", R = "#xa1" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "R", data = "#xa1", operation = "write" }, { register = "R", data = "#xa1" }] },
//   { input = [1], values = { out_value = "#xb2", R = "#xb2" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "R", data = "#xb2", operation = "write" }, { register = "R", data = "#xb2" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)
register R : bits(8)
function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}


function put(r : register(bits(8)), value : bits(8)) -> unit = {
  (*r) = value;
  ()
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  R = 0x00;
  if x == 0b0 then R = 0xA1 else put(ref R, 0xB2); // @fork choose-x-b0
  finish(R) // @join resume-finish-r
}
