// --- TOML
// title = "汇合后仍读未指定值的合并对照"
// intent = "将初值改为 0。两臂公共续接仍读 value，x=0 写回 0，x=1 写回 0x12。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "IncompatibleState", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [1], values = { out_value = "#x12" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}


function prop(x : bits(1)) -> bool = {
  path_x = x;
  var value : bits(8) = 0x00;
  if x == 0b1 then value = 0x12; // @fork choose-x-b1
  finish(if x == 0b0 then xor_vec(value, value) else value) // @fork choose-finish-x @join resume-finish-x @join resume-finish-x-2
}
