// --- TOML
// title = "异常占位返回的合并对照"
// intent = "让 raise_e 正常返回 unit。原异常输入与另一臂共享正常续接。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "Arbitrary", count = 0 }, { reason = "RegionEscaped", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1], values = { out_value = "#xb2" }, accesses = [] },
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

union exception = { E : bits(8) }

function raise_e() -> unit = ()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  out_value = 0x00;
  if x == 0b1 then raise_e(); // @fork choose-x-b1
  finish(if x == 0b0 then 0xA1 else 0xB2) // @fork choose-finish-x @join resume-finish-x @join resume-finish-x-2
}
