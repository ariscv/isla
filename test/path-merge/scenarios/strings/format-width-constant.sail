// --- TOML
// title = "格式化需要完整的具体值候选的合并对照"
// intent = "用固定十二位零代替格式化实参。取消宽度具体化需求，x=1 统一取 0xB2。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "UnknownFiniteDomain", count = 0 }, { reason = "RetryOperand", subreason = "Scalar", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#xb2" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#xb2" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}


function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let value = if x == 0b0 then 0xA1 else { // @fork choose-value-x
    let 'n = 12 + unsigned(y);
    let text = bits_str(0x000);
    if text == bits_str(0x000) then 0xB2 else 0xC3
  };
  finish(value) // @join resume-finish-value
}
