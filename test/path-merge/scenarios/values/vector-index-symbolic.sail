// --- TOML
// title = "向量原语消费符号下标"
// intent = "x=1 时才读取向量，y=0/1 选择 0xB2/0xA1，x=0 返回 0xC3。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "RetryOperand", subreason = "Index", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xc3" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#xc3" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#xb2" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#xa1" }, accesses = [] },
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
  let data : vector(2, bits(8)) = [0xA1, 0xB2];
  let value = if x == 0b0 then 0xC3 else data[unsigned(y)]; // @fork choose-value-x
  finish(value) // @join resume-finish-value
}
