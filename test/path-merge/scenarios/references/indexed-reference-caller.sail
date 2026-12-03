// --- TOML
// title = "按下标选择引用后只进入一次读者"
// intent = "下标决定传给 read_selected 的寄存器引用。两个下标共用函数入口，每个输入只读取选中的寄存器。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// join_probes = [
//   { probe = "read_selected", off = [[[1, 0]], [[1, 1]]], merged = [[[1, 0], [1, 1]]] },
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
// ]
// expect_rejections = [{ reason = "RetryOperand", subreason = "Index", count = 0 }, { reason = "UnknownDeferredMode", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xc3" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }] },
//   { input = [0, 1], values = { out_value = "#xc3" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }] },
//   { input = [1, 0], values = { out_value = "#xa1" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "R", data = "#xa1" }] },
//   { input = [1, 1], values = { out_value = "#xb2" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "S", data = "#xb2" }] },
// ]
// ---
// 在区域出口前调用读者，可以检出每个下标分别执行一次续接的情况。
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(8)
register R : bits(8)
register S : bits(8)
function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function read_selected(r : register(bits(8))) -> bits(8) = *r // @fork choose-read-selected-r

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  R = 0xA1;
  S = 0xB2;
  let refs : vector(2, register(bits(8))) = [ref S, ref R];
  let value = if x == 0b0 then 0xC3 else { // @fork choose-value-x
    let chosen = refs[unsigned(y)]; // @fork choose-chosen-refs
    read_selected(chosen)
  };
  finish(value) // @join resume-finish-value
}
