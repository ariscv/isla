// --- TOML
// title = "符号下标选择不同的寄存器引用的合并对照"
// intent = "把符号下标改成常量 0。x=1 总取 ref R，读回结果后进入一个公共尾段。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "RetryOperand", subreason = "Index", count = 0 }, { reason = "UnknownDeferredMode", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xc3" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }] },
//   { input = [0, 1], values = { out_value = "#xc3" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }] },
//   { input = [1, 0], values = { out_value = "#xa1" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "R", data = "#xa1" }] },
//   { input = [1, 1], values = { out_value = "#xa1" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "R", data = "#xa1" }] },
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
register R : bits(8)
register S : bits(8)
function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}


function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  R = 0xA1;
  S = 0xB2;
  let refs : vector(2, register(bits(8))) = [ref S, ref R];
  let value = if x == 0b0 then 0xC3 else { // @fork choose-value-x
    let chosen = refs[0];
    *chosen
  };
  finish(value) // @join resume-finish-value
}
