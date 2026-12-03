// --- TOML
// title = "符号下标选择不同的寄存器引用"
// intent = "原先在推演中查询下标，现在按候选下标拆片后共享续接。下标 0 读取 R，下标 1 读取 S。只在活臂读取，被跳过的一臂不读这两个寄存器。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// expect_rejections = [{ reason = "RetryOperand", subreason = "Index", count = 0 }, { reason = "UnknownDeferredMode", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xc3" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }] },
//   { input = [0, 1], values = { out_value = "#xc3" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }] },
//   { input = [1, 0], values = { out_value = "#xa1" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "R", data = "#xa1" }] },
//   { input = [1, 1], values = { out_value = "#xb2" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "S", data = "#xb2" }] },
// ]
// join_probes = [
//   { probe = "probe_after_operand", off = [[[1, 0]], [[1, 1]]], merged = [[[1, 0], [1, 1]]] },
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
// ]
// ---
// 此前延后认证在符号下标处放弃汇合。读取应按下标选择寄存器，随后同外臂汇合。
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


function probe_after_operand() -> unit = ()

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  R = 0xA1;
  S = 0xB2;
  let refs : vector(2, register(bits(8))) = [ref S, ref R];
  let value = if x == 0b0 then 0xC3 else { // @fork choose-value-x
    let chosen = refs[unsigned(y)]; // @fork choose-chosen-refs
    probe_after_operand();
    *chosen // @fork choose-chosen
  };
  finish(value) // @join resume-finish-value
}
