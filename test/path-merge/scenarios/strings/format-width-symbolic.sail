// --- TOML
// title = "格式化需要完整的具体值候选"
// intent = "原先宽度具体化缺候选，现在格式化保留长度和数据。x=1 时按 y 格式化 12 或 13 位零，并与 12 位零的字符串比较。两种长度产生不同的返回值。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// expect_rejections = [{ reason = "UnknownFiniteDomain", count = 0 }, { reason = "RetryOperand", subreason = "Scalar", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#xb2" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#xc3" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_after_operand", off = [[[1, 0], [1, 1]]], merged = [[[1, 0], [1, 1]]] },
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
// ]
// ---
// 此前通用配置需回退并拆分，长跑配置缺少有限域候选而拒绝。12 和 13 两种宽度都须处理并合回。
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}


function probe_after_operand() -> unit = ()

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let value = if x == 0b0 then 0xA1 else { // @fork choose-value-x
    let 'n = 12 + unsigned(y); // @join resume-n-unsigned
    let text = bits_str(sail_zeros(n));
    probe_after_operand();
    if text == bits_str(0x000) then 0xB2 else 0xC3 // @fork choose-text-bits-str
  };
  finish(value) // @join resume-finish-value
}
