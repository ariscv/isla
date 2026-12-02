// --- TOML
// title = "格式化需要完整的具体值候选"
// intent = "原先因格式化需要具体值而回放。每个可能的位宽仍决定不同的文本，比较结果在 finish 之前汇合。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 3, merged = 1 }
// expect_rejections = [{ reason = "UnknownFiniteDomain", count = 0 }, { reason = "RetryOperand", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#xb2" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#xc3" }, accesses = [] },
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
  let value = if x == 0b0 then 0xA1 else {
    let 'n = 12 + unsigned(y);
    let text = bits_str(sail_zeros(n));
    if text == bits_str(0x000) then 0xB2 else 0xC3
  };
  finish(value)
}
