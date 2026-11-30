// --- TOML
// title = "符号下标选择不同的寄存器引用"
// intent = "下标在合法域内，选择 R 或 S；通用配置按下标拆片，读回后再与外侧臂汇合。非缺省的长跑配置在延后模式回放整个区域。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 3, merged = 1 }
// expect_rejections = [{ reason = "RetryOperand", subreason = "Index", function = "prop", pc = 37, stage = "local_arm_rejected", profile = "default", count = 1 }, { reason = "RetryOperand", subreason = "Index", profile = "long", count = 0 }, { reason = "UnknownDeferredMode", function = "prop", pc = 37, handling = "rejected", profile = "long", count = 1 }]
// long_merged = { paths = 3, tail_calls = 3 }
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xc3" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }] },
//   { input = [0, 1], values = { out_value = "#xc3" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }] },
//   { input = [1, 0], values = { out_value = "#xa1" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "R", data = "#xa1" }] },
//   { input = [1, 1], values = { out_value = "#xb2" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "S", data = "#xb2" }] },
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
  let value = if x == 0b0 then 0xC3 else {
    let chosen = refs[unsigned(y)];
    *chosen
  };
  finish(value)
}
