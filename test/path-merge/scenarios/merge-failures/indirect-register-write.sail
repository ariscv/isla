// --- TOML
// title = "经寄存器引用间接写"
// intent = "两臂各写 R 一次，x=1 经过寄存器引用，之后统一读回。无序执行把间接写记到所指寄存器。
// # 全局状态模式原先因间接写拒绝；现在与直接寄存器写共用守卫和合并规则。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 2, merged = 1 }
// registers = ["R"]
// expect_rejections = [{ reason = "StateEffect", subreason = "IndirectWriteDepth", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1", R = "#xa1" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "R", data = "#xa1", operation = "write" }, { register = "R", data = "#xa1" }] },
//   { input = [1], values = { out_value = "#xb2", R = "#xb2" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "R", data = "#xb2", operation = "write" }, { register = "R", data = "#xb2" }] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)
register R : bits(8)
function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}


function prop(x : bits(1)) -> bool = {
  path_x = x;
  R = 0x00;
  if x == 0b0 then R = 0xA1 else (*ref R) = 0xB2;
  finish(R)
}
