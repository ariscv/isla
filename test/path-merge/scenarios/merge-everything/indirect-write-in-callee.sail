// --- TOML
// title = "分支内调用经引用写寄存器的函数"
// intent = "R 先设为 0x5E，只有 x=1 让被调函数通过调用方传入的引用改写 R；尾段只读回一次。"
// inputs = { path_x = 1, path_v = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 2, merged = 1 }
// registers = ["R"]
// expect_rejections = [{ reason = "StateEffect", subreason = "IndirectWriteDepth", count = 0 }, { reason = "CalleeStateWrite", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x5e", R = "#x5e" }, accesses = [{ register = "R", operation = "write", data = "#x5e" }, { register = "R", data = "#x5e" }] },
//   { input = [0, 1], values = { out_value = "#x5e", R = "#x5e" }, accesses = [{ register = "R", operation = "write", data = "#x5e" }, { register = "R", data = "#x5e" }] },
//   { input = [1, 0], values = { out_value = "#xa0", R = "#xa0" }, accesses = [{ register = "R", operation = "write", data = "#x5e" }, { register = "R", operation = "write", data = "#xa0" }, { register = "R", data = "#xa0" }] },
//   { input = [1, 1], values = { out_value = "#xa1", R = "#xa1" }, accesses = [{ register = "R", operation = "write", data = "#x5e" }, { register = "R", operation = "write", data = "#xa1" }, { register = "R", data = "#xa1" }] },
// ]
//
// [[capability_xfails]]
// mode = "recursive"
// checks = { expect_paths = "尾段仍收到两条路径", shape = "路径仍按 x 分成两组", tail_function = "尾段仍推演两次", "expect_rejections.2" = "函数摘要仍拒绝被调函数经引用写寄存器" }
//
// [[capability_xfails]]
// mode = "flat"
// checks = { expect_paths = "尾段仍收到两条路径", shape = "路径仍按 x 分成两组", tail_function = "尾段仍推演两次", "expect_rejections.2" = "函数摘要仍拒绝被调函数经引用写寄存器" }
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_v : bits(1)
register out_value : bits(8)
register R : bits(8)

val write_ref : (register(bits(8)), bits(8)) -> unit
function write_ref(r, value) = { (*r) = value }

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function prop(x : bits(1), v : bits(1)) -> bool = {
  path_x = x;
  path_v = v;
  R = 0x5E;
  if x == 0b1 then write_ref(ref R, 0b1010000 @ v);
  finish(R)
}
