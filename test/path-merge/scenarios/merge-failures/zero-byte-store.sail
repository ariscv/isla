// --- TOML
// title = "分支内出现零字节写"
// intent = "推演原先拒绝零字节写；空写不改变 RAM，汇合后只保留 x=0 的一字节写事件。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 2, merged = 1 }
// sequential_ram = true
// expect_rejections = [{ reason = "StateEffect", subreason = "ZeroByteWrite", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x00" }, accesses = [{ address = "0x1000", bytes = 1, data = "0xa1", operation = "write" }] },
//   { input = [1], values = { out_value = "#x01" }, accesses = [] },
// ]
//
// [[capability_xfails]]
// mode = "recursive"
// checks = { expect_paths = "尾段仍收到两条路径", shape = "路径仍按 x 分成两组", tail_function = "尾段仍推演两次", "expect_rejections.1" = "推演入口仍拒绝零字节写" }
//
// [[capability_xfails]]
// mode = "flat"
// checks = { expect_paths = "尾段仍收到两条路径", shape = "路径仍按 x 分成两组", tail_function = "尾段仍推演两次", "expect_rejections.1" = "推演入口仍拒绝零字节写" }
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

val store = {c: "platform_write_mem"} : forall 'n, 'n in {0, 1, 2}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool

function prop(x : bits(1)) -> bool = {
  path_x = x;
  if x == 0b0 then { let _ = store((), 64, 0x0000000000001000, 1, 0xA1); () }
  else { let _ = store((), 64, 0x0000000000001000, 0, sail_zeros(0)); () };
  finish(sail_zero_extend(x, 8))
}
