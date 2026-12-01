// --- TOML
// title = "零字节写保留 RAM 旧值"
// intent = "先写入 0x5E；然后一臂把它改为 0xA1，另一臂空写成功且没有访存事件，尾段读回当前字节。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 2, merged = 1 }
// sequential_ram = true
// expect_rejections = [{ reason = "StateEffect", subreason = "ZeroByteWrite", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [{ operation = "write", address = "0x1000", bytes = 1, data = "0x5e" }, { operation = "write", address = "0x1000", bytes = 1, data = "0xa1" }, { operation = "read", address = "0x1000", bytes = 1, data = "0xa1" }] },
//   { input = [1], values = { out_value = "#x5e" }, accesses = [{ operation = "write", address = "0x1000", bytes = 1, data = "0x5e" }, { operation = "read", address = "0x1000", bytes = 1, data = "0x5e" }] },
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

val store = {c: "platform_write_mem"} : forall 'n, 'n in {0, 1}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
val load = {c: "platform_read_mem"} : (unit, int, bits(64), int) -> bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let _ = store((), 64, 0x0000000000001000, 1, 0x5E);
  if x == 0b0 then { let _ = store((), 64, 0x0000000000001000, 1, 0xA1); () }
  else { assert(store((), 64, 0x0000000000001000, 0, sail_zeros(0))); () };
  finish(load((), 64, 0x0000000000001000, 1))
}
