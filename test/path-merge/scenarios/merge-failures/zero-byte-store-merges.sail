// --- TOML
// title = "分支内出现零字节写的合并对照"
// intent = "把零字节实参改为一字节 0xB2。两臂在同址各写一字节，共享写后续接。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// sequential_ram = true
// expect_rejections = [{ reason = "StateEffect", subreason = "ZeroByteWrite", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x00" }, accesses = [{ address = "0x1000", bytes = 1, data = "0xa1", operation = "write" }] },
//   { input = [1], values = { out_value = "#x01" }, accesses = [{ address = "0x1000", bytes = 1, data = "0xb2", operation = "write" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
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
  else { let _ = store((), 64, 0x0000000000001000, 1, 0xB2); () };
  finish(sail_zero_extend(x, 8))
}
