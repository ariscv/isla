// --- TOML
// title = "没有 RAM 回调的条件写"
// intent = "一臂写一个字节。没有 RAM 回调时按输入发布写事件。"
// # 无内存回调时，原来会因缺少 RAM 版本拒绝；现在写事件带守卫交付。
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "StateEffect", subreason = "MissingRamVersion", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x00" }, accesses = [{ address = "0x1000", bytes = 1, data = "0xa1", operation = "write" }] },
//   { input = [1], values = { out_value = "#x01" }, accesses = [] },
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
  if x == 0b0 then { let _ = store((), 64, 0x0000000000001000, 1, 0xA1); () } // @fork choose-x-b0
  else ();
  finish(sail_zero_extend(x, 8)) // @join resume-finish-sail-zero-extend
}
