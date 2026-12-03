// --- TOML
// title = "按正字节宽度读取后回到公共尾段"
// intent = "同一读取原语按输入取 1 或 2 字节。各宽度的结果扩展到 16 位，再进入共同尾段。"
// inputs = { path_mode = 1 }
// sequential_ram = true
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "原语执行保留各自的读取宽度，扩展后合并；尾段的写入发生在初始化写和读取之后。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x0034" }, accesses = [{ operation = "write", address = "0x7000", bytes = 2, data = "0x1234" }, { operation = "read", address = "0x7000", bytes = 1, data = "0x34" }, { operation = "write", address = "0x7002", bytes = 1, data = "0x00" }] },
//   { input = [1], values = { out_value = "#x1234" }, accesses = [{ operation = "write", address = "0x7000", bytes = 2, data = "0x1234" }, { operation = "read", address = "0x7000", bytes = 2, data = "0x1234" }, { operation = "write", address = "0x7002", bytes = 1, data = "0x12" }] },
// ]
// join_probes = [
//   { probe = "width_tail", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val load = {c: "platform_read_mem"} : forall 'n, 'n in {1, 2}. (unit, int, bits(64), int('n)) -> bits(8 * 'n)
val store_byte = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
val store_pair = {c: "platform_write_mem"} : (unit, int, bits(64), int(2), bits(16)) -> bool
register path_mode : bits(1)
register out_value : bits(16)

function width_tail(value : bits(16)) -> bits(16) = {
  let _ = store_byte((), 64, 0x0000000000007002, 1, value[15 .. 8]);
  value
}

function prop(mode : bits(1)) -> bool = {
  path_mode = mode;
  let _ = store_pair((), 64, 0x0000000000007000, 2, 0x1234);
  let 'width = if mode == 0b0 then 1 else 2; // @fork choose-width-mode @join resume-width-mode
  let raw = load((), 64, 0x0000000000007000, width); // @fork choose-raw-load
  out_value = width_tail(sail_zero_extend(raw, 16)); // @join resume-out-value-width-tail
  out_value == (if mode == 0b0 then 0x0034 else 0x1234) // @fork choose-out-value-mode @join resume-out-value-mode
}
