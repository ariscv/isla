// --- TOML
// sequential_ram = true
// title = "写入一或两字节"
// intent = "同一条写操作通过符号长度选取待写数据，事件保留相应字节。两个宽度分别截取 0xABCD 的低一、二字节，写后共用续接。"
// inputs = { path_mode = 1 }
// must_merge = "两种输入各写一次，同一地址的不同长度和数据由守卫区分。"
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0" }, accesses = [{ operation = "write", address = "0x1000", bytes = 1, data = "0xcd" }] },
//   { input = [1], values = { out_value = "#b1" }, accesses = [{ operation = "write", address = "0x1000", bytes = 2, data = "0xabcd" }] },
// ]
// join_probes = [
//   { probe = "finish_value", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : forall 'n, 'n in {1, 2}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
register path_mode : bits(1)
register out_value : bits(1)

function finish_value(value : bits(1)) -> bits(1) = value

function prop(mode : bits(1)) -> bool = {
  path_mode = mode;
  let 'size = if mode == 0b0 then 1 else 2; // @fork choose-size-mode @join resume-size-mode
  let data = 0xABCD[8 * size - 1 .. 0]; // @fork choose-data-xabcd @join resume-data-xabcd
  let _ = store((), 64, 0x0000000000001000, size, data); // @fork choose-store-x0000000000001000 @join resume-store-x0000000000001000
  out_value = finish_value(mode);
  true
}
