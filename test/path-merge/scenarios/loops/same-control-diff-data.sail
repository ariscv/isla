// --- TOML
// sequential_ram = true
// title = "四个 arm 控制结构相同、只差写入常量：合并成一条，不拆"
// intent = "用户举的 width 例子的一面。四个 arm 走同样两轮写循环，只有写入数据不同；差异只是数据，应合并为一次符号执行。"
// inputs = { path_sel = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "write_twice", arg = 0, values = ["symbolic"] }]
// must_merge = "四个 arm 在进入循环前汇合，写入值为带守卫的数据；循环只执行一次。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x11" }, accesses = [{ operation = "write", address = "0x6000", bytes = 1, data = "0x11" }, { operation = "write", address = "0x6001", bytes = 1, data = "0x11" }] },
//   { input = [1], values = { out_value = "#x22" }, accesses = [{ operation = "write", address = "0x6000", bytes = 1, data = "0x22" }, { operation = "write", address = "0x6001", bytes = 1, data = "0x22" }] },
//   { input = [2], values = { out_value = "#x44" }, accesses = [{ operation = "write", address = "0x6000", bytes = 1, data = "0x44" }, { operation = "write", address = "0x6001", bytes = 1, data = "0x44" }] },
//   { input = [3], values = { out_value = "#x88" }, accesses = [{ operation = "write", address = "0x6000", bytes = 1, data = "0x88" }, { operation = "write", address = "0x6001", bytes = 1, data = "0x88" }] },
// ]
// join_probes = [
//   { probe = "write_twice", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
register path_sel : bits(2)
register out_value : bits(8)

function write_twice(v : bits(8)) -> bits(8) = {
  foreach (i from 0 to 1) {
    let _ = store((), 64, 0x0000000000006000 + get_slice_int(64, i, 0), 1, v);
    ()
  };
  v
}

function prop(sel : bits(2)) -> bool = {
  path_sel = sel;
  let v : bits(8) = match sel { // @fork choose-v-sel @fork choose-v-sel-2 @fork choose-v-sel-3 @join resume-v-sel
    0b00 => 0x11,
    0b01 => 0x22,
    0b10 => 0x44,
    0b11 => 0x88
  };
  out_value = write_twice(v);
  out_value == v
}
