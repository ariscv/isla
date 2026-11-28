// --- TOML
// sequential_ram = true
// title = "首轮改写剩余次数，后轮按新取值退出"
// intent = "R11：入口剩余次数固定为 3，首轮根据输入减 1 或 2。后续每轮减 1，出口分别完成 3 或 2 次写入。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "count_rounds", arg = 0, values = ["symbolic"] }]
// must_merge = "同一个控制初值执行共同的首轮，两种轮数的出口再汇合。"
// must_not_merge = "首轮改写后的控制取值分别决定后续轮数。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b11" }, writes = [{ address = "0x9000", bytes = 1, data = "0x51" }, { address = "0x9001", bytes = 1, data = "0x51" }, { address = "0x9002", bytes = 1, data = "0x51" }] },
//   { input = [1], values = { out_value = "#b10" }, writes = [{ address = "0x9000", bytes = 1, data = "0x51" }, { address = "0x9001", bytes = 1, data = "0x51" }] },
// ]
//
// [[capability_xfails]]
// mode = "recursive"
// checks = { symbolic_loop_decisions = "R11：首轮改写剩余次数后仍有一次符号继续或退出判定" }
//
// [[capability_xfails]]
// mode = "flat"
// checks = { symbolic_loop_decisions = "R11：首轮改写剩余次数后仍有一次符号继续或退出判定" }
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
register path_x : bits(1)
register out_value : bits(2)

function count_rounds(x : bits(1)) -> bits(2) = {
  var remaining : bits(2) = 0b11;
  var count : bits(2) = 0b00;
  while remaining != 0b00 do {
    let _ = store((), 64, 0x0000000000009000 + sail_zero_extend(count, 64), 1, 0x51);
    remaining = if count == 0b00 & x == 0b1 then sub_bits(remaining, 0b10) else sub_bits(remaining, 0b01);
    count = count + 0b01
  };
  count
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  out_value = count_rounds(x);
  true
}
