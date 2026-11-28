// --- TOML
// sequential_ram = true
// title = "同一界限下，while 可零轮而 repeat 先执行一轮"
// intent = "R14：界限为 0 时 while 直接退出、repeat 写一次。界限为 2 时各写两次。用不同地址比较每个循环进入、继续和退出的位置。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "while_steps", arg = 0, values = [0, 2] }, { function = "repeat_steps", arg = 0, values = [0, 2] }]
// must_merge = "两个循环的正常出口分别汇合，写事件只在对应输入生效。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0001" }, writes = [{ address = "0x9800", bytes = 1, data = "0x72" }] },
//   { input = [1], values = { out_value = "#b1010" }, writes = [{ address = "0x9700", bytes = 1, data = "0x77" }, { address = "0x9701", bytes = 1, data = "0x77" }, { address = "0x9800", bytes = 1, data = "0x72" }, { address = "0x9801", bytes = 1, data = "0x72" }] },
// ]
//
// [[capability_xfails]]
// mode = "recursive"
// checks = { symbolic_loop_decisions = "R14：先测循环和后测循环仍各有一次符号判定", loop_entries = "R14：while 和 repeat 各共用一次符号界限的入口调用" }
//
// [[capability_xfails]]
// mode = "flat"
// checks = { symbolic_loop_decisions = "R14：先测循环和后测循环仍各有一次符号判定", loop_entries = "R14：while 和 repeat 各共用一次符号界限的入口调用" }
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
register path_x : bits(1)
register out_value : bits(4)

function while_steps(n : bits(2)) -> bits(2) = {
  var count : bits(2) = 0b00;
  while count != n do {
    let _ = store((), 64, 0x0000000000009700 + sail_zero_extend(count, 64), 1, 0x77);
    count = count + 0b01
  };
  count
}

function repeat_steps(n : bits(2)) -> bits(2) = {
  var count : bits(2) = 0b00;
  repeat {
    let _ = store((), 64, 0x0000000000009800 + sail_zero_extend(count, 64), 1, 0x72);
    count = count + 0b01
  } until unsigned(n) <= unsigned(count);
  count
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let n : bits(2) = if x == 0b1 then 0b10 else 0b00;
  let before = while_steps(n);
  let after = repeat_steps(n);
  out_value = before @ after;
  true
}
