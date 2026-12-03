// --- TOML
// title = "零至三次迭代之后执行公共尾段"
// intent = "n 次迭代从 0x5000 起逐字节写 0x51，再写 0x50ff 并返回 n。公共尾段关闭合并时进入四次，合并后一次。"
// inputs = { path_n = 2 }
// sequential_ram = true
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "无回跳预算时，四个正常出口共用一条路径和一次尾段推演。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x50ff", bytes = 1, data = "0x5f" }] },
//   { input = [1], values = { out_value = "#b01" }, accesses = [{ operation = "write", address = "0x5000", bytes = 1, data = "0x51" }, { operation = "write", address = "0x50ff", bytes = 1, data = "0x5f" }] },
//   { input = [2], values = { out_value = "#b10" }, accesses = [{ operation = "write", address = "0x5000", bytes = 1, data = "0x51" }, { operation = "write", address = "0x5001", bytes = 1, data = "0x51" }, { operation = "write", address = "0x50ff", bytes = 1, data = "0x5f" }] },
//   { input = [3], values = { out_value = "#b11" }, accesses = [{ operation = "write", address = "0x5000", bytes = 1, data = "0x51" }, { operation = "write", address = "0x5001", bytes = 1, data = "0x51" }, { operation = "write", address = "0x5002", bytes = 1, data = "0x51" }, { operation = "write", address = "0x50ff", bytes = 1, data = "0x5f" }] },
// ]
// join_probes = [
//   { probe = "loop_tail", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
register path_n : bits(2)
register out_value : bits(2)

function loop_tail(n : bits(2)) -> bits(2) = {
  let _ = store((), 64, 0x00000000000050FF, 1, 0x5F);
  n
}

function prop(n : bits(2)) -> bool = {
  path_n = n;
  let 'count = unsigned(n);
  var i : bits(2) = 0b00;
  while unsigned(i) < count do { // @fork choose-while-unsigned @join resume-while-unsigned
    let _ = store((), 64, 0x0000000000005000 + sail_zero_extend(i, 64), 1, 0x51);
    i = i + 0b01
  };
  out_value = loop_tail(i);
  out_value == n
}
