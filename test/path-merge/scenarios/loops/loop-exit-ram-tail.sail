// --- TOML
// sequential_ram = true
// title = "循环退出后共用 RAM 回读尾段"
// intent = "输入 n 决定 0 到 3 轮，每轮读旧值再加一写回。共同尾段读取 R 和累计值，并把累计值复制到 0x3001。"
// inputs = { path_n = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "四种轮数的出口在循环后汇合，共用读取 R、读取累计值和写入 0x3001 的尾部。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x10" }, accesses = [{ operation = "write", address = "0x3000", bytes = 1, data = "0x10" }, { register = "R", data = "#x00" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x10" }, { operation = "write", address = "0x3001", bytes = 1, data = "0x10" }] },
//   { input = [1], values = { out_value = "#x11" }, accesses = [{ operation = "write", address = "0x3000", bytes = 1, data = "0x10" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x10" }, { operation = "write", address = "0x3000", bytes = 1, data = "0x11" }, { register = "R", data = "#x00" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x11" }, { operation = "write", address = "0x3001", bytes = 1, data = "0x11" }] },
//   { input = [2], values = { out_value = "#x12" }, accesses = [{ operation = "write", address = "0x3000", bytes = 1, data = "0x10" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x10" }, { operation = "write", address = "0x3000", bytes = 1, data = "0x11" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x11" }, { operation = "write", address = "0x3000", bytes = 1, data = "0x12" }, { register = "R", data = "#x00" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x12" }, { operation = "write", address = "0x3001", bytes = 1, data = "0x12" }] },
//   { input = [3], values = { out_value = "#x13" }, accesses = [{ operation = "write", address = "0x3000", bytes = 1, data = "0x10" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x10" }, { operation = "write", address = "0x3000", bytes = 1, data = "0x11" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x11" }, { operation = "write", address = "0x3000", bytes = 1, data = "0x12" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x12" }, { operation = "write", address = "0x3000", bytes = 1, data = "0x13" }, { register = "R", data = "#x00" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x13" }, { operation = "write", address = "0x3001", bytes = 1, data = "0x13" }] },
// ]
// join_probes = [
//   { probe = "probe_after_loop", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val load = {c: "platform_read_mem"} : (unit, int, bits(64), int(1)) -> bits(8)
val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool

register R : bits(8)
register path_n : bits(2)
register out_value : bits(8)

function probe_after_loop() -> unit = ()

function bump(n : bits(2)) -> bits(8) = {
  let _ = store((), 64, 0x0000000000003000, 1, 0x10);
  foreach (i from 1 to unsigned(n)) { // @fork choose-foreach-i @fork choose-foreach-i-2 @join resume-foreach-i
    let b = load((), 64, 0x0000000000003000, 1);
    let _ = store((), 64, 0x0000000000003000, 1, b + 0x01);
  };
  // 循环后的尾部代码：出口不在 End。
  probe_after_loop();
  let r = R;
  let v = load((), 64, 0x0000000000003000, 1);
  let _ = store((), 64, 0x0000000000003001, 1, v);
  xor_vec(r, v)
}

function prop(n : bits(2)) -> bool = {
  path_n = n;
  R = 0x00;
  out_value = bump(n);
  true
}
