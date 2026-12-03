// --- TOML
// title = "有界循环改写 RAM 前缀"
// intent = "循环最多写三个连续字节。每次到达 n 就退出，出口读回三字节，核对已写字节和未写后缀。"
// inputs = { path_n = 2, path_v = 1 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// sequential_ram = true
// expect_rejections = [{ reason = "StateEffect", subreason = "LoopMemoryWrite", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x332211" }, accesses = [{ operation = "write", address = "0x1000", bytes = 3, data = "0x332211" }, { operation = "read", address = "0x1000", bytes = 3, data = "0x332211" }] },
//   { input = [0, 1], values = { out_value = "#x332211" }, accesses = [{ operation = "write", address = "0x1000", bytes = 3, data = "0x332211" }, { operation = "read", address = "0x1000", bytes = 3, data = "0x332211" }] },
//   { input = [1, 0], values = { out_value = "#x3322a0" }, accesses = [{ operation = "write", address = "0x1000", bytes = 3, data = "0x332211" }, { operation = "write", address = "0x1000", bytes = 1, data = "0xa0" }, { operation = "read", address = "0x1000", bytes = 3, data = "0x3322a0" }] },
//   { input = [1, 1], values = { out_value = "#x3322a1" }, accesses = [{ operation = "write", address = "0x1000", bytes = 3, data = "0x332211" }, { operation = "write", address = "0x1000", bytes = 1, data = "0xa1" }, { operation = "read", address = "0x1000", bytes = 3, data = "0x3322a1" }] },
//   { input = [2, 0], values = { out_value = "#x33a0a0" }, accesses = [{ operation = "write", address = "0x1000", bytes = 3, data = "0x332211" }, { operation = "write", address = "0x1000", bytes = 1, data = "0xa0" }, { operation = "write", address = "0x1001", bytes = 1, data = "0xa0" }, { operation = "read", address = "0x1000", bytes = 3, data = "0x33a0a0" }] },
//   { input = [2, 1], values = { out_value = "#x33a1a1" }, accesses = [{ operation = "write", address = "0x1000", bytes = 3, data = "0x332211" }, { operation = "write", address = "0x1000", bytes = 1, data = "0xa1" }, { operation = "write", address = "0x1001", bytes = 1, data = "0xa1" }, { operation = "read", address = "0x1000", bytes = 3, data = "0x33a1a1" }] },
//   { input = [3, 0], values = { out_value = "#xa0a0a0" }, accesses = [{ operation = "write", address = "0x1000", bytes = 3, data = "0x332211" }, { operation = "write", address = "0x1000", bytes = 1, data = "0xa0" }, { operation = "write", address = "0x1001", bytes = 1, data = "0xa0" }, { operation = "write", address = "0x1002", bytes = 1, data = "0xa0" }, { operation = "read", address = "0x1000", bytes = 3, data = "0xa0a0a0" }] },
//   { input = [3, 1], values = { out_value = "#xa1a1a1" }, accesses = [{ operation = "write", address = "0x1000", bytes = 3, data = "0x332211" }, { operation = "write", address = "0x1000", bytes = 1, data = "0xa1" }, { operation = "write", address = "0x1001", bytes = 1, data = "0xa1" }, { operation = "write", address = "0x1002", bytes = 1, data = "0xa1" }, { operation = "read", address = "0x1000", bytes = 3, data = "0xa1a1a1" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]], [[2, 0], [2, 1]], [[3, 0], [3, 1]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_n : bits(2)
register path_v : bits(1)
register out_value : bits(24)

val store = {c: "platform_write_mem"} : forall 'n, 'n in {1, 3}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
val load = {c: "platform_read_mem"} : (unit, int, bits(64), int) -> bits(24)

function write_prefix(n : bits(2), value : bits(8)) -> unit = {
  foreach (i from 0 to 3) {
    if i == unsigned(n) then return (); // @fork choose-i-unsigned
    let _ = store((), 64, 0x0000000000001000 + get_slice_int(64, i, 0), 1, value);
    ()
  }
}

function finish(value : bits(24)) -> bool = {
  out_value = value;
  true
}

function prop(n : bits(2), v : bits(1)) -> bool = {
  path_n = n;
  path_v = v;
  let _ = store((), 64, 0x0000000000001000, 3, 0x332211);
  write_prefix(n, 0b1010000 @ v);
  finish(load((), 64, 0x0000000000001000, 3))
}
