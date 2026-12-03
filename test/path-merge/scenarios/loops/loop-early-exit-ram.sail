// --- TOML
// sequential_ram = true
// title = "逐轮写 RAM 并按位提前退出"
// intent = "最多三轮。每轮向本轮地址写入轮次值，再按输入的对应位决定是否退出。逐输入核对实际写入的字节和返回的轮次。"
// inputs = { path_x = 3 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "提前返回和走满三轮的出口汇合，各输入仍只写实际到达的地址。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b11" }, accesses = [{ operation = "write", address = "0x4000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x4001", bytes = 1, data = "0x01" }, { operation = "write", address = "0x4002", bytes = 1, data = "0x02" }] },
//   { input = [1], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x4000", bytes = 1, data = "0x00" }] },
//   { input = [2], values = { out_value = "#b01" }, accesses = [{ operation = "write", address = "0x4000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x4001", bytes = 1, data = "0x01" }] },
//   { input = [3], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x4000", bytes = 1, data = "0x00" }] },
//   { input = [4], values = { out_value = "#b10" }, accesses = [{ operation = "write", address = "0x4000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x4001", bytes = 1, data = "0x01" }, { operation = "write", address = "0x4002", bytes = 1, data = "0x02" }] },
//   { input = [5], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x4000", bytes = 1, data = "0x00" }] },
//   { input = [6], values = { out_value = "#b01" }, accesses = [{ operation = "write", address = "0x4000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x4001", bytes = 1, data = "0x01" }] },
//   { input = [7], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x4000", bytes = 1, data = "0x00" }] },
// ]
// join_probes = [
//   { probe = "finish_value", off = [[[1], [3], [5], [7]], [[2], [6]], [[4]], [[0]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool

register path_x : bits(3)
register out_value : bits(2)

function walk(x : bits(3)) -> bits(2) = {
  foreach (i from 0 to 2) {
    let _ = store((), 64, 0x0000000000004000 + get_slice_int(64, i, 0), 1, get_slice_int(8, i, 0));
    if x[i] == bitone then return get_slice_int(2, i, 0) // @fork choose-x-i
  };
  0b11
}

function finish_value(v : bits(2)) -> bits(2) = v

function prop(x : bits(3)) -> bool = {
  path_x = x;
  out_value = finish_value(walk(x));
  true
}
