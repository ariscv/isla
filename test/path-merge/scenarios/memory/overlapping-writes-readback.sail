// --- TOML
// title = "重叠写按字节保序后共用读回"
// intent = "两臂向 0x1000 写入小端 0x2211，向 0x1001 写入 0x33。交换两笔写只改变高字节，公共读回只执行一次。"
// sequential_ram = true
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x3311" }, accesses = [{ operation = "write", address = "0x1000", bytes = 2, data = "0x2211" }, { operation = "write", address = "0x1001", bytes = 1, data = "0x33" }, { operation = "read", address = "0x1000", bytes = 2, data = "0x3311" }] },
//   { input = [1], values = { out_value = "#x2211" }, accesses = [{ operation = "write", address = "0x1001", bytes = 1, data = "0x33" }, { operation = "write", address = "0x1000", bytes = 2, data = "0x2211" }, { operation = "read", address = "0x1000", bytes = 2, data = "0x2211" }] }, ]
// join_probes = [{ probe = "read_back", off = [[[0]], [[1]]], merged = [["*"]] }]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(16)

val store = {c: "platform_write_mem"} : forall 'n, 'n in {1, 2}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
val load = {c: "platform_read_mem"} : (unit, int, bits(64), int(2)) -> bits(16)

function read_back() -> bits(16) = load((), 64, 0x0000000000001000, 2)

function prop(x : bits(1)) -> bool = {
  path_x = x;
  if x == 0b0 then { // @fork choose-x-b0
    let _ = store((), 64, 0x0000000000001000, 2, 0x2211);
    let _ = store((), 64, 0x0000000000001001, 1, 0x33);
    ()
  } else {
    let _ = store((), 64, 0x0000000000001001, 1, 0x33);
    let _ = store((), 64, 0x0000000000001000, 2, 0x2211);
    ()
  };
  out_value = read_back(); // @join resume-out-value-read-back
  true
}
