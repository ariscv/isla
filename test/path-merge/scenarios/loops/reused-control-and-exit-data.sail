// --- TOML
// sequential_ram = true
// title = "同一个段数控制两个循环，并在出口作为写入数据"
// intent = "两个顺序循环分别按同一个 n 取值执行；每个循环出口都能汇合。第二个出口将 n 当作一般数据写入公共地址。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "write_first", arg = 0, values = [1, 2] }, { function = "write_middle", arg = 0, values = ["symbolic"] }, { function = "write_second", arg = 0, values = [1, 2] }]
// must_merge = "第一个循环完成后先汇合写一次公共地址，第二个循环在其入口按值区分；第二个出口只调用一次写公共地址的尾段。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x01" }, accesses = [{ operation = "write", address = "0x9400", bytes = 1, data = "0xa1" }, { operation = "write", address = "0x94ff", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9500", bytes = 1, data = "0xb2" }, { operation = "write", address = "0x9600", bytes = 1, data = "0x01" }] },
//   { input = [1], values = { out_value = "#x02" }, accesses = [{ operation = "write", address = "0x9400", bytes = 1, data = "0xa1" }, { operation = "write", address = "0x9401", bytes = 1, data = "0xa1" }, { operation = "write", address = "0x94ff", bytes = 1, data = "0x02" }, { operation = "write", address = "0x9500", bytes = 1, data = "0xb2" }, { operation = "write", address = "0x9501", bytes = 1, data = "0xb2" }, { operation = "write", address = "0x9600", bytes = 1, data = "0x02" }] },
// ]
//
// join_probes = [
//   { probe = "write_final", off = [[[0]], [[1]]], merged = [["*"]] },
//   { probe = "write_middle", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
register path_x : bits(1)
register out_value : bits(8)

function write_first(n : range(1, 2)) -> unit =
  foreach (i from 0 to n - 1) {
    let _ = store((), 64, 0x0000000000009400 + get_slice_int(64, i, 0), 1, 0xA1);
    ()
  }

function write_middle(n : range(1, 2)) -> unit = {
  let _ = store((), 64, 0x00000000000094FF, 1, get_slice_int(8, n, 0)); // @fork choose-store-x00000000000094ff @join resume-store-x00000000000094ff
  ()
}

function write_second(n : range(1, 2)) -> unit =
  foreach (i from 0 to n - 1) {
    let _ = store((), 64, 0x0000000000009500 + get_slice_int(64, i, 0), 1, 0xB2);
    ()
  }

function write_final(data : bits(8)) -> bits(8) = {
  let _ = store((), 64, 0x0000000000009600, 1, data);
  data
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let n : range(1, 2) = if x == 0b1 then 2 else 1; // @fork choose-n-range
  write_first(n); // @fork choose-write-first-n @join resume-write-first-n
  write_middle(n); // @join resume-write-middle-n
  write_second(n); // @fork choose-write-second-n
  out_value = write_final(get_slice_int(8, n, 0)); // @fork choose-out-value-write-final @join resume-out-value-write-final @join resume-out-value-write-final-2
  true
}
