// --- TOML
// sequential_ram = true
// title = "段数与写入数据同时不同：只按段数拆，数据仍合并"
// intent = "path_low 决定段数（控制变量），path_v 决定写入数据（数据）。八个输入共享三种段数，循环入口应有 3 支，关闭合并时有 6 条完成路径。每支内写入数据是带守卫的值。三种段数各含两种数据，循环出口共用一次计数写回。"
// inputs = { path_low = 2, path_v = 1 }
// expect_paths_unmerged = 6
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "write_segments", arg = 0, values = [1, 2, 4] }]
// must_merge = "path_v 的两种取值只影响写入数据，在每个段数分支内合并；循环结束后三支再合并为一条。"
// must_not_merge = "段数不在进入循环前合并。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b001" }, accesses = [{ operation = "write", address = "0x2000", bytes = 4, data = "0x01234567" }] },
//   { input = [0, 1], values = { out_value = "#b001" }, accesses = [{ operation = "write", address = "0x2000", bytes = 4, data = "0xdeadbeef" }] },
//   { input = [1, 0], values = { out_value = "#b100" }, accesses = [{ operation = "write", address = "0x2000", bytes = 1, data = "0x67" }, { operation = "write", address = "0x2001", bytes = 1, data = "0x45" }, { operation = "write", address = "0x2002", bytes = 1, data = "0x23" }, { operation = "write", address = "0x2003", bytes = 1, data = "0x01" }] },
//   { input = [1, 1], values = { out_value = "#b100" }, accesses = [{ operation = "write", address = "0x2000", bytes = 1, data = "0xef" }, { operation = "write", address = "0x2001", bytes = 1, data = "0xbe" }, { operation = "write", address = "0x2002", bytes = 1, data = "0xad" }, { operation = "write", address = "0x2003", bytes = 1, data = "0xde" }] },
//   { input = [2, 0], values = { out_value = "#b010" }, accesses = [{ operation = "write", address = "0x2000", bytes = 2, data = "0x4567" }, { operation = "write", address = "0x2002", bytes = 2, data = "0x0123" }] },
//   { input = [2, 1], values = { out_value = "#b010" }, accesses = [{ operation = "write", address = "0x2000", bytes = 2, data = "0xbeef" }, { operation = "write", address = "0x2002", bytes = 2, data = "0xdead" }] },
//   { input = [3, 0], values = { out_value = "#b100" }, accesses = [{ operation = "write", address = "0x2000", bytes = 1, data = "0x67" }, { operation = "write", address = "0x2001", bytes = 1, data = "0x45" }, { operation = "write", address = "0x2002", bytes = 1, data = "0x23" }, { operation = "write", address = "0x2003", bytes = 1, data = "0x01" }] },
//   { input = [3, 1], values = { out_value = "#b100" }, accesses = [{ operation = "write", address = "0x2000", bytes = 1, data = "0xef" }, { operation = "write", address = "0x2001", bytes = 1, data = "0xbe" }, { operation = "write", address = "0x2002", bytes = 1, data = "0xad" }, { operation = "write", address = "0x2003", bytes = 1, data = "0xde" }] },
// ]
//
// join_probes = [
//   { probe = "finish_value", off = [[[0, 0]], [[0, 1]], [[2, 0]], [[2, 1]], [[1, 0], [3, 0]], [[1, 1], [3, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : forall 'n, 'n in {1, 2, 4}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
register path_low : bits(2)
register path_v : bits(1)
register out_value : bits(3)

function split(low : bits(2)) -> {'n 'b, 'n * 'b == 4 & 'b in {1, 2, 4}. (int('n), int('b))} =
  if low == 0b00 then (1, 4) else if low == 0b10 then (2, 2) else (4, 1) // @fork choose-low-b00 @fork choose-low-b00-2

val write_segments : forall 'n 'b, 'n * 'b == 4 & 'b in {1, 2, 4}. (int('n), int('b), bits(32)) -> bits(3)
function write_segments(n, bytes, data) = {
  var i : range(0, 'n - 1) = 0;
  var finished : bool = false;
  var count : bits(3) = 0b000;
  repeat {
    let off = i;
    let _ = store((), 64, 0x0000000000002000 + get_slice_int(64, off * bytes, 0), bytes, // @fork choose-store-x0000000000002000 @fork choose-store-x0000000000002000-2 @fork choose-store-x0000000000002000-3 @fork choose-store-x0000000000002000-4 @join resume-store-x0000000000002000 @join resume-store-x0000000000002000-2 @join resume-store-x0000000000002000-3 @join resume-store-x0000000000002000-4
                  data[8 * (off + 1) * bytes - 1 .. 8 * off * bytes]); // @fork choose-data-off @fork choose-data-off-2 @fork choose-data-off-3 @fork choose-data-off-4 @join resume-data-off @join resume-data-off-2 @join resume-data-off-3 @join resume-data-off-4
    count = count + 0b001;
    if off == n - 1 then finished = true else i = off + 1
  } until finished;
  count
}

function finish_value(value : bits(3)) -> bits(3) = value

function prop(low : bits(2), v : bits(1)) -> bool = {
  path_low = low;
  path_v = v;
  let data : bits(32) = if v == 0b1 then 0xDEADBEEF else 0x01234567; // @fork choose-data-v
  let ('n, 'bytes) = split(low); // @join resume-n-bytes
  let count = write_segments(n, bytes, data); // @fork choose-count-write-segments
  out_value = finish_value(count); // @join resume-out-value-finish-value
  count == (if low == 0b00 then 0b001 else if low == 0b10 then 0b010 else 0b100) // @fork choose-count-low @fork choose-count-low-2 @join resume-count-low
}
