// --- TOML
// sequential_ram = true
// title = "段数与写入数据同时不同：只按段数拆，数据仍合并"
// intent = "R3＋R4：path_low 决定段数（控制变量），path_v 决定写入数据（数据）。八个输入共享三种段数，循环入口应有 3 支，关闭合并时有 6 条完成路径。每支内写入数据是带守卫的值。"
// inputs = { path_low = 2, path_v = 1 }
// expect_paths_unmerged = 6
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "write_segments", arg = 0, values = [1, 2, 4] }]
// must_merge = "path_v 的两种取值只影响写入数据，在每个段数分支内合并；循环结束后三支再合并为一条。"
// must_not_merge = "段数不在进入循环前合并。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b001" }, writes = [{ address = "0x2000", bytes = 4, data = "0x01234567" }] },
//   { input = [0, 1], values = { out_value = "#b001" }, writes = [{ address = "0x2000", bytes = 4, data = "0xdeadbeef" }] },
//   { input = [1, 0], values = { out_value = "#b100" }, writes = [{ address = "0x2000", bytes = 1, data = "0x67" }, { address = "0x2001", bytes = 1, data = "0x45" }, { address = "0x2002", bytes = 1, data = "0x23" }, { address = "0x2003", bytes = 1, data = "0x01" }] },
//   { input = [1, 1], values = { out_value = "#b100" }, writes = [{ address = "0x2000", bytes = 1, data = "0xef" }, { address = "0x2001", bytes = 1, data = "0xbe" }, { address = "0x2002", bytes = 1, data = "0xad" }, { address = "0x2003", bytes = 1, data = "0xde" }] },
//   { input = [2, 0], values = { out_value = "#b010" }, writes = [{ address = "0x2000", bytes = 2, data = "0x4567" }, { address = "0x2002", bytes = 2, data = "0x0123" }] },
//   { input = [2, 1], values = { out_value = "#b010" }, writes = [{ address = "0x2000", bytes = 2, data = "0xbeef" }, { address = "0x2002", bytes = 2, data = "0xdead" }] },
//   { input = [3, 0], values = { out_value = "#b100" }, writes = [{ address = "0x2000", bytes = 1, data = "0x67" }, { address = "0x2001", bytes = 1, data = "0x45" }, { address = "0x2002", bytes = 1, data = "0x23" }, { address = "0x2003", bytes = 1, data = "0x01" }] },
//   { input = [3, 1], values = { out_value = "#b100" }, writes = [{ address = "0x2000", bytes = 1, data = "0xef" }, { address = "0x2001", bytes = 1, data = "0xbe" }, { address = "0x2002", bytes = 1, data = "0xad" }, { address = "0x2003", bytes = 1, data = "0xde" }] },
// ]
//
// [[capability_xfails]]
// mode = "recursive"
// checks = { symbolic_loop_decisions = "R3：子写循环仍按符号段数判定是否继续", loop_entries = "R3：写入数据虽已汇合，三个段数也共用了一次入口调用" }
//
// [[capability_xfails]]
// mode = "flat"
// checks = { symbolic_loop_decisions = "R3：子写循环仍按符号段数判定是否继续", loop_entries = "R3：写入数据虽已汇合，三个段数也共用了一次入口调用" }
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : forall 'n, 'n in {1, 2, 4}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
register path_low : bits(2)
register path_v : bits(1)
register out_value : bits(3)

function split(low : bits(2)) -> {'n 'b, 'n * 'b == 4 & 'b in {1, 2, 4}. (int('n), int('b))} =
  if low == 0b00 then (1, 4) else if low == 0b10 then (2, 2) else (4, 1)

val write_segments : forall 'n 'b, 'n * 'b == 4 & 'b in {1, 2, 4}. (int('n), int('b), bits(32)) -> bits(3)
function write_segments(n, bytes, data) = {
  var i : range(0, 'n - 1) = 0;
  var finished : bool = false;
  var count : bits(3) = 0b000;
  repeat {
    let off = i;
    let _ = store((), 64, 0x0000000000002000 + get_slice_int(64, off * bytes, 0), bytes,
                  data[8 * (off + 1) * bytes - 1 .. 8 * off * bytes]);
    count = count + 0b001;
    if off == n - 1 then finished = true else i = off + 1
  } until finished;
  count
}

function prop(low : bits(2), v : bits(1)) -> bool = {
  path_low = low;
  path_v = v;
  let data : bits(32) = if v == 0b1 then 0xDEADBEEF else 0x01234567;
  let ('n, 'bytes) = split(low);
  let count = write_segments(n, bytes, data);
  out_value = count;
  count == (if low == 0b00 then 0b001 else if low == 0b10 then 0b010 else 0b100)
}
