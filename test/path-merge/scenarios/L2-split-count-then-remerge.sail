// --- TOML
// sequential_ram = true
// title = "段数由地址低位决定：入口按段数拆开，出口再合并"
// intent = "R3＋R5：模仿 split_misaligned 与 vmem_write_addr 的 repeat；段数 n∈{1,2,4} 是循环控制变量，进入循环前按值分开，每支轮数具体；各支结束后合并，写事件带守卫。"
// inputs = { path_low = 2 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "write_segments", arg = 0, values = [1, 2, 4] }]
// must_merge = "三种段数的循环出口汇合为一条路径；各次子写为带守卫的写事件。"
// must_not_merge = "段数 n 在进入 repeat 前不合成 ite：合并后循环次数变成符号，每轮都要判定继续或退出（H5 回边问题、STORE 写根逐段变慢的来源）。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b001" }, writes = [{ address = "0x2000", bytes = 4, data = "0xdeadbeef" }] },
//   { input = [1], values = { out_value = "#b100" }, writes = [{ address = "0x2000", bytes = 1, data = "0xef" }, { address = "0x2001", bytes = 1, data = "0xbe" }, { address = "0x2002", bytes = 1, data = "0xad" }, { address = "0x2003", bytes = 1, data = "0xde" }] },
//   { input = [2], values = { out_value = "#b010" }, writes = [{ address = "0x2000", bytes = 2, data = "0xbeef" }, { address = "0x2002", bytes = 2, data = "0xdead" }] },
//   { input = [3], values = { out_value = "#b100" }, writes = [{ address = "0x2000", bytes = 1, data = "0xef" }, { address = "0x2001", bytes = 1, data = "0xbe" }, { address = "0x2002", bytes = 1, data = "0xad" }, { address = "0x2003", bytes = 1, data = "0xde" }] },
// ]
//
// [[capability_xfails]]
// mode = "recursive"
// checks = { symbolic_loop_decisions = "R3：子写循环仍按符号段数判定是否继续", loop_entries = "R3：三个段数共用一次入口调用" }
//
// [[capability_xfails]]
// mode = "flat"
// checks = { symbolic_loop_decisions = "R3：子写循环仍按符号段数判定是否继续", loop_entries = "R3：三个段数共用一次入口调用" }
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : forall 'n, 'n in {1, 2, 4}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
register path_low : bits(2)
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

function prop(low : bits(2)) -> bool = {
  path_low = low;
  let data : bits(32) = 0xDEADBEEF;
  let ('n, 'bytes) = split(low);
  let count = write_segments(n, bytes, data);
  out_value = count;
  count == (if low == 0b00 then 0b001 else if low == 0b10 then 0b010 else 0b100)
}
