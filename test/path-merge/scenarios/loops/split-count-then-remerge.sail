// --- TOML
// sequential_ram = true
// title = "段数由地址低位决定：入口按段数拆开，出口再合并"
// intent = "模仿 split_misaligned 与 vmem_write_addr 的 repeat；段数 n∈{1,2,4} 是循环控制变量，进入循环前按值分开，每支轮数具体；各支结束后合并，写事件带守卫。三种段数结束后只写回一次计数。"
// inputs = { path_low = 2 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "write_segments", arg = 0, values = [1, 2, 4] }]
// must_merge = "三种段数的循环出口汇合为一条路径；各次子写为带守卫的写事件。"
// must_not_merge = "段数 n 在进入 repeat 前不合成 ite：合并后循环次数变成符号，每轮都要判定继续或退出（非对齐拆分的符号回边问题、STORE 写根逐段变慢的来源）。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b001" }, accesses = [{ operation = "write", address = "0x2000", bytes = 4, data = "0xdeadbeef" }] },
//   { input = [1], values = { out_value = "#b100" }, accesses = [{ operation = "write", address = "0x2000", bytes = 1, data = "0xef" }, { operation = "write", address = "0x2001", bytes = 1, data = "0xbe" }, { operation = "write", address = "0x2002", bytes = 1, data = "0xad" }, { operation = "write", address = "0x2003", bytes = 1, data = "0xde" }] },
//   { input = [2], values = { out_value = "#b010" }, accesses = [{ operation = "write", address = "0x2000", bytes = 2, data = "0xbeef" }, { operation = "write", address = "0x2002", bytes = 2, data = "0xdead" }] },
//   { input = [3], values = { out_value = "#b100" }, accesses = [{ operation = "write", address = "0x2000", bytes = 1, data = "0xef" }, { operation = "write", address = "0x2001", bytes = 1, data = "0xbe" }, { operation = "write", address = "0x2002", bytes = 1, data = "0xad" }, { operation = "write", address = "0x2003", bytes = 1, data = "0xde" }] },
// ]
//
// join_probes = [
//   { probe = "probe_join_loop_exit", off = [[[0]], [[2]], [[1], [3]]], merged = [["*"]] },
//   { probe = "finish_value", off = [[[0]], [[2]], [[1], [3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : forall 'n, 'n in {1, 2, 4}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
register path_low : bits(2)
register out_value : bits(3)

function split(low : bits(2)) -> {'n 'b, 'n * 'b == 4 & 'b in {1, 2, 4}. (int('n), int('b))} =
  if low == 0b00 then (1, 4) else if low == 0b10 then (2, 2) else (4, 1) // @fork choose-low-b00 @fork choose-low-b00-2

val write_segments : forall 'n 'b, 'n * 'b == 4 & 'b in {1, 2, 4}. (int('n), int('b), bits(32)) -> bits(3)
function probe_join_loop_exit() -> unit = ()

function write_segments(n, bytes, data) = {
  var i : range(0, 'n - 1) = 0;
  var finished : bool = false;
  var count : bits(3) = 0b000;
  repeat { // @join resume-repeat
    let off = i;
    let _ = store((), 64, 0x0000000000002000 + get_slice_int(64, off * bytes, 0), bytes, // @fork choose-store-x0000000000002000 @fork choose-store-x0000000000002000-2 @fork choose-store-x0000000000002000-3 @fork choose-store-x0000000000002000-4 @join resume-store-x0000000000002000 @join resume-store-x0000000000002000-2 @join resume-store-x0000000000002000-3 @join resume-store-x0000000000002000-4
                  data[8 * (off + 1) * bytes - 1 .. 8 * off * bytes]); // @fork choose-data-off @fork choose-data-off-2 @fork choose-data-off-3 @fork choose-data-off-4 @join resume-data-off @join resume-data-off-2 @join resume-data-off-3 @join resume-data-off-4
    count = count + 0b001;
    if off == n - 1 then finished = true else i = off + 1
  } until finished;
  probe_join_loop_exit();
  count
}

function finish_value(value : bits(3)) -> bits(3) = value

function prop(low : bits(2)) -> bool = {
  path_low = low;
  let data : bits(32) = 0xDEADBEEF;
  let ('n, 'bytes) = split(low);
  let count = write_segments(n, bytes, data); // @fork choose-count-write-segments
  out_value = finish_value(count);
  count == (if low == 0b00 then 0b001 else if low == 0b10 then 0b010 else 0b100) // @fork choose-count-low @fork choose-count-low-2 @join resume-count-low
}
