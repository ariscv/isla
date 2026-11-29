// --- TOML
// sequential_ram = true
// title = "按地址低位拆成 1、2、4 次子写的循环"
// intent = "模仿 split_misaligned 与 vmem_write_addr 的 repeat 循环：次数与每次宽度都由同一个符号输入决定。三种段数各走 1、2、4 轮，再共用计数写回。"
// loop_entries = [{ function = "begin_segments", arg = 0, values = [1, 2, 4] }, { function = "observe_segment", arg = 1, values = [1, 2, 2, 4, 4, 4, 4] }, { function = "observe_segment", arg = 0, values = [0, 0, 0, 1, 1, 2, 3] }]
// tail_function = "finish_value"
// inputs = { path_low = 2 }
// reason = "长跑配置下延后义务前缀逐条重拼全部断言，debug 构建中途退出；修复见 perf/deferred-prefix-20261128"
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// must_merge = "迭代次数不同的循环出口汇合为一条路径；各次子写为带守卫的写事件，不按写宽在顶层分叉。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b001" }, writes = [{ address = "0x2000", bytes = 4, data = "0xdeadbeef" }] },
//   { input = [1], values = { out_value = "#b100" }, writes = [{ address = "0x2000", bytes = 1, data = "0xef" }, { address = "0x2001", bytes = 1, data = "0xbe" }, { address = "0x2002", bytes = 1, data = "0xad" }, { address = "0x2003", bytes = 1, data = "0xde" }] },
//   { input = [2], values = { out_value = "#b010" }, writes = [{ address = "0x2000", bytes = 2, data = "0xbeef" }, { address = "0x2002", bytes = 2, data = "0xdead" }] },
//   { input = [3], values = { out_value = "#b100" }, writes = [{ address = "0x2000", bytes = 1, data = "0xef" }, { address = "0x2001", bytes = 1, data = "0xbe" }, { address = "0x2002", bytes = 1, data = "0xad" }, { address = "0x2003", bytes = 1, data = "0xde" }] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : forall 'n, 'n in {1, 2, 4}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
register path_low : bits(2)
register out_value : bits(3)

function split(low : bits(2)) -> {'n 'b, 'n * 'b == 4 & 'b in {1, 2, 4}. (int('n), int('b))} =
  if low == 0b00 then (1, 4) else if low == 0b10 then (2, 2) else (4, 1)

function begin_segments(n : int) -> unit = ()

function observe_segment(i : int, n : int) -> unit = ()

function finish_value(value : bits(3)) -> bits(3) = value

function prop(low : bits(2)) -> bool = {
  path_low = low;
  let data : bits(32) = 0xDEADBEEF;
  let ('n, 'bytes) = split(low);
  var i : range(0, 'n - 1) = 0;
  var finished : bool = false;
  var count : bits(3) = 0b000;
  begin_segments('n);
  repeat {
    let off = i;
    observe_segment(off, 'n);
    let _ = store((), 64, 0x0000000000002000 + get_slice_int(64, off * bytes, 0), bytes,
                  data[8 * (off + 1) * bytes - 1 .. 8 * off * bytes]);
    count = count + 0b001;
    if off == 'n - 1 then finished = true else i = off + 1
  } until finished;
  out_value = finish_value(count);
  count == (if low == 0b00 then 0b001 else if low == 0b10 then 0b010 else 0b100)
}
