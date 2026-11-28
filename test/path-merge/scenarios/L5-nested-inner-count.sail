// --- TOML
// sequential_ram = true
// title = "外层常量两轮，内层次数由每轮一个输入位决定"
// intent = "R3＋R5（嵌套）：外层循环变量始终具体；内层次数 1 或 2 由 path_x[j] 决定，是内层的控制变量，在内层入口按值拆开，内层结束后再合并，外层每轮都回到一条路径。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "write_inner", arg = 0, values = [1, 1, 2, 2] }]
// must_merge = "每个外层轮次结束时内层的两支合并；最终一条路径。"
// must_not_merge = "内层次数不在内层入口合成 ite。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b010" }, writes = [{ address = "0x7000", bytes = 1, data = "0x5a" }, { address = "0x7002", bytes = 1, data = "0x5a" }] },
//   { input = [1], values = { out_value = "#b011" }, writes = [{ address = "0x7000", bytes = 1, data = "0x5a" }, { address = "0x7001", bytes = 1, data = "0x5a" }, { address = "0x7002", bytes = 1, data = "0x5a" }] },
//   { input = [2], values = { out_value = "#b011" }, writes = [{ address = "0x7000", bytes = 1, data = "0x5a" }, { address = "0x7002", bytes = 1, data = "0x5a" }, { address = "0x7003", bytes = 1, data = "0x5a" }] },
//   { input = [3], values = { out_value = "#b100" }, writes = [{ address = "0x7000", bytes = 1, data = "0x5a" }, { address = "0x7001", bytes = 1, data = "0x5a" }, { address = "0x7002", bytes = 1, data = "0x5a" }, { address = "0x7003", bytes = 1, data = "0x5a" }] },
// ]
//
// [[capability_xfails]]
// mode = "recursive"
// checks = { symbolic_loop_decisions = "R3：两个外层轮次中的内层判定仍各带一个符号条件", loop_entries = "R3：每个外层轮次的内层入口只调用一次，缺少按段数 1 和 2 分开的入口" }
//
// [[capability_xfails]]
// mode = "flat"
// checks = { symbolic_loop_decisions = "R3：两个外层轮次中的内层判定仍各带一个符号条件", loop_entries = "R3：每个外层轮次的内层入口只调用一次，缺少按段数 1 和 2 分开的入口" }
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
register path_x : bits(2)
register out_value : bits(3)

val write_inner : forall 'm, 'm in {1, 2}. (int('m), int, bits(3)) -> bits(3)
function write_inner(m, j, prior_count) = {
  var count : bits(3) = prior_count;
  var k : range(0, 'm - 1) = 0;
  var finished : bool = false;
  repeat {
    let off = k;
    let _ = store((), 64, 0x0000000000007000 + get_slice_int(64, 2 * j + off, 0), 1, 0x5A);
    count = count + 0b001;
    if off == m - 1 then finished = true else k = off + 1
  } until finished;
  count
}

function prop(x : bits(2)) -> bool = {
  path_x = x;
  var count : bits(3) = 0b000;
  foreach (j from 0 to 1) {
    let 'm : range(1, 2) = if x[j] == bitone then 2 else 1;
    count = write_inner(m, j, count)
  };
  out_value = count;
  count == 0b010 + sail_zero_extend(x[0 .. 0], 3) + sail_zero_extend(x[1 .. 1], 3)
}
