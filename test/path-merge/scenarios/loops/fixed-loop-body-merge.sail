// --- TOML
// title = "常量四轮循环，每轮内的分支照常汇合"
// intent = "次数写死的循环等价于展开，每轮按输入位决定是否加一，轮内菱形逐轮汇合。"
// inputs = { path_x = 4 }
// expect_paths_unmerged = 16
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "count_ones", arg = 0, values = ["symbolic"] }]
// must_merge = "循环变量 i 始终为具体值；每轮的加一与不加汇合为数据差异，最终一条路径。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b000" }, accesses = [] },
//   { input = [1], values = { out_value = "#b001" }, accesses = [] },
//   { input = [2], values = { out_value = "#b001" }, accesses = [] },
//   { input = [3], values = { out_value = "#b010" }, accesses = [] },
//   { input = [4], values = { out_value = "#b001" }, accesses = [] },
//   { input = [5], values = { out_value = "#b010" }, accesses = [] },
//   { input = [6], values = { out_value = "#b010" }, accesses = [] },
//   { input = [7], values = { out_value = "#b011" }, accesses = [] },
//   { input = [8], values = { out_value = "#b001" }, accesses = [] },
//   { input = [9], values = { out_value = "#b010" }, accesses = [] },
//   { input = [10], values = { out_value = "#b010" }, accesses = [] },
//   { input = [11], values = { out_value = "#b011" }, accesses = [] },
//   { input = [12], values = { out_value = "#b010" }, accesses = [] },
//   { input = [13], values = { out_value = "#b011" }, accesses = [] },
//   { input = [14], values = { out_value = "#b011" }, accesses = [] },
//   { input = [15], values = { out_value = "#b100" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "round_join", off = [[[0], [2], [4], [6], [8], [10], [12], [14]], [[1], [3], [5], [7], [9], [11], [13], [15]], [[0], [4], [8], [12]], [[1], [5], [9], [13]], [[2], [6], [10], [14]], [[3], [7], [11], [15]], [[0], [8]], [[1], [9]], [[2], [10]], [[3], [11]], [[4], [12]], [[5], [13]], [[6], [14]], [[7], [15]], [[0]], [[1]], [[2]], [[3]], [[4]], [[5]], [[6]], [[7]], [[8]], [[9]], [[10]], [[11]], [[12]], [[13]], [[14]], [[15]]], merged = [["*"], ["*"], ["*"], ["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(4)
register out_value : bits(3)

function round_join(count : bits(3)) -> bits(3) = count

function count_ones(x : bits(4)) -> bits(3) = {
  var count : bits(3) = 0b000;
  foreach (i from 0 to 3) {
    if x[i] == bitone then count = count + 0b001 else (); // @fork choose-x-i
    count = round_join(count) // @join resume-count-round-join
  };
  count
}

function prop(x : bits(4)) -> bool = {
  path_x = x;
  let count = count_ones(x);
  out_value = count;
  let low = sail_zero_extend(x[0 .. 0], 3) + sail_zero_extend(x[1 .. 1], 3);
  let high = sail_zero_extend(x[2 .. 2], 3) + sail_zero_extend(x[3 .. 3], 3);
  count == low + high
}
