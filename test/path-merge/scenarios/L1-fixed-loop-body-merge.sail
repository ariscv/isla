// --- TOML
// title = "常量四轮循环，每轮内的分支照常汇合"
// intent = "R2：次数写死的循环等价于展开，每轮按输入位决定是否加一，轮内菱形逐轮汇合。"
// inputs = { path_x = 4 }
// expect_paths_unmerged = 16
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "count_ones", arg = 0, values = ["symbolic"] }]
// tail_function = "round_join"
// tail_function_calls = { off = 30, merged = 4 }
// must_merge = "循环变量 i 始终为具体值；每轮的加一与不加汇合为数据差异，最终一条路径。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b000" }, writes = [] },
//   { input = [1], values = { out_value = "#b001" }, writes = [] },
//   { input = [2], values = { out_value = "#b001" }, writes = [] },
//   { input = [3], values = { out_value = "#b010" }, writes = [] },
//   { input = [4], values = { out_value = "#b001" }, writes = [] },
//   { input = [5], values = { out_value = "#b010" }, writes = [] },
//   { input = [6], values = { out_value = "#b010" }, writes = [] },
//   { input = [7], values = { out_value = "#b011" }, writes = [] },
//   { input = [8], values = { out_value = "#b001" }, writes = [] },
//   { input = [9], values = { out_value = "#b010" }, writes = [] },
//   { input = [10], values = { out_value = "#b010" }, writes = [] },
//   { input = [11], values = { out_value = "#b011" }, writes = [] },
//   { input = [12], values = { out_value = "#b010" }, writes = [] },
//   { input = [13], values = { out_value = "#b011" }, writes = [] },
//   { input = [14], values = { out_value = "#b011" }, writes = [] },
//   { input = [15], values = { out_value = "#b100" }, writes = [] },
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
    if x[i] == bitone then count = count + 0b001 else ();
    count = round_join(count)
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
