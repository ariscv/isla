// --- TOML
// title = "相同轮数的不同起点共享一次展开"
// intent = "两组不同下标各走一轮，另外两组分别走零轮和两轮。核对每轮从实际下标计算数据。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// loop_entries = [{ function = "item_at", arg = 0, values = ["symbolic", "symbolic", "symbolic"] }]
// must_merge = "两个一轮区间共用一次循环体调用，循环体总共运行三次。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x00" }, writes = [] },
//   { input = [1], values = { out_value = "#x00" }, writes = [] },
//   { input = [2], values = { out_value = "#x01" }, writes = [] },
//   { input = [3], values = { out_value = "#x01" }, writes = [] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register out_value : bits(8)

function item_at(i : range(0, 4)) -> bits(8) = get_slice_int(8, i, 0)

function prop(x : bits(2)) -> bool = {
  path_x = x;
  let first : range(0, 1) = if x[0] == bitone then 1 else 0;
  let last : range(0, 1) = if x[1] == bitone then 1 else 0;
  var total : bits(8) = 0x00;
  foreach (i from first to last) {
    total = total + item_at(i)
  };
  out_value = total;
  true
}
