// --- TOML
// title = "循环按最低置位提前返回"
// intent = "四个提前返回位置与未命中的出口汇合后，调用方只执行一次写回。"
// inputs = { path_x = 4 }
// expect_paths_unmerged = 5
// expect_paths_merged = 1
// expect_rejections = [{ reason = "NoJoin", count = 0 }, { reason = "RegionEscaped", count = 0 }, { reason = "Exit", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x07" }, accesses = [] },
//   { input = [1], values = { out_value = "#x00" }, accesses = [] },
//   { input = [2], values = { out_value = "#x01" }, accesses = [] },
//   { input = [3], values = { out_value = "#x00" }, accesses = [] },
//   { input = [4], values = { out_value = "#x02" }, accesses = [] },
//   { input = [5], values = { out_value = "#x00" }, accesses = [] },
//   { input = [6], values = { out_value = "#x01" }, accesses = [] },
//   { input = [7], values = { out_value = "#x00" }, accesses = [] },
//   { input = [8], values = { out_value = "#x03" }, accesses = [] },
//   { input = [9], values = { out_value = "#x00" }, accesses = [] },
//   { input = [10], values = { out_value = "#x01" }, accesses = [] },
//   { input = [11], values = { out_value = "#x00" }, accesses = [] },
//   { input = [12], values = { out_value = "#x02" }, accesses = [] },
//   { input = [13], values = { out_value = "#x00" }, accesses = [] },
//   { input = [14], values = { out_value = "#x01" }, accesses = [] },
//   { input = [15], values = { out_value = "#x00" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[1], [3], [5], [7], [9], [11], [13], [15]], [[2], [6], [10], [14]], [[4], [12]], [[8]], [[0]]], merged = [["*"]] },
//   { probe = "probe_join_loop_fallthrough", off = [[[0]]], merged = [[[0]]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(4)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function probe_join_loop_fallthrough() -> unit = ()

function find(v : bits(4)) -> bits(8) = {
  foreach (i from 0 to 3) {
    if v[i] == bitone then return get_slice_int(8, i, 0) // @fork choose-v-i
  };
  probe_join_loop_fallthrough();
  0x07
}

function prop(x : bits(4)) -> bool = {
  path_x = x;
  finish(find(x))
}
