// --- TOML
// title = "读回相同具体整数"
// intent = "两臂均取整数 3，截取低三位均为 011。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两臂的整数均为 3。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b011" }, accesses = [] },
//   { input = [1], values = { out_value = "#b011" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_and_check", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(3)

function write_and_check(v : range(0, 7)) -> bool = {
  out_value = get_slice_int(3, v, 0);
  out_value == 0b011
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : range(0, 7) = if x == 0b0 then 3 else 3; // @fork choose-v-range
  write_and_check(v) // @join resume-write-and-check-v
}
