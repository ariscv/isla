// --- TOML
// title = "读回不同布尔值"
// intent = "x=0 选假，x=1 选真。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "单个布尔表达式可以表示两臂的真值。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "false" }, accesses = [] },
//   { input = [1], values = { out_value = "true" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_and_check", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bool

function write_and_check(v : bool, x : bits(1)) -> bool = {
  out_value = v;
  out_value == (x == 0b1)
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : bool = if x == 0b0 then false else true; // @fork choose-v-bool
  write_and_check(v, x) // @join resume-write-and-check-v
}
