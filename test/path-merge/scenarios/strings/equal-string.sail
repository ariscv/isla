// --- TOML
// title = "比较相同具体字符串"
// intent = "两臂均取 cat，与 cat 比较都为真。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两臂都提供同一个字符串。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "true" }, accesses = [] },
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

function write_and_check(v : string) -> bool = {
  out_value = v == "cat";
  out_value == true
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : string = if x == 0b0 then "cat" else "cat"; // @fork choose-v-string
  write_and_check(v) // @join resume-write-and-check-v
}
