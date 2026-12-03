// --- TOML
// title = "比较不同枚举成员"
// intent = "Red 映射为假，Blue 映射为真。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "可用有限标签按输入选出枚举成员。"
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

enum Colour = { Red, Blue }

register path_x : bits(1)
register out_value : bool

function write_and_check(value : bool, x : bits(1)) -> bool = {
  out_value = value;
  out_value == (x == 0b1)
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : Colour = if x == 0b0 then Red else Blue; // @fork choose-v-colour
  let value : bool = match v { Red => false, Blue => true }; // @fork choose-value-bool @join resume-value-bool @join resume-value-bool-2
  write_and_check(value, x)
}
