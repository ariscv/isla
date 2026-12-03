// --- TOML
// title = "合并后继续消费不同的具体字符串"
// intent = "x=0 选 zero，比较成功后写 0；x=1 选 one，写 1。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// must_merge = "字符串的选择由输入决定，并能在后续比较时恢复。"
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1], values = { out_value = "#b1" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_and_check", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(1)

function write_and_check(value : bits(1), x : bits(1)) -> bool = {
  out_value = value;
  out_value == x
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let label = if x == 0b0 then "zero" else "one"; // @fork choose-label-x
  let value : bits(1) = if label == "zero" then 0b0 else 0b1; // @fork choose-value-label @join resume-value-label
  write_and_check(value, x) // @join resume-write-and-check-value
}
