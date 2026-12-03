// --- TOML
// title = "辨别 Some 和 None"
// intent = "x=0 取 None 并写 00，x=1 取 Some(1) 并写 11。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "可选值的标签由 x 唯一决定，Some 的负载为一位。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [1], values = { out_value = "#b11" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_and_check", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

$include <option.sail>

register path_x : bits(1)
register out_value : bits(2)

function write_and_check(value : bits(2), x : bits(1)) -> bool = {
  out_value = value;
  out_value == (x @ x)
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : option(bits(1)) = if x == 0b0 then None() else Some(0b1); // @fork choose-v-option
  let value : bits(2) = match v { Some(b) => 0b1 @ b, None() => 0b00 }; // @fork choose-value-v @join resume-value-v @join resume-value-v-2
  write_and_check(value, x)
}
