// --- TOML
// title = "比较同一标签的不同字符串"
// intent = "两臂均取 P，解包后分别得到 a 和 c，仅后者等于 c。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "P 的负载按 x 选择原字符串，解包后与 c 比较仅在 x=1 时为真。"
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

union U = { P : string }

register path_x : bits(1)
register out_value : bool

function write_and_check(value : bool, x : bits(1)) -> bool = {
  out_value = value;
  out_value == (x == 0b1)
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : U = if x == 0b0 then P("a") else P("c"); // @fork choose-v-u
  let value : bool = match v { P(s) => s == "c" }; // @join resume-value-bool
  write_and_check(value, x)
}
