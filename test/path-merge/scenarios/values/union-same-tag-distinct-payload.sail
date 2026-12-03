// --- TOML
// title = "区分 union 的相同标签与不同负载"
// intent = "两臂均取 P，负载为 x，匹配 P 后在负载高位拼 1。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "标签与一位负载都可按输入确定。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b10" }, accesses = [] },
//   { input = [1], values = { out_value = "#b11" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_and_check", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

union U = { P : bits(1), Q : unit }

register path_x : bits(1)
register out_value : bits(2)

function write_and_check(v : U, x : bits(1)) -> bool = {
  out_value = match v { P(b) => 0b1 @ b, Q() => 0b00 };
  out_value == (0b1 @ x)
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : U = if x == 0b0 then P(0b0) else P(0b1); // @fork choose-v-u
  write_and_check(v, x) // @join resume-write-and-check-v
}
