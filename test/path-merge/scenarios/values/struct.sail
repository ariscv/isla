// --- TOML
// title = "读取结构体的两个字段"
// intent = "hi 恒为 1，lo 等于 x，按 hi、lo 拼接。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "字段同型且 lo 的差异可以用一位表示。"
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

struct Pair = { hi : bits(1), lo : bits(1) }

register path_x : bits(1)
register out_value : bits(2)

function write_and_check(v : Pair, x : bits(1)) -> bool = {
  out_value = v.hi @ v.lo;
  out_value == (0b1 @ x)
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : Pair = if x == 0b0 then struct { hi = 0b1, lo = 0b0 } else struct { hi = 0b1, lo = 0b1 }; // @fork choose-v-pair
  write_and_check(v, x) // @join resume-write-and-check-v
}
