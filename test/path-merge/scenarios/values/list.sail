// --- TOML
// title = "读取等长列表的首项"
// intent = "两臂都是单元素列表，首项等于 x，匹配后在高位拼 1。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两个列表都只有一个元素，其值可由守卫选择。"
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

val push_bit = {c: "cons"} : (bits(1), list(bits(1))) -> list(bits(1))

register path_x : bits(1)
register out_value : bits(2)

function write_and_check(v : list(bits(1)), x : bits(1)) -> bool = {
  out_value = match v { hd :: [||] => 0b1 @ hd, _ => 0b00 };
  out_value == (0b1 @ x)
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : list(bits(1)) = if x == 0b0 then push_bit(0b0, [||]) else push_bit(0b1, [||]); // @fork choose-v-list
  write_and_check(v, x) // @join resume-write-and-check-v
}
