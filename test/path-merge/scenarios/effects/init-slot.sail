// --- TOML
// initialized_registers = ["R"]
// title = "单臂初始化寄存器"
// intent = "x=0 时唯一一次写 R 将它初始化为 1，x=1 时保留未初始化槽。两臂都将 x 写入 out_value。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "按 x 保留 R 的初始化状态。x=0 时 R 已初始化为 1，x=1 时仍未初始化，首次读取才取得该臂的入口初值。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0" }, initialized = { R = true }, accesses = [{ register = "R", operation = "write", data = "#b1" }] },
//   { input = [1], values = { out_value = "#b1" }, initialized = { R = false }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_and_check", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register R : bits(1)

register path_x : bits(1)
register out_value : bits(1)

function write_and_check(x : bits(1)) -> bool = {
  out_value = x;
  true
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  if x == 0b0 then R = 0b1; // @fork choose-x-b0
  write_and_check(x) // @join resume-write-and-check-x
}
