// --- TOML
// title = "读回不同具体整数"
// intent = "x=0 取 3，x=1 取 7，截取低三位得到 011、111。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两个三位非负整数都能无损表示为有守卫的整数。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b011" }, accesses = [] },
//   { input = [1], values = { out_value = "#b111" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_and_check", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(3)

function write_and_check(v : range(0, 7), x : bits(1)) -> bool = {
  out_value = get_slice_int(3, v, 0); // @fork choose-out-value-get-slice-int @join resume-out-value-get-slice-int
  out_value == (x @ 0b11)
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : range(0, 7) = if x == 0b0 then 3 else 7; // @fork choose-v-range
  write_and_check(v, x) // @join resume-write-and-check-v
}
