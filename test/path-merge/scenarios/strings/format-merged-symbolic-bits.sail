// --- TOML
// title = "格式化合并后的符号位向量"
// intent = "先在固定零与符号 x 间选择，再格式化。核对选择的位向量以及格式化文本与二进制 01 文本的比较结果。"
// inputs = { path_choose = 1, path_x = 2 }
// registers = ["formatted_match"]
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00", formatted_match = "false" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#x00", formatted_match = "false" }, accesses = [] },
//   { input = [0, 2], values = { out_value = "#x00", formatted_match = "false" }, accesses = [] },
//   { input = [0, 3], values = { out_value = "#x00", formatted_match = "false" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x00", formatted_match = "false" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#x01", formatted_match = "true" }, accesses = [] },
//   { input = [1, 2], values = { out_value = "#x02", formatted_match = "false" }, accesses = [] },
//   { input = [1, 3], values = { out_value = "#x03", formatted_match = "false" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_before_format", off = [[[0, 0], [0, 1], [0, 2], [0, 3]], [[1, 0], [1, 1], [1, 2], [1, 3]]], merged = [["*"]] },
//   { probe = "finish", off = [[[0, 0], [0, 1], [0, 2], [0, 3]], [[1, 0], [1, 1], [1, 2], [1, 3]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_choose : bits(1)
register path_x : bits(2)
register out_value : bits(8)
register formatted_match : bool

function finish(value : bits(2), matches : bool) -> bool = {
  out_value = sail_zero_extend(value, 8);
  formatted_match = matches;
  true
}

function probe_before_format() -> unit = ()

function prop(choose : bits(1), x : bits(2)) -> bool = {
  path_choose = choose;
  path_x = x;
  let value = if choose == 0b0 then 0b00 else x; // @fork choose-value-choose
  probe_before_format(); // @join resume-probe-before-format
  let text = bits_str(value);
  finish(value, text == bits_str(0b01))
}
