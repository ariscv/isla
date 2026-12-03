// --- TOML
// title = "三个 I64 片段 3、符号值、7"
// intent = "x=1 取 y，x=0 取 3，其余取 7。三个片段共用一次三位切片。"
// inputs = { path_x = 2, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// must_merge = "3、unsigned(y)、7 按 x 选取。整数消费者均须使用活动守卫下的原整数，本例核对三位切片。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b011" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b011" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b000" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b001" }, accesses = [] },
//   { input = [2, 0], values = { out_value = "#b111" }, accesses = [] },
//   { input = [2, 1], values = { out_value = "#b111" }, accesses = [] },
//   { input = [3, 0], values = { out_value = "#b111" }, accesses = [] },
//   { input = [3, 1], values = { out_value = "#b111" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "project_integer", off = [[[1, 0], [1, 1]], [[0, 0], [0, 1]], [[2, 0], [2, 1], [3, 0], [3, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register path_y : bits(1)
register out_value : bits(3)

function project_integer(v : range(0, 7)) -> bits(3) =
  get_slice_int(3, v, 0)

function prop(x : bits(2), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let v : range(0, 7) = if x == 0b01 then unsigned(y) else if x == 0b00 then 3 else 7; // @fork choose-v-range @fork choose-v-range-2
  out_value = project_integer(v); // @join resume-out-value-project-integer
  let hi = x[1 .. 1];
  let lo = x[0 .. 0];
  out_value == (hi @ or_vec(hi, not_vec(lo)) @ or_vec(or_vec(hi, not_vec(lo)), y))
}
