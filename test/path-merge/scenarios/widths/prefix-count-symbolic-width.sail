// --- TOML
// title = "以前缀置位数构造两种宽度的向量元素"
// intent = "最低三位各有一个置位。前三位的计数 3 在 1 位上截断为 1，在 8 位上保留为 3。"
// inputs = { path_wide = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b00000001" }, accesses = [] },
//   { input = [1], values = { out_value = "#b00000011" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_count_input", off = [[[0]], [[1]]], merged = [["*"]] },
//   { probe = "probe_count_result", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// must_merge = "两个宽度共用一次前缀计数和一次结果消费。"
// ---
default Order dec
$include <prelude.sail>

val prefix_counts = pure "prefix_popcount" : forall 'w, 'w > 0. (bits(4), int('w)) -> vector(4, bits('w))

register path_wide : bits(1)
register out_value : bits(8)

function probe_count_input() -> unit = ()
function probe_count_result() -> unit = ()

function prop(wide : bits(1)) -> bool = {
  path_wide = wide;
  let 'w = if wide == 0b0 then 1 else 8; // @fork choose-w-wide @join resume-w-wide
  probe_count_input();
  let counts = prefix_counts(0b0111, w); // @fork choose-counts-prefix-counts @join resume-counts-prefix-counts
  out_value = sail_zero_extend(counts[3], 8);
  probe_count_result();
  out_value == sail_shiftright(0x0301, 8 * unsigned(wide))[7 .. 0]
}
