// --- TOML
// title = "顺序区域传递字符串后共用续接"
// intent = "第一个区域产生 s1，第二个区域按 b 保持或翻转标签，最后只调用一次 finish。"
// inputs = { path_a = 1, path_b = 1 }
// expect_paths_unmerged = 4
// reverse_region_ready = true
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b11" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b10" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_first_choice", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
//   { probe = "finish", off = [[[0, 0]], [[0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_a : bits(1)
register path_b : bits(1)
register out_value : bits(2)

function finish(a : bits(1), s2 : string) -> bits(2) =
  a @ (if s2 == "p" then 0b0 else 0b1) // @fork choose-a-s2 @join resume-a-s2

function probe_join_first_choice() -> unit = ()

function prop(a : bits(1), b : bits(1)) -> bool = {
  path_a = a;
  path_b = b;
  var s1 : string = "init";
  var s2 : string = "init";
  if a == 0b0 then { s1 = "p" } else { s1 = "q" }; // @fork choose-a-b0
  probe_join_first_choice(); // @join resume-probe-join-first-choice
  if b == 0b0 then { s2 = s1 } else { s2 = if s1 == "p" then "q" else "p" }; // @fork choose-b-b0 @fork choose-b-b0-2 @join resume-b-b0
  // 续点在比较 s2 之前，此时 s1 已死，s2 仍活跃。
  out_value = finish(a, s2); // @join resume-out-value-finish
  let expected : bits(2) = a @ xor_vec(a, b);
  out_value == expected
}
