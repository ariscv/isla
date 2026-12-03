// --- TOML
// title = "内外分支的字符串汇合后共用续接"
// intent = "三个分支出口携带 p 或 q，汇合后只调用一次 finish。"
// inputs = { path_a = 1, path_z = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b11" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b10" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b10" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_inner", off = [[[0, 0]], [[0, 1]]], merged = [[[0, 0], [0, 1]]] },
//   { probe = "finish", off = [[[0, 0]], [[0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_a : bits(1)
register path_z : bits(1)
register out_value : bits(2)

function finish(r : bits(1), label : string) -> bits(2) =
  r @ (if label == "p" then 0b0 else 0b1) // @fork choose-r-label @join resume-r-label

function probe_join_inner() -> unit = ()

function prop(a : bits(1), z : bits(1)) -> bool = {
  path_a = a;
  path_z = z;
  var label : string = "init";
  var r : bits(1) = 0b0;
  if a == 0b0 then { // @fork choose-a-b0
    if z == 0b0 then { label = "p"; r = 0b0 } else { label = "q"; r = 0b1 }; // @fork choose-z-b0
    probe_join_inner() // @join resume-probe-join-inner
  } else {
    label = "p";
    r = 0b1
  };
  out_value = finish(r, label); // @join resume-out-value-finish
  let expected : bits(2) = if a == 0b0 then (if z == 0b0 then 0b00 else 0b11) else 0b10; // @fork choose-expected-a @fork choose-expected-a-2
  out_value == expected // @join resume-out-value-expected
}
