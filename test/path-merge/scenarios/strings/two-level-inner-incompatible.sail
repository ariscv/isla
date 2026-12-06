// --- TOML
// title = "内外两次汇合保留字符串及位值"
// intent = "内层 z 分支分别写入 p 和 q，外层 a 分支可写入同一个 p。encode_label 同时读出每个输入对应的字符串与位值。"
// inputs = { path_a = 1, path_z = 1 }
// must_merge = "a=0 的两个输入先在内层汇合，所有输入共用 encode_label。"
// expect_local_rejections = []
//
//
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b11" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b10" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b10" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "encode_label", off = [[[0, 0]], [[0, 1]], [[1, 0], [1, 1]]], merged = [[[0, 0], [0, 1], [1, 0], [1, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_a : bits(1)
register path_z : bits(1)
register out_value : bits(2)

function encode_label(r : bits(1), label : string) -> bits(2) =
  r @ (if label == "p" then 0b0 else 0b1) // @fork choose-r-label @join resume-r-label

function prop(a : bits(1), z : bits(1)) -> bool = {
  path_a = a;
  path_z = z;
  var label : string = "init";
  var r : bits(1) = 0b0;
  if a == 0b0 then { // @fork choose-a-b0
    // 内层两臂写入不同字符串，汇合后按 z 的守卫读取。
    if z == 0b0 then { label = "p"; r = 0b0 } else { label = "q"; r = 0b1 } // @fork choose-z-b0
  } else {
    label = "p";
    r = 0b1
  };
  out_value = encode_label(r, label); // @join resume-out-value-encode-label
  let expected : bits(2) = if a == 0b0 then (if z == 0b0 then 0b00 else 0b11) else 0b10; // @fork choose-expected-a @fork choose-expected-a-2
  out_value == expected // @join resume-out-value-expected
}
