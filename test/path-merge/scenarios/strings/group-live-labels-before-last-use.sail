// --- TOML
// title = "合并仍需读取的字符串"
// intent = "两侧子区域将不同标签传给外层。encode_label 按各输入的守卫读取相应字符串。"
// inputs = { path_a = 1, path_z = 1, path_w = 1 }
// must_merge = "每个子区域共用自己的续接，外层 encode_label 覆盖全部输入。"
// expect_local_rejections = []
//
// expected_outcomes = [
//   { input = [0, 0, 0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 0, 1], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 1, 0], values = { out_value = "#b11" }, accesses = [] },
//   { input = [0, 1, 1], values = { out_value = "#b11" }, accesses = [] },
//   { input = [1, 0, 0], values = { out_value = "#b10" }, accesses = [] },
//   { input = [1, 0, 1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [1, 1, 0], values = { out_value = "#b10" }, accesses = [] },
//   { input = [1, 1, 1], values = { out_value = "#b01" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_after_z", off = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1]]], merged = [[[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1]]] },
//   { probe = "probe_join_after_w", off = [[[1, 0, 0], [1, 1, 0]], [[1, 0, 1], [1, 1, 1]]], merged = [[[1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]] },
//   { probe = "encode_label", off = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1]], [[1, 0, 0], [1, 1, 0]], [[1, 0, 1], [1, 1, 1]]], merged = [[[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_a : bits(1)
register path_z : bits(1)
register path_w : bits(1)
register out_value : bits(2)

function encode_label(r : bits(1), label : string) -> bits(2) =
  r @ (if label == "p" then 0b0 else 0b1) // @fork choose-r-label @join resume-r-label

function probe_join_after_z() -> unit = ()

function probe_join_after_w() -> unit = ()

function prop(a : bits(1), z : bits(1), w : bits(1)) -> bool = {
  path_a = a;
  path_z = z;
  path_w = w;
  var label : string = "init";
  var r : bits(1) = 0b0;
  if a == 0b0 then { // @fork choose-a-b0
    if z == 0b0 then { label = "p"; r = 0b0 } else { label = "q"; r = 0b1 }; // @fork choose-z-b0
    probe_join_after_z() // @join resume-probe-join-after-z
  } else {
    if w == 0b0 then { label = "p"; r = 0b1 } else { label = "q"; r = 0b0 }; // @fork choose-w-b0
    probe_join_after_w() // @join resume-probe-join-after-w
  };
  out_value = encode_label(r, label); // @join resume-out-value-encode-label @join resume-out-value-encode-label-2
  let expected : bits(2) =
    if a == 0b0 then (if z == 0b0 then 0b00 else 0b11) else (if w == 0b0 then 0b10 else 0b01); // @fork choose-a-b0-2 @fork choose-a-b0-3 @fork choose-a-b0-4
  out_value == expected // @join resume-out-value-expected
}
