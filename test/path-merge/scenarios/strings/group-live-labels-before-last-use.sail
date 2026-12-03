// --- TOML
// title = "字符串最后一次使用后合并结果"
// intent = "显式关闭不同具体值合并。同标签的片段共用一次 encode_label 调用。字符串在调用后失活，四个原始片段可以在函数出口交付一组。"
// inputs = { path_a = 1, path_z = 1, path_w = 1 }
// merge_concrete_values = false # 非缺省配置
// expect_local_rejections = [{ function = "prop", pc = 49, reason = "IncompatibleState" }, { function = "prop", pc = 28, reason = "IncompatibleState" }]
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "四条普通路径合成一个完整输入域，保留逐输入的两位输出。"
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
//   { probe = "probe_join_after_z", off = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1]]], merged = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1]]] },
//   { probe = "probe_join_after_w", off = [[[1, 0, 0], [1, 1, 0]], [[1, 0, 1], [1, 1, 1]]], merged = [[[1, 0, 0], [1, 1, 0]], [[1, 0, 1], [1, 1, 1]]] },
//   { probe = "encode_label", off = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1]], [[1, 0, 0], [1, 1, 0]], [[1, 0, 1], [1, 1, 1]]], merged = [[[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 1, 0]], [[0, 1, 0], [0, 1, 1], [1, 0, 1], [1, 1, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_a : bits(1)
register path_z : bits(1)
register path_w : bits(1)
register out_value : bits(2)

function encode_label(r : bits(1), label : string) -> bits(2) =
  r @ (if label == "p" then 0b0 else 0b1)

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
    probe_join_after_z()
  } else {
    if w == 0b0 then { label = "p"; r = 0b1 } else { label = "q"; r = 0b0 }; // @fork choose-w-b0
    probe_join_after_w()
  };
  out_value = encode_label(r, label); // @join resume-out-value-encode-label @join resume-out-value-encode-label-2
  let expected : bits(2) =
    if a == 0b0 then (if z == 0b0 then 0b00 else 0b11) else (if w == 0b0 then 0b10 else 0b01); // @fork choose-a-b0-2 @fork choose-a-b0-3 @fork choose-a-b0-4
  out_value == expected // @join resume-out-value-expected
}
