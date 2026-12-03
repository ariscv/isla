// --- TOML
// title = "四层嵌套，中间层失败，内外两侧都有已合并内容"
// intent = "显式关闭不同具体值合并。d（最外）、a、b、c（最内）四层。c 层两臂标签相同，先合并成功；b 层两臂标签 p/q 不同，在 b 的汇合点失败；a、d 层仍合并。没有“最外层/最内层”特殊层。五个分支出口按 p、q 分两组拼接结果。"
// inputs = { path_d = 1, path_a = 1, path_b = 1, path_c = 1 }
// merge_concrete_values = false # 非缺省配置
// expect_local_rejections = [{ function = "prop", pc = 49, reason = "IncompatibleState" }, { function = "prop", pc = 36, reason = "IncompatibleState" }]
// expect_paths_unmerged = 5
// expect_paths_merged = 2
// must_merge = "最内层 c 的两种取值共用续接。外层使用 p 的片段合为一组，q 单独成组。"
// must_not_merge = "d=0,a=0,b=1 的标签是 q，单独一条路径。"
// expected_outcomes = [
//   { input = [0, 0, 0, 0], values = { out_value = "#b000" }, accesses = [] },
//   { input = [0, 0, 0, 1], values = { out_value = "#b010" }, accesses = [] },
//   { input = [0, 0, 1, 0], values = { out_value = "#b101" }, accesses = [] },
//   { input = [0, 0, 1, 1], values = { out_value = "#b101" }, accesses = [] },
//   { input = [0, 1, 0, 0], values = { out_value = "#b110" }, accesses = [] },
//   { input = [0, 1, 0, 1], values = { out_value = "#b110" }, accesses = [] },
//   { input = [0, 1, 1, 0], values = { out_value = "#b110" }, accesses = [] },
//   { input = [0, 1, 1, 1], values = { out_value = "#b110" }, accesses = [] },
//   { input = [1, 0, 0, 0], values = { out_value = "#b110" }, accesses = [] },
//   { input = [1, 0, 0, 1], values = { out_value = "#b110" }, accesses = [] },
//   { input = [1, 0, 1, 0], values = { out_value = "#b110" }, accesses = [] },
//   { input = [1, 0, 1, 1], values = { out_value = "#b110" }, accesses = [] },
//   { input = [1, 1, 0, 0], values = { out_value = "#b110" }, accesses = [] },
//   { input = [1, 1, 0, 1], values = { out_value = "#b110" }, accesses = [] },
//   { input = [1, 1, 1, 0], values = { out_value = "#b110" }, accesses = [] },
//   { input = [1, 1, 1, 1], values = { out_value = "#b110" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_after_c", off = [[[0, 0, 0, 0]], [[0, 0, 0, 1]]], merged = [[[0, 0, 0, 0], [0, 0, 0, 1]]] },
//   { probe = "encode_label", off = [[[1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1]], [[0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 1, 1, 1]], [[0, 0, 1, 0], [0, 0, 1, 1]], [[0, 0, 0, 0]], [[0, 0, 0, 1]]], merged = [[[0, 0, 0, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1]], [[0, 0, 1, 0], [0, 0, 1, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_d : bits(1)
register path_a : bits(1)
register path_b : bits(1)
register path_c : bits(1)
register out_value : bits(3)

function encode_label(r : bits(2), label : string) -> bits(3) =
  r @ (if label == "p" then 0b0 else 0b1)

function probe_join_after_c() -> unit = ()

function prop(d : bits(1), a : bits(1), b : bits(1), c : bits(1)) -> bool = {
  path_d = d;
  path_a = a;
  path_b = b;
  path_c = c;
  var label : string = "init";
  var r : bits(2) = 0b00;
  if d == 0b0 then { // @fork choose-d-b0
    if a == 0b0 then { // @fork choose-a-b0
      if b == 0b0 then { // @fork choose-b-b0
        // 最内层：标签相同，可合并。
        if c == 0b0 then { label = "p"; r = 0b00 } else { label = "p"; r = 0b01 }; // @fork choose-c-b0
        probe_join_after_c() // @join resume-probe-join-after-c
      } else {
        // 中间层：到这里标签与上面的 p 不同（q），b 区域在汇合点不兼容。
        label = "q";
        r = 0b10
      }
    } else {
      label = "p";
      r = 0b11
    }
  } else {
    label = "p";
    r = 0b11
  };
  out_value = encode_label(r, label); // @join resume-out-value-encode-label
  let expected : bits(3) =
    if d == 0b1 then 0b110 // @fork choose-d-b1
    else if a == 0b1 then 0b110 // @fork choose-a-b1
    else if b == 0b0 then (if c == 0b0 then 0b000 else 0b010) // @fork choose-b-b0-2 @fork choose-b-b0-3
    else 0b101;
  out_value == expected // @join resume-out-value-expected
}
