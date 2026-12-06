// --- TOML
// title = "四层嵌套汇合保留不同字符串"
// intent = "d、a、b、c 四层分支先后汇合。c 的局部结果与 p、q 两种标签都经各自的守卫传给外层。"
// inputs = { path_d = 1, path_a = 1, path_b = 1, path_c = 1 }
// must_merge = "c 的两种取值共用内层续接，所有输入共用 encode_label 调用。"
// expect_local_rejections = []
//
//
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
//   { probe = "encode_label", off = [[[1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1]], [[0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 1, 1, 1]], [[0, 0, 1, 0], [0, 0, 1, 1]], [[0, 0, 0, 0]], [[0, 0, 0, 1]]], merged = [[[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1]]] },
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
  r @ (if label == "p" then 0b0 else 0b1) // @fork choose-r-label @join resume-r-label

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
        // 在 b 层写入 q，汇合后用 b 的守卫保留 p 与 q。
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
