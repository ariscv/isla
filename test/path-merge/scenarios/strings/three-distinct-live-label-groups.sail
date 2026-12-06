// --- TOML
// title = "一次汇合保留三种字符串标签"
// intent = "两个子区域产生 p、q、s 三种标签。label_bits 按输入守卫读取标签，保留三种字符串对应的输出。"
// inputs = { path_a = 1, path_z = 1, path_w = 1 }
// must_merge = "四个内层出口合并后共用 label_bits。"
// expect_local_rejections = []
//
//
// expected_outcomes = [
//   { input = [0, 0, 0], values = { out_value = "#b000" }, accesses = [] },
//   { input = [0, 0, 1], values = { out_value = "#b000" }, accesses = [] },
//   { input = [0, 1, 0], values = { out_value = "#b101" }, accesses = [] },
//   { input = [0, 1, 1], values = { out_value = "#b101" }, accesses = [] },
//   { input = [1, 0, 0], values = { out_value = "#b001" }, accesses = [] },
//   { input = [1, 0, 1], values = { out_value = "#b110" }, accesses = [] },
//   { input = [1, 1, 0], values = { out_value = "#b001" }, accesses = [] },
//   { input = [1, 1, 1], values = { out_value = "#b110" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_after_z", off = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1]]], merged = [[[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1]]] },
//   { probe = "probe_join_after_w", off = [[[1, 0, 0], [1, 1, 0]], [[1, 0, 1], [1, 1, 1]]], merged = [[[1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]] },
//   { probe = "label_bits", off = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1]], [[1, 0, 0], [1, 1, 0]], [[1, 0, 1], [1, 1, 1]]], merged = [[[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_a : bits(1)
register path_z : bits(1)
register path_w : bits(1)
register out_value : bits(3)

function label_bits(k : string) -> bits(2) =
  if k == "p" then 0b00 else if k == "q" then 0b01 else 0b10 // @fork choose-k-p @fork choose-k-p-2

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
    if w == 0b0 then { label = "q"; r = 0b0 } else { label = "s"; r = 0b1 }; // @fork choose-w-b0
    probe_join_after_w() // @join resume-probe-join-after-w
  };
  out_value = r @ label_bits(label); // @join resume-out-value-r
  let expected : bits(3) =
    if a == 0b0 then (if z == 0b0 then 0b000 else 0b101) // @fork choose-a-b0-2 @fork choose-a-b0-3
    else (if w == 0b0 then 0b001 else 0b110); // @fork choose-w-b0-2
  out_value == expected // @join resume-out-value-expected
}
