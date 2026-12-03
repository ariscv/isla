// --- TOML
// title = "标签两两不同的片段不得过度合并"
// intent = "显式关闭不同具体值合并。两个内层分支产生三种标签 p、q、s：(a=0,z=0)->p，(a=0,z=1) 与 (a=1,w=0)->q，(a=1,w=1)->s。当前配置按仍活跃的标签分成三组。四个内层出口按 p、q、s 分三组计算标签。"
// inputs = { path_a = 1, path_z = 1, path_w = 1 }
// merge_concrete_values = false # 非缺省配置
// expect_local_rejections = [{ function = "prop", pc = 49, reason = "IncompatibleState" }, { function = "prop", pc = 28, reason = "IncompatibleState" }]
// expect_paths_unmerged = 4
// expect_paths_merged = 3
// must_merge = "(a=0,z=1) 与 (a=1,w=0) 标签同为 q，并成一条。"
// must_not_merge = "p 与 s 单独保留，不得为了少路径而合并不等价的状态。"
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
//   { probe = "probe_join_after_z", off = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1]]], merged = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1]]] },
//   { probe = "probe_join_after_w", off = [[[1, 0, 0], [1, 1, 0]], [[1, 0, 1], [1, 1, 1]]], merged = [[[1, 0, 0], [1, 1, 0]], [[1, 0, 1], [1, 1, 1]]] },
//   { probe = "label_bits", off = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1]], [[1, 0, 0], [1, 1, 0]], [[1, 0, 1], [1, 1, 1]]], merged = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 1, 0]], [[1, 0, 1], [1, 1, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_a : bits(1)
register path_z : bits(1)
register path_w : bits(1)
register out_value : bits(3)

function label_bits(k : string) -> bits(2) =
  if k == "p" then 0b00 else if k == "q" then 0b01 else 0b10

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
    if w == 0b0 then { label = "q"; r = 0b0 } else { label = "s"; r = 0b1 }; // @fork choose-w-b0
    probe_join_after_w()
  };
  out_value = r @ label_bits(label); // @join resume-out-value-r
  let expected : bits(3) =
    if a == 0b0 then (if z == 0b0 then 0b000 else 0b101) // @fork choose-a-b0-2 @fork choose-a-b0-3
    else (if w == 0b0 then 0b001 else 0b110); // @fork choose-w-b0-2
  out_value == expected // @join resume-out-value-expected
}
