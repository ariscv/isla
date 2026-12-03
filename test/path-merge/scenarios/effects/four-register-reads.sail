// --- TOML
// title = "四个结果组各自读取 R"
// intent = "x、y 选出 a 至 d 的四个叶子，各读 R 一次。同一读值写入 path_z 和 out_value，四个标签共用一次投影。"
// inputs = { path_x = 1, path_y = 1, path_z = 1 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// register_reads = { R = 1 }
// must_merge = "四个字符串按 x、y 选择，每个输入仍恰好产生原分支的一笔 ReadReg(R)，读值与 path_z 相同。"
// expected_outcomes = [
//   { input = [0, 0, 0], values = { out_value = "#b0" }, accesses = [{ register = "R", data = "#b0" }] },
//   { input = [0, 0, 1], values = { out_value = "#b1" }, accesses = [{ register = "R", data = "#b1" }] },
//   { input = [0, 1, 0], values = { out_value = "#b0" }, accesses = [{ register = "R", data = "#b0" }] },
//   { input = [0, 1, 1], values = { out_value = "#b1" }, accesses = [{ register = "R", data = "#b1" }] },
//   { input = [1, 0, 0], values = { out_value = "#b0" }, accesses = [{ register = "R", data = "#b0" }] },
//   { input = [1, 0, 1], values = { out_value = "#b1" }, accesses = [{ register = "R", data = "#b1" }] },
//   { input = [1, 1, 0], values = { out_value = "#b0" }, accesses = [{ register = "R", data = "#b0" }] },
//   { input = [1, 1, 1], values = { out_value = "#b1" }, accesses = [{ register = "R", data = "#b1" }] },
// ]
// join_probes = [
//   { probe = "project_label", off = [[[0, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 1, 1]], [[1, 0, 0], [1, 0, 1]], [[1, 1, 0], [1, 1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register R : bits(1)

register path_x : bits(1)
register path_y : bits(1)
register path_z : bits(1)
register out_value : bits(1)

function project_label(label : string) -> bits(2) =
  if label == "a" then 0b00 else if label == "b" then 0b01 else if label == "c" then 0b10 else 0b11 // @fork choose-label-a @fork choose-label-a-2 @fork choose-label-a-3

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  var label : string = "";
  let data = if x == 0b0 then { // @fork choose-data-x
    if y == 0b0 then { let b = R; label = "a"; b } else { let b = R; label = "b"; b } // @fork choose-y-b0
  } else {
    if y == 0b0 then { let b = R; label = "c"; b } else { let b = R; label = "d"; b } // @fork choose-y-b0-2
  };
  path_z = data; // @join resume-path-z-data
  out_value = data;
  let tag = project_label(label);
  tag == (x @ y)
}
