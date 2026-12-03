// --- TOML
// title = "固定三轮匹配，内层分支后提前返回"
// intent = "每轮用独立的符号输入分出两种未匹配、部分匹配和完整匹配。只有未匹配才继续下一轮。"
// inputs = { path_first = 2, path_second = 2, path_third = 2 }
// expect_paths_unmerged = 22
// expect_paths_merged = 1
// must_merge = "匹配结果和不同轮次的提前返回能汇合，调用方只执行一次写回。"
// expected_outcomes = [
//   { input = [0, 0, 0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [0, 0, 1], values = { out_value = "#x05" }, accesses = [] },
//   { input = [0, 0, 2], values = { out_value = "#x00" }, accesses = [] },
//   { input = [0, 0, 3], values = { out_value = "#x06" }, accesses = [] },
//   { input = [0, 1, 0], values = { out_value = "#x03" }, accesses = [] },
//   { input = [0, 1, 1], values = { out_value = "#x03" }, accesses = [] },
//   { input = [0, 1, 2], values = { out_value = "#x03" }, accesses = [] },
//   { input = [0, 1, 3], values = { out_value = "#x03" }, accesses = [] },
//   { input = [0, 2, 0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [0, 2, 1], values = { out_value = "#x05" }, accesses = [] },
//   { input = [0, 2, 2], values = { out_value = "#x00" }, accesses = [] },
//   { input = [0, 2, 3], values = { out_value = "#x06" }, accesses = [] },
//   { input = [0, 3, 0], values = { out_value = "#x04" }, accesses = [] },
//   { input = [0, 3, 1], values = { out_value = "#x04" }, accesses = [] },
//   { input = [0, 3, 2], values = { out_value = "#x04" }, accesses = [] },
//   { input = [0, 3, 3], values = { out_value = "#x04" }, accesses = [] },
//   { input = [1, 0, 0], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 0, 1], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 0, 2], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 0, 3], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 1, 0], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 1, 1], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 1, 2], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 1, 3], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 2, 0], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 2, 1], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 2, 2], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 2, 3], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 3, 0], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 3, 1], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 3, 2], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 3, 3], values = { out_value = "#x01" }, accesses = [] },
//   { input = [2, 0, 0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [2, 0, 1], values = { out_value = "#x05" }, accesses = [] },
//   { input = [2, 0, 2], values = { out_value = "#x00" }, accesses = [] },
//   { input = [2, 0, 3], values = { out_value = "#x06" }, accesses = [] },
//   { input = [2, 1, 0], values = { out_value = "#x03" }, accesses = [] },
//   { input = [2, 1, 1], values = { out_value = "#x03" }, accesses = [] },
//   { input = [2, 1, 2], values = { out_value = "#x03" }, accesses = [] },
//   { input = [2, 1, 3], values = { out_value = "#x03" }, accesses = [] },
//   { input = [2, 2, 0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [2, 2, 1], values = { out_value = "#x05" }, accesses = [] },
//   { input = [2, 2, 2], values = { out_value = "#x00" }, accesses = [] },
//   { input = [2, 2, 3], values = { out_value = "#x06" }, accesses = [] },
//   { input = [2, 3, 0], values = { out_value = "#x04" }, accesses = [] },
//   { input = [2, 3, 1], values = { out_value = "#x04" }, accesses = [] },
//   { input = [2, 3, 2], values = { out_value = "#x04" }, accesses = [] },
//   { input = [2, 3, 3], values = { out_value = "#x04" }, accesses = [] },
//   { input = [3, 0, 0], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 0, 1], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 0, 2], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 0, 3], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 1, 0], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 1, 1], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 1, 2], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 1, 3], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 2, 0], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 2, 1], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 2, 2], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 2, 3], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 3, 0], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 3, 1], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 3, 2], values = { out_value = "#x02" }, accesses = [] },
//   { input = [3, 3, 3], values = { out_value = "#x02" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [
//     [[0, 0, 0]],
//     [[0, 0, 1]],
//     [[0, 0, 2]],
//     [[0, 0, 3]],
//     [[0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]],
//     [[0, 2, 0]],
//     [[0, 2, 1]],
//     [[0, 2, 2]],
//     [[0, 2, 3]],
//     [[0, 3, 0], [0, 3, 1], [0, 3, 2], [0, 3, 3]],
//     [[1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 2, 0], [1, 2, 1], [1, 2, 2], [1, 2, 3], [1, 3, 0], [1, 3, 1], [1, 3, 2], [1, 3, 3]],
//     [[2, 0, 0]],
//     [[2, 0, 1]],
//     [[2, 0, 2]],
//     [[2, 0, 3]],
//     [[2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 1, 3]],
//     [[2, 2, 0]],
//     [[2, 2, 1]],
//     [[2, 2, 2]],
//     [[2, 2, 3]],
//     [[2, 3, 0], [2, 3, 1], [2, 3, 2], [2, 3, 3]],
//     [[3, 0, 0], [3, 0, 1], [3, 0, 2], [3, 0, 3], [3, 1, 0], [3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 2, 0], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 3, 0], [3, 3, 1], [3, 3, 2], [3, 3, 3]],
//   ], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

enum MatchResult = { NoMatch, PartialMatch, FullMatch }
register path_first : bits(2)
register path_second : bits(2)
register path_third : bits(2)
register out_value : bits(8)

function match_entry(entry : bits(2)) -> MatchResult = {
  if entry[1] == bitzero then { // @fork choose-entry
    if entry[0] == bitzero then NoMatch else PartialMatch // @fork choose-entry-nomatch
  } else {
    if entry[0] == bitzero then NoMatch else FullMatch // @fork choose-entry-nomatch-2
  }
}

// 每轮有两条提前返回的分支和两条继续的分支。设 F(n) 为剩余 n 轮的路径数，
// F(0) = 1，F(n) = 2 + 2 × F(n-1)。三轮共 2 + 4 + 8 条提前返回，
// 另有 8 条三轮均未匹配的落出路径，共 22 条。
function scan(entries : vector(3, bits(2))) -> bits(8) = {
  foreach (i from 0 to 2) {
    let result = match_entry(entries[i]);
    match result {
      NoMatch => (), // @fork choose-nomatch
      PartialMatch => return get_slice_int(8, 2 * i + 1, 0), // @fork choose-partialmatch-get-slice-int
      FullMatch => return get_slice_int(8, 2 * i + 2, 0)
    }
  };
  0x00
}

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function prop(first : bits(2), second : bits(2), third : bits(2)) -> bool = {
  path_first = first;
  path_second = second;
  path_third = third;
  finish(scan([third, second, first]))
}
