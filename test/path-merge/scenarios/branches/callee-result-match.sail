// --- TOML
// title = "调用方匹配被调函数汇合后的结果"
// intent = "0、2 分别返回 Ok(0x30)、Ok(0x50)，1 和 3 共用 Err() 分支并映射为 0xEE。关闭合并时三条路径分别进入匹配后的续接，汇合后只进入一次。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// must_merge = "被调函数的返回标签及载荷汇合，调用方逐输入得到同样的结果。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x30" }, accesses = [] },
//   { input = [1], values = { out_value = "#xee" }, accesses = [] },
//   { input = [2], values = { out_value = "#x50" }, accesses = [] },
//   { input = [3], values = { out_value = "#xee" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_callee_return", off = [[[0]], [[1], [3]], [[2]]], merged = [["*"]] },
//   { probe = "write_and_check", off = [[[0]], [[2]], [[1], [3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

union Result = { Ok : bits(8), Err : unit }

register path_x : bits(2)
register out_value : bits(8)

function access(x : bits(2)) -> Result =
  if x == 0b00 then Ok(0x30) // @fork choose-x-b00
  else if x == 0b10 then Ok(0x50) // @fork choose-x-b10
  else Err()

function write_and_check(value : bits(8), x : bits(2)) -> bool = {
  out_value = value;
  out_value == (if x == 0b00 then 0x30 else if x == 0b10 then 0x50 else 0xEE) // @fork choose-out-value-x @fork choose-out-value-x-2 @join resume-out-value-x
}

function probe_join_callee_return() -> unit = ()

function prop(x : bits(2)) -> bool = {
  path_x = x;
  let result = access(x);
  probe_join_callee_return();
  let value : bits(8) = match result { Ok(data) => data, Err() => 0xEE }; // @fork choose-value-result @join resume-value-result
  write_and_check(value, x)
}
