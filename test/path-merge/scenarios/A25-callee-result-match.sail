// --- TOML
// title = "调用方匹配被调函数汇合后的结果"
// intent = "被调函数有两条正常返回 Ok 的路径以及一条 Err 路径。调用方匹配标签并读取对应载荷。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// must_merge = "被调函数的返回标签及载荷汇合，调用方逐输入得到同样的结果。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x30" }, writes = [] },
//   { input = [1], values = { out_value = "#xee" }, writes = [] },
//   { input = [2], values = { out_value = "#x50" }, writes = [] },
//   { input = [3], values = { out_value = "#xee" }, writes = [] },
// ]
// ---
default Order dec
$include <prelude.sail>

union Result = { Ok : bits(8), Err : unit }

register path_x : bits(2)
register out_value : bits(8)

function access(x : bits(2)) -> Result =
  if x == 0b00 then Ok(0x30)
  else if x == 0b10 then Ok(0x50)
  else Err()

function prop(x : bits(2)) -> bool = {
  path_x = x;
  let result = access(x);
  out_value = match result { Ok(data) => data, Err() => 0xEE };
  out_value == (if x == 0b00 then 0x30 else if x == 0b10 then 0x50 else 0xEE)
}
