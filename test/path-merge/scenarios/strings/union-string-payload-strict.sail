// --- TOML
// title = "同一联合标签合并不同的字符串载荷"
// intent = "两臂写入同一构造子，载荷分别为 short 和 long。解包后按输入守卫读取各自载荷。"
// inputs = { path_x = 1 }
// must_merge = "两个输入共用 decode 调用。"
// expect_rejections = [{ reason = "UnionPayload", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x10" }, accesses = [] },
//   { input = [1], values = { out_value = "#x20" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "decode", off = [[[0]], [[1]]], merged = [[[0], [1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

union payload = { Text : string, Empty : unit }

register path_x : bits(1)
register out_value : bits(8)

function decode(x : payload) -> bits(8) =
  match x { // @join resume-x
    Text(s) => if s == "short" then 0x10 else 0x20, // @fork choose-text-s
    Empty() => 0x00
  }

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let value = if x == 0b0 then Text("short") else Text("long"); // @fork choose-value-x
  out_value = decode(value); // @join resume-out-value-decode
  true
}
