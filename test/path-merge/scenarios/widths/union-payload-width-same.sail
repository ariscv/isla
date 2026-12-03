// --- TOML
// title = "同一 union 构造子的不同载荷位宽的合并对照"
// intent = "将第二个 P 的载荷改为八位，低八位投影仍为 0x12／0x34，公共续接执行一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "UnionPayload", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x12" }, accesses = [] },
//   { input = [1], values = { out_value = "#x34" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "observe", off = [[[0]], [[1]]], merged = [["*"]] },
//   { probe = "finish", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

type packet = { 'n, 'n in {8, 16}. bits('n) }
union payload = { P : packet }

function observe(p : payload) -> bits(8) =
  match p { P(data) => sail_zero_extend(data, 16)[7 .. 0] }

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let value : payload = if x == 0b0 then P(0x12) else P(0x34); // @fork choose-value-payload
  finish(observe(value)) // @join resume-finish-observe
}
