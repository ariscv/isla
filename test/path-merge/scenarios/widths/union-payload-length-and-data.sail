// --- TOML
// title = "同一 union 构造子汇合后保留载荷位宽"
// intent = "P 的八位和十六位载荷汇合后，同时观测原始位宽和数据，以检出在汇合时提前扩宽。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "UnionPayload", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x0812" }, accesses = [] },
//   { input = [1], values = { out_value = "#x1034" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "observe", off = [[[0]], [[1]]], merged = [["*"]] },
//   { probe = "finish", off = [[[0]], [[1]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

type packet = { 'n, 'n in {8, 16}. bits('n) }
union payload = { P : packet }
register path_x : bits(1)
register out_value : bits(16)

function observe(p : payload) -> bits(16) =
  match p {
    P(data) => get_slice_int(8, length(data), 0) @ sail_zero_extend(data, 16)[7 .. 0]
  }

function finish(value : bits(16)) -> bool = {
  out_value = value;
  true
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let selected : payload = if x == 0b0 then P(0x12) else P(0x0034); // @fork choose-selected-payload
  finish(observe(selected)) // @join resume-finish-observe
}
