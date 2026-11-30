// --- TOML
// title = "同一 union 构造子的不同寄存器引用"
// intent = "x=0 的 P 携带 R，x=1 的 P 携带 S；解包后读出各自的寄存器。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 2
// tail_function = "finish"
// tail_function_calls = { off = 2, merged = 2 }
// expect_rejections = [{ reason = "UnionPayload", function = "prop", pc = 16, stage = "local_join_rejected", count = 1 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "R", data = "#xa1" }] },
//   { input = [1], values = { out_value = "#xb2" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "S", data = "#xb2" }] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)
register R : bits(8)
register S : bits(8)
function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

union payload = { P : register(bits(8)) }

function observe(p : payload) -> bits(8) =
  match p { P(reference) => *reference }

function prop(x : bits(1)) -> bool = {
  path_x = x;
  R = 0xA1;
  S = 0xB2;
  let chosen : payload = if x == 0b0 then P(ref R) else P(ref S);
  finish(observe(chosen))
}
