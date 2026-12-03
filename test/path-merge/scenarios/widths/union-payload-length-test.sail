// --- TOML
// title = "读取同一构造子的负载宽度"
// intent = "两臂均取 P，解包后分别得到四位和八位，仅后者的长度等于 8。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "保留 P 标签，在其负载内按 x 选择位宽。解包后 length 在 x=0 时为 4，在 x=1 时为 8。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "false" }, accesses = [] },
//   { input = [1], values = { out_value = "true" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_and_check", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

type packet = { 'n, 'n in {4, 8}. bits('n) }
union U = { P : packet }

register path_x : bits(1)
register out_value : bool

function write_and_check(v : U, x : bits(1)) -> bool = {
  out_value = match v { P(b) => length(b) == 8 };
  out_value == (x == 0b1)
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : U = if x == 0b0 then P(0xA) else P(0xAA); // @fork choose-v-u
  write_and_check(v, x) // @join resume-write-and-check-v
}
