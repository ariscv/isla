// --- TOML
// title = "调用者只检查 Ok 标签"
// intent = "x=3 返回 Err，x=0、1/2 分别返回 32、64 位的 Ok。调用方对全部输入只需做一次标签投影。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// must_merge = "调用者只检查标签时，三个输入域共用一条继续路径。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "true" }, accesses = [] },
//   { input = [1], values = { out_value = "true" }, accesses = [] },
//   { input = [2], values = { out_value = "true" }, accesses = [] },
//   { input = [3], values = { out_value = "false" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "is_ok", off = [[[3]], [[0]], [[1], [2]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

type packet = { 'n, 'n in {32, 64}. bits('n) }
union response = { Ok : packet, Err : unit }

function respond(x : bits(2)) -> response =
  if x == 0b11 then Err(()) // @fork choose-x-b11
  else if x == 0b00 then Ok(0x00000005) // @fork choose-x-b00
  else Ok(0x0000000000000007)

register path_x : bits(2)
register out_value : bool

function is_ok(v : response) -> bool =
  match v { Ok(_) => true, Err(_) => false } // @fork choose-v-ok @join resume-v-ok

function prop(x : bits(2)) -> bool = {
  path_x = x;
  out_value = is_ok(respond(x));
  out_value == (x != 0b11)
}
