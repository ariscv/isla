// --- TOML
// title = "具体为假的条件短路掉有状态原语"
// intent = "res 为 false，短路跳过 reserved。x=0 返回 1，x=1 返回 0，两臂均无访存。"
// inputs = { path_x = 1 }
// const_primops = { reserved = "undefined : %bool" }
// expect_paths_merged = 1
// must_merge = "不可达的重置原语不得使同函数的符号分支入口报 StateEffect。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b1" }, accesses = [] },
//   { input = [1], values = { out_value = "#b0" }, accesses = [] },
// ]
// expect_paths_unmerged = 2
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val reserved = impure {c: "reserved"} : bits(64) -> bool
register path_x : bits(1)
register out_value : bits(1)

function do_write(res : bool, x : bits(1)) -> bits(1) =
  if x == 0b0 then { // @fork choose-x-b0
    if res & not_bool(reserved(0x0000000000001000)) then 0b0 else 0b1
  } else 0b0

function probe_join_caller() -> unit = ()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let joined = do_write(false, x);
  probe_join_caller();
  out_value = joined;
  out_value == not_vec(x)
}
