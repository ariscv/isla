// --- TOML
// title = "具体为假的条件短路掉有状态原语"
// intent = "res 恒为 false，& 短路使 reserved() 不执行；两臂除写入值外相同。"
// inputs = { path_x = 1 }
// const_primops = { reserved = "undefined : %bool" }
// status = "xfail"
// reason = "两种合并模式实际均为 2 叶，do_write@6 准入扫描同函数内的 reserved 重置原语（@15）时报 StateEffect。"
// root_rejection = { function = "do_write", branch_pc = 6, pc = 15, stage = "admission", reason = "StateEffect" }
// expect_paths_merged = 1
// must_merge = "不可达的重置原语不得使同函数的符号分支入口报 StateEffect。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b1" }, writes = [] },
//   { input = [1], values = { out_value = "#b0" }, writes = [] },
// ]
// ---
default Order dec
$include <prelude.sail>

val reserved = impure {c: "reserved"} : bits(64) -> bool
register path_x : bits(1)
register out_value : bits(1)

function do_write(res : bool, x : bits(1)) -> bits(1) =
  if x == 0b0 then {
    if res & not_bool(reserved(0x0000000000001000)) then 0b0 else 0b1
  } else 0b0

function prop(x : bits(1)) -> bool = {
  path_x = x;
  out_value = do_write(false, x);
  out_value == not_vec(x)
}
