// --- TOML
// title = "出口切除独立的断言"
// intent = "一组位向量等式限定独立自由输入，另一组等式限定分支与输出。启用约束锥切片时应实际省略前一组约束。0xff 被排除，两种可达赋值结束后共用比较续接。"
// tail_function = "check_result"
// inputs = { path_x = 8 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_exit_slices = { count = 3, input = "path_x", kept_not = "#xff", removed_not = "#x00" }
// must_merge = "两个出口的宽度与布局相同，可用 ITE 合并。"
// must_not_merge = "无。"
// ---
default Order dec
$include <prelude.sail>
val "assume" : bool -> unit

register path_x : bits(8)
register out_value : bits(8)

function constrain_independent() -> unit = {
  let scratch : bits(8) = undefined;
  assume(scratch != 0x00)
}

function check_result(x : bits(8)) -> bool = out_value == (if x == 0x12 then 0x01 else 0x02)

function prop(x : bits(8)) -> bool = {
  path_x = x;
  constrain_independent();
  assume(x != 0xff);
  out_value = if x == 0x12 then 0x01 else 0x02;
  check_result(x)
}
