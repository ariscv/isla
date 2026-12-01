// --- TOML
// title = "异常占位返回"
// # 推演进入抛异常的函数前触发 RegionEscaped。合并区域应传播异常构造子与载荷。
// intent = "x=1 交付未捕获的 E(0xE1)，x=0 继续写回。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 1, merged = 1 }
// expect_rejections = [{ reason = "Arbitrary", count = 0 }, { reason = "RegionEscaped", count = 0 }]
// expect_root_rejections = 0
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1], values = { out_value = "#x00" }, accesses = [], exception = { constructor = "E", payload = "#xe1" } },
// ]
// [[capability_xfails]]
// mode = "recursive"
// checks = { "expect_rejections.2" = "抛异常的调用仍触发 RegionEscaped", expect_root_rejections = "根区域拒绝后退回普通执行" }
// [[capability_xfails]]
// mode = "flat"
// checks = { "expect_rejections.2" = "抛异常的调用仍触发 RegionEscaped", expect_root_rejections = "根区域拒绝后退回普通执行" }
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

union exception = { E : bits(8) }

function raise_e() -> unit = throw(E(0xE1))

function prop(x : bits(1)) -> bool = {
  path_x = x;
  out_value = 0x00;
  if x == 0b1 then raise_e();
  finish(if x == 0b0 then 0xA1 else 0xB2)
}
