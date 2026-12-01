// --- TOML
// title = "调用后的异常检查"
// # 调用内因携带异常的 Arbitrary 拒绝。合并区域应保留异常并传播到调用方。
// intent = "x=1 将 E(0xE1) 交付为未捕获异常，公共尾段只接受 x=0 的正常返回。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 1, merged = 1 }
// expect_rejections = [{ reason = "ExceptionCheck", count = 0 }, { reason = "Arbitrary", count = 0 }]
// expect_root_rejections = 0
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1], values = { out_value = "#x00" }, accesses = [], exception = { constructor = "E", payload = "#xe1" } },
// ]
// [[capability_xfails]]
// mode = "recursive"
// checks = { "expect_rejections.2" = "异常占位返回仍触发 Arbitrary", expect_root_rejections = "根区域拒绝后退回普通执行" }
// [[capability_xfails]]
// mode = "flat"
// checks = { "expect_rejections.2" = "异常占位返回仍触发 Arbitrary", expect_root_rejections = "根区域拒绝后退回普通执行" }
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

function maybe(x : bits(1)) -> unit =
  if x == 0b1 then throw(E(0xE1))

function prop(x : bits(1)) -> bool = {
  path_x = x;
  out_value = 0x00;
  maybe(x);
  finish(if x == 0b0 then 0xA1 else 0xB2)
}
