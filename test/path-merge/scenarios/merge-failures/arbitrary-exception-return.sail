// --- TOML
// title = "异常占位返回"
// intent = "在 x=1 臂调用抛异常的函数，调用方在进入不返回的函数前拒绝，正常执行保留异常构造子与载荷。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 1, merged = 1 }
// expect_rejections = [{ reason = "Arbitrary", count = 0 }, { reason = "RegionEscaped", function = "prop", pc = 16, handling = "rejected", count = 1 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1], values = { out_value = "#x00" }, accesses = [], exception = { constructor = "E", payload = "#xe1" } },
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

union exception = { E : bits(8) }

function raise_e() -> unit = throw(E(0xE1))

function prop(x : bits(1)) -> bool = {
  path_x = x;
  out_value = 0x00;
  if x == 0b1 then raise_e();
  finish(if x == 0b0 then 0xA1 else 0xB2)
}
