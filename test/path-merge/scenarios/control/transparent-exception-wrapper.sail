// --- TOML
// title = "透明包装转发异常，祖先只捕获 E"
// intent = "x=0 正常返回、1 提前返回、2 由 E 处理器写回，三者都执行 catch_e 后的检查。x=3 抛 F(0xf3)，跳过检查，正常尾段从三次合为一次。"
// inputs = { path_x = 2 }
// registers = ["handled"]
// sequential_ram = true
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// must_merge = "正常返回与捕获 E 的输入汇合，F 独立保留构造子、载荷和已发生的写。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x10", handled = "#xa5" }, accesses = [{ operation = "write", address = "0x6000", bytes = 1, data = "0x60" }] },
//   { input = [1], values = { out_value = "#x11", handled = "#xa5" }, accesses = [{ operation = "write", address = "0x6000", bytes = 1, data = "0x60" }] },
//   { input = [2], values = { out_value = "#xe2", handled = "#xe2" }, accesses = [{ operation = "write", address = "0x6000", bytes = 1, data = "0x60" }, { operation = "write", address = "0x6001", bytes = 1, data = "0xe2" }] },
//   { input = [3], values = { out_value = "#xb6", handled = "#xa5" }, accesses = [{ operation = "write", address = "0x6000", bytes = 1, data = "0x60" }], exception = { constructor = "F", payload = "#xf3" } },
// ]
// join_probes = [
//   { probe = "probe_join_handler", off = [[[2]]], merged = [[[2]]] },
//   { probe = "check_result", off = [[[0]], [[1]], [[2]]], merged = [[[0], [1], [2]]] },
//   { probe = "probe_join_dispatch_return", off = [[[0]], [[1]]], merged = [[[0], [1]]] },
// ]
// [[capability_xfails]]
// mode = "recursive"
// checks = { "join_probes.probe_join_dispatch_return" = { reason = "两个正常返回守卫分别执行 wrapper 返回后的赋值，之后才与捕获路径汇合。", groups = [[[0]], [[1]]] } }
// [[capability_xfails]]
// mode = "flat"
// checks = { "join_probes.probe_join_dispatch_return" = { reason = "两个正常返回守卫分别执行 wrapper 返回后的赋值，之后才与捕获路径汇合。", groups = [[[0]], [[1]]] } }
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
union exception = { E : bits(8), F : bits(8) }
register path_x : bits(2)
register out_value : bits(8)
register handled : bits(8)

function dispatch(x : bits(2)) -> bits(8) = {
  let _ = store((), 64, 0x0000000000006000, 1, 0x60);
  if x == 0b01 then return 0x11;
  if x == 0b10 then throw(E(0xE2));
  if x == 0b11 then throw(F(0xF3));
  0x10
}

function wrapper(x : bits(2)) -> bits(8) = dispatch(x)

function probe_join_dispatch_return() -> unit = ()

function probe_join_handler() -> unit = ()

function catch_e(x : bits(2)) -> unit =
  try {
    let value = wrapper(x);
    probe_join_dispatch_return();
    out_value = value
  } catch {
    E(payload) => {
      probe_join_handler();
      handled = payload;
      let _ = store((), 64, 0x0000000000006001, 1, payload);
      out_value = payload
    }
  }

function check_result(x : bits(2), value : bits(8)) -> bool =
  value == (if x == 0b00 then 0x10 else if x == 0b01 then 0x11 else 0xE2)

function prop(x : bits(2)) -> bool = {
  path_x = x;
  handled = 0xA5;
  out_value = 0xB6;
  catch_e(x);
  check_result(x, out_value)
}
