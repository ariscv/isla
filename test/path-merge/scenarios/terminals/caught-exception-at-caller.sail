// --- TOML
// title = "调用方捕获异常后汇合"
// intent = "低半域正常返回，高半域通过一层调用转发异常。处理器写入载荷后，两支都正常执行公共尾段。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "NoJoin", count = 0 }, { reason = "RegionEscaped", count = 0 }, { reason = "Arbitrary", count = 0 }, { reason = "ExceptionCheck", count = 0 }]
// registers = ["A"]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x00", A = "#x10" }, accesses = [{ register = "A", operation = "write", data = "#x10" }] },
//   { input = [1], values = { out_value = "#x01", A = "#x10" }, accesses = [{ register = "A", operation = "write", data = "#x10" }] },
//   { input = [2], values = { out_value = "#xe2", A = "#xe2" }, accesses = [{ register = "A", operation = "write", data = "#x10" }, { register = "A", operation = "write", data = "#xe2" }] },
//   { input = [3], values = { out_value = "#xe3", A = "#xe3" }, accesses = [{ register = "A", operation = "write", data = "#x10" }, { register = "A", operation = "write", data = "#xe3" }] },
// ]
// join_probes = [
//   { probe = "probe_join_handler", off = [[[2], [3]]], merged = [[[2], [3]]] },
//   { probe = "finish", off = [[[0], [1]], [[2], [3]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register out_value : bits(8)
register A : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

union exception = { E : bits(8) }

function maybe(x : bits(2)) -> bits(8) = {
  let value : bits(8) = sail_zero_extend(x, 8);
  if x[1] == bitone then throw(E(0xE0 + value)) else value // @fork choose-x-e @throw raise-x-e
}

function wrapper(x : bits(2)) -> bits(8) = maybe(x)

function probe_join_handler() -> unit = ()

function prop(x : bits(2)) -> bool = {
  path_x = x;
  A = 0x10;
  let result : bits(8) = try { // @join resume-result-try
    wrapper(x)
  } catch {
    E(payload) => {
      probe_join_handler();
      A = payload;
      payload
    }
  };
  finish(result)
}
