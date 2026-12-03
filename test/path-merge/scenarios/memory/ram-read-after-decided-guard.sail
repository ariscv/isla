// --- TOML
// sequential_ram = true
// title = "按结果标签分支后，已定的成功／失败合并条件不再留在 RAM 里"
// intent = "输入低位独立选择成功或失败，高位选择成功时的写入数据。调用方按 Ok 标签进入成功臂后，读回同一地址并记录返回负载。读回值定义应收回已经确定的成功选择；高位仍能选择两种数据。两个成功出口与失败出口共用后态写回。"
// inputs = { path_x = 2 }
// registers = ["out_payload"]
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// decided_read_ite_refs = 0
// read_data_ite = { input = "path_x", bit = 1, address = "0x3000", bytes = 1, zero = "#x11", one = "#x22" }
// must_merge = "step 的三种出口在函数出口合并；调用方两臂再合并。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x00", out_payload = "#x00" }, accesses = [] },
//   { input = [1], values = { out_value = "#x11", out_payload = "#x11" }, accesses = [{ operation = "write", address = "0x3000", bytes = 1, data = "0x11" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x11" }] },
//   { input = [2], values = { out_value = "#x00", out_payload = "#x00" }, accesses = [] },
//   { input = [3], values = { out_value = "#x22", out_payload = "#x22" }, accesses = [{ operation = "write", address = "0x3000", bytes = 1, data = "0x22" }, { operation = "read", address = "0x3000", bytes = 1, data = "0x22" }] },
// ]
// join_probes = [
//   { probe = "before_match", off = [[[0], [2]], [[1]], [[3]]], merged = [["*"]] },
//   { probe = "finish_value", off = [[[0], [2]], [[1]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
val load = {c: "platform_read_mem"} : (unit, int, bits(64), int(1)) -> bits(8)
register path_x : bits(2)
register out_value : bits(8)
register out_payload : bits(8)

union step_result = { StepOk : bits(8), StepErr : unit }

function step(x : bits(2)) -> step_result = {
  if x[0] == bitone then { // @fork choose-x
    let data : bits(8) = if x[1] == bitone then 0x22 else 0x11; // @fork choose-data-x
    let _ = store((), 64, 0x0000000000003000, 1, data); // @join resume-store-x0000000000003000
    StepOk(data)
  } else StepErr()
}

function finish_value(value : bits(8)) -> bits(8) = value

function before_match() -> unit = ()

function prop(x : bits(2)) -> bool = {
  path_x = x;
  let result = step(x);
  before_match();
  let (value, payload) : (bits(8), bits(8)) = match result { // @join resume-value-payload
    StepOk(data) => (load((), 64, 0x0000000000003000, 1), data), // @fork choose-stepok-data
    StepErr() => (0x00, 0x00)
  };
  out_value = finish_value(value);
  out_payload = payload;
  value == payload
}
