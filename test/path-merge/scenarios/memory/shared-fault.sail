// --- TOML
// sequential_ram = true
// title = "物理检查失败与设备拒绝返回同一错误"
// intent = "a=3 在物理检查处拒绝，a=2 且 w=0 在设备处拒绝；a=2 且 w=1 写设备，其余写 RAM。四条流完成 write 的匹配后共用一次写回。"
// inputs = { path_a = 2, path_w = 1 }
// registers = ["dev_time", "fault_address"]
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "两处 WErr(AF) 的后续完全相同；RAM 写为带守卫事件。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b00", dev_time = "#x00000000000000a5", fault_address = "#xffffffffffffffff" }, accesses = [{ operation = "write", address = "0x3000", bytes = 8, data = "0x42" }] },
//   { input = [0, 1], values = { out_value = "#b00", dev_time = "#x00000000000000a5", fault_address = "#xffffffffffffffff" }, accesses = [{ operation = "write", address = "0x3000", bytes = 8, data = "0x42" }] },
//   { input = [1, 0], values = { out_value = "#b00", dev_time = "#x00000000000000a5", fault_address = "#xffffffffffffffff" }, accesses = [{ operation = "write", address = "0x3000", bytes = 8, data = "0x42" }] },
//   { input = [1, 1], values = { out_value = "#b00", dev_time = "#x00000000000000a5", fault_address = "#xffffffffffffffff" }, accesses = [{ operation = "write", address = "0x3000", bytes = 8, data = "0x42" }] },
//   { input = [2, 0], values = { out_value = "#b01", dev_time = "#x00000000000000a5", fault_address = "#x0000000000003000" }, accesses = [] },
//   { input = [2, 1], values = { out_value = "#b00", dev_time = "#x0000000000000042", fault_address = "#xffffffffffffffff" }, accesses = [] },
//   { input = [3, 0], values = { out_value = "#b01", dev_time = "#x00000000000000a5", fault_address = "#x0000000000003000" }, accesses = [] },
//   { input = [3, 1], values = { out_value = "#b01", dev_time = "#x00000000000000a5", fault_address = "#x0000000000003000" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_result_value", off = [[[0, 0], [0, 1], [1, 0], [1, 1]], [[2, 0]], [[2, 1]], [[3, 0], [3, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : forall 'n, 'n in {4, 8}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
union write_result = { WOk : unit, WErr : bits(2) }
register path_a : bits(2)
register path_w : bits(1)
register dev_time : bits(64)
register fault_address : bits(64)
register out_value : bits(2)

function check(a : bits(2)) -> option(bits(2)) = if a == 0b11 then Some(0b01) else None() // @fork choose-check-a

function device(w : bits(1), data : bits(64)) -> write_result =
  if w == 0b1 then { dev_time = data; WOk(()) } else WErr(0b01) // @fork choose-w-b1

function write(a : bits(2), w : bits(1)) -> write_result =
  match check(a) { // @join resume-check-a
    Some(e) => WErr(e), // @fork choose-some-e
    None() => if a == 0b10 then device(w, 0x0000000000000042) // @fork choose-none-a
              else { let _ = store((), 64, 0x0000000000003000, 8, 0x0000000000000042); WOk(()) }
  }

function write_result_value(value : bits(2)) -> unit = { out_value = value }

function prop(a : bits(2), w : bits(1)) -> bool = {
  path_a = a;
  path_w = w;
  dev_time = 0x00000000000000A5;
  fault_address = 0xFFFFFFFFFFFFFFFF;
  let result_value : bits(2) = match write(a, w) { // @join resume-result-value-write
    WOk(()) => 0b00, // @fork choose-wok-b00
    WErr(e) => { fault_address = 0x0000000000003000; e }
  };
  write_result_value(result_value);
  let fault = a == 0b11 | (a == 0b10 & w == 0b0); // @fork choose-fault-a @fork choose-fault-a-2 @join resume-fault-a @join resume-fault-a-2
  out_value == (if fault then 0b01 else 0b00) // @fork choose-out-value-fault @join resume-out-value-fault
    & (fault_address == (if fault then 0x0000000000003000 else 0xFFFFFFFFFFFFFFFF)) // @fork choose-fault-address-fault @join resume-fault-address-fault
    & (dev_time == (if a == 0b10 & w == 0b1 then 0x0000000000000042 else 0x00000000000000A5)) // @fork choose-dev-time-a @fork choose-dev-time-a-2 @join resume-dev-time-a @join resume-dev-time-a-2
}
