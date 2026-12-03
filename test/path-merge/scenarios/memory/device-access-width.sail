// --- TOML
// title = "符号访存宽度下的设备读写"
// intent = "同一设备地址接受 4 或 8 字节，另一设备地址只接受 4 字节。逐输入核对补零、取位、局部写入和拒绝结果。"
// inputs = { path_mode = 2 }
// registers = ["device_state"]
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "不同读宽的结果扩展到共同位宽，设备写入由各自的地址和宽度守卫选择。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x0000000000000001", device_state = "#xabcdef0100000003" }, accesses = [] },
//   { input = [1], values = { out_value = "#x0000000000000001", device_state = "#xabcdef0100000003" }, accesses = [] },
//   { input = [2], values = { out_value = "#x0000000000000003", device_state = "#xabcdef0155667789" }, accesses = [] },
//   { input = [3], values = { out_value = "#xffffffffffffffff", device_state = "#xabcdef0100000002" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_mode : bits(2)
register device_state : bits(64)
register out_value : bits(64)

val device_access : forall 'w, 'w in {4, 8}.
  (bits(1), int('w), bits(8 * 'w)) -> option(bits(8 * 'w))
function device_access(addr, width, data) =
  if addr == 0b0 & (width == 8 | width == 4) then { // @fork choose-addr-b0 @fork choose-addr-b0-2 @fork choose-addr-b0-3 @fork choose-addr-b0-4 @fork choose-addr-b0-5 @join resume-addr-b0 @join resume-addr-b0-2 @join resume-addr-b0-3 @join resume-addr-b0-4
    device_state[0 .. 0] = [data[0]];
    Some(sail_zero_extend(device_state[0 .. 0], 8 * width)) // @fork choose-some-sail-zero-extend @fork choose-some-sail-zero-extend-2 @join resume-some-sail-zero-extend @join resume-some-sail-zero-extend-2
  } else if addr == 0b1 & width == 4 then { // @fork choose-addr-b1 @fork choose-addr-b1-2 @fork choose-addr-b1-3 @fork choose-addr-b1-4 @join resume-addr-b1 @join resume-addr-b1-2 @join resume-addr-b1-3
    device_state[31 .. 0] = sail_zero_extend(data, 32);
    Some(sail_zero_extend(0b11, 8 * width))
  } else None()

function probe_join_caller() -> unit = ()

function prop(mode : bits(2)) -> bool = {
  path_mode = mode;
  device_state = 0xABCDEF0100000002;
  let 'width = if mode[0] == bitzero then 4 else 8; // @fork choose-width-mode @join resume-width-mode
  let data = 0x1122334455667789[8 * width - 1 .. 0]; // @fork choose-data-x1122334455667789 @join resume-data-x1122334455667789
  let joined : bits(64) = match device_access(mode[1 .. 1], width, data) { // @join resume-joined-device-access
    Some(raw) => sail_zero_extend(raw, 64), // @fork choose-some-raw
    None() => 0xFFFFFFFFFFFFFFFF,
  };
  probe_join_caller();
  out_value = joined;
  true
}
