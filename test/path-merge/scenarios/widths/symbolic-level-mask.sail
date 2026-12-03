// --- TOML
// title = "超级页层级决定掩码位宽"
// intent = "层级 l 给出 9l 位全 1，取反并与 45 位页号相与后，恰好清除最低 9l 位。四个层级共用一次变长掩码构造。"
// inputs = { path_level = 2 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b111111111111111111111111111111111111111111111" }, accesses = [] },
//   { input = [1], values = { out_value = "#b111111111111111111111111111111111111000000000" }, accesses = [] },
//   { input = [2], values = { out_value = "#b111111111111111111111111111000000000000000000" }, accesses = [] },
//   { input = [3], values = { out_value = "#b111111111111111111000000000000000000000000000" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "variable_ones", off = [["*"]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_level : bits(2)
register out_value : bits(45)

val variable_ones : forall 'n, 'n >= 0. int('n) -> bits('n)
function variable_ones(n) = sail_ones(n)

function level_mask_vpn(level : bits(2)) -> bits(45) = {
  let shift = unsigned(level) * 9;
  let levelMask = variable_ones(shift);
  let vpn : bits(45) = sail_ones(45);
  vpn & not_vec(sail_zero_extend(levelMask, 45))
}

function prop() -> bool = {
  out_value = level_mask_vpn(path_level);
  let reference = sail_shiftleft(sail_ones(45), unsigned(path_level) * 9);
  out_value == reference
}
