// --- TOML
// title = "抽象调用的变长实参随守卫交付"
// intent = "层级 l 使 audit_observe 恰好收到一次 9l 位全 1，层级 0 的实参为空位向量。四种实参随守卫交付，调用后汇合为一条完成路径。"
// inputs = { path_level = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b111111111111111111111111111111111111111111111" }, accesses = [{ primitive = "audit_observe", args = ["#b"] }] },
//   { input = [1], values = { out_value = "#b111111111111111111111111111111111111000000000" }, accesses = [{ primitive = "audit_observe", args = ["#b111111111"] }] },
//   { input = [2], values = { out_value = "#b111111111111111111111111111000000000000000000" }, accesses = [{ primitive = "audit_observe", args = ["#b111111111111111111"] }] },
//   { input = [3], values = { out_value = "#b111111111111111111000000000000000000000000000" }, accesses = [{ primitive = "audit_observe", args = ["#b111111111111111111111111111"] }] },
// ]
// join_probes = [
//   { probe = "probe_join_after_abstract", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
//   { probe = "probe_join_caller", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// must_merge = "用守卫区分四种实参位宽，抽象调用的续接与调用方写回均只执行一次。"
// [[capability_xfails]]
// mode = "recursive"
// checks = { "join_probes.probe_join_after_abstract" = { reason = "抽象调用后仍按位宽执行续接", groups = [[[0]], [[1]], [[2]], [[3]]] }, "join_probes.probe_join_caller" = { reason = "调用方仍按四个位宽执行续接", groups = [[[0]], [[1]], [[2]], [[3]]] } }
// [[capability_xfails]]
// mode = "flat"
// checks = { "join_probes.probe_join_after_abstract" = { reason = "抽象调用后仍按位宽执行续接", groups = [[[0]], [[1]], [[2]], [[3]]] }, "join_probes.probe_join_caller" = { reason = "调用方仍按四个位宽执行续接", groups = [[[0]], [[1]], [[2]], [[3]]] } }
// ---
default Order dec
$include <prelude.sail>

$abstract audit_observe
val audit_observe = "audit_observe" : forall 'n, 'n >= 0. bits('n) -> unit

register path_level : bits(2)
register out_value : bits(45)

function probe_join_after_abstract() -> unit = ()

function level_mask_vpn(level : bits(2)) -> bits(45) = {
  let shift = unsigned(level) * 9;
  let levelMask = sail_ones(shift);
  audit_observe(levelMask);
  probe_join_after_abstract();
  let vpn : bits(45) = sail_ones(45);
  vpn & not_vec(sail_zero_extend(levelMask, 45))
}

function probe_join_caller() -> unit = ()

function prop(level : bits(2)) -> bool = {
  path_level = level;
  out_value = level_mask_vpn(path_level);
  probe_join_caller();
  let reference = sail_shiftleft(sail_ones(45), unsigned(path_level) * 9);
  out_value == reference
}
