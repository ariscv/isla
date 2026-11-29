// --- TOML
// title = "抽象事件的变长实参按可行位宽拆分"
// intent = "level 乘 9 得到 0、9、18、27 四种实参位宽。抽象调用须保留原位宽，随后按定宽 Sail 规格校验掩码。"
// inputs = { path_level = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 4
// must_not_merge = "抽象调用事件的实参已收束为定宽值。普通执行迹的该事件没有可供消费端解码的逐臂守卫，四种位宽分别保留。"
// ---
default Order dec
$include <prelude.sail>

$abstract audit_observe
val audit_observe = "audit_observe" : forall 'n, 'n >= 0. bits('n) -> unit

register path_level : bits(2)
register out_value : bits(45)

function level_mask_vpn(level : bits(2)) -> bits(45) = {
  let shift = unsigned(level) * 9;
  let levelMask = sail_ones(shift);
  audit_observe(levelMask);
  let vpn : bits(45) = sail_ones(45);
  vpn & not_vec(sail_zero_extend(levelMask, 45))
}

function prop() -> bool = {
  out_value = level_mask_vpn(path_level);
  let reference = sail_shiftleft(sail_ones(45), unsigned(path_level) * 9);
  out_value == reference
}
