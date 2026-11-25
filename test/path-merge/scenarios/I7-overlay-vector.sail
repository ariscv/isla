// --- TOML
// title = "符号下标向量跨分支读写和寄存器出口"
// intent = "在共同写入后，一臂覆盖同一符号下标，另一臂保留原值。观察汇合后的寄存器写入和读回结果。"
// inputs = { path_index = 2, path_arm = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两臂向量长度和元素类型相同，输出由分支和符号下标决定。"
// ---
default Order dec
$include <prelude.sail>

register path_index : bits(2)
register path_arm : bits(1)
register saved : vector(4, bits(1))
register out_value : bits(1)

function prop(i : bits(2), arm : bits(1)) -> bool = {
  path_index = i;
  path_arm = arm;
  var slots : vector(4, bits(1)) = [0b0, 0b0, 0b0, 0b0];
  slots[unsigned(i)] = 0b1;
  if arm == 0b0 then { slots[unsigned(i)] = 0b0 } else { () };
  saved = slots;
  out_value = saved[unsigned(i)];
  out_value == arm
}
