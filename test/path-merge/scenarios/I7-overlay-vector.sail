// --- TOML
// title = "符号下标向量跨分支读写和寄存器出口"
// intent = "在共同写入后，一臂覆盖同一符号下标，另一臂保留原值。观察汇合后的寄存器写入和读回结果。arm=0 时四位全零，arm=1 时只有下标 i 处为一；两臂共用写回。"
// registers = ["saved_bits"]
// tail_function = "pack_saved"
// inputs = { path_index = 2, path_arm = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两臂向量长度和元素类型相同，输出由分支和符号下标决定。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0", saved_bits = "#b0000" }, writes = [] },
//   { input = [0, 1], values = { out_value = "#b1", saved_bits = "#b0001" }, writes = [] },
//   { input = [1, 0], values = { out_value = "#b0", saved_bits = "#b0000" }, writes = [] },
//   { input = [1, 1], values = { out_value = "#b1", saved_bits = "#b0010" }, writes = [] },
//   { input = [2, 0], values = { out_value = "#b0", saved_bits = "#b0000" }, writes = [] },
//   { input = [2, 1], values = { out_value = "#b1", saved_bits = "#b0100" }, writes = [] },
//   { input = [3, 0], values = { out_value = "#b0", saved_bits = "#b0000" }, writes = [] },
//   { input = [3, 1], values = { out_value = "#b1", saved_bits = "#b1000" }, writes = [] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_index : bits(2)
register path_arm : bits(1)
register saved_bits : bits(4)
register saved : vector(4, bits(1))
register out_value : bits(1)

function pack_saved(slots : vector(4, bits(1))) -> bits(4) =
  slots[3] @ slots[2] @ slots[1] @ slots[0]

function prop(i : bits(2), arm : bits(1)) -> bool = {
  path_index = i;
  path_arm = arm;
  var slots : vector(4, bits(1)) = [0b0, 0b0, 0b0, 0b0];
  slots[unsigned(i)] = 0b1;
  if arm == 0b0 then { slots[unsigned(i)] = 0b0 } else { () };
  saved = slots;
  saved_bits = pack_saved(saved);
  out_value = saved[unsigned(i)];
  out_value == arm
}
