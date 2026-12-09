// --- TOML
// title = "普通汇合点死局部变量不阻碍合并"
// intent = "两臂给入口已存在的局部联合变量写入不同构造子，汇合后不再读取该变量，合并模式只进入一次续接。"
// inputs = { path_x = 1 }
// must_merge = "死局部槽在汇合后不可读，不应因两臂构造子不同导致拆分。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b10" }, accesses = [] },
//   { input = [1], values = { out_value = "#b11" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish_value", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

union DeadU = { DA : bits(2), DB : bits(4) }

register path_x : bits(1)
register out_value : bits(2)

function helper(x : bits(1)) -> bits(2) = {
  var dead_tmp : DeadU = DA(0b00);
  let res : bits(2) = if x == 0b0 then { dead_tmp = DA(0b01); 0b10 } else { dead_tmp = DB(0b1111); 0b11 }; // @fork choose-dead-local
  res // @join resume-helper
}

function finish_value(value : bits(2)) -> bits(2) = {
  out_value = value;
  value
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let res = helper(x);
  let _ = finish_value(res);
  out_value == (0b1 @ x)
}
