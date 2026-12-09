// --- TOML
// title = "旋转位向量比较与前缀守卫"
// intent = "上位段前提排除越界侧，另一条分支保留模回绕，并在共同续接处核对输出。"
// inputs = { path_side = 1, path_low = 1 }
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x07" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#x08" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x05" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#x06" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish_rotation", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_side : bits(1)
register path_low : bits(1)
register out_value : bits(8)

function finish_rotation(value : bits(8)) -> unit = { out_value = value }

function prop(side : bits(1), low : bits(1)) -> bool = {
  path_side = side;
  path_low = low;
  let value : bits(8) = if side == 0b0 then { // @fork choose-rotation
    let word = 0b0000000 @ low;
    let shifted = word + 0x07;
    if unsigned(shifted) <= 17 then shifted else 0xee // @fork check-rotation-bound
  } else {
    (0b1111111 @ low) + 0x07
  };
  finish_rotation(value); // @join resume-rotation
  true
}
