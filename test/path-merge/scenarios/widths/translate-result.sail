// --- TOML
// title = "从 Bare 提前返回到翻译结果"
// intent = "最高位为 1 时 Bare 返回 Ok(0)。其余四个模式中，前两项非规范，后两项由 walk 的负载异或得到 Err(3)、Ok(1)。五个出口共用一次标签投影。"
// inputs = { path_mode = 3 }
// expect_paths_unmerged = 5
// expect_paths_merged = 1
// reason = "早期长跑配置在 translate 的位宽断言处返回 SymbolicAssertion，曾交付五条正常路径。当前场景继承两套配置，均要求译址出口合并。"
// must_merge = "断言在所有合法位宽上成立，Bare 与三个翻译出口最终均返回带标签和负载的正常结果。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b101" }, accesses = [] },
//   { input = [1], values = { out_value = "#b101" }, accesses = [] },
//   { input = [2], values = { out_value = "#b111" }, accesses = [] },
//   { input = [3], values = { out_value = "#b001" }, accesses = [] },
//   { input = [4], values = { out_value = "#b000" }, accesses = [] },
//   { input = [5], values = { out_value = "#b000" }, accesses = [] },
//   { input = [6], values = { out_value = "#b000" }, accesses = [] },
//   { input = [7], values = { out_value = "#b000" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "project_walk", off = [[[4], [5], [6], [7]], [[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>
mapping mode_width : bits(2) <-> {32, 39, 48, 57} = {
  0b00 <-> 32, 0b01 <-> 39, 0b10 <-> 48, 0b11 <-> 57,
}
union Walk = { Ok : bits(2), Err : bits(2) }
function walk(w : {32, 39, 48, 57}) -> Walk = if w == 48 then Err(0b10) else Ok(0b11) // @fork choose-walk-w @fork choose-walk-w-2 @fork choose-walk-w-3 @join resume-walk-w @join resume-walk-w-2
function translate(m : bits(3)) -> Walk = {
  if m[2 .. 2] == 0b1 then return Ok(0b00); // @fork choose-m-b1
  let 'w = mode_width(m[1 .. 0]); // @fork choose-w-mode-width @join resume-w-mode-width @join resume-w-mode-width-2
  let addr = 0x0000004000000000;
  assert(w <= length(addr)); // @fork choose-w-length @join resume-w-length
  let low = addr[w - 1 .. 0]; // @fork choose-low-addr @join resume-low-addr
  if sail_sign_extend(low, 64) != addr then Err(0b01) else // @fork choose-sail-sign-extend-low
    match walk(w) { Ok(p) => Ok(xor_vec(p, 0b10)), Err(e) => Err(xor_vec(e, 0b01)) } // @fork choose-walk-w-4 @join resume-walk-w-3
}
register path_mode : bits(3)
register out_value : bits(3)
function project_walk(result : Walk) -> bits(3) =
  match result { Ok(p) => 0b0 @ p, Err(e) => 0b1 @ e } // @fork choose-result-ok @join resume-result-ok

function prop(m : bits(3)) -> bool = {
  path_mode = m;
  out_value = project_walk(translate(m));
  let table = sail_shiftright(0x0000000001070505, 8 * unsigned(m));
  out_value == table[2 .. 0]
}
