// --- TOML
// title = "自由布尔形参可使循环一直继续"
// intent = "R9：静态诊断指出保持不变的守卫及其来源。形参为假时零轮，为真时没有有限上界。"
// symbolic_loop_report = { function = "spin", line = 11, symbol = "keep_going" }
// ---
default Order dec
$include <prelude.sail>

// 只诊断这个入口，保持形参自由。
function spin(keep_going : bool) -> bool = {
  while keep_going do ();
  true
}

// 插件从 prop 保留可达定义。
function prop(keep_going : bool) -> bool = spin(keep_going)
