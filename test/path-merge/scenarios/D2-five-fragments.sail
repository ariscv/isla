// --- TOML
// title = "五个片段汇合"
// intent = "让一个汇合点接收五个片段，并覆盖两种到达次序。"
// status = "todo"
// reason = "还需构造恰好五个片段的 Sail，并确定输入分组。"
// expect_paths_unmerged = 0
// expect_paths_merged = 0
// ---
default Order dec
$include <prelude.sail>

function prop() -> bool = true
