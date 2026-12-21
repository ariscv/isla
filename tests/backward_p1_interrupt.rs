//! 进程停止信号影响所有线程，单独运行以免中断其他夹具的求解器。
use isla_lib::{
    error::ExecError,
    executor::program_control::{self, CheckScope, ProgramControl},
    smt::with_interruptible_query,
};
use std::time::Duration;

#[test]
fn r24_查询退出时停止信号不得改写已产生的内部错误() {
    let control = ProgramControl::install();
    let scope = CheckScope::enter(true);
    let actual = with_interruptible_query::<()>(Duration::from_secs(1), || {
        let original = ExecError::Z3Error("查询的原始错误".into());
        program_control::cancel_internal();
        assert_eq!(program_control::stopping(), true);
        Err(original)
    });
    drop(scope);
    drop(control);
    assert!(matches!(&actual, Err(ExecError::Z3Error(msg)) if msg == "查询的原始错误"), "收到 {actual:?}");
}
