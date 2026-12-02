//! 场景详细诊断：事件初次生成时分配序号，保存点包装、发布与检查点重放沿用该序号。
use super::{loop_observations, merge_diagnostics};
use crate::bitvector::BV;
use crate::executor::LocalFrame;
use crate::ir::Symtab;
use crate::source_loc::SourceLoc;
use crate::zencode;
use serde_json::json;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fmt::Debug;
use std::sync::atomic::{AtomicU32, Ordering};

pub(crate) fn enabled() -> bool {
    loop_observations::enabled() && merge_diagnostics::detail_enabled()
}

#[derive(serde::Serialize)]
struct Site {
    function: String,
    pc: usize,
    instance: usize,
}

thread_local! {
    static SITE: RefCell<Option<Site>> = const { RefCell::new(None) };
    static READS: RefCell<Vec<BTreeSet<u32>>> = const { RefCell::new(Vec::new()) };
}

pub(crate) struct Step(Option<Site>);

impl Step {
    pub(crate) fn enter<B: BV>(frame: &LocalFrame<B>, names: &Symtab) -> Option<Self> {
        enabled().then(|| {
            Self(SITE.replace(Some(Site {
                function: zencode::decode(names.to_str(frame.function_name)),
                pc: frame.pc,
                instance: frame.local_state.call_instance,
            })))
        })
    }
}

impl Drop for Step {
    fn drop(&mut self) {
        SITE.replace(self.0.take());
    }
}

pub(crate) fn origin(loc: SourceLoc) -> u32 {
    static NEXT: AtomicU32 = AtomicU32::new(1);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    assert_ne!(id, 0);
    SITE.with_borrow(|site| eprintln!("{}", json!({"kind":"proof_origin","id":id,"site":site,"source":loc})));
    id
}

pub(crate) fn touch(id: u32) {
    if enabled() {
        READS.with_borrow_mut(|stack| {
            for roots in stack {
                roots.insert(id);
            }
        });
    }
}

pub(crate) fn observe<T: Debug>(kind: &str, target: impl FnOnce() -> serde_json::Value, f: impl FnOnce() -> T) -> T {
    if !enabled() {
        return f();
    }
    READS.with_borrow_mut(|stack| stack.push(BTreeSet::new()));
    // 内层诊断异常退出时也弹回父查询。
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            READS.with_borrow_mut(|stack| {
                stack.pop().unwrap();
            });
        }
    }
    let guard = Pop;
    let result = f();
    let roots = READS.with_borrow_mut(|stack| std::mem::take(stack.last_mut().unwrap()));
    drop(guard);
    SITE.with_borrow(|site| {
        eprintln!(
            "{}",
            json!({"kind":"proof_access","operation":kind,"target":target(),
        "result":format!("{result:?}"),"site":site,"roots":roots})
        )
    });
    result
}
