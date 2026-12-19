//! cmd_context 的 set-option 会改写库级 gparams，SIGINT 处理器也只读库级 ctrl_c。
//! Bitwuzla 后端只在 Linux/glibc 上构建。并发反证各自独占一个链接命名空间，
//! 只有 SMT-LIB2 文本跨库，所有句柄均由创建它的库操作。
use std::ffi::{CStr, CString};
use std::sync::Mutex;
use z3_sys::*;

// 每次反证已持有一份 HEAVY_QUERIES 额度。按并发峰值加载，归还时只保留库，不保留上下文。
static AVAILABLE: Mutex<Vec<Api>> = Mutex::new(Vec::new());

#[derive(Clone, Copy)]
struct Api {
    mk_config: unsafe extern "C" fn() -> Z3_config,
    del_config: unsafe extern "C" fn(Z3_config),
    mk_context: unsafe extern "C" fn(Z3_config) -> Z3_context,
    del_context: unsafe extern "C" fn(Z3_context),
    malloc_trim: unsafe extern "C" fn(libc::size_t) -> libc::c_int,
    set_error_handler: unsafe extern "C" fn(Z3_context, Z3_error_handler),
    error: unsafe extern "C" fn(Z3_context) -> ErrorCode,
    eval: unsafe extern "C" fn(Z3_context, Z3_string) -> Z3_string,
    interrupt: unsafe extern "C" fn(Z3_context),
}

impl Api {
    unsafe fn load() -> Self {
        let mut info = std::mem::zeroed();
        assert_ne!(libc::dladdr(Z3_eval_smtlib2_string as *const _, &mut info), 0, "无法定位当前 Z3 库");
        // 进程存续期间不卸载库，保证归还的函数指针始终有效。
        let lib = libc::dlmopen(libc::LM_ID_NEWLM, info.dli_fname, libc::RTLD_NOW | libc::RTLD_LOCAL);
        assert!(!lib.is_null(), "无法隔离 Z3 库：{:?}", CStr::from_ptr(libc::dlerror()));
        macro_rules! load {
            ($name:ident) => {{
                let address = libc::dlsym(lib, concat!(stringify!($name), "\0").as_ptr().cast());
                assert!(!address.is_null(), "隔离的 Z3 库缺少 {}", stringify!($name));
                std::mem::transmute::<*mut libc::c_void, _>(address)
            }};
        }
        Self {
            mk_config: load!(Z3_mk_config),
            del_config: load!(Z3_del_config),
            mk_context: load!(Z3_mk_context_rc),
            del_context: load!(Z3_del_context),
            // 从隔离库的依赖链解析，宿主的分配器无法收缩这个命名空间的堆。
            malloc_trim: load!(malloc_trim),
            set_error_handler: load!(Z3_set_error_handler),
            error: load!(Z3_get_error_code),
            eval: load!(Z3_eval_smtlib2_string),
            interrupt: load!(Z3_interrupt),
        }
    }
}

pub(super) struct Context {
    api: Api,
    raw: Z3_context,
}

impl Context {
    pub(super) fn new() -> Self {
        unsafe {
            // 先释放池锁再调用 dlmopen，避免加载耗时串行化或在失败时污染隔离池锁。
            let pooled = AVAILABLE.lock().unwrap().pop();
            let api = pooled.unwrap_or_else(|| Api::load());
            let config = (api.mk_config)();
            let raw = (api.mk_context)(config);
            (api.del_config)(config);
            assert!(!raw.is_null(), "无法创建反证上下文");
            // 解析失败或取消不能触发默认处理器退出进程。由 eval 检查错误码和完整输出。
            (api.set_error_handler)(raw, None);
            Self { api, raw }
        }
    }

    pub(super) fn eval(&self, text: &str) -> Z3_lbool {
        let script = CString::new(format!(
            "(set-option :ctrl_c false)\n(set-option :rewriter.blast_select_store true)\n(set-logic QF_ABV)\n{text}"
        ))
        .unwrap();
        unsafe {
            let output = (self.api.eval)(self.raw, script.as_ptr());
            if output.is_null() || (self.api.error)(self.raw) != ErrorCode::OK {
                return Z3_L_UNDEF;
            }
            match CStr::from_ptr(output).to_bytes().trim_ascii() {
                b"unsat" => Z3_L_FALSE,
                b"sat" => Z3_L_TRUE,
                _ => Z3_L_UNDEF,
            }
        }
    }

    pub(super) fn interrupt_handle(&self) -> Interrupt<'_> {
        Interrupt(self)
    }
}

impl Drop for Context {
    fn drop(&mut self) {
        unsafe {
            (self.api.del_context)(self.raw);
            (self.api.malloc_trim)(0);
        }
        AVAILABLE.lock().unwrap().push(self.api);
    }
}

// 只允许看门线程调用同一命名空间的 Z3_interrupt，借用保证上下文尚未释放。
pub(super) struct Interrupt<'a>(&'a Context);
unsafe impl Send for Interrupt<'_> {}

impl Interrupt<'_> {
    pub(super) fn interrupt(&self) {
        unsafe { (self.0.api.interrupt)(self.0.raw) }
    }
}

#[test]
fn isolated_heap_is_trimmed_before_reuse() {
    if !crate::run_in_test_process(concat!(module_path!(), "::isolated_heap_is_trimmed_before_reuse")) {
        return;
    }
    for (value, expected) in [("false", Z3_L_FALSE), ("true", Z3_L_TRUE), ("false", Z3_L_FALSE)] {
        let ctx = Context::new();
        assert!(AVAILABLE.lock().unwrap().is_empty());
        let trim = ctx.api.malloc_trim as *const ();
        assert_ne!(trim, libc::malloc_trim as *const ());
        assert_eq!(ctx.eval(&format!("(assert {value})(check-sat)")), expected);
        drop(ctx);
        let pool = AVAILABLE.lock().unwrap();
        assert_eq!(pool.len(), 1);
        assert_eq!(pool[0].malloc_trim as *const (), trim);
    }
}
