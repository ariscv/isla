//! 在增量直译时按依赖顺序记录算子。独立会话只重放这些数据，不读 Z3 上下文。
use super::*;
use std::ffi::CString;

#[derive(Clone, Copy)]
enum SortOp {
    Bool,
    Bits(u32),
    Array(Z3_sort, Z3_sort),
}

pub(super) enum Op {
    Small(Z3_sort, u64),
    Wide(Z3_sort, CString),
    ConstArray(Z3_sort),
    Symbol(Z3_func_decl, Z3_sort, Vec<Z3_sort>),
    Builtin(u32, [u32; 2]),
}

#[derive(Default)]
pub(super) struct Dag {
    sorts: Vec<(Z3_sort, SortOp)>,
    // 每个节点记录它在连续参数表中的结束位置，避免逐节点分配。
    pub steps: Vec<(Z3_ast, Op, usize)>,
    pub args: Vec<Z3_ast>,
}

impl Dag {
    pub(super) fn retract(&mut self, permanent: &Translation) {
        self.sorts.truncate(permanent.sorts.len());
        self.steps.truncate(permanent.terms.len());
        self.args.truncate(self.steps.last().map_or(0, |step| step.2));
    }
}

impl Session {
    unsafe fn declare_sort(&mut self, sort: Z3_sort, op: SortOp) {
        let value = match op {
            SortOp::Bool => bitwuzla_mk_bool_sort(self.tm),
            SortOp::Bits(width) => bitwuzla_mk_bv_sort(self.tm, width.into()),
            SortOp::Array(domain, range) => {
                bitwuzla_mk_array_sort(self.tm, self.translated.sorts[&domain], self.translated.sorts[&range])
            }
        };
        self.translated.sorts.insert(sort, value);
    }

    unsafe fn read_sort(&mut self, z3: Z3_context, sort: Z3_sort) -> Z3_sort {
        if !self.translated.sorts.contains_key(&sort) {
            let op = match Z3_get_sort_kind(z3, sort) {
                SortKind::Bool => SortOp::Bool,
                SortKind::BV => SortOp::Bits(Z3_get_bv_sort_size(z3, sort)),
                SortKind::Array => {
                    assert_eq!(rewrite::Z3_get_array_arity(z3, sort), 1, "Bitwuzla 仅支持一维数组");
                    SortOp::Array(
                        self.read_sort(z3, Z3_get_array_sort_domain(z3, sort)),
                        self.read_sort(z3, Z3_get_array_sort_range(z3, sort)),
                    )
                }
                other => panic!("Bitwuzla 收到未降低的排序 {other:?}"),
            };
            self.declare_sort(sort, op);
            if let Some(dag) = &mut self.replay {
                dag.sorts.push((sort, op));
            }
        }
        sort
    }

    pub(super) unsafe fn read_op(&mut self, z3: Z3_context, node: Z3_ast, decl: Z3_func_decl, kind: u32) -> Op {
        let index = |i| u32::try_from(Z3_get_decl_int_parameter(z3, decl, i)).unwrap();
        match kind {
            decl_kind::BNUM => {
                let sort = self.read_sort(z3, Z3_get_sort(z3, node));
                if Z3_get_bv_sort_size(z3, sort) <= 64 {
                    let mut value = 0;
                    assert!(Z3_get_numeral_uint64(z3, node, &mut value), "至多 64 位的位向量字面量必须能转换为 u64");
                    Op::Small(sort, value)
                } else {
                    Op::Wide(sort, CStr::from_ptr(Z3_get_numeral_string(z3, node)).to_owned())
                }
            }
            decl_kind::CONST_ARRAY => Op::ConstArray(self.read_sort(z3, Z3_get_sort(z3, node))),
            decl_kind::UNINTERPRETED => {
                let range = self.read_sort(z3, Z3_get_sort(z3, node));
                let domain =
                    (0..Z3_get_domain_size(z3, decl)).map(|i| self.read_sort(z3, Z3_get_domain(z3, decl, i))).collect();
                Op::Symbol(decl, range, domain)
            }
            decl_kind::EXTRACT => Op::Builtin(kind, [index(0), index(1)]),
            decl_kind::SIGN_EXT
            | decl_kind::ZERO_EXT
            | decl_kind::REPEAT
            | decl_kind::ROTATE_LEFT
            | decl_kind::ROTATE_RIGHT
            | decl_kind::BIT2BOOL => Op::Builtin(kind, [index(0), 0]),
            decl_kind::BSMUL_NO_OVFL | decl_kind::BSMUL_NO_UDFL => {
                Op::Builtin(kind, [Z3_get_bv_sort_size(z3, Z3_get_domain(z3, decl, 0)), 0])
            }
            _ => Op::Builtin(kind, [0, 0]),
        }
    }
}

pub(super) struct Whole<'a> {
    pub dag: &'a Dag,
    pub roots: &'a [Z3_ast],
    pub seed: Option<u32>,
    pub interrupt: Interrupt,
}

// 安全性：根断言在作用域内始终存活。后台线程只读重放数据，Z3 指针只用作表键，
// 不解引用也不调用 Z3 API。重放会创建独立的 Bitwuzla 会话，不与调用线程共享。
unsafe impl Send for Whole<'_> {}

// 整式重放和可选搜索都通过此类型移交独占会话。
pub(super) struct Completed(pub Session);
// 安全性：移交的是整个 Bitwuzla 会话的所有权，发送方和接收方不会并发访问。
// 后台搜索及释放会话均不解引用 Z3 指针，也不调用 Z3 API。模型恢复只在原线程执行。
unsafe impl Send for Completed {}

impl Whole<'_> {
    pub(super) unsafe fn prepare(self) -> Option<Completed> {
        if self.interrupt.stopped() {
            return None;
        }
        let mut session = Session::new(self.seed, self.interrupt);
        for &(sort, op) in &self.dag.sorts {
            if session.interrupt.stopped() {
                return None;
            }
            session.declare_sort(sort, op);
        }
        let mut args = Vec::new();
        let mut start = 0;
        for &(node, ref op, end) in &self.dag.steps {
            if session.interrupt.stopped() {
                return None;
            }
            args.clear();
            args.extend(self.dag.args[start..end].iter().map(|arg| session.translated.terms[arg]));
            let term = session.translate(node, op, &mut args);
            session.translated.terms.insert(node, term);
            start = end;
        }
        args.clear();
        for root in self.roots {
            if session.interrupt.stopped() {
                return None;
            }
            args.push(session.translated.terms[root]);
        }
        let conjunction = session.builtin(decl_kind::AND, [0, 0], &args);
        bitwuzla_assert(session.solver, conjunction);
        (!session.interrupt.stopped()).then_some(Completed(session))
    }
}
