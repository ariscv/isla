//! Bitwuzla 0.11.1 的 C 接口子集。枚举值在构建时从实际头文件读取。
use std::ffi::{c_char, c_void};

include!(concat!(env!("OUT_DIR"), "/bitwuzla_constants.rs"));

pub enum Manager {}
pub enum Options {}
pub enum Solver {}
pub enum NativeSort {}
pub enum NativeTerm {}
pub type Sort = *mut NativeSort;
pub type Term = *mut NativeTerm;

extern "C" {
    pub fn bitwuzla_term_manager_new() -> *mut Manager;
    pub fn bitwuzla_term_manager_delete(tm: *mut Manager);
    pub fn bitwuzla_options_new() -> *mut Options;
    pub fn bitwuzla_options_delete(opts: *mut Options);
    pub fn bitwuzla_set_option(opts: *mut Options, key: u32, value: u64);
    pub fn bitwuzla_new(tm: *mut Manager, opts: *const Options) -> *mut Solver;
    pub fn bitwuzla_delete(solver: *mut Solver);
    #[cfg(test)]
    pub fn bitwuzla_get_termination_callback_state(solver: *mut Solver) -> *mut c_void;
    pub fn bitwuzla_set_termination_callback(
        solver: *mut Solver,
        callback: unsafe extern "C" fn(*mut c_void) -> i32,
        state: *mut c_void,
    );
    pub fn bitwuzla_mk_bool_sort(tm: *mut Manager) -> Sort;
    pub fn bitwuzla_mk_bv_sort(tm: *mut Manager, width: u64) -> Sort;
    pub fn bitwuzla_mk_array_sort(tm: *mut Manager, index: Sort, element: Sort) -> Sort;
    pub fn bitwuzla_mk_fun_sort(tm: *mut Manager, arity: u64, domain: *const Sort, range: Sort) -> Sort;
    pub fn bitwuzla_mk_true(tm: *mut Manager) -> Term;
    pub fn bitwuzla_mk_false(tm: *mut Manager) -> Term;
    pub fn bitwuzla_mk_bv_min_signed(tm: *mut Manager, sort: Sort) -> Term;
    pub fn bitwuzla_mk_bv_value_uint64(tm: *mut Manager, sort: Sort, value: u64) -> Term;
    pub fn bitwuzla_mk_bv_value(tm: *mut Manager, sort: Sort, digits: *const c_char, base: u8) -> Term;
    pub fn bitwuzla_mk_const(tm: *mut Manager, sort: Sort, symbol: *const c_char) -> Term;
    pub fn bitwuzla_mk_const_array(tm: *mut Manager, sort: Sort, value: Term) -> Term;
    pub fn bitwuzla_mk_term_indexed(
        tm: *mut Manager,
        kind: u32,
        argc: u32,
        args: *const Term,
        idxc: u32,
        indices: *const u64,
    ) -> Term;
    pub fn bitwuzla_assert(solver: *mut Solver, term: Term);
    pub fn bitwuzla_push(solver: *mut Solver, levels: u32);
    pub fn bitwuzla_pop(solver: *mut Solver, levels: u32);
    pub fn bitwuzla_check_sat(solver: *mut Solver) -> u32;
    pub fn bitwuzla_check_sat_assuming(solver: *mut Solver, argc: u32, args: *const Term) -> u32;
    pub fn bitwuzla_get_unsat_assumptions(solver: *mut Solver, size: *mut usize) -> *const Term;
    pub fn bitwuzla_get_value(solver: *mut Solver, term: Term) -> Term;
    pub fn bitwuzla_term_release(term: Term);
    pub fn bitwuzla_term_value_get_bool(term: Term) -> bool;
    pub fn bitwuzla_term_value_get_str_fmt(term: Term, base: u8) -> *const c_char;
    pub fn bitwuzla_term_get_kind(term: Term) -> u32;
    pub fn bitwuzla_term_get_children(term: Term, size: *mut usize) -> *const Term;
}
