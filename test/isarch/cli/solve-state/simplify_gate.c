// 只在测试 IR 的特定比较处等待整场中断。C API
// 调用是否真的可取消由原生大式测试验证。
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>
#include <z3.h>
static _Atomic(Z3_context) active;
static atomic_bool observed, claimed;
Z3_ast Z3_simplify(Z3_context ctx, Z3_ast ast) {
  Z3_ast (*next)(Z3_context, Z3_ast) = dlsym(RTLD_NEXT, "Z3_simplify");
  if (!atomic_load(&claimed) && Z3_is_app(ctx, ast)) {
    Z3_app app = Z3_to_app(ctx, ast);
    if (Z3_get_decl_kind(ctx, Z3_get_app_decl(ctx, app)) == Z3_OP_EQ) {
      for (unsigned i = 0; i < Z3_get_app_num_args(ctx, app); ++i) {
        Z3_ast arg = Z3_get_app_arg(ctx, app, i);
        uint64_t n;
        if (Z3_is_numeral_ast(ctx, arg) &&
            Z3_get_numeral_uint64(ctx, arg, &n) && n == 0x35ab1234 &&
            !atomic_exchange(&claimed, 1)) {
          atomic_store(&active, ctx);
          fprintf(stderr, "fixture entered Z3_simplify\n");
          while (!atomic_load(&observed))
            usleep(1000);
          fprintf(stderr, "fixture interrupted Z3_simplify\n");
          atomic_store(&active, NULL);
          return ast;
        }
      }
    }
  }
  return next(ctx, ast);
}
void Z3_interrupt(Z3_context ctx) {
  void (*next)(Z3_context) = dlsym(RTLD_NEXT, "Z3_interrupt");
  next(ctx);
  if (ctx == atomic_load(&active))
    atomic_store(&observed, 1);
}
