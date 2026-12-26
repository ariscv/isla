/* 原 SO 只读转发；在真实 emu 初始化后的 payload 前 fork，子进程独立执行 NEMU。 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#include <signal.h>
// RV64 NEMU difftest_regcpy：32 个 GPR、32 个 FPR，后接特权级、CSR 和 PC。
enum {
 REG_OUTCOME = 11, REG_MODE = 64, REG_MSTATUS = 65, REG_MEPC = 67,
 REG_MTVAL = 69, REG_MCAUSE = 73, REG_SATP = 75, REG_PC = 82, REG_COUNT = 175
};
static int observed;
static pid_t g_nemu_child = -1;
static void wait_nemu_child(void) {
 if (g_nemu_child <= 0) return;
 pid_t child = g_nemu_child;
 g_nemu_child = -1;
 int status = 0;
 pid_t waited;
 do {
  waited = waitpid(child, &status, 0);
 } while (waited < 0 && errno == EINTR);
 if (waited != child) abort();
 fprintf(stderr, "ECFG3_NATIVE child_status=%d\n", status);
 fflush(stderr);
}
__attribute__((destructor)) static void wait_nemu_child_destructor(void) {
 wait_nemu_child();
}
static uint64_t limit_from_env(const char *name) {
 const char *value = getenv(name);
 if (!value) return 0;
 char *end;
 errno = 0;
 uintmax_t limit = strtoumax(value, &end, 10);
 if (value[0] < '0' || value[0] > '9' || *end || errno == ERANGE || limit == 0 || limit > UINT64_MAX) {
  fprintf(stderr, "%s 必须为正整数\n", name);
  _exit(5);
 }
 return (uint64_t)limit;
}
static void *original(void) {
 static void *h;
 if(!h){h=dlopen(getenv("XIANGSHAN_DIFF_SO"),RTLD_NOW|RTLD_LOCAL);if(!h)abort();}
 return h;
}
static void native(uint64_t *before) {
 uint64_t target=strtoull(getenv("PAYLOAD_PC"),0,0);
 if(observed || before[REG_PC]!=target)return;
 observed=1;fflush(NULL);pid_t child=fork();if(child<0)abort();
 if(child==0){
  uint64_t timeout = limit_from_env("ISLA_NEMU_TIMEOUT_SECS");
  if (timeout > UINT_MAX) {
   fprintf(stderr, "ISLA_NEMU_TIMEOUT_SECS 超出 alarm 秒数上限\n");
   _exit(5);
  }
  uint64_t max_steps = limit_from_env("ISLA_NEMU_MAX_STEPS");
  if (timeout) {
   struct sigaction action = {.sa_handler = SIG_DFL};
   sigset_t signals;
   sigemptyset(&action.sa_mask);
   sigemptyset(&signals);
   sigaddset(&signals, SIGALRM);
   if (sigaction(SIGALRM, &action, NULL) || sigprocmask(SIG_UNBLOCK, &signals, NULL)) {
    perror("恢复 NEMU 的 SIGALRM 失败");
    _exit(5);
   }
   alarm((unsigned int)timeout);
  }
  void (*copy)(void *,bool,bool)=dlsym(original(),"difftest_regcpy");
  void (*mem)(uint64_t,void *,size_t,bool)=dlsym(original(),"difftest_memcpy");
  void (*exec)(uint64_t)=dlsym(original(),"difftest_exec");
  if (!copy || !mem || !exec) _exit(5);
  uint64_t state[REG_COUNT];copy(state,false,false);
  FILE *f=fopen("native-nemu-trace.jsonl","wx");if(!f)_exit(5);
  setvbuf(f, NULL, _IOFBF, 1 << 20);
  uint64_t *csr=dlsym(original(),"csr_array");if(csr)fprintf(f,"{\"event\":\"csr\",\"mnstatus\":%lu}\n",csr[0x744]);
  fprintf(f,"{\"event\":\"start\",\"pc\":%lu,\"mode\":%lu,\"mstatus\":%lu,\"satp\":%lu,\"guided_exec\":false}\n",state[REG_PC],state[REG_MODE],state[REG_MSTATUS],state[REG_SATP]);
  uint64_t low=strtoull(getenv("EXIT_LOW"),0,0), high=strtoull(getenv("EXIT_HIGH"),0,0);
  for(uint64_t step=0;;step++){
   copy(state,false,false);
   fprintf(f,"{\"event\":\"step\",\"step\":%" PRIu64 ",\"pc\":%lu,\"mcause\":%lu,\"mtval\":%lu,\"mepc\":%lu,\"x2\":%lu,\"outcome\":%lu,\"mstatus\":%lu}\n",step,state[REG_PC],state[REG_MCAUSE],state[REG_MTVAL],state[REG_MEPC],state[2],state[REG_OUTCOME],state[REG_MSTATUS]);
   if(state[REG_PC]>=low && state[REG_PC]<=high){uint32_t ins;mem(state[REG_PC],&ins,4,false);if(ins==0x0005006b){fclose(f);_exit(0);}}
   if(max_steps && step==max_steps)break;
   exec(1);
  }
  fclose(f);_exit(6);
 }
 g_nemu_child = child;
 atexit(wait_nemu_child);
}
void difftest_regcpy(void *r,bool direction,bool restore){
 void (*call)(void *,bool,bool)=dlsym(original(),"difftest_regcpy");if(!call)abort();
 call(r,direction,restore);
 if(!direction){uint64_t *s=r;native(s);fprintf(stderr,"ECFG3_REF pc=0x%lx mcause=%lu mtval=0x%lx mepc=0x%lx x2=0x%lx outcome=%lu mstatus=0x%lx\n",s[REG_PC],s[REG_MCAUSE],s[REG_MTVAL],s[REG_MEPC],s[2],s[REG_OUTCOME],s[REG_MSTATUS]);}
}
void difftest_guided_exec(void *g){
 uint64_t *s=g;fprintf(stderr,"ECFG3_GUIDE force=%u cause=%lu mtval=0x%lx\n",*(unsigned char*)g,s[1],s[2]);
 void (*copy)(void *,bool,bool)=dlsym(original(),"difftest_regcpy");if(!copy)abort();
 uint64_t state[REG_COUNT];copy(state,false,false);native(state);
 void (*call)(void *)=dlsym(original(),"difftest_guided_exec");if(!call)abort();call(g);
}

/* 同步器可能一次执行多条指令；在每条实际执行前检查起点，避免跨过 payload。 */
void difftest_exec(uint64_t count) {
 void (*copy)(void *,bool,bool)=dlsym(original(),"difftest_regcpy");
 void (*exec)(uint64_t)=dlsym(original(),"difftest_exec");
 if(!copy || !exec)abort();
 for(uint64_t i=0;i<count;i++){
  uint64_t before[REG_COUNT];copy(before,false,false);native(before);exec(1);
 }
}
