// A sampling profiler to link into an emitted Bend C program (lab only).
#define _GNU_SOURCE
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <ucontext.h>
#define NS 400000
static unsigned long pcs[NS], rc[NS], r10[NS]; static volatile int npc;
static void on(int s, siginfo_t* i, void* u){ ucontext_t* c=u; if(npc<NS) { rc[npc]=c->uc_mcontext.gregs[REG_RCX]; r10[npc]=c->uc_mcontext.gregs[REG_R10]; pcs[npc++]=c->uc_mcontext.gregs[REG_RIP]; } }
static void dump(void){ FILE* f=fopen(getenv("PROF_OUT")?getenv("PROF_OUT"):"prof.out","w"); for(int i=0;i<npc;i++) fprintf(f,"%lx %lx %lx\n",pcs[i],rc[i],r10[i]); fclose(f); }
__attribute__((constructor)) static void init(void){
  struct sigaction sa; memset(&sa,0,sizeof sa); sa.sa_sigaction=on; sa.sa_flags=SA_SIGINFO|SA_RESTART; sigaction(SIGPROF,&sa,0);
  struct itimerval it={{0,500},{0,500}}; setitimer(ITIMER_PROF,&it,0); atexit(dump);
}
