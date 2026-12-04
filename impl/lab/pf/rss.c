// rss CMD ARGS..: run, print wall ms, user ms, sys ms, peak RSS MB, minor faults to stderr
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <sys/wait.h>
#include <sys/resource.h>
#include <time.h>
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
int main(int argc,char**argv){
  double t0=now(); pid_t p=fork();
  if(!p){execvp(argv[1],argv+1);_exit(127);}
  int st; struct rusage ru; wait4(p,&st,0,&ru); double t1=now();
  fprintf(stderr,"wall %.0f ms user %.0f sys %.0f rss %ld MB minflt %ld\n",(t1-t0)*1e3,
    ru.ru_utime.tv_sec*1e3+ru.ru_utime.tv_usec/1e3, ru.ru_stime.tv_sec*1e3+ru.ru_stime.tv_usec/1e3,
    ru.ru_maxrss/1024, ru.ru_minflt);
  return WEXITSTATUS(st);
}
