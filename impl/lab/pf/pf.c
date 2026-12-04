#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <time.h>
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
int main(void){
  size_t n = 1ull<<30;
  char* p = mmap(0,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);
  double t0=now();
  for(size_t i=0;i<n;i+=4096) p[i]=1;
  double t1=now();
  for(size_t i=0;i<n;i+=4096) p[i]=2;
  double t2=now();
  printf("first touch: %.1f ns/page   second: %.1f ns/page\n",(t1-t0)*1e9/(n/4096),(t2-t1)*1e9/(n/4096));
  return 0;
}
