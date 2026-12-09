#include <stdio.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
int main(void){
  enum { N = 50000000 };
  _Atomic uint32_t* a = aligned_alloc(64, 64*1024);
  for (int i=0;i<1024*16;i++) a[i]=0;
  double t0=now();
  for (int i=0;i<N;i++) atomic_fetch_add_explicit(&a[(i&7)*16], 1, memory_order_relaxed);
  double t1=now();
  volatile uint32_t* b=(volatile uint32_t*)a;
  for (int i=0;i<N;i++) b[(i&7)*16]+=1;
  double t2=now();
  for (int i=0;i<N;i++) { atomic_thread_fence(memory_order_seq_cst); b[(i&7)*16]+=1; }
  double t3=now();
  printf("lock add %.2f ns   plain add %.2f ns   mfence+add %.2f ns  (%u)\n",(t1-t0)*1e9/N,(t2-t1)*1e9/N,(t3-t2)*1e9/N,a[0]);
  return 0;
}
