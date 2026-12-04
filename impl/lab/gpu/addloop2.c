// Upper bound for a GPU Telomare route: each lane runs the add step
// (a, b) -> (a - 1, (b, 0)) on its own unary data, allocating cells
// in its own arena, as an interpreter would (but with no dispatch).
#define CL_TARGET_OPENCL_VERSION 120
#include <CL/cl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static const char *src =
"__kernel void run(__global uint *heap, uint arena, uint m, uint rounds, __global uint *out) {\n"
"  uint id = get_global_id(0);\n"
"  __global uint *H = heap;\n"
"  uint N = get_global_size(0); uint top = 0;\n"
"  /* build a = m as a unary chain, b = 0, d = (a, b) */\n"
"  uint a = 0;\n"
"  for (uint i = 0; i < m; i++) { uint c = 1 + (top++) * N + id; H[2*c] = a; H[2*c+1] = 0; a = c; }\n"
"  uint d = 1 + (top++) * N + id; H[2*d] = a; H[2*d+1] = 0;\n"
"  for (uint r = 0; r < rounds; r++) {\n"
"    uint l = H[2*d];\n"
"    if (l == 0) break;\n"
"    uint ll = H[2*l]; uint rr = H[2*d+1];\n"
"    uint c1 = 1 + (top++) * N + id; H[2*c1] = rr; H[2*c1+1] = 0;\n"
"    uint c2 = 1 + (top++) * N + id; H[2*c2] = ll; H[2*c2+1] = c1;\n"
"    d = c2;\n"
"  }\n"
"  /* size of b */\n"
"  uint b = H[2*d+1]; uint n = 0; while (b) { n++; b = H[2*b]; }\n"
"  out[id] = n;\n"
"}\n";
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e3+t.tv_nsec/1e6;}
int main(int argc,char**argv){
  unsigned lanes=argc>1?atoi(argv[1]):4096, m=argc>2?atoi(argv[2]):1000;
  setenv("RUSTICL_ENABLE","radeonsi",0);
  cl_platform_id pl[4]; cl_uint np; clGetPlatformIDs(4,pl,&np);
  cl_device_id dev; cl_int e=-1; for(unsigned i=0;i<np&&e;i++) e=clGetDeviceIDs(pl[i],CL_DEVICE_TYPE_GPU,1,&dev,NULL);
  if(e){printf("no gpu %d\n",e);return 1;}
  char name[256]; clGetDeviceInfo(dev,CL_DEVICE_NAME,256,name,NULL); printf("%s\n",name);
  cl_context ctx=clCreateContext(NULL,1,&dev,NULL,NULL,&e);
  cl_command_queue q=clCreateCommandQueue(ctx,dev,0,&e);
  cl_program p=clCreateProgramWithSource(ctx,1,&src,NULL,&e);
  double t0=now(); e=clBuildProgram(p,1,&dev,"",NULL,NULL);
  if(e){char log[8192];clGetProgramBuildInfo(p,dev,CL_PROGRAM_BUILD_LOG,8192,log,NULL);printf("build %d: %s\n",e,log);return 1;}
  printf("build %.1f ms\n",now()-t0);
  cl_kernel k=clCreateKernel(p,"run",&e);
  unsigned arena=3*m+8; size_t cells=(size_t)lanes*arena+1;
  cl_mem heap=clCreateBuffer(ctx,CL_MEM_READ_WRITE,cells*8,NULL,&e);
  cl_mem out=clCreateBuffer(ctx,CL_MEM_WRITE_ONLY,lanes*4,NULL,&e);
  unsigned rounds=1u<<30;
  clSetKernelArg(k,0,sizeof heap,&heap); clSetKernelArg(k,1,4,&arena); clSetKernelArg(k,2,4,&m);
  clSetKernelArg(k,3,4,&rounds); clSetKernelArg(k,4,sizeof out,&out);
  size_t g=lanes, l=64;
  for(int rep=0;rep<3;rep++){
    t0=now(); e=clEnqueueNDRangeKernel(q,k,1,NULL,&g,&l,0,NULL,NULL); clFinish(q); double t1=now();
    unsigned *o=malloc(lanes*4); clEnqueueReadBuffer(q,out,CL_TRUE,0,lanes*4,o,0,NULL,NULL);
    printf("lanes %u m %u: %.2f ms (err %d) out[0]=%u out[last]=%u\n",lanes,m,t1-t0,e,o[0],o[lanes-1]); free(o);
  }
  return 0;
}
