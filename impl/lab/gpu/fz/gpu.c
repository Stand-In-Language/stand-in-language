// Gpu.run: Telomare's jobs on a GPU, through OpenCL (impl/Gpu.bend).
//
// This is the only code outside Bend that the command relies on, and only
// in its `gpu` mode. Nothing a law names (T.run, T.one, T.many, T.gpu, ...)
// reaches it. It does three things, and decides nothing:
//   1. reads the jobs Bend hands it (a T.Code, a datum, a condition each),
//      in place, without taking them, into flat arrays;
//   2. runs them on the GPU, one lane a job, with the kernel below: an
//      interpreter of the same T.Code that T.exec runs (Telomare.bend);
//   3. builds the answers back as Bend data, in the jobs' order.
// When anything fails (no OpenCL, no GPU, a lane out of room) it answers
// the empty list, and Bend runs the jobs on the cores instead.
//
// OpenCL is opened at run time (dlopen), so the binary needs no OpenCL to
// build or to run. On this machine's AMD card Mesa's rusticl serves it
// (RUSTICL_ENABLE=radeonsi is set here if unset); on an NVIDIA machine the
// driver's own OpenCL does.
//
// Environment: TELOMARE_GPU_VERBOSE=1 prints what happens and how long it
// takes; TELOMARE_GPU_ROOM=n (tests only) gives each lane n cells a half
// at most, so that lanes collect often and run out of room.

#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

// The constructor ids Bend gives Spec's and Telomare's types, named after
// the file paths as impl/Main.bend and impl/Bench.bend import them.
#if !defined(CID_____________Spec_Pair) || !defined(CID__________Telomare_Get)
#error "gpu.c: Spec/Telomare constructor ids not found (import paths changed?)"
#endif

// OpenCL, by hand: only what is used, so no headers are needed
typedef int32_t  cl_int;
typedef uint32_t cl_uint;
typedef uint64_t cl_ulong;
typedef cl_ulong cl_bitfield;
typedef void*    cl_platform_id;
typedef void*    cl_device_id;
typedef void*    cl_context;
typedef void*    cl_command_queue;
typedef void*    cl_mem;
typedef void*    cl_program;
typedef void*    cl_kernel;
#define CL_DEVICE_TYPE_GPU       (1 << 2)
#define CL_MEM_READ_WRITE        (1 << 0)
#define CL_MEM_READ_ONLY         (1 << 2)
#define CL_DEVICE_NAME           0x102B
#define CL_DEVICE_MAX_MEM_ALLOC_SIZE 0x1010
#define CL_PROGRAM_BUILD_LOG     0x1183
#define CL_DEVICE_LOCAL_MEM_SIZE 0x1023
#define CL_DEVICE_GLOBAL_MEM_SIZE 0x101F

static struct {
  cl_int (*GetPlatformIDs)(cl_uint, cl_platform_id*, cl_uint*);
  cl_int (*GetDeviceIDs)(cl_platform_id, cl_bitfield, cl_uint, cl_device_id*, cl_uint*);
  cl_int (*GetDeviceInfo)(cl_device_id, cl_uint, size_t, void*, size_t*);
  cl_context (*CreateContext)(void*, cl_uint, const cl_device_id*, void*, void*, cl_int*);
  cl_command_queue (*CreateCommandQueue)(cl_context, cl_device_id, cl_bitfield, cl_int*);
  cl_program (*CreateProgramWithSource)(cl_context, cl_uint, const char**, const size_t*, cl_int*);
  cl_int (*BuildProgram)(cl_program, cl_uint, const cl_device_id*, const char*, void*, void*);
  cl_int (*GetProgramBuildInfo)(cl_program, cl_device_id, cl_uint, size_t, void*, size_t*);
  cl_kernel (*CreateKernel)(cl_program, const char*, cl_int*);
  cl_mem (*CreateBuffer)(cl_context, cl_bitfield, size_t, void*, cl_int*);
  cl_int (*ReleaseMemObject)(cl_mem);
  cl_int (*SetKernelArg)(cl_kernel, cl_uint, size_t, const void*);
  cl_int (*EnqueueWriteBuffer)(cl_command_queue, cl_mem, cl_uint, size_t, size_t, const void*, cl_uint, const void*, void*);
  cl_int (*EnqueueReadBuffer)(cl_command_queue, cl_mem, cl_uint, size_t, size_t, void*, cl_uint, const void*, void*);
  cl_int (*EnqueueNDRangeKernel)(cl_command_queue, cl_kernel, cl_uint, const size_t*, const size_t*, const size_t*, cl_uint, const void*, void*);
  cl_int (*Finish)(cl_command_queue);
} cl;

// The kernel
// ==========
// Cells: L[i], R[i] are the halves of cell i; 0 is the atom. Cells 1..nin
// are the jobs' inputs (read only). Each lane then has two half-spaces of K
// cells, interleaved with the other lanes' (slot s of half h of lane x is
// cell base + (h*K + s)*N + x), so lanes that run in step touch adjacent
// words. A full half is copied live into the other (Cheney); a lane that
// still has no room stops with OUT, and the whole batch goes to the cores.
//
// Code: 3 words a node (op, x, y), the ops in T.Code's order. A path is an
// index into P: its length, then its steps 32 to a word (bit 1: right).
//
// Each lane runs exec(code[root], input, cond) with its own stack (3 words
// a frame, interleaved too). A launch runs each lane `fuel` steps at most;
// the state stays in global memory and the host launches again until every
// lane is DONE.
static const char* tg_src =
"enum { ZAP, GET, ON, SEQ, DUP, PAR, SWP, KR, KL, SEL, TST, ALT, OPT, OPN, REP,\n"
"  TWW, TWU, TWGW, TWGU };\n"
"enum { K_SEQ, K_HALF, K_PAIR, K_KR, K_KL, K_TST, K_TW, K_TG1, K_TG2 };\n"
"enum { EVAL, RET };\n"
"enum { RUN = 0, DONE = 1, OUT = 2, DEEP = 3 };\n"
"#define FWD 0x80000000u\n"
"typedef struct { __global uint *L, *R; uint base, N, K, x, h, top; } Heap;\n"
"uint cell(Heap *m, uint h, uint s) { return m->base + (h * m->K + s) * m->N + m->x; }\n"
"uint fwd(Heap *m, uint r) {\n"
"  if (r < m->base) return r;\n"
"  uint l = m->L[r];\n"
"  if (l & FWD) return l & ~FWD;\n"
"  uint n = cell(m, m->h, m->top++);\n"
"  m->L[n] = l; m->R[n] = m->R[r]; m->L[r] = FWD | n;\n"
"  return n;\n"
"}\n"
"uint fwdk(Heap *m, uint k, uint r) {\n"
"  return (k == K_HALF || k == K_PAIR || k == K_TST || k == K_TG2) ? fwd(m, r) : r;\n"
"}\n"
"/* copy what is live into the other half: roots are the stack, d, a, b */\n"
"void gc(Heap *m, __global uint *S, uint sp, uint *d, uint *a, uint *b) {\n"
"  m->h ^= 1; m->top = 0;\n"
"  uint N = m->N, x = m->x;\n"
"  *d = fwd(m, *d); *a = fwd(m, *a); *b = fwd(m, *b);\n"
"  for (uint s = 0; s < sp; s++) {\n"
"    uint i = (s * 3) * N + x;\n"
"    S[i + 2 * N] = fwdk(m, S[i], S[i + 2 * N]);\n"
"  }\n"
"  for (uint s = 0; s < m->top; s++) {\n"
"    uint c = cell(m, m->h, s);\n"
"    m->L[c] = fwd(m, m->L[c]); m->R[c] = fwd(m, m->R[c]);\n"
"  }\n"
"}\n"
"#ifdef LOCAL_CODE\n"
"#define CS __local\n"
"#else\n"
"#define CS __global\n"
"#endif\n"
"uint get(CS const uint *P, uint p, uint d, __global uint *L, __global uint *R) {\n"
"  uint n = P[p];\n"
"  for (uint i = 0; i < n && d; i++) {\n"
"    uint w = P[p + 1 + (i >> 5)];\n"
"    d = ((w >> (i & 31)) & 1) ? R[d] : L[d];\n"
"  }\n"
"  return d;\n"
"}\n"
"/* with LOCAL_CODE the code and paths are first copied to local memory */\n"
"__kernel void run(__global const uint *Cg, __global const uint *Pg,\n"
"    __global uint *L, __global uint *R, __global uint *ST, __global uint *S,\n"
"    uint N, uint nin, uint K, uint SL, uint fuel, uint jobs,\n"
"    __local uint *Cl, __local uint *Pl, uint nc, uint np) {\n"
"  uint x = get_global_id(0);\n"
"#ifdef LOCAL_CODE\n"
"  for (uint i = get_local_id(0); i < nc; i += get_local_size(0)) Cl[i] = Cg[i];\n"
"  for (uint i = get_local_id(0); i < np; i += get_local_size(0)) Pl[i] = Pg[i];\n"
"  barrier(CLK_LOCAL_MEM_FENCE);\n"
"  __local const uint *C = Cl, *P = Pl;\n"
"#else\n"
"  __global const uint *C = Cg, *P = Pg;\n"
"#endif\n"
"  if (x >= jobs) return;\n"
"  /* state: node d c v mode sp top h status */\n"
"  uint node = ST[0 * N + x], d = ST[1 * N + x], c = ST[2 * N + x];\n"
"  uint v = ST[3 * N + x], mode = ST[4 * N + x], sp = ST[5 * N + x];\n"
"  uint st = ST[8 * N + x];\n"
"  if (st != RUN) return;\n"
"  Heap m; m.L = L; m.R = R; m.base = nin + 1; m.N = N; m.K = K; m.x = x;\n"
"  m.top = ST[6 * N + x]; m.h = ST[7 * N + x];\n"
"#define PUSH(k, a, b) do { if (sp == SL) { st = DEEP; goto stop; } \\\n"
"    uint i_ = (sp * 3) * N + x; S[i_] = (k); S[i_ + N] = (a); S[i_ + 2 * N] = (b); sp++; } while (0)\n"
"#define ALLOC(out, a, b) do { uint a_ = (a), b_ = (b); \\\n"
"    if (m.top == K) { gc(&m, S, sp, &d, &a_, &b_); if (m.top + 64 > K) { st = OUT; goto stop; } } \\\n"
"    uint n_ = cell(&m, m.h, m.top++); L[n_] = a_; R[n_] = b_; (out) = n_; } while (0)\n"
"  for (; fuel > 0; fuel--) {\n"
"    if (mode == EVAL) {\n"
"      uint op = C[3 * node], p = C[3 * node + 1], q = C[3 * node + 2];\n"
"      switch (op) {\n"
"      case ZAP: v = 0; mode = RET; break;\n"
"      case GET: v = get(P, p, d, L, R); mode = RET; break;\n"
"      case ON: d = get(P, p, d, L, R); node = q; c = 0; break;\n"
"      case SEQ: PUSH(K_SEQ, q, 0); node = p; c = 0; break;\n"
"      case DUP: PUSH(K_HALF, q, d); node = p; c = 0; break;\n"
"      case PAR: { uint a = d ? L[d] : 0, b = d ? R[d] : 0;\n"
"        PUSH(K_HALF, q, b); node = p; d = a; c = 0; break; }\n"
"      case SWP: { uint a = d ? L[d] : 0, b = d ? R[d] : 0;\n"
"        PUSH(K_HALF, q, a); node = p; d = b; c = 0; break; }\n"
"      case KR: PUSH(K_KR, 0, 0); node = p; c = 0; break;\n"
"      case KL: PUSH(K_KL, 0, 0); node = p; c = 0; break;\n"
"      case SEL: c = get(P, p, d, L, R) != 0; node = q; break;\n"
"      case TST: PUSH(K_TST, q, d); node = p; c = 0; break;\n"
"      case ALT: node = c ? p : q; c = 0; break;\n"
"      case OPT: if (c) { node = p; c = 0; } else { v = d; mode = RET; } break;\n"
"      case OPN: if (c) { v = d; mode = RET; } else { node = p; c = 0; } break;\n"
"      case REP: PUSH(K_SEQ, p, 0); node = p; c = 0; break;\n"
"      case TWW: PUSH(K_TW, node, 0); node = q; c = 1; break;\n"
"      case TWU: PUSH(K_TW, node, 0); node = q; c = 0; break;\n"
"      case TWGW: PUSH(K_TG1, node, 0); node = q; c = 1; break;\n"
"      case TWGU: PUSH(K_TG1, node, 0); node = q; c = 0; break;\n"
"      }\n"
"    } else {\n"
"      if (sp == 0) { st = DONE; break; }\n"
"      sp--;\n"
"      uint i = (sp * 3) * N + x;\n"
"      uint k = S[i], a = S[i + N], b = S[i + 2 * N];\n"
"      switch (k) {\n"
"      case K_SEQ: node = a; d = v; c = 0; mode = EVAL; break;\n"
"      case K_HALF: PUSH(K_PAIR, 0, v); node = a; d = b; c = 0; mode = EVAL; break;\n"
"      case K_PAIR: ALLOC(v, b, v); break;\n"
"      case K_KR: ALLOC(v, v, 0); break;\n"
"      case K_KL: ALLOC(v, 0, v); break;\n"
"      case K_TST: node = a; d = b; c = v != 0; mode = EVAL; break;\n"
"      case K_TW: node = C[3 * a + 2]; d = v; c = get(P, C[3 * a + 1], v, L, R) != 0;\n"
"        mode = EVAL; break;\n"
"      case K_TG1: PUSH(K_TG2, a, v); node = C[3 * a + 1]; d = v; c = 0; mode = EVAL; break;\n"
"      case K_TG2: node = C[3 * a + 2]; d = b; c = v != 0; mode = EVAL; break;\n"
"      }\n"
"    }\n"
"  }\n"
"stop:\n"
"  ST[0 * N + x] = node; ST[1 * N + x] = d; ST[2 * N + x] = c; ST[3 * N + x] = v;\n"
"  ST[4 * N + x] = mode; ST[5 * N + x] = sp; ST[6 * N + x] = m.top; ST[7 * N + x] = m.h;\n"
"  ST[8 * N + x] = st;\n"
"}\n"
"/* the answers, made compact: a lane copies what its answer holds into its\n"
"   other half (as gc does), then out to OUT at its own offset */\n"
"__kernel void pack(__global uint *L, __global uint *R, __global uint *ST,\n"
"    __global uint *S, uint N, uint nin, uint K, uint jobs, __global uint *cnt) {\n"
"  uint x = get_global_id(0);\n"
"  if (x >= jobs) return;\n"
"  Heap m; m.L = L; m.R = R; m.base = nin + 1; m.N = N; m.K = K; m.x = x;\n"
"  m.top = ST[6 * N + x]; m.h = ST[7 * N + x];\n"
"  uint v = ST[3 * N + x], z0 = 0, z1 = 0;\n"
"  gc(&m, S, 0, &v, &z0, &z1);\n"
"  ST[3 * N + x] = v; ST[6 * N + x] = m.top; ST[7 * N + x] = m.h;\n"
"  cnt[x] = m.top;\n"
"}\n"
"__kernel void emit(__global uint *L, __global uint *R, __global uint *ST,\n"
"    uint N, uint nin, uint K, uint jobs, __global uint *off,\n"
"    __global uint *OL, __global uint *OR) {\n"
"  uint x = get_global_id(0);\n"
"  if (x >= jobs) return;\n"
"  uint base = nin + 1, h = ST[7 * N + x], top = ST[6 * N + x], o = off[x];\n"
"  /* a cell of this lane's half h, slot s, becomes out cell nin + 1 + o + s */\n"
"  for (uint s = 0; s < top; s++) {\n"
"    uint c = base + (h * K + s) * N + x;\n"
"    uint l = L[c], r = R[c];\n"
"    if (l >= base) l = base + o + ((l - base) / N - h * K);\n"
"    if (r >= base) r = base + o + ((r - base) / N - h * K);\n"
"    OL[o + s] = l; OR[o + s] = r;\n"
"  }\n"
"  uint v = ST[3 * N + x];\n"
"  if (v >= base) v = base + o + ((v - base) / N - h * K);\n"
"  ST[3 * N + x] = v;\n"
"}\n";

// The host
// ========

static int tg_state = 0;   // 0 not tried, 1 ready, -1 none
static cl_context tg_ctx;
static cl_command_queue tg_q;
static cl_kernel tg_krun, tg_krunl, tg_kpack, tg_kemit;
static size_t tg_local = 0;     // bytes of local memory (0: no local variant)
static size_t tg_global = 0;    // bytes of global memory
static size_t tg_maxalloc = 0;  // bytes in one buffer at most
static int tg_verbose = 0;

static int tg_init(void) {
  if (tg_state) return tg_state > 0;
  tg_state = -1;
  tg_verbose = getenv("TELOMARE_GPU_VERBOSE") != NULL;
  setenv("RUSTICL_ENABLE", "radeonsi", 0);
  void* lib = dlopen("libOpenCL.so.1", RTLD_NOW);
  if (!lib) lib = dlopen("libOpenCL.so", RTLD_NOW);
  if (!lib) lib = dlopen("/toolbox/lib/libOpenCL.so.1", RTLD_NOW);
  if (!lib) { if (tg_verbose) fprintf(stderr, "gpu: no OpenCL\n"); return 0; }
#define L1(f) if (!(*(void**)&cl.f = dlsym(lib, "cl" #f))) return 0
  L1(GetPlatformIDs); L1(GetDeviceIDs); L1(GetDeviceInfo); L1(CreateContext);
  L1(CreateCommandQueue); L1(CreateProgramWithSource); L1(BuildProgram);
  L1(GetProgramBuildInfo); L1(CreateKernel); L1(CreateBuffer); L1(ReleaseMemObject);
  L1(SetKernelArg); L1(EnqueueWriteBuffer); L1(EnqueueReadBuffer);
  L1(EnqueueNDRangeKernel); L1(Finish);
  cl_platform_id ps[8];
  cl_uint np = 0;
  if (cl.GetPlatformIDs(8, ps, &np) || np == 0) return 0;
  cl_device_id dev = 0;
  for (cl_uint i = 0; i < np && !dev; i++) {
    cl_uint nd = 0;
    if (cl.GetDeviceIDs(ps[i], CL_DEVICE_TYPE_GPU, 1, &dev, &nd) || nd == 0) dev = 0;
  }
  if (!dev) { if (tg_verbose) fprintf(stderr, "gpu: no GPU device\n"); return 0; }
  cl_int err = 0;
  tg_ctx = cl.CreateContext(NULL, 1, &dev, NULL, NULL, &err);
  if (err) return 0;
  tg_q = cl.CreateCommandQueue(tg_ctx, dev, 0, &err);
  if (err) return 0;
  cl_program prog = cl.CreateProgramWithSource(tg_ctx, 1, &tg_src, NULL, &err);
  if (err) return 0;
  if (cl.BuildProgram(prog, 1, &dev, "", NULL, NULL)) {
    if (tg_verbose) {
      static char log[16384];
      cl.GetProgramBuildInfo(prog, dev, CL_PROGRAM_BUILD_LOG, sizeof log, log, NULL);
      fprintf(stderr, "gpu: build failed:\n%s\n", log);
    }
    return 0;
  }
  tg_krun  = cl.CreateKernel(prog, "run", &err);  if (err) return 0;
  tg_kpack = cl.CreateKernel(prog, "pack", &err); if (err) return 0;
  tg_kemit = cl.CreateKernel(prog, "emit", &err); if (err) return 0;
  {
    cl_ulong lm = 0, gm = 0, ma = 0;
    cl.GetDeviceInfo(dev, CL_DEVICE_LOCAL_MEM_SIZE, sizeof lm, &lm, NULL);
    cl.GetDeviceInfo(dev, CL_DEVICE_GLOBAL_MEM_SIZE, sizeof gm, &gm, NULL);
    cl.GetDeviceInfo(dev, CL_DEVICE_MAX_MEM_ALLOC_SIZE, sizeof ma, &ma, NULL);
    tg_global = (size_t)gm; tg_maxalloc = (size_t)ma;
    cl_program pl = cl.CreateProgramWithSource(tg_ctx, 1, &tg_src, NULL, &err);
    if (!err && lm >= 8192 && !cl.BuildProgram(pl, 1, &dev, "-DLOCAL_CODE", NULL, NULL)) {
      tg_krunl = cl.CreateKernel(pl, "run", &err);
      if (!err) tg_local = (size_t)lm;
    }
  }
  if (tg_verbose) {
    char name[256] = {0};
    cl.GetDeviceInfo(dev, CL_DEVICE_NAME, sizeof name - 1, name, NULL);
    fprintf(stderr, "gpu: %s\n", name);
    fprintf(stderr, "gpu: %zu MB, %zu MB a buffer, %zu KB local\n", tg_global >> 20, tg_maxalloc >> 20, tg_local >> 10);
  }
  tg_state = 1;
  return 1;
}

// growable arrays of u32 and of u64
typedef struct { uint32_t* a; size_t n, cap; } V32;
typedef struct { uint64_t* a; size_t n, cap; } V64;
static void v32_push(V32* v, uint32_t x) {
  if (v->n == v->cap) { v->cap = v->cap ? v->cap * 2 : 1024; v->a = io_mem(realloc(v->a, v->cap * 4)); }
  v->a[v->n++] = x;
}
static void v64_push(V64* v, uint64_t x) {
  if (v->n == v->cap) { v->cap = v->cap ? v->cap * 2 : 1024; v->a = io_mem(realloc(v->a, v->cap * 8)); }
  v->a[v->n++] = x;
}

// a map from heap locations to indices (open addressing)
typedef struct { uint64_t* k; uint32_t* v; size_t cap, n; } Memo;
static void memo_init(Memo* m, size_t cap) {
  m->cap = 1; while (m->cap < cap * 2) m->cap <<= 1;
  m->k = io_mem(calloc(m->cap, 8)); m->v = io_mem(malloc(m->cap * 4)); m->n = 0;
}
static void memo_free(Memo* m) { free(m->k); free(m->v); }
static uint32_t* memo_at(Memo* m, uint64_t key, int* fresh) {
  if ((m->n + 1) * 2 > m->cap) {
    Memo b; memo_init(&b, m->cap);
    for (size_t i = 0; i < m->cap; i++) if (m->k[i]) { int f; *memo_at(&b, m->k[i], &f) = m->v[i]; }
    memo_free(m); *m = b;
  }
  size_t i = (key * 0x9E3779B97F4A7C15ull) >> 20 & (m->cap - 1);
  while (m->k[i] && m->k[i] != key) i = (i + 1) & (m->cap - 1);
  *fresh = !m->k[i];
  if (*fresh) { m->k[i] = key; m->n++; }
  return &m->v[i];
}

// a field of the node a term points to, read in place
#define FIELD(e, t, i) ((e).mem[term_peek((e).mem, (t)) + (i)])

// is t a node that more than one place holds? (a sealed term's redirect
// cell holds its count)
static inline int tg_shared(Env e, Term t) {
  return term_rfc(t) && (e.mem[term_loc(t)] & RFC_CNT) > 1;
}

// Data, read: each pair a cell (a shared pair once), 0 the atom. A work
// stack (term, stage) and a stack of the cells made.
static uint32_t tg_data(Env e, Term t, V32* L, V32* R, Memo* seen, V64* stk, V32* vals) {
  stk->n = 0; vals->n = 0;
  v64_push(stk, t); v64_push(stk, 0);
  while (stk->n) {
    Term u = stk->a[stk->n - 2];
    uint64_t stage = stk->a[stk->n - 1];
    if (term_tag(u) != TAG_CTR || term_aux(u) != CID_____________Spec_Pair) {
      stk->n -= 2; v32_push(vals, 0); continue;
    }
    int sh = tg_shared(e, u), fresh;
    if (stage == 0) {
      if (sh) {
        uint32_t* slot = memo_at(seen, term_peek(e.mem, u) + 1, &fresh);
        if (!fresh) { stk->n -= 2; v32_push(vals, *slot); continue; }
        *slot = 0;
      }
      stk->a[stk->n - 1] = 1;
      v64_push(stk, FIELD(e, u, 1)); v64_push(stk, 0);
      v64_push(stk, FIELD(e, u, 0)); v64_push(stk, 0);
      continue;
    }
    stk->n -= 2;
    uint32_t b = vals->a[--vals->n], a = vals->a[--vals->n];
    uint32_t id = (uint32_t)L->n;
    v32_push(L, a); v32_push(R, b);
    if (sh) *memo_at(seen, term_peek(e.mem, u) + 1, &fresh) = id;
    v32_push(vals, id);
  }
  return vals->a[0];
}

// Paths, read: the steps, 32 to a word; the same path once
static uint32_t tg_path(Env e, Term p, V32* P, Memo* paths) {
  uint32_t at = (uint32_t)P->n, n = 0;
  v32_push(P, 0);
  for (Term q = p; term_tag(q) == TAG_CTR; q = FIELD(e, q, 0)) {
    if ((n & 31) == 0) v32_push(P, 0);
    if (term_aux(q) == CID__________Telomare_PR) P->a[at + 1 + (n >> 5)] |= 1u << (n & 31);
    n++;
  }
  P->a[at] = n;
  uint64_t h = 1469598103934665603ull;
  for (size_t i = at; i < P->n; i++) h = (h ^ P->a[i]) * 1099511628211ull;
  h |= 1ull << 63;
  int fresh;
  uint32_t* slot = memo_at(paths, h, &fresh);
  if (fresh) { *slot = at; return at; }
  uint32_t old = *slot, len = (uint32_t)(P->n - at);
  if (memcmp(P->a + old, P->a + at, len * 4) == 0) { P->n = at; return old; }
  return at;
}
enum { OP_ZAP, OP_GET, OP_ON, OP_SEQ, OP_DUP, OP_PAR, OP_SWP, OP_KR, OP_KL, OP_SEL,
  OP_TST, OP_ALT, OP_OPT, OP_OPN, OP_REP, OP_TWW, OP_TWU, OP_TWGW, OP_TWGU };

// which op a T.Code constructor is, and which of its fields are paths
static int tg_op(u64 cid, int* path_x) {
  *path_x = 0;
  if (cid == CID__________Telomare_Zap) return OP_ZAP;
  if (cid == CID__________Telomare_Get) { *path_x = 1; return OP_GET; }
#define OP2(C, O, PX) if (cid == CID__________Telomare_##C) { *path_x = PX; return O; }
#ifdef CID__________Telomare_On
  OP2(On, OP_ON, 1)
#endif
#ifdef CID__________Telomare_Seq
  OP2(Seq, OP_SEQ, 0)
#endif
#ifdef CID__________Telomare_Dup
  OP2(Dup, OP_DUP, 0)
#endif
#ifdef CID__________Telomare_Par
  OP2(Par, OP_PAR, 0)
#endif
#ifdef CID__________Telomare_Swp
  OP2(Swp, OP_SWP, 0)
#endif
#ifdef CID__________Telomare_KR
  OP2(KR, OP_KR, 0)
#endif
#ifdef CID__________Telomare_KL
  OP2(KL, OP_KL, 0)
#endif
#ifdef CID__________Telomare_Sel
  OP2(Sel, OP_SEL, 1)
#endif
#ifdef CID__________Telomare_Tst
  OP2(Tst, OP_TST, 0)
#endif
#ifdef CID__________Telomare_Alt
  OP2(Alt, OP_ALT, 0)
#endif
#ifdef CID__________Telomare_Opt
  OP2(Opt, OP_OPT, 0)
#endif
#ifdef CID__________Telomare_Opn
  OP2(Opn, OP_OPN, 0)
#endif
#ifdef CID__________Telomare_Rep
  OP2(Rep, OP_REP, 0)
#endif
#ifdef CID__________Telomare_TwW
  OP2(TwW, OP_TWW, 1)
#endif
#ifdef CID__________Telomare_TwU
  OP2(TwU, OP_TWU, 1)
#endif
#ifdef CID__________Telomare_TwGW
  OP2(TwGW, OP_TWGW, 0)
#endif
#ifdef CID__________Telomare_TwGU
  OP2(TwGU, OP_TWGU, 0)
#endif
  return -1;
}

static int tg_nfields(int op) {
  switch (op) {
    case OP_ZAP: return 0;
    case OP_GET: case OP_KR: case OP_KL: case OP_OPT: case OP_OPN: case OP_REP: return 1;
    default: return 2;
  }
}

// Code, read: 3 words a node, and the same node (by its op and fields)
// written once, so that lanes running the same code read the same words.
// Returns the root's index, or -1 for a term that is not a T.Code.
static int64_t tg_code(Env e, Term t, V32* C, V32* P, Memo* seen, Memo* cons,
    Memo* paths, V64* stk, V32* vals) {
  stk->n = 0; vals->n = 0;
  v64_push(stk, t); v64_push(stk, 0);
  while (stk->n) {
    Term u = stk->a[stk->n - 2];
    uint64_t stage = stk->a[stk->n - 1];
    int px, op = tg_op(term_aux(u), &px), fresh;
    if (op < 0) return -1;
    int nf = term_tag(u) == TAG_CTR ? tg_nfields(op) : 0;
    int sh = nf > 0 && tg_shared(e, u);
    if (stage == 0) {
      if (sh) {
        uint32_t* slot = memo_at(seen, term_peek(e.mem, u) + 1, &fresh);
        if (!fresh) { stk->n -= 2; v32_push(vals, *slot); continue; }
        *slot = 0;
      }
      stk->a[stk->n - 1] = 1;
      for (int i = nf - 1; i >= 0; i--) {
        if (i == 0 && px) continue;  // a path: read below
        v64_push(stk, FIELD(e, u, i)); v64_push(stk, 0);
      }
      continue;
    }
    stk->n -= 2;
    uint32_t x = 0, y = 0;
    if (nf == 2 && px) { y = vals->a[--vals->n]; x = tg_path(e, FIELD(e, u, 0), P, paths); }
    else if (nf == 2) { y = vals->a[--vals->n]; x = vals->a[--vals->n]; }
    else if (nf == 1 && px) { x = tg_path(e, FIELD(e, u, 0), P, paths); }
    else if (nf == 1) { x = y = vals->a[--vals->n]; }
    if (x >= (1u << 29) || y >= (1u << 29)) return -1;
    uint64_t key = (1ull << 63) | (uint64_t)op | (uint64_t)x << 5 | (uint64_t)y << 34;
    uint32_t* slot = memo_at(cons, key, &fresh);
    if (fresh) {
      *slot = (uint32_t)(C->n / 3);
      v32_push(C, (uint32_t)op); v32_push(C, x); v32_push(C, y);
    }
    uint32_t id = *slot;
    if (sh) *memo_at(seen, term_peek(e.mem, u) + 1, &fresh) = id;
    v32_push(vals, id);
  }
  return vals->a[0];
}

// The answers, built: out cells (from `emit`) above nin, inputs below.
// Shared cells are counted first, so that each is one Bend node with the
// right count.
typedef struct { Env e; uint32_t *L, *R; uint32_t nin; uint32_t *OL, *OR; } Src;
static inline uint32_t src_l(Src* s, uint32_t i) { return i <= s->nin ? s->L[i] : s->OL[i - s->nin - 1]; }
static inline uint32_t src_r(Src* s, uint32_t i) { return i <= s->nin ? s->R[i] : s->OR[i - s->nin - 1]; }

static Term tg_build(Src* s, uint32_t root, uint32_t* refs, Term* made, V64* stk) {
  Env e = s->e;
  if (root == 0) return term_pak(CID_____________Spec_Atom, 0);
  stk->n = 0;
  v64_push(stk, root);
  while (stk->n) {
    uint32_t i = (uint32_t)stk->a[stk->n - 1];
    if (made[i] != TERM_HOLE && made[i] != (Term)1) { stk->n--; continue; }
    uint32_t l = src_l(s, i), r = src_r(s, i);
    if (made[i] == TERM_HOLE) {
      made[i] = (Term)1;
      if (r && made[r] == TERM_HOLE) v64_push(stk, r);
      if (l && made[l] == TERM_HOLE) v64_push(stk, l);
      continue;
    }
    Term tl = l ? made[l] : term_pak(CID_____________Spec_Atom, 0);
    Term tr = r ? made[r] : term_pak(CID_____________Spec_Atom, 0);
    Term t = io_node(e, CID_____________Spec_Pair, tl, tr);
    if (refs[i] > 1) t = rfc_wrap(e, t, refs[i]);
    made[i] = t;
    stk->n--;
  }
  return made[root];
}

// how many parents each cell has, among the cells the answers reach
static void tg_count(Src* s, uint32_t root, uint32_t* refs, V64* stk) {
  if (root == 0) return;
  refs[root]++;
  if (refs[root] > 1) return;
  stk->n = 0;
  v64_push(stk, root);
  while (stk->n) {
    uint32_t i = (uint32_t)stk->a[--stk->n];
    uint32_t h[2] = {src_l(s, i), src_r(s, i)};
    for (int j = 0; j < 2; j++) {
      if (!h[j]) continue;
      if (++refs[h[j]] == 1) v64_push(stk, h[j]);
    }
  }
}

// a reference to cell i: out cells are counted one by one (each is
// reached: pack kept no others), input cells by a walk when first reached
static void tg_ref(Src* s, uint32_t i, uint32_t* refs, V64* stk) {
  if (i > s->nin) refs[i]++; else tg_count(s, i, refs, stk);
}

static double tg_ms(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

#define GPU_CK(x) do { if ((x) != 0) { if (tg_verbose) fprintf(stderr, "gpu: %s failed\n", #x); goto fail; } } while (0)

Term gpu_run_run(Env e, Term* f, IoWork* w) {
  Term jobs = f[0];
  Term nil = term_pak(CID_Nil, 0);
  double ti = tg_ms();
  if (!tg_init()) { term_drop(e, jobs); return nil; }
  if (tg_verbose) fprintf(stderr, "gpu: init %.1f ms\n", tg_ms() - ti);
  double t0 = tg_ms();
  V32 C = {0}, P = {0}, L = {0}, R = {0}, J = {0}, vals = {0};
  V64 stk = {0};
  Memo cm, dm, cons, paths;
  memo_init(&cm, 1024);
  memo_init(&dm, 1024);
  memo_init(&cons, 1024);
  memo_init(&paths, 64);
  v32_push(&L, 0); v32_push(&R, 0);  // cell 0: the atom
  // the jobs: Job{code, datum, cond}, a List of them
  size_t nj = 0;
  int64_t root = 0;
  for (Term js = jobs; term_tag(js) == TAG_CTR && term_aux(js) == CID_Con; js = FIELD(e, js, 1)) {
    Term job = FIELD(e, js, 0);
    root = tg_code(e, FIELD(e, job, 0), &C, &P, &cm, &cons, &paths, &stk, &vals);
    if (root < 0) break;
    uint32_t d = tg_data(e, FIELD(e, job, 1), &L, &R, &dm, &stk, &vals);
    Term k = FIELD(e, job, 2);
    v32_push(&J, (uint32_t)root); v32_push(&J, d);
    v32_push(&J, term_aux(k) == CID_True ? 1 : 0);
    nj++;
  }
  memo_free(&cm); memo_free(&dm); memo_free(&cons); memo_free(&paths);
  free(vals.a);
  if (root < 0) goto bail;
  double tw = tg_ms();
  if (P.n == 0) v32_push(&P, 0);
  {
    uint32_t nin = (uint32_t)(L.n - 1);
    uint32_t N = 64; while (N < nj) N <<= 1;
    // room: K cells a half for each lane: each of L and R holds at most a
    // quarter of the card's memory (and what one buffer may hold), and a
    // lane gets between 1024 and 1<<22 cells a half
    size_t cap = (tg_global ? tg_global : ((size_t)1 << 30)) / 4 / 4;
    if (tg_maxalloc && cap > tg_maxalloc / 4) cap = tg_maxalloc / 4;
    if (cap > ((size_t)1 << 28)) cap = (size_t)1 << 28;
    cap = cap / 2;
    uint32_t K = (uint32_t)(cap / N);
    if (K > (1u << 22)) K = 1u << 22;
    if (K < 1024) goto bail;
    if (getenv("TELOMARE_GPU_ROOM")) {  // for tests: less room, more collections
      uint32_t r = (uint32_t)atoi(getenv("TELOMARE_GPU_ROOM"));
      if (r >= 64 && r < K) K = r;
    }
    uint32_t SL = 256;  // stack frames a lane
    size_t ncell = (size_t)nin + 1 + (size_t)2 * K * N;
    if (ncell >= 0x7FFFFFFFu) goto bail;
    cl_int err = 0;
    cl_mem bC = cl.CreateBuffer(tg_ctx, CL_MEM_READ_ONLY, C.n * 4, NULL, &err); GPU_CK(err);
    cl_mem bP = cl.CreateBuffer(tg_ctx, CL_MEM_READ_ONLY, P.n * 4, NULL, &err); GPU_CK(err);
    cl_mem bL = cl.CreateBuffer(tg_ctx, CL_MEM_READ_WRITE, ncell * 4, NULL, &err); GPU_CK(err);
    cl_mem bR = cl.CreateBuffer(tg_ctx, CL_MEM_READ_WRITE, ncell * 4, NULL, &err); GPU_CK(err);
    cl_mem bST = cl.CreateBuffer(tg_ctx, CL_MEM_READ_WRITE, (size_t)9 * N * 4, NULL, &err); GPU_CK(err);
    cl_mem bS = cl.CreateBuffer(tg_ctx, CL_MEM_READ_WRITE, (size_t)3 * SL * N * 4, NULL, &err); GPU_CK(err);
    cl_mem bcnt = cl.CreateBuffer(tg_ctx, CL_MEM_READ_WRITE, (size_t)N * 4, NULL, &err); GPU_CK(err);
    GPU_CK(cl.EnqueueWriteBuffer(tg_q, bC, 0, 0, C.n * 4, C.a, 0, NULL, NULL));
    GPU_CK(cl.EnqueueWriteBuffer(tg_q, bP, 0, 0, P.n * 4, P.a, 0, NULL, NULL));
    GPU_CK(cl.EnqueueWriteBuffer(tg_q, bL, 0, 0, L.n * 4, L.a, 0, NULL, NULL));
    GPU_CK(cl.EnqueueWriteBuffer(tg_q, bR, 0, 0, R.n * 4, R.a, 0, NULL, NULL));
    uint32_t* st = io_mem(calloc((size_t)9 * N, 4));
    for (size_t x = 0; x < N; x++) {
      if (x < nj) {
        st[0 * N + x] = J.a[3 * x];      // node
        st[1 * N + x] = J.a[3 * x + 1];  // d
        st[2 * N + x] = J.a[3 * x + 2];  // c
        st[8 * N + x] = 0;               // RUN
      } else {
        st[8 * N + x] = 1;               // DONE
      }
    }
    GPU_CK(cl.EnqueueWriteBuffer(tg_q, bST, 1, 0, (size_t)9 * N * 4, st, 0, NULL, NULL));
    double t1 = tg_ms();
    if (tg_verbose) fprintf(stderr, "gpu: walk %.1f ms, upload %.1f ms\n", tw - t0, t1 - tw);
    uint32_t fuel = 1u << 16, ujobs = (uint32_t)nj;
    uint32_t ncode = (uint32_t)C.n, npath = (uint32_t)P.n;
    int loc = tg_krunl && ((size_t)ncode + npath) * 4 + 64 <= tg_local / 2;
    cl_kernel k = loc ? tg_krunl : tg_krun;
    GPU_CK(cl.SetKernelArg(k, 12, loc ? (size_t)ncode * 4 : 4, NULL));
    GPU_CK(cl.SetKernelArg(k, 13, loc ? (size_t)npath * 4 : 4, NULL));
    GPU_CK(cl.SetKernelArg(k, 14, 4, &ncode));
    GPU_CK(cl.SetKernelArg(k, 15, 4, &npath));
    if (tg_verbose) fprintf(stderr, "gpu: %u jobs, %u lanes, %u cells a half, code %u+%u words%s\n", ujobs, N, K, ncode, npath, loc ? " (local)" : "");
    GPU_CK(cl.SetKernelArg(k, 0, sizeof bC, &bC));
    GPU_CK(cl.SetKernelArg(k, 1, sizeof bP, &bP));
    GPU_CK(cl.SetKernelArg(k, 2, sizeof bL, &bL));
    GPU_CK(cl.SetKernelArg(k, 3, sizeof bR, &bR));
    GPU_CK(cl.SetKernelArg(k, 4, sizeof bST, &bST));
    GPU_CK(cl.SetKernelArg(k, 5, sizeof bS, &bS));
    GPU_CK(cl.SetKernelArg(k, 6, 4, &N));
    GPU_CK(cl.SetKernelArg(k, 7, 4, &nin));
    GPU_CK(cl.SetKernelArg(k, 8, 4, &K));
    GPU_CK(cl.SetKernelArg(k, 9, 4, &SL));
    GPU_CK(cl.SetKernelArg(k, 11, 4, &ujobs));
    size_t g = N, lw = 64;
    int launches = 0;
    for (;;) {
      GPU_CK(cl.SetKernelArg(k, 10, 4, &fuel));
      GPU_CK(cl.EnqueueNDRangeKernel(tg_q, k, 1, NULL, &g, &lw, 0, NULL, NULL));
      launches++;
      GPU_CK(cl.EnqueueReadBuffer(tg_q, bST, 1, (size_t)8 * N * 4, (size_t)N * 4, st + 8 * N, 0, NULL, NULL));
      int run = 0, bad = 0;
      for (size_t x = 0; x < nj; x++) { run |= st[8 * N + x] == 0; bad |= st[8 * N + x] > 1; }
      if (bad) { if (tg_verbose) fprintf(stderr, "gpu: a lane out of room\n"); goto fail; }
      if (!run) break;
      if (fuel < (1u << 22)) fuel <<= 1;
    }
    double t2 = tg_ms();
    // compact the answers, then copy them out in one block
    k = tg_kpack;
    GPU_CK(cl.SetKernelArg(k, 0, sizeof bL, &bL));
    GPU_CK(cl.SetKernelArg(k, 1, sizeof bR, &bR));
    GPU_CK(cl.SetKernelArg(k, 2, sizeof bST, &bST));
    GPU_CK(cl.SetKernelArg(k, 3, sizeof bS, &bS));
    GPU_CK(cl.SetKernelArg(k, 4, 4, &N));
    GPU_CK(cl.SetKernelArg(k, 5, 4, &nin));
    GPU_CK(cl.SetKernelArg(k, 6, 4, &K));
    GPU_CK(cl.SetKernelArg(k, 7, 4, &ujobs));
    GPU_CK(cl.SetKernelArg(k, 8, sizeof bcnt, &bcnt));
    GPU_CK(cl.EnqueueNDRangeKernel(tg_q, k, 1, NULL, &g, &lw, 0, NULL, NULL));
    uint32_t* cnt = io_mem(malloc((size_t)N * 4));
    GPU_CK(cl.EnqueueReadBuffer(tg_q, bcnt, 1, 0, (size_t)N * 4, cnt, 0, NULL, NULL));
    uint64_t tot = 0;
    for (size_t x = 0; x < nj; x++) { uint32_t c = cnt[x]; cnt[x] = (uint32_t)tot; tot += c; }
    if (tot + nin + 1 >= 0x7FFFFFFFu) { free(cnt); goto fail; }
    size_t tot1 = tot ? tot : 1;
    cl_mem boff = cl.CreateBuffer(tg_ctx, CL_MEM_READ_WRITE, (size_t)N * 4, NULL, &err); GPU_CK(err);
    cl_mem bOL = cl.CreateBuffer(tg_ctx, CL_MEM_READ_WRITE, tot1 * 4, NULL, &err); GPU_CK(err);
    cl_mem bOR = cl.CreateBuffer(tg_ctx, CL_MEM_READ_WRITE, tot1 * 4, NULL, &err); GPU_CK(err);
    GPU_CK(cl.EnqueueWriteBuffer(tg_q, boff, 1, 0, (size_t)N * 4, cnt, 0, NULL, NULL));
    free(cnt);
    k = tg_kemit;
    GPU_CK(cl.SetKernelArg(k, 0, sizeof bL, &bL));
    GPU_CK(cl.SetKernelArg(k, 1, sizeof bR, &bR));
    GPU_CK(cl.SetKernelArg(k, 2, sizeof bST, &bST));
    GPU_CK(cl.SetKernelArg(k, 3, 4, &N));
    GPU_CK(cl.SetKernelArg(k, 4, 4, &nin));
    GPU_CK(cl.SetKernelArg(k, 5, 4, &K));
    GPU_CK(cl.SetKernelArg(k, 6, 4, &ujobs));
    GPU_CK(cl.SetKernelArg(k, 7, sizeof boff, &boff));
    GPU_CK(cl.SetKernelArg(k, 8, sizeof bOL, &bOL));
    GPU_CK(cl.SetKernelArg(k, 9, sizeof bOR, &bOR));
    GPU_CK(cl.EnqueueNDRangeKernel(tg_q, k, 1, NULL, &g, &lw, 0, NULL, NULL));
    uint32_t* OL = io_mem(malloc(tot1 * 4));
    uint32_t* OR = io_mem(malloc(tot1 * 4));
    GPU_CK(cl.EnqueueReadBuffer(tg_q, bOL, 0, 0, tot1 * 4, OL, 0, NULL, NULL));
    GPU_CK(cl.EnqueueReadBuffer(tg_q, bOR, 0, 0, tot1 * 4, OR, 0, NULL, NULL));
    GPU_CK(cl.EnqueueReadBuffer(tg_q, bST, 1, (size_t)3 * N * 4, (size_t)N * 4, st + 3 * N, 0, NULL, NULL));
    cl.ReleaseMemObject(bC); cl.ReleaseMemObject(bP); cl.ReleaseMemObject(bL);
    cl.ReleaseMemObject(bR); cl.ReleaseMemObject(bST); cl.ReleaseMemObject(bS);
    cl.ReleaseMemObject(bcnt); cl.ReleaseMemObject(boff); cl.ReleaseMemObject(bOL);
    cl.ReleaseMemObject(bOR);
    double t3 = tg_ms();
    // build the answers, last first, into a List
    Src s = {e, L.a, R.a, nin, OL, OR};
    size_t nc = (size_t)nin + 1 + tot;
    uint32_t* refs = io_mem(calloc(nc, 4));
    Term* made = io_mem(malloc(nc * 8));
    for (size_t i = 0; i < nc; i++) made[i] = TERM_HOLE;
    double tb0 = tg_ms();
    for (size_t k = 0; k < tot; k++) {
      if (OL[k]) tg_ref(&s, OL[k], refs, &stk);
      if (OR[k]) tg_ref(&s, OR[k], refs, &stk);
    }
    for (size_t x = 0; x < nj; x++) if (st[3 * N + x]) tg_ref(&s, st[3 * N + x], refs, &stk);
    double tb1 = tg_ms();
    // out cells last first: pack copied a lane's cells breadth first, so a
    // cell's children are after it, but for a shared child reached first
    // from elsewhere (then it is built by a walk)
    for (size_t k = tot; k-- > 0;) {
      uint32_t i = nin + 1 + (uint32_t)k, l = OL[k], r = OR[k];
      if (made[i] != TERM_HOLE) continue;
      if ((l && made[l] == TERM_HOLE) || (r && made[r] == TERM_HOLE)) {
        tg_build(&s, i, refs, made, &stk);
        continue;
      }
      Term t = io_node(e, CID_____________Spec_Pair, l ? made[l] : term_pak(CID_____________Spec_Atom, 0),
        r ? made[r] : term_pak(CID_____________Spec_Atom, 0));
      if (refs[i] > 1) t = rfc_wrap(e, t, refs[i]);
      made[i] = t;
    }
    Term out = nil;
    Term* ans = io_mem(malloc(nj * 8));
    for (size_t x = 0; x < nj; x++) ans[x] = tg_build(&s, st[3 * N + x], refs, made, &stk);
    for (size_t x = nj; x-- > 0;) out = io_node(e, CID_Con, ans[x], out);
    if (tg_verbose) fprintf(stderr, "gpu: build: alloc %.1f, count %.1f, nodes %.1f ms\n", tb0 - t3, tb1 - tb0, tg_ms() - tb1);
    free(ans); free(refs); free(made); free(OL); free(OR); free(st);
    free(C.a); free(P.a); free(L.a); free(R.a); free(J.a); free(stk.a);
    term_drop(e, jobs);
    if (tg_verbose)
      fprintf(stderr, "gpu: %zu jobs, %u input cells, %llu answer cells; read %.1f ms, run %.1f ms (%d launches), out %.1f ms, build %.1f ms\n",
        nj, nin, (unsigned long long)tot, t1 - t0, t2 - t1, launches, t3 - t2, tg_ms() - t3);
    return out;
  fail:
    free(st);
  }
bail:
  free(C.a); free(P.a); free(L.a); free(R.a); free(J.a); free(stk.a);
  term_drop(e, jobs);
  return nil;
}

static void __attribute__((constructor)) gpu_run_use(void) {
  io_eff(CID(Gpu.run), gpu_run_run);
}
