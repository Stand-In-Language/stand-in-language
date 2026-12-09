
// Imports
// =======

// The Objective-C headers take #include, not #import: a build
// (-o) reads an #import as the framework of an effect.

#pragma clang fp contract(off)

#ifdef __CUDACC_RTC__
#define BEND_RTC 1
#endif

#ifdef __METAL_VERSION__
#include <metal_stdlib>
using namespace metal;
#elif !BEND_RTC
#ifdef __APPLE__
#define _DARWIN_UNLIMITED_SELECT
#else
#define _GNU_SOURCE
#endif
#include <stdint.h>
#include <stdbool.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <unistd.h>
#include <signal.h>
#include <sys/mman.h>
#include <time.h>
#include <poll.h>
#include <sys/select.h>
#include <fcntl.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif
#ifdef __OBJC__
#include <Metal/Metal.h>
#include <Foundation/Foundation.h>
#elif BEND_CUDA
#include <cuda.h>
#include <nvrtc.h>
#include <sys/stat.h>
#endif
#endif

// Dialect
// =======

// Metal needs coherent(device) (MSL 3.2), or M1-class parts lose stores
// across threadgroups; CUDA lanes hand off through a32 and FENCE. The
// preserve_* attributes need clang 19+ and an optimized build. A segment is
// a case of the device's switch, or a host preserve_none function entered
// by musttail.

#ifdef __METAL_VERSION__
#if __METAL_VERSION__ >= 320
#define DEV     coherent(device) device
#else
#define DEV     device
#endif
#define THR     thread
#define TG      threadgroup
#define INLINE  inline
#define OUTLINE static
#define CONSTV  constant
#define DEVICE  1
#define CLZ(x)  clz(x)
#define FENCE() atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst)
#define BAR()   threadgroup_barrier(mem_flags::mem_threadgroup)
#define BARD()  threadgroup_barrier(mem_flags::mem_device \
  | mem_flags::mem_threadgroup)
#else
#define DEV
#define THR
#define TG
#define INLINE  static inline
#define CONSTV  static const
#ifdef BEND_RTC
#define OUTLINE FAR
#define DEVICE  1
#define CLZ(x)  (u32)__clz((int)(x))
#define FENCE() __threadfence()
#define BAR()   __syncthreads()
#define BARD()  { __threadfence(); __syncthreads(); }
#else
#if __has_attribute(preserve_none) && __has_attribute(preserve_most) \
  && __OPTIMIZE__
#define PRESERVE(A) __attribute__((A))
#else
#define PRESERVE(A)
#endif
#define OUTLINE FAR __attribute__((cold)) PRESERVE(preserve_most)
#define DEVICE  0
#define CLZ(x)  (u32)__builtin_clz(x)
#define FENCE() ((void)0)
#endif
#endif
#define FAR static __attribute__((noinline))

// The device inlines a spin once per caller, so a long one is a call there.
// The host lets clang decide.
#if DEVICE
#define DFAR       FAR
#define LOCK(l)
#define UNLOCK(l)
#define WL_CASE(F) case F: {
#define WL_OPEN    {
#define WL_JMP(F)  { fid = (F); break; }
#define WL_DYN     WL_JMP
#else
#define DFAR       INLINE
#define LOCK(l)    while (__atomic_exchange_n(&(l), 1, __ATOMIC_ACQUIRE)) {}
#define UNLOCK(l)  __atomic_store_n(&(l), 0, __ATOMIC_RELEASE)
#define WL_FN      FAR PRESERVE(preserve_none) Term
#define WL_CASE(F) WL_FN WL_##F(WL_SIG) {
#define WL_OPEN    { WL_BANK u32 rn;
#define WL_JMP(F)  __attribute__((musttail)) return WL_##F(WL_ALL)
#define WL_DYN(F)  __attribute__((musttail)) return wl_tab[F](WL_ALL)
#endif
#define WL_SPIN     for (;;) { if (err_spun(e.mem, &wpoll)) { return 0; }
#define WL_SPUN     } break;
#define WL_AGAIN(F) continue

#define LANE_STEP (DEVICE ? (long)CUBE : 1)
#define STK(I)    sp[(long)(I) * LANE_STEP]

#define WL_RETN(N)  { rn = (N); sp -= LANE_STEP; WL_DYN((u32)STK(0)); }
#define WL_CONT     STK(-3)
#define WL_IDX      STK(-2)
#define WL_POPN(N)  sp -= (N) * LANE_STEP
#define WL_PUSHN(N) sp += (N) * LANE_STEP
#define WL_FRAME(T) \
  u64 wtl = task_tail(T); \
  STK(0) = e.mem[wtl]; \
  STK(1) = (e.mem[wtl + 1] >> 32) & 0xFFFF; \
  STK(2) = FID_EXIT; \
  WL_PUSHN(3);
#define WL_ARGS(A, N) \
  for (u32 wi = 0; wi < (N); wi += 1) { \
    STK(wi) = e.mem[(A) + wi]; \
  } \
  WL_PUSHN(N);
#define WL_ROOM(N) \
  if (DEVICE && sp + (N) * CUBE >= e.mem + STAT_OFF + CUBE) { \
    err_post(e.mem, ERR_DEEP); \
    return 0; \
  }

// Types
// =====

#ifdef __METAL_VERSION__
typedef ulong u64;
typedef uint  u32;
typedef uchar u8;
#elif BEND_RTC
typedef unsigned long long u64;
typedef unsigned int       u32;
typedef unsigned char      u8;
#else
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t  u8;
#endif
typedef unsigned short u16;
typedef float f32;

typedef u64 Term;

typedef struct {
  DEV u64* mem;
  DEV u64* alc;
} Env;

typedef struct {
  u64 off;
  u32 rd;
  u32 wr;
  u32 top;
} Bank;

#if DEVICE
typedef u32 u32a;
#else
typedef u32 __attribute__((may_alias)) u32a;
#endif

// Constants
// =========

#define TAG_PAK 1ull
#define TAG_CTR 2ull
#define TAG_CLO 3ull
#define TAG_BUF 4ull
#define TAG_TSK 5ull
#define TAG_ARR 6ull

#define TERM_HOLE (~0ull)
#define LOC_MASK  ((1ull << 40) - 1)
#define RFC_BIT   (1ull << 63)
#define RFC_CNT   ((1u << 24) - 1)
#define NAT_IMM   ((1ull << 48) - 1)

enum { ERR_RING = 1, ERR_TAGS, ERR_HEAP, ERR_FIDS, ERR_NATS, ERR_RFCS,
  ERR_DEEP, ERR_ARRS, ERR_CNTS };

#define LINE      16
#define PAGE_BITS 7
#define PAGE_LEN  (1ull << PAGE_BITS)
#define CUBE_T    128
#define CUBE      ((u64)CUBE_T * CUBE_T)
#define CUBE_G    (1u << CUBE_LOG)
#define LANES     ((u64)CUBE_T << CUBE_LOG)
#define RING_LEN  (1ull << (17 - CUBE_LOG))
#define STAK_LEN  (1ull << 11)
#define NCLS      8
#define NCLS_ALL  32
#define IO_HELP   64

#define TG_HOLD   2304
#define CHUNK     256
#define CAP_WORDS 32768
#define QUANTUM   (DEVICE ? PAGE_LEN \
  : KEEP_WORDS < 32 * PAGE_LEN ? KEEP_WORDS : 32 * PAGE_LEN)
#if DEVICE
#define KEEP_WORDS CHUNK
#endif
#define RING_WORDS ((1ull << 10) + 2)

#define H_BUMP       0
#define H_CAP        1
#define H_CURSOR     LINE
#define H_FRONT      (H_CURSOR + 1)
#define H_GROUPS     (H_CURSOR + 2)
#define H_ROOT_DONE  (2 * LINE)
#define H_ERROR_CODE (3 * LINE)
#define H_ROOT_WORD  (4 * LINE)
#define H_BANK       (H_ROOT_WORD + WL_RESW)

#define PAGE_UP(n) (((n) + PAGE_LEN - 1) & ~(PAGE_LEN - 1))
#define ALC_OFF  PAGE_UP(H_BANK + 3 * NCLS_ALL)
#define RING_OFF (ALC_OFF + CUBE * 2 * NCLS_ALL)
#define STAK_OFF (RING_OFF + CUBE * RING_WORDS)
#define STAT_OFF (STAK_OFF + CUBE * STAK_LEN)
#define HEAP_OFF (STAT_OFF + PAGE_UP(STAT_LEN))

// Globals
// =======

// The bag is 2^CUBE_LOG groups of CUBE_T lanes (a -D constant on the
// device). The device program compiles from the binary's own text.

#if !DEVICE

static u64*    CORPUS;
static u64    ALC[CUBE_T + 1][3 * NCLS_ALL] __attribute__((aligned(128)));
static u32    KEEP_WORDS;
static u32    CUBE_LOG = 7;
static u32    bank_lock;

static u32             pool_size;
static u32             pool_row;
static u32             pool_done;
static pthread_mutex_t pool_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t  pool_wake = PTHREAD_COND_INITIALIZER;
static pthread_cond_t  pool_join = PTHREAD_COND_INITIALIZER;

#if BEND_METAL || BEND_CUDA
#pragma clang diagnostic ignored "-Wc23-extensions"
static const char BEND_SRC[] = {
#embed __FILE__
, 0 };
#endif

#ifdef __OBJC__
static id<MTLDevice>               gpu_dev;
static id<MTLCommandQueue>         gpu_que;
static id<MTLComputePipelineState> gpu_pso;
static id<MTLBuffer>               gpu_buf;
static id<MTLComputeCommandEncoder> gpu_enc;
#elif BEND_CUDA
static CUdevice   gpu_dev;
static CUmodule   gpu_lib;
static CUfunction gpu_pso;
#endif
static bool io_gpu;
static DEV Term*  io_stk;

static const char* CLI_HELP =
  "usage: %s [+RTS options -RTS] [arguments]\n"
  "  --threads N       worker threads, 1 to 128 (default: the CPU count)\n"
  "  --gpu on|off|4GB  run ! calls on the GPU, over this much of its memory\n"
  "                    (default: on if present, over 2GB on Metal)\n"
  "  --gpu-build       write the GPU program and exit\n"
  "  --help            show this text\n";

#endif

// Tables
// ======

typedef struct { u8 ar, resw, bangs, nofk; } Fid;
typedef struct { u8 ar, hot; u16 spine; } Cid;

#define CID_Tuple 0
#define CID_SNil 1
#define CID_SCon 2
#define CID_WCon 3
#define CID_Emit 4
#define CID_Halt 5
#define CID_Exit 6
#define CID_Fail 7
#define CID_Done 8
#define CID_Ready 9
#define CID_Wait 10
#define CID_None 11
#define CID_Some 12
#define CID_False 13
#define CID_True 14
#define CID_Unit 15
#define CID_Nil 16
#define CID_Con 17
#define CID_Chr 18
#define CID_Job 19
#define CID____Spec_Same 20
#define CID____Spec_Drop 21
#define CID____Spec_Both 22
#define CID____Spec_Left 23
#define CID____Spec_Right 24
#define CID____Spec_Then 25
#define CID____Spec_If 26
#define CID____Spec_Twice 27
#define CID____Spec_Atom 28
#define CID____Spec_Pair 29
#define CID_WNil 30
#define CID_Telomare_Same 31
#define CID_Telomare_Drop 32
#define CID_Telomare_Both 33
#define CID_Telomare_Left 34
#define CID_Telomare_Right 35
#define CID_Telomare_Then 36
#define CID_Telomare_If 37
#define CID_Telomare_Br 38
#define CID_Telomare_Twice 39
#define CID_Telomare_Zap 40
#define CID_Telomare_Get 41
#define CID_Telomare_On 42
#define CID_Telomare_Seq 43
#define CID_Telomare_Dup 44
#define CID_Telomare_Par 45
#define CID_Telomare_Swp 46
#define CID_Telomare_KR 47
#define CID_Telomare_KL 48
#define CID_Telomare_Sel 49
#define CID_Telomare_Tst 50
#define CID_Telomare_Alt 51
#define CID_Telomare_Opt 52
#define CID_Telomare_Opn 53
#define CID_Telomare_Rep 54
#define CID_Telomare_TwW 55
#define CID_Telomare_TwU 56
#define CID_Telomare_TwGW 57
#define CID_Telomare_TwGU 58
#define CID_Telomare_HGet 59
#define CID_Telomare_HNil 60
#define CID_Telomare_HOn 61
#define CID_Telomare_HOptT 62
#define CID_Telomare_HOptF 63
#define CID_Telomare_HWhen 64
#define CID_Telomare_HUnls 65
#define CID_Telomare_HWhenG 66
#define CID_Telomare_HUnlsG 67
#define CID_Telomare_HAny 68
#define CID_Telomare_PRun 69
#define CID_Telomare_PWalk1 70
#define CID_Telomare_PWalk2 71
#define CID_Telomare_PFork 72
#define CID_Telomare_PEnd 73
#define CID_Telomare_PL 74
#define CID_Telomare_PR 75
#define CID_Telomare_WP 76
#define CID_LT 77
#define CID_EQ 78
#define CID_GT 79
#define CID_Telomare_Lin 80
#define CID_Telomare_W 81
#define CID_Telomare_MN 82
#define CID_Telomare_SL 83
#define CID_Telomare_SR 84
#define CID_Telomare_SN 85
#define CID_Telomare_SX 86
#define CID_Gpu_JLeaf 87
#define CID_Gpu_JPair 88
#define CID_Gpu_JLit 89
#define CID_Gpu_Job 90
#define CID_Gpu_W 91
#define CID_Gpu_B 92
#define CID_IO_args 93
#define CID_IO_print 94
#define CID_IO_now 95
#define CID_IO_print_err 96
#define CID_Gpu_Gpu_run 97
#define FID_Gpu_forms 0
#define FID_Gpu_forms_k5 1
#define FID_Gpu_forms_k6 2
#define FID_Telomare_mscale 3
#define FID_Telomare_mscale_k11 4
#define FID_Telomare_mscale_k12 5
#define FID_Telomare_mmax 6
#define FID_Telomare_mmax_k14 7
#define FID_Telomare_mmax_k15 8
#define FID_Telomare_mmax_k16 9
#define FID_Telomare_mmax_k17 10
#define FID_Telomare_mmax_k18 11
#define FID_Telomare_mmax_k19 12
#define FID_Telomare_madd 13
#define FID_Telomare_madd_k21 14
#define FID_Telomare_madd_k22 15
#define FID_Telomare_madd_k23 16
#define FID_Telomare_madd_k24 17
#define FID_Telomare_madd_k25 18
#define FID_Telomare_madd_k26 19
#define FID_Gpu_answer 20
#define FID_Gpu_answer_k28 21
#define FID_Gpu_answer_k29 22
#define FID_Gpu_flat 23
#define FID_Gpu_flat_k31 24
#define FID_Telomare_cat 25
#define FID_Telomare_cat_k41 26
#define FID_Telomare_cat_k42 27
#define FID_Telomare_lseq 28
#define FID_Telomare_lseq_k46 29
#define FID_Telomare_lseq_k47 30
#define FID_Telomare_lseq_k48 31
#define FID_Gpu_width 32
#define FID_Gpu_width_k58 33
#define FID_Gpu_collect 34
#define FID_Gpu_collect_k69 35
#define FID_Gpu_collect_k70 36
#define FID_Gpu_collect_k71 37
#define FID_Gpu_collect_k72 38
#define FID_Gpu_collect_k73 39
#define FID_Gpu_collect_k74 40
#define FID_Gpu_collect_k75 41
#define FID_Gpu_collect_k76 42
#define FID_Gpu_collect_k77 43
#define FID_Gpu_collect_k78 44
#define FID_Gpu_collect_k79 45
#define FID_Gpu_collect_k80 46
#define FID_Gpu_collect_k81 47
#define FID_Gpu_collect_k82 48
#define FID_Gpu_collect_k83 49
#define FID_Gpu_collect_k84 50
#define FID_Gpu_collect_k85 51
#define FID_Gpu_collect_k86 52
#define FID_Gpu_collect_k87 53
#define FID_Gpu_collect_k88 54
#define FID_Gpu_collect_k89 55
#define FID_Gpu_collect_k90 56
#define FID_Telomare_maxw 57
#define FID_Telomare_maxw_k113 58
#define FID_Telomare_maxw_k114 59
#define FID_Telomare_lin 60
#define FID_Telomare_lin_k116 61
#define FID_Telomare_lin_k117 62
#define FID_Telomare_lin_k118 63
#define FID_Telomare_lin_k119 64
#define FID_Telomare_lin_k120 65
#define FID_Telomare_lin_k121 66
#define FID_Telomare_lin_k122 67
#define FID_Telomare_lin_k123 68
#define FID_Telomare_lin_k124 69
#define FID_Telomare_pgo 70
#define FID_Telomare_pgo_k133 71
#define FID_Telomare_pgo_k134 72
#define FID_Gpu_fork 73
#define FID_Gpu_fork_k136 74
#define FID_Gpu_fork_k137 75
#define FID_Gpu_fork_k138 76
#define FID_Gpu_fork_c139 77
#define FID_Gpu_fork_k140 78
#define FID_Gpu_fork_c141 79
#define FID_Gpu_fork_c142 80
#define FID_Gpu_fork_k143 81
#define FID_Gpu_fork_c144 82
#define FID_Telomare_exec 83
#define FID_Telomare_exec_k148 84
#define FID_Telomare_exec_k149 85
#define FID_Telomare_exec_k150 86
#define FID_Telomare_exec_k151 87
#define FID_Telomare_exec_k152 88
#define FID_Telomare_exec_k153 89
#define FID_Telomare_exec_k154 90
#define FID_Telomare_exec_k155 91
#define FID_Telomare_exec_k156 92
#define FID_Telomare_exec_k157 93
#define FID_Telomare_exec_k158 94
#define FID_Telomare_exec_k159 95
#define FID_Telomare_exec_k160 96
#define FID_Telomare_exec_k161 97
#define FID_Telomare_exec_k162 98
#define FID_Telomare_exec_k163 99
#define FID_Telomare_exec_k164 100
#define FID_Telomare_exec_k165 101
#define FID_Telomare_exec_k166 102
#define FID_Telomare_exec_k167 103
#define FID_Telomare_exec_k168 104
#define FID_Telomare_pexec 105
#define FID_Telomare_pexec_k172 106
#define FID_Telomare_pexec_k173 107
#define FID_Telomare_pexec_k174 108
#define FID_Telomare_pexec_k175 109
#define FID_Telomare_pexec_k176 110
#define FID_Telomare_pexec_k177 111
#define FID_Telomare_pexec_j176 112
#define FID_Telomare_pexec_k179 113
#define FID_Telomare_pexec_k180 114
#define FID_Telomare_pexec_k181 115
#define FID_Telomare_pexec_k182 116
#define FID_Telomare_pexec_k183 117
#define FID_Telomare_pexec_k184 118
#define FID_Telomare_pexec_k185 119
#define FID_Telomare_pexec_k186 120
#define FID_Telomare_pexec_j185 121
#define FID_Telomare_pexec_k188 122
#define FID_Telomare_pexec_k189 123
#define FID_Telomare_pexec_j188 124
#define FID_Telomare_pexec_k191 125
#define FID_Telomare_pexec_k192 126
#define FID_Telomare_pexec_k193 127
#define FID_Telomare_pexec_k194 128
#define FID_Telomare_pexec_k195 129
#define FID_Telomare_pexec_k196 130
#define FID_Telomare_pexec_k197 131
#define FID_Telomare_pexec_k198 132
#define FID_Telomare_pexec_k199 133
#define FID_Telomare_pexec_k200 134
#define FID_Telomare_pexec_j199 135
#define FID_Telomare_pexec_k202 136
#define FID_Telomare_pexec_k203 137
#define FID_Telomare_pexec_j202 138
#define FID_Telomare_pexec_k205 139
#define FID_Telomare_pexec_k206 140
#define FID_Telomare_pexec_k207 141
#define FID_Telomare_pexec_k208 142
#define FID_Telomare_pexec_k209 143
#define FID_Telomare_pexec_k210 144
#define FID_Telomare_pexec_k211 145
#define FID_Telomare_pexec_k212 146
#define FID_Telomare_pexec_k213 147
#define FID_Telomare_pexec_k214 148
#define FID_Telomare_pexec_k215 149
#define FID_Telomare_pexec_k216 150
#define FID_Telomare_pexec_k217 151
#define FID_Telomare_pexec_k218 152
#define FID_Telomare_pexec_k219 153
#define FID_Telomare_pexec_k220 154
#define FID_Telomare_pexec_k221 155
#define FID_Telomare_pexec_k222 156
#define FID_IO_pure 157
#define FID_Telomare_weigh 158
#define FID_Telomare_weigh_k227 159
#define FID_Telomare_weigh_k228 160
#define FID_Telomare_weigh_k229 161
#define FID_Telomare_weigh_k230 162
#define FID_Telomare_weigh_k231 163
#define FID_Telomare_weigh_k232 164
#define FID_Telomare_weigh_k233 165
#define FID_Telomare_weigh_k234 166
#define FID_Telomare_weigh_k235 167
#define FID_Telomare_weigh_k236 168
#define FID_Telomare_weigh_k237 169
#define FID_Telomare_weigh_k238 170
#define FID_Telomare_weigh_k239 171
#define FID_Telomare_weigh_k240 172
#define FID_Telomare_weigh_k241 173
#define FID_Telomare_weigh_k242 174
#define FID_Telomare_weigh_k243 175
#define FID_Telomare_weigh_k244 176
#define FID_Telomare_weigh_k245 177
#define FID_Telomare_weigh_k246 178
#define FID_Telomare_weigh_k247 179
#define FID_Telomare_weigh_k248 180
#define FID_Telomare_weigh_k249 181
#define FID_Telomare_weigh_k250 182
#define FID_Telomare_weigh_k251 183
#define FID_dig 184
#define FID_dig_k261 185
#define FID_dig_k262 186
#define FID_Telomare_cells 187
#define FID_Telomare_cells_k265 188
#define FID_Telomare_cells_k266 189
#define FID_Telomare_cells_k267 190
#define FID_Telomare_cells_k268 191
#define FID_Telomare_cells_k269 192
#define FID_Telomare_cells_k270 193
#define FID_Telomare_cells_k271 194
#define FID_Telomare_cells_k272 195
#define FID_Telomare_cells_k273 196
#define FID_Telomare_cells_k274 197
#define FID_Telomare_grow 198
#define FID_Telomare_grow_k276 199
#define FID_Telomare_grow_k277 200
#define FID_Telomare_steps 201
#define FID_Telomare_steps_k279 202
#define FID_Telomare_steps_k280 203
#define FID_Telomare_steps_k281 204
#define FID_Telomare_steps_k282 205
#define FID_Telomare_steps_k283 206
#define FID_Telomare_steps_k284 207
#define FID_Telomare_steps_k285 208
#define FID_Telomare_steps_k286 209
#define FID_Telomare_steps_k287 210
#define FID_Telomare_forms 211
#define FID_Telomare_forms_k289 212
#define FID_Telomare_forms_k290 213
#define FID_Telomare_forms_k291 214
#define FID_Telomare_forms_k292 215
#define FID_Telomare_forms_k293 216
#define FID_Telomare_forms_k294 217
#define FID_Telomare_forms_k295 218
#define FID_Telomare_forms_k296 219
#define FID_Telomare_forms_k297 220
#define FID_String_length 221
#define FID_String_length_k302 222
#define FID_Nat_read_go 223
#define FID_U32_show_go 224
#define FID_Telomare_one 225
#define FID_Telomare_one_k309 226
#define FID_Telomare_one_k310 227
#define FID_Gpu_drive 228
#define FID_Gpu_drive_k314 229
#define FID_Gpu_drive_c315 230
#define FID_Gpu_drive_c316 231
#define FID_Gpu_drive_k317 232
#define FID_Gpu_drive_c318 233
#define FID_Gpu_drive_k319 234
#define FID_Gpu_drive_c320 235
#define FID_Gpu_drive_c321 236
#define FID_Gpu_drive_k322 237
#define FID_Gpu_drive_c323 238
#define FID_Gpu_drive_k324 239
#define FID_Gpu_drive_c325 240
#define FID_Gpu_drive_k326 241
#define FID_Gpu_drive_k327 242
#define FID_Gpu_drive_c328 243
#define FID_Gpu_drive_k329 244
#define FID_Gpu_drive_c330 245
#define FID_Gpu_drive_k331 246
#define FID_Gpu_drive_c332 247
#define FID_Gpu_drive_c333 248
#define FID_Gpu_drive_k334 249
#define FID_Gpu_drive_c335 250
#define FID_Gpu_drive_c336 251
#define FID_Gpu_drive_k337 252
#define FID_Gpu_drive_c338 253
#define FID_Gpu_drive_k339 254
#define FID_Gpu_drive_c340 255
#define FID_Gpu_drive_c341 256
#define FID_Gpu_drive_c342 257
#define FID_Gpu_drive_k343 258
#define FID_Gpu_drive_c344 259
#define FID_Gpu_drive_k345 260
#define FID_Gpu_drive_c346 261
#define FID_Gpu_drive_c347 262
#define FID_Gpu_drive_c348 263
#define FID_Gpu_drive_k349 264
#define FID_Gpu_drive_c350 265
#define FID_Gpu_drive_k351 266
#define FID_Gpu_drive_c352 267
#define FID_Gpu_drive_k353 268
#define FID_Gpu_drive_c354 269
#define FID_Gpu_drive_k355 270
#define FID_Gpu_drive_c356 271
#define FID_Gpu_drive_k357 272
#define FID_Gpu_drive_c358 273
#define FID_Telomare_plan 274
#define FID_Telomare_plan_k360 275
#define FID_Telomare_compile 276
#define FID_Telomare_compile_k362 277
#define FID_Telomare_compile_k363 278
#define FID_Telomare_compile_k364 279
#define FID_Telomare_compile_k365 280
#define FID_Telomare_compile_k366 281
#define FID_Telomare_compile_k367 282
#define FID_Telomare_compile_k368 283
#define FID_Telomare_compile_k369 284
#define FID_Telomare_compile_k370 285
#define FID_Telomare_compile_k371 286
#define FID_Telomare_compile_k372 287
#define FID_show 288
#define FID_show_k375 289
#define FID_show_k376 290
#define FID_show_k377 291
#define FID_show_k378 292
#define FID_show_k379 293
#define FID_show_k380 294
#define FID_show_k381 295
#define FID_Telomare_space 296
#define FID_Telomare_space_k384 297
#define FID_Telomare_space_k385 298
#define FID_Telomare_time 299
#define FID_Telomare_time_k387 300
#define FID_Telomare_time_k388 301
#define FID_Telomare_time_k389 302
#define FID____Spec_size 303
#define FID____Spec_size_k391 304
#define FID____Spec_size_k392 305
#define FID_Nat_read_fits 306
#define FID_Nat_read_fits_k394 307
#define FID_Nat_show_fin 308
#define FID_Telomare_of 309
#define FID_Telomare_of_k401 310
#define FID_Telomare_of_k402 311
#define FID_Telomare_of_k403 312
#define FID_Telomare_of_k404 313
#define FID_Telomare_of_k405 314
#define FID_Telomare_of_k406 315
#define FID_Telomare_of_k407 316
#define FID_Telomare_of_k408 317
#define FID_exec 318
#define FID_exec_k410 319
#define FID_exec_k411 320
#define FID_fullc 321
#define FID_fullc_k414 322
#define FID_fullc_k415 323
#define FID_dupt 324
#define FID_dupt_k417 325
#define FID_dupt_k418 326
#define FID_full 327
#define FID_full_k421 328
#define FID_full_k422 329
#define FID_mapt 330
#define FID_mapt_k425 331
#define FID_mapt_k426 332
#define FID_tw 333
#define FID_tw_k429 334
#define FID_timed 335
#define FID_timed_c454 336
#define FID_timed_c455 337
#define FID_timed_k456 338
#define FID_timed_k457 339
#define FID_timed_c458 340
#define FID_timed_c459 341
#define FID_timed_c460 342
#define FID_timed_c461 343
#define FID_timed_k462 344
#define FID_timed_c463 345
#define FID_timed_c464 346
#define FID_timed_c465 347
#define FID_timed_c466 348
#define FID_timed_k467 349
#define FID_timed_k468 350
#define FID_timed_k469 351
#define FID_timed_k470 352
#define FID_timed_k471 353
#define FID_Nat_read 354
#define FID_Nat_read_k486 355
#define FID_Nat_show 356
#define FID_U32_show 357
#define FID_String_append 358
#define FID_String_append_k491 359
#define FID_run_all 360
#define FID_run_all_k493 361
#define FID_run_all_k494 362
#define FID_job 363
#define FID_job_k496 364
#define FID_job_k497 365
#define FID_job_k498 366
#define FID_job_k499 367
#define FID_job_k500 368
#define FID_job_k501 369
#define FID_job_k502 370
#define FID_job_k503 371
#define FID_job_k504 372
#define FID_job_k505 373
#define FID_job_k506 374
#define FID_job_k507 375
#define FID_job_k508 376
#define FID_job_k509 377
#define FID_job_k510 378
#define FID_job_k511 379
#define FID_nat 380
#define FID_nat_k548 381
#define FID_jobs 382
#define FID_jobs_k550 383
#define FID_jobs_k551 384
#define FID_IO_bind 385
#define FID_IO_bind_c618 386
#define FID_IO_bind_k619 387
#define FID_main 388
#define FID_main_c621 389
#define FID_main_c622 390
#define FID_main_k623 391
#define FID_main_k624 392
#define FID_main_k625 393
#define FID_main_k626 394
#define FID_main_c627 395
#define FID_main_c628 396
#define FID_main_k629 397
#define FID_main_k630 398
#define FID_main_k631 399
#define FID_main_c632 400
#define FID_main_c633 401
#define FID_main_c634 402
#define FID_main_c635 403
#define FID_main_k636 404
#define FID_main_k637 405
#define FID_main_k638 406
#define FID_main_k639 407
#define FID_main_k640 408
#define FID_main_k641 409
#define FID_main_k642 410
#define FID_main_k643 411
#define FID_main_k644 412
#define FID_main_k645 413
#define FID_main_k646 414
#define FID_main_k647 415
#define FID_main_k648 416
#define FID_main_k649 417
#define FID_main_k650 418
#define FID_main_k651 419
#define FID_main_k652 420
#define FID_main_c653 421
#define FID_main_c654 422
#define FID_main_k655 423
#define FID_main_k656 424
#define FID_main_k657 425
#define FID_main_k658 426
#define FID_main_c659 427
#define FID_main_c660 428
#define FID_main_c661 429
#define FID_main_c662 430
#define FID_main_c663 431
#define FID_main_c664 432
#define FID_main_k665 433
#define FID_main_c666 434
#define FID_main_c667 435
#define FID_main_c668 436
#define FID_main_c669 437
#define FID_main_k670 438
#define FID_main_k671 439
#define FID_main_k672 440
#define FID_main_k673 441
#define FID_main_k674 442
#define FID_IO_args 443
#define FID_IO_print 444
#define FID_IO_now 445
#define FID_IO_print_err 446
#define FID_Gpu_Gpu_run 447
#define FID_IO_emit 448
#define FID_Clo_apply 449
#define FID_EXIT 450
#define FID_ENTER 451
CONSTV Fid FID_T[] = { { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 5, 1, 0, 1 }, { 4, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 5, 1, 0, 1 }, { 4, 1, 0, 1 }, { 6, 0, 0, 0 }, { 3, 1, 0, 1 }, { 4, 1, 0, 1 }, { 2, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 4, 0, 0, 1 }, { 5, 1, 0, 1 }, { 5, 1, 0, 1 }, { 6, 1, 0, 1 }, { 2, 0, 0, 1 }, { 2, 1, 0, 1 }, { 4, 0, 0, 1 }, { 4, 1, 0, 1 }, { 2, 1, 0, 1 }, { 4, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 4, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 4, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 4, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 4, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 1, 0, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 5, 1, 0, 1 }, { 4, 2, 0, 1 }, { 5, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 5, 1, 0, 1 }, { 2, 2, 0, 1 }, { 2, 0, 1, 0 }, { 3, 1, 0, 0 }, { 3, 1, 0, 1 }, { 4, 0, 0, 0 }, { 5, 1, 0, 0 }, { 6, 1, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 6, 1, 0, 0 }, { 7, 0, 0, 0 }, { 6, 0, 0, 0 }, { 1, 1, 0, 0 }, { 2, 0, 0, 0 }, { 3, 0, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 4, 0, 0, 0 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 4, 1, 0, 0 }, { 3, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 0, 0, 0 }, { 1, 0, 0, 1 }, { 2, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 4, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 2, 0, 1 }, { 4, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 1, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 0, 0, 1 }, { 2, 0, 0, 1 }, { 4, 3, 0, 1 }, { 2, 1, 0, 1 }, { 4, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 3, 0, 0, 0 }, { 4, 1, 0, 0 }, { 5, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 4, 1, 0, 0 }, { 5, 0, 0, 0 }, { 5, 1, 0, 0 }, { 4, 1, 0, 0 }, { 5, 0, 0, 0 }, { 4, 1, 0, 0 }, { 5, 0, 0, 0 }, { 4, 1, 0, 0 }, { 5, 0, 0, 0 }, { 2, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 2, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 1, 1, 0, 0 }, { 2, 0, 0, 0 }, { 1, 0, 0, 0 }, { 2, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 1, 1, 0, 0 }, { 2, 0, 0, 0 }, { 1, 0, 0, 0 }, { 2, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 4, 1, 0, 0 }, { 5, 0, 0, 0 }, { 4, 1, 0, 0 }, { 5, 0, 0, 0 }, { 4, 1, 0, 0 }, { 5, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 1, 0, 0, 1 }, { 2, 2, 0, 1 }, { 1, 0, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 1, 1, 0, 1 }, { 2, 1, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 3, 3, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 4, 0, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 1, 1, 0, 1 }, { 3, 0, 0, 0 }, { 4, 3, 0, 0 }, { 4, 3, 0, 0 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 1, 1, 0, 1 }, { 3, 0, 0, 0 }, { 4, 0, 0, 0 }, { 4, 0, 0, 0 }, { 4, 1, 0, 0 }, { 3, 1, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 1, 0, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 1 }, { 2, 1, 0, 1 }, { 3, 0, 0, 0 }, { 5, 1, 0, 0 }, { 4, 1, 0, 0 }, { 3, 0, 0, 1 }, { 1, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 2, 0, 1 }, { 4, 0, 0, 1 }, { 6, 2, 0, 1 }, { 3, 1, 0, 1 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 2, 1, 0, 0 }, { 0, 0, 0, 0 }, { 1, 0, 0, 0 }, { 1, 0, 0, 0 }, { 5, 1, 0, 0 }, { 5, 1, 0, 0 }, { 5, 1, 0, 0 }, { 2, 1, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 2, 1, 0, 0 }, { 2, 1, 0, 0 }, { 2, 1, 0, 0 }, { 3, 0, 0, 0 }, { 2, 0, 0, 0 }, { 2, 0, 0, 0 }, { 2, 0, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 4, 1, 0, 0 }, { 4, 1, 0, 0 }, { 4, 2, 0, 0 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 1, 0, 0 }, { 5, 3, 0, 0 }, { 4, 1, 0, 0 }, { 2, 1, 0, 0 }, { 3, 0, 0, 0 }, { 2, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 1 }, { 2, 0, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 0 } };
CONSTV Cid CID_T[] = { { 2, 0, 0 }, { 0, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 1, 0, 0 }, { 0, 1, 0 }, { 0, 1, 0 }, { 0, 0, 0 }, { 0, 1, 0 }, { 2, 1, 0 }, { 1, 1, 0 }, { 2, 1, 0 }, { 0, 1, 0 }, { 0, 1, 0 }, { 2, 1, 0 }, { 0, 1, 0 }, { 0, 1, 0 }, { 2, 1, 0 }, { 3, 1, 0 }, { 1, 1, 0 }, { 0, 1, 0 }, { 2, 1, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 0, 1, 0 }, { 1, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 1, 1, 0 }, { 1, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 1, 1, 0 }, { 1, 1, 0 }, { 1, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 0, 1, 0 }, { 1, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 0, 1, 0 }, { 1, 1, 0 }, { 1, 1, 0 }, { 2, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 2, 1, 0 }, { 1, 1, 0 }, { 3, 1, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 1, 0, 0 }, { 3, 1, 0 }, { 2, 1, 0 }, { 1, 1, 0 }, { 3, 1, 0 }, { 1, 1, 0 }, { 0, 1, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 } };
#define STAT_LEN 284

#define WL_RESW 3
#define BANGS   1

#define WL_BANK Term r0, r1, r2, r3, r4, r5, rp, r6;

#define WL_LOAD(A, N) \
  do { \
    if ((N) <= 0) break; r0 = e.mem[(A) + 0]; \
    if ((N) <= 1) break; r1 = e.mem[(A) + 1]; \
    if ((N) <= 2) break; r2 = e.mem[(A) + 2]; \
    if ((N) <= 3) break; r3 = e.mem[(A) + 3]; \
    if ((N) <= 4) break; r4 = e.mem[(A) + 4]; \
    if ((N) <= 5) break; r5 = e.mem[(A) + 5]; \
    if ((N) <= 6) break; r6 = e.mem[(A) + 6]; \
  } while (0);

#define WL_LAST(X) \
  switch (war) { \
    case 0: r0 = (X); \
      break; \
    case 1: r1 = (X); \
      break; \
    case 2: r2 = (X); \
      break; \
    case 3: r3 = (X); \
      break; \
    case 4: r4 = (X); \
      break; \
    case 5: r5 = (X); \
      break; \
    case 6: r6 = (X); \
      break; \
  }

#define WL_SAVE(V) (V)[0] = r0; (V)[1] = r1; (V)[2] = r2;

#define WL_TAKE(V) r0 = (V)[0]; r1 = (V)[1]; r2 = (V)[2];

#define WL_SIG Env e, DEV Term* sp, u32 seq, u32 rn, Term r0, Term r1, Term r2, Term r3, Term r4, Term r5, Term rp, Term r6

#define WL_ALL e, sp, seq, rn, r0, r1, r2, r3, r4, r5, rp, r6

#define WL_TABLE WL_X(FID_Gpu_forms) WL_X(FID_Gpu_forms_k5) WL_X(FID_Gpu_forms_k6) WL_X(FID_Telomare_mscale) WL_X(FID_Telomare_mscale_k11) WL_X(FID_Telomare_mscale_k12) WL_X(FID_Telomare_mmax) WL_X(FID_Telomare_mmax_k14) WL_X(FID_Telomare_mmax_k15) WL_X(FID_Telomare_mmax_k16) WL_X(FID_Telomare_mmax_k17) WL_X(FID_Telomare_mmax_k18) WL_X(FID_Telomare_mmax_k19) WL_X(FID_Telomare_madd) WL_X(FID_Telomare_madd_k21) WL_X(FID_Telomare_madd_k22) WL_X(FID_Telomare_madd_k23) WL_X(FID_Telomare_madd_k24) WL_X(FID_Telomare_madd_k25) WL_X(FID_Telomare_madd_k26) WL_X(FID_Gpu_answer) WL_X(FID_Gpu_answer_k28) WL_X(FID_Gpu_answer_k29) WL_X(FID_Gpu_flat) WL_X(FID_Gpu_flat_k31) WL_X(FID_Telomare_cat) WL_X(FID_Telomare_cat_k41) WL_X(FID_Telomare_cat_k42) WL_X(FID_Telomare_lseq) WL_X(FID_Telomare_lseq_k46) WL_X(FID_Telomare_lseq_k47) WL_X(FID_Telomare_lseq_k48) WL_X(FID_Gpu_width) WL_X(FID_Gpu_width_k58) WL_X(FID_Gpu_collect) WL_X(FID_Gpu_collect_k69) WL_X(FID_Gpu_collect_k70) WL_X(FID_Gpu_collect_k71) WL_X(FID_Gpu_collect_k72) WL_X(FID_Gpu_collect_k73) WL_X(FID_Gpu_collect_k74) WL_X(FID_Gpu_collect_k75) WL_X(FID_Gpu_collect_k76) WL_X(FID_Gpu_collect_k77) WL_X(FID_Gpu_collect_k78) WL_X(FID_Gpu_collect_k79) WL_X(FID_Gpu_collect_k80) WL_X(FID_Gpu_collect_k81) WL_X(FID_Gpu_collect_k82) WL_X(FID_Gpu_collect_k83) WL_X(FID_Gpu_collect_k84) WL_X(FID_Gpu_collect_k85) WL_X(FID_Gpu_collect_k86) WL_X(FID_Gpu_collect_k87) WL_X(FID_Gpu_collect_k88) WL_X(FID_Gpu_collect_k89) WL_X(FID_Gpu_collect_k90) WL_X(FID_Telomare_maxw) WL_X(FID_Telomare_maxw_k113) WL_X(FID_Telomare_maxw_k114) WL_X(FID_Telomare_lin) WL_X(FID_Telomare_lin_k116) WL_X(FID_Telomare_lin_k117) WL_X(FID_Telomare_lin_k118) WL_X(FID_Telomare_lin_k119) WL_X(FID_Telomare_lin_k120) WL_X(FID_Telomare_lin_k121) WL_X(FID_Telomare_lin_k122) WL_X(FID_Telomare_lin_k123) WL_X(FID_Telomare_lin_k124) WL_X(FID_Telomare_pgo) WL_X(FID_Telomare_pgo_k133) WL_X(FID_Telomare_pgo_k134) WL_X(FID_Gpu_fork) WL_X(FID_Gpu_fork_k136) WL_X(FID_Gpu_fork_k137) WL_X(FID_Gpu_fork_k138) WL_X(FID_Gpu_fork_c139) WL_X(FID_Gpu_fork_k140) WL_X(FID_Gpu_fork_c141) WL_X(FID_Gpu_fork_c142) WL_X(FID_Gpu_fork_k143) WL_X(FID_Gpu_fork_c144) WL_X(FID_Telomare_exec) WL_X(FID_Telomare_exec_k148) WL_X(FID_Telomare_exec_k149) WL_X(FID_Telomare_exec_k150) WL_X(FID_Telomare_exec_k151) WL_X(FID_Telomare_exec_k152) WL_X(FID_Telomare_exec_k153) WL_X(FID_Telomare_exec_k154) WL_X(FID_Telomare_exec_k155) WL_X(FID_Telomare_exec_k156) WL_X(FID_Telomare_exec_k157) WL_X(FID_Telomare_exec_k158) WL_X(FID_Telomare_exec_k159) WL_X(FID_Telomare_exec_k160) WL_X(FID_Telomare_exec_k161) WL_X(FID_Telomare_exec_k162) WL_X(FID_Telomare_exec_k163) WL_X(FID_Telomare_exec_k164) WL_X(FID_Telomare_exec_k165) WL_X(FID_Telomare_exec_k166) WL_X(FID_Telomare_exec_k167) WL_X(FID_Telomare_exec_k168) WL_X(FID_Telomare_pexec) WL_X(FID_Telomare_pexec_k172) WL_X(FID_Telomare_pexec_k173) WL_X(FID_Telomare_pexec_k174) WL_X(FID_Telomare_pexec_k175) WL_X(FID_Telomare_pexec_k176) WL_X(FID_Telomare_pexec_k177) WL_X(FID_Telomare_pexec_j176) WL_X(FID_Telomare_pexec_k179) WL_X(FID_Telomare_pexec_k180) WL_X(FID_Telomare_pexec_k181) WL_X(FID_Telomare_pexec_k182) WL_X(FID_Telomare_pexec_k183) WL_X(FID_Telomare_pexec_k184) WL_X(FID_Telomare_pexec_k185) WL_X(FID_Telomare_pexec_k186) WL_X(FID_Telomare_pexec_j185) WL_X(FID_Telomare_pexec_k188) WL_X(FID_Telomare_pexec_k189) WL_X(FID_Telomare_pexec_j188) WL_X(FID_Telomare_pexec_k191) WL_X(FID_Telomare_pexec_k192) WL_X(FID_Telomare_pexec_k193) WL_X(FID_Telomare_pexec_k194) WL_X(FID_Telomare_pexec_k195) WL_X(FID_Telomare_pexec_k196) WL_X(FID_Telomare_pexec_k197) WL_X(FID_Telomare_pexec_k198) WL_X(FID_Telomare_pexec_k199) WL_X(FID_Telomare_pexec_k200) WL_X(FID_Telomare_pexec_j199) WL_X(FID_Telomare_pexec_k202) WL_X(FID_Telomare_pexec_k203) WL_X(FID_Telomare_pexec_j202) WL_X(FID_Telomare_pexec_k205) WL_X(FID_Telomare_pexec_k206) WL_X(FID_Telomare_pexec_k207) WL_X(FID_Telomare_pexec_k208) WL_X(FID_Telomare_pexec_k209) WL_X(FID_Telomare_pexec_k210) WL_X(FID_Telomare_pexec_k211) WL_X(FID_Telomare_pexec_k212) WL_X(FID_Telomare_pexec_k213) WL_X(FID_Telomare_pexec_k214) WL_X(FID_Telomare_pexec_k215) WL_X(FID_Telomare_pexec_k216) WL_X(FID_Telomare_pexec_k217) WL_X(FID_Telomare_pexec_k218) WL_X(FID_Telomare_pexec_k219) WL_X(FID_Telomare_pexec_k220) WL_X(FID_Telomare_pexec_k221) WL_X(FID_Telomare_pexec_k222) WL_X(FID_IO_pure) WL_X(FID_Telomare_weigh) WL_X(FID_Telomare_weigh_k227) WL_X(FID_Telomare_weigh_k228) WL_X(FID_Telomare_weigh_k229) WL_X(FID_Telomare_weigh_k230) WL_X(FID_Telomare_weigh_k231) WL_X(FID_Telomare_weigh_k232) WL_X(FID_Telomare_weigh_k233) WL_X(FID_Telomare_weigh_k234) WL_X(FID_Telomare_weigh_k235) WL_X(FID_Telomare_weigh_k236) WL_X(FID_Telomare_weigh_k237) WL_X(FID_Telomare_weigh_k238) WL_X(FID_Telomare_weigh_k239) WL_X(FID_Telomare_weigh_k240) WL_X(FID_Telomare_weigh_k241) WL_X(FID_Telomare_weigh_k242) WL_X(FID_Telomare_weigh_k243) WL_X(FID_Telomare_weigh_k244) WL_X(FID_Telomare_weigh_k245) WL_X(FID_Telomare_weigh_k246) WL_X(FID_Telomare_weigh_k247) WL_X(FID_Telomare_weigh_k248) WL_X(FID_Telomare_weigh_k249) WL_X(FID_Telomare_weigh_k250) WL_X(FID_Telomare_weigh_k251) WL_X(FID_dig) WL_X(FID_dig_k261) WL_X(FID_dig_k262) WL_X(FID_Telomare_cells) WL_X(FID_Telomare_cells_k265) WL_X(FID_Telomare_cells_k266) WL_X(FID_Telomare_cells_k267) WL_X(FID_Telomare_cells_k268) WL_X(FID_Telomare_cells_k269) WL_X(FID_Telomare_cells_k270) WL_X(FID_Telomare_cells_k271) WL_X(FID_Telomare_cells_k272) WL_X(FID_Telomare_cells_k273) WL_X(FID_Telomare_cells_k274) WL_X(FID_Telomare_grow) WL_X(FID_Telomare_grow_k276) WL_X(FID_Telomare_grow_k277) WL_X(FID_Telomare_steps) WL_X(FID_Telomare_steps_k279) WL_X(FID_Telomare_steps_k280) WL_X(FID_Telomare_steps_k281) WL_X(FID_Telomare_steps_k282) WL_X(FID_Telomare_steps_k283) WL_X(FID_Telomare_steps_k284) WL_X(FID_Telomare_steps_k285) WL_X(FID_Telomare_steps_k286) WL_X(FID_Telomare_steps_k287) WL_X(FID_Telomare_forms) WL_X(FID_Telomare_forms_k289) WL_X(FID_Telomare_forms_k290) WL_X(FID_Telomare_forms_k291) WL_X(FID_Telomare_forms_k292) WL_X(FID_Telomare_forms_k293) WL_X(FID_Telomare_forms_k294) WL_X(FID_Telomare_forms_k295) WL_X(FID_Telomare_forms_k296) WL_X(FID_Telomare_forms_k297) WL_X(FID_String_length) WL_X(FID_String_length_k302) WL_X(FID_Nat_read_go) WL_X(FID_U32_show_go) WL_X(FID_Telomare_one) WL_X(FID_Telomare_one_k309) WL_X(FID_Telomare_one_k310) WL_X(FID_Gpu_drive) WL_X(FID_Gpu_drive_k314) WL_X(FID_Gpu_drive_c315) WL_X(FID_Gpu_drive_c316) WL_X(FID_Gpu_drive_k317) WL_X(FID_Gpu_drive_c318) WL_X(FID_Gpu_drive_k319) WL_X(FID_Gpu_drive_c320) WL_X(FID_Gpu_drive_c321) WL_X(FID_Gpu_drive_k322) WL_X(FID_Gpu_drive_c323) WL_X(FID_Gpu_drive_k324) WL_X(FID_Gpu_drive_c325) WL_X(FID_Gpu_drive_k326) WL_X(FID_Gpu_drive_k327) WL_X(FID_Gpu_drive_c328) WL_X(FID_Gpu_drive_k329) WL_X(FID_Gpu_drive_c330) WL_X(FID_Gpu_drive_k331) WL_X(FID_Gpu_drive_c332) WL_X(FID_Gpu_drive_c333) WL_X(FID_Gpu_drive_k334) WL_X(FID_Gpu_drive_c335) WL_X(FID_Gpu_drive_c336) WL_X(FID_Gpu_drive_k337) WL_X(FID_Gpu_drive_c338) WL_X(FID_Gpu_drive_k339) WL_X(FID_Gpu_drive_c340) WL_X(FID_Gpu_drive_c341) WL_X(FID_Gpu_drive_c342) WL_X(FID_Gpu_drive_k343) WL_X(FID_Gpu_drive_c344) WL_X(FID_Gpu_drive_k345) WL_X(FID_Gpu_drive_c346) WL_X(FID_Gpu_drive_c347) WL_X(FID_Gpu_drive_c348) WL_X(FID_Gpu_drive_k349) WL_X(FID_Gpu_drive_c350) WL_X(FID_Gpu_drive_k351) WL_X(FID_Gpu_drive_c352) WL_X(FID_Gpu_drive_k353) WL_X(FID_Gpu_drive_c354) WL_X(FID_Gpu_drive_k355) WL_X(FID_Gpu_drive_c356) WL_X(FID_Gpu_drive_k357) WL_X(FID_Gpu_drive_c358) WL_X(FID_Telomare_plan) WL_X(FID_Telomare_plan_k360) WL_X(FID_Telomare_compile) WL_X(FID_Telomare_compile_k362) WL_X(FID_Telomare_compile_k363) WL_X(FID_Telomare_compile_k364) WL_X(FID_Telomare_compile_k365) WL_X(FID_Telomare_compile_k366) WL_X(FID_Telomare_compile_k367) WL_X(FID_Telomare_compile_k368) WL_X(FID_Telomare_compile_k369) WL_X(FID_Telomare_compile_k370) WL_X(FID_Telomare_compile_k371) WL_X(FID_Telomare_compile_k372) WL_X(FID_show) WL_X(FID_show_k375) WL_X(FID_show_k376) WL_X(FID_show_k377) WL_X(FID_show_k378) WL_X(FID_show_k379) WL_X(FID_show_k380) WL_X(FID_show_k381) WL_X(FID_Telomare_space) WL_X(FID_Telomare_space_k384) WL_X(FID_Telomare_space_k385) WL_X(FID_Telomare_time) WL_X(FID_Telomare_time_k387) WL_X(FID_Telomare_time_k388) WL_X(FID_Telomare_time_k389) WL_X(FID____Spec_size) WL_X(FID____Spec_size_k391) WL_X(FID____Spec_size_k392) WL_X(FID_Nat_read_fits) WL_X(FID_Nat_read_fits_k394) WL_X(FID_Nat_show_fin) WL_X(FID_Telomare_of) WL_X(FID_Telomare_of_k401) WL_X(FID_Telomare_of_k402) WL_X(FID_Telomare_of_k403) WL_X(FID_Telomare_of_k404) WL_X(FID_Telomare_of_k405) WL_X(FID_Telomare_of_k406) WL_X(FID_Telomare_of_k407) WL_X(FID_Telomare_of_k408) WL_X(FID_exec) WL_X(FID_exec_k410) WL_X(FID_exec_k411) WL_X(FID_fullc) WL_X(FID_fullc_k414) WL_X(FID_fullc_k415) WL_X(FID_dupt) WL_X(FID_dupt_k417) WL_X(FID_dupt_k418) WL_X(FID_full) WL_X(FID_full_k421) WL_X(FID_full_k422) WL_X(FID_mapt) WL_X(FID_mapt_k425) WL_X(FID_mapt_k426) WL_X(FID_tw) WL_X(FID_tw_k429) WL_X(FID_timed) WL_X(FID_timed_c454) WL_X(FID_timed_c455) WL_X(FID_timed_k456) WL_X(FID_timed_k457) WL_X(FID_timed_c458) WL_X(FID_timed_c459) WL_X(FID_timed_c460) WL_X(FID_timed_c461) WL_X(FID_timed_k462) WL_X(FID_timed_c463) WL_X(FID_timed_c464) WL_X(FID_timed_c465) WL_X(FID_timed_c466) WL_X(FID_timed_k467) WL_X(FID_timed_k468) WL_X(FID_timed_k469) WL_X(FID_timed_k470) WL_X(FID_timed_k471) WL_X(FID_Nat_read) WL_X(FID_Nat_read_k486) WL_X(FID_Nat_show) WL_X(FID_U32_show) WL_X(FID_String_append) WL_X(FID_String_append_k491) WL_X(FID_run_all) WL_X(FID_run_all_k493) WL_X(FID_run_all_k494) WL_X(FID_job) WL_X(FID_job_k496) WL_X(FID_job_k497) WL_X(FID_job_k498) WL_X(FID_job_k499) WL_X(FID_job_k500) WL_X(FID_job_k501) WL_X(FID_job_k502) WL_X(FID_job_k503) WL_X(FID_job_k504) WL_X(FID_job_k505) WL_X(FID_job_k506) WL_X(FID_job_k507) WL_X(FID_job_k508) WL_X(FID_job_k509) WL_X(FID_job_k510) WL_X(FID_job_k511) WL_X(FID_nat) WL_X(FID_nat_k548) WL_X(FID_jobs) WL_X(FID_jobs_k550) WL_X(FID_jobs_k551) WL_X(FID_IO_bind) WL_X(FID_IO_bind_c618) WL_X(FID_IO_bind_k619) WL_X(FID_main) WL_X(FID_main_c621) WL_X(FID_main_c622) WL_X(FID_main_k623) WL_X(FID_main_k624) WL_X(FID_main_k625) WL_X(FID_main_k626) WL_X(FID_main_c627) WL_X(FID_main_c628) WL_X(FID_main_k629) WL_X(FID_main_k630) WL_X(FID_main_k631) WL_X(FID_main_c632) WL_X(FID_main_c633) WL_X(FID_main_c634) WL_X(FID_main_c635) WL_X(FID_main_k636) WL_X(FID_main_k637) WL_X(FID_main_k638) WL_X(FID_main_k639) WL_X(FID_main_k640) WL_X(FID_main_k641) WL_X(FID_main_k642) WL_X(FID_main_k643) WL_X(FID_main_k644) WL_X(FID_main_k645) WL_X(FID_main_k646) WL_X(FID_main_k647) WL_X(FID_main_k648) WL_X(FID_main_k649) WL_X(FID_main_k650) WL_X(FID_main_k651) WL_X(FID_main_k652) WL_X(FID_main_c653) WL_X(FID_main_c654) WL_X(FID_main_k655) WL_X(FID_main_k656) WL_X(FID_main_k657) WL_X(FID_main_k658) WL_X(FID_main_c659) WL_X(FID_main_c660) WL_X(FID_main_c661) WL_X(FID_main_c662) WL_X(FID_main_c663) WL_X(FID_main_c664) WL_X(FID_main_k665) WL_X(FID_main_c666) WL_X(FID_main_c667) WL_X(FID_main_c668) WL_X(FID_main_c669) WL_X(FID_main_k670) WL_X(FID_main_k671) WL_X(FID_main_k672) WL_X(FID_main_k673) WL_X(FID_main_k674) WL_X(FID_IO_args) WL_X(FID_IO_print) WL_X(FID_IO_now) WL_X(FID_IO_print_err) WL_X(FID_Gpu_Gpu_run) WL_X(FID_IO_emit) WL_X(FID_Clo_apply) WL_X(FID_EXIT)
#define MAIN_FID FID_main
#define MAIN_PURE 0
#define BLK_SHR 0

#define TAB_AT(T, S, I) T[S < I ? S : I]

#define fid_arity(x) FID_T[x].ar
#define fid_resw(x)  FID_T[x].resw
#define fid_bangs(x) FID_T[x].bangs
#define fid_nofk(x)  FID_T[x].nofk
#define cid_arity(x) CID_T[x].ar
#define cid_hot(x)   CID_T[x].hot

// A32
// ===

// C11's atomics on every lane; a device FENCE releases or acquires.
// Metal's loads read through a volatile local, or the M1 and M2 pipeline
// builds die. A weak CAS may fail with the cell still x: a32_cmpx loops.

#define A32_LOOP(k, x) \
  INLINE u32 a32_##k(DEV u32* p, u32 v) { \
    u32 o = a32_load(p); \
    while (!a32_cas(p, &o, x)) {} \
    return o; \
  }

#ifdef __METAL_VERSION__

INLINE DEV atomic_uint* A32(DEV u32* p) {
  return (DEV atomic_uint*)p;
}

INLINE TG atomic_uint* A32(TG u32* p) {
  return (TG atomic_uint*)p;
}

#define a32_load(p) \
  ({ volatile thread u32 _a32v = atomic_load_explicit(A32(p), RLX); _a32v; })

#else

#define a32_load(p) atomic_load_explicit(A32(p), RLX)

#ifdef BEND_RTC

#define A32(p) (p)
#define atomic_load_explicit(p, o)     (*(volatile u32*)(p))
#define atomic_store_explicit(p, v, o) (*(volatile u32*)(p) = (v))
#define atomic_fetch_add_explicit(p, v, o) atomicAdd((u32*)(p), v)
#define atomic_fetch_sub_explicit(p, v, o) atomicSub((u32*)(p), v)
#define atomic_fetch_and_explicit(p, v, o) atomicAnd((u32*)(p), v)
#define atomic_fetch_or_explicit(p, v, o) atomicOr((u32*)(p), v)
#define atomic_fetch_xor_explicit(p, v, o) atomicXor((u32*)(p), v)
#define atomic_fetch_min_explicit(p, v, o) atomicMin((u32*)(p), v)
#define atomic_fetch_max_explicit(p, v, o) atomicMax((u32*)(p), v)
#define atomic_compare_exchange_weak_explicit(p, e, v, s, f) a32_swp(p, e, v)

INLINE bool a32_swp(DEV u32* p, u32* e, u32 v) {
  u32 x = *e;
  *e = atomicCAS((u32*)p, x, v);
  return *e == x;
}

#else

#define A32(p) ((_Atomic u32*)(p))
#define atomic_fetch_min_explicit __c11_atomic_fetch_min
#define atomic_fetch_max_explicit __c11_atomic_fetch_max

#endif

#endif

#define RLX memory_order_relaxed

#if DEVICE
#define REL RLX
#define ACQ RLX
#define ACR RLX
#define a32_acq(p) FENCE()
#define w64_load(p) (*(p))
#else
#define REL memory_order_release
#define ACQ memory_order_acquire
#define ACR memory_order_acq_rel
#define a32_acq(p) ((void)a32_load_acq(p))
#define w64_load(p) atomic_load_explicit((_Atomic u64*)(p), RLX)
#endif

#define a32_store(p, v)     atomic_store_explicit(A32(p), v, RLX)
#define a32_add(p, v) atomic_fetch_add_explicit(A32(p), v, RLX)
#define a32_sub(p, v) atomic_fetch_sub_explicit(A32(p), v, RLX)
#define a32_and(p, v) atomic_fetch_and_explicit(A32(p), v, RLX)
#define a32_or(p, v) atomic_fetch_or_explicit(A32(p), v, RLX)
#define a32_xor(p, v) atomic_fetch_xor_explicit(A32(p), v, RLX)
#define a32_min(p, v) atomic_fetch_min_explicit(A32(p), v, RLX)
#define a32_max(p, v) atomic_fetch_max_explicit(A32(p), v, RLX)
#define a32_sub_rel(p, v)   (FENCE(), atomic_fetch_sub_explicit(A32(p), v, REL))
#define a32_store_rel(p, v) (FENCE(), atomic_store_explicit(A32(p), v, REL))
#define a32_at(H, word)     ((DEV u32*)&(H)[word])

INLINE u32 a32_load_acq(DEV u32* p) {
  u32 v = DEVICE ? a32_load(p) : atomic_load_explicit(A32(p), ACQ);
  FENCE();
  return v;
}

INLINE bool a32_cas(DEV u32* p, THR u32* e, u32 v) {
  FENCE();
  bool ok = atomic_compare_exchange_weak_explicit(A32(p), e, v, ACR, ACQ);
  FENCE();
  return ok;
}

A32_LOOP(exch, v)

INLINE u32 a32_cmpx(DEV u32* p, u32 x, u32 v) {
  u32 o = x;
  while (!a32_cas(p, &o, v) && o == x) {}
  return o;
}

// Err
// ===

#if DEVICE

INLINE void err_post(DEV u64* H, u32 code) {
  a32_cmpx(a32_at(H, H_ERROR_CODE), 0, code);
}

#else

static const char* ERR_TEXT[] = { "",
  "runtime fail-stop",
  "runtime fail-stop",
  "out of memory: run again with a bigger span, as in +RTS --gpu 8GB",
  "a function the device does not hold",
  "a Nat past the largest immediate 2^48-1",
  "runtime fail-stop",
  "memory fault (machine stack overflow?)",
  "an array past the deepest block class 31",
  "a value has more than 2^24-1 live copies: keep fewer alive at once, or build it again for some of them (each build counts its own copies)" };

// First failure wins; others wait a second for it to terminate.
FAR int err_claim(void) {
  static _Atomic uintptr_t first;
  uintptr_t self = (uintptr_t)pthread_self(), seen = 0;
  if (atomic_compare_exchange_strong(&first, &seen, self)) return 1;
  struct timespec t = { seen != self, 0 };
  while (nanosleep(&t, &t)) {}
  return 0;
}

OUTLINE void err_fail(const char* msg) {
  if (err_claim()) fflush(stdout);
  fprintf(stderr, "bend: %s\n", msg);
  _exit(1);
}

static void err_post(u64* H, u32 code) {
  err_fail(ERR_TEXT[code]);
}

// Flush if free, report the fault, then re-raise its signal.
static void err_trap(int sig) {
  static const char line[] = "bend: memory fault (machine stack overflow?)\n";
  if (err_claim() && ftrylockfile(stdout) == 0) fflush(stdout);
  if (write(2, line, sizeof line - 1)) {}
  signal(sig, SIG_DFL);
  raise(sig);
}

#endif

#define err_seen(H)    (DEVICE && a32_load(a32_at(H, H_ERROR_CODE)) != 0)
#define err_spun(H, n) ((++*(n) & 4095) == 0 && err_seen(H))

#if __METAL_VERSION__ >= 320
#define err_peek(H) *(volatile DEV u32*)a32_at(H, H_ERROR_CODE)
#else
#define err_peek err_seen
#endif

#ifdef __METAL_VERSION__
INLINE f32 atan2_c99(f32 y, f32 x) {
  return y == 0.0f && x == x
    ? copysign(signbit(x) ? M_PI_F : 0.0f, y) : atan2(y, x);
}
#define sqrt  precise::sqrt
#define exp   precise::exp
#define log   precise::log
#define log2  precise::log2
#define log10 precise::log10
#define sin   fast::sin
#define cos   fast::cos
#define tan   fast::tan
#define pow   precise::pow
#define fmod  precise::fmod
#define atan2 atan2_c99
#define U32_QUO(a, b) \
  ((a) / 2 / (b) * 2 + ((a) - (a) / 2 / (b) * 2 * (b) >= (b)))
#else
#define U32_QUO(a, b) ((a) / (b))
#endif

#define U32_BIN(a, o, b) ((u64)((u32)(a) o (u32)(b)))

INLINE u64 u32_pow(u32 a, u64 n) {
  u32 r = 1;
  for (; n; n >>= 1, a *= a) {
    if (n & 1) r *= a;
  }
  return r;
}

INLINE f32 f32_unbox(u64 x) {
  union { u32 u; f32 f; } p = { (u32)x };
  return p.f;
}

INLINE u64 f32_rewrap(f32 x) {
  union { f32 f; u32 u; } p = { x };
  return p.u;
}

INLINE u64 f32_to_u32(u64 a) {
  f32 v = f32_unbox(a);
  return v >= 0.0f && v < 4294967296.0f ? (u32)v : 0;
}

INLINE u64 nat_chk(Env e, u64 n) {
  if (n > NAT_IMM) {
    err_post(e.mem, ERR_NATS);
    return NAT_IMM;
  }
  return n;
}

INLINE u64 nat_mul(Env e, u64 a, u64 b) {
  return nat_chk(e, b != 0 && a > NAT_IMM / b ? NAT_IMM + 1 : a * b);
}

INLINE u64 map_msb_u(u64 n, u32 x) {
  if (n == 0 || x == 0) return 0;
  u64 width = 32 - CLZ(x);
  return n < width ? n : width;
}

#if DEVICE

#define f32_show(e, x) (err_post(e.mem, ERR_FIDS), 0)
#define f32_read(e, s) (err_post(e.mem, ERR_FIDS), 0)

#else

static Term f32_show(Env e, Term x);
static Term f32_read(Env e, Term s);

#endif

A32_LOOP(fadd, f32_rewrap(f32_unbox(o) + f32_unbox(v)))

// Bank
// ====

// A stack of exact generations per class. The host pops and pushes at rd;
// a device pass pops below rd and pushes above top, compacted after it.

#define bank_at(H, c) ((DEV Bank*)((H) + H_BANK) + (c))

INLINE u64 bank_pop(DEV u64* H, u32 c) {
  DEV Bank* b = bank_at(H, c);
  u64 got = 0;
  LOCK(bank_lock);
  u32 t = a32_sub(&b->rd, 1);
  if ((int)t > 0) {
    got = H[b->off + t - 1];
  } else {
    a32_add(&b->rd, 1);
  }
  if (!DEVICE) {
    b->wr = b->top = b->rd;
  }
  UNLOCK(bank_lock);
  return got;
}

INLINE void bank_push(DEV u64* H, u32 c, u64 head) {
  DEV Bank* b = bank_at(H, c);
  LOCK(bank_lock);
  H[b->off + a32_add(&b->wr, 1)] = head;
  if (!DEVICE) {
    b->rd = b->top = b->wr;
  }
  UNLOCK(bank_lock);
}

// Heap
// ====

// Per lane and class: a LIFO free chain, its length in words, and on the
// host COLD, one parked generation. A host free reaching KEEP_WORDS parks the
// chain as COLD and banks the old COLD. A miss takes COLD, a bank entry or a
// fresh quantum. A device lane banks its generations at the end (dev_cut).

#define ALC_AT(e, i)   (e).alc[(i) * LANE_STEP]
#define ALC_LEN(e, c)  ALC_AT(e, NCLS_ALL + (c))
#define ALC_COLD(e, c) ALC_AT(e, 2 * NCLS_ALL + (c))
#define KEEP(c)        (KEEP_WORDS >> (c) ? KEEP_WORDS >> (c) : 1)

INLINE u32 cls_fit(u32 words) {
  return words > 1 ? 32 - CLZ(words - 1) : 0;
}

OUTLINE void heap_hand(Env e, u32 cls) {
  u64 cold = ALC_COLD(e, cls);
  if (cold) {
    bank_push(e.mem, cls, cold);
  }
  ALC_COLD(e, cls) = ALC_AT(e, cls);
  ALC_AT(e, cls)   = ALC_LEN(e, cls) = 0;
}

#if DEVICE
#define corpus_grow(H, n) false
#else
static bool corpus_grow(u64* H, u64 need);
#endif

OUTLINE u64 heap_alloc_miss(Env e, u32 cls) {
  DEV u64* H = e.mem;
  u64  got = 0;
  if (!DEVICE) {
    got = ALC_COLD(e, cls);
    ALC_COLD(e, cls) = 0;
  }
  if (!got) {
    got = bank_pop(H, cls);
  }
  u32 n = got ? KEEP(cls) : cls < NCLS ? QUANTUM >> cls : 1;
  if (!got) {
    u32 pages = (n << cls) >> PAGE_BITS;
    u32 p     = a32_add(a32_at(H, H_BUMP), pages);
    if ((u64)p + pages > a32_load_acq(a32_at(H, H_CAP))
      && !corpus_grow(H, (u64)p + pages)) {
      err_post(H, ERR_HEAP);
      return HEAP_OFF;
    }
    got = HEAP_OFF + ((u64)p << PAGE_BITS);
    for (u32 i = 1; i <= n; i += 1) {
      H[got + ((u64)(i - 1) << cls)] = i < n ? got + ((u64)i << cls) : 0;
    }
  }
  ALC_AT(e, cls)  = H[got];
  ALC_LEN(e, cls) = (u64)(n - 1) << cls;
  return got;
}

INLINE u64 heap_alloc(Env e, u32 cls) {
  u64 h = ALC_AT(e, cls);
  if (h) {
    ALC_AT(e, cls)   = e.mem[h];
    ALC_LEN(e, cls) -= 1ull << cls;
    return h;
  }
  return heap_alloc_miss(e, cls);
}

INLINE void heap_free(Env e, u32 cls, u64 loc) {
  if (err_peek(e.mem)) {
    return;
  }
#ifdef BEND_POISON // a later read of a freed block fails
  for (u64 i = 1; i < 1ull << cls; i += 1) {
    e.mem[loc + i] = RFC_BIT | TAG_CTR << 56 | LOC_MASK;
  }
#endif
  e.mem[loc]       = ALC_AT(e, cls);
  ALC_AT(e, cls)   = loc;
  ALC_LEN(e, cls) += 1ull << cls;
  if (!DEVICE && ALC_LEN(e, cls) >= KEEP_WORDS) {
    heap_hand(e, cls);
  }
}

INLINE void spare_free(Env e, u32 cls, u64 loc) {
  if (loc >= HEAP_OFF) {
    heap_free(e, cls, loc);
  }
}

// Term
// ====

#define term_make(tag, aux, loc) \
  (((u64)(tag) << 56) | ((u64)(aux) << 40) | (u64)(loc))

#define term_ctr(cid, loc) term_make(TAG_CTR, cid, loc)
#define term_pak(cid, loc) term_make(TAG_PAK, cid, loc)
#define term_clo(fid, loc) term_make(TAG_CLO, fid, loc)
#define term_tsk(fid, loc) term_make(TAG_TSK, fid, loc)

INLINE Term term_blk(bool arr, u32 cls, u64 loc) {
  return term_make(arr ? TAG_ARR : TAG_BUF, cls, loc);
}

INLINE u64 term_tag(Term t) {
  return (t >> 56) & 0x7f;
}

INLINE bool term_rfc(Term t) {
  return (t & RFC_BIT) != 0;
}

INLINE u64 term_aux(Term t) {
  return (t >> 40) & 0xFFFF;
}

INLINE u64 term_loc(Term t) {
  return t & LOC_MASK;
}

INLINE bool term_triv(Term t) {
  return term_tag(t) <= TAG_PAK || t == TERM_HOLE || term_loc(t) < HEAP_OFF;
}

OUTLINE Term rfc_wrap(Env e, Term t, u32 cnt) {
  if (term_tag(t) == TAG_CLO || term_tag(t) == TAG_TSK) {
    err_post(e.mem, ERR_RFCS);
    return t;
  }
  u64 r = heap_alloc(e, 0);
  e.mem[r] = (term_loc(t) << 24) | cnt;
  return (t & ~LOC_MASK) | RFC_BIT | r;
}

INLINE Term rfc_seal(Env e, Term t) {
  if (term_tag(t) != TAG_CTR || term_rfc(t)) {
    return t;
  }
  return rfc_wrap(e, t, 1);
}

INLINE void rfc_bump(Env e, u64 r, u32 k) {
  u32 c = a32_add(a32_at(e.mem, r), k);
  if ((c & RFC_CNT) >= RFC_CNT - k) {
    err_post(e.mem, ERR_CNTS);
  }
}

INLINE Term term_keep(Env e, Term t, u32 k) {
  if (term_rfc(t)) {
    rfc_bump(e, term_loc(t), k);
    return t;
  }
  if (term_triv(t)) {
    return t;
  }
  return rfc_wrap(e, t, 1 + k);
}

// A redirect cell holds its target's loc over a 24-bit count, which only
// atomic adds on the low word change: the loc bits never do. The host reads
// the cell in one relaxed 64-bit load; the device's plain load may tear into
// two halves, both holding the same loc. A shared node's fields never change
// either, so ctr_take copies them before it acquires.
INLINE u64 term_peek(DEV u64* H, Term t) {
  if (term_rfc(t)) {
    return w64_load(&H[term_loc(t)]) >> 24;
  }
  return term_loc(t);
}

// Base's Map.bit, reading the key in place: 33 bits a char, a presence bit
// then the code MSB first, false past the end
INLINE u64 map_bit(Env e, Term key, u64 pos) {
  for (u64 i = pos / 33; i > 0 && term_aux(key) == CID_SCon; i -= 1) {
    key = e.mem[term_peek(e.mem, key) + 1];
  }
  if (term_aux(key) != CID_SCon) return 0;
  u64 off = pos % 33;
  return off == 0 || (((u32)e.mem[term_peek(e.mem, key)] >> (32 - off)) & 1);
}

#define blk_shr(t) (BLK_SHR && term_rfc(t))

#define blk_loc(H, a) (BLK_SHR ? term_peek(H, a) : term_loc(a))

INLINE u32 blk_cls(Term t) {
  return (u32)term_aux(t) & 31;
}

INLINE u32 blk_wcls(bool arr, u32 c) {
  return arr ? c : c == 0 ? 0 : c - 1;
}

INLINE u32 blk_span(Term t) {
  return blk_wcls(term_tag(t) == TAG_ARR, blk_cls(t));
}

// A node's first word holds its frame, freed before its last live child; a
// spine field swaps to the end, so a list drops cell by cell. A live end
// under 256 fits the frame, a wider one the (trivial) last cell.
FAR void term_drop(Env e, Term t) {
  DEV u64* H = e.mem;
  u64  cur = 0;
  Term c0  = 0;
  u32  step = 0;
  for (;;) {
    if (!term_triv(t) && term_rfc(t)) {
      u64      r = term_loc(t);
      DEV u32* p = a32_at(H, r);
      if ((a32_sub_rel(p, 1) & RFC_CNT) != 1) {
        t = 0;
      } else {
        a32_acq(p);
        t = (t & ~(RFC_BIT | LOC_MASK)) | (H[r] >> 24);
        heap_free(e, 0, r);
      }
    }
    if (!term_triv(t)) {
      u64 tag = term_tag(t);
      if (tag == TAG_BUF) {
        heap_free(e, blk_span(t), term_loc(t));
      } else {
        u32 aux = (u32)term_aux(t);
        u64 loc = term_loc(t);
        u32 n = tag == TAG_ARR ? 0 : tag == TAG_CTR ? cid_arity(aux)
          : fid_arity(aux) - (tag == TAG_CLO),
          cls = tag == TAG_ARR ? 64 | blk_cls(t)
          : n > 247 ? 64 | (n - 240)
          : cls_fit(tag == TAG_TSK ? n + 2 : n),
          w = cls < 64 ? n : 1u << (cls & 63),
          d = tag == TAG_CTR ? CID_T[aux].spine : 0, m = w;
        if (d) {
          u64 end = loc + w - 1;
          Term f = H[end - d];
          H[end - d] = H[end];
          H[end] = f;
        }
        while (m && term_triv(H[loc + m - 1])) --m;
        if (m < 256) {
          n   = m;
          cls &= 63;
        } else if (m < w) {
          H[loc + w - 1] = m;
        }
        c0 = m ? H[loc] : 0;
        H[loc] = cur;
        cur = loc | ((u64)n << 48) | ((u64)cls << 56);
      }
    }
    for (;;) {
      if (err_spun(H, &step) || cur == 0) {
        return;
      }
      u64  loc = cur & LOC_MASK;
      u32  i   = (u8)(cur >> 40);
      u32  n   = (u8)(cur >> 48);
      u32  cls = (u32)(cur >> 56);
      bool arr = cls > 63;
      u32  j   = i;
      if (arr) {
        cls &= 63;
        n   = 1u << cls;
        Term z = H[loc + (i > 1 ? 1 : n - 1)];
        n = i > 1 ? z >> 32 : term_triv(z) ? (u32)z : n;
        j = i > 1 ? (u32)z : i;
      }
      Term c = j == 0 ? c0 : H[loc + j];
      if (j + 1 >= n) {
        cur = H[loc];
        heap_free(e, cls, loc);
      } else {
        if (arr && j) {
          H[loc + 1] = (u64)n << 32 | (j + 1);
        }
        if (!arr || i < 2) {
          cur += 1ull << 40;
        }
      }
      if (!term_triv(c)) {
        t = c;
        break;
      }
    }
  }
}

INLINE void term_sink(Env e, Term t) {
  if (!term_triv(t)) {
    term_drop(e, t);
  }
}

OUTLINE void span_fade(Env e, Term t, u64 src, u32 n) {
  for (u32 j = 0; j < n; j += 1) {
    Term f = e.mem[src + j];
    if (term_rfc(f)) {
      rfc_bump(e, term_loc(f), 1);
    } else if (!term_triv(f)) {
      err_post(e.mem, ERR_RFCS);
    }
  }
  term_drop(e, t);
}

INLINE u64 ctr_take(Env e, Term t, u32 n, THR Term* out) {
  DEV u64* H = e.mem;
  u64 src = term_peek(H, t);
  for (u32 j = 0; j < n; j += 1) {
    out[j] = H[src + j];
  }
  if (!term_rfc(t)) {
    return src;
  }
  DEV u32* c = a32_at(H, term_loc(t));
  if ((a32_load(c) & RFC_CNT) == 1) {
    a32_acq(c);
    heap_free(e, 0, term_loc(t));
    return src;
  }
  span_fade(e, t, src, n);
  return 0;
}

INLINE Term term_word(Env e, Term w) {
  u32 x = 0;
  Term t = w;
  for (u32 i = 0; i < 32 && term_aux(t) == CID_WCon; i += 1) {
    u64 l = term_peek(e.mem, t);
    x |= (u32)(e.mem[l] & 1) << i;
    t = e.mem[l + 1];
  }
  term_sink(e, w);
  return x;
}

// Blk
// ===

// A block owns one allocation in its class (an ARR 2^c Terms, a BUF 2^c
// u32). Matching ANode is blk_half twice (the high call frees the source).

#define BLK_ALLOC(n, w) \
  u64 n = heap_alloc(e, w); \
  if (err_seen(e.mem)) { \
    return term_blk(0, 0, n); \
  }

INLINE DEV u32a* blk_ptr(DEV u64* H, u64 loc, u32 i) {
  return (DEV u32a*)(H + loc) + i;
}

INLINE Term blk_read(DEV u64* H, bool arr, u64 loc, u32 i) {
  if (arr) {
    return H[loc + i];
  }
  return (u64)*blk_ptr(H, loc, i);
}

INLINE void blk_write(DEV u64* H, bool arr, u64 loc, u32 i, Term v) {
  if (arr) {
    H[loc + i] = v;
  } else {
    *blk_ptr(H, loc, i) = (u32)v;
  }
}

INLINE u32 blk_at(Term a, u64 i, u32 lgs) {
  return ((u32)i & (u32)((1ull << (blk_cls(a) - lgs)) - 1)) << lgs;
}

INLINE Term blk_keep(Env e, u64 at) {
  Term w = e.mem[at];
  Term v = term_keep(e, w, 1);
  if (v != w) {
    e.mem[at] = v;
  }
  return v;
}

INLINE void blk_fill(Env e, u64 dst, u64 src, u64 n, bool keep) {
  for (u64 j = 0; j < n; j += 1) {
    e.mem[dst + j] = keep ? blk_keep(e, src + j) : e.mem[src + j];
  }
}

INLINE void blk_free(Env e, Term t) {
  blk_shr(t) ? term_drop(e, t) : heap_free(e, blk_span(t), term_loc(t));
}

OUTLINE Term blk_copy(Env e, Term a) {
  bool arr = term_tag(a) == TAG_ARR;
  u32 cls = blk_span(a);
  BLK_ALLOC(dst, cls)
  blk_fill(e, dst, blk_loc(e.mem, a), 1ull << cls, arr);
  return term_blk(arr, blk_cls(a), dst);
}

INLINE Term blk_node(Env e, Term l, Term r) {
  DEV u64* H = e.mem;
  bool arr = term_tag(l) == TAG_ARR;
  u32 c = blk_cls(l);
  if (c != blk_cls(r) || c + 1 >= NCLS_ALL) {
    err_post(H, ERR_TAGS);
    return l;
  }
  u64 pl = blk_loc(H, l);
  u64 pr = blk_loc(H, r);
  BLK_ALLOC(n, arr ? c + 1 : c)
  if (!arr && c == 0) {
    H[n] = (u64)*blk_ptr(H, pl, 0) | ((u64)*blk_ptr(H, pr, 0) << 32);
  } else {
    u64 cw = 1ull << blk_span(l);
    blk_fill(e, n, pl, cw, arr && blk_shr(l));
    blk_fill(e, n + cw, pr, cw, arr && blk_shr(r));
  }
  blk_free(e, l);
  blk_free(e, r);
  return term_blk(arr, c + 1, n);
}

INLINE Term blk_half(Env e, Term a, u32 hi) {
  DEV u64* H = e.mem;
  bool arr = term_tag(a) == TAG_ARR;
  u32 c = blk_cls(a);
  if (c == 0) {
    err_post(H, ERR_TAGS);
    return a;
  }
  c -= 1;
  u32 cw = blk_wcls(arr, c);
  u64 src = blk_loc(H, a);
  BLK_ALLOC(n, cw)
  if (!arr && c == 0) {
    H[n] = (u64)*blk_ptr(H, src, hi);
  } else {
    blk_fill(e, n, src + ((u64)hi << cw), 1ull << cw, arr && blk_shr(a));
  }
  if (hi) {
    blk_free(e, a);
  }
  return term_blk(arr, c, n);
}

INLINE Term blk_new(Env e, bool arr, u64 d, u32 lgs, u32 n, THR Term* v) {
  DEV u64* H = e.mem;
  if (d + lgs > 31) {
    err_post(H, ERR_ARRS);
    d = 0;
  }
  u32 c = (u32)d + lgs;
  BLK_ALLOC(l, blk_wcls(arr, c))
  for (u32 j = 0; arr && d > 0 && j < n; j += 1) {
    if (d >= 24 && !term_triv(v[j])) {
      err_post(H, ERR_CNTS);
    }
    v[j] = term_keep(e, v[j], (1u << d) - 1);
  }
  for (u64 i = 0; i < (1ull << c); i += 1) {
    blk_write(H, arr, l, (u32)i, i % (1u << lgs) < n ? v[i % (1u << lgs)] : 0);
  }
  return term_blk(arr, c, l);
}

// Ring
// ====

#define ring_word(H, r, w) ((H) + RING_OFF + (w) * LANES + (r))
#define ring_slot(H, r, p) ring_word(H, r, (p) & (RING_LEN - 1))
#define ring_get(H, r)     ((DEV u32*)ring_word(H, r, RING_LEN))
#define ring_put(H, r)     ((DEV u32*)ring_word(H, r, RING_LEN + 1))
#define ring_held(H, r)    (ring_put(H, r) + 1)

INLINE u32 ring_lap(u32 pos) {
  return ~(u32)(pos / RING_LEN) & 1;
}

INLINE void ring_push(DEV u64* H, u32 r, Term tsk) {
  u32 pos = a32_add(ring_put(H, r), 1);
  if (pos - a32_load(ring_get(H, r)) >= RING_LEN) {
    err_post(H, ERR_RING);
    return;
  }
  DEV u32* lo = (DEV u32*)ring_slot(H, r, pos);
  a32_store(lo, (u32)tsk);
  a32_store_rel(lo + 1, (u32)(tsk >> 32) | (ring_lap(pos) << 31));
}

INLINE u32 ring_flip(u32 i) {
  return (i % CUBE_T << CUBE_LOG) + i / CUBE_T;
}

// A turn's five dispatches (x, y, z) sit at H_GROUPS, before H_ROOT_DONE.
typedef char turn_fits[H_GROUPS + 8 <= H_ROOT_DONE ? 1 : -1];

#define TURN_ROWS(at) ((at) % 4 == 0 ? 1 : CUBE_G)

INLINE u32 turn_groups(u64 f, u32 at) {
  bool run = f != 0 && (at == 2 ? f >= CUBE_T : at == 1 ? f < LANES
    : at == 4 || f < CUBE_T);
  return run ? TURN_ROWS(at) : 0;
}

INLINE void turn_set(DEV u64* H, u64 f) {
  DEV u32* g = (DEV u32*)(H + H_GROUPS);
  H[H_FRONT] = f;
  for (u32 i = 0; i < 15; i += 1) {
    g[i] = i % 3 != 0 ? 1 : turn_groups(f, i / 3);
  }
}

#define ring_pick(b, s, c) ((b) + (s) * (a32_add(c, 1) & (CUBE_T - 1)))

// Task
// ====

INLINE u64 task_node(Env e, u32 fid, Term cont, u32 idx, u32 rem) {
  u32 ar  = fid_arity(fid);
  u64 loc = heap_alloc(e, cls_fit(ar + 2));
  for (u32 i = 0; rem && i < ar; i += 1) {
    e.mem[loc + i] = TERM_HOLE;
  }
  e.mem[loc + ar]     = cont;
  e.mem[loc + ar + 1] = ((u64)idx << 32) | rem;
  return loc;
}

INLINE u64 task_tail(Term t) {
  return term_loc(t) + fid_arity((u32)term_aux(t));
}

INLINE Term task_deliver(DEV u64* H, Term cont, u32 idx, THR Term* v, u32 n) {
  u64 at = cont == TERM_HOLE ? H_ROOT_WORD : term_loc(cont) + idx;
  for (u32 j = 0; j < WL_RESW; j += 1) {
    if (j < n) {
      H[at + j] = v[j];
    }
  }
  if (cont == TERM_HOLE) {
    a32_store_rel(a32_at(H, H_ROOT_DONE), n + 1);
    return 0;
  }
  DEV u32* c = a32_at(H, task_tail(cont) + 1);
  if (a32_sub_rel(c, 1) == 1) {
    a32_acq(c);
    return cont;
  }
  return 0;
}

INLINE void task_deal(DEV u64* H, Term join, u32 base, u32 stride, TG u32* cur) {
  u64 loc = term_loc(join);
  u32 ar  = fid_arity((u32)term_aux(join));
  u32 g   = 0;
  if (stride == 0) {
    g = a32_add(a32_at(H, H_CURSOR), (u32)H[loc + ar + 1]);
  }
  for (u32 i = 0; i < ar; i += 1) {
    Term k = H[loc + i];
    if (term_tag(k) == TAG_TSK) {
      H[loc + i] = TERM_HOLE;
      ring_push(H, stride != 0 ? ring_pick(base, stride, cur)
        : ring_flip(g & (u32)(LANES - 1)), k);
      g += 1;
    }
  }
}

// Root
// ====

INLINE bool root_done(DEV u64* H) {
  return a32_load_acq(a32_at(H, H_ROOT_DONE)) != 0;
}

static u32 root_take(DEV u64* H, THR Term* v) {
  u32 n = a32_load_acq(a32_at(H, H_ROOT_DONE)) - 1;
  for (u32 j = 0; j < n; j += 1) {
    v[j] = H[H_ROOT_WORD + j];
  }
  a32_store(a32_at(H, H_ROOT_DONE), 0);
  return n;
}

// Spins
// =====

CONSTV u64 STAT_IMG[] = { term_pak(CID_Telomare_PEnd, 0), 0, term_pak(CID____Spec_Atom, 0), term_pak(CID_Telomare_Zap, 0), 1ull, 0, term_ctr(CID_Telomare_W, STAT_OFF + 4), term_ctr(CID_Telomare_W, STAT_OFF + 1), 0, term_ctr(CID_Telomare_W, STAT_OFF + 1), term_ctr(CID_Telomare_W, STAT_OFF + 4), 32ull, term_pak(CID_SNil, 0), 109ull, term_pak(CID_SNil, 0), 111ull, term_ctr(CID_SCon, STAT_OFF + 13), 116ull, term_ctr(CID_SCon, STAT_OFF + 15), 97ull, term_ctr(CID_SCon, STAT_OFF + 17), 114ull, term_pak(CID_SNil, 0), 105ull, term_ctr(CID_SCon, STAT_OFF + 21), 97ull, term_ctr(CID_SCon, STAT_OFF + 23), 112ull, term_ctr(CID_SCon, STAT_OFF + 25), 53ull, term_pak(CID_SNil, 0), 53ull, term_ctr(CID_SCon, STAT_OFF + 29), 54ull, term_ctr(CID_SCon, STAT_OFF + 31), 48ull, term_ctr(CID_SCon, STAT_OFF + 33), 49ull, term_ctr(CID_SCon, STAT_OFF + 35), 55ull, term_ctr(CID_SCon, STAT_OFF + 37), 54ull, term_ctr(CID_SCon, STAT_OFF + 39), 55ull, term_ctr(CID_SCon, STAT_OFF + 41), 57ull, term_ctr(CID_SCon, STAT_OFF + 43), 52ull, term_ctr(CID_SCon, STAT_OFF + 45), 55ull, term_ctr(CID_SCon, STAT_OFF + 47), 52ull, term_ctr(CID_SCon, STAT_OFF + 49), 49ull, term_ctr(CID_SCon, STAT_OFF + 51), 56ull, term_ctr(CID_SCon, STAT_OFF + 53), 50ull, term_ctr(CID_SCon, STAT_OFF + 55), 48ull, term_pak(CID_SNil, 0), term_pak(CID____Spec_Left, 0), term_pak(CID____Spec_Left, 0), term_pak(CID____Spec_Right, 0), term_pak(CID____Spec_Drop, 0), term_ctr(CID____Spec_Then, STAT_OFF + 61), term_ctr(CID____Spec_Both, STAT_OFF + 63), term_pak(CID____Spec_Left, 0), term_ctr(CID____Spec_Both, STAT_OFF + 65), term_pak(CID____Spec_Same, 0), term_pak(CID____Spec_Same, 0), term_pak(CID____Spec_Drop, 0), 119ull, term_ctr(CID_SCon, STAT_OFF + 11), 111ull, term_ctr(CID_SCon, STAT_OFF + 72), 104ull, term_ctr(CID_SCon, STAT_OFF + 74), 115ull, term_ctr(CID_SCon, STAT_OFF + 76), 32ull, term_ctr(CID_SCon, STAT_OFF + 78), 115ull, term_ctr(CID_SCon, STAT_OFF + 11), 109ull, term_ctr(CID_SCon, STAT_OFF + 82), 101ull, term_ctr(CID_SCon, STAT_OFF + 11), 99ull, term_ctr(CID_SCon, STAT_OFF + 86), 97ull, term_ctr(CID_SCon, STAT_OFF + 88), 112ull, term_ctr(CID_SCon, STAT_OFF + 90), 115ull, term_ctr(CID_SCon, STAT_OFF + 92), 32ull, term_ctr(CID_SCon, STAT_OFF + 94), 109ull, term_ctr(CID_SCon, STAT_OFF + 86), 105ull, term_ctr(CID_SCon, STAT_OFF + 98), 116ull, term_ctr(CID_SCon, STAT_OFF + 100), 32ull, term_ctr(CID_SCon, STAT_OFF + 102), 122ull, term_ctr(CID_SCon, STAT_OFF + 86), 105ull, term_ctr(CID_SCon, STAT_OFF + 106), 115ull, term_ctr(CID_SCon, STAT_OFF + 108), term_pak(CID____Spec_Same, 0), term_pak(CID____Spec_Left, 0), term_pak(CID____Spec_Same, 0), term_pak(CID____Spec_Same, 0), term_pak(CID____Spec_Same, 0), term_pak(CID____Spec_Right, 0), term_pak(CID____Spec_Left, 0), term_pak(CID____Spec_Left, 0), term_ctr(CID____Spec_Both, STAT_OFF + 65), term_ctr(CID____Spec_Both, STAT_OFF + 117), 109ull, term_ctr(CID_SCon, STAT_OFF + 11), 117ull, term_ctr(CID_SCon, STAT_OFF + 122), 115ull, term_ctr(CID_SCon, STAT_OFF + 124), 32ull, term_ctr(CID_SCon, STAT_OFF + 84), 108ull, term_ctr(CID_SCon, STAT_OFF + 128), 97ull, term_ctr(CID_SCon, STAT_OFF + 130), 116ull, term_ctr(CID_SCon, STAT_OFF + 132), 111ull, term_ctr(CID_SCon, STAT_OFF + 134), 116ull, term_ctr(CID_SCon, STAT_OFF + 136), 62ull, term_pak(CID_SNil, 0), 109ull, term_ctr(CID_SCon, STAT_OFF + 140), 60ull, term_ctr(CID_SCon, STAT_OFF + 142), 32ull, term_ctr(CID_SCon, STAT_OFF + 144), 62ull, term_ctr(CID_SCon, STAT_OFF + 146), 107ull, term_ctr(CID_SCon, STAT_OFF + 148), 60ull, term_ctr(CID_SCon, STAT_OFF + 150), 32ull, term_ctr(CID_SCon, STAT_OFF + 152), 62ull, term_ctr(CID_SCon, STAT_OFF + 154), 103ull, term_ctr(CID_SCon, STAT_OFF + 156), 110ull, term_ctr(CID_SCon, STAT_OFF + 158), 111ull, term_ctr(CID_SCon, STAT_OFF + 160), 112ull, term_ctr(CID_SCon, STAT_OFF + 162), 124ull, term_ctr(CID_SCon, STAT_OFF + 164), 108ull, term_ctr(CID_SCon, STAT_OFF + 166), 98ull, term_ctr(CID_SCon, STAT_OFF + 168), 100ull, term_ctr(CID_SCon, STAT_OFF + 170), 124ull, term_ctr(CID_SCon, STAT_OFF + 172), 112ull, term_ctr(CID_SCon, STAT_OFF + 174), 117ull, term_ctr(CID_SCon, STAT_OFF + 176), 100ull, term_ctr(CID_SCon, STAT_OFF + 178), 124ull, term_ctr(CID_SCon, STAT_OFF + 180), 112ull, term_ctr(CID_SCon, STAT_OFF + 182), 97ull, term_ctr(CID_SCon, STAT_OFF + 184), 109ull, term_ctr(CID_SCon, STAT_OFF + 186), 124ull, term_ctr(CID_SCon, STAT_OFF + 188), 100ull, term_ctr(CID_SCon, STAT_OFF + 190), 100ull, term_ctr(CID_SCon, STAT_OFF + 192), 97ull, term_ctr(CID_SCon, STAT_OFF + 194), 124ull, term_ctr(CID_SCon, STAT_OFF + 196), 110ull, term_ctr(CID_SCon, STAT_OFF + 198), 119ull, term_ctr(CID_SCon, STAT_OFF + 200), 111ull, term_ctr(CID_SCon, STAT_OFF + 202), 100ull, term_ctr(CID_SCon, STAT_OFF + 204), 124ull, term_ctr(CID_SCon, STAT_OFF + 206), 112ull, term_ctr(CID_SCon, STAT_OFF + 208), 117ull, term_ctr(CID_SCon, STAT_OFF + 210), 60ull, term_ctr(CID_SCon, STAT_OFF + 212), 32ull, term_ctr(CID_SCon, STAT_OFF + 214), 62ull, term_ctr(CID_SCon, STAT_OFF + 216), 100ull, term_ctr(CID_SCon, STAT_OFF + 218), 110ull, term_ctr(CID_SCon, STAT_OFF + 220), 117ull, term_ctr(CID_SCon, STAT_OFF + 222), 111ull, term_ctr(CID_SCon, STAT_OFF + 224), 98ull, term_ctr(CID_SCon, STAT_OFF + 226), 124ull, term_ctr(CID_SCon, STAT_OFF + 228), 117ull, term_ctr(CID_SCon, STAT_OFF + 230), 112ull, term_ctr(CID_SCon, STAT_OFF + 232), 103ull, term_ctr(CID_SCon, STAT_OFF + 234), 124ull, term_ctr(CID_SCon, STAT_OFF + 236), 121ull, term_ctr(CID_SCon, STAT_OFF + 238), 110ull, term_ctr(CID_SCon, STAT_OFF + 240), 97ull, term_ctr(CID_SCon, STAT_OFF + 242), 109ull, term_ctr(CID_SCon, STAT_OFF + 244), 124ull, term_ctr(CID_SCon, STAT_OFF + 246), 101ull, term_ctr(CID_SCon, STAT_OFF + 248), 110ull, term_ctr(CID_SCon, STAT_OFF + 250), 111ull, term_ctr(CID_SCon, STAT_OFF + 252), 60ull, term_ctr(CID_SCon, STAT_OFF + 254), 32ull, term_ctr(CID_SCon, STAT_OFF + 256), 104ull, term_ctr(CID_SCon, STAT_OFF + 258), 99ull, term_ctr(CID_SCon, STAT_OFF + 260), 110ull, term_ctr(CID_SCon, STAT_OFF + 262), 101ull, term_ctr(CID_SCon, STAT_OFF + 264), 98ull, term_ctr(CID_SCon, STAT_OFF + 266), 32ull, term_ctr(CID_SCon, STAT_OFF + 268), 58ull, term_ctr(CID_SCon, STAT_OFF + 270), 101ull, term_ctr(CID_SCon, STAT_OFF + 272), 103ull, term_ctr(CID_SCon, STAT_OFF + 274), 97ull, term_ctr(CID_SCon, STAT_OFF + 276), 115ull, term_ctr(CID_SCon, STAT_OFF + 278), 117ull, term_ctr(CID_SCon, STAT_OFF + 280) };

INLINE Term spin_0(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _rs_1 = r0;
  WL_SPIN
    if (term_aux(_rs_1) == CID_Nil) {
      o[0] = term_pak(CID____Spec_Atom, 0);
    } else {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _rs_1, 2, _fb_0);
      Term _f_0 = _fb_0[0];
      Term _f_1 = _fb_0[1];
      term_sink(e, _f_1);
      o[0] = _f_0;
      spare_free(e, cls_fit(2), _sp_0);
    }
  break;
  }
  return 1;
}

INLINE Term spin_1(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _rs_2 = r0;
  WL_SPIN
    if (term_aux(_rs_2) == CID_Nil) {
      o[0] = term_pak(CID_Nil, 0);
    } else {
      Term _fb_4[2];
      u64 _sp_4 = ctr_take(e, _rs_2, 2, _fb_4);
      Term _f_8 = _fb_4[0];
      Term _f_9 = _fb_4[1];
      term_sink(e, _f_8);
      o[0] = _f_9;
      spare_free(e, cls_fit(2), _sp_4);
    }
  break;
  }
  return 1;
}

INLINE Term spin_2(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _vs_1 = r0;
  WL_SPIN
    if (term_aux(_vs_1) == CID_Con) {
      Term _fb_7[2];
      u64 _sp_7 = ctr_take(e, _vs_1, 2, _fb_7);
      Term _f_13 = _fb_7[0];
      Term _f_14 = _fb_7[1];
      if (term_aux(_f_14) == CID_Con) {
        Term _fb_8[2];
        u64 _sp_8 = ctr_take(e, _f_14, 2, _fb_8);
        Term _f_15 = _fb_8[0];
        Term _f_16 = _fb_8[1];
        u64 _nd_7 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_7 + 0] = rfc_seal(e, _f_15);
        e.mem[_nd_7 + 1] = rfc_seal(e, _f_13);
        u64 _nd_8 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_8 + 0] = rfc_seal(e, term_ctr(CID____Spec_Pair, _nd_7));
        e.mem[_nd_8 + 1] = rfc_seal(e, _f_16);
        o[0] = term_ctr(CID_Con, _nd_8);
      } else {
        u64 _nd_9 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_9 + 0] = rfc_seal(e, _f_13);
        e.mem[_nd_9 + 1] = rfc_seal(e, _f_14);
        o[0] = term_ctr(CID_Con, _nd_9);
      }
    } else {
      o[0] = _vs_1;
    }
  break;
  }
  return 1;
}

INLINE Term spin_3(Env e, THR Term* o, u32 r0, u32 r1, u32 r2) {
  u32 wpoll = 0;
  u32 _c_0 = r0;
  u32 _a_1 = r1;
  u32 _b_1 = r2;
  WL_SPIN
    if (_c_0 == 0) {
      o[0] = _b_1;
    } else {
      o[0] = _a_1;
    }
  break;
  }
  return 1;
}

INLINE Term spin_4(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _r_0 = r0;
  Term _f_2 = r1;
  WL_SPIN
    if (term_aux(_f_2) == CID_Telomare_Zap) {
      o[0] = _r_0;
    } else if (term_aux(_f_2) == CID_Telomare_Get) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _f_2, 1, _fb_0);
      Term _f_3 = _fb_0[0];
      term_sink(e, _f_3);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_0);
    } else if (term_aux(_f_2) == CID_Telomare_On) {
      Term _fb_1[2];
      u64 _sp_1 = ctr_take(e, _f_2, 2, _fb_1);
      Term _f_4 = _fb_1[0];
      Term _f_5 = _fb_1[1];
      term_sink(e, _f_4);
      term_sink(e, _f_5);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_1);
    } else if (term_aux(_f_2) == CID_Telomare_Seq) {
      Term _fb_2[2];
      u64 _sp_2 = ctr_take(e, _f_2, 2, _fb_2);
      Term _f_6 = _fb_2[0];
      Term _f_7 = _fb_2[1];
      term_sink(e, _f_6);
      term_sink(e, _f_7);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_2);
    } else if (term_aux(_f_2) == CID_Telomare_Dup) {
      Term _fb_3[2];
      u64 _sp_3 = ctr_take(e, _f_2, 2, _fb_3);
      Term _f_8 = _fb_3[0];
      Term _f_9 = _fb_3[1];
      term_sink(e, _f_8);
      term_sink(e, _f_9);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_3);
    } else if (term_aux(_f_2) == CID_Telomare_Par) {
      Term _fb_4[2];
      u64 _sp_4 = ctr_take(e, _f_2, 2, _fb_4);
      Term _f_10 = _fb_4[0];
      Term _f_11 = _fb_4[1];
      term_sink(e, _f_10);
      term_sink(e, _f_11);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_4);
    } else if (term_aux(_f_2) == CID_Telomare_Swp) {
      Term _fb_5[2];
      u64 _sp_5 = ctr_take(e, _f_2, 2, _fb_5);
      Term _f_12 = _fb_5[0];
      Term _f_13 = _fb_5[1];
      term_sink(e, _f_12);
      term_sink(e, _f_13);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_5);
    } else if (term_aux(_f_2) == CID_Telomare_KR) {
      Term _fb_6[1];
      u64 _sp_6 = ctr_take(e, _f_2, 1, _fb_6);
      Term _f_14 = _fb_6[0];
      term_sink(e, _f_14);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_6);
    } else if (term_aux(_f_2) == CID_Telomare_KL) {
      Term _fb_7[1];
      u64 _sp_7 = ctr_take(e, _f_2, 1, _fb_7);
      Term _f_15 = _fb_7[0];
      term_sink(e, _f_15);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_7);
    } else if (term_aux(_f_2) == CID_Telomare_Sel) {
      Term _fb_8[2];
      u64 _sp_8 = ctr_take(e, _f_2, 2, _fb_8);
      Term _f_16 = _fb_8[0];
      Term _f_17 = _fb_8[1];
      term_sink(e, _f_16);
      term_sink(e, _f_17);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_8);
    } else if (term_aux(_f_2) == CID_Telomare_Tst) {
      Term _fb_9[2];
      u64 _sp_9 = ctr_take(e, _f_2, 2, _fb_9);
      Term _f_18 = _fb_9[0];
      Term _f_19 = _fb_9[1];
      term_sink(e, _f_18);
      term_sink(e, _f_19);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_9);
    } else if (term_aux(_f_2) == CID_Telomare_Alt) {
      Term _fb_10[2];
      u64 _sp_10 = ctr_take(e, _f_2, 2, _fb_10);
      Term _f_20 = _fb_10[0];
      Term _f_21 = _fb_10[1];
      term_sink(e, _f_20);
      term_sink(e, _f_21);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_10);
    } else if (term_aux(_f_2) == CID_Telomare_Opt) {
      Term _fb_11[1];
      u64 _sp_11 = ctr_take(e, _f_2, 1, _fb_11);
      Term _f_22 = _fb_11[0];
      term_sink(e, _f_22);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_11);
    } else if (term_aux(_f_2) == CID_Telomare_Opn) {
      Term _fb_12[1];
      u64 _sp_12 = ctr_take(e, _f_2, 1, _fb_12);
      Term _f_23 = _fb_12[0];
      term_sink(e, _f_23);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_12);
    } else if (term_aux(_f_2) == CID_Telomare_Rep) {
      Term _fb_13[1];
      u64 _sp_13 = ctr_take(e, _f_2, 1, _fb_13);
      Term _f_24 = _fb_13[0];
      term_sink(e, _f_24);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_13);
    } else if (term_aux(_f_2) == CID_Telomare_TwW) {
      Term _fb_14[2];
      u64 _sp_14 = ctr_take(e, _f_2, 2, _fb_14);
      Term _f_25 = _fb_14[0];
      Term _f_26 = _fb_14[1];
      term_sink(e, _f_25);
      term_sink(e, _f_26);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_14);
    } else if (term_aux(_f_2) == CID_Telomare_TwU) {
      Term _fb_15[2];
      u64 _sp_15 = ctr_take(e, _f_2, 2, _fb_15);
      Term _f_27 = _fb_15[0];
      Term _f_28 = _fb_15[1];
      term_sink(e, _f_27);
      term_sink(e, _f_28);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_15);
    } else if (term_aux(_f_2) == CID_Telomare_TwGW) {
      Term _fb_16[2];
      u64 _sp_16 = ctr_take(e, _f_2, 2, _fb_16);
      Term _f_29 = _fb_16[0];
      Term _f_30 = _fb_16[1];
      term_sink(e, _f_29);
      term_sink(e, _f_30);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_16);
    } else {
      Term _fb_17[2];
      u64 _sp_17 = ctr_take(e, _f_2, 2, _fb_17);
      Term _f_31 = _fb_17[0];
      Term _f_32 = _fb_17[1];
      term_sink(e, _f_31);
      term_sink(e, _f_32);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_17);
    }
  break;
  }
  return 1;
}

INLINE Term spin_5(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _r_1 = r0;
  Term _m_2 = r1;
  WL_SPIN
    if (term_aux(_m_2) == CID_Telomare_PRun) {
      o[0] = _r_1;
    } else if (term_aux(_m_2) == CID_Telomare_PWalk1) {
      Term _fb_18[1];
      u64 _sp_18 = ctr_take(e, _m_2, 1, _fb_18);
      Term _f_33 = _fb_18[0];
      term_sink(e, _f_33);
      o[0] = _r_1;
      spare_free(e, cls_fit(1), _sp_18);
    } else if (term_aux(_m_2) == CID_Telomare_PWalk2) {
      Term _fb_19[2];
      u64 _sp_19 = ctr_take(e, _m_2, 2, _fb_19);
      Term _f_34 = _fb_19[0];
      Term _f_35 = _fb_19[1];
      term_sink(e, _f_34);
      term_sink(e, _f_35);
      o[0] = _r_1;
      spare_free(e, cls_fit(2), _sp_19);
    } else {
      Term _fb_20[2];
      u64 _sp_20 = ctr_take(e, _m_2, 2, _fb_20);
      Term _f_36 = _fb_20[0];
      Term _f_37 = _fb_20[1];
      term_sink(e, _f_36);
      term_sink(e, _f_37);
      o[0] = _r_1;
      spare_free(e, cls_fit(2), _sp_20);
    }
  break;
  }
  return 1;
}

INLINE Term spin_6(Env e, THR Term* o, Term r0, Term r1, Term r2, Term r3) {
  u32 wpoll = 0;
  Term _n_0 = r0;
  Term _ws_0 = r1;
  Term _rs_1 = r2;
  Term _vs_0 = r3;
  WL_SPIN
    if (_n_0 == 0) {
      term_sink(e, _ws_0);
      term_sink(e, _rs_1);
      Term _o_2[1];
      if (spin_0(e, _o_2, _vs_0) == 0) {
        return 0;
      }
      o[0] = _o_2[0];
    } else {
      Term _k_0 = (_n_0 - 1);
      if (term_aux(_ws_0) == CID_Nil) {
        term_sink(e, _rs_1);
        Term _o_3[1];
        if (spin_0(e, _o_3, _vs_0) == 0) {
          return 0;
        }
        o[0] = _o_3[0];
      } else {
        Term _fb_22[2];
        u64 _sp_22 = ctr_take(e, _ws_0, 2, _fb_22);
        Term _f_42 = _fb_22[0];
        Term _f_43 = _fb_22[1];
        u32 _o_4 = 0;
        Term _o_5 = 0;
        if (term_aux(_f_42) == CID_Gpu_W) {
          _o_4 = 0;
          Term _fb_23[1];
          u64 _sp_23 = ctr_take(e, _f_42, 1, _fb_23);
          Term _f_44 = _fb_23[0];
          spare_free(e, cls_fit(1), _sp_23);
          _o_5 = _f_44;
        } else {
          _o_4 = 1;
        }
        if (_o_4 == 0) {
          if (term_aux(_o_5) == CID_Gpu_JLeaf) {
            Term _fb_24[3];
            u64 _sp_24 = ctr_take(e, _o_5, 3, _fb_24);
            Term _f_45 = _fb_24[0];
            Term _f_46 = _fb_24[1];
            u32 _f_47 = _fb_24[2];
            term_sink(e, _f_45);
            term_sink(e, _f_46);
            Term _v_1 = 0;
            _rs_1 = term_keep(e, _rs_1, 1);
            Term _o_6[1];
            if (spin_1(e, _o_6, _rs_1) == 0) {
              return 0;
            }
            _v_1 = _o_6[0];
            Term _v_2 = 0;
            Term _o_7[1];
            if (spin_0(e, _o_7, _rs_1) == 0) {
              return 0;
            }
            _v_2 = _o_7[0];
            u64 _nd_3 = _sp_22 >= HEAP_OFF ? _sp_22 : heap_alloc(e, cls_fit(2));
            e.mem[_nd_3 + 0] = rfc_seal(e, _v_2);
            e.mem[_nd_3 + 1] = rfc_seal(e, _vs_0);
            spare_free(e, cls_fit(3), _sp_24);
            r0 = _k_0;
            r1 = _f_43;
            r2 = _v_1;
            r3 = term_ctr(CID_Con, _nd_3);
            _n_0 = r0;
            _ws_0 = r1;
            _rs_1 = r2;
            _vs_0 = r3;
            WL_AGAIN(spin_6);
          } else if (term_aux(_o_5) == CID_Gpu_JPair) {
            Term _fb_25[2];
            u64 _sp_25 = ctr_take(e, _o_5, 2, _fb_25);
            Term _f_48 = _fb_25[0];
            Term _f_49 = _fb_25[1];
            u64 _nd_4 = heap_alloc(e, cls_fit(1));
            e.mem[_nd_4 + 0] = rfc_seal(e, _f_48);
            u64 _nd_5 = heap_alloc(e, cls_fit(1));
            e.mem[_nd_5 + 0] = rfc_seal(e, _f_49);
            u64 _nd_6 = _sp_22 >= HEAP_OFF ? _sp_22 : heap_alloc(e, cls_fit(2));
            e.mem[_nd_6 + 0] = rfc_seal(e, term_pak(CID_Gpu_B, 0));
            e.mem[_nd_6 + 1] = rfc_seal(e, _f_43);
            u64 _nd_7 = _sp_25 >= HEAP_OFF ? _sp_25 : heap_alloc(e, cls_fit(2));
            e.mem[_nd_7 + 0] = rfc_seal(e, term_ctr(CID_Gpu_W, _nd_5));
            e.mem[_nd_7 + 1] = rfc_seal(e, term_ctr(CID_Con, _nd_6));
            u64 _nd_8 = heap_alloc(e, cls_fit(2));
            e.mem[_nd_8 + 0] = rfc_seal(e, term_ctr(CID_Gpu_W, _nd_4));
            e.mem[_nd_8 + 1] = rfc_seal(e, term_ctr(CID_Con, _nd_7));
            r0 = _k_0;
            r1 = term_ctr(CID_Con, _nd_8);
            r2 = _rs_1;
            r3 = _vs_0;
            _n_0 = r0;
            _ws_0 = r1;
            _rs_1 = r2;
            _vs_0 = r3;
            WL_AGAIN(spin_6);
          } else {
            Term _fb_26[1];
            u64 _sp_26 = ctr_take(e, _o_5, 1, _fb_26);
            Term _f_50 = _fb_26[0];
            u64 _nd_9 = _sp_22 >= HEAP_OFF ? _sp_22 : heap_alloc(e, cls_fit(2));
            e.mem[_nd_9 + 0] = rfc_seal(e, _f_50);
            e.mem[_nd_9 + 1] = rfc_seal(e, _vs_0);
            spare_free(e, cls_fit(1), _sp_26);
            r0 = _k_0;
            r1 = _f_43;
            r2 = _rs_1;
            r3 = term_ctr(CID_Con, _nd_9);
            _n_0 = r0;
            _ws_0 = r1;
            _rs_1 = r2;
            _vs_0 = r3;
            WL_AGAIN(spin_6);
          }
        } else {
          Term _v_3 = 0;
          Term _o_8[1];
          if (spin_2(e, _o_8, _vs_0) == 0) {
            return 0;
          }
          _v_3 = _o_8[0];
          spare_free(e, cls_fit(2), _sp_22);
          r0 = _k_0;
          r1 = _f_43;
          r2 = _rs_1;
          r3 = _v_3;
          _n_0 = r0;
          _ws_0 = r1;
          _rs_1 = r2;
          _vs_0 = r3;
          WL_AGAIN(spin_6);
        }
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_7(Env e, THR Term* o, u32 r0, u32 r1) {
  u32 wpoll = 0;
  u32 _a_1 = r0;
  u32 _b_0 = r1;
  WL_SPIN
    u32 _x_0 = ((_a_1 >> 0) & 1);
    u32 _x_1 = ((_a_1 >> 1) & 1);
    u32 _x_2 = ((_a_1 >> 2) & 1);
    u32 _x_3 = ((_a_1 >> 3) & 1);
    u32 _x_4 = ((_a_1 >> 4) & 1);
    u32 _x_5 = ((_a_1 >> 5) & 1);
    u32 _x_6 = ((_a_1 >> 6) & 1);
    u32 _x_7 = ((_a_1 >> 7) & 1);
    u32 _x_8 = ((_a_1 >> 8) & 1);
    u32 _x_9 = ((_a_1 >> 9) & 1);
    u32 _x_10 = ((_a_1 >> 10) & 1);
    u32 _x_11 = ((_a_1 >> 11) & 1);
    u32 _x_12 = ((_a_1 >> 12) & 1);
    u32 _x_13 = ((_a_1 >> 13) & 1);
    u32 _x_14 = ((_a_1 >> 14) & 1);
    u32 _x_15 = ((_a_1 >> 15) & 1);
    u32 _x_16 = ((_a_1 >> 16) & 1);
    u32 _x_17 = ((_a_1 >> 17) & 1);
    u32 _x_18 = ((_a_1 >> 18) & 1);
    u32 _x_19 = ((_a_1 >> 19) & 1);
    u32 _x_20 = ((_a_1 >> 20) & 1);
    u32 _x_21 = ((_a_1 >> 21) & 1);
    u32 _x_22 = ((_a_1 >> 22) & 1);
    u32 _x_23 = ((_a_1 >> 23) & 1);
    u32 _x_24 = ((_a_1 >> 24) & 1);
    u32 _x_25 = ((_a_1 >> 25) & 1);
    u32 _x_26 = ((_a_1 >> 26) & 1);
    u32 _x_27 = ((_a_1 >> 27) & 1);
    u32 _x_28 = ((_a_1 >> 28) & 1);
    u32 _x_29 = ((_a_1 >> 29) & 1);
    u32 _x_30 = ((_a_1 >> 30) & 1);
    u32 _x_31 = ((_a_1 >> 31) & 1);
    u32 _y_0 = ((_b_0 >> 0) & 1);
    u32 _y_1 = ((_b_0 >> 1) & 1);
    u32 _y_2 = ((_b_0 >> 2) & 1);
    u32 _y_3 = ((_b_0 >> 3) & 1);
    u32 _y_4 = ((_b_0 >> 4) & 1);
    u32 _y_5 = ((_b_0 >> 5) & 1);
    u32 _y_6 = ((_b_0 >> 6) & 1);
    u32 _y_7 = ((_b_0 >> 7) & 1);
    u32 _y_8 = ((_b_0 >> 8) & 1);
    u32 _y_9 = ((_b_0 >> 9) & 1);
    u32 _y_10 = ((_b_0 >> 10) & 1);
    u32 _y_11 = ((_b_0 >> 11) & 1);
    u32 _y_12 = ((_b_0 >> 12) & 1);
    u32 _y_13 = ((_b_0 >> 13) & 1);
    u32 _y_14 = ((_b_0 >> 14) & 1);
    u32 _y_15 = ((_b_0 >> 15) & 1);
    u32 _y_16 = ((_b_0 >> 16) & 1);
    u32 _y_17 = ((_b_0 >> 17) & 1);
    u32 _y_18 = ((_b_0 >> 18) & 1);
    u32 _y_19 = ((_b_0 >> 19) & 1);
    u32 _y_20 = ((_b_0 >> 20) & 1);
    u32 _y_21 = ((_b_0 >> 21) & 1);
    u32 _y_22 = ((_b_0 >> 22) & 1);
    u32 _y_23 = ((_b_0 >> 23) & 1);
    u32 _y_24 = ((_b_0 >> 24) & 1);
    u32 _y_25 = ((_b_0 >> 25) & 1);
    u32 _y_26 = ((_b_0 >> 26) & 1);
    u32 _y_27 = ((_b_0 >> 27) & 1);
    u32 _y_28 = ((_b_0 >> 28) & 1);
    u32 _y_29 = ((_b_0 >> 29) & 1);
    u32 _y_30 = ((_b_0 >> 30) & 1);
    u32 _y_31 = ((_b_0 >> 31) & 1);
    Term _o_0[1];
    if (spin_3(e, _o_0, U32_BIN((((u64)_x_0 << 0) | ((u64)_x_1 << 1) | ((u64)_x_2 << 2) | ((u64)_x_3 << 3) | ((u64)_x_4 << 4) | ((u64)_x_5 << 5) | ((u64)_x_6 << 6) | ((u64)_x_7 << 7) | ((u64)_x_8 << 8) | ((u64)_x_9 << 9) | ((u64)_x_10 << 10) | ((u64)_x_11 << 11) | ((u64)_x_12 << 12) | ((u64)_x_13 << 13) | ((u64)_x_14 << 14) | ((u64)_x_15 << 15) | ((u64)_x_16 << 16) | ((u64)_x_17 << 17) | ((u64)_x_18 << 18) | ((u64)_x_19 << 19) | ((u64)_x_20 << 20) | ((u64)_x_21 << 21) | ((u64)_x_22 << 22) | ((u64)_x_23 << 23) | ((u64)_x_24 << 24) | ((u64)_x_25 << 25) | ((u64)_x_26 << 26) | ((u64)_x_27 << 27) | ((u64)_x_28 << 28) | ((u64)_x_29 << 29) | ((u64)_x_30 << 30) | ((u64)_x_31 << 31)), <, (((u64)_y_0 << 0) | ((u64)_y_1 << 1) | ((u64)_y_2 << 2) | ((u64)_y_3 << 3) | ((u64)_y_4 << 4) | ((u64)_y_5 << 5) | ((u64)_y_6 << 6) | ((u64)_y_7 << 7) | ((u64)_y_8 << 8) | ((u64)_y_9 << 9) | ((u64)_y_10 << 10) | ((u64)_y_11 << 11) | ((u64)_y_12 << 12) | ((u64)_y_13 << 13) | ((u64)_y_14 << 14) | ((u64)_y_15 << 15) | ((u64)_y_16 << 16) | ((u64)_y_17 << 17) | ((u64)_y_18 << 18) | ((u64)_y_19 << 19) | ((u64)_y_20 << 20) | ((u64)_y_21 << 21) | ((u64)_y_22 << 22) | ((u64)_y_23 << 23) | ((u64)_y_24 << 24) | ((u64)_y_25 << 25) | ((u64)_y_26 << 26) | ((u64)_y_27 << 27) | ((u64)_y_28 << 28) | ((u64)_y_29 << 29) | ((u64)_y_30 << 30) | ((u64)_y_31 << 31))), (((u64)_x_0 << 0) | ((u64)_x_1 << 1) | ((u64)_x_2 << 2) | ((u64)_x_3 << 3) | ((u64)_x_4 << 4) | ((u64)_x_5 << 5) | ((u64)_x_6 << 6) | ((u64)_x_7 << 7) | ((u64)_x_8 << 8) | ((u64)_x_9 << 9) | ((u64)_x_10 << 10) | ((u64)_x_11 << 11) | ((u64)_x_12 << 12) | ((u64)_x_13 << 13) | ((u64)_x_14 << 14) | ((u64)_x_15 << 15) | ((u64)_x_16 << 16) | ((u64)_x_17 << 17) | ((u64)_x_18 << 18) | ((u64)_x_19 << 19) | ((u64)_x_20 << 20) | ((u64)_x_21 << 21) | ((u64)_x_22 << 22) | ((u64)_x_23 << 23) | ((u64)_x_24 << 24) | ((u64)_x_25 << 25) | ((u64)_x_26 << 26) | ((u64)_x_27 << 27) | ((u64)_x_28 << 28) | ((u64)_x_29 << 29) | ((u64)_x_30 << 30) | ((u64)_x_31 << 31)), (((u64)_y_0 << 0) | ((u64)_y_1 << 1) | ((u64)_y_2 << 2) | ((u64)_y_3 << 3) | ((u64)_y_4 << 4) | ((u64)_y_5 << 5) | ((u64)_y_6 << 6) | ((u64)_y_7 << 7) | ((u64)_y_8 << 8) | ((u64)_y_9 << 9) | ((u64)_y_10 << 10) | ((u64)_y_11 << 11) | ((u64)_y_12 << 12) | ((u64)_y_13 << 13) | ((u64)_y_14 << 14) | ((u64)_y_15 << 15) | ((u64)_y_16 << 16) | ((u64)_y_17 << 17) | ((u64)_y_18 << 18) | ((u64)_y_19 << 19) | ((u64)_y_20 << 20) | ((u64)_y_21 << 21) | ((u64)_y_22 << 22) | ((u64)_y_23 << 23) | ((u64)_y_24 << 24) | ((u64)_y_25 << 25) | ((u64)_y_26 << 26) | ((u64)_y_27 << 27) | ((u64)_y_28 << 28) | ((u64)_y_29 << 29) | ((u64)_y_30 << 30) | ((u64)_y_31 << 31))) == 0) {
      return 0;
    }
    o[0] = (u32)_o_0[0];
  break;
  }
  return 1;
}

INLINE Term spin_8(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _a_1 = r0;
  Term _b_1 = r1;
  WL_SPIN
    if (term_aux(_a_1) == CID_Telomare_PRun) {
      if (term_aux(_b_1) == CID_Telomare_PRun) {
        o[0] = term_pak(CID_Telomare_PRun, 0);
      } else {
        u64 _nd_1 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_1 + 0] = rfc_seal(e, term_pak(CID_Telomare_PRun, 0));
        e.mem[_nd_1 + 1] = rfc_seal(e, _b_1);
        o[0] = term_ctr(CID_Telomare_PWalk2, _nd_1);
      }
    } else {
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = rfc_seal(e, _a_1);
      e.mem[_nd_2 + 1] = rfc_seal(e, _b_1);
      o[0] = term_ctr(CID_Telomare_PWalk2, _nd_2);
    }
  break;
  }
  return 1;
}

INLINE Term spin_9(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _r_0 = r0;
  Term _x_1 = r1;
  WL_SPIN
    if (term_aux(_r_0) == CID_Telomare_PEnd) {
      o[0] = _x_1;
    } else if (term_aux(_r_0) == CID_Telomare_PL) {
      Term _fb_1[1];
      u64 _sp_1 = ctr_take(e, _r_0, 1, _fb_1);
      Term _f_1 = _fb_1[0];
      u64 _nd_1 = _sp_1 >= HEAP_OFF ? _sp_1 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = rfc_seal(e, _f_1);
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = rfc_seal(e, term_ctr(CID_Telomare_PL, _nd_1));
      e.mem[_nd_2 + 1] = rfc_seal(e, _x_1);
      o[0] = term_ctr(CID_Telomare_On, _nd_2);
    } else {
      Term _fb_2[1];
      u64 _sp_2 = ctr_take(e, _r_0, 1, _fb_2);
      Term _f_2 = _fb_2[0];
      u64 _nd_3 = _sp_2 >= HEAP_OFF ? _sp_2 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_3 + 0] = rfc_seal(e, _f_2);
      u64 _nd_4 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_4 + 0] = rfc_seal(e, term_ctr(CID_Telomare_PR, _nd_3));
      e.mem[_nd_4 + 1] = rfc_seal(e, _x_1);
      o[0] = term_ctr(CID_Telomare_On, _nd_4);
    }
  break;
  }
  return 1;
}

INLINE Term spin_10(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _l_0 = r0;
  Term _l_1 = r1;
  WL_SPIN
    o[0] = _l_0;
  break;
  }
  return 1;
}

INLINE Term spin_11(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _l_2 = r0;
  Term _l_3 = r1;
  WL_SPIN
    term_sink(e, _l_2);
    o[0] = _l_3;
  break;
  }
  return 1;
}

INLINE Term spin_13(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _d_2 = r0;
  WL_SPIN
    if (term_aux(_d_2) == CID____Spec_Atom) {
      o[0] = term_pak(CID____Spec_Atom, 0);
    } else {
      Term _fb_2[2];
      u64 _sp_3 = ctr_take(e, _d_2, 2, _fb_2);
      Term _f_5 = _fb_2[0];
      Term _f_6 = _fb_2[1];
      term_sink(e, _f_6);
      o[0] = _f_5;
      spare_free(e, cls_fit(2), _sp_3);
    }
  break;
  }
  return 1;
}

INLINE Term spin_14(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _d_3 = r0;
  WL_SPIN
    if (term_aux(_d_3) == CID____Spec_Atom) {
      o[0] = term_pak(CID____Spec_Atom, 0);
    } else {
      Term _fb_4[2];
      u64 _sp_5 = ctr_take(e, _d_3, 2, _fb_4);
      Term _f_8 = _fb_4[0];
      Term _f_9 = _fb_4[1];
      term_sink(e, _f_8);
      o[0] = _f_9;
      spare_free(e, cls_fit(2), _sp_5);
    }
  break;
  }
  return 1;
}

INLINE Term spin_12(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  Term _d_1 = r1;
  WL_SPIN
    if (term_aux(_p_0) == CID_Telomare_PEnd) {
      o[0] = _d_1;
    } else if (term_aux(_p_0) == CID_Telomare_PL) {
      Term _fb_1[1];
      u64 _sp_2 = ctr_take(e, _p_0, 1, _fb_1);
      Term _f_4 = _fb_1[0];
      Term _v_1 = 0;
      Term _o_0[1];
      if (spin_13(e, _o_0, _d_1) == 0) {
        return 0;
      }
      _v_1 = _o_0[0];
      spare_free(e, cls_fit(1), _sp_2);
      r0 = _f_4;
      r1 = _v_1;
      _p_0 = r0;
      _d_1 = r1;
      WL_AGAIN(spin_12);
    } else {
      Term _fb_3[1];
      u64 _sp_4 = ctr_take(e, _p_0, 1, _fb_3);
      Term _f_7 = _fb_3[0];
      Term _v_2 = 0;
      Term _o_1[1];
      if (spin_14(e, _o_1, _d_1) == 0) {
        return 0;
      }
      _v_2 = _o_1[0];
      spare_free(e, cls_fit(1), _sp_4);
      r0 = _f_7;
      r1 = _v_2;
      _p_0 = r0;
      _d_1 = r1;
      WL_AGAIN(spin_12);
    }
  break;
  }
  return 1;
}

INLINE Term spin_15(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _p_1 = r0;
  Term _d_6 = r1;
  WL_SPIN
    if (term_aux(_p_1) == CID_Telomare_PEnd) {
      if (term_aux(_d_6) == CID____Spec_Atom) {
        o[0] = 0;
      } else {
        u64 _sp_25 = term_peek(e.mem, _d_6);
        Term _f_67 = e.mem[_sp_25 + 0];
        Term _f_68 = e.mem[_sp_25 + 1];
        o[0] = 1;
      }
    } else if (term_aux(_p_1) == CID_Telomare_PL) {
      Term _fb_15[1];
      u64 _sp_26 = ctr_take(e, _p_1, 1, _fb_15);
      Term _f_69 = _fb_15[0];
      if (term_aux(_d_6) == CID____Spec_Atom) {
        term_sink(e, _f_69);
        o[0] = 0;
        spare_free(e, cls_fit(1), _sp_26);
      } else {
        u64 _sp_27 = term_peek(e.mem, _d_6);
        Term _f_70 = e.mem[_sp_27 + 0];
        Term _f_71 = e.mem[_sp_27 + 1];
        spare_free(e, cls_fit(1), _sp_26);
        r0 = _f_69;
        r1 = _f_70;
        _p_1 = r0;
        _d_6 = r1;
        WL_AGAIN(spin_15);
      }
    } else {
      Term _fb_16[1];
      u64 _sp_28 = ctr_take(e, _p_1, 1, _fb_16);
      Term _f_72 = _fb_16[0];
      if (term_aux(_d_6) == CID____Spec_Atom) {
        term_sink(e, _f_72);
        o[0] = 0;
        spare_free(e, cls_fit(1), _sp_28);
      } else {
        u64 _sp_29 = term_peek(e.mem, _d_6);
        Term _f_73 = e.mem[_sp_29 + 0];
        Term _f_74 = e.mem[_sp_29 + 1];
        spare_free(e, cls_fit(1), _sp_28);
        r0 = _f_72;
        r1 = _f_74;
        _p_1 = r0;
        _d_6 = r1;
        WL_AGAIN(spin_15);
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_16(Env e, THR Term* o, u32 r0) {
  u32 wpoll = 0;
  u32 _a_2 = r0;
  WL_SPIN
    Term _o_0[1];
    if (spin_7(e, _o_0, 65536ull, U32_BIN(_a_2, *, 2ull)) == 0) {
      return 0;
    }
    o[0] = (u32)_o_0[0];
  break;
  }
  return 1;
}

INLINE Term spin_17(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _a_2 = r0;
  WL_SPIN
    if (term_aux(_a_2) == CID_Telomare_PRun) {
      o[0] = term_pak(CID_Telomare_PRun, 0);
    } else if (term_aux(_a_2) == CID_Telomare_PWalk1) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _a_2, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, _f_0);
      u64 _nd_1 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = rfc_seal(e, term_ctr(CID_Telomare_PWalk1, _nd_0));
      o[0] = term_ctr(CID_Telomare_PWalk1, _nd_1);
    } else if (term_aux(_a_2) == CID_Telomare_PWalk2) {
      Term _fb_1[2];
      u64 _sp_1 = ctr_take(e, _a_2, 2, _fb_1);
      Term _f_1 = _fb_1[0];
      Term _f_2 = _fb_1[1];
      u64 _nd_2 = _sp_1 >= HEAP_OFF ? _sp_1 : heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = rfc_seal(e, _f_1);
      e.mem[_nd_2 + 1] = rfc_seal(e, _f_2);
      u64 _nd_3 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_3 + 0] = rfc_seal(e, term_ctr(CID_Telomare_PWalk2, _nd_2));
      o[0] = term_ctr(CID_Telomare_PWalk1, _nd_3);
    } else {
      Term _fb_2[2];
      u64 _sp_2 = ctr_take(e, _a_2, 2, _fb_2);
      Term _f_3 = _fb_2[0];
      Term _f_4 = _fb_2[1];
      u64 _nd_4 = _sp_2 >= HEAP_OFF ? _sp_2 : heap_alloc(e, cls_fit(2));
      e.mem[_nd_4 + 0] = rfc_seal(e, _f_3);
      e.mem[_nd_4 + 1] = rfc_seal(e, _f_4);
      u64 _nd_5 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_5 + 0] = rfc_seal(e, term_ctr(CID_Telomare_PFork, _nd_4));
      o[0] = term_ctr(CID_Telomare_PWalk1, _nd_5);
    }
  break;
  }
  return 1;
}

INLINE Term spin_18(Env e, THR Term* o, u32 r0, u32 r1) {
  u32 wpoll = 0;
  u32 _a_2 = r0;
  u32 _b_2 = r1;
  WL_SPIN
    Term _o_0[1];
    if (spin_7(e, _o_0, 65536ull, U32_BIN(_a_2, +, _b_2)) == 0) {
      return 0;
    }
    o[0] = (u32)_o_0[0];
  break;
  }
  return 1;
}

INLINE Term spin_19(Env e, THR Term* o, u32 r0) {
  u32 wpoll = 0;
  u32 _w_0 = r0;
  WL_SPIN
    o[0] = U32_BIN(4096ull, <=, _w_0);
  break;
  }
  return 1;
}

INLINE Term spin_20(Env e, THR Term* o, u32 r0, u32 r1, Term r2, Term r3) {
  u32 wpoll = 0;
  u32 _hp_0 = r0;
  u32 _hq_0 = r1;
  Term _a_3 = r2;
  Term _b_3 = r3;
  WL_SPIN
    if (_hp_0 == 1) {
      if (_hq_0 == 1) {
        u64 _nd_0 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_0 + 0] = rfc_seal(e, _a_3);
        e.mem[_nd_0 + 1] = rfc_seal(e, _b_3);
        o[0] = term_ctr(CID_Telomare_PFork, _nd_0);
      } else {
        Term _o_5[1];
        if (spin_8(e, _o_5, _a_3, _b_3) == 0) {
          return 0;
        }
        o[0] = _o_5[0];
      }
    } else {
      if (_hq_0 == 1) {
        Term _o_6[1];
        if (spin_8(e, _o_6, _a_3, _b_3) == 0) {
          return 0;
        }
        o[0] = _o_6[0];
      } else {
        Term _o_7[1];
        if (spin_8(e, _o_7, _a_3, _b_3) == 0) {
          return 0;
        }
        o[0] = _o_7[0];
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_21(Env e, THR Term* o, u32 r0) {
  u32 wpoll = 0;
  u32 _w_0 = r0;
  WL_SPIN
    o[0] = U32_BIN(65536ull, <=, _w_0);
  break;
  }
  return 1;
}

INLINE Term spin_22(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  WL_SPIN
    if (term_aux(_p_0) == CID_Telomare_PEnd) {
      o[0] = 1;
    } else if (term_aux(_p_0) == CID_Telomare_PL) {
      u64 _sp_0 = term_peek(e.mem, _p_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      o[0] = 0;
    } else {
      u64 _sp_1 = term_peek(e.mem, _p_0);
      Term _f_1 = e.mem[_sp_1 + 0];
      o[0] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_23(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  WL_SPIN
    if (term_aux(_p_0) == CID_Telomare_PEnd) {
      o[0] = 3;
      o[1] = term_ctr(CID_Telomare_Get, STAT_OFF + 0);
    } else if (term_aux(_p_0) == CID_Telomare_PL) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _p_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, _f_0);
      o[0] = 0;
      o[1] = term_ctr(CID_Telomare_Get, _nd_0);
    } else {
      Term _fb_1[1];
      u64 _sp_1 = ctr_take(e, _p_0, 1, _fb_1);
      Term _f_1 = _fb_1[0];
      u64 _nd_1 = _sp_1 >= HEAP_OFF ? _sp_1 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = rfc_seal(e, _f_1);
      o[0] = 1;
      o[1] = term_ctr(CID_Telomare_Get, _nd_1);
    }
  break;
  }
  return 1;
}

INLINE Term spin_24(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _p_1 = r0;
  Term _x_0 = r1;
  WL_SPIN
    if (term_aux(_p_1) == CID_Telomare_PEnd) {
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = rfc_seal(e, term_pak(CID_Telomare_PEnd, 0));
      e.mem[_nd_2 + 1] = rfc_seal(e, _x_0);
      o[0] = 3;
      o[1] = term_ctr(CID_Telomare_On, _nd_2);
    } else if (term_aux(_p_1) == CID_Telomare_PL) {
      Term _fb_2[1];
      u64 _sp_2 = ctr_take(e, _p_1, 1, _fb_2);
      Term _f_2 = _fb_2[0];
      Term _v_0 = 0;
      Term _o_1[1];
      if (spin_9(e, _o_1, _f_2, _x_0) == 0) {
        return 0;
      }
      _v_0 = _o_1[0];
      o[0] = 0;
      o[1] = _v_0;
      spare_free(e, cls_fit(1), _sp_2);
    } else {
      Term _fb_3[1];
      u64 _sp_3 = ctr_take(e, _p_1, 1, _fb_3);
      Term _f_3 = _fb_3[0];
      Term _v_1 = 0;
      Term _o_2[1];
      if (spin_9(e, _o_2, _f_3, _x_0) == 0) {
        return 0;
      }
      _v_1 = _o_2[0];
      o[0] = 1;
      o[1] = _v_1;
      spare_free(e, cls_fit(1), _sp_3);
    }
  break;
  }
  return 1;
}

INLINE Term spin_25(Env e, THR Term* o, Term r0, Term r1, u32 r2) {
  u32 wpoll = 0;
  Term _a_1 = r0;
  Term _b_1 = r1;
  u32 _c_0 = r2;
  WL_SPIN
    if (term_aux(_a_1) == CID_SNil) {
      if (term_aux(_b_1) == CID_SCon) {
        Term _fb_0[2];
        u64 _sp_0 = ctr_take(e, _b_1, 2, _fb_0);
        u32 _f_0 = _fb_0[0];
        Term _f_1 = _fb_0[1];
        term_sink(e, _f_1);
        if (_c_0 == 1) {
          o[0] = 0;
          spare_free(e, cls_fit(2), _sp_0);
        } else {
          o[0] = _c_0;
          spare_free(e, cls_fit(2), _sp_0);
        }
      } else {
        term_sink(e, _b_1);
        o[0] = _c_0;
      }
    } else {
      u64 _sp_1 = term_peek(e.mem, _a_1);
      u32 _f_2 = e.mem[_sp_1 + 0];
      Term _f_3 = e.mem[_sp_1 + 1];
      if (term_aux(_b_1) == CID_SNil) {
        if (_c_0 == 1) {
          o[0] = 2;
        } else {
          o[0] = _c_0;
        }
      } else {
        Term _fb_1[2];
        u64 _sp_2 = ctr_take(e, _b_1, 2, _fb_1);
        u32 _f_4 = _fb_1[0];
        Term _f_5 = _fb_1[1];
        if (_c_0 == 1) {
          spare_free(e, cls_fit(2), _sp_2);
          r0 = _f_3;
          r1 = _f_5;
          r2 = (U32_BIN(_f_2, >, _f_4) + U32_BIN(_f_2, >=, _f_4));
          _a_1 = r0;
          _b_1 = r1;
          _c_0 = r2;
          WL_AGAIN(spin_25);
        } else {
          term_sink(e, _f_5);
          o[0] = _c_0;
          spare_free(e, cls_fit(2), _sp_2);
        }
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_26(Env e, THR Term* o, u32 r0) {
  u32 wpoll = 0;
  u32 _n_0 = r0;
  WL_SPIN
    o[0] = U32_BIN(256ull, <=, _n_0);
  break;
  }
  return 1;
}

INLINE Term spin_27(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _d_3 = r0;
  WL_SPIN
    if (term_aux(_d_3) == CID____Spec_Atom) {
      o[0] = 0;
    } else {
      Term _fb_12[2];
      u64 _sp_12 = ctr_take(e, _d_3, 2, _fb_12);
      Term _f_31 = _fb_12[0];
      Term _f_32 = _fb_12[1];
      term_sink(e, _f_31);
      term_sink(e, _f_32);
      o[0] = 1;
      spare_free(e, cls_fit(2), _sp_12);
    }
  break;
  }
  return 1;
}

INLINE Term spin_28(Env e, THR Term* o) {
  u32 wpoll = 0;
  WL_SPIN
    o[0] = 1ull;
    o[1] = term_pak(CID_Telomare_PRun, 0);
  break;
  }
  return 1;
}

INLINE Term spin_29(Env e, THR Term* o, u32 r0, Term r1) {
  u32 wpoll = 0;
  u32 _a_0 = r0;
  Term _a_1 = r1;
  WL_SPIN
    u32 _v_0 = 0;
    Term _o_2[1];
    if (spin_18(e, _o_2, 1ull, _a_0) == 0) {
      return 0;
    }
    _v_0 = (u32)_o_2[0];
    Term _v_1 = 0;
    Term _o_3[1];
    if (spin_17(e, _o_3, _a_1) == 0) {
      return 0;
    }
    _v_1 = _o_3[0];
    o[0] = _v_0;
    o[1] = _v_1;
  break;
  }
  return 1;
}

INLINE Term spin_30(Env e, THR Term* o, u32 r0, Term r1, u32 r2, Term r3) {
  u32 wpoll = 0;
  u32 _a_2 = r0;
  Term _a_3 = r1;
  u32 _b_0 = r2;
  Term _b_1 = r3;
  WL_SPIN
    u32 _v_2 = 0;
    Term _o_5[1];
    if (spin_18(e, _o_5, _a_2, _b_0) == 0) {
      return 0;
    }
    _v_2 = (u32)_o_5[0];
    Term _v_3 = 0;
    Term _o_6[1];
    if (spin_8(e, _o_6, _a_3, _b_1) == 0) {
      return 0;
    }
    _v_3 = _o_6[0];
    o[0] = _v_2;
    o[1] = _v_3;
  break;
  }
  return 1;
}

INLINE Term spin_31(Env e, THR Term* o, u32 r0, Term r1, u32 r2, Term r3) {
  u32 wpoll = 0;
  u32 _a_4 = r0;
  Term _a_5 = r1;
  u32 _b_2 = r2;
  Term _b_3 = r3;
  WL_SPIN
    u32 _v_4 = 0;
    u32 _v_5 = 0;
    Term _o_8[1];
    if (spin_18(e, _o_8, _a_4, _b_2) == 0) {
      return 0;
    }
    _v_5 = (u32)_o_8[0];
    Term _o_9[1];
    if (spin_18(e, _o_9, 1ull, _v_5) == 0) {
      return 0;
    }
    _v_4 = (u32)_o_9[0];
    Term _v_6 = 0;
    u32 _v_7 = 0;
    Term _o_10[1];
    if (spin_21(e, _o_10, _a_4) == 0) {
      return 0;
    }
    _v_7 = (u32)_o_10[0];
    u32 _v_8 = 0;
    Term _o_11[1];
    if (spin_21(e, _o_11, _b_2) == 0) {
      return 0;
    }
    _v_8 = (u32)_o_11[0];
    Term _o_12[1];
    if (spin_20(e, _o_12, _v_7, _v_8, _a_5, _b_3) == 0) {
      return 0;
    }
    _v_6 = _o_12[0];
    o[0] = _v_4;
    o[1] = _v_6;
  break;
  }
  return 1;
}

INLINE Term spin_32(Env e, THR Term* o, u32 r0, Term r1, u32 r2, Term r3) {
  u32 wpoll = 0;
  u32 _a_6 = r0;
  Term _a_7 = r1;
  u32 _b_4 = r2;
  Term _b_5 = r3;
  WL_SPIN
    u32 _v_9 = 0;
    u32 _v_10 = 0;
    Term _o_14[1];
    if (spin_18(e, _o_14, _a_6, _b_4) == 0) {
      return 0;
    }
    _v_10 = (u32)_o_14[0];
    Term _o_15[1];
    if (spin_18(e, _o_15, 1ull, _v_10) == 0) {
      return 0;
    }
    _v_9 = (u32)_o_15[0];
    Term _v_11 = 0;
    u32 _v_12 = 0;
    Term _o_16[1];
    if (spin_19(e, _o_16, _a_6) == 0) {
      return 0;
    }
    _v_12 = (u32)_o_16[0];
    u32 _v_13 = 0;
    Term _o_17[1];
    if (spin_19(e, _o_17, _b_4) == 0) {
      return 0;
    }
    _v_13 = (u32)_o_17[0];
    Term _o_18[1];
    if (spin_20(e, _o_18, _v_12, _v_13, _a_7, _b_5) == 0) {
      return 0;
    }
    _v_11 = _o_18[0];
    o[0] = _v_9;
    o[1] = _v_11;
  break;
  }
  return 1;
}

INLINE Term spin_33(Env e, THR Term* o, u32 r0, Term r1) {
  u32 wpoll = 0;
  u32 _a_8 = r0;
  Term _a_9 = r1;
  WL_SPIN
    u32 _v_14 = 0;
    Term _o_28[1];
    if (spin_16(e, _o_28, _a_8) == 0) {
      return 0;
    }
    _v_14 = (u32)_o_28[0];
    Term _v_15 = 0;
    Term _o_29[1];
    if (spin_17(e, _o_29, _a_9) == 0) {
      return 0;
    }
    _v_15 = _o_29[0];
    o[0] = _v_14;
    o[1] = _v_15;
  break;
  }
  return 1;
}

INLINE Term spin_34(Env e, THR Term* o, u32 r0, Term r1) {
  u32 wpoll = 0;
  u32 _a_10 = r0;
  Term _a_11 = r1;
  WL_SPIN
    term_sink(e, _a_11);
    Term _o_31[1];
    if (spin_16(e, _o_31, _a_10) == 0) {
      return 0;
    }
    o[0] = (u32)_o_31[0];
  break;
  }
  return 1;
}

INLINE Term spin_35(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  WL_SPIN
    if (term_aux(_p_0) == CID_Telomare_PEnd) {
      o[0] = 0;
      o[1] = term_pak(CID_Telomare_PEnd, 0);
      o[2] = 0;
    } else if (term_aux(_p_0) == CID_Telomare_PL) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _p_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, _f_0);
      u64 _nd_1 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = rfc_seal(e, term_ctr(CID_Telomare_PL, _nd_0));
      u64 _nd_2 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_2 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Get, _nd_1));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Rep, _nd_2);
      o[2] = 0;
    } else {
      Term _fb_1[1];
      u64 _sp_1 = ctr_take(e, _p_0, 1, _fb_1);
      Term _f_1 = _fb_1[0];
      u64 _nd_3 = _sp_1 >= HEAP_OFF ? _sp_1 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_3 + 0] = rfc_seal(e, _f_1);
      u64 _nd_4 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_4 + 0] = rfc_seal(e, term_ctr(CID_Telomare_PR, _nd_3));
      u64 _nd_5 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_5 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Get, _nd_4));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Rep, _nd_5);
      o[2] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_36(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
  u32 wpoll = 0;
  u32 _s_0 = r0;
  Term _s_1 = r1;
  Term _s_2 = r2;
  WL_SPIN
    if (_s_0 == 0) {
      Term _o_0[1];
      if (spin_22(e, _o_0, _s_1) == 0) {
        return 0;
      }
      o[0] = (u32)_o_0[0];
    } else if (_s_0 == 1) {
      o[0] = 0;
    } else if (_s_0 == 2) {
      o[0] = 0;
    } else if (_s_0 == 3) {
      o[0] = 0;
    } else if (_s_0 == 4) {
      o[0] = 0;
    } else if (_s_0 == 5) {
      o[0] = 0;
    } else if (_s_0 == 6) {
      o[0] = 0;
    } else if (_s_0 == 7) {
      o[0] = 0;
    } else if (_s_0 == 8) {
      o[0] = 0;
    } else {
      o[0] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_37(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
  u32 wpoll = 0;
  u32 _s_3 = r0;
  Term _s_4 = r1;
  Term _s_5 = r2;
  WL_SPIN
    if (_s_3 == 0) {
      u64 _nd_0 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, _s_4);
      o[0] = term_ctr(CID_Telomare_Get, _nd_0);
    } else if (_s_3 == 1) {
      o[0] = term_pak(CID_Telomare_Zap, 0);
    } else if (_s_3 == 2) {
      u64 _nd_1 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_1 + 0] = rfc_seal(e, _s_4);
      e.mem[_nd_1 + 1] = rfc_seal(e, _s_5);
      o[0] = term_ctr(CID_Telomare_On, _nd_1);
    } else if (_s_3 == 3) {
      u64 _nd_2 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_2 + 0] = rfc_seal(e, _s_4);
      o[0] = term_ctr(CID_Telomare_Opt, _nd_2);
    } else if (_s_3 == 4) {
      u64 _nd_3 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_3 + 0] = rfc_seal(e, _s_4);
      o[0] = term_ctr(CID_Telomare_Opn, _nd_3);
    } else if (_s_3 == 5) {
      u64 _nd_4 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_4 + 0] = rfc_seal(e, _s_5);
      u64 _nd_5 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_5 + 0] = rfc_seal(e, _s_4);
      e.mem[_nd_5 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_4));
      o[0] = term_ctr(CID_Telomare_Sel, _nd_5);
    } else if (_s_3 == 6) {
      u64 _nd_6 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_6 + 0] = rfc_seal(e, _s_5);
      u64 _nd_7 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_7 + 0] = rfc_seal(e, _s_4);
      e.mem[_nd_7 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_6));
      o[0] = term_ctr(CID_Telomare_Sel, _nd_7);
    } else if (_s_3 == 7) {
      u64 _nd_8 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_8 + 0] = rfc_seal(e, _s_5);
      u64 _nd_9 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_9 + 0] = rfc_seal(e, _s_4);
      e.mem[_nd_9 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_8));
      o[0] = term_ctr(CID_Telomare_Tst, _nd_9);
    } else if (_s_3 == 8) {
      u64 _nd_10 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_10 + 0] = rfc_seal(e, _s_5);
      u64 _nd_11 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_11 + 0] = rfc_seal(e, _s_4);
      e.mem[_nd_11 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_10));
      o[0] = term_ctr(CID_Telomare_Tst, _nd_11);
    } else {
      o[0] = _s_4;
    }
  break;
  }
  return 1;
}

INLINE Term spin_38(Env e, THR Term* o, u32 r0, u32 r1, Term r2, Term r3) {
  u32 wpoll = 0;
  u32 _ia_0 = r0;
  u32 _ib_0 = r1;
  Term _a_3 = r2;
  Term _b_3 = r3;
  WL_SPIN
    if (_ia_0 == 1) {
      if (_ib_0 == 1) {
        term_sink(e, _b_3);
        o[0] = 3;
        o[1] = _a_3;
        o[2] = 0;
      } else {
        term_sink(e, _a_3);
        o[0] = 4;
        o[1] = _b_3;
        o[2] = 0;
      }
    } else {
      if (_ib_0 == 1) {
        term_sink(e, _b_3);
        o[0] = 3;
        o[1] = _a_3;
        o[2] = 0;
      } else {
        u64 _nd_12 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_12 + 0] = rfc_seal(e, _a_3);
        e.mem[_nd_12 + 1] = rfc_seal(e, _b_3);
        o[0] = 9;
        o[1] = term_ctr(CID_Telomare_Alt, _nd_12);
        o[2] = 0;
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_39(Env e, THR Term* o, Term r0, u32 r1, Term r2, Term r3) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  u32 _b_3 = r1;
  Term _b_4 = r2;
  Term _b_5 = r3;
  WL_SPIN
    if (_b_3 == 0) {
      u64 _nd_0 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, _b_4);
      u64 _nd_1 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_1 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_1 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Get, _nd_0));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Sel, _nd_1);
      o[2] = 0;
    } else if (_b_3 == 1) {
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_2 + 1] = rfc_seal(e, term_pak(CID_Telomare_Zap, 0));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Sel, _nd_2);
      o[2] = 0;
    } else if (_b_3 == 2) {
      u64 _nd_3 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_3 + 0] = rfc_seal(e, _b_4);
      e.mem[_nd_3 + 1] = rfc_seal(e, _b_5);
      u64 _nd_4 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_4 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_4 + 1] = rfc_seal(e, term_ctr(CID_Telomare_On, _nd_3));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Sel, _nd_4);
      o[2] = 0;
    } else if (_b_3 == 3) {
      o[0] = 5;
      o[1] = _p_0;
      o[2] = _b_4;
    } else if (_b_3 == 4) {
      o[0] = 6;
      o[1] = _p_0;
      o[2] = _b_4;
    } else if (_b_3 == 5) {
      u64 _nd_5 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_5 + 0] = rfc_seal(e, _b_5);
      u64 _nd_6 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_6 + 0] = rfc_seal(e, _b_4);
      e.mem[_nd_6 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_5));
      u64 _nd_7 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_7 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_7 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Sel, _nd_6));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Sel, _nd_7);
      o[2] = 0;
    } else if (_b_3 == 6) {
      u64 _nd_8 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_8 + 0] = rfc_seal(e, _b_5);
      u64 _nd_9 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_9 + 0] = rfc_seal(e, _b_4);
      e.mem[_nd_9 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_8));
      u64 _nd_10 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_10 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_10 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Sel, _nd_9));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Sel, _nd_10);
      o[2] = 0;
    } else if (_b_3 == 7) {
      u64 _nd_11 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_11 + 0] = rfc_seal(e, _b_5);
      u64 _nd_12 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_12 + 0] = rfc_seal(e, _b_4);
      e.mem[_nd_12 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_11));
      u64 _nd_13 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_13 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_13 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Tst, _nd_12));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Sel, _nd_13);
      o[2] = 0;
    } else if (_b_3 == 8) {
      u64 _nd_14 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_14 + 0] = rfc_seal(e, _b_5);
      u64 _nd_15 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_15 + 0] = rfc_seal(e, _b_4);
      e.mem[_nd_15 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_14));
      u64 _nd_16 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_16 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_16 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Tst, _nd_15));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Sel, _nd_16);
      o[2] = 0;
    } else {
      u64 _nd_17 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_17 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_17 + 1] = rfc_seal(e, _b_4);
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Sel, _nd_17);
      o[2] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_40(Env e, THR Term* o, Term r0, u32 r1, Term r2, Term r3) {
  u32 wpoll = 0;
  Term _tc_0 = r0;
  u32 _b_6 = r1;
  Term _b_7 = r2;
  Term _b_8 = r3;
  WL_SPIN
    if (_b_6 == 0) {
      u64 _nd_18 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_18 + 0] = rfc_seal(e, _b_7);
      u64 _nd_19 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_19 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_19 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Get, _nd_18));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Tst, _nd_19);
      o[2] = 0;
    } else if (_b_6 == 1) {
      u64 _nd_20 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_20 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_20 + 1] = rfc_seal(e, term_pak(CID_Telomare_Zap, 0));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Tst, _nd_20);
      o[2] = 0;
    } else if (_b_6 == 2) {
      u64 _nd_21 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_21 + 0] = rfc_seal(e, _b_7);
      e.mem[_nd_21 + 1] = rfc_seal(e, _b_8);
      u64 _nd_22 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_22 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_22 + 1] = rfc_seal(e, term_ctr(CID_Telomare_On, _nd_21));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Tst, _nd_22);
      o[2] = 0;
    } else if (_b_6 == 3) {
      o[0] = 7;
      o[1] = _tc_0;
      o[2] = _b_7;
    } else if (_b_6 == 4) {
      o[0] = 8;
      o[1] = _tc_0;
      o[2] = _b_7;
    } else if (_b_6 == 5) {
      u64 _nd_23 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_23 + 0] = rfc_seal(e, _b_8);
      u64 _nd_24 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_24 + 0] = rfc_seal(e, _b_7);
      e.mem[_nd_24 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_23));
      u64 _nd_25 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_25 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_25 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Sel, _nd_24));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Tst, _nd_25);
      o[2] = 0;
    } else if (_b_6 == 6) {
      u64 _nd_26 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_26 + 0] = rfc_seal(e, _b_8);
      u64 _nd_27 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_27 + 0] = rfc_seal(e, _b_7);
      e.mem[_nd_27 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_26));
      u64 _nd_28 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_28 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_28 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Sel, _nd_27));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Tst, _nd_28);
      o[2] = 0;
    } else if (_b_6 == 7) {
      u64 _nd_29 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_29 + 0] = rfc_seal(e, _b_8);
      u64 _nd_30 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_30 + 0] = rfc_seal(e, _b_7);
      e.mem[_nd_30 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_29));
      u64 _nd_31 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_31 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_31 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Tst, _nd_30));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Tst, _nd_31);
      o[2] = 0;
    } else if (_b_6 == 8) {
      u64 _nd_32 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_32 + 0] = rfc_seal(e, _b_8);
      u64 _nd_33 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_33 + 0] = rfc_seal(e, _b_7);
      e.mem[_nd_33 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_32));
      u64 _nd_34 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_34 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_34 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Tst, _nd_33));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Tst, _nd_34);
      o[2] = 0;
    } else {
      u64 _nd_35 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_35 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_35 + 1] = rfc_seal(e, _b_7);
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Tst, _nd_35);
      o[2] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_41(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
  u32 wpoll = 0;
  u32 _s_0 = r0;
  Term _s_1 = r1;
  Term _s_2 = r2;
  WL_SPIN
    if (_s_0 == 0) {
      Term _o_0[2];
      if (spin_23(e, _o_0, _s_1) == 0) {
        return 0;
      }
      o[0] = (u32)_o_0[0];
      o[1] = _o_0[1];
    } else if (_s_0 == 1) {
      o[0] = 2;
      o[1] = 0;
    } else if (_s_0 == 2) {
      Term _o_1[2];
      if (spin_24(e, _o_1, _s_1, _s_2) == 0) {
        return 0;
      }
      o[0] = (u32)_o_1[0];
      o[1] = _o_1[1];
    } else if (_s_0 == 3) {
      u64 _nd_0 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, _s_1);
      o[0] = 3;
      o[1] = term_ctr(CID_Telomare_Opt, _nd_0);
    } else if (_s_0 == 4) {
      u64 _nd_1 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = rfc_seal(e, _s_1);
      o[0] = 3;
      o[1] = term_ctr(CID_Telomare_Opn, _nd_1);
    } else if (_s_0 == 5) {
      u64 _nd_2 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_2 + 0] = rfc_seal(e, _s_2);
      u64 _nd_3 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_3 + 0] = rfc_seal(e, _s_1);
      e.mem[_nd_3 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_2));
      o[0] = 3;
      o[1] = term_ctr(CID_Telomare_Sel, _nd_3);
    } else if (_s_0 == 6) {
      u64 _nd_4 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_4 + 0] = rfc_seal(e, _s_2);
      u64 _nd_5 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_5 + 0] = rfc_seal(e, _s_1);
      e.mem[_nd_5 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_4));
      o[0] = 3;
      o[1] = term_ctr(CID_Telomare_Sel, _nd_5);
    } else if (_s_0 == 7) {
      u64 _nd_6 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_6 + 0] = rfc_seal(e, _s_2);
      u64 _nd_7 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_7 + 0] = rfc_seal(e, _s_1);
      e.mem[_nd_7 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_6));
      o[0] = 3;
      o[1] = term_ctr(CID_Telomare_Tst, _nd_7);
    } else if (_s_0 == 8) {
      u64 _nd_8 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_8 + 0] = rfc_seal(e, _s_2);
      u64 _nd_9 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_9 + 0] = rfc_seal(e, _s_1);
      e.mem[_nd_9 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_8));
      o[0] = 3;
      o[1] = term_ctr(CID_Telomare_Tst, _nd_9);
    } else {
      o[0] = 3;
      o[1] = _s_1;
    }
  break;
  }
  return 1;
}

INLINE Term spin_42(Env e, THR Term* o, u32 r0, Term r1, u32 r2, Term r3) {
  u32 wpoll = 0;
  u32 _a_3 = r0;
  Term _a_4 = r1;
  u32 _b_3 = r2;
  Term _b_4 = r3;
  WL_SPIN
    if (_a_3 == 0) {
      if (_b_3 == 0) {
        u64 _nd_10 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_10 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_10 + 1] = rfc_seal(e, _b_4);
        o[0] = 2;
        o[1] = term_ctr(CID_Telomare_PL, STAT_OFF + 0);
        o[2] = term_ctr(CID_Telomare_Dup, _nd_10);
      } else if (_b_3 == 1) {
        u64 _nd_11 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_11 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_11 + 1] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_Telomare_Par, _nd_11);
        o[2] = 0;
      } else if (_b_3 == 2) {
        u64 _nd_12 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_12 + 0] = rfc_seal(e, _a_4);
        o[0] = 2;
        o[1] = term_ctr(CID_Telomare_PL, STAT_OFF + 0);
        o[2] = term_ctr(CID_Telomare_KR, _nd_12);
      } else {
        u64 _nd_13 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_13 + 0] = rfc_seal(e, term_ctr(CID_Telomare_PL, STAT_OFF + 0));
        e.mem[_nd_13 + 1] = rfc_seal(e, _a_4);
        u64 _nd_14 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_14 + 0] = rfc_seal(e, term_ctr(CID_Telomare_On, _nd_13));
        e.mem[_nd_14 + 1] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_Telomare_Dup, _nd_14);
        o[2] = 0;
      }
    } else if (_a_3 == 1) {
      if (_b_3 == 0) {
        u64 _nd_15 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_15 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_15 + 1] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_Telomare_Swp, _nd_15);
        o[2] = 0;
      } else if (_b_3 == 1) {
        u64 _nd_16 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_16 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_16 + 1] = rfc_seal(e, _b_4);
        o[0] = 2;
        o[1] = term_ctr(CID_Telomare_PR, STAT_OFF + 0);
        o[2] = term_ctr(CID_Telomare_Dup, _nd_16);
      } else if (_b_3 == 2) {
        u64 _nd_17 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_17 + 0] = rfc_seal(e, _a_4);
        o[0] = 2;
        o[1] = term_ctr(CID_Telomare_PR, STAT_OFF + 0);
        o[2] = term_ctr(CID_Telomare_KR, _nd_17);
      } else {
        u64 _nd_18 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_18 + 0] = rfc_seal(e, term_ctr(CID_Telomare_PR, STAT_OFF + 0));
        e.mem[_nd_18 + 1] = rfc_seal(e, _a_4);
        u64 _nd_19 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_19 + 0] = rfc_seal(e, term_ctr(CID_Telomare_On, _nd_18));
        e.mem[_nd_19 + 1] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_Telomare_Dup, _nd_19);
        o[2] = 0;
      }
    } else if (_a_3 == 2) {
      if (_b_3 == 0) {
        u64 _nd_20 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_20 + 0] = rfc_seal(e, _b_4);
        o[0] = 2;
        o[1] = term_ctr(CID_Telomare_PL, STAT_OFF + 0);
        o[2] = term_ctr(CID_Telomare_KL, _nd_20);
      } else if (_b_3 == 1) {
        u64 _nd_21 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_21 + 0] = rfc_seal(e, _b_4);
        o[0] = 2;
        o[1] = term_ctr(CID_Telomare_PR, STAT_OFF + 0);
        o[2] = term_ctr(CID_Telomare_KL, _nd_21);
      } else if (_b_3 == 2) {
        o[0] = 9;
        o[1] = term_ctr(CID_Telomare_KR, STAT_OFF + 3);
        o[2] = 0;
      } else {
        u64 _nd_22 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_22 + 0] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_Telomare_KL, _nd_22);
        o[2] = 0;
      }
    } else {
      if (_b_3 == 0) {
        u64 _nd_23 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_23 + 0] = rfc_seal(e, term_ctr(CID_Telomare_PL, STAT_OFF + 0));
        e.mem[_nd_23 + 1] = rfc_seal(e, _b_4);
        u64 _nd_24 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_24 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_24 + 1] = rfc_seal(e, term_ctr(CID_Telomare_On, _nd_23));
        o[0] = 9;
        o[1] = term_ctr(CID_Telomare_Dup, _nd_24);
        o[2] = 0;
      } else if (_b_3 == 1) {
        u64 _nd_25 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_25 + 0] = rfc_seal(e, term_ctr(CID_Telomare_PR, STAT_OFF + 0));
        e.mem[_nd_25 + 1] = rfc_seal(e, _b_4);
        u64 _nd_26 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_26 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_26 + 1] = rfc_seal(e, term_ctr(CID_Telomare_On, _nd_25));
        o[0] = 9;
        o[1] = term_ctr(CID_Telomare_Dup, _nd_26);
        o[2] = 0;
      } else if (_b_3 == 2) {
        u64 _nd_27 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_27 + 0] = rfc_seal(e, _a_4);
        o[0] = 9;
        o[1] = term_ctr(CID_Telomare_KR, _nd_27);
        o[2] = 0;
      } else {
        u64 _nd_28 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_28 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_28 + 1] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_Telomare_Dup, _nd_28);
        o[2] = 0;
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_43(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _a_1 = r0;
  Term _b_1 = r1;
  WL_SPIN
    Term _o_0[1];
    if (spin_25(e, _o_0, _a_1, _b_1, 1) == 0) {
      return 0;
    }
    o[0] = (u32)_o_0[0];
  break;
  }
  return 1;
}

INLINE Term spin_44(Env e, THR Term* o, u32 r0) {
  u32 wpoll = 0;
  u32 _c_0 = r0;
  WL_SPIN
    if (_c_0 == 2) {
      o[0] = 0;
    } else {
      o[0] = 1;
    }
  break;
  }
  return 1;
}

INLINE Term spin_45(Env e, THR Term* o, u32 r0) {
  u32 wpoll = 0;
  u32 _c_0 = r0;
  WL_SPIN
    if (_c_0 == 1) {
      o[0] = 1;
    } else {
      o[0] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_46(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _qr_0 = r0;
  Term _qr_1 = r1;
  WL_SPIN
    o[0] = ((u64)(u32)(nat_chk(e, 48ull + _qr_1)));
    o[1] = _qr_0;
  break;
  }
  return 1;
}

INLINE Term spin_47(Env e, THR Term* o, u32 r0, Term r1) {
  u32 wpoll = 0;
  u32 _a_0 = r0;
  Term _a_1 = r1;
  WL_SPIN
    o[0] = _a_1;
  break;
  }
  return 1;
}

INLINE Term spin_48(Env e, THR Term* o, u32 r0, Term r1, Term r2, u32 r3, Term r4, Term r5) {
  u32 wpoll = 0;
  u32 _a_0 = r0;
  Term _a_1 = r1;
  Term _a_2 = r2;
  u32 _b_0 = r3;
  Term _b_1 = r4;
  Term _b_2 = r5;
  WL_SPIN
    u32 _v_0 = 0;
    Term _v_1 = 0;
    Term _o_0[2];
    if (spin_41(e, _o_0, _a_0, _a_1, _a_2) == 0) {
      return 0;
    }
    _v_0 = (u32)_o_0[0];
    _v_1 = _o_0[1];
    u32 _v_2 = 0;
    Term _v_3 = 0;
    Term _o_1[2];
    if (spin_41(e, _o_1, _b_0, _b_1, _b_2) == 0) {
      return 0;
    }
    _v_2 = (u32)_o_1[0];
    _v_3 = _o_1[1];
    Term _o_2[3];
    if (spin_42(e, _o_2, _v_0, _v_1, _v_2, _v_3) == 0) {
      return 0;
    }
    o[0] = (u32)_o_2[0];
    o[1] = _o_2[1];
    o[2] = _o_2[2];
  break;
  }
  return 1;
}

INLINE Term spin_49(Env e, THR Term* o, u32 r0, Term r1, Term r2, u32 r3, Term r4, Term r5) {
  u32 wpoll = 0;
  u32 _t_13 = r0;
  Term _t_14 = r1;
  Term _t_15 = r2;
  u32 _b_3 = r3;
  Term _b_4 = r4;
  Term _b_5 = r5;
  WL_SPIN
    if (_t_13 == 0) {
      Term _o_13[3];
      if (spin_39(e, _o_13, _t_14, _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_13[0];
      o[1] = _o_13[1];
      o[2] = _o_13[2];
    } else if (_t_13 == 1) {
      Term _o_14[3];
      if (spin_40(e, _o_14, term_pak(CID_Telomare_Zap, 0), _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_14[0];
      o[1] = _o_14[1];
      o[2] = _o_14[2];
    } else if (_t_13 == 2) {
      u64 _nd_29 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_29 + 0] = rfc_seal(e, _t_14);
      e.mem[_nd_29 + 1] = rfc_seal(e, _t_15);
      Term _o_15[3];
      if (spin_40(e, _o_15, term_ctr(CID_Telomare_On, _nd_29), _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_15[0];
      o[1] = _o_15[1];
      o[2] = _o_15[2];
    } else if (_t_13 == 3) {
      u64 _nd_30 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_30 + 0] = rfc_seal(e, _t_14);
      Term _o_16[3];
      if (spin_40(e, _o_16, term_ctr(CID_Telomare_Opt, _nd_30), _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_16[0];
      o[1] = _o_16[1];
      o[2] = _o_16[2];
    } else if (_t_13 == 4) {
      u64 _nd_31 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_31 + 0] = rfc_seal(e, _t_14);
      Term _o_17[3];
      if (spin_40(e, _o_17, term_ctr(CID_Telomare_Opn, _nd_31), _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_17[0];
      o[1] = _o_17[1];
      o[2] = _o_17[2];
    } else if (_t_13 == 5) {
      u64 _nd_32 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_32 + 0] = rfc_seal(e, _t_15);
      u64 _nd_33 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_33 + 0] = rfc_seal(e, _t_14);
      e.mem[_nd_33 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_32));
      Term _o_18[3];
      if (spin_40(e, _o_18, term_ctr(CID_Telomare_Sel, _nd_33), _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_18[0];
      o[1] = _o_18[1];
      o[2] = _o_18[2];
    } else if (_t_13 == 6) {
      u64 _nd_34 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_34 + 0] = rfc_seal(e, _t_15);
      u64 _nd_35 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_35 + 0] = rfc_seal(e, _t_14);
      e.mem[_nd_35 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_34));
      Term _o_19[3];
      if (spin_40(e, _o_19, term_ctr(CID_Telomare_Sel, _nd_35), _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_19[0];
      o[1] = _o_19[1];
      o[2] = _o_19[2];
    } else if (_t_13 == 7) {
      u64 _nd_36 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_36 + 0] = rfc_seal(e, _t_15);
      u64 _nd_37 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_37 + 0] = rfc_seal(e, _t_14);
      e.mem[_nd_37 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_36));
      Term _o_20[3];
      if (spin_40(e, _o_20, term_ctr(CID_Telomare_Tst, _nd_37), _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_20[0];
      o[1] = _o_20[1];
      o[2] = _o_20[2];
    } else if (_t_13 == 8) {
      u64 _nd_38 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_38 + 0] = rfc_seal(e, _t_15);
      u64 _nd_39 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_39 + 0] = rfc_seal(e, _t_14);
      e.mem[_nd_39 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_38));
      Term _o_21[3];
      if (spin_40(e, _o_21, term_ctr(CID_Telomare_Tst, _nd_39), _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_21[0];
      o[1] = _o_21[1];
      o[2] = _o_21[2];
    } else {
      Term _o_22[3];
      if (spin_40(e, _o_22, _t_14, _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_22[0];
      o[1] = _o_22[1];
      o[2] = _o_22[2];
    }
  break;
  }
  return 1;
}

INLINE Term spin_50(Env e, THR Term* o, u32 r0, Term r1, Term r2, u32 r3, Term r4, Term r5) {
  u32 wpoll = 0;
  u32 _a_3 = r0;
  Term _a_4 = r1;
  Term _a_5 = r2;
  u32 _b_6 = r3;
  Term _b_7 = r4;
  Term _b_8 = r5;
  WL_SPIN
    u32 _v_13 = 0;
    Term _o_24[1];
    if (spin_36(e, _o_24, _a_3, _a_4, _a_5) == 0) {
      return 0;
    }
    _v_13 = (u32)_o_24[0];
    u32 _v_14 = 0;
    Term _o_25[1];
    if (spin_36(e, _o_25, _b_6, _b_7, _b_8) == 0) {
      return 0;
    }
    _v_14 = (u32)_o_25[0];
    Term _v_15 = 0;
    Term _o_26[1];
    if (spin_37(e, _o_26, _a_3, _a_4, _a_5) == 0) {
      return 0;
    }
    _v_15 = _o_26[0];
    Term _v_16 = 0;
    Term _o_27[1];
    if (spin_37(e, _o_27, _b_6, _b_7, _b_8) == 0) {
      return 0;
    }
    _v_16 = _o_27[0];
    Term _o_28[3];
    if (spin_38(e, _o_28, _v_13, _v_14, _v_15, _v_16) == 0) {
      return 0;
    }
    o[0] = (u32)_o_28[0];
    o[1] = _o_28[1];
    o[2] = _o_28[2];
  break;
  }
  return 1;
}

INLINE Term spin_51(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
  u32 wpoll = 0;
  u32 _a_6 = r0;
  Term _a_7 = r1;
  Term _a_8 = r2;
  WL_SPIN
    if (_a_6 == 0) {
      Term _o_30[3];
      if (spin_35(e, _o_30, _a_7) == 0) {
        return 0;
      }
      o[0] = (u32)_o_30[0];
      o[1] = _o_30[1];
      o[2] = _o_30[2];
    } else if (_a_6 == 1) {
      o[0] = 1;
      o[1] = 0;
      o[2] = 0;
    } else if (_a_6 == 2) {
      u64 _nd_40 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_40 + 0] = rfc_seal(e, _a_7);
      e.mem[_nd_40 + 1] = rfc_seal(e, _a_8);
      u64 _nd_41 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_41 + 0] = rfc_seal(e, term_ctr(CID_Telomare_On, _nd_40));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Rep, _nd_41);
      o[2] = 0;
    } else if (_a_6 == 3) {
      u64 _nd_42 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_42 + 0] = rfc_seal(e, _a_7);
      u64 _nd_43 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_43 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_42));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Rep, _nd_43);
      o[2] = 0;
    } else if (_a_6 == 4) {
      u64 _nd_44 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_44 + 0] = rfc_seal(e, _a_7);
      u64 _nd_45 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_45 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_44));
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Rep, _nd_45);
      o[2] = 0;
    } else if (_a_6 == 5) {
      _a_7 = term_keep(e, _a_7, 1);
      u64 _nd_46 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_46 + 0] = rfc_seal(e, _a_8);
      u64 _nd_47 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_47 + 0] = rfc_seal(e, _a_7);
      e.mem[_nd_47 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_46));
      o[0] = 5;
      o[1] = _a_7;
      o[2] = term_ctr(CID_Telomare_TwW, _nd_47);
    } else if (_a_6 == 6) {
      _a_7 = term_keep(e, _a_7, 1);
      u64 _nd_48 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_48 + 0] = rfc_seal(e, _a_8);
      u64 _nd_49 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_49 + 0] = rfc_seal(e, _a_7);
      e.mem[_nd_49 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_48));
      o[0] = 6;
      o[1] = _a_7;
      o[2] = term_ctr(CID_Telomare_TwU, _nd_49);
    } else if (_a_6 == 7) {
      _a_7 = term_keep(e, _a_7, 1);
      u64 _nd_50 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_50 + 0] = rfc_seal(e, _a_8);
      u64 _nd_51 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_51 + 0] = rfc_seal(e, _a_7);
      e.mem[_nd_51 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_50));
      o[0] = 7;
      o[1] = _a_7;
      o[2] = term_ctr(CID_Telomare_TwGW, _nd_51);
    } else if (_a_6 == 8) {
      _a_7 = term_keep(e, _a_7, 1);
      u64 _nd_52 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_52 + 0] = rfc_seal(e, _a_8);
      u64 _nd_53 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_53 + 0] = rfc_seal(e, _a_7);
      e.mem[_nd_53 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_52));
      o[0] = 8;
      o[1] = _a_7;
      o[2] = term_ctr(CID_Telomare_TwGU, _nd_53);
    } else {
      u64 _nd_54 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_54 + 0] = rfc_seal(e, _a_7);
      o[0] = 9;
      o[1] = term_ctr(CID_Telomare_Rep, _nd_54);
      o[2] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_52(Env e, THR Term* o, Term r0, u32 r1) {
  u32 wpoll = 0;
  Term _d_0 = r0;
  u32 _acc_0 = r1;
  WL_SPIN
    if (term_aux(_d_0) == CID____Spec_Atom) {
      o[0] = _acc_0;
    } else {
      u64 _sp_0 = term_peek(e.mem, _d_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      r0 = _f_0;
      r1 = U32_BIN(_acc_0, +, 1ull);
      _d_0 = r0;
      _acc_0 = r1;
      WL_AGAIN(spin_52);
    }
  break;
  }
  return 1;
}

INLINE Term spin_53(Env e, THR Term* o, Term r0, u32 r1) {
  u32 wpoll = 0;
  Term _d_1 = r0;
  u32 _acc_1 = r1;
  WL_SPIN
    if (term_aux(_d_1) == CID____Spec_Atom) {
      o[0] = _acc_1;
    } else {
      u64 _sp_1 = term_peek(e.mem, _d_1);
      Term _f_2 = e.mem[_sp_1 + 0];
      Term _f_3 = e.mem[_sp_1 + 1];
      r0 = _f_3;
      r1 = U32_BIN(_acc_1, +, 1ull);
      _d_1 = r0;
      _acc_1 = r1;
      WL_AGAIN(spin_53);
    }
  break;
  }
  return 1;
}

INLINE Term spin_54(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _a_0 = r0;
  Term _b_0 = r1;
  WL_SPIN
    Term _o_0[1];
    if (spin_45(e, _o_0, ((_a_0 > _b_0) + (_a_0 >= _b_0))) == 0) {
      return 0;
    }
    o[0] = (u32)_o_0[0];
  break;
  }
  return 1;
}

INLINE Term spin_55(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _a_1 = r0;
  Term _b_1 = r1;
  WL_SPIN
    u32 _v_3 = 0;
    Term _o_2[1];
    if (spin_43(e, _o_2, _a_1, _b_1) == 0) {
      return 0;
    }
    _v_3 = (u32)_o_2[0];
    Term _o_3[1];
    if (spin_44(e, _o_3, _v_3) == 0) {
      return 0;
    }
    o[0] = (u32)_o_3[0];
  break;
  }
  return 1;
}

INLINE Term spin_56(Env e, THR Term* o, u32 r0, u32 r1) {
  u32 wpoll = 0;
  u32 _a_2 = r0;
  u32 _b_2 = r1;
  WL_SPIN
    if (_a_2 == 0) {
      o[0] = 0;
    } else {
      o[0] = _b_2;
    }
  break;
  }
  return 1;
}

INLINE Term spin_57(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _n_0 = r0;
  Term _acc_0 = r1;
  WL_SPIN
    if (_n_0 == 0) {
      o[0] = _acc_0;
    } else {
      Term _p_0 = (_n_0 - 1);
      u64 _nd_0 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_0 + 0] = rfc_seal(e, _acc_0);
      e.mem[_nd_0 + 1] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
      r0 = _p_0;
      r1 = term_ctr(CID____Spec_Pair, _nd_0);
      _n_0 = r0;
      _acc_0 = r1;
      WL_AGAIN(spin_57);
    }
  break;
  }
  return 1;
}

INLINE Term spin_58(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _r_0 = r0;
  WL_SPIN
    if (term_aux(_r_0) == CID____Spec_Atom) {
      o[0] = term_ctr(CID_SCon, STAT_OFF + 19);
    } else {
      u64 _sp_0 = term_peek(e.mem, _r_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      o[0] = term_ctr(CID_SCon, STAT_OFF + 27);
    }
  break;
  }
  return 1;
}

INLINE Term spin_59(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _s_1 = r0;
  WL_SPIN
    if (term_aux(_s_1) == CID_SCon) {
      Term _fb_1[2];
      u64 _sp_1 = ctr_take(e, _s_1, 2, _fb_1);
      u32 _f_2 = _fb_1[0];
      Term _f_3 = _fb_1[1];
      if (_f_2 == 48) {
        spare_free(e, cls_fit(2), _sp_1);
        r0 = _f_3;
        _s_1 = r0;
        WL_AGAIN(spin_59);
      } else {
        u32 _10_0 = ((_f_2 >> 0) & 1);
        u32 _11_0 = ((_f_2 >> 1) & 1);
        u32 _11_1 = ((_f_2 >> 2) & 1);
        u32 _11_2 = ((_f_2 >> 3) & 1);
        u32 _11_3 = ((_f_2 >> 4) & 1);
        u32 _11_4 = ((_f_2 >> 5) & 1);
        u32 _11_5 = ((_f_2 >> 6) & 1);
        u32 _11_6 = ((_f_2 >> 7) & 1);
        u32 _11_7 = ((_f_2 >> 8) & 1);
        u32 _11_8 = ((_f_2 >> 9) & 1);
        u32 _11_9 = ((_f_2 >> 10) & 1);
        u32 _11_10 = ((_f_2 >> 11) & 1);
        u32 _11_11 = ((_f_2 >> 12) & 1);
        u32 _11_12 = ((_f_2 >> 13) & 1);
        u32 _11_13 = ((_f_2 >> 14) & 1);
        u32 _11_14 = ((_f_2 >> 15) & 1);
        u32 _11_15 = ((_f_2 >> 16) & 1);
        u32 _11_16 = ((_f_2 >> 17) & 1);
        u32 _11_17 = ((_f_2 >> 18) & 1);
        u32 _11_18 = ((_f_2 >> 19) & 1);
        u32 _11_19 = ((_f_2 >> 20) & 1);
        u32 _11_20 = ((_f_2 >> 21) & 1);
        u32 _11_21 = ((_f_2 >> 22) & 1);
        u32 _11_22 = ((_f_2 >> 23) & 1);
        u32 _11_23 = ((_f_2 >> 24) & 1);
        u32 _11_24 = ((_f_2 >> 25) & 1);
        u32 _11_25 = ((_f_2 >> 26) & 1);
        u32 _11_26 = ((_f_2 >> 27) & 1);
        u32 _11_27 = ((_f_2 >> 28) & 1);
        u32 _11_28 = ((_f_2 >> 29) & 1);
        u32 _11_29 = ((_f_2 >> 30) & 1);
        u32 _11_30 = ((_f_2 >> 31) & 1);
        u64 _nd_1 = _sp_1 >= HEAP_OFF ? _sp_1 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_1 + 0] = rfc_seal(e, (((u64)_10_0 << 0) | ((u64)_11_0 << 1) | ((u64)_11_1 << 2) | ((u64)_11_2 << 3) | ((u64)_11_3 << 4) | ((u64)_11_4 << 5) | ((u64)_11_5 << 6) | ((u64)_11_6 << 7) | ((u64)_11_7 << 8) | ((u64)_11_8 << 9) | ((u64)_11_9 << 10) | ((u64)_11_10 << 11) | ((u64)_11_11 << 12) | ((u64)_11_12 << 13) | ((u64)_11_13 << 14) | ((u64)_11_14 << 15) | ((u64)_11_15 << 16) | ((u64)_11_16 << 17) | ((u64)_11_17 << 18) | ((u64)_11_18 << 19) | ((u64)_11_19 << 20) | ((u64)_11_20 << 21) | ((u64)_11_21 << 22) | ((u64)_11_22 << 23) | ((u64)_11_23 << 24) | ((u64)_11_24 << 25) | ((u64)_11_25 << 26) | ((u64)_11_26 << 27) | ((u64)_11_27 << 28) | ((u64)_11_28 << 29) | ((u64)_11_29 << 30) | ((u64)_11_30 << 31)));
        e.mem[_nd_1 + 1] = rfc_seal(e, _f_3);
        o[0] = term_ctr(CID_SCon, _nd_1);
      }
    } else {
      o[0] = _s_1;
    }
  break;
  }
  return 1;
}

INLINE Term spin_60(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
  u32 wpoll = 0;
  u32 _m_0 = r0;
  Term _m_1 = r1;
  Term _d_0 = r2;
  WL_SPIN
    if (_m_0 == 0) {
      o[0] = _d_0;
    } else {
      o[0] = _m_1;
    }
  break;
  }
  return 1;
}

// Work
// ====

// A host self-jump is a tail call: as a loop, clang hoists constants badly.
#if !DEVICE
#undef  WL_SPIN
#undef  WL_SPUN
#undef  WL_AGAIN
#define WL_SPIN
#define WL_SPUN
#define WL_AGAIN    WL_JMP

typedef Term (PRESERVE(preserve_none) *WlFn)(WL_SIG);
#define WL_X(F) WL_FN WL_##F(WL_SIG);
WL_TABLE WL_X(FID_ENTER)
#undef WL_X
#define WL_X(F) WL_##F,
static const WlFn wl_tab[] = { WL_TABLE };
#undef WL_X
FAR Term work_loop(Env e, DEV Term* sp, Term t, u32 seq);
#endif

static Term work_loop(Env e, DEV Term* sp, Term t, u32 seq) {
  WL_BANK
  u32 rn = 0;
  r0 = t;
#if DEVICE
  u32 fid   = FID_ENTER;
  u32 wpoll = 0;
  WL_SPIN
  switch (fid) {
#else
  return WL_FID_ENTER(WL_ALL);
}
#endif

// Segments
// ========

// A task enters through its words: a continuation's results ride r0..
// and its parameters the stack; any other segment's parameters ride r0..

#if !DEVICE
  WL_CASE(FID_Gpu_forms)
    Term _t_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_t_0) == CID_Gpu_JLeaf) {
      u64 _sp_0 = term_peek(e.mem, _t_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      u32 _f_2 = e.mem[_sp_0 + 2];
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_t_0) == CID_Gpu_JPair) {
      u64 _sp_1 = term_peek(e.mem, _t_0);
      Term _f_3 = e.mem[_sp_1 + 0];
      Term _f_4 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_4;
        STK(1) = FID_Gpu_forms_k5;
        WL_PUSHN(2);
      } else {
        u64 _t_1 = task_node(e, FID_Gpu_forms_k5, WL_CONT, WL_IDX, 1);
        e.mem[_t_1 + 0] = _f_4;
        WL_CONT = term_tsk(FID_Gpu_forms_k5, _t_1);
        WL_IDX = 1;
      }
      r0 = _f_3;
      _t_0 = r0;
      WL_AGAIN(FID_Gpu_forms);
    } else {
      u64 _sp_2 = term_peek(e.mem, _t_0);
      Term _f_6 = e.mem[_sp_2 + 0];
      r0 = 1ull;
      WL_RETN(1);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_forms_k5)
    WL_POPN(1);
    Term _f_5 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_Gpu_forms_k6;
      WL_PUSHN(2);
    } else {
      u64 _t_2 = task_node(e, FID_Gpu_forms_k6, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _h_0;
      WL_CONT = term_tsk(FID_Gpu_forms_k6, _t_2);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_forms)) {
      u64 _t_3 = task_node(e, FID_Gpu_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _f_5;
      return term_tsk(FID_Gpu_forms, _t_3);
    }
    r0 = _f_5;
    WL_JMP(FID_Gpu_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_forms_k6)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_2 + _h_1) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_mscale)
    Term _w_0 = r0;
    Term _m_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_m_0) == CID_Telomare_W) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _m_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, nat_mul(e, _f_0, _w_0));
      r0 = term_ctr(CID_Telomare_W, _nd_0);
      WL_RETN(1);
    } else {
      Term _fb_1[3];
      u64 _sp_1 = ctr_take(e, _m_0, 3, _fb_1);
      Term _f_1 = _fb_1[0];
      Term _f_2 = _fb_1[1];
      Term _f_3 = _fb_1[2];
      spare_free(e, cls_fit(3), _sp_1);
      if (seq) {
        WL_ROOM(4);
        STK(0) = _w_0;
        STK(1) = _f_1;
        STK(2) = _f_3;
        STK(3) = FID_Telomare_mscale_k11;
        WL_PUSHN(4);
      } else {
        u64 _t_0 = task_node(e, FID_Telomare_mscale_k11, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _w_0;
        e.mem[_t_0 + 1] = _f_1;
        e.mem[_t_0 + 2] = _f_3;
        WL_CONT = term_tsk(FID_Telomare_mscale_k11, _t_0);
        WL_IDX = 3;
      }
      r0 = _w_0;
      r1 = _f_2;
      _w_0 = r0;
      _m_0 = r1;
      WL_AGAIN(FID_Telomare_mscale);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_mscale_k11)
    WL_POPN(3);
    Term _w_1 = STK(0);
    Term _f_4 = STK(1);
    Term _f_5 = STK(2);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _w_1;
      STK(1) = _f_4;
      STK(2) = _h_0;
      STK(3) = FID_Telomare_mscale_k12;
      WL_PUSHN(4);
    } else {
      u64 _t_1 = task_node(e, FID_Telomare_mscale_k12, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _w_1;
      e.mem[_t_1 + 1] = _f_4;
      e.mem[_t_1 + 2] = _h_0;
      WL_CONT = term_tsk(FID_Telomare_mscale_k12, _t_1);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_mscale)) {
      u64 _t_2 = task_node(e, FID_Telomare_mscale, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _w_1;
      e.mem[_t_2 + 1] = _f_5;
      return term_tsk(FID_Telomare_mscale, _t_2);
    }
    r0 = _w_1;
    r1 = _f_5;
    WL_JMP(FID_Telomare_mscale);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_mscale_k12)
    WL_POPN(3);
    Term _w_2 = STK(0);
    Term _f_6 = STK(1);
    Term _h_2 = STK(2);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_1 + 0] = rfc_seal(e, nat_mul(e, _f_6, _w_2));
    e.mem[_nd_1 + 1] = rfc_seal(e, _h_2);
    e.mem[_nd_1 + 2] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID_Telomare_MN, _nd_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_mmax)
    Term _a_0 = r0;
    Term _b_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_a_0) == CID_Telomare_W) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _a_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      if (term_aux(_b_0) == CID_Telomare_W) {
        Term _fb_1[1];
        u64 _sp_1 = ctr_take(e, _b_0, 1, _fb_1);
        Term _f_1 = _fb_1[0];
        u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_0 + 0] = rfc_seal(e, (_f_0 > _f_1 ? _f_0 : _f_1));
        spare_free(e, cls_fit(1), _sp_1);
        r0 = term_ctr(CID_Telomare_W, _nd_0);
        WL_RETN(1);
      } else {
        Term _fb_2[3];
        u64 _sp_2 = ctr_take(e, _b_0, 3, _fb_2);
        Term _f_2 = _fb_2[0];
        Term _f_3 = _fb_2[1];
        Term _f_4 = _fb_2[2];
        u64 _nd_1 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_1 + 0] = rfc_seal(e, _f_0);
        spare_free(e, cls_fit(3), _sp_2);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_0;
          STK(1) = _f_2;
          STK(2) = _f_4;
          STK(3) = FID_Telomare_mmax_k14;
          WL_PUSHN(4);
        } else {
          u64 _t_0 = task_node(e, FID_Telomare_mmax_k14, WL_CONT, WL_IDX, 1);
          e.mem[_t_0 + 0] = _f_0;
          e.mem[_t_0 + 1] = _f_2;
          e.mem[_t_0 + 2] = _f_4;
          WL_CONT = term_tsk(FID_Telomare_mmax_k14, _t_0);
          WL_IDX = 3;
        }
        r0 = term_ctr(CID_Telomare_W, _nd_1);
        r1 = _f_3;
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_Telomare_mmax);
      }
    } else {
      Term _fb_3[3];
      u64 _sp_3 = ctr_take(e, _a_0, 3, _fb_3);
      Term _f_10 = _fb_3[0];
      Term _f_11 = _fb_3[1];
      Term _f_12 = _fb_3[2];
      if (term_aux(_b_0) == CID_Telomare_W) {
        Term _fb_4[1];
        u64 _sp_4 = ctr_take(e, _b_0, 1, _fb_4);
        Term _f_13 = _fb_4[0];
        u64 _nd_4 = _sp_4 >= HEAP_OFF ? _sp_4 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_4 + 0] = rfc_seal(e, _f_13);
        spare_free(e, cls_fit(3), _sp_3);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_10;
          STK(1) = _f_12;
          STK(2) = _f_13;
          STK(3) = FID_Telomare_mmax_k16;
          WL_PUSHN(4);
        } else {
          u64 _t_3 = task_node(e, FID_Telomare_mmax_k16, WL_CONT, WL_IDX, 1);
          e.mem[_t_3 + 0] = _f_10;
          e.mem[_t_3 + 1] = _f_12;
          e.mem[_t_3 + 2] = _f_13;
          WL_CONT = term_tsk(FID_Telomare_mmax_k16, _t_3);
          WL_IDX = 3;
        }
        r0 = _f_11;
        r1 = term_ctr(CID_Telomare_W, _nd_4);
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_Telomare_mmax);
      } else {
        Term _fb_5[3];
        u64 _sp_5 = ctr_take(e, _b_0, 3, _fb_5);
        Term _f_19 = _fb_5[0];
        Term _f_20 = _fb_5[1];
        Term _f_21 = _fb_5[2];
        spare_free(e, cls_fit(3), _sp_5);
        spare_free(e, cls_fit(3), _sp_3);
        if (seq) {
          WL_ROOM(5);
          STK(0) = _f_10;
          STK(1) = _f_12;
          STK(2) = _f_19;
          STK(3) = _f_21;
          STK(4) = FID_Telomare_mmax_k18;
          WL_PUSHN(5);
        } else {
          u64 _t_6 = task_node(e, FID_Telomare_mmax_k18, WL_CONT, WL_IDX, 1);
          e.mem[_t_6 + 0] = _f_10;
          e.mem[_t_6 + 1] = _f_12;
          e.mem[_t_6 + 2] = _f_19;
          e.mem[_t_6 + 3] = _f_21;
          WL_CONT = term_tsk(FID_Telomare_mmax_k18, _t_6);
          WL_IDX = 4;
        }
        r0 = _f_11;
        r1 = _f_20;
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_Telomare_mmax);
      }
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_mmax_k14)
    WL_POPN(3);
    Term _f_5 = STK(0);
    Term _f_6 = STK(1);
    Term _f_7 = STK(2);
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_2 + 0] = rfc_seal(e, _f_5);
    if (seq) {
      WL_ROOM(4);
      STK(0) = _f_5;
      STK(1) = _f_6;
      STK(2) = _h_0;
      STK(3) = FID_Telomare_mmax_k15;
      WL_PUSHN(4);
    } else {
      u64 _t_1 = task_node(e, FID_Telomare_mmax_k15, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _f_5;
      e.mem[_t_1 + 1] = _f_6;
      e.mem[_t_1 + 2] = _h_0;
      WL_CONT = term_tsk(FID_Telomare_mmax_k15, _t_1);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_mmax)) {
      u64 _t_2 = task_node(e, FID_Telomare_mmax, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = term_ctr(CID_Telomare_W, _nd_2);
      e.mem[_t_2 + 1] = _f_7;
      return term_tsk(FID_Telomare_mmax, _t_2);
    }
    r0 = term_ctr(CID_Telomare_W, _nd_2);
    r1 = _f_7;
    WL_JMP(FID_Telomare_mmax);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_mmax_k15)
    WL_POPN(3);
    Term _f_8 = STK(0);
    Term _f_9 = STK(1);
    Term _h_2 = STK(2);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_3 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_3 + 0] = rfc_seal(e, (_f_8 > _f_9 ? _f_8 : _f_9));
    e.mem[_nd_3 + 1] = rfc_seal(e, _h_2);
    e.mem[_nd_3 + 2] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID_Telomare_MN, _nd_3);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_mmax_k16)
    WL_POPN(3);
    Term _f_14 = STK(0);
    Term _f_15 = STK(1);
    Term _f_16 = STK(2);
    Term _h_3 = r0;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_5 + 0] = rfc_seal(e, _f_16);
    if (seq) {
      WL_ROOM(4);
      STK(0) = _f_14;
      STK(1) = _f_16;
      STK(2) = _h_3;
      STK(3) = FID_Telomare_mmax_k17;
      WL_PUSHN(4);
    } else {
      u64 _t_4 = task_node(e, FID_Telomare_mmax_k17, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _f_14;
      e.mem[_t_4 + 1] = _f_16;
      e.mem[_t_4 + 2] = _h_3;
      WL_CONT = term_tsk(FID_Telomare_mmax_k17, _t_4);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_mmax)) {
      u64 _t_5 = task_node(e, FID_Telomare_mmax, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_15;
      e.mem[_t_5 + 1] = term_ctr(CID_Telomare_W, _nd_5);
      return term_tsk(FID_Telomare_mmax, _t_5);
    }
    r0 = _f_15;
    r1 = term_ctr(CID_Telomare_W, _nd_5);
    WL_JMP(FID_Telomare_mmax);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_mmax_k17)
    WL_POPN(3);
    Term _f_17 = STK(0);
    Term _f_18 = STK(1);
    Term _h_5 = STK(2);
    Term _h_4 = r0;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_6 + 0] = rfc_seal(e, (_f_17 > _f_18 ? _f_17 : _f_18));
    e.mem[_nd_6 + 1] = rfc_seal(e, _h_5);
    e.mem[_nd_6 + 2] = rfc_seal(e, _h_4);
    r0 = term_ctr(CID_Telomare_MN, _nd_6);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_mmax_k18)
    WL_POPN(4);
    Term _f_22 = STK(0);
    Term _f_23 = STK(1);
    Term _f_24 = STK(2);
    Term _f_25 = STK(3);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _f_22;
      STK(1) = _f_24;
      STK(2) = _h_6;
      STK(3) = FID_Telomare_mmax_k19;
      WL_PUSHN(4);
    } else {
      u64 _t_7 = task_node(e, FID_Telomare_mmax_k19, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _f_22;
      e.mem[_t_7 + 1] = _f_24;
      e.mem[_t_7 + 2] = _h_6;
      WL_CONT = term_tsk(FID_Telomare_mmax_k19, _t_7);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_mmax)) {
      u64 _t_8 = task_node(e, FID_Telomare_mmax, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_23;
      e.mem[_t_8 + 1] = _f_25;
      return term_tsk(FID_Telomare_mmax, _t_8);
    }
    r0 = _f_23;
    r1 = _f_25;
    WL_JMP(FID_Telomare_mmax);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_mmax_k19)
    WL_POPN(3);
    Term _f_26 = STK(0);
    Term _f_27 = STK(1);
    Term _h_8 = STK(2);
    Term _h_7 = r0;
    WL_OPEN
    u64 _nd_7 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_7 + 0] = rfc_seal(e, (_f_26 > _f_27 ? _f_26 : _f_27));
    e.mem[_nd_7 + 1] = rfc_seal(e, _h_8);
    e.mem[_nd_7 + 2] = rfc_seal(e, _h_7);
    r0 = term_ctr(CID_Telomare_MN, _nd_7);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_madd)
    Term _a_0 = r0;
    Term _b_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_a_0) == CID_Telomare_W) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _a_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      if (term_aux(_b_0) == CID_Telomare_W) {
        Term _fb_1[1];
        u64 _sp_1 = ctr_take(e, _b_0, 1, _fb_1);
        Term _f_1 = _fb_1[0];
        u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_0 + 0] = rfc_seal(e, nat_chk(e, _f_0 + _f_1));
        spare_free(e, cls_fit(1), _sp_1);
        r0 = term_ctr(CID_Telomare_W, _nd_0);
        WL_RETN(1);
      } else {
        Term _fb_2[3];
        u64 _sp_2 = ctr_take(e, _b_0, 3, _fb_2);
        Term _f_2 = _fb_2[0];
        Term _f_3 = _fb_2[1];
        Term _f_4 = _fb_2[2];
        u64 _nd_1 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_1 + 0] = rfc_seal(e, _f_0);
        spare_free(e, cls_fit(3), _sp_2);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_0;
          STK(1) = _f_2;
          STK(2) = _f_4;
          STK(3) = FID_Telomare_madd_k21;
          WL_PUSHN(4);
        } else {
          u64 _t_0 = task_node(e, FID_Telomare_madd_k21, WL_CONT, WL_IDX, 1);
          e.mem[_t_0 + 0] = _f_0;
          e.mem[_t_0 + 1] = _f_2;
          e.mem[_t_0 + 2] = _f_4;
          WL_CONT = term_tsk(FID_Telomare_madd_k21, _t_0);
          WL_IDX = 3;
        }
        r0 = term_ctr(CID_Telomare_W, _nd_1);
        r1 = _f_3;
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_Telomare_madd);
      }
    } else {
      Term _fb_3[3];
      u64 _sp_3 = ctr_take(e, _a_0, 3, _fb_3);
      Term _f_10 = _fb_3[0];
      Term _f_11 = _fb_3[1];
      Term _f_12 = _fb_3[2];
      if (term_aux(_b_0) == CID_Telomare_W) {
        Term _fb_4[1];
        u64 _sp_4 = ctr_take(e, _b_0, 1, _fb_4);
        Term _f_13 = _fb_4[0];
        u64 _nd_4 = _sp_4 >= HEAP_OFF ? _sp_4 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_4 + 0] = rfc_seal(e, _f_13);
        spare_free(e, cls_fit(3), _sp_3);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_10;
          STK(1) = _f_12;
          STK(2) = _f_13;
          STK(3) = FID_Telomare_madd_k23;
          WL_PUSHN(4);
        } else {
          u64 _t_3 = task_node(e, FID_Telomare_madd_k23, WL_CONT, WL_IDX, 1);
          e.mem[_t_3 + 0] = _f_10;
          e.mem[_t_3 + 1] = _f_12;
          e.mem[_t_3 + 2] = _f_13;
          WL_CONT = term_tsk(FID_Telomare_madd_k23, _t_3);
          WL_IDX = 3;
        }
        r0 = _f_11;
        r1 = term_ctr(CID_Telomare_W, _nd_4);
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_Telomare_madd);
      } else {
        Term _fb_5[3];
        u64 _sp_5 = ctr_take(e, _b_0, 3, _fb_5);
        Term _f_19 = _fb_5[0];
        Term _f_20 = _fb_5[1];
        Term _f_21 = _fb_5[2];
        spare_free(e, cls_fit(3), _sp_5);
        spare_free(e, cls_fit(3), _sp_3);
        if (seq) {
          WL_ROOM(5);
          STK(0) = _f_10;
          STK(1) = _f_12;
          STK(2) = _f_19;
          STK(3) = _f_21;
          STK(4) = FID_Telomare_madd_k25;
          WL_PUSHN(5);
        } else {
          u64 _t_6 = task_node(e, FID_Telomare_madd_k25, WL_CONT, WL_IDX, 1);
          e.mem[_t_6 + 0] = _f_10;
          e.mem[_t_6 + 1] = _f_12;
          e.mem[_t_6 + 2] = _f_19;
          e.mem[_t_6 + 3] = _f_21;
          WL_CONT = term_tsk(FID_Telomare_madd_k25, _t_6);
          WL_IDX = 4;
        }
        r0 = _f_11;
        r1 = _f_20;
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_Telomare_madd);
      }
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_madd_k21)
    WL_POPN(3);
    Term _f_5 = STK(0);
    Term _f_6 = STK(1);
    Term _f_7 = STK(2);
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_2 + 0] = rfc_seal(e, _f_5);
    if (seq) {
      WL_ROOM(4);
      STK(0) = _f_5;
      STK(1) = _f_6;
      STK(2) = _h_0;
      STK(3) = FID_Telomare_madd_k22;
      WL_PUSHN(4);
    } else {
      u64 _t_1 = task_node(e, FID_Telomare_madd_k22, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _f_5;
      e.mem[_t_1 + 1] = _f_6;
      e.mem[_t_1 + 2] = _h_0;
      WL_CONT = term_tsk(FID_Telomare_madd_k22, _t_1);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_madd)) {
      u64 _t_2 = task_node(e, FID_Telomare_madd, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = term_ctr(CID_Telomare_W, _nd_2);
      e.mem[_t_2 + 1] = _f_7;
      return term_tsk(FID_Telomare_madd, _t_2);
    }
    r0 = term_ctr(CID_Telomare_W, _nd_2);
    r1 = _f_7;
    WL_JMP(FID_Telomare_madd);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_madd_k22)
    WL_POPN(3);
    Term _f_8 = STK(0);
    Term _f_9 = STK(1);
    Term _h_2 = STK(2);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_3 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_3 + 0] = rfc_seal(e, nat_chk(e, _f_8 + _f_9));
    e.mem[_nd_3 + 1] = rfc_seal(e, _h_2);
    e.mem[_nd_3 + 2] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID_Telomare_MN, _nd_3);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_madd_k23)
    WL_POPN(3);
    Term _f_14 = STK(0);
    Term _f_15 = STK(1);
    Term _f_16 = STK(2);
    Term _h_3 = r0;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_5 + 0] = rfc_seal(e, _f_16);
    if (seq) {
      WL_ROOM(4);
      STK(0) = _f_14;
      STK(1) = _f_16;
      STK(2) = _h_3;
      STK(3) = FID_Telomare_madd_k24;
      WL_PUSHN(4);
    } else {
      u64 _t_4 = task_node(e, FID_Telomare_madd_k24, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _f_14;
      e.mem[_t_4 + 1] = _f_16;
      e.mem[_t_4 + 2] = _h_3;
      WL_CONT = term_tsk(FID_Telomare_madd_k24, _t_4);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_madd)) {
      u64 _t_5 = task_node(e, FID_Telomare_madd, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_15;
      e.mem[_t_5 + 1] = term_ctr(CID_Telomare_W, _nd_5);
      return term_tsk(FID_Telomare_madd, _t_5);
    }
    r0 = _f_15;
    r1 = term_ctr(CID_Telomare_W, _nd_5);
    WL_JMP(FID_Telomare_madd);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_madd_k24)
    WL_POPN(3);
    Term _f_17 = STK(0);
    Term _f_18 = STK(1);
    Term _h_5 = STK(2);
    Term _h_4 = r0;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_6 + 0] = rfc_seal(e, nat_chk(e, _f_17 + _f_18));
    e.mem[_nd_6 + 1] = rfc_seal(e, _h_5);
    e.mem[_nd_6 + 2] = rfc_seal(e, _h_4);
    r0 = term_ctr(CID_Telomare_MN, _nd_6);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_madd_k25)
    WL_POPN(4);
    Term _f_22 = STK(0);
    Term _f_23 = STK(1);
    Term _f_24 = STK(2);
    Term _f_25 = STK(3);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _f_22;
      STK(1) = _f_24;
      STK(2) = _h_6;
      STK(3) = FID_Telomare_madd_k26;
      WL_PUSHN(4);
    } else {
      u64 _t_7 = task_node(e, FID_Telomare_madd_k26, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _f_22;
      e.mem[_t_7 + 1] = _f_24;
      e.mem[_t_7 + 2] = _h_6;
      WL_CONT = term_tsk(FID_Telomare_madd_k26, _t_7);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_madd)) {
      u64 _t_8 = task_node(e, FID_Telomare_madd, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_23;
      e.mem[_t_8 + 1] = _f_25;
      return term_tsk(FID_Telomare_madd, _t_8);
    }
    r0 = _f_23;
    r1 = _f_25;
    WL_JMP(FID_Telomare_madd);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_madd_k26)
    WL_POPN(3);
    Term _f_26 = STK(0);
    Term _f_27 = STK(1);
    Term _h_8 = STK(2);
    Term _h_7 = r0;
    WL_OPEN
    u64 _nd_7 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_7 + 0] = rfc_seal(e, nat_chk(e, _f_26 + _f_27));
    e.mem[_nd_7 + 1] = rfc_seal(e, _h_8);
    e.mem[_nd_7 + 2] = rfc_seal(e, _h_7);
    r0 = term_ctr(CID_Telomare_MN, _nd_7);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_answer)
    Term _rs_0 = r0;
    Term _t_0 = r1;
    Term _f_0 = r2;
    Term _m_0 = r3;
    Term _d_0 = r4;
    u32 _c_0 = r5;
    WL_OPEN
    if (term_aux(_rs_0) == CID_Nil) {
      term_sink(e, _t_0);
      _f_0 = term_keep(e, _f_0, 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_0;
        STK(1) = _m_0;
        STK(2) = FID_Gpu_answer_k28;
        WL_PUSHN(3);
      } else {
        u64 _t_1 = task_node(e, FID_Gpu_answer_k28, WL_CONT, WL_IDX, 1);
        e.mem[_t_1 + 0] = _f_0;
        e.mem[_t_1 + 1] = _m_0;
        WL_CONT = term_tsk(FID_Gpu_answer_k28, _t_1);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
        u64 _t_2 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
        e.mem[_t_2 + 0] = _f_0;
        e.mem[_t_2 + 1] = _m_0;
        e.mem[_t_2 + 2] = _d_0;
        e.mem[_t_2 + 3] = _c_0;
        return term_tsk(FID_Telomare_pexec, _t_2);
      }
      r0 = _f_0;
      r1 = _m_0;
      r2 = _d_0;
      r3 = _c_0;
      WL_JMP(FID_Telomare_pexec);
    } else {
      Term _fb_21[2];
      u64 _sp_21 = ctr_take(e, _rs_0, 2, _fb_21);
      Term _f_38 = _fb_21[0];
      Term _f_39 = _fb_21[1];
      term_sink(e, _f_0);
      term_sink(e, _m_0);
      term_sink(e, _d_0);
      spare_free(e, cls_fit(2), _sp_21);
      if (seq) {
        WL_ROOM(4);
        STK(0) = _f_38;
        STK(1) = _f_39;
        STK(2) = _t_0;
        STK(3) = FID_Gpu_answer_k29;
        WL_PUSHN(4);
      } else {
        u64 _t_3 = task_node(e, FID_Gpu_answer_k29, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_38;
        e.mem[_t_3 + 1] = _f_39;
        e.mem[_t_3 + 2] = _t_0;
        WL_CONT = term_tsk(FID_Gpu_answer_k29, _t_3);
        WL_IDX = 3;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Gpu_forms)) {
        u64 _t_4 = task_node(e, FID_Gpu_forms, WL_CONT, WL_IDX, 0);
        e.mem[_t_4 + 0] = _t_0;
        return term_tsk(FID_Gpu_forms, _t_4);
      }
      r0 = _t_0;
      WL_JMP(FID_Gpu_forms);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_answer_k28)
    WL_POPN(2);
    Term _f_1 = STK(0);
    Term _m_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_4(e, _o_0, _h_0, _f_1) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    Term _o_1[1];
    if (spin_5(e, _o_1, _v_0, _m_1) == 0) {
      return 0;
    }
    r0 = _o_1[0];
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_answer_k29)
    WL_POPN(3);
    Term _f_40 = STK(0);
    Term _f_41 = STK(1);
    Term _t_5 = STK(2);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_0 + 0] = rfc_seal(e, _t_5);
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, term_ctr(CID_Gpu_W, _nd_0));
    e.mem[_nd_1 + 1] = rfc_seal(e, term_pak(CID_Nil, 0));
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _f_40);
    e.mem[_nd_2 + 1] = rfc_seal(e, _f_41);
    Term _o_9[1];
    if (spin_6(e, _o_9, nat_mul(e, 3ull, _h_1), term_ctr(CID_Con, _nd_1), term_ctr(CID_Con, _nd_2), term_pak(CID_Nil, 0)) == 0) {
      return 0;
    }
    r0 = _o_9[0];
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_flat)
    Term _t_0 = r0;
    Term _acc_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_t_0) == CID_Gpu_JLeaf) {
      Term _fb_0[3];
      u64 _sp_0 = ctr_take(e, _t_0, 3, _fb_0);
      Term _f_0 = _fb_0[0];
      Term _f_1 = _fb_0[1];
      u32 _f_2 = _fb_0[2];
      u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(3));
      e.mem[_nd_0 + 0] = rfc_seal(e, _f_0);
      e.mem[_nd_0 + 1] = rfc_seal(e, _f_1);
      e.mem[_nd_0 + 2] = rfc_seal(e, _f_2);
      u64 _nd_1 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_1 + 0] = rfc_seal(e, term_ctr(CID_Gpu_Job, _nd_0));
      e.mem[_nd_1 + 1] = rfc_seal(e, _acc_0);
      r0 = term_ctr(CID_Con, _nd_1);
      WL_RETN(1);
    } else if (term_aux(_t_0) == CID_Gpu_JPair) {
      Term _fb_1[2];
      u64 _sp_1 = ctr_take(e, _t_0, 2, _fb_1);
      Term _f_3 = _fb_1[0];
      Term _f_4 = _fb_1[1];
      spare_free(e, cls_fit(2), _sp_1);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_3;
        STK(1) = FID_Gpu_flat_k31;
        WL_PUSHN(2);
      } else {
        u64 _t_1 = task_node(e, FID_Gpu_flat_k31, WL_CONT, WL_IDX, 1);
        e.mem[_t_1 + 0] = _f_3;
        WL_CONT = term_tsk(FID_Gpu_flat_k31, _t_1);
        WL_IDX = 1;
      }
      r0 = _f_4;
      r1 = _acc_0;
      _t_0 = r0;
      _acc_0 = r1;
      WL_AGAIN(FID_Gpu_flat);
    } else {
      Term _fb_2[1];
      u64 _sp_2 = ctr_take(e, _t_0, 1, _fb_2);
      Term _f_6 = _fb_2[0];
      term_sink(e, _f_6);
      spare_free(e, cls_fit(1), _sp_2);
      r0 = _acc_0;
      WL_RETN(1);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_flat_k31)
    WL_POPN(1);
    Term _f_5 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_flat)) {
      u64 _t_2 = task_node(e, FID_Gpu_flat, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_5;
      e.mem[_t_2 + 1] = _h_0;
      return term_tsk(FID_Gpu_flat, _t_2);
    }
    r0 = _f_5;
    r1 = _h_0;
    WL_JMP(FID_Gpu_flat);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cat)
    Term _p_0 = r0;
    Term _q_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_p_0) == CID_Telomare_PEnd) {
      r0 = _q_0;
      WL_RETN(1);
    } else if (term_aux(_p_0) == CID_Telomare_PL) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _p_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      spare_free(e, cls_fit(1), _sp_0);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_cat_k41;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_Telomare_cat_k41, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_cat_k41, _t_0);
        WL_IDX = 0;
      }
      r0 = _f_0;
      r1 = _q_0;
      _p_0 = r0;
      _q_0 = r1;
      WL_AGAIN(FID_Telomare_cat);
    } else {
      Term _fb_1[1];
      u64 _sp_1 = ctr_take(e, _p_0, 1, _fb_1);
      Term _f_1 = _fb_1[0];
      spare_free(e, cls_fit(1), _sp_1);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_cat_k42;
        WL_PUSHN(1);
      } else {
        u64 _t_1 = task_node(e, FID_Telomare_cat_k42, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_cat_k42, _t_1);
        WL_IDX = 0;
      }
      r0 = _f_1;
      r1 = _q_0;
      _p_0 = r0;
      _q_0 = r1;
      WL_AGAIN(FID_Telomare_cat);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cat_k41)
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_0);
    r0 = term_ctr(CID_Telomare_PL, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cat_k42)
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_1 + 0] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID_Telomare_PR, _nd_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lseq)
    Term _a_0 = r0;
    Term _a_1 = r1;
    Term _b_0 = r2;
    Term _b_1 = r3;
    WL_OPEN
    Term _v_0 = 0;
    _b_0 = term_keep(e, _b_0, 1);
    Term _o_0[1];
    if (spin_10(e, _o_0, _b_0, _b_1) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    if (seq) {
      WL_ROOM(5);
      STK(0) = _a_0;
      STK(1) = _a_1;
      STK(2) = _b_0;
      STK(3) = _b_1;
      STK(4) = FID_Telomare_lseq_k46;
      WL_PUSHN(5);
    } else {
      u64 _t_0 = task_node(e, FID_Telomare_lseq_k46, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _a_0;
      e.mem[_t_0 + 1] = _a_1;
      e.mem[_t_0 + 2] = _b_0;
      e.mem[_t_0 + 3] = _b_1;
      WL_CONT = term_tsk(FID_Telomare_lseq_k46, _t_0);
      WL_IDX = 4;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_maxw)) {
      u64 _t_1 = task_node(e, FID_Telomare_maxw, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _v_0;
      return term_tsk(FID_Telomare_maxw, _t_1);
    }
    r0 = _v_0;
    WL_JMP(FID_Telomare_maxw);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lseq_k46)
    WL_POPN(4);
    Term _a_2 = STK(0);
    Term _a_3 = STK(1);
    Term _b_2 = STK(2);
    Term _b_3 = STK(3);
    Term _h_0 = r0;
    WL_OPEN
    Term _v_1 = 0;
    _a_2 = term_keep(e, _a_2, 1);
    Term _o_1[1];
    if (spin_10(e, _o_1, _a_2, _a_3) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    if (seq) {
      WL_ROOM(5);
      STK(0) = _a_2;
      STK(1) = _a_3;
      STK(2) = _b_2;
      STK(3) = _b_3;
      STK(4) = FID_Telomare_lseq_k47;
      WL_PUSHN(5);
    } else {
      u64 _t_2 = task_node(e, FID_Telomare_lseq_k47, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _a_2;
      e.mem[_t_2 + 1] = _a_3;
      e.mem[_t_2 + 2] = _b_2;
      e.mem[_t_2 + 3] = _b_3;
      WL_CONT = term_tsk(FID_Telomare_lseq_k47, _t_2);
      WL_IDX = 4;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_mscale)) {
      u64 _t_3 = task_node(e, FID_Telomare_mscale, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _h_0;
      e.mem[_t_3 + 1] = _v_1;
      return term_tsk(FID_Telomare_mscale, _t_3);
    }
    r0 = _h_0;
    r1 = _v_1;
    WL_JMP(FID_Telomare_mscale);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lseq_k47)
    WL_POPN(4);
    Term _a_4 = STK(0);
    Term _a_5 = STK(1);
    Term _b_4 = STK(2);
    Term _b_5 = STK(3);
    Term _h_1 = r0;
    WL_OPEN
    Term _v_2 = 0;
    _b_4 = term_keep(e, _b_4, 1);
    Term _o_2[1];
    if (spin_10(e, _o_2, _b_4, _b_5) == 0) {
      return 0;
    }
    _v_2 = _o_2[0];
    if (seq) {
      WL_ROOM(6);
      STK(0) = _a_4;
      STK(1) = _a_5;
      STK(2) = _b_4;
      STK(3) = _b_5;
      STK(4) = _h_1;
      STK(5) = FID_Telomare_lseq_k48;
      WL_PUSHN(6);
    } else {
      u64 _t_4 = task_node(e, FID_Telomare_lseq_k48, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _a_4;
      e.mem[_t_4 + 1] = _a_5;
      e.mem[_t_4 + 2] = _b_4;
      e.mem[_t_4 + 3] = _b_5;
      e.mem[_t_4 + 4] = _h_1;
      WL_CONT = term_tsk(FID_Telomare_lseq_k48, _t_4);
      WL_IDX = 5;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_maxw)) {
      u64 _t_5 = task_node(e, FID_Telomare_maxw, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _v_2;
      return term_tsk(FID_Telomare_maxw, _t_5);
    }
    r0 = _v_2;
    WL_JMP(FID_Telomare_maxw);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lseq_k48)
    WL_POPN(5);
    Term _a_6 = STK(0);
    Term _a_7 = STK(1);
    Term _b_6 = STK(2);
    Term _b_7 = STK(3);
    Term _h_3 = STK(4);
    Term _h_2 = r0;
    WL_OPEN
    Term _v_3 = 0;
    Term _o_3[1];
    if (spin_11(e, _o_3, _a_6, _a_7) == 0) {
      return 0;
    }
    _v_3 = _o_3[0];
    Term _v_4 = 0;
    Term _o_4[1];
    if (spin_11(e, _o_4, _b_6, _b_7) == 0) {
      return 0;
    }
    _v_4 = _o_4[0];
    r0 = _h_3;
    r1 = nat_chk(e, nat_mul(e, _v_3, _h_2) + _v_4);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_width)
    Term _t_0 = r0;
    u32 _n_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_t_0) == CID_Gpu_JLeaf) {
      u64 _sp_0 = term_peek(e.mem, _t_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      u32 _f_2 = e.mem[_sp_0 + 2];
      r0 = U32_BIN(_n_0, +, 1ull);
      WL_RETN(1);
    } else if (term_aux(_t_0) == CID_Gpu_JPair) {
      u64 _sp_1 = term_peek(e.mem, _t_0);
      Term _f_3 = e.mem[_sp_1 + 0];
      Term _f_4 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_3;
        STK(1) = FID_Gpu_width_k58;
        WL_PUSHN(2);
      } else {
        u64 _t_1 = task_node(e, FID_Gpu_width_k58, WL_CONT, WL_IDX, 1);
        e.mem[_t_1 + 0] = _f_3;
        WL_CONT = term_tsk(FID_Gpu_width_k58, _t_1);
        WL_IDX = 1;
      }
      r0 = _f_4;
      r1 = _n_0;
      _t_0 = r0;
      _n_0 = r1;
      WL_AGAIN(FID_Gpu_width);
    } else {
      u64 _sp_2 = term_peek(e.mem, _t_0);
      Term _f_6 = e.mem[_sp_2 + 0];
      r0 = _n_0;
      WL_RETN(1);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_width_k58)
    WL_POPN(1);
    Term _f_5 = STK(0);
    u32 _h_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_width)) {
      u64 _t_2 = task_node(e, FID_Gpu_width, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_5;
      e.mem[_t_2 + 1] = _h_0;
      return term_tsk(FID_Gpu_width, _t_2);
    }
    r0 = _f_5;
    r1 = _h_0;
    WL_JMP(FID_Gpu_width);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect)
    Term _f_0 = r0;
    Term _m_0 = r1;
    Term _d_0 = r2;
    u32 _c_0 = r3;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_Telomare_On) {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _f_0, 2, _fb_0);
      Term _f_1 = _fb_0[0];
      Term _f_2 = _fb_0[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_1 = term_peek(e.mem, _m_0);
        Term _f_3 = e.mem[_sp_1 + 0];
        Term _v_0 = 0;
        Term _o_2[1];
        if (spin_12(e, _o_2, _f_1, _d_0) == 0) {
          return 0;
        }
        _v_0 = _o_2[0];
        spare_free(e, cls_fit(2), _sp_0);
        r0 = _f_2;
        r1 = _f_3;
        r2 = _v_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_collect);
      } else {
        u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_0 + 0] = rfc_seal(e, _f_1);
        e.mem[_nd_0 + 1] = rfc_seal(e, _f_2);
        u64 _nd_1 = heap_alloc(e, cls_fit(3));
        e.mem[_nd_1 + 0] = rfc_seal(e, term_ctr(CID_Telomare_On, _nd_0));
        e.mem[_nd_1 + 1] = rfc_seal(e, _d_0);
        e.mem[_nd_1 + 2] = rfc_seal(e, _c_0);
        r0 = term_ctr(CID_Gpu_JLeaf, _nd_1);
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Dup) {
      Term _fb_5[2];
      u64 _sp_6 = ctr_take(e, _f_0, 2, _fb_5);
      Term _f_10 = _fb_5[0];
      Term _f_11 = _fb_5[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        u64 _sp_7 = term_peek(e.mem, _m_0);
        Term _f_12 = e.mem[_sp_7 + 0];
        Term _f_13 = e.mem[_sp_7 + 1];
        _d_0 = term_keep(e, _d_0, 1);
        spare_free(e, cls_fit(2), _sp_6);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_11;
          STK(1) = _f_13;
          STK(2) = _d_0;
          STK(3) = FID_Gpu_collect_k69;
          WL_PUSHN(4);
        } else {
          u64 _t_0 = task_node(e, FID_Gpu_collect_k69, WL_CONT, WL_IDX, 1);
          e.mem[_t_0 + 0] = _f_11;
          e.mem[_t_0 + 1] = _f_13;
          e.mem[_t_0 + 2] = _d_0;
          WL_CONT = term_tsk(FID_Gpu_collect_k69, _t_0);
          WL_IDX = 3;
        }
        r0 = _f_10;
        r1 = _f_12;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_collect);
      } else if (term_aux(_m_0) == CID_Telomare_PFork) {
        u64 _sp_8 = term_peek(e.mem, _m_0);
        Term _f_16 = e.mem[_sp_8 + 0];
        Term _f_17 = e.mem[_sp_8 + 1];
        _d_0 = term_keep(e, _d_0, 1);
        spare_free(e, cls_fit(2), _sp_6);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_11;
          STK(1) = _f_17;
          STK(2) = _d_0;
          STK(3) = FID_Gpu_collect_k71;
          WL_PUSHN(4);
        } else {
          u64 _t_3 = task_node(e, FID_Gpu_collect_k71, WL_CONT, WL_IDX, 1);
          e.mem[_t_3 + 0] = _f_11;
          e.mem[_t_3 + 1] = _f_17;
          e.mem[_t_3 + 2] = _d_0;
          WL_CONT = term_tsk(FID_Gpu_collect_k71, _t_3);
          WL_IDX = 3;
        }
        r0 = _f_10;
        r1 = _f_16;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_collect);
      } else {
        u64 _nd_4 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_4 + 0] = rfc_seal(e, _f_10);
        e.mem[_nd_4 + 1] = rfc_seal(e, _f_11);
        u64 _nd_5 = heap_alloc(e, cls_fit(3));
        e.mem[_nd_5 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Dup, _nd_4));
        e.mem[_nd_5 + 1] = rfc_seal(e, _d_0);
        e.mem[_nd_5 + 2] = rfc_seal(e, _c_0);
        r0 = term_ctr(CID_Gpu_JLeaf, _nd_5);
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Par) {
      Term _fb_6[2];
      u64 _sp_9 = ctr_take(e, _f_0, 2, _fb_6);
      Term _f_20 = _fb_6[0];
      Term _f_21 = _fb_6[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        u64 _sp_10 = term_peek(e.mem, _m_0);
        Term _f_22 = e.mem[_sp_10 + 0];
        Term _f_23 = e.mem[_sp_10 + 1];
        if (term_aux(_d_0) == CID____Spec_Atom) {
          spare_free(e, cls_fit(2), _sp_9);
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_21;
            STK(1) = _f_23;
            STK(2) = FID_Gpu_collect_k73;
            WL_PUSHN(3);
          } else {
            u64 _t_6 = task_node(e, FID_Gpu_collect_k73, WL_CONT, WL_IDX, 1);
            e.mem[_t_6 + 0] = _f_21;
            e.mem[_t_6 + 1] = _f_23;
            WL_CONT = term_tsk(FID_Gpu_collect_k73, _t_6);
            WL_IDX = 2;
          }
          r0 = _f_20;
          r1 = _f_22;
          r2 = term_pak(CID____Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        } else {
          Term _fb_7[2];
          u64 _sp_11 = ctr_take(e, _d_0, 2, _fb_7);
          Term _f_26 = _fb_7[0];
          Term _f_27 = _fb_7[1];
          spare_free(e, cls_fit(2), _sp_11);
          spare_free(e, cls_fit(2), _sp_9);
          if (seq) {
            WL_ROOM(4);
            STK(0) = _f_21;
            STK(1) = _f_23;
            STK(2) = _f_27;
            STK(3) = FID_Gpu_collect_k75;
            WL_PUSHN(4);
          } else {
            u64 _t_9 = task_node(e, FID_Gpu_collect_k75, WL_CONT, WL_IDX, 1);
            e.mem[_t_9 + 0] = _f_21;
            e.mem[_t_9 + 1] = _f_23;
            e.mem[_t_9 + 2] = _f_27;
            WL_CONT = term_tsk(FID_Gpu_collect_k75, _t_9);
            WL_IDX = 3;
          }
          r0 = _f_20;
          r1 = _f_22;
          r2 = _f_26;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        }
      } else if (term_aux(_m_0) == CID_Telomare_PFork) {
        u64 _sp_12 = term_peek(e.mem, _m_0);
        Term _f_31 = e.mem[_sp_12 + 0];
        Term _f_32 = e.mem[_sp_12 + 1];
        if (term_aux(_d_0) == CID____Spec_Atom) {
          spare_free(e, cls_fit(2), _sp_9);
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_21;
            STK(1) = _f_32;
            STK(2) = FID_Gpu_collect_k77;
            WL_PUSHN(3);
          } else {
            u64 _t_12 = task_node(e, FID_Gpu_collect_k77, WL_CONT, WL_IDX, 1);
            e.mem[_t_12 + 0] = _f_21;
            e.mem[_t_12 + 1] = _f_32;
            WL_CONT = term_tsk(FID_Gpu_collect_k77, _t_12);
            WL_IDX = 2;
          }
          r0 = _f_20;
          r1 = _f_31;
          r2 = term_pak(CID____Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        } else {
          Term _fb_8[2];
          u64 _sp_13 = ctr_take(e, _d_0, 2, _fb_8);
          Term _f_35 = _fb_8[0];
          Term _f_36 = _fb_8[1];
          spare_free(e, cls_fit(2), _sp_13);
          spare_free(e, cls_fit(2), _sp_9);
          if (seq) {
            WL_ROOM(4);
            STK(0) = _f_21;
            STK(1) = _f_32;
            STK(2) = _f_36;
            STK(3) = FID_Gpu_collect_k79;
            WL_PUSHN(4);
          } else {
            u64 _t_15 = task_node(e, FID_Gpu_collect_k79, WL_CONT, WL_IDX, 1);
            e.mem[_t_15 + 0] = _f_21;
            e.mem[_t_15 + 1] = _f_32;
            e.mem[_t_15 + 2] = _f_36;
            WL_CONT = term_tsk(FID_Gpu_collect_k79, _t_15);
            WL_IDX = 3;
          }
          r0 = _f_20;
          r1 = _f_31;
          r2 = _f_35;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        }
      } else {
        u64 _nd_10 = _sp_9 >= HEAP_OFF ? _sp_9 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_10 + 0] = rfc_seal(e, _f_20);
        e.mem[_nd_10 + 1] = rfc_seal(e, _f_21);
        u64 _nd_11 = heap_alloc(e, cls_fit(3));
        e.mem[_nd_11 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Par, _nd_10));
        e.mem[_nd_11 + 1] = rfc_seal(e, _d_0);
        e.mem[_nd_11 + 2] = rfc_seal(e, _c_0);
        r0 = term_ctr(CID_Gpu_JLeaf, _nd_11);
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Swp) {
      Term _fb_9[2];
      u64 _sp_14 = ctr_take(e, _f_0, 2, _fb_9);
      Term _f_40 = _fb_9[0];
      Term _f_41 = _fb_9[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        u64 _sp_15 = term_peek(e.mem, _m_0);
        Term _f_42 = e.mem[_sp_15 + 0];
        Term _f_43 = e.mem[_sp_15 + 1];
        if (term_aux(_d_0) == CID____Spec_Atom) {
          spare_free(e, cls_fit(2), _sp_14);
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_41;
            STK(1) = _f_43;
            STK(2) = FID_Gpu_collect_k81;
            WL_PUSHN(3);
          } else {
            u64 _t_18 = task_node(e, FID_Gpu_collect_k81, WL_CONT, WL_IDX, 1);
            e.mem[_t_18 + 0] = _f_41;
            e.mem[_t_18 + 1] = _f_43;
            WL_CONT = term_tsk(FID_Gpu_collect_k81, _t_18);
            WL_IDX = 2;
          }
          r0 = _f_40;
          r1 = _f_42;
          r2 = term_pak(CID____Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        } else {
          Term _fb_10[2];
          u64 _sp_16 = ctr_take(e, _d_0, 2, _fb_10);
          Term _f_46 = _fb_10[0];
          Term _f_47 = _fb_10[1];
          spare_free(e, cls_fit(2), _sp_16);
          spare_free(e, cls_fit(2), _sp_14);
          if (seq) {
            WL_ROOM(4);
            STK(0) = _f_41;
            STK(1) = _f_43;
            STK(2) = _f_46;
            STK(3) = FID_Gpu_collect_k83;
            WL_PUSHN(4);
          } else {
            u64 _t_21 = task_node(e, FID_Gpu_collect_k83, WL_CONT, WL_IDX, 1);
            e.mem[_t_21 + 0] = _f_41;
            e.mem[_t_21 + 1] = _f_43;
            e.mem[_t_21 + 2] = _f_46;
            WL_CONT = term_tsk(FID_Gpu_collect_k83, _t_21);
            WL_IDX = 3;
          }
          r0 = _f_40;
          r1 = _f_42;
          r2 = _f_47;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        }
      } else if (term_aux(_m_0) == CID_Telomare_PFork) {
        u64 _sp_17 = term_peek(e.mem, _m_0);
        Term _f_51 = e.mem[_sp_17 + 0];
        Term _f_52 = e.mem[_sp_17 + 1];
        if (term_aux(_d_0) == CID____Spec_Atom) {
          spare_free(e, cls_fit(2), _sp_14);
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_41;
            STK(1) = _f_52;
            STK(2) = FID_Gpu_collect_k85;
            WL_PUSHN(3);
          } else {
            u64 _t_24 = task_node(e, FID_Gpu_collect_k85, WL_CONT, WL_IDX, 1);
            e.mem[_t_24 + 0] = _f_41;
            e.mem[_t_24 + 1] = _f_52;
            WL_CONT = term_tsk(FID_Gpu_collect_k85, _t_24);
            WL_IDX = 2;
          }
          r0 = _f_40;
          r1 = _f_51;
          r2 = term_pak(CID____Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        } else {
          Term _fb_11[2];
          u64 _sp_18 = ctr_take(e, _d_0, 2, _fb_11);
          Term _f_55 = _fb_11[0];
          Term _f_56 = _fb_11[1];
          spare_free(e, cls_fit(2), _sp_18);
          spare_free(e, cls_fit(2), _sp_14);
          if (seq) {
            WL_ROOM(4);
            STK(0) = _f_41;
            STK(1) = _f_52;
            STK(2) = _f_55;
            STK(3) = FID_Gpu_collect_k87;
            WL_PUSHN(4);
          } else {
            u64 _t_27 = task_node(e, FID_Gpu_collect_k87, WL_CONT, WL_IDX, 1);
            e.mem[_t_27 + 0] = _f_41;
            e.mem[_t_27 + 1] = _f_52;
            e.mem[_t_27 + 2] = _f_55;
            WL_CONT = term_tsk(FID_Gpu_collect_k87, _t_27);
            WL_IDX = 3;
          }
          r0 = _f_40;
          r1 = _f_51;
          r2 = _f_56;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        }
      } else {
        u64 _nd_16 = _sp_14 >= HEAP_OFF ? _sp_14 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_16 + 0] = rfc_seal(e, _f_40);
        e.mem[_nd_16 + 1] = rfc_seal(e, _f_41);
        u64 _nd_17 = heap_alloc(e, cls_fit(3));
        e.mem[_nd_17 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Swp, _nd_16));
        e.mem[_nd_17 + 1] = rfc_seal(e, _d_0);
        e.mem[_nd_17 + 2] = rfc_seal(e, _c_0);
        r0 = term_ctr(CID_Gpu_JLeaf, _nd_17);
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_Telomare_KR) {
      Term _fb_12[1];
      u64 _sp_19 = ctr_take(e, _f_0, 1, _fb_12);
      Term _f_60 = _fb_12[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_20 = term_peek(e.mem, _m_0);
        Term _f_61 = e.mem[_sp_20 + 0];
        spare_free(e, cls_fit(1), _sp_19);
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_Gpu_collect_k89;
          WL_PUSHN(1);
        } else {
          u64 _t_30 = task_node(e, FID_Gpu_collect_k89, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_Gpu_collect_k89, _t_30);
          WL_IDX = 0;
        }
        r0 = _f_60;
        r1 = _f_61;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_collect);
      } else {
        u64 _nd_19 = _sp_19 >= HEAP_OFF ? _sp_19 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_19 + 0] = rfc_seal(e, _f_60);
        u64 _nd_20 = heap_alloc(e, cls_fit(3));
        e.mem[_nd_20 + 0] = rfc_seal(e, term_ctr(CID_Telomare_KR, _nd_19));
        e.mem[_nd_20 + 1] = rfc_seal(e, _d_0);
        e.mem[_nd_20 + 2] = rfc_seal(e, _c_0);
        r0 = term_ctr(CID_Gpu_JLeaf, _nd_20);
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_Telomare_KL) {
      Term _fb_13[1];
      u64 _sp_21 = ctr_take(e, _f_0, 1, _fb_13);
      Term _f_62 = _fb_13[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_22 = term_peek(e.mem, _m_0);
        Term _f_63 = e.mem[_sp_22 + 0];
        spare_free(e, cls_fit(1), _sp_21);
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_Gpu_collect_k90;
          WL_PUSHN(1);
        } else {
          u64 _t_31 = task_node(e, FID_Gpu_collect_k90, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_Gpu_collect_k90, _t_31);
          WL_IDX = 0;
        }
        r0 = _f_62;
        r1 = _f_63;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_collect);
      } else {
        u64 _nd_22 = _sp_21 >= HEAP_OFF ? _sp_21 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_22 + 0] = rfc_seal(e, _f_62);
        u64 _nd_23 = heap_alloc(e, cls_fit(3));
        e.mem[_nd_23 + 0] = rfc_seal(e, term_ctr(CID_Telomare_KL, _nd_22));
        e.mem[_nd_23 + 1] = rfc_seal(e, _d_0);
        e.mem[_nd_23 + 2] = rfc_seal(e, _c_0);
        r0 = term_ctr(CID_Gpu_JLeaf, _nd_23);
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Sel) {
      Term _fb_14[2];
      u64 _sp_23 = ctr_take(e, _f_0, 2, _fb_14);
      Term _f_64 = _fb_14[0];
      Term _f_65 = _fb_14[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_24 = term_peek(e.mem, _m_0);
        Term _f_66 = e.mem[_sp_24 + 0];
        u32 _v_3 = 0;
        Term _o_3[1];
        if (spin_15(e, _o_3, _f_64, _d_0) == 0) {
          return 0;
        }
        _v_3 = (u32)_o_3[0];
        spare_free(e, cls_fit(2), _sp_23);
        r0 = _f_65;
        r1 = _f_66;
        r2 = _d_0;
        r3 = _v_3;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_collect);
      } else {
        u64 _nd_24 = _sp_23 >= HEAP_OFF ? _sp_23 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_24 + 0] = rfc_seal(e, _f_64);
        e.mem[_nd_24 + 1] = rfc_seal(e, _f_65);
        u64 _nd_25 = heap_alloc(e, cls_fit(3));
        e.mem[_nd_25 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Sel, _nd_24));
        e.mem[_nd_25 + 1] = rfc_seal(e, _d_0);
        e.mem[_nd_25 + 2] = rfc_seal(e, _c_0);
        r0 = term_ctr(CID_Gpu_JLeaf, _nd_25);
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Alt) {
      Term _fb_17[2];
      u64 _sp_30 = ctr_take(e, _f_0, 2, _fb_17);
      Term _f_75 = _fb_17[0];
      Term _f_76 = _fb_17[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        u64 _sp_31 = term_peek(e.mem, _m_0);
        Term _f_77 = e.mem[_sp_31 + 0];
        Term _f_78 = e.mem[_sp_31 + 1];
        if (_c_0 == 1) {
          term_sink(e, _f_76);
          spare_free(e, cls_fit(2), _sp_30);
          r0 = _f_75;
          r1 = _f_77;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        } else {
          term_sink(e, _f_75);
          spare_free(e, cls_fit(2), _sp_30);
          r0 = _f_76;
          r1 = _f_78;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        }
      } else {
        u64 _nd_26 = _sp_30 >= HEAP_OFF ? _sp_30 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_26 + 0] = rfc_seal(e, _f_75);
        e.mem[_nd_26 + 1] = rfc_seal(e, _f_76);
        u64 _nd_27 = heap_alloc(e, cls_fit(3));
        e.mem[_nd_27 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Alt, _nd_26));
        e.mem[_nd_27 + 1] = rfc_seal(e, _d_0);
        e.mem[_nd_27 + 2] = rfc_seal(e, _c_0);
        r0 = term_ctr(CID_Gpu_JLeaf, _nd_27);
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Opt) {
      Term _fb_18[1];
      u64 _sp_32 = ctr_take(e, _f_0, 1, _fb_18);
      Term _f_79 = _fb_18[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_33 = term_peek(e.mem, _m_0);
        Term _f_80 = e.mem[_sp_33 + 0];
        if (_c_0 == 1) {
          spare_free(e, cls_fit(1), _sp_32);
          r0 = _f_79;
          r1 = _f_80;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        } else {
          term_sink(e, _f_79);
          u64 _nd_28 = _sp_32 >= HEAP_OFF ? _sp_32 : heap_alloc(e, cls_fit(1));
          e.mem[_nd_28 + 0] = rfc_seal(e, _d_0);
          r0 = term_ctr(CID_Gpu_JLit, _nd_28);
          WL_RETN(1);
        }
      } else {
        u64 _nd_29 = _sp_32 >= HEAP_OFF ? _sp_32 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_29 + 0] = rfc_seal(e, _f_79);
        u64 _nd_30 = heap_alloc(e, cls_fit(3));
        e.mem[_nd_30 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_29));
        e.mem[_nd_30 + 1] = rfc_seal(e, _d_0);
        e.mem[_nd_30 + 2] = rfc_seal(e, _c_0);
        r0 = term_ctr(CID_Gpu_JLeaf, _nd_30);
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Opn) {
      Term _fb_19[1];
      u64 _sp_34 = ctr_take(e, _f_0, 1, _fb_19);
      Term _f_81 = _fb_19[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_35 = term_peek(e.mem, _m_0);
        Term _f_82 = e.mem[_sp_35 + 0];
        if (_c_0 == 1) {
          term_sink(e, _f_81);
          u64 _nd_31 = _sp_34 >= HEAP_OFF ? _sp_34 : heap_alloc(e, cls_fit(1));
          e.mem[_nd_31 + 0] = rfc_seal(e, _d_0);
          r0 = term_ctr(CID_Gpu_JLit, _nd_31);
          WL_RETN(1);
        } else {
          spare_free(e, cls_fit(1), _sp_34);
          r0 = _f_81;
          r1 = _f_82;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_collect);
        }
      } else {
        u64 _nd_32 = _sp_34 >= HEAP_OFF ? _sp_34 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_32 + 0] = rfc_seal(e, _f_81);
        u64 _nd_33 = heap_alloc(e, cls_fit(3));
        e.mem[_nd_33 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_32));
        e.mem[_nd_33 + 1] = rfc_seal(e, _d_0);
        e.mem[_nd_33 + 2] = rfc_seal(e, _c_0);
        r0 = term_ctr(CID_Gpu_JLeaf, _nd_33);
        WL_RETN(1);
      }
    } else {
      u64 _nd_34 = heap_alloc(e, cls_fit(3));
      e.mem[_nd_34 + 0] = rfc_seal(e, _f_0);
      e.mem[_nd_34 + 1] = rfc_seal(e, _d_0);
      e.mem[_nd_34 + 2] = rfc_seal(e, _c_0);
      r0 = term_ctr(CID_Gpu_JLeaf, _nd_34);
      WL_RETN(1);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k69)
    WL_POPN(3);
    Term _f_14 = STK(0);
    Term _f_15 = STK(1);
    Term _d_4 = STK(2);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_Gpu_collect_k70;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_Gpu_collect_k70, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_Gpu_collect_k70, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_collect)) {
      u64 _t_2 = task_node(e, FID_Gpu_collect, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_14;
      e.mem[_t_2 + 1] = _f_15;
      e.mem[_t_2 + 2] = _d_4;
      e.mem[_t_2 + 3] = 0;
      return term_tsk(FID_Gpu_collect, _t_2);
    }
    r0 = _f_14;
    r1 = _f_15;
    r2 = _d_4;
    r3 = 0;
    WL_JMP(FID_Gpu_collect);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k70)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _h_2);
    e.mem[_nd_2 + 1] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID_Gpu_JPair, _nd_2);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k71)
    WL_POPN(3);
    Term _f_18 = STK(0);
    Term _f_19 = STK(1);
    Term _d_5 = STK(2);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_3;
      STK(1) = FID_Gpu_collect_k72;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID_Gpu_collect_k72, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_3;
      WL_CONT = term_tsk(FID_Gpu_collect_k72, _t_4);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_collect)) {
      u64 _t_5 = task_node(e, FID_Gpu_collect, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_18;
      e.mem[_t_5 + 1] = _f_19;
      e.mem[_t_5 + 2] = _d_5;
      e.mem[_t_5 + 3] = 0;
      return term_tsk(FID_Gpu_collect, _t_5);
    }
    r0 = _f_18;
    r1 = _f_19;
    r2 = _d_5;
    r3 = 0;
    WL_JMP(FID_Gpu_collect);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k72)
    WL_POPN(1);
    Term _h_5 = STK(0);
    Term _h_4 = r0;
    WL_OPEN
    u64 _nd_3 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_3 + 0] = rfc_seal(e, _h_5);
    e.mem[_nd_3 + 1] = rfc_seal(e, _h_4);
    r0 = term_ctr(CID_Gpu_JPair, _nd_3);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k73)
    WL_POPN(2);
    Term _f_24 = STK(0);
    Term _f_25 = STK(1);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_6;
      STK(1) = FID_Gpu_collect_k74;
      WL_PUSHN(2);
    } else {
      u64 _t_7 = task_node(e, FID_Gpu_collect_k74, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _h_6;
      WL_CONT = term_tsk(FID_Gpu_collect_k74, _t_7);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_collect)) {
      u64 _t_8 = task_node(e, FID_Gpu_collect, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_24;
      e.mem[_t_8 + 1] = _f_25;
      e.mem[_t_8 + 2] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_8 + 3] = 0;
      return term_tsk(FID_Gpu_collect, _t_8);
    }
    r0 = _f_24;
    r1 = _f_25;
    r2 = term_pak(CID____Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_Gpu_collect);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k74)
    WL_POPN(1);
    Term _h_8 = STK(0);
    Term _h_7 = r0;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_6 + 0] = rfc_seal(e, _h_8);
    e.mem[_nd_6 + 1] = rfc_seal(e, _h_7);
    r0 = term_ctr(CID_Gpu_JPair, _nd_6);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k75)
    WL_POPN(3);
    Term _f_28 = STK(0);
    Term _f_29 = STK(1);
    Term _f_30 = STK(2);
    Term _h_9 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_9;
      STK(1) = FID_Gpu_collect_k76;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_Gpu_collect_k76, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _h_9;
      WL_CONT = term_tsk(FID_Gpu_collect_k76, _t_10);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_collect)) {
      u64 _t_11 = task_node(e, FID_Gpu_collect, WL_CONT, WL_IDX, 0);
      e.mem[_t_11 + 0] = _f_28;
      e.mem[_t_11 + 1] = _f_29;
      e.mem[_t_11 + 2] = _f_30;
      e.mem[_t_11 + 3] = 0;
      return term_tsk(FID_Gpu_collect, _t_11);
    }
    r0 = _f_28;
    r1 = _f_29;
    r2 = _f_30;
    r3 = 0;
    WL_JMP(FID_Gpu_collect);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k76)
    WL_POPN(1);
    Term _h_11 = STK(0);
    Term _h_10 = r0;
    WL_OPEN
    u64 _nd_7 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_7 + 0] = rfc_seal(e, _h_11);
    e.mem[_nd_7 + 1] = rfc_seal(e, _h_10);
    r0 = term_ctr(CID_Gpu_JPair, _nd_7);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k77)
    WL_POPN(2);
    Term _f_33 = STK(0);
    Term _f_34 = STK(1);
    Term _h_12 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_12;
      STK(1) = FID_Gpu_collect_k78;
      WL_PUSHN(2);
    } else {
      u64 _t_13 = task_node(e, FID_Gpu_collect_k78, WL_CONT, WL_IDX, 1);
      e.mem[_t_13 + 0] = _h_12;
      WL_CONT = term_tsk(FID_Gpu_collect_k78, _t_13);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_collect)) {
      u64 _t_14 = task_node(e, FID_Gpu_collect, WL_CONT, WL_IDX, 0);
      e.mem[_t_14 + 0] = _f_33;
      e.mem[_t_14 + 1] = _f_34;
      e.mem[_t_14 + 2] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_14 + 3] = 0;
      return term_tsk(FID_Gpu_collect, _t_14);
    }
    r0 = _f_33;
    r1 = _f_34;
    r2 = term_pak(CID____Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_Gpu_collect);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k78)
    WL_POPN(1);
    Term _h_14 = STK(0);
    Term _h_13 = r0;
    WL_OPEN
    u64 _nd_8 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_8 + 0] = rfc_seal(e, _h_14);
    e.mem[_nd_8 + 1] = rfc_seal(e, _h_13);
    r0 = term_ctr(CID_Gpu_JPair, _nd_8);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k79)
    WL_POPN(3);
    Term _f_37 = STK(0);
    Term _f_38 = STK(1);
    Term _f_39 = STK(2);
    Term _h_15 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_15;
      STK(1) = FID_Gpu_collect_k80;
      WL_PUSHN(2);
    } else {
      u64 _t_16 = task_node(e, FID_Gpu_collect_k80, WL_CONT, WL_IDX, 1);
      e.mem[_t_16 + 0] = _h_15;
      WL_CONT = term_tsk(FID_Gpu_collect_k80, _t_16);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_collect)) {
      u64 _t_17 = task_node(e, FID_Gpu_collect, WL_CONT, WL_IDX, 0);
      e.mem[_t_17 + 0] = _f_37;
      e.mem[_t_17 + 1] = _f_38;
      e.mem[_t_17 + 2] = _f_39;
      e.mem[_t_17 + 3] = 0;
      return term_tsk(FID_Gpu_collect, _t_17);
    }
    r0 = _f_37;
    r1 = _f_38;
    r2 = _f_39;
    r3 = 0;
    WL_JMP(FID_Gpu_collect);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k80)
    WL_POPN(1);
    Term _h_17 = STK(0);
    Term _h_16 = r0;
    WL_OPEN
    u64 _nd_9 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_9 + 0] = rfc_seal(e, _h_17);
    e.mem[_nd_9 + 1] = rfc_seal(e, _h_16);
    r0 = term_ctr(CID_Gpu_JPair, _nd_9);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k81)
    WL_POPN(2);
    Term _f_44 = STK(0);
    Term _f_45 = STK(1);
    Term _h_18 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_18;
      STK(1) = FID_Gpu_collect_k82;
      WL_PUSHN(2);
    } else {
      u64 _t_19 = task_node(e, FID_Gpu_collect_k82, WL_CONT, WL_IDX, 1);
      e.mem[_t_19 + 0] = _h_18;
      WL_CONT = term_tsk(FID_Gpu_collect_k82, _t_19);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_collect)) {
      u64 _t_20 = task_node(e, FID_Gpu_collect, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = _f_44;
      e.mem[_t_20 + 1] = _f_45;
      e.mem[_t_20 + 2] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_20 + 3] = 0;
      return term_tsk(FID_Gpu_collect, _t_20);
    }
    r0 = _f_44;
    r1 = _f_45;
    r2 = term_pak(CID____Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_Gpu_collect);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k82)
    WL_POPN(1);
    Term _h_20 = STK(0);
    Term _h_19 = r0;
    WL_OPEN
    u64 _nd_12 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_12 + 0] = rfc_seal(e, _h_20);
    e.mem[_nd_12 + 1] = rfc_seal(e, _h_19);
    r0 = term_ctr(CID_Gpu_JPair, _nd_12);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k83)
    WL_POPN(3);
    Term _f_48 = STK(0);
    Term _f_49 = STK(1);
    Term _f_50 = STK(2);
    Term _h_21 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_21;
      STK(1) = FID_Gpu_collect_k84;
      WL_PUSHN(2);
    } else {
      u64 _t_22 = task_node(e, FID_Gpu_collect_k84, WL_CONT, WL_IDX, 1);
      e.mem[_t_22 + 0] = _h_21;
      WL_CONT = term_tsk(FID_Gpu_collect_k84, _t_22);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_collect)) {
      u64 _t_23 = task_node(e, FID_Gpu_collect, WL_CONT, WL_IDX, 0);
      e.mem[_t_23 + 0] = _f_48;
      e.mem[_t_23 + 1] = _f_49;
      e.mem[_t_23 + 2] = _f_50;
      e.mem[_t_23 + 3] = 0;
      return term_tsk(FID_Gpu_collect, _t_23);
    }
    r0 = _f_48;
    r1 = _f_49;
    r2 = _f_50;
    r3 = 0;
    WL_JMP(FID_Gpu_collect);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k84)
    WL_POPN(1);
    Term _h_23 = STK(0);
    Term _h_22 = r0;
    WL_OPEN
    u64 _nd_13 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_13 + 0] = rfc_seal(e, _h_23);
    e.mem[_nd_13 + 1] = rfc_seal(e, _h_22);
    r0 = term_ctr(CID_Gpu_JPair, _nd_13);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k85)
    WL_POPN(2);
    Term _f_53 = STK(0);
    Term _f_54 = STK(1);
    Term _h_24 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_24;
      STK(1) = FID_Gpu_collect_k86;
      WL_PUSHN(2);
    } else {
      u64 _t_25 = task_node(e, FID_Gpu_collect_k86, WL_CONT, WL_IDX, 1);
      e.mem[_t_25 + 0] = _h_24;
      WL_CONT = term_tsk(FID_Gpu_collect_k86, _t_25);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_collect)) {
      u64 _t_26 = task_node(e, FID_Gpu_collect, WL_CONT, WL_IDX, 0);
      e.mem[_t_26 + 0] = _f_53;
      e.mem[_t_26 + 1] = _f_54;
      e.mem[_t_26 + 2] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_26 + 3] = 0;
      return term_tsk(FID_Gpu_collect, _t_26);
    }
    r0 = _f_53;
    r1 = _f_54;
    r2 = term_pak(CID____Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_Gpu_collect);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k86)
    WL_POPN(1);
    Term _h_26 = STK(0);
    Term _h_25 = r0;
    WL_OPEN
    u64 _nd_14 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_14 + 0] = rfc_seal(e, _h_26);
    e.mem[_nd_14 + 1] = rfc_seal(e, _h_25);
    r0 = term_ctr(CID_Gpu_JPair, _nd_14);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k87)
    WL_POPN(3);
    Term _f_57 = STK(0);
    Term _f_58 = STK(1);
    Term _f_59 = STK(2);
    Term _h_27 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_27;
      STK(1) = FID_Gpu_collect_k88;
      WL_PUSHN(2);
    } else {
      u64 _t_28 = task_node(e, FID_Gpu_collect_k88, WL_CONT, WL_IDX, 1);
      e.mem[_t_28 + 0] = _h_27;
      WL_CONT = term_tsk(FID_Gpu_collect_k88, _t_28);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_collect)) {
      u64 _t_29 = task_node(e, FID_Gpu_collect, WL_CONT, WL_IDX, 0);
      e.mem[_t_29 + 0] = _f_57;
      e.mem[_t_29 + 1] = _f_58;
      e.mem[_t_29 + 2] = _f_59;
      e.mem[_t_29 + 3] = 0;
      return term_tsk(FID_Gpu_collect, _t_29);
    }
    r0 = _f_57;
    r1 = _f_58;
    r2 = _f_59;
    r3 = 0;
    WL_JMP(FID_Gpu_collect);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k88)
    WL_POPN(1);
    Term _h_29 = STK(0);
    Term _h_28 = r0;
    WL_OPEN
    u64 _nd_15 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_15 + 0] = rfc_seal(e, _h_29);
    e.mem[_nd_15 + 1] = rfc_seal(e, _h_28);
    r0 = term_ctr(CID_Gpu_JPair, _nd_15);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k89)
    Term _h_30 = r0;
    WL_OPEN
    u64 _nd_18 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_18 + 0] = rfc_seal(e, _h_30);
    e.mem[_nd_18 + 1] = rfc_seal(e, term_ctr(CID_Gpu_JLit, STAT_OFF + 2));
    r0 = term_ctr(CID_Gpu_JPair, _nd_18);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_collect_k90)
    Term _h_31 = r0;
    WL_OPEN
    u64 _nd_21 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_21 + 0] = rfc_seal(e, term_ctr(CID_Gpu_JLit, STAT_OFF + 2));
    e.mem[_nd_21 + 1] = rfc_seal(e, _h_31);
    r0 = term_ctr(CID_Gpu_JPair, _nd_21);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_maxw)
    Term _m_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_m_0) == CID_Telomare_W) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _m_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      spare_free(e, cls_fit(1), _sp_0);
      r0 = _f_0;
      WL_RETN(1);
    } else {
      Term _fb_1[3];
      u64 _sp_1 = ctr_take(e, _m_0, 3, _fb_1);
      Term _f_1 = _fb_1[0];
      Term _f_2 = _fb_1[1];
      Term _f_3 = _fb_1[2];
      spare_free(e, cls_fit(3), _sp_1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_1;
        STK(1) = _f_3;
        STK(2) = FID_Telomare_maxw_k113;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_Telomare_maxw_k113, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_1;
        e.mem[_t_0 + 1] = _f_3;
        WL_CONT = term_tsk(FID_Telomare_maxw_k113, _t_0);
        WL_IDX = 2;
      }
      r0 = _f_2;
      _m_0 = r0;
      WL_AGAIN(FID_Telomare_maxw);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_maxw_k113)
    WL_POPN(2);
    Term _f_4 = STK(0);
    Term _f_5 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_4;
      STK(1) = _h_0;
      STK(2) = FID_Telomare_maxw_k114;
      WL_PUSHN(3);
    } else {
      u64 _t_1 = task_node(e, FID_Telomare_maxw_k114, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _f_4;
      e.mem[_t_1 + 1] = _h_0;
      WL_CONT = term_tsk(FID_Telomare_maxw_k114, _t_1);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_maxw)) {
      u64 _t_2 = task_node(e, FID_Telomare_maxw, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_5;
      return term_tsk(FID_Telomare_maxw, _t_2);
    }
    r0 = _f_5;
    WL_JMP(FID_Telomare_maxw);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_maxw_k114)
    WL_POPN(2);
    Term _f_6 = STK(0);
    Term _h_2 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    Term _a_0 = (_h_2 > _h_1 ? _h_2 : _h_1);
    r0 = (_f_6 > _a_0 ? _f_6 : _a_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lin)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_Telomare_Same) {
      r0 = term_ctr(CID_Telomare_W, STAT_OFF + 4);
      r1 = 0;
      WL_RETN(2);
    } else if (term_aux(_f_0) == CID_Telomare_Drop) {
      r0 = term_ctr(CID_Telomare_W, STAT_OFF + 1);
      r1 = 0;
      WL_RETN(2);
    } else if (term_aux(_f_0) == CID_Telomare_Both) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _f_2 = e.mem[_sp_0 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID_Telomare_lin_k116;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_Telomare_lin_k116, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID_Telomare_lin_k116, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_lin);
    } else if (term_aux(_f_0) == CID_Telomare_Left) {
      r0 = term_ctr(CID_Telomare_MN, STAT_OFF + 5);
      r1 = 0;
      WL_RETN(2);
    } else if (term_aux(_f_0) == CID_Telomare_Right) {
      r0 = term_ctr(CID_Telomare_MN, STAT_OFF + 8);
      r1 = 0;
      WL_RETN(2);
    } else if (term_aux(_f_0) == CID_Telomare_Then) {
      u64 _sp_1 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_1 + 0];
      Term _f_5 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_4;
        STK(1) = _f_5;
        STK(2) = FID_Telomare_lin_k119;
        WL_PUSHN(3);
      } else {
        u64 _t_5 = task_node(e, FID_Telomare_lin_k119, WL_CONT, WL_IDX, 1);
        e.mem[_t_5 + 0] = _f_4;
        e.mem[_t_5 + 1] = _f_5;
        WL_CONT = term_tsk(FID_Telomare_lin_k119, _t_5);
        WL_IDX = 2;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_lin);
    } else if (term_aux(_f_0) == CID_Telomare_If) {
      u64 _sp_7 = term_peek(e.mem, _f_0);
      Term _f_18 = e.mem[_sp_7 + 0];
      Term _f_19 = e.mem[_sp_7 + 1];
      r0 = _f_19;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_lin);
    } else if (term_aux(_f_0) == CID_Telomare_Br) {
      u64 _sp_8 = term_peek(e.mem, _f_0);
      Term _f_20 = e.mem[_sp_8 + 0];
      Term _f_21 = e.mem[_sp_8 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_21;
        STK(1) = FID_Telomare_lin_k121;
        WL_PUSHN(2);
      } else {
        u64 _t_14 = task_node(e, FID_Telomare_lin_k121, WL_CONT, WL_IDX, 1);
        e.mem[_t_14 + 0] = _f_21;
        WL_CONT = term_tsk(FID_Telomare_lin_k121, _t_14);
        WL_IDX = 1;
      }
      r0 = _f_20;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_lin);
    } else {
      u64 _sp_9 = term_peek(e.mem, _f_0);
      Term _f_23 = e.mem[_sp_9 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_lin_k124;
        WL_PUSHN(1);
      } else {
        u64 _t_19 = task_node(e, FID_Telomare_lin_k124, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_lin_k124, _t_19);
        WL_IDX = 0;
      }
      r0 = _f_23;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_lin);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lin_k116)
    WL_POPN(1);
    Term _f_3 = STK(0);
    Term _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_0;
      STK(1) = _h_1;
      STK(2) = FID_Telomare_lin_k117;
      WL_PUSHN(3);
    } else {
      u64 _t_1 = task_node(e, FID_Telomare_lin_k117, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      e.mem[_t_1 + 1] = _h_1;
      WL_CONT = term_tsk(FID_Telomare_lin_k117, _t_1);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_lin)) {
      u64 _t_2 = task_node(e, FID_Telomare_lin, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID_Telomare_lin, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID_Telomare_lin);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lin_k117)
    WL_POPN(2);
    Term _h_4 = STK(0);
    Term _h_5 = STK(1);
    Term _h_2 = r0;
    Term _h_3 = r1;
    WL_OPEN
    Term _v_0 = 0;
    _h_4 = term_keep(e, _h_4, 1);
    Term _o_0[1];
    if (spin_10(e, _o_0, _h_4, _h_5) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    Term _v_1 = 0;
    _h_2 = term_keep(e, _h_2, 1);
    Term _o_1[1];
    if (spin_10(e, _o_1, _h_2, _h_3) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    if (seq) {
      WL_ROOM(5);
      STK(0) = _h_4;
      STK(1) = _h_5;
      STK(2) = _h_2;
      STK(3) = _h_3;
      STK(4) = FID_Telomare_lin_k118;
      WL_PUSHN(5);
    } else {
      u64 _t_3 = task_node(e, FID_Telomare_lin_k118, WL_CONT, WL_IDX, 1);
      e.mem[_t_3 + 0] = _h_4;
      e.mem[_t_3 + 1] = _h_5;
      e.mem[_t_3 + 2] = _h_2;
      e.mem[_t_3 + 3] = _h_3;
      WL_CONT = term_tsk(FID_Telomare_lin_k118, _t_3);
      WL_IDX = 4;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_madd)) {
      u64 _t_4 = task_node(e, FID_Telomare_madd, WL_CONT, WL_IDX, 0);
      e.mem[_t_4 + 0] = _v_0;
      e.mem[_t_4 + 1] = _v_1;
      return term_tsk(FID_Telomare_madd, _t_4);
    }
    r0 = _v_0;
    r1 = _v_1;
    WL_JMP(FID_Telomare_madd);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lin_k118)
    WL_POPN(4);
    Term _h_7 = STK(0);
    Term _h_8 = STK(1);
    Term _h_9 = STK(2);
    Term _h_10 = STK(3);
    Term _h_6 = r0;
    WL_OPEN
    Term _v_2 = 0;
    Term _o_2[1];
    if (spin_11(e, _o_2, _h_7, _h_8) == 0) {
      return 0;
    }
    _v_2 = _o_2[0];
    Term _v_3 = 0;
    Term _o_3[1];
    if (spin_11(e, _o_3, _h_9, _h_10) == 0) {
      return 0;
    }
    _v_3 = _o_3[0];
    r0 = _h_6;
    r1 = nat_chk(e, nat_chk(e, _v_2 + _v_3) + 1);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lin_k119)
    WL_POPN(2);
    Term _f_6 = STK(0);
    Term _f_7 = STK(1);
    Term _h_11 = r0;
    Term _h_12 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _f_6;
      STK(1) = _h_11;
      STK(2) = _h_12;
      STK(3) = FID_Telomare_lin_k120;
      WL_PUSHN(4);
    } else {
      u64 _t_6 = task_node(e, FID_Telomare_lin_k120, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _f_6;
      e.mem[_t_6 + 1] = _h_11;
      e.mem[_t_6 + 2] = _h_12;
      WL_CONT = term_tsk(FID_Telomare_lin_k120, _t_6);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_lin)) {
      u64 _t_7 = task_node(e, FID_Telomare_lin, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _f_7;
      return term_tsk(FID_Telomare_lin, _t_7);
    }
    r0 = _f_7;
    WL_JMP(FID_Telomare_lin);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lin_k120)
    WL_POPN(3);
    Term _f_8 = STK(0);
    Term _h_15 = STK(1);
    Term _h_16 = STK(2);
    Term _h_13 = r0;
    Term _h_14 = r1;
    WL_OPEN
    if (term_aux(_f_8) == CID_Telomare_Same) {
      term_sink(e, _h_15);
      r0 = _h_13;
      r1 = _h_14;
      WL_RETN(2);
    } else if (term_aux(_f_8) == CID_Telomare_Drop) {
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_lseq)) {
        u64 _t_8 = task_node(e, FID_Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_8 + 0] = _h_15;
        e.mem[_t_8 + 1] = _h_16;
        e.mem[_t_8 + 2] = _h_13;
        e.mem[_t_8 + 3] = _h_14;
        return term_tsk(FID_Telomare_lseq, _t_8);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_Telomare_lseq);
    } else if (term_aux(_f_8) == CID_Telomare_Both) {
      u64 _sp_2 = term_peek(e.mem, _f_8);
      Term _f_9 = e.mem[_sp_2 + 0];
      Term _f_10 = e.mem[_sp_2 + 1];
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_lseq)) {
        u64 _t_9 = task_node(e, FID_Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_9 + 0] = _h_15;
        e.mem[_t_9 + 1] = _h_16;
        e.mem[_t_9 + 2] = _h_13;
        e.mem[_t_9 + 3] = _h_14;
        return term_tsk(FID_Telomare_lseq, _t_9);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_Telomare_lseq);
    } else if (term_aux(_f_8) == CID_Telomare_Left) {
      term_sink(e, _h_15);
      Term _v_4 = 0;
      _h_13 = term_keep(e, _h_13, 1);
      Term _o_4[1];
      if (spin_10(e, _o_4, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_4 = _o_4[0];
      u64 _nd_0 = heap_alloc(e, cls_fit(3));
      e.mem[_nd_0 + 0] = rfc_seal(e, 0);
      e.mem[_nd_0 + 1] = rfc_seal(e, _v_4);
      e.mem[_nd_0 + 2] = rfc_seal(e, term_ctr(CID_Telomare_W, STAT_OFF + 1));
      Term _v_5 = 0;
      Term _o_5[1];
      if (spin_11(e, _o_5, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_5 = _o_5[0];
      r0 = term_ctr(CID_Telomare_MN, _nd_0);
      r1 = _v_5;
      WL_RETN(2);
    } else if (term_aux(_f_8) == CID_Telomare_Right) {
      term_sink(e, _h_15);
      Term _v_6 = 0;
      _h_13 = term_keep(e, _h_13, 1);
      Term _o_6[1];
      if (spin_10(e, _o_6, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_6 = _o_6[0];
      u64 _nd_1 = heap_alloc(e, cls_fit(3));
      e.mem[_nd_1 + 0] = rfc_seal(e, 0);
      e.mem[_nd_1 + 1] = rfc_seal(e, term_ctr(CID_Telomare_W, STAT_OFF + 1));
      e.mem[_nd_1 + 2] = rfc_seal(e, _v_6);
      Term _v_7 = 0;
      Term _o_7[1];
      if (spin_11(e, _o_7, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_7 = _o_7[0];
      r0 = term_ctr(CID_Telomare_MN, _nd_1);
      r1 = _v_7;
      WL_RETN(2);
    } else if (term_aux(_f_8) == CID_Telomare_Then) {
      u64 _sp_3 = term_peek(e.mem, _f_8);
      Term _f_11 = e.mem[_sp_3 + 0];
      Term _f_12 = e.mem[_sp_3 + 1];
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_lseq)) {
        u64 _t_10 = task_node(e, FID_Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_10 + 0] = _h_15;
        e.mem[_t_10 + 1] = _h_16;
        e.mem[_t_10 + 2] = _h_13;
        e.mem[_t_10 + 3] = _h_14;
        return term_tsk(FID_Telomare_lseq, _t_10);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_Telomare_lseq);
    } else if (term_aux(_f_8) == CID_Telomare_If) {
      u64 _sp_4 = term_peek(e.mem, _f_8);
      Term _f_13 = e.mem[_sp_4 + 0];
      Term _f_14 = e.mem[_sp_4 + 1];
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_lseq)) {
        u64 _t_11 = task_node(e, FID_Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_11 + 0] = _h_15;
        e.mem[_t_11 + 1] = _h_16;
        e.mem[_t_11 + 2] = _h_13;
        e.mem[_t_11 + 3] = _h_14;
        return term_tsk(FID_Telomare_lseq, _t_11);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_Telomare_lseq);
    } else if (term_aux(_f_8) == CID_Telomare_Br) {
      u64 _sp_5 = term_peek(e.mem, _f_8);
      Term _f_15 = e.mem[_sp_5 + 0];
      Term _f_16 = e.mem[_sp_5 + 1];
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_lseq)) {
        u64 _t_12 = task_node(e, FID_Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_12 + 0] = _h_15;
        e.mem[_t_12 + 1] = _h_16;
        e.mem[_t_12 + 2] = _h_13;
        e.mem[_t_12 + 3] = _h_14;
        return term_tsk(FID_Telomare_lseq, _t_12);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_Telomare_lseq);
    } else {
      u64 _sp_6 = term_peek(e.mem, _f_8);
      Term _f_17 = e.mem[_sp_6 + 0];
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_lseq)) {
        u64 _t_13 = task_node(e, FID_Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_13 + 0] = _h_15;
        e.mem[_t_13 + 1] = _h_16;
        e.mem[_t_13 + 2] = _h_13;
        e.mem[_t_13 + 3] = _h_14;
        return term_tsk(FID_Telomare_lseq, _t_13);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_Telomare_lseq);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lin_k121)
    WL_POPN(1);
    Term _f_22 = STK(0);
    Term _h_17 = r0;
    Term _h_18 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_17;
      STK(1) = _h_18;
      STK(2) = FID_Telomare_lin_k122;
      WL_PUSHN(3);
    } else {
      u64 _t_15 = task_node(e, FID_Telomare_lin_k122, WL_CONT, WL_IDX, 1);
      e.mem[_t_15 + 0] = _h_17;
      e.mem[_t_15 + 1] = _h_18;
      WL_CONT = term_tsk(FID_Telomare_lin_k122, _t_15);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_lin)) {
      u64 _t_16 = task_node(e, FID_Telomare_lin, WL_CONT, WL_IDX, 0);
      e.mem[_t_16 + 0] = _f_22;
      return term_tsk(FID_Telomare_lin, _t_16);
    }
    r0 = _f_22;
    WL_JMP(FID_Telomare_lin);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lin_k122)
    WL_POPN(2);
    Term _h_21 = STK(0);
    Term _h_22 = STK(1);
    Term _h_19 = r0;
    Term _h_20 = r1;
    WL_OPEN
    Term _v_8 = 0;
    _h_21 = term_keep(e, _h_21, 1);
    Term _o_8[1];
    if (spin_10(e, _o_8, _h_21, _h_22) == 0) {
      return 0;
    }
    _v_8 = _o_8[0];
    Term _v_9 = 0;
    _h_19 = term_keep(e, _h_19, 1);
    Term _o_9[1];
    if (spin_10(e, _o_9, _h_19, _h_20) == 0) {
      return 0;
    }
    _v_9 = _o_9[0];
    if (seq) {
      WL_ROOM(5);
      STK(0) = _h_21;
      STK(1) = _h_22;
      STK(2) = _h_19;
      STK(3) = _h_20;
      STK(4) = FID_Telomare_lin_k123;
      WL_PUSHN(5);
    } else {
      u64 _t_17 = task_node(e, FID_Telomare_lin_k123, WL_CONT, WL_IDX, 1);
      e.mem[_t_17 + 0] = _h_21;
      e.mem[_t_17 + 1] = _h_22;
      e.mem[_t_17 + 2] = _h_19;
      e.mem[_t_17 + 3] = _h_20;
      WL_CONT = term_tsk(FID_Telomare_lin_k123, _t_17);
      WL_IDX = 4;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_mmax)) {
      u64 _t_18 = task_node(e, FID_Telomare_mmax, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = _v_8;
      e.mem[_t_18 + 1] = _v_9;
      return term_tsk(FID_Telomare_mmax, _t_18);
    }
    r0 = _v_8;
    r1 = _v_9;
    WL_JMP(FID_Telomare_mmax);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lin_k123)
    WL_POPN(4);
    Term _h_24 = STK(0);
    Term _h_25 = STK(1);
    Term _h_26 = STK(2);
    Term _h_27 = STK(3);
    Term _h_23 = r0;
    WL_OPEN
    Term _v_10 = 0;
    Term _o_10[1];
    if (spin_11(e, _o_10, _h_24, _h_25) == 0) {
      return 0;
    }
    _v_10 = _o_10[0];
    Term _v_11 = 0;
    Term _o_11[1];
    if (spin_11(e, _o_11, _h_26, _h_27) == 0) {
      return 0;
    }
    _v_11 = _o_11[0];
    r0 = _h_23;
    r1 = (_v_10 > _v_11 ? _v_10 : _v_11);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_lin_k124)
    Term _a_0 = r0;
    Term _a_1 = r1;
    WL_OPEN
    _a_0 = term_keep(e, _a_0, 1);
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_lseq)) {
      u64 _t_20 = task_node(e, FID_Telomare_lseq, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = _a_0;
      e.mem[_t_20 + 1] = _a_1;
      e.mem[_t_20 + 2] = _a_0;
      e.mem[_t_20 + 3] = _a_1;
      return term_tsk(FID_Telomare_lseq, _t_20);
    }
    r0 = _a_0;
    r1 = _a_1;
    r2 = _a_0;
    r3 = _a_1;
    WL_JMP(FID_Telomare_lseq);
  }}
#endif

  WL_CASE(FID_Telomare_pgo)
    Term _c_0 = r0;
    Term _d_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _c_0;
      STK(1) = _d_0;
      STK(2) = FID_Telomare_pgo_k133;
      WL_PUSHN(3);
    } else {
      u64 _t_0 = task_node(e, FID_Telomare_pgo_k133, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _c_0;
      e.mem[_t_0 + 1] = _d_0;
      WL_CONT = term_tsk(FID_Telomare_pgo_k133, _t_0);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_plan)) {
      u64 _t_1 = task_node(e, FID_Telomare_plan, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _c_0;
      return term_tsk(FID_Telomare_plan, _t_1);
    }
    r0 = _c_0;
    WL_JMP(FID_Telomare_plan);
  }}

  WL_CASE(FID_Telomare_pgo_k133)
    WL_POPN(2);
    Term _c_1 = STK(0);
    Term _d_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    _c_1 = term_keep(e, _c_1, 1);
    if (seq) {
      WL_ROOM(3);
      STK(0) = _c_1;
      STK(1) = _h_0;
      STK(2) = FID_Telomare_pgo_k134;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_Telomare_pgo_k134, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _c_1;
      e.mem[_t_2 + 1] = _h_0;
      WL_CONT = term_tsk(FID_Telomare_pgo_k134, _t_2);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_3 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _c_1;
      e.mem[_t_3 + 1] = _h_0;
      e.mem[_t_3 + 2] = _d_1;
      e.mem[_t_3 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_3);
    }
    r0 = _c_1;
    r1 = _h_0;
    r2 = _d_1;
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pgo_k134)
    WL_POPN(2);
    Term _c_2 = STK(0);
    Term _h_2 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_4(e, _o_0, _h_1, _c_2) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    Term _o_1[1];
    if (spin_5(e, _o_1, _v_0, _h_2) == 0) {
      return 0;
    }
    r0 = _o_1[0];
    WL_RETN(1);
  }}

#if !DEVICE
  WL_CASE(FID_Gpu_fork)
    Term _f_0 = r0;
    Term _m_0 = r1;
    Term _d_0 = r2;
    u32 _c_0 = r3;
    WL_OPEN
    _f_0 = term_keep(e, _f_0, 1);
    _d_0 = term_keep(e, _d_0, 1);
    if (seq) {
      WL_ROOM(5);
      STK(0) = _f_0;
      STK(1) = _m_0;
      STK(2) = _d_0;
      STK(3) = _c_0;
      STK(4) = FID_Gpu_fork_k136;
      WL_PUSHN(5);
    } else {
      u64 _t_0 = task_node(e, FID_Gpu_fork_k136, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _f_0;
      e.mem[_t_0 + 1] = _m_0;
      e.mem[_t_0 + 2] = _d_0;
      e.mem[_t_0 + 3] = _c_0;
      WL_CONT = term_tsk(FID_Gpu_fork_k136, _t_0);
      WL_IDX = 4;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_collect)) {
      u64 _t_1 = task_node(e, FID_Gpu_collect, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _f_0;
      e.mem[_t_1 + 1] = _m_0;
      e.mem[_t_1 + 2] = _d_0;
      e.mem[_t_1 + 3] = _c_0;
      return term_tsk(FID_Gpu_collect, _t_1);
    }
    r0 = _f_0;
    r1 = _m_0;
    r2 = _d_0;
    r3 = _c_0;
    WL_JMP(FID_Gpu_collect);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_fork_k136)
    WL_POPN(4);
    Term _f_1 = STK(0);
    Term _m_1 = STK(1);
    Term _d_1 = STK(2);
    u32 _c_1 = STK(3);
    Term _t_2 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(6);
      STK(0) = _f_1;
      STK(1) = _m_1;
      STK(2) = _d_1;
      STK(3) = _c_1;
      STK(4) = _t_2;
      STK(5) = FID_Gpu_fork_k137;
      WL_PUSHN(6);
    } else {
      u64 _t_3 = task_node(e, FID_Gpu_fork_k137, WL_CONT, WL_IDX, 1);
      e.mem[_t_3 + 0] = _f_1;
      e.mem[_t_3 + 1] = _m_1;
      e.mem[_t_3 + 2] = _d_1;
      e.mem[_t_3 + 3] = _c_1;
      e.mem[_t_3 + 4] = _t_2;
      WL_CONT = term_tsk(FID_Gpu_fork_k137, _t_3);
      WL_IDX = 5;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_width)) {
      u64 _t_4 = task_node(e, FID_Gpu_width, WL_CONT, WL_IDX, 0);
      e.mem[_t_4 + 0] = _t_2;
      e.mem[_t_4 + 1] = 0ull;
      return term_tsk(FID_Gpu_width, _t_4);
    }
    r0 = _t_2;
    r1 = 0ull;
    WL_JMP(FID_Gpu_width);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_fork_k137)
    WL_POPN(5);
    Term _f_2 = STK(0);
    Term _m_2 = STK(1);
    Term _d_2 = STK(2);
    u32 _c_2 = STK(3);
    Term _t_5 = STK(4);
    u32 _h_0 = r0;
    WL_OPEN
    u32 _v_0 = 0;
    Term _o_0[1];
    if (spin_26(e, _o_0, _h_0) == 0) {
      return 0;
    }
    _v_0 = (u32)_o_0[0];
    if (_v_0 == 0) {
      term_sink(e, _t_5);
      _f_2 = term_keep(e, _f_2, 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_2;
        STK(1) = _m_2;
        STK(2) = FID_Gpu_fork_k138;
        WL_PUSHN(3);
      } else {
        u64 _t_6 = task_node(e, FID_Gpu_fork_k138, WL_CONT, WL_IDX, 1);
        e.mem[_t_6 + 0] = _f_2;
        e.mem[_t_6 + 1] = _m_2;
        WL_CONT = term_tsk(FID_Gpu_fork_k138, _t_6);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
        u64 _t_7 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
        e.mem[_t_7 + 0] = _f_2;
        e.mem[_t_7 + 1] = _m_2;
        e.mem[_t_7 + 2] = _d_2;
        e.mem[_t_7 + 3] = _c_2;
        return term_tsk(FID_Telomare_pexec, _t_7);
      }
      r0 = _f_2;
      r1 = _m_2;
      r2 = _d_2;
      r3 = _c_2;
      WL_JMP(FID_Telomare_pexec);
    } else {
      _t_5 = term_keep(e, _t_5, 1);
      if (seq) {
        WL_ROOM(6);
        STK(0) = _t_5;
        STK(1) = _f_2;
        STK(2) = _m_2;
        STK(3) = _d_2;
        STK(4) = _c_2;
        STK(5) = FID_Gpu_fork_k140;
        WL_PUSHN(6);
      } else {
        u64 _t_9 = task_node(e, FID_Gpu_fork_k140, WL_CONT, WL_IDX, 1);
        e.mem[_t_9 + 0] = _t_5;
        e.mem[_t_9 + 1] = _f_2;
        e.mem[_t_9 + 2] = _m_2;
        e.mem[_t_9 + 3] = _d_2;
        e.mem[_t_9 + 4] = _c_2;
        WL_CONT = term_tsk(FID_Gpu_fork_k140, _t_9);
        WL_IDX = 5;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Gpu_flat)) {
        u64 _t_10 = task_node(e, FID_Gpu_flat, WL_CONT, WL_IDX, 0);
        e.mem[_t_10 + 0] = _t_5;
        e.mem[_t_10 + 1] = term_pak(CID_Nil, 0);
        return term_tsk(FID_Gpu_flat, _t_10);
      }
      r0 = _t_5;
      r1 = term_pak(CID_Nil, 0);
      WL_JMP(FID_Gpu_flat);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_fork_k138)
    WL_POPN(2);
    Term _f_3 = STK(0);
    Term _m_3 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_0 + 0] = _f_3;
    e.mem[_nd_0 + 1] = _m_3;
    e.mem[_nd_0 + 2] = _h_1;
    r0 = term_clo(FID_Gpu_fork_c139, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_fork_c139)
    Term _f_4 = r0;
    Term _m_4 = r1;
    Term _h_2 = r2;
    Term _x_0 = r3;
    WL_OPEN
    Term _v_1 = 0;
    Term _v_2 = 0;
    Term _o_1[1];
    if (spin_4(e, _o_1, _h_2, _f_4) == 0) {
      return 0;
    }
    _v_2 = _o_1[0];
    Term _o_2[1];
    if (spin_5(e, _o_2, _v_2, _m_4) == 0) {
      return 0;
    }
    _v_1 = _o_2[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_8 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _v_1;
      e.mem[_t_8 + 1] = _x_0;
      return term_tsk(FID_IO_pure, _t_8);
    }
    r0 = _v_1;
    r1 = _x_0;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_fork_k140)
    WL_POPN(5);
    Term _t_11 = STK(0);
    Term _f_5 = STK(1);
    Term _m_5 = STK(2);
    Term _d_3 = STK(3);
    u32 _c_3 = STK(4);
    Term _h_3 = r0;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(6));
    e.mem[_nd_1 + 0] = _t_11;
    e.mem[_nd_1 + 1] = _f_5;
    e.mem[_nd_1 + 2] = _m_5;
    e.mem[_nd_1 + 3] = _d_3;
    e.mem[_nd_1 + 4] = _c_3;
    e.mem[_nd_1 + 5] = _h_3;
    r0 = term_clo(FID_Gpu_fork_c141, _nd_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_fork_c141)
    Term _t_12 = r0;
    Term _f_6 = r1;
    Term _m_6 = r2;
    Term _d_4 = r3;
    u32 _c_4 = r4;
    Term _h_4 = r5;
    Term _x_1 = r6;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_2 + 0] = _h_4;
    u64 _nd_3 = heap_alloc(e, cls_fit(5));
    e.mem[_nd_3 + 0] = _t_12;
    e.mem[_nd_3 + 1] = _f_6;
    e.mem[_nd_3 + 2] = _m_6;
    e.mem[_nd_3 + 3] = _d_4;
    e.mem[_nd_3 + 4] = _c_4;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_17 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_17 + 0] = term_clo(FID_Gpu_Gpu_run, _nd_2);
      e.mem[_t_17 + 1] = term_clo(FID_Gpu_fork_c142, _nd_3);
      e.mem[_t_17 + 2] = _x_1;
      return term_tsk(FID_IO_bind, _t_17);
    }
    r0 = term_clo(FID_Gpu_Gpu_run, _nd_2);
    r1 = term_clo(FID_Gpu_fork_c142, _nd_3);
    r2 = _x_1;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_fork_c142)
    Term _t_13 = r0;
    Term _f_7 = r1;
    Term _m_7 = r2;
    Term _d_5 = r3;
    u32 _c_5 = r4;
    Term _x_2 = r5;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_Gpu_fork_k143;
      WL_PUSHN(1);
    } else {
      u64 _t_14 = task_node(e, FID_Gpu_fork_k143, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_Gpu_fork_k143, _t_14);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_answer)) {
      u64 _t_15 = task_node(e, FID_Gpu_answer, WL_CONT, WL_IDX, 0);
      e.mem[_t_15 + 0] = _x_2;
      e.mem[_t_15 + 1] = _t_13;
      e.mem[_t_15 + 2] = _f_7;
      e.mem[_t_15 + 3] = _m_7;
      e.mem[_t_15 + 4] = _d_5;
      e.mem[_t_15 + 5] = _c_5;
      return term_tsk(FID_Gpu_answer, _t_15);
    }
    r0 = _x_2;
    r1 = _t_13;
    r2 = _f_7;
    r3 = _m_7;
    r4 = _d_5;
    r5 = _c_5;
    WL_JMP(FID_Gpu_answer);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_fork_k143)
    Term _h_5 = r0;
    WL_OPEN
    u64 _nd_4 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_4 + 0] = _h_5;
    r0 = term_clo(FID_Gpu_fork_c144, _nd_4);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_fork_c144)
    Term _h_6 = r0;
    Term _x_3 = r1;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_16 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_16 + 0] = _h_6;
      e.mem[_t_16 + 1] = _x_3;
      return term_tsk(FID_IO_pure, _t_16);
    }
    r0 = _h_6;
    r1 = _x_3;
    WL_JMP(FID_IO_pure);
  }}
#endif

  WL_CASE(FID_Telomare_exec)
    Term _f_0 = r0;
    Term _d_0 = r1;
    u32 _c_0 = r2;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_Telomare_Zap) {
      term_sink(e, _d_0);
      r0 = term_pak(CID____Spec_Atom, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Get) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _f_0, 1, _fb_0);
      Term _f_1 = _fb_0[0];
      Term _o_0[1];
      if (spin_12(e, _o_0, _f_1, _d_0) == 0) {
        return 0;
      }
      spare_free(e, cls_fit(1), _sp_0);
      r0 = _o_0[0];
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_On) {
      Term _fb_1[2];
      u64 _sp_1 = ctr_take(e, _f_0, 2, _fb_1);
      Term _f_2 = _fb_1[0];
      Term _f_3 = _fb_1[1];
      Term _v_0 = 0;
      Term _o_1[1];
      if (spin_12(e, _o_1, _f_2, _d_0) == 0) {
        return 0;
      }
      _v_0 = _o_1[0];
      spare_free(e, cls_fit(2), _sp_1);
      r0 = _f_3;
      r1 = _v_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_Seq) {
      Term _fb_2[2];
      u64 _sp_2 = ctr_take(e, _f_0, 2, _fb_2);
      Term _f_4 = _fb_2[0];
      Term _f_5 = _fb_2[1];
      spare_free(e, cls_fit(2), _sp_2);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_Telomare_exec_k148;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_Telomare_exec_k148, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_5;
        WL_CONT = term_tsk(FID_Telomare_exec_k148, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_4;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_Dup) {
      Term _fb_3[2];
      u64 _sp_3 = ctr_take(e, _f_0, 2, _fb_3);
      Term _f_7 = _fb_3[0];
      Term _f_8 = _fb_3[1];
      _d_0 = term_keep(e, _d_0, 1);
      spare_free(e, cls_fit(2), _sp_3);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_8;
        STK(1) = _d_0;
        STK(2) = FID_Telomare_exec_k149;
        WL_PUSHN(3);
      } else {
        u64 _t_2 = task_node(e, FID_Telomare_exec_k149, WL_CONT, WL_IDX, 1);
        e.mem[_t_2 + 0] = _f_8;
        e.mem[_t_2 + 1] = _d_0;
        WL_CONT = term_tsk(FID_Telomare_exec_k149, _t_2);
        WL_IDX = 2;
      }
      r0 = _f_7;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_Par) {
      Term _fb_4[2];
      u64 _sp_4 = ctr_take(e, _f_0, 2, _fb_4);
      Term _f_10 = _fb_4[0];
      Term _f_11 = _fb_4[1];
      if (term_aux(_d_0) == CID____Spec_Atom) {
        spare_free(e, cls_fit(2), _sp_4);
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_11;
          STK(1) = FID_Telomare_exec_k151;
          WL_PUSHN(2);
        } else {
          u64 _t_5 = task_node(e, FID_Telomare_exec_k151, WL_CONT, WL_IDX, 1);
          e.mem[_t_5 + 0] = _f_11;
          WL_CONT = term_tsk(FID_Telomare_exec_k151, _t_5);
          WL_IDX = 1;
        }
        r0 = _f_10;
        r1 = term_pak(CID____Spec_Atom, 0);
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_Telomare_exec);
      } else {
        Term _fb_5[2];
        u64 _sp_5 = ctr_take(e, _d_0, 2, _fb_5);
        Term _f_13 = _fb_5[0];
        Term _f_14 = _fb_5[1];
        spare_free(e, cls_fit(2), _sp_5);
        spare_free(e, cls_fit(2), _sp_4);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_11;
          STK(1) = _f_14;
          STK(2) = FID_Telomare_exec_k153;
          WL_PUSHN(3);
        } else {
          u64 _t_8 = task_node(e, FID_Telomare_exec_k153, WL_CONT, WL_IDX, 1);
          e.mem[_t_8 + 0] = _f_11;
          e.mem[_t_8 + 1] = _f_14;
          WL_CONT = term_tsk(FID_Telomare_exec_k153, _t_8);
          WL_IDX = 2;
        }
        r0 = _f_10;
        r1 = _f_13;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Swp) {
      Term _fb_6[2];
      u64 _sp_6 = ctr_take(e, _f_0, 2, _fb_6);
      Term _f_17 = _fb_6[0];
      Term _f_18 = _fb_6[1];
      if (term_aux(_d_0) == CID____Spec_Atom) {
        spare_free(e, cls_fit(2), _sp_6);
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_18;
          STK(1) = FID_Telomare_exec_k155;
          WL_PUSHN(2);
        } else {
          u64 _t_11 = task_node(e, FID_Telomare_exec_k155, WL_CONT, WL_IDX, 1);
          e.mem[_t_11 + 0] = _f_18;
          WL_CONT = term_tsk(FID_Telomare_exec_k155, _t_11);
          WL_IDX = 1;
        }
        r0 = _f_17;
        r1 = term_pak(CID____Spec_Atom, 0);
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_Telomare_exec);
      } else {
        Term _fb_7[2];
        u64 _sp_7 = ctr_take(e, _d_0, 2, _fb_7);
        Term _f_20 = _fb_7[0];
        Term _f_21 = _fb_7[1];
        spare_free(e, cls_fit(2), _sp_7);
        spare_free(e, cls_fit(2), _sp_6);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_18;
          STK(1) = _f_20;
          STK(2) = FID_Telomare_exec_k157;
          WL_PUSHN(3);
        } else {
          u64 _t_14 = task_node(e, FID_Telomare_exec_k157, WL_CONT, WL_IDX, 1);
          e.mem[_t_14 + 0] = _f_18;
          e.mem[_t_14 + 1] = _f_20;
          WL_CONT = term_tsk(FID_Telomare_exec_k157, _t_14);
          WL_IDX = 2;
        }
        r0 = _f_17;
        r1 = _f_21;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_KR) {
      Term _fb_8[1];
      u64 _sp_8 = ctr_take(e, _f_0, 1, _fb_8);
      Term _f_24 = _fb_8[0];
      spare_free(e, cls_fit(1), _sp_8);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_exec_k159;
        WL_PUSHN(1);
      } else {
        u64 _t_17 = task_node(e, FID_Telomare_exec_k159, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_exec_k159, _t_17);
        WL_IDX = 0;
      }
      r0 = _f_24;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_KL) {
      Term _fb_9[1];
      u64 _sp_9 = ctr_take(e, _f_0, 1, _fb_9);
      Term _f_25 = _fb_9[0];
      spare_free(e, cls_fit(1), _sp_9);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_exec_k160;
        WL_PUSHN(1);
      } else {
        u64 _t_18 = task_node(e, FID_Telomare_exec_k160, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_exec_k160, _t_18);
        WL_IDX = 0;
      }
      r0 = _f_25;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_Sel) {
      Term _fb_10[2];
      u64 _sp_10 = ctr_take(e, _f_0, 2, _fb_10);
      Term _f_26 = _fb_10[0];
      Term _f_27 = _fb_10[1];
      u32 _v_1 = 0;
      Term _o_2[1];
      if (spin_15(e, _o_2, _f_26, _d_0) == 0) {
        return 0;
      }
      _v_1 = (u32)_o_2[0];
      spare_free(e, cls_fit(2), _sp_10);
      r0 = _f_27;
      r1 = _d_0;
      r2 = _v_1;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_Tst) {
      Term _fb_11[2];
      u64 _sp_11 = ctr_take(e, _f_0, 2, _fb_11);
      Term _f_28 = _fb_11[0];
      Term _f_29 = _fb_11[1];
      _d_0 = term_keep(e, _d_0, 1);
      spare_free(e, cls_fit(2), _sp_11);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_29;
        STK(1) = _d_0;
        STK(2) = FID_Telomare_exec_k161;
        WL_PUSHN(3);
      } else {
        u64 _t_19 = task_node(e, FID_Telomare_exec_k161, WL_CONT, WL_IDX, 1);
        e.mem[_t_19 + 0] = _f_29;
        e.mem[_t_19 + 1] = _d_0;
        WL_CONT = term_tsk(FID_Telomare_exec_k161, _t_19);
        WL_IDX = 2;
      }
      r0 = _f_28;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_Alt) {
      Term _fb_13[2];
      u64 _sp_13 = ctr_take(e, _f_0, 2, _fb_13);
      Term _f_33 = _fb_13[0];
      Term _f_34 = _fb_13[1];
      if (_c_0 == 1) {
        term_sink(e, _f_34);
        spare_free(e, cls_fit(2), _sp_13);
        r0 = _f_33;
        r1 = _d_0;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_Telomare_exec);
      } else {
        term_sink(e, _f_33);
        spare_free(e, cls_fit(2), _sp_13);
        r0 = _f_34;
        r1 = _d_0;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Opt) {
      Term _fb_14[1];
      u64 _sp_14 = ctr_take(e, _f_0, 1, _fb_14);
      Term _f_35 = _fb_14[0];
      if (_c_0 == 1) {
        spare_free(e, cls_fit(1), _sp_14);
        r0 = _f_35;
        r1 = _d_0;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_Telomare_exec);
      } else {
        term_sink(e, _f_35);
        spare_free(e, cls_fit(1), _sp_14);
        r0 = _d_0;
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Opn) {
      Term _fb_15[1];
      u64 _sp_15 = ctr_take(e, _f_0, 1, _fb_15);
      Term _f_36 = _fb_15[0];
      if (_c_0 == 1) {
        term_sink(e, _f_36);
        spare_free(e, cls_fit(1), _sp_15);
        r0 = _d_0;
        WL_RETN(1);
      } else {
        spare_free(e, cls_fit(1), _sp_15);
        r0 = _f_36;
        r1 = _d_0;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Rep) {
      Term _fb_16[1];
      u64 _sp_16 = ctr_take(e, _f_0, 1, _fb_16);
      Term _f_37 = _fb_16[0];
      _f_37 = term_keep(e, _f_37, 1);
      spare_free(e, cls_fit(1), _sp_16);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_37;
        STK(1) = FID_Telomare_exec_k162;
        WL_PUSHN(2);
      } else {
        u64 _t_21 = task_node(e, FID_Telomare_exec_k162, WL_CONT, WL_IDX, 1);
        e.mem[_t_21 + 0] = _f_37;
        WL_CONT = term_tsk(FID_Telomare_exec_k162, _t_21);
        WL_IDX = 1;
      }
      r0 = _f_37;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_TwW) {
      Term _fb_17[2];
      u64 _sp_17 = ctr_take(e, _f_0, 2, _fb_17);
      Term _f_39 = _fb_17[0];
      Term _f_40 = _fb_17[1];
      _f_40 = term_keep(e, _f_40, 1);
      spare_free(e, cls_fit(2), _sp_17);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_39;
        STK(1) = _f_40;
        STK(2) = FID_Telomare_exec_k163;
        WL_PUSHN(3);
      } else {
        u64 _t_23 = task_node(e, FID_Telomare_exec_k163, WL_CONT, WL_IDX, 1);
        e.mem[_t_23 + 0] = _f_39;
        e.mem[_t_23 + 1] = _f_40;
        WL_CONT = term_tsk(FID_Telomare_exec_k163, _t_23);
        WL_IDX = 2;
      }
      r0 = _f_40;
      r1 = _d_0;
      r2 = 1;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_TwU) {
      Term _fb_18[2];
      u64 _sp_18 = ctr_take(e, _f_0, 2, _fb_18);
      Term _f_43 = _fb_18[0];
      Term _f_44 = _fb_18[1];
      _f_44 = term_keep(e, _f_44, 1);
      spare_free(e, cls_fit(2), _sp_18);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_43;
        STK(1) = _f_44;
        STK(2) = FID_Telomare_exec_k164;
        WL_PUSHN(3);
      } else {
        u64 _t_25 = task_node(e, FID_Telomare_exec_k164, WL_CONT, WL_IDX, 1);
        e.mem[_t_25 + 0] = _f_43;
        e.mem[_t_25 + 1] = _f_44;
        WL_CONT = term_tsk(FID_Telomare_exec_k164, _t_25);
        WL_IDX = 2;
      }
      r0 = _f_44;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_TwGW) {
      Term _fb_19[2];
      u64 _sp_19 = ctr_take(e, _f_0, 2, _fb_19);
      Term _f_47 = _fb_19[0];
      Term _f_48 = _fb_19[1];
      _f_48 = term_keep(e, _f_48, 1);
      spare_free(e, cls_fit(2), _sp_19);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_47;
        STK(1) = _f_48;
        STK(2) = FID_Telomare_exec_k165;
        WL_PUSHN(3);
      } else {
        u64 _t_27 = task_node(e, FID_Telomare_exec_k165, WL_CONT, WL_IDX, 1);
        e.mem[_t_27 + 0] = _f_47;
        e.mem[_t_27 + 1] = _f_48;
        WL_CONT = term_tsk(FID_Telomare_exec_k165, _t_27);
        WL_IDX = 2;
      }
      r0 = _f_48;
      r1 = _d_0;
      r2 = 1;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    } else {
      Term _fb_20[2];
      u64 _sp_20 = ctr_take(e, _f_0, 2, _fb_20);
      Term _f_52 = _fb_20[0];
      Term _f_53 = _fb_20[1];
      _f_53 = term_keep(e, _f_53, 1);
      spare_free(e, cls_fit(2), _sp_20);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_52;
        STK(1) = _f_53;
        STK(2) = FID_Telomare_exec_k167;
        WL_PUSHN(3);
      } else {
        u64 _t_31 = task_node(e, FID_Telomare_exec_k167, WL_CONT, WL_IDX, 1);
        e.mem[_t_31 + 0] = _f_52;
        e.mem[_t_31 + 1] = _f_53;
        WL_CONT = term_tsk(FID_Telomare_exec_k167, _t_31);
        WL_IDX = 2;
      }
      r0 = _f_53;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_Telomare_exec);
    }
    WL_SPUN
  }}

  WL_CASE(FID_Telomare_exec_k148)
    WL_POPN(1);
    Term _f_6 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_1 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _f_6;
      e.mem[_t_1 + 1] = _h_0;
      e.mem[_t_1 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_1);
    }
    r0 = _f_6;
    r1 = _h_0;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k149)
    WL_POPN(2);
    Term _f_9 = STK(0);
    Term _d_1 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_1;
      STK(1) = FID_Telomare_exec_k150;
      WL_PUSHN(2);
    } else {
      u64 _t_3 = task_node(e, FID_Telomare_exec_k150, WL_CONT, WL_IDX, 1);
      e.mem[_t_3 + 0] = _h_1;
      WL_CONT = term_tsk(FID_Telomare_exec_k150, _t_3);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_4 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_4 + 0] = _f_9;
      e.mem[_t_4 + 1] = _d_1;
      e.mem[_t_4 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_4);
    }
    r0 = _f_9;
    r1 = _d_1;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k150)
    WL_POPN(1);
    Term _h_3 = STK(0);
    Term _h_2 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_3);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_2);
    r0 = term_ctr(CID____Spec_Pair, _nd_0);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_exec_k151)
    WL_POPN(1);
    Term _f_12 = STK(0);
    Term _h_4 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_4;
      STK(1) = FID_Telomare_exec_k152;
      WL_PUSHN(2);
    } else {
      u64 _t_6 = task_node(e, FID_Telomare_exec_k152, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _h_4;
      WL_CONT = term_tsk(FID_Telomare_exec_k152, _t_6);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_7 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _f_12;
      e.mem[_t_7 + 1] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_7 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_7);
    }
    r0 = _f_12;
    r1 = term_pak(CID____Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k152)
    WL_POPN(1);
    Term _h_6 = STK(0);
    Term _h_5 = r0;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, _h_6);
    e.mem[_nd_1 + 1] = rfc_seal(e, _h_5);
    r0 = term_ctr(CID____Spec_Pair, _nd_1);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_exec_k153)
    WL_POPN(2);
    Term _f_15 = STK(0);
    Term _f_16 = STK(1);
    Term _h_7 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_7;
      STK(1) = FID_Telomare_exec_k154;
      WL_PUSHN(2);
    } else {
      u64 _t_9 = task_node(e, FID_Telomare_exec_k154, WL_CONT, WL_IDX, 1);
      e.mem[_t_9 + 0] = _h_7;
      WL_CONT = term_tsk(FID_Telomare_exec_k154, _t_9);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_10 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_10 + 0] = _f_15;
      e.mem[_t_10 + 1] = _f_16;
      e.mem[_t_10 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_10);
    }
    r0 = _f_15;
    r1 = _f_16;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k154)
    WL_POPN(1);
    Term _h_9 = STK(0);
    Term _h_8 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _h_9);
    e.mem[_nd_2 + 1] = rfc_seal(e, _h_8);
    r0 = term_ctr(CID____Spec_Pair, _nd_2);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_exec_k155)
    WL_POPN(1);
    Term _f_19 = STK(0);
    Term _h_10 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_10;
      STK(1) = FID_Telomare_exec_k156;
      WL_PUSHN(2);
    } else {
      u64 _t_12 = task_node(e, FID_Telomare_exec_k156, WL_CONT, WL_IDX, 1);
      e.mem[_t_12 + 0] = _h_10;
      WL_CONT = term_tsk(FID_Telomare_exec_k156, _t_12);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_13 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = _f_19;
      e.mem[_t_13 + 1] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_13 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_13);
    }
    r0 = _f_19;
    r1 = term_pak(CID____Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k156)
    WL_POPN(1);
    Term _h_12 = STK(0);
    Term _h_11 = r0;
    WL_OPEN
    u64 _nd_3 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_3 + 0] = rfc_seal(e, _h_12);
    e.mem[_nd_3 + 1] = rfc_seal(e, _h_11);
    r0 = term_ctr(CID____Spec_Pair, _nd_3);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_exec_k157)
    WL_POPN(2);
    Term _f_22 = STK(0);
    Term _f_23 = STK(1);
    Term _h_13 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_13;
      STK(1) = FID_Telomare_exec_k158;
      WL_PUSHN(2);
    } else {
      u64 _t_15 = task_node(e, FID_Telomare_exec_k158, WL_CONT, WL_IDX, 1);
      e.mem[_t_15 + 0] = _h_13;
      WL_CONT = term_tsk(FID_Telomare_exec_k158, _t_15);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_16 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_16 + 0] = _f_22;
      e.mem[_t_16 + 1] = _f_23;
      e.mem[_t_16 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_16);
    }
    r0 = _f_22;
    r1 = _f_23;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k158)
    WL_POPN(1);
    Term _h_15 = STK(0);
    Term _h_14 = r0;
    WL_OPEN
    u64 _nd_4 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_4 + 0] = rfc_seal(e, _h_15);
    e.mem[_nd_4 + 1] = rfc_seal(e, _h_14);
    r0 = term_ctr(CID____Spec_Pair, _nd_4);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_exec_k159)
    Term _h_16 = r0;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_5 + 0] = rfc_seal(e, _h_16);
    e.mem[_nd_5 + 1] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    r0 = term_ctr(CID____Spec_Pair, _nd_5);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_exec_k160)
    Term _h_17 = r0;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_6 + 0] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    e.mem[_nd_6 + 1] = rfc_seal(e, _h_17);
    r0 = term_ctr(CID____Spec_Pair, _nd_6);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_exec_k161)
    WL_POPN(2);
    Term _f_30 = STK(0);
    Term _d_2 = STK(1);
    Term _h_18 = r0;
    WL_OPEN
    u32 _v_2 = 0;
    Term _o_3[1];
    if (spin_27(e, _o_3, _h_18) == 0) {
      return 0;
    }
    _v_2 = (u32)_o_3[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_20 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = _f_30;
      e.mem[_t_20 + 1] = _d_2;
      e.mem[_t_20 + 2] = _v_2;
      return term_tsk(FID_Telomare_exec, _t_20);
    }
    r0 = _f_30;
    r1 = _d_2;
    r2 = _v_2;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k162)
    WL_POPN(1);
    Term _f_38 = STK(0);
    Term _h_19 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_22 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_22 + 0] = _f_38;
      e.mem[_t_22 + 1] = _h_19;
      e.mem[_t_22 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_22);
    }
    r0 = _f_38;
    r1 = _h_19;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k163)
    WL_POPN(2);
    Term _f_41 = STK(0);
    Term _f_42 = STK(1);
    Term _d1_0 = r0;
    WL_OPEN
    u32 _v_3 = 0;
    Term _o_4[1];
    if (spin_15(e, _o_4, _f_41, _d1_0) == 0) {
      return 0;
    }
    _v_3 = (u32)_o_4[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_24 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_24 + 0] = _f_42;
      e.mem[_t_24 + 1] = _d1_0;
      e.mem[_t_24 + 2] = _v_3;
      return term_tsk(FID_Telomare_exec, _t_24);
    }
    r0 = _f_42;
    r1 = _d1_0;
    r2 = _v_3;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k164)
    WL_POPN(2);
    Term _f_45 = STK(0);
    Term _f_46 = STK(1);
    Term _d1_1 = r0;
    WL_OPEN
    u32 _v_4 = 0;
    Term _o_5[1];
    if (spin_15(e, _o_5, _f_45, _d1_1) == 0) {
      return 0;
    }
    _v_4 = (u32)_o_5[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_26 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_26 + 0] = _f_46;
      e.mem[_t_26 + 1] = _d1_1;
      e.mem[_t_26 + 2] = _v_4;
      return term_tsk(FID_Telomare_exec, _t_26);
    }
    r0 = _f_46;
    r1 = _d1_1;
    r2 = _v_4;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k165)
    WL_POPN(2);
    Term _f_49 = STK(0);
    Term _f_50 = STK(1);
    Term _d1_2 = r0;
    WL_OPEN
    _d1_2 = term_keep(e, _d1_2, 1);
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_50;
      STK(1) = _d1_2;
      STK(2) = FID_Telomare_exec_k166;
      WL_PUSHN(3);
    } else {
      u64 _t_28 = task_node(e, FID_Telomare_exec_k166, WL_CONT, WL_IDX, 1);
      e.mem[_t_28 + 0] = _f_50;
      e.mem[_t_28 + 1] = _d1_2;
      WL_CONT = term_tsk(FID_Telomare_exec_k166, _t_28);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_29 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_29 + 0] = _f_49;
      e.mem[_t_29 + 1] = _d1_2;
      e.mem[_t_29 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_29);
    }
    r0 = _f_49;
    r1 = _d1_2;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k166)
    WL_POPN(2);
    Term _f_51 = STK(0);
    Term _d1_3 = STK(1);
    Term _h_20 = r0;
    WL_OPEN
    u32 _v_5 = 0;
    Term _o_6[1];
    if (spin_27(e, _o_6, _h_20) == 0) {
      return 0;
    }
    _v_5 = (u32)_o_6[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_30 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_30 + 0] = _f_51;
      e.mem[_t_30 + 1] = _d1_3;
      e.mem[_t_30 + 2] = _v_5;
      return term_tsk(FID_Telomare_exec, _t_30);
    }
    r0 = _f_51;
    r1 = _d1_3;
    r2 = _v_5;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k167)
    WL_POPN(2);
    Term _f_54 = STK(0);
    Term _f_55 = STK(1);
    Term _d1_4 = r0;
    WL_OPEN
    _d1_4 = term_keep(e, _d1_4, 1);
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_55;
      STK(1) = _d1_4;
      STK(2) = FID_Telomare_exec_k168;
      WL_PUSHN(3);
    } else {
      u64 _t_32 = task_node(e, FID_Telomare_exec_k168, WL_CONT, WL_IDX, 1);
      e.mem[_t_32 + 0] = _f_55;
      e.mem[_t_32 + 1] = _d1_4;
      WL_CONT = term_tsk(FID_Telomare_exec_k168, _t_32);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_33 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_33 + 0] = _f_54;
      e.mem[_t_33 + 1] = _d1_4;
      e.mem[_t_33 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_33);
    }
    r0 = _f_54;
    r1 = _d1_4;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_exec_k168)
    WL_POPN(2);
    Term _f_56 = STK(0);
    Term _d1_5 = STK(1);
    Term _h_21 = r0;
    WL_OPEN
    u32 _v_6 = 0;
    Term _o_7[1];
    if (spin_27(e, _o_7, _h_21) == 0) {
      return 0;
    }
    _v_6 = (u32)_o_7[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_34 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_34 + 0] = _f_56;
      e.mem[_t_34 + 1] = _d1_5;
      e.mem[_t_34 + 2] = _v_6;
      return term_tsk(FID_Telomare_exec, _t_34);
    }
    r0 = _f_56;
    r1 = _d1_5;
    r2 = _v_6;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec)
    Term _f_0 = r0;
    Term _m_0 = r1;
    Term _d_0 = r2;
    u32 _c_0 = r3;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_Telomare_Zap) {
      term_sink(e, _d_0);
      r0 = term_pak(CID____Spec_Atom, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Get) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _f_0, 1, _fb_0);
      Term _f_1 = _fb_0[0];
      Term _o_0[1];
      if (spin_12(e, _o_0, _f_1, _d_0) == 0) {
        return 0;
      }
      spare_free(e, cls_fit(1), _sp_0);
      r0 = _o_0[0];
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_On) {
      Term _fb_1[2];
      u64 _sp_1 = ctr_take(e, _f_0, 2, _fb_1);
      Term _f_2 = _fb_1[0];
      Term _f_3 = _fb_1[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_2 = term_peek(e.mem, _m_0);
        Term _f_4 = e.mem[_sp_2 + 0];
        Term _v_0 = 0;
        Term _o_1[1];
        if (spin_12(e, _o_1, _f_2, _d_0) == 0) {
          return 0;
        }
        _v_0 = _o_1[0];
        spare_free(e, cls_fit(2), _sp_1);
        r0 = _f_3;
        r1 = _f_4;
        r2 = _v_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Telomare_pexec);
      } else {
        Term _v_1 = 0;
        Term _o_2[1];
        if (spin_12(e, _o_2, _f_2, _d_0) == 0) {
          return 0;
        }
        _v_1 = _o_2[0];
        spare_free(e, cls_fit(2), _sp_1);
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
          u64 _t_0 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_0 + 0] = _f_3;
          e.mem[_t_0 + 1] = _v_1;
          e.mem[_t_0 + 2] = 0;
          return term_tsk(FID_Telomare_exec, _t_0);
        }
        r0 = _f_3;
        r1 = _v_1;
        r2 = 0;
        WL_JMP(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Seq) {
      Term _fb_2[2];
      u64 _sp_3 = ctr_take(e, _f_0, 2, _fb_2);
      Term _f_5 = _fb_2[0];
      Term _f_6 = _fb_2[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        u64 _sp_4 = term_peek(e.mem, _m_0);
        Term _f_7 = e.mem[_sp_4 + 0];
        Term _f_8 = e.mem[_sp_4 + 1];
        spare_free(e, cls_fit(2), _sp_3);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_6;
          STK(1) = _f_8;
          STK(2) = FID_Telomare_pexec_k172;
          WL_PUSHN(3);
        } else {
          u64 _t_1 = task_node(e, FID_Telomare_pexec_k172, WL_CONT, WL_IDX, 1);
          e.mem[_t_1 + 0] = _f_6;
          e.mem[_t_1 + 1] = _f_8;
          WL_CONT = term_tsk(FID_Telomare_pexec_k172, _t_1);
          WL_IDX = 2;
        }
        r0 = _f_5;
        r1 = _f_7;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Telomare_pexec);
      } else {
        spare_free(e, cls_fit(2), _sp_3);
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_6;
          STK(1) = FID_Telomare_pexec_k173;
          WL_PUSHN(2);
        } else {
          u64 _t_3 = task_node(e, FID_Telomare_pexec_k173, WL_CONT, WL_IDX, 1);
          e.mem[_t_3 + 0] = _f_6;
          WL_CONT = term_tsk(FID_Telomare_pexec_k173, _t_3);
          WL_IDX = 1;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
          u64 _t_4 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_4 + 0] = _f_5;
          e.mem[_t_4 + 1] = _d_0;
          e.mem[_t_4 + 2] = 0;
          return term_tsk(FID_Telomare_exec, _t_4);
        }
        r0 = _f_5;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Dup) {
      Term _fb_3[2];
      u64 _sp_5 = ctr_take(e, _f_0, 2, _fb_3);
      Term _f_12 = _fb_3[0];
      Term _f_13 = _fb_3[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        u64 _sp_6 = term_peek(e.mem, _m_0);
        Term _f_14 = e.mem[_sp_6 + 0];
        Term _f_15 = e.mem[_sp_6 + 1];
        _d_0 = term_keep(e, _d_0, 1);
        spare_free(e, cls_fit(2), _sp_5);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_13;
          STK(1) = _f_15;
          STK(2) = _d_0;
          STK(3) = FID_Telomare_pexec_k174;
          WL_PUSHN(4);
        } else {
          u64 _t_6 = task_node(e, FID_Telomare_pexec_k174, WL_CONT, WL_IDX, 1);
          e.mem[_t_6 + 0] = _f_13;
          e.mem[_t_6 + 1] = _f_15;
          e.mem[_t_6 + 2] = _d_0;
          WL_CONT = term_tsk(FID_Telomare_pexec_k174, _t_6);
          WL_IDX = 3;
        }
        r0 = _f_12;
        r1 = _f_14;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Telomare_pexec);
      } else if (term_aux(_m_0) == CID_Telomare_PFork) {
        u64 _sp_7 = term_peek(e.mem, _m_0);
        Term _f_18 = e.mem[_sp_7 + 0];
        Term _f_19 = e.mem[_sp_7 + 1];
        spare_free(e, cls_fit(2), _sp_5);
        if (!seq) {
          _d_0 = term_keep(e, _d_0, 1);
          u64 _t_9 = task_node(e, FID_Telomare_pexec_j176, WL_CONT, WL_IDX, 2);
          u64 _t_10 = task_node(e, FID_Telomare_pexec, term_tsk(FID_Telomare_pexec_j176, _t_9), 0, 0);
          e.mem[_t_10 + 0] = _f_12;
          e.mem[_t_10 + 1] = _f_18;
          e.mem[_t_10 + 2] = _d_0;
          e.mem[_t_10 + 3] = 0;
          e.mem[_t_9 + 0] = term_tsk(FID_Telomare_pexec, _t_10);
          u64 _t_11 = task_node(e, FID_Telomare_pexec, term_tsk(FID_Telomare_pexec_j176, _t_9), 1, 0);
          e.mem[_t_11 + 0] = _f_13;
          e.mem[_t_11 + 1] = _f_19;
          e.mem[_t_11 + 2] = _d_0;
          e.mem[_t_11 + 3] = 0;
          e.mem[_t_9 + 1] = term_tsk(FID_Telomare_pexec, _t_11);
          return term_tsk(FID_Telomare_pexec_j176, _t_9);
        }
        _d_0 = term_keep(e, _d_0, 1);
        WL_ROOM(4);
        STK(0) = _f_13;
        STK(1) = _f_19;
        STK(2) = _d_0;
        STK(3) = FID_Telomare_pexec_k176;
        WL_PUSHN(4);
        r0 = _f_12;
        r1 = _f_18;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Telomare_pexec);
      } else {
        _d_0 = term_keep(e, _d_0, 1);
        spare_free(e, cls_fit(2), _sp_5);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_13;
          STK(1) = _d_0;
          STK(2) = FID_Telomare_pexec_k179;
          WL_PUSHN(3);
        } else {
          u64 _t_14 = task_node(e, FID_Telomare_pexec_k179, WL_CONT, WL_IDX, 1);
          e.mem[_t_14 + 0] = _f_13;
          e.mem[_t_14 + 1] = _d_0;
          WL_CONT = term_tsk(FID_Telomare_pexec_k179, _t_14);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
          u64 _t_15 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_15 + 0] = _f_12;
          e.mem[_t_15 + 1] = _d_0;
          e.mem[_t_15 + 2] = 0;
          return term_tsk(FID_Telomare_exec, _t_15);
        }
        r0 = _f_12;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Par) {
      Term _fb_4[2];
      u64 _sp_8 = ctr_take(e, _f_0, 2, _fb_4);
      Term _f_23 = _fb_4[0];
      Term _f_24 = _fb_4[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        u64 _sp_9 = term_peek(e.mem, _m_0);
        Term _f_25 = e.mem[_sp_9 + 0];
        Term _f_26 = e.mem[_sp_9 + 1];
        if (term_aux(_d_0) == CID____Spec_Atom) {
          spare_free(e, cls_fit(2), _sp_8);
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_24;
            STK(1) = _f_26;
            STK(2) = FID_Telomare_pexec_k181;
            WL_PUSHN(3);
          } else {
            u64 _t_18 = task_node(e, FID_Telomare_pexec_k181, WL_CONT, WL_IDX, 1);
            e.mem[_t_18 + 0] = _f_24;
            e.mem[_t_18 + 1] = _f_26;
            WL_CONT = term_tsk(FID_Telomare_pexec_k181, _t_18);
            WL_IDX = 2;
          }
          r0 = _f_23;
          r1 = _f_25;
          r2 = term_pak(CID____Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        } else {
          Term _fb_5[2];
          u64 _sp_10 = ctr_take(e, _d_0, 2, _fb_5);
          Term _f_29 = _fb_5[0];
          Term _f_30 = _fb_5[1];
          spare_free(e, cls_fit(2), _sp_10);
          spare_free(e, cls_fit(2), _sp_8);
          if (seq) {
            WL_ROOM(4);
            STK(0) = _f_24;
            STK(1) = _f_26;
            STK(2) = _f_30;
            STK(3) = FID_Telomare_pexec_k183;
            WL_PUSHN(4);
          } else {
            u64 _t_21 = task_node(e, FID_Telomare_pexec_k183, WL_CONT, WL_IDX, 1);
            e.mem[_t_21 + 0] = _f_24;
            e.mem[_t_21 + 1] = _f_26;
            e.mem[_t_21 + 2] = _f_30;
            WL_CONT = term_tsk(FID_Telomare_pexec_k183, _t_21);
            WL_IDX = 3;
          }
          r0 = _f_23;
          r1 = _f_25;
          r2 = _f_29;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        }
      } else if (term_aux(_m_0) == CID_Telomare_PFork) {
        u64 _sp_11 = term_peek(e.mem, _m_0);
        Term _f_34 = e.mem[_sp_11 + 0];
        Term _f_35 = e.mem[_sp_11 + 1];
        if (term_aux(_d_0) == CID____Spec_Atom) {
          spare_free(e, cls_fit(2), _sp_8);
          if (!seq) {
            u64 _t_24 = task_node(e, FID_Telomare_pexec_j185, WL_CONT, WL_IDX, 2);
            u64 _t_25 = task_node(e, FID_Telomare_pexec, term_tsk(FID_Telomare_pexec_j185, _t_24), 0, 0);
            e.mem[_t_25 + 0] = _f_23;
            e.mem[_t_25 + 1] = _f_34;
            e.mem[_t_25 + 2] = term_pak(CID____Spec_Atom, 0);
            e.mem[_t_25 + 3] = 0;
            e.mem[_t_24 + 0] = term_tsk(FID_Telomare_pexec, _t_25);
            u64 _t_26 = task_node(e, FID_Telomare_pexec, term_tsk(FID_Telomare_pexec_j185, _t_24), 1, 0);
            e.mem[_t_26 + 0] = _f_24;
            e.mem[_t_26 + 1] = _f_35;
            e.mem[_t_26 + 2] = term_pak(CID____Spec_Atom, 0);
            e.mem[_t_26 + 3] = 0;
            e.mem[_t_24 + 1] = term_tsk(FID_Telomare_pexec, _t_26);
            return term_tsk(FID_Telomare_pexec_j185, _t_24);
          }
          WL_ROOM(3);
          STK(0) = _f_24;
          STK(1) = _f_35;
          STK(2) = FID_Telomare_pexec_k185;
          WL_PUSHN(3);
          r0 = _f_23;
          r1 = _f_34;
          r2 = term_pak(CID____Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        } else {
          Term _fb_6[2];
          u64 _sp_12 = ctr_take(e, _d_0, 2, _fb_6);
          Term _f_38 = _fb_6[0];
          Term _f_39 = _fb_6[1];
          spare_free(e, cls_fit(2), _sp_12);
          spare_free(e, cls_fit(2), _sp_8);
          if (!seq) {
            u64 _t_29 = task_node(e, FID_Telomare_pexec_j188, WL_CONT, WL_IDX, 2);
            u64 _t_30 = task_node(e, FID_Telomare_pexec, term_tsk(FID_Telomare_pexec_j188, _t_29), 0, 0);
            e.mem[_t_30 + 0] = _f_23;
            e.mem[_t_30 + 1] = _f_34;
            e.mem[_t_30 + 2] = _f_38;
            e.mem[_t_30 + 3] = 0;
            e.mem[_t_29 + 0] = term_tsk(FID_Telomare_pexec, _t_30);
            u64 _t_31 = task_node(e, FID_Telomare_pexec, term_tsk(FID_Telomare_pexec_j188, _t_29), 1, 0);
            e.mem[_t_31 + 0] = _f_24;
            e.mem[_t_31 + 1] = _f_35;
            e.mem[_t_31 + 2] = _f_39;
            e.mem[_t_31 + 3] = 0;
            e.mem[_t_29 + 1] = term_tsk(FID_Telomare_pexec, _t_31);
            return term_tsk(FID_Telomare_pexec_j188, _t_29);
          }
          WL_ROOM(4);
          STK(0) = _f_24;
          STK(1) = _f_35;
          STK(2) = _f_39;
          STK(3) = FID_Telomare_pexec_k188;
          WL_PUSHN(4);
          r0 = _f_23;
          r1 = _f_34;
          r2 = _f_38;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        }
      } else {
        if (term_aux(_d_0) == CID____Spec_Atom) {
          spare_free(e, cls_fit(2), _sp_8);
          if (seq) {
            WL_ROOM(2);
            STK(0) = _f_24;
            STK(1) = FID_Telomare_pexec_k191;
            WL_PUSHN(2);
          } else {
            u64 _t_34 = task_node(e, FID_Telomare_pexec_k191, WL_CONT, WL_IDX, 1);
            e.mem[_t_34 + 0] = _f_24;
            WL_CONT = term_tsk(FID_Telomare_pexec_k191, _t_34);
            WL_IDX = 1;
          }
          if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
            u64 _t_35 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_35 + 0] = _f_23;
            e.mem[_t_35 + 1] = term_pak(CID____Spec_Atom, 0);
            e.mem[_t_35 + 2] = 0;
            return term_tsk(FID_Telomare_exec, _t_35);
          }
          r0 = _f_23;
          r1 = term_pak(CID____Spec_Atom, 0);
          r2 = 0;
          WL_JMP(FID_Telomare_exec);
        } else {
          Term _fb_7[2];
          u64 _sp_13 = ctr_take(e, _d_0, 2, _fb_7);
          Term _f_44 = _fb_7[0];
          Term _f_45 = _fb_7[1];
          spare_free(e, cls_fit(2), _sp_13);
          spare_free(e, cls_fit(2), _sp_8);
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_24;
            STK(1) = _f_45;
            STK(2) = FID_Telomare_pexec_k193;
            WL_PUSHN(3);
          } else {
            u64 _t_38 = task_node(e, FID_Telomare_pexec_k193, WL_CONT, WL_IDX, 1);
            e.mem[_t_38 + 0] = _f_24;
            e.mem[_t_38 + 1] = _f_45;
            WL_CONT = term_tsk(FID_Telomare_pexec_k193, _t_38);
            WL_IDX = 2;
          }
          if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
            u64 _t_39 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_39 + 0] = _f_23;
            e.mem[_t_39 + 1] = _f_44;
            e.mem[_t_39 + 2] = 0;
            return term_tsk(FID_Telomare_exec, _t_39);
          }
          r0 = _f_23;
          r1 = _f_44;
          r2 = 0;
          WL_JMP(FID_Telomare_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_Telomare_Swp) {
      Term _fb_8[2];
      u64 _sp_14 = ctr_take(e, _f_0, 2, _fb_8);
      Term _f_48 = _fb_8[0];
      Term _f_49 = _fb_8[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        u64 _sp_15 = term_peek(e.mem, _m_0);
        Term _f_50 = e.mem[_sp_15 + 0];
        Term _f_51 = e.mem[_sp_15 + 1];
        if (term_aux(_d_0) == CID____Spec_Atom) {
          spare_free(e, cls_fit(2), _sp_14);
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_49;
            STK(1) = _f_51;
            STK(2) = FID_Telomare_pexec_k195;
            WL_PUSHN(3);
          } else {
            u64 _t_42 = task_node(e, FID_Telomare_pexec_k195, WL_CONT, WL_IDX, 1);
            e.mem[_t_42 + 0] = _f_49;
            e.mem[_t_42 + 1] = _f_51;
            WL_CONT = term_tsk(FID_Telomare_pexec_k195, _t_42);
            WL_IDX = 2;
          }
          r0 = _f_48;
          r1 = _f_50;
          r2 = term_pak(CID____Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        } else {
          Term _fb_9[2];
          u64 _sp_16 = ctr_take(e, _d_0, 2, _fb_9);
          Term _f_54 = _fb_9[0];
          Term _f_55 = _fb_9[1];
          spare_free(e, cls_fit(2), _sp_16);
          spare_free(e, cls_fit(2), _sp_14);
          if (seq) {
            WL_ROOM(4);
            STK(0) = _f_49;
            STK(1) = _f_51;
            STK(2) = _f_54;
            STK(3) = FID_Telomare_pexec_k197;
            WL_PUSHN(4);
          } else {
            u64 _t_45 = task_node(e, FID_Telomare_pexec_k197, WL_CONT, WL_IDX, 1);
            e.mem[_t_45 + 0] = _f_49;
            e.mem[_t_45 + 1] = _f_51;
            e.mem[_t_45 + 2] = _f_54;
            WL_CONT = term_tsk(FID_Telomare_pexec_k197, _t_45);
            WL_IDX = 3;
          }
          r0 = _f_48;
          r1 = _f_50;
          r2 = _f_55;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        }
      } else if (term_aux(_m_0) == CID_Telomare_PFork) {
        u64 _sp_17 = term_peek(e.mem, _m_0);
        Term _f_59 = e.mem[_sp_17 + 0];
        Term _f_60 = e.mem[_sp_17 + 1];
        if (term_aux(_d_0) == CID____Spec_Atom) {
          spare_free(e, cls_fit(2), _sp_14);
          if (!seq) {
            u64 _t_48 = task_node(e, FID_Telomare_pexec_j199, WL_CONT, WL_IDX, 2);
            u64 _t_49 = task_node(e, FID_Telomare_pexec, term_tsk(FID_Telomare_pexec_j199, _t_48), 0, 0);
            e.mem[_t_49 + 0] = _f_48;
            e.mem[_t_49 + 1] = _f_59;
            e.mem[_t_49 + 2] = term_pak(CID____Spec_Atom, 0);
            e.mem[_t_49 + 3] = 0;
            e.mem[_t_48 + 0] = term_tsk(FID_Telomare_pexec, _t_49);
            u64 _t_50 = task_node(e, FID_Telomare_pexec, term_tsk(FID_Telomare_pexec_j199, _t_48), 1, 0);
            e.mem[_t_50 + 0] = _f_49;
            e.mem[_t_50 + 1] = _f_60;
            e.mem[_t_50 + 2] = term_pak(CID____Spec_Atom, 0);
            e.mem[_t_50 + 3] = 0;
            e.mem[_t_48 + 1] = term_tsk(FID_Telomare_pexec, _t_50);
            return term_tsk(FID_Telomare_pexec_j199, _t_48);
          }
          WL_ROOM(3);
          STK(0) = _f_49;
          STK(1) = _f_60;
          STK(2) = FID_Telomare_pexec_k199;
          WL_PUSHN(3);
          r0 = _f_48;
          r1 = _f_59;
          r2 = term_pak(CID____Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        } else {
          Term _fb_10[2];
          u64 _sp_18 = ctr_take(e, _d_0, 2, _fb_10);
          Term _f_63 = _fb_10[0];
          Term _f_64 = _fb_10[1];
          spare_free(e, cls_fit(2), _sp_18);
          spare_free(e, cls_fit(2), _sp_14);
          if (!seq) {
            u64 _t_53 = task_node(e, FID_Telomare_pexec_j202, WL_CONT, WL_IDX, 2);
            u64 _t_54 = task_node(e, FID_Telomare_pexec, term_tsk(FID_Telomare_pexec_j202, _t_53), 0, 0);
            e.mem[_t_54 + 0] = _f_48;
            e.mem[_t_54 + 1] = _f_59;
            e.mem[_t_54 + 2] = _f_64;
            e.mem[_t_54 + 3] = 0;
            e.mem[_t_53 + 0] = term_tsk(FID_Telomare_pexec, _t_54);
            u64 _t_55 = task_node(e, FID_Telomare_pexec, term_tsk(FID_Telomare_pexec_j202, _t_53), 1, 0);
            e.mem[_t_55 + 0] = _f_49;
            e.mem[_t_55 + 1] = _f_60;
            e.mem[_t_55 + 2] = _f_63;
            e.mem[_t_55 + 3] = 0;
            e.mem[_t_53 + 1] = term_tsk(FID_Telomare_pexec, _t_55);
            return term_tsk(FID_Telomare_pexec_j202, _t_53);
          }
          WL_ROOM(4);
          STK(0) = _f_49;
          STK(1) = _f_60;
          STK(2) = _f_63;
          STK(3) = FID_Telomare_pexec_k202;
          WL_PUSHN(4);
          r0 = _f_48;
          r1 = _f_59;
          r2 = _f_64;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        }
      } else {
        if (term_aux(_d_0) == CID____Spec_Atom) {
          spare_free(e, cls_fit(2), _sp_14);
          if (seq) {
            WL_ROOM(2);
            STK(0) = _f_49;
            STK(1) = FID_Telomare_pexec_k205;
            WL_PUSHN(2);
          } else {
            u64 _t_58 = task_node(e, FID_Telomare_pexec_k205, WL_CONT, WL_IDX, 1);
            e.mem[_t_58 + 0] = _f_49;
            WL_CONT = term_tsk(FID_Telomare_pexec_k205, _t_58);
            WL_IDX = 1;
          }
          if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
            u64 _t_59 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_59 + 0] = _f_48;
            e.mem[_t_59 + 1] = term_pak(CID____Spec_Atom, 0);
            e.mem[_t_59 + 2] = 0;
            return term_tsk(FID_Telomare_exec, _t_59);
          }
          r0 = _f_48;
          r1 = term_pak(CID____Spec_Atom, 0);
          r2 = 0;
          WL_JMP(FID_Telomare_exec);
        } else {
          Term _fb_11[2];
          u64 _sp_19 = ctr_take(e, _d_0, 2, _fb_11);
          Term _f_69 = _fb_11[0];
          Term _f_70 = _fb_11[1];
          spare_free(e, cls_fit(2), _sp_19);
          spare_free(e, cls_fit(2), _sp_14);
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_49;
            STK(1) = _f_69;
            STK(2) = FID_Telomare_pexec_k207;
            WL_PUSHN(3);
          } else {
            u64 _t_62 = task_node(e, FID_Telomare_pexec_k207, WL_CONT, WL_IDX, 1);
            e.mem[_t_62 + 0] = _f_49;
            e.mem[_t_62 + 1] = _f_69;
            WL_CONT = term_tsk(FID_Telomare_pexec_k207, _t_62);
            WL_IDX = 2;
          }
          if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
            u64 _t_63 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_63 + 0] = _f_48;
            e.mem[_t_63 + 1] = _f_70;
            e.mem[_t_63 + 2] = 0;
            return term_tsk(FID_Telomare_exec, _t_63);
          }
          r0 = _f_48;
          r1 = _f_70;
          r2 = 0;
          WL_JMP(FID_Telomare_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_Telomare_KR) {
      Term _fb_12[1];
      u64 _sp_20 = ctr_take(e, _f_0, 1, _fb_12);
      Term _f_73 = _fb_12[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_21 = term_peek(e.mem, _m_0);
        Term _f_74 = e.mem[_sp_21 + 0];
        spare_free(e, cls_fit(1), _sp_20);
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_Telomare_pexec_k209;
          WL_PUSHN(1);
        } else {
          u64 _t_66 = task_node(e, FID_Telomare_pexec_k209, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_Telomare_pexec_k209, _t_66);
          WL_IDX = 0;
        }
        r0 = _f_73;
        r1 = _f_74;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Telomare_pexec);
      } else {
        spare_free(e, cls_fit(1), _sp_20);
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_Telomare_pexec_k210;
          WL_PUSHN(1);
        } else {
          u64 _t_67 = task_node(e, FID_Telomare_pexec_k210, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_Telomare_pexec_k210, _t_67);
          WL_IDX = 0;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
          u64 _t_68 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_68 + 0] = _f_73;
          e.mem[_t_68 + 1] = _d_0;
          e.mem[_t_68 + 2] = 0;
          return term_tsk(FID_Telomare_exec, _t_68);
        }
        r0 = _f_73;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_KL) {
      Term _fb_13[1];
      u64 _sp_22 = ctr_take(e, _f_0, 1, _fb_13);
      Term _f_75 = _fb_13[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_23 = term_peek(e.mem, _m_0);
        Term _f_76 = e.mem[_sp_23 + 0];
        spare_free(e, cls_fit(1), _sp_22);
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_Telomare_pexec_k211;
          WL_PUSHN(1);
        } else {
          u64 _t_69 = task_node(e, FID_Telomare_pexec_k211, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_Telomare_pexec_k211, _t_69);
          WL_IDX = 0;
        }
        r0 = _f_75;
        r1 = _f_76;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Telomare_pexec);
      } else {
        spare_free(e, cls_fit(1), _sp_22);
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_Telomare_pexec_k212;
          WL_PUSHN(1);
        } else {
          u64 _t_70 = task_node(e, FID_Telomare_pexec_k212, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_Telomare_pexec_k212, _t_70);
          WL_IDX = 0;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
          u64 _t_71 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_71 + 0] = _f_75;
          e.mem[_t_71 + 1] = _d_0;
          e.mem[_t_71 + 2] = 0;
          return term_tsk(FID_Telomare_exec, _t_71);
        }
        r0 = _f_75;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Sel) {
      Term _fb_14[2];
      u64 _sp_24 = ctr_take(e, _f_0, 2, _fb_14);
      Term _f_77 = _fb_14[0];
      Term _f_78 = _fb_14[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_25 = term_peek(e.mem, _m_0);
        Term _f_79 = e.mem[_sp_25 + 0];
        u32 _v_12 = 0;
        Term _o_3[1];
        if (spin_15(e, _o_3, _f_77, _d_0) == 0) {
          return 0;
        }
        _v_12 = (u32)_o_3[0];
        spare_free(e, cls_fit(2), _sp_24);
        r0 = _f_78;
        r1 = _f_79;
        r2 = _d_0;
        r3 = _v_12;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Telomare_pexec);
      } else {
        u32 _v_13 = 0;
        Term _o_4[1];
        if (spin_15(e, _o_4, _f_77, _d_0) == 0) {
          return 0;
        }
        _v_13 = (u32)_o_4[0];
        spare_free(e, cls_fit(2), _sp_24);
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
          u64 _t_72 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_72 + 0] = _f_78;
          e.mem[_t_72 + 1] = _d_0;
          e.mem[_t_72 + 2] = _v_13;
          return term_tsk(FID_Telomare_exec, _t_72);
        }
        r0 = _f_78;
        r1 = _d_0;
        r2 = _v_13;
        WL_JMP(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Tst) {
      Term _fb_15[2];
      u64 _sp_26 = ctr_take(e, _f_0, 2, _fb_15);
      Term _f_80 = _fb_15[0];
      Term _f_81 = _fb_15[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_27 = term_peek(e.mem, _m_0);
        Term _f_82 = e.mem[_sp_27 + 0];
        _d_0 = term_keep(e, _d_0, 1);
        spare_free(e, cls_fit(2), _sp_26);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_81;
          STK(1) = _f_82;
          STK(2) = _d_0;
          STK(3) = FID_Telomare_pexec_k213;
          WL_PUSHN(4);
        } else {
          u64 _t_73 = task_node(e, FID_Telomare_pexec_k213, WL_CONT, WL_IDX, 1);
          e.mem[_t_73 + 0] = _f_81;
          e.mem[_t_73 + 1] = _f_82;
          e.mem[_t_73 + 2] = _d_0;
          WL_CONT = term_tsk(FID_Telomare_pexec_k213, _t_73);
          WL_IDX = 3;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
          u64 _t_74 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_74 + 0] = _f_80;
          e.mem[_t_74 + 1] = _d_0;
          e.mem[_t_74 + 2] = 0;
          return term_tsk(FID_Telomare_exec, _t_74);
        }
        r0 = _f_80;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_Telomare_exec);
      } else {
        _d_0 = term_keep(e, _d_0, 1);
        spare_free(e, cls_fit(2), _sp_26);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_81;
          STK(1) = _d_0;
          STK(2) = FID_Telomare_pexec_k214;
          WL_PUSHN(3);
        } else {
          u64 _t_76 = task_node(e, FID_Telomare_pexec_k214, WL_CONT, WL_IDX, 1);
          e.mem[_t_76 + 0] = _f_81;
          e.mem[_t_76 + 1] = _d_0;
          WL_CONT = term_tsk(FID_Telomare_pexec_k214, _t_76);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
          u64 _t_77 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_77 + 0] = _f_80;
          e.mem[_t_77 + 1] = _d_0;
          e.mem[_t_77 + 2] = 0;
          return term_tsk(FID_Telomare_exec, _t_77);
        }
        r0 = _f_80;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Alt) {
      Term _fb_16[2];
      u64 _sp_28 = ctr_take(e, _f_0, 2, _fb_16);
      Term _f_86 = _fb_16[0];
      Term _f_87 = _fb_16[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        u64 _sp_29 = term_peek(e.mem, _m_0);
        Term _f_88 = e.mem[_sp_29 + 0];
        Term _f_89 = e.mem[_sp_29 + 1];
        if (_c_0 == 1) {
          term_sink(e, _f_87);
          spare_free(e, cls_fit(2), _sp_28);
          r0 = _f_86;
          r1 = _f_88;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        } else {
          term_sink(e, _f_86);
          spare_free(e, cls_fit(2), _sp_28);
          r0 = _f_87;
          r1 = _f_89;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        }
      } else {
        if (_c_0 == 1) {
          term_sink(e, _f_87);
          spare_free(e, cls_fit(2), _sp_28);
          if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
            u64 _t_79 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_79 + 0] = _f_86;
            e.mem[_t_79 + 1] = _d_0;
            e.mem[_t_79 + 2] = 0;
            return term_tsk(FID_Telomare_exec, _t_79);
          }
          r0 = _f_86;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_Telomare_exec);
        } else {
          term_sink(e, _f_86);
          spare_free(e, cls_fit(2), _sp_28);
          if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
            u64 _t_80 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_80 + 0] = _f_87;
            e.mem[_t_80 + 1] = _d_0;
            e.mem[_t_80 + 2] = 0;
            return term_tsk(FID_Telomare_exec, _t_80);
          }
          r0 = _f_87;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_Telomare_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_Telomare_Opt) {
      Term _fb_17[1];
      u64 _sp_30 = ctr_take(e, _f_0, 1, _fb_17);
      Term _f_90 = _fb_17[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_31 = term_peek(e.mem, _m_0);
        Term _f_91 = e.mem[_sp_31 + 0];
        if (_c_0 == 1) {
          spare_free(e, cls_fit(1), _sp_30);
          r0 = _f_90;
          r1 = _f_91;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        } else {
          term_sink(e, _f_90);
          spare_free(e, cls_fit(1), _sp_30);
          r0 = _d_0;
          WL_RETN(1);
        }
      } else {
        if (_c_0 == 1) {
          spare_free(e, cls_fit(1), _sp_30);
          if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
            u64 _t_81 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_81 + 0] = _f_90;
            e.mem[_t_81 + 1] = _d_0;
            e.mem[_t_81 + 2] = 0;
            return term_tsk(FID_Telomare_exec, _t_81);
          }
          r0 = _f_90;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_Telomare_exec);
        } else {
          term_sink(e, _f_90);
          spare_free(e, cls_fit(1), _sp_30);
          r0 = _d_0;
          WL_RETN(1);
        }
      }
    } else if (term_aux(_f_0) == CID_Telomare_Opn) {
      Term _fb_18[1];
      u64 _sp_32 = ctr_take(e, _f_0, 1, _fb_18);
      Term _f_92 = _fb_18[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_33 = term_peek(e.mem, _m_0);
        Term _f_93 = e.mem[_sp_33 + 0];
        if (_c_0 == 1) {
          term_sink(e, _f_92);
          spare_free(e, cls_fit(1), _sp_32);
          r0 = _d_0;
          WL_RETN(1);
        } else {
          spare_free(e, cls_fit(1), _sp_32);
          r0 = _f_92;
          r1 = _f_93;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Telomare_pexec);
        }
      } else {
        if (_c_0 == 1) {
          term_sink(e, _f_92);
          spare_free(e, cls_fit(1), _sp_32);
          r0 = _d_0;
          WL_RETN(1);
        } else {
          spare_free(e, cls_fit(1), _sp_32);
          if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
            u64 _t_82 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_82 + 0] = _f_92;
            e.mem[_t_82 + 1] = _d_0;
            e.mem[_t_82 + 2] = 0;
            return term_tsk(FID_Telomare_exec, _t_82);
          }
          r0 = _f_92;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_Telomare_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_Telomare_Rep) {
      Term _fb_19[1];
      u64 _sp_34 = ctr_take(e, _f_0, 1, _fb_19);
      Term _f_94 = _fb_19[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        u64 _sp_35 = term_peek(e.mem, _m_0);
        Term _f_95 = e.mem[_sp_35 + 0];
        _f_94 = term_keep(e, _f_94, 1);
        spare_free(e, cls_fit(1), _sp_34);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_94;
          STK(1) = _f_95;
          STK(2) = FID_Telomare_pexec_k215;
          WL_PUSHN(3);
        } else {
          u64 _t_83 = task_node(e, FID_Telomare_pexec_k215, WL_CONT, WL_IDX, 1);
          e.mem[_t_83 + 0] = _f_94;
          e.mem[_t_83 + 1] = _f_95;
          WL_CONT = term_tsk(FID_Telomare_pexec_k215, _t_83);
          WL_IDX = 2;
        }
        r0 = _f_94;
        r1 = _f_95;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Telomare_pexec);
      } else {
        _f_94 = term_keep(e, _f_94, 1);
        spare_free(e, cls_fit(1), _sp_34);
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_94;
          STK(1) = FID_Telomare_pexec_k216;
          WL_PUSHN(2);
        } else {
          u64 _t_85 = task_node(e, FID_Telomare_pexec_k216, WL_CONT, WL_IDX, 1);
          e.mem[_t_85 + 0] = _f_94;
          WL_CONT = term_tsk(FID_Telomare_pexec_k216, _t_85);
          WL_IDX = 1;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
          u64 _t_86 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_86 + 0] = _f_94;
          e.mem[_t_86 + 1] = _d_0;
          e.mem[_t_86 + 2] = 0;
          return term_tsk(FID_Telomare_exec, _t_86);
        }
        r0 = _f_94;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_TwW) {
      Term _fb_20[2];
      u64 _sp_36 = ctr_take(e, _f_0, 2, _fb_20);
      Term _f_99 = _fb_20[0];
      Term _f_100 = _fb_20[1];
      _f_100 = term_keep(e, _f_100, 1);
      spare_free(e, cls_fit(2), _sp_36);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_99;
        STK(1) = _f_100;
        STK(2) = FID_Telomare_pexec_k217;
        WL_PUSHN(3);
      } else {
        u64 _t_88 = task_node(e, FID_Telomare_pexec_k217, WL_CONT, WL_IDX, 1);
        e.mem[_t_88 + 0] = _f_99;
        e.mem[_t_88 + 1] = _f_100;
        WL_CONT = term_tsk(FID_Telomare_pexec_k217, _t_88);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
        u64 _t_89 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
        e.mem[_t_89 + 0] = _f_100;
        e.mem[_t_89 + 1] = _d_0;
        e.mem[_t_89 + 2] = 1;
        return term_tsk(FID_Telomare_exec, _t_89);
      }
      r0 = _f_100;
      r1 = _d_0;
      r2 = 1;
      WL_JMP(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_TwU) {
      Term _fb_21[2];
      u64 _sp_37 = ctr_take(e, _f_0, 2, _fb_21);
      Term _f_103 = _fb_21[0];
      Term _f_104 = _fb_21[1];
      _f_104 = term_keep(e, _f_104, 1);
      spare_free(e, cls_fit(2), _sp_37);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_103;
        STK(1) = _f_104;
        STK(2) = FID_Telomare_pexec_k218;
        WL_PUSHN(3);
      } else {
        u64 _t_91 = task_node(e, FID_Telomare_pexec_k218, WL_CONT, WL_IDX, 1);
        e.mem[_t_91 + 0] = _f_103;
        e.mem[_t_91 + 1] = _f_104;
        WL_CONT = term_tsk(FID_Telomare_pexec_k218, _t_91);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
        u64 _t_92 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
        e.mem[_t_92 + 0] = _f_104;
        e.mem[_t_92 + 1] = _d_0;
        e.mem[_t_92 + 2] = 0;
        return term_tsk(FID_Telomare_exec, _t_92);
      }
      r0 = _f_104;
      r1 = _d_0;
      r2 = 0;
      WL_JMP(FID_Telomare_exec);
    } else if (term_aux(_f_0) == CID_Telomare_TwGW) {
      Term _fb_22[2];
      u64 _sp_38 = ctr_take(e, _f_0, 2, _fb_22);
      Term _f_107 = _fb_22[0];
      Term _f_108 = _fb_22[1];
      _f_108 = term_keep(e, _f_108, 1);
      spare_free(e, cls_fit(2), _sp_38);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_107;
        STK(1) = _f_108;
        STK(2) = FID_Telomare_pexec_k219;
        WL_PUSHN(3);
      } else {
        u64 _t_94 = task_node(e, FID_Telomare_pexec_k219, WL_CONT, WL_IDX, 1);
        e.mem[_t_94 + 0] = _f_107;
        e.mem[_t_94 + 1] = _f_108;
        WL_CONT = term_tsk(FID_Telomare_pexec_k219, _t_94);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
        u64 _t_95 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
        e.mem[_t_95 + 0] = _f_108;
        e.mem[_t_95 + 1] = _d_0;
        e.mem[_t_95 + 2] = 1;
        return term_tsk(FID_Telomare_exec, _t_95);
      }
      r0 = _f_108;
      r1 = _d_0;
      r2 = 1;
      WL_JMP(FID_Telomare_exec);
    } else {
      Term _fb_23[2];
      u64 _sp_39 = ctr_take(e, _f_0, 2, _fb_23);
      Term _f_112 = _fb_23[0];
      Term _f_113 = _fb_23[1];
      _f_113 = term_keep(e, _f_113, 1);
      spare_free(e, cls_fit(2), _sp_39);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_112;
        STK(1) = _f_113;
        STK(2) = FID_Telomare_pexec_k221;
        WL_PUSHN(3);
      } else {
        u64 _t_99 = task_node(e, FID_Telomare_pexec_k221, WL_CONT, WL_IDX, 1);
        e.mem[_t_99 + 0] = _f_112;
        e.mem[_t_99 + 1] = _f_113;
        WL_CONT = term_tsk(FID_Telomare_pexec_k221, _t_99);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
        u64 _t_100 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
        e.mem[_t_100 + 0] = _f_113;
        e.mem[_t_100 + 1] = _d_0;
        e.mem[_t_100 + 2] = 0;
        return term_tsk(FID_Telomare_exec, _t_100);
      }
      r0 = _f_113;
      r1 = _d_0;
      r2 = 0;
      WL_JMP(FID_Telomare_exec);
    }
    WL_SPUN
  }}

  WL_CASE(FID_Telomare_pexec_k172)
    WL_POPN(2);
    Term _f_9 = STK(0);
    Term _f_10 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_2 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_9;
      e.mem[_t_2 + 1] = _f_10;
      e.mem[_t_2 + 2] = _h_0;
      e.mem[_t_2 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_2);
    }
    r0 = _f_9;
    r1 = _f_10;
    r2 = _h_0;
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k173)
    WL_POPN(1);
    Term _f_11 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_5 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_11;
      e.mem[_t_5 + 1] = _h_1;
      e.mem[_t_5 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_5);
    }
    r0 = _f_11;
    r1 = _h_1;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k174)
    WL_POPN(3);
    Term _f_16 = STK(0);
    Term _f_17 = STK(1);
    Term _d_1 = STK(2);
    Term _h_2 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_2;
      STK(1) = FID_Telomare_pexec_k175;
      WL_PUSHN(2);
    } else {
      u64 _t_7 = task_node(e, FID_Telomare_pexec_k175, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _h_2;
      WL_CONT = term_tsk(FID_Telomare_pexec_k175, _t_7);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_8 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_16;
      e.mem[_t_8 + 1] = _f_17;
      e.mem[_t_8 + 2] = _d_1;
      e.mem[_t_8 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_8);
    }
    r0 = _f_16;
    r1 = _f_17;
    r2 = _d_1;
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k175)
    WL_POPN(1);
    Term _h_4 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_4);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_3);
    r0 = term_ctr(CID____Spec_Pair, _nd_0);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k176)
    Term _f_20 = STK(-3);
    Term _f_21 = STK(-2);
    Term _d_2 = STK(-1);
    Term _u_0 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_0;
    STK(1) = FID_Telomare_pexec_k177;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_12 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _f_20;
      e.mem[_t_12 + 1] = _f_21;
      e.mem[_t_12 + 2] = _d_2;
      e.mem[_t_12 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_12);
    }
    r0 = _f_20;
    r1 = _f_21;
    r2 = _d_2;
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k177)
    WL_POPN(4);
    Term _u_1 = STK(3);
    Term _v_2 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec_j176)) {
      u64 _t_13 = task_node(e, FID_Telomare_pexec_j176, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = _u_1;
      e.mem[_t_13 + 1] = _v_2;
      return term_tsk(FID_Telomare_pexec_j176, _t_13);
    }
    r0 = _u_1;
    r1 = _v_2;
    WL_JMP(FID_Telomare_pexec_j176);
  }}

  WL_CASE(FID_Telomare_pexec_j176)
    Term _u_2 = r0;
    Term _v_3 = r1;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, _u_2);
    e.mem[_nd_1 + 1] = rfc_seal(e, _v_3);
    r0 = term_ctr(CID____Spec_Pair, _nd_1);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k179)
    WL_POPN(2);
    Term _f_22 = STK(0);
    Term _d_3 = STK(1);
    Term _h_5 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_5;
      STK(1) = FID_Telomare_pexec_k180;
      WL_PUSHN(2);
    } else {
      u64 _t_16 = task_node(e, FID_Telomare_pexec_k180, WL_CONT, WL_IDX, 1);
      e.mem[_t_16 + 0] = _h_5;
      WL_CONT = term_tsk(FID_Telomare_pexec_k180, _t_16);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_17 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_17 + 0] = _f_22;
      e.mem[_t_17 + 1] = _d_3;
      e.mem[_t_17 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_17);
    }
    r0 = _f_22;
    r1 = _d_3;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k180)
    WL_POPN(1);
    Term _h_7 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _h_7);
    e.mem[_nd_2 + 1] = rfc_seal(e, _h_6);
    r0 = term_ctr(CID____Spec_Pair, _nd_2);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k181)
    WL_POPN(2);
    Term _f_27 = STK(0);
    Term _f_28 = STK(1);
    Term _h_8 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_8;
      STK(1) = FID_Telomare_pexec_k182;
      WL_PUSHN(2);
    } else {
      u64 _t_19 = task_node(e, FID_Telomare_pexec_k182, WL_CONT, WL_IDX, 1);
      e.mem[_t_19 + 0] = _h_8;
      WL_CONT = term_tsk(FID_Telomare_pexec_k182, _t_19);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_20 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = _f_27;
      e.mem[_t_20 + 1] = _f_28;
      e.mem[_t_20 + 2] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_20 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_20);
    }
    r0 = _f_27;
    r1 = _f_28;
    r2 = term_pak(CID____Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k182)
    WL_POPN(1);
    Term _h_10 = STK(0);
    Term _h_9 = r0;
    WL_OPEN
    u64 _nd_3 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_3 + 0] = rfc_seal(e, _h_10);
    e.mem[_nd_3 + 1] = rfc_seal(e, _h_9);
    r0 = term_ctr(CID____Spec_Pair, _nd_3);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k183)
    WL_POPN(3);
    Term _f_31 = STK(0);
    Term _f_32 = STK(1);
    Term _f_33 = STK(2);
    Term _h_11 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_11;
      STK(1) = FID_Telomare_pexec_k184;
      WL_PUSHN(2);
    } else {
      u64 _t_22 = task_node(e, FID_Telomare_pexec_k184, WL_CONT, WL_IDX, 1);
      e.mem[_t_22 + 0] = _h_11;
      WL_CONT = term_tsk(FID_Telomare_pexec_k184, _t_22);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_23 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_23 + 0] = _f_31;
      e.mem[_t_23 + 1] = _f_32;
      e.mem[_t_23 + 2] = _f_33;
      e.mem[_t_23 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_23);
    }
    r0 = _f_31;
    r1 = _f_32;
    r2 = _f_33;
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k184)
    WL_POPN(1);
    Term _h_13 = STK(0);
    Term _h_12 = r0;
    WL_OPEN
    u64 _nd_4 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_4 + 0] = rfc_seal(e, _h_13);
    e.mem[_nd_4 + 1] = rfc_seal(e, _h_12);
    r0 = term_ctr(CID____Spec_Pair, _nd_4);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k185)
    Term _f_36 = STK(-2);
    Term _f_37 = STK(-1);
    Term _u_3 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_3;
    STK(1) = FID_Telomare_pexec_k186;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_27 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_27 + 0] = _f_36;
      e.mem[_t_27 + 1] = _f_37;
      e.mem[_t_27 + 2] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_27 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_27);
    }
    r0 = _f_36;
    r1 = _f_37;
    r2 = term_pak(CID____Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k186)
    WL_POPN(3);
    Term _u_4 = STK(2);
    Term _v_4 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec_j185)) {
      u64 _t_28 = task_node(e, FID_Telomare_pexec_j185, WL_CONT, WL_IDX, 0);
      e.mem[_t_28 + 0] = _u_4;
      e.mem[_t_28 + 1] = _v_4;
      return term_tsk(FID_Telomare_pexec_j185, _t_28);
    }
    r0 = _u_4;
    r1 = _v_4;
    WL_JMP(FID_Telomare_pexec_j185);
  }}

  WL_CASE(FID_Telomare_pexec_j185)
    Term _u_5 = r0;
    Term _v_5 = r1;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_5 + 0] = rfc_seal(e, _u_5);
    e.mem[_nd_5 + 1] = rfc_seal(e, _v_5);
    r0 = term_ctr(CID____Spec_Pair, _nd_5);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k188)
    Term _f_40 = STK(-3);
    Term _f_41 = STK(-2);
    Term _f_42 = STK(-1);
    Term _u_6 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_6;
    STK(1) = FID_Telomare_pexec_k189;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_32 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_32 + 0] = _f_40;
      e.mem[_t_32 + 1] = _f_41;
      e.mem[_t_32 + 2] = _f_42;
      e.mem[_t_32 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_32);
    }
    r0 = _f_40;
    r1 = _f_41;
    r2 = _f_42;
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k189)
    WL_POPN(4);
    Term _u_7 = STK(3);
    Term _v_6 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec_j188)) {
      u64 _t_33 = task_node(e, FID_Telomare_pexec_j188, WL_CONT, WL_IDX, 0);
      e.mem[_t_33 + 0] = _u_7;
      e.mem[_t_33 + 1] = _v_6;
      return term_tsk(FID_Telomare_pexec_j188, _t_33);
    }
    r0 = _u_7;
    r1 = _v_6;
    WL_JMP(FID_Telomare_pexec_j188);
  }}

  WL_CASE(FID_Telomare_pexec_j188)
    Term _u_8 = r0;
    Term _v_7 = r1;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_6 + 0] = rfc_seal(e, _u_8);
    e.mem[_nd_6 + 1] = rfc_seal(e, _v_7);
    r0 = term_ctr(CID____Spec_Pair, _nd_6);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k191)
    WL_POPN(1);
    Term _f_43 = STK(0);
    Term _h_14 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_14;
      STK(1) = FID_Telomare_pexec_k192;
      WL_PUSHN(2);
    } else {
      u64 _t_36 = task_node(e, FID_Telomare_pexec_k192, WL_CONT, WL_IDX, 1);
      e.mem[_t_36 + 0] = _h_14;
      WL_CONT = term_tsk(FID_Telomare_pexec_k192, _t_36);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_37 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_37 + 0] = _f_43;
      e.mem[_t_37 + 1] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_37 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_37);
    }
    r0 = _f_43;
    r1 = term_pak(CID____Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k192)
    WL_POPN(1);
    Term _h_16 = STK(0);
    Term _h_15 = r0;
    WL_OPEN
    u64 _nd_7 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_7 + 0] = rfc_seal(e, _h_16);
    e.mem[_nd_7 + 1] = rfc_seal(e, _h_15);
    r0 = term_ctr(CID____Spec_Pair, _nd_7);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k193)
    WL_POPN(2);
    Term _f_46 = STK(0);
    Term _f_47 = STK(1);
    Term _h_17 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_17;
      STK(1) = FID_Telomare_pexec_k194;
      WL_PUSHN(2);
    } else {
      u64 _t_40 = task_node(e, FID_Telomare_pexec_k194, WL_CONT, WL_IDX, 1);
      e.mem[_t_40 + 0] = _h_17;
      WL_CONT = term_tsk(FID_Telomare_pexec_k194, _t_40);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_41 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_41 + 0] = _f_46;
      e.mem[_t_41 + 1] = _f_47;
      e.mem[_t_41 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_41);
    }
    r0 = _f_46;
    r1 = _f_47;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k194)
    WL_POPN(1);
    Term _h_19 = STK(0);
    Term _h_18 = r0;
    WL_OPEN
    u64 _nd_8 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_8 + 0] = rfc_seal(e, _h_19);
    e.mem[_nd_8 + 1] = rfc_seal(e, _h_18);
    r0 = term_ctr(CID____Spec_Pair, _nd_8);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k195)
    WL_POPN(2);
    Term _f_52 = STK(0);
    Term _f_53 = STK(1);
    Term _h_20 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_20;
      STK(1) = FID_Telomare_pexec_k196;
      WL_PUSHN(2);
    } else {
      u64 _t_43 = task_node(e, FID_Telomare_pexec_k196, WL_CONT, WL_IDX, 1);
      e.mem[_t_43 + 0] = _h_20;
      WL_CONT = term_tsk(FID_Telomare_pexec_k196, _t_43);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_44 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_44 + 0] = _f_52;
      e.mem[_t_44 + 1] = _f_53;
      e.mem[_t_44 + 2] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_44 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_44);
    }
    r0 = _f_52;
    r1 = _f_53;
    r2 = term_pak(CID____Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k196)
    WL_POPN(1);
    Term _h_22 = STK(0);
    Term _h_21 = r0;
    WL_OPEN
    u64 _nd_9 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_9 + 0] = rfc_seal(e, _h_22);
    e.mem[_nd_9 + 1] = rfc_seal(e, _h_21);
    r0 = term_ctr(CID____Spec_Pair, _nd_9);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k197)
    WL_POPN(3);
    Term _f_56 = STK(0);
    Term _f_57 = STK(1);
    Term _f_58 = STK(2);
    Term _h_23 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_23;
      STK(1) = FID_Telomare_pexec_k198;
      WL_PUSHN(2);
    } else {
      u64 _t_46 = task_node(e, FID_Telomare_pexec_k198, WL_CONT, WL_IDX, 1);
      e.mem[_t_46 + 0] = _h_23;
      WL_CONT = term_tsk(FID_Telomare_pexec_k198, _t_46);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_47 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_47 + 0] = _f_56;
      e.mem[_t_47 + 1] = _f_57;
      e.mem[_t_47 + 2] = _f_58;
      e.mem[_t_47 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_47);
    }
    r0 = _f_56;
    r1 = _f_57;
    r2 = _f_58;
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k198)
    WL_POPN(1);
    Term _h_25 = STK(0);
    Term _h_24 = r0;
    WL_OPEN
    u64 _nd_10 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_10 + 0] = rfc_seal(e, _h_25);
    e.mem[_nd_10 + 1] = rfc_seal(e, _h_24);
    r0 = term_ctr(CID____Spec_Pair, _nd_10);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k199)
    Term _f_61 = STK(-2);
    Term _f_62 = STK(-1);
    Term _u_9 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_9;
    STK(1) = FID_Telomare_pexec_k200;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_51 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_51 + 0] = _f_61;
      e.mem[_t_51 + 1] = _f_62;
      e.mem[_t_51 + 2] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_51 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_51);
    }
    r0 = _f_61;
    r1 = _f_62;
    r2 = term_pak(CID____Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k200)
    WL_POPN(3);
    Term _u_10 = STK(2);
    Term _v_8 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec_j199)) {
      u64 _t_52 = task_node(e, FID_Telomare_pexec_j199, WL_CONT, WL_IDX, 0);
      e.mem[_t_52 + 0] = _u_10;
      e.mem[_t_52 + 1] = _v_8;
      return term_tsk(FID_Telomare_pexec_j199, _t_52);
    }
    r0 = _u_10;
    r1 = _v_8;
    WL_JMP(FID_Telomare_pexec_j199);
  }}

  WL_CASE(FID_Telomare_pexec_j199)
    Term _u_11 = r0;
    Term _v_9 = r1;
    WL_OPEN
    u64 _nd_11 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_11 + 0] = rfc_seal(e, _u_11);
    e.mem[_nd_11 + 1] = rfc_seal(e, _v_9);
    r0 = term_ctr(CID____Spec_Pair, _nd_11);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k202)
    Term _f_65 = STK(-3);
    Term _f_66 = STK(-2);
    Term _f_67 = STK(-1);
    Term _u_12 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_12;
    STK(1) = FID_Telomare_pexec_k203;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_56 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_56 + 0] = _f_65;
      e.mem[_t_56 + 1] = _f_66;
      e.mem[_t_56 + 2] = _f_67;
      e.mem[_t_56 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_56);
    }
    r0 = _f_65;
    r1 = _f_66;
    r2 = _f_67;
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k203)
    WL_POPN(4);
    Term _u_13 = STK(3);
    Term _v_10 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec_j202)) {
      u64 _t_57 = task_node(e, FID_Telomare_pexec_j202, WL_CONT, WL_IDX, 0);
      e.mem[_t_57 + 0] = _u_13;
      e.mem[_t_57 + 1] = _v_10;
      return term_tsk(FID_Telomare_pexec_j202, _t_57);
    }
    r0 = _u_13;
    r1 = _v_10;
    WL_JMP(FID_Telomare_pexec_j202);
  }}

  WL_CASE(FID_Telomare_pexec_j202)
    Term _u_14 = r0;
    Term _v_11 = r1;
    WL_OPEN
    u64 _nd_12 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_12 + 0] = rfc_seal(e, _u_14);
    e.mem[_nd_12 + 1] = rfc_seal(e, _v_11);
    r0 = term_ctr(CID____Spec_Pair, _nd_12);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k205)
    WL_POPN(1);
    Term _f_68 = STK(0);
    Term _h_26 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_26;
      STK(1) = FID_Telomare_pexec_k206;
      WL_PUSHN(2);
    } else {
      u64 _t_60 = task_node(e, FID_Telomare_pexec_k206, WL_CONT, WL_IDX, 1);
      e.mem[_t_60 + 0] = _h_26;
      WL_CONT = term_tsk(FID_Telomare_pexec_k206, _t_60);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_61 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_61 + 0] = _f_68;
      e.mem[_t_61 + 1] = term_pak(CID____Spec_Atom, 0);
      e.mem[_t_61 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_61);
    }
    r0 = _f_68;
    r1 = term_pak(CID____Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k206)
    WL_POPN(1);
    Term _h_28 = STK(0);
    Term _h_27 = r0;
    WL_OPEN
    u64 _nd_13 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_13 + 0] = rfc_seal(e, _h_28);
    e.mem[_nd_13 + 1] = rfc_seal(e, _h_27);
    r0 = term_ctr(CID____Spec_Pair, _nd_13);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k207)
    WL_POPN(2);
    Term _f_71 = STK(0);
    Term _f_72 = STK(1);
    Term _h_29 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_29;
      STK(1) = FID_Telomare_pexec_k208;
      WL_PUSHN(2);
    } else {
      u64 _t_64 = task_node(e, FID_Telomare_pexec_k208, WL_CONT, WL_IDX, 1);
      e.mem[_t_64 + 0] = _h_29;
      WL_CONT = term_tsk(FID_Telomare_pexec_k208, _t_64);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_65 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_65 + 0] = _f_71;
      e.mem[_t_65 + 1] = _f_72;
      e.mem[_t_65 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_65);
    }
    r0 = _f_71;
    r1 = _f_72;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k208)
    WL_POPN(1);
    Term _h_31 = STK(0);
    Term _h_30 = r0;
    WL_OPEN
    u64 _nd_14 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_14 + 0] = rfc_seal(e, _h_31);
    e.mem[_nd_14 + 1] = rfc_seal(e, _h_30);
    r0 = term_ctr(CID____Spec_Pair, _nd_14);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k209)
    Term _h_32 = r0;
    WL_OPEN
    u64 _nd_15 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_15 + 0] = rfc_seal(e, _h_32);
    e.mem[_nd_15 + 1] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    r0 = term_ctr(CID____Spec_Pair, _nd_15);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k210)
    Term _h_33 = r0;
    WL_OPEN
    u64 _nd_16 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_16 + 0] = rfc_seal(e, _h_33);
    e.mem[_nd_16 + 1] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    r0 = term_ctr(CID____Spec_Pair, _nd_16);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k211)
    Term _h_34 = r0;
    WL_OPEN
    u64 _nd_17 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_17 + 0] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    e.mem[_nd_17 + 1] = rfc_seal(e, _h_34);
    r0 = term_ctr(CID____Spec_Pair, _nd_17);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k212)
    Term _h_35 = r0;
    WL_OPEN
    u64 _nd_18 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_18 + 0] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    e.mem[_nd_18 + 1] = rfc_seal(e, _h_35);
    r0 = term_ctr(CID____Spec_Pair, _nd_18);
    WL_RETN(1);
  }}

  WL_CASE(FID_Telomare_pexec_k213)
    WL_POPN(3);
    Term _f_83 = STK(0);
    Term _f_84 = STK(1);
    Term _d_4 = STK(2);
    Term _h_36 = r0;
    WL_OPEN
    u32 _v_14 = 0;
    Term _o_5[1];
    if (spin_27(e, _o_5, _h_36) == 0) {
      return 0;
    }
    _v_14 = (u32)_o_5[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_75 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_75 + 0] = _f_83;
      e.mem[_t_75 + 1] = _f_84;
      e.mem[_t_75 + 2] = _d_4;
      e.mem[_t_75 + 3] = _v_14;
      return term_tsk(FID_Telomare_pexec, _t_75);
    }
    r0 = _f_83;
    r1 = _f_84;
    r2 = _d_4;
    r3 = _v_14;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k214)
    WL_POPN(2);
    Term _f_85 = STK(0);
    Term _d_5 = STK(1);
    Term _h_37 = r0;
    WL_OPEN
    u32 _v_15 = 0;
    Term _o_6[1];
    if (spin_27(e, _o_6, _h_37) == 0) {
      return 0;
    }
    _v_15 = (u32)_o_6[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_78 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_78 + 0] = _f_85;
      e.mem[_t_78 + 1] = _d_5;
      e.mem[_t_78 + 2] = _v_15;
      return term_tsk(FID_Telomare_exec, _t_78);
    }
    r0 = _f_85;
    r1 = _d_5;
    r2 = _v_15;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k215)
    WL_POPN(2);
    Term _f_96 = STK(0);
    Term _f_97 = STK(1);
    Term _h_38 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
      u64 _t_84 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_84 + 0] = _f_96;
      e.mem[_t_84 + 1] = _f_97;
      e.mem[_t_84 + 2] = _h_38;
      e.mem[_t_84 + 3] = 0;
      return term_tsk(FID_Telomare_pexec, _t_84);
    }
    r0 = _f_96;
    r1 = _f_97;
    r2 = _h_38;
    r3 = 0;
    WL_JMP(FID_Telomare_pexec);
  }}

  WL_CASE(FID_Telomare_pexec_k216)
    WL_POPN(1);
    Term _f_98 = STK(0);
    Term _h_39 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_87 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_87 + 0] = _f_98;
      e.mem[_t_87 + 1] = _h_39;
      e.mem[_t_87 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_87);
    }
    r0 = _f_98;
    r1 = _h_39;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k217)
    WL_POPN(2);
    Term _f_101 = STK(0);
    Term _f_102 = STK(1);
    Term _d1_0 = r0;
    WL_OPEN
    u32 _v_16 = 0;
    Term _o_7[1];
    if (spin_15(e, _o_7, _f_101, _d1_0) == 0) {
      return 0;
    }
    _v_16 = (u32)_o_7[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_90 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_90 + 0] = _f_102;
      e.mem[_t_90 + 1] = _d1_0;
      e.mem[_t_90 + 2] = _v_16;
      return term_tsk(FID_Telomare_exec, _t_90);
    }
    r0 = _f_102;
    r1 = _d1_0;
    r2 = _v_16;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k218)
    WL_POPN(2);
    Term _f_105 = STK(0);
    Term _f_106 = STK(1);
    Term _d1_1 = r0;
    WL_OPEN
    u32 _v_17 = 0;
    Term _o_8[1];
    if (spin_15(e, _o_8, _f_105, _d1_1) == 0) {
      return 0;
    }
    _v_17 = (u32)_o_8[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_93 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_93 + 0] = _f_106;
      e.mem[_t_93 + 1] = _d1_1;
      e.mem[_t_93 + 2] = _v_17;
      return term_tsk(FID_Telomare_exec, _t_93);
    }
    r0 = _f_106;
    r1 = _d1_1;
    r2 = _v_17;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k219)
    WL_POPN(2);
    Term _f_109 = STK(0);
    Term _f_110 = STK(1);
    Term _d1_2 = r0;
    WL_OPEN
    _d1_2 = term_keep(e, _d1_2, 1);
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_110;
      STK(1) = _d1_2;
      STK(2) = FID_Telomare_pexec_k220;
      WL_PUSHN(3);
    } else {
      u64 _t_96 = task_node(e, FID_Telomare_pexec_k220, WL_CONT, WL_IDX, 1);
      e.mem[_t_96 + 0] = _f_110;
      e.mem[_t_96 + 1] = _d1_2;
      WL_CONT = term_tsk(FID_Telomare_pexec_k220, _t_96);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_97 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_97 + 0] = _f_109;
      e.mem[_t_97 + 1] = _d1_2;
      e.mem[_t_97 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_97);
    }
    r0 = _f_109;
    r1 = _d1_2;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k220)
    WL_POPN(2);
    Term _f_111 = STK(0);
    Term _d1_3 = STK(1);
    Term _h_40 = r0;
    WL_OPEN
    u32 _v_18 = 0;
    Term _o_9[1];
    if (spin_27(e, _o_9, _h_40) == 0) {
      return 0;
    }
    _v_18 = (u32)_o_9[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_98 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_98 + 0] = _f_111;
      e.mem[_t_98 + 1] = _d1_3;
      e.mem[_t_98 + 2] = _v_18;
      return term_tsk(FID_Telomare_exec, _t_98);
    }
    r0 = _f_111;
    r1 = _d1_3;
    r2 = _v_18;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k221)
    WL_POPN(2);
    Term _f_114 = STK(0);
    Term _f_115 = STK(1);
    Term _d1_4 = r0;
    WL_OPEN
    _d1_4 = term_keep(e, _d1_4, 1);
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_115;
      STK(1) = _d1_4;
      STK(2) = FID_Telomare_pexec_k222;
      WL_PUSHN(3);
    } else {
      u64 _t_101 = task_node(e, FID_Telomare_pexec_k222, WL_CONT, WL_IDX, 1);
      e.mem[_t_101 + 0] = _f_115;
      e.mem[_t_101 + 1] = _d1_4;
      WL_CONT = term_tsk(FID_Telomare_pexec_k222, _t_101);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_102 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_102 + 0] = _f_114;
      e.mem[_t_102 + 1] = _d1_4;
      e.mem[_t_102 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_102);
    }
    r0 = _f_114;
    r1 = _d1_4;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}

  WL_CASE(FID_Telomare_pexec_k222)
    WL_POPN(2);
    Term _f_116 = STK(0);
    Term _d1_5 = STK(1);
    Term _h_41 = r0;
    WL_OPEN
    u32 _v_19 = 0;
    Term _o_10[1];
    if (spin_27(e, _o_10, _h_41) == 0) {
      return 0;
    }
    _v_19 = (u32)_o_10[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_103 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_103 + 0] = _f_116;
      e.mem[_t_103 + 1] = _d1_5;
      e.mem[_t_103 + 2] = _v_19;
      return term_tsk(FID_Telomare_exec, _t_103);
    }
    r0 = _f_116;
    r1 = _d1_5;
    r2 = _v_19;
    WL_JMP(FID_Telomare_exec);
  }}

#if !DEVICE
  WL_CASE(FID_IO_pure)
    Term _x_0 = r0;
    Term _k_0 = r1;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Clo_apply)) {
      u64 _t_0 = task_node(e, FID_Clo_apply, WL_CONT, WL_IDX, 0);
      e.mem[_t_0 + 0] = _k_0;
      e.mem[_t_0 + 1] = _x_0;
      return term_tsk(FID_Clo_apply, _t_0);
    }
    r0 = _k_0;
    r1 = _x_0;
    WL_JMP(FID_Clo_apply);
  }}
#endif

  WL_CASE(FID_Telomare_weigh)
    Term _c_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_c_0) == CID_Telomare_Zap) {
      Term _o_0[2];
      if (spin_28(e, _o_0) == 0) {
        return 0;
      }
      r0 = (u32)_o_0[0];
      r1 = _o_0[1];
      WL_RETN(2);
    } else if (term_aux(_c_0) == CID_Telomare_Get) {
      u64 _sp_0 = term_peek(e.mem, _c_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _o_1[2];
      if (spin_28(e, _o_1) == 0) {
        return 0;
      }
      r0 = (u32)_o_1[0];
      r1 = _o_1[1];
      WL_RETN(2);
    } else if (term_aux(_c_0) == CID_Telomare_On) {
      u64 _sp_1 = term_peek(e.mem, _c_0);
      Term _f_1 = e.mem[_sp_1 + 0];
      Term _f_2 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_weigh_k227;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_Telomare_weigh_k227, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_weigh_k227, _t_0);
        WL_IDX = 0;
      }
      r0 = _f_2;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_Seq) {
      u64 _sp_2 = term_peek(e.mem, _c_0);
      Term _f_3 = e.mem[_sp_2 + 0];
      Term _f_4 = e.mem[_sp_2 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_4;
        STK(1) = FID_Telomare_weigh_k228;
        WL_PUSHN(2);
      } else {
        u64 _t_1 = task_node(e, FID_Telomare_weigh_k228, WL_CONT, WL_IDX, 1);
        e.mem[_t_1 + 0] = _f_4;
        WL_CONT = term_tsk(FID_Telomare_weigh_k228, _t_1);
        WL_IDX = 1;
      }
      r0 = _f_3;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_Dup) {
      u64 _sp_3 = term_peek(e.mem, _c_0);
      Term _f_6 = e.mem[_sp_3 + 0];
      Term _f_7 = e.mem[_sp_3 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_7;
        STK(1) = FID_Telomare_weigh_k230;
        WL_PUSHN(2);
      } else {
        u64 _t_4 = task_node(e, FID_Telomare_weigh_k230, WL_CONT, WL_IDX, 1);
        e.mem[_t_4 + 0] = _f_7;
        WL_CONT = term_tsk(FID_Telomare_weigh_k230, _t_4);
        WL_IDX = 1;
      }
      r0 = _f_6;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_Par) {
      u64 _sp_4 = term_peek(e.mem, _c_0);
      Term _f_9 = e.mem[_sp_4 + 0];
      Term _f_10 = e.mem[_sp_4 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_10;
        STK(1) = FID_Telomare_weigh_k232;
        WL_PUSHN(2);
      } else {
        u64 _t_7 = task_node(e, FID_Telomare_weigh_k232, WL_CONT, WL_IDX, 1);
        e.mem[_t_7 + 0] = _f_10;
        WL_CONT = term_tsk(FID_Telomare_weigh_k232, _t_7);
        WL_IDX = 1;
      }
      r0 = _f_9;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_Swp) {
      u64 _sp_5 = term_peek(e.mem, _c_0);
      Term _f_12 = e.mem[_sp_5 + 0];
      Term _f_13 = e.mem[_sp_5 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_13;
        STK(1) = FID_Telomare_weigh_k234;
        WL_PUSHN(2);
      } else {
        u64 _t_10 = task_node(e, FID_Telomare_weigh_k234, WL_CONT, WL_IDX, 1);
        e.mem[_t_10 + 0] = _f_13;
        WL_CONT = term_tsk(FID_Telomare_weigh_k234, _t_10);
        WL_IDX = 1;
      }
      r0 = _f_12;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_KR) {
      u64 _sp_6 = term_peek(e.mem, _c_0);
      Term _f_15 = e.mem[_sp_6 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_weigh_k236;
        WL_PUSHN(1);
      } else {
        u64 _t_13 = task_node(e, FID_Telomare_weigh_k236, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_weigh_k236, _t_13);
        WL_IDX = 0;
      }
      r0 = _f_15;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_KL) {
      u64 _sp_7 = term_peek(e.mem, _c_0);
      Term _f_16 = e.mem[_sp_7 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_weigh_k237;
        WL_PUSHN(1);
      } else {
        u64 _t_14 = task_node(e, FID_Telomare_weigh_k237, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_weigh_k237, _t_14);
        WL_IDX = 0;
      }
      r0 = _f_16;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_Sel) {
      u64 _sp_8 = term_peek(e.mem, _c_0);
      Term _f_17 = e.mem[_sp_8 + 0];
      Term _f_18 = e.mem[_sp_8 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_weigh_k238;
        WL_PUSHN(1);
      } else {
        u64 _t_15 = task_node(e, FID_Telomare_weigh_k238, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_weigh_k238, _t_15);
        WL_IDX = 0;
      }
      r0 = _f_18;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_Tst) {
      u64 _sp_9 = term_peek(e.mem, _c_0);
      Term _f_19 = e.mem[_sp_9 + 0];
      Term _f_20 = e.mem[_sp_9 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_20;
        STK(1) = FID_Telomare_weigh_k239;
        WL_PUSHN(2);
      } else {
        u64 _t_16 = task_node(e, FID_Telomare_weigh_k239, WL_CONT, WL_IDX, 1);
        e.mem[_t_16 + 0] = _f_20;
        WL_CONT = term_tsk(FID_Telomare_weigh_k239, _t_16);
        WL_IDX = 1;
      }
      r0 = _f_19;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_Alt) {
      u64 _sp_10 = term_peek(e.mem, _c_0);
      Term _f_22 = e.mem[_sp_10 + 0];
      Term _f_23 = e.mem[_sp_10 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_23;
        STK(1) = FID_Telomare_weigh_k241;
        WL_PUSHN(2);
      } else {
        u64 _t_19 = task_node(e, FID_Telomare_weigh_k241, WL_CONT, WL_IDX, 1);
        e.mem[_t_19 + 0] = _f_23;
        WL_CONT = term_tsk(FID_Telomare_weigh_k241, _t_19);
        WL_IDX = 1;
      }
      r0 = _f_22;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_Opt) {
      u64 _sp_11 = term_peek(e.mem, _c_0);
      Term _f_25 = e.mem[_sp_11 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_weigh_k243;
        WL_PUSHN(1);
      } else {
        u64 _t_22 = task_node(e, FID_Telomare_weigh_k243, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_weigh_k243, _t_22);
        WL_IDX = 0;
      }
      r0 = _f_25;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_Opn) {
      u64 _sp_12 = term_peek(e.mem, _c_0);
      Term _f_26 = e.mem[_sp_12 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_weigh_k244;
        WL_PUSHN(1);
      } else {
        u64 _t_23 = task_node(e, FID_Telomare_weigh_k244, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_weigh_k244, _t_23);
        WL_IDX = 0;
      }
      r0 = _f_26;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_Rep) {
      u64 _sp_13 = term_peek(e.mem, _c_0);
      Term _f_27 = e.mem[_sp_13 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_weigh_k245;
        WL_PUSHN(1);
      } else {
        u64 _t_24 = task_node(e, FID_Telomare_weigh_k245, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_weigh_k245, _t_24);
        WL_IDX = 0;
      }
      r0 = _f_27;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_TwW) {
      u64 _sp_14 = term_peek(e.mem, _c_0);
      Term _f_28 = e.mem[_sp_14 + 0];
      Term _f_29 = e.mem[_sp_14 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_weigh_k246;
        WL_PUSHN(1);
      } else {
        u64 _t_25 = task_node(e, FID_Telomare_weigh_k246, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_weigh_k246, _t_25);
        WL_IDX = 0;
      }
      r0 = _f_29;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_TwU) {
      u64 _sp_15 = term_peek(e.mem, _c_0);
      Term _f_30 = e.mem[_sp_15 + 0];
      Term _f_31 = e.mem[_sp_15 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_weigh_k247;
        WL_PUSHN(1);
      } else {
        u64 _t_26 = task_node(e, FID_Telomare_weigh_k247, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_weigh_k247, _t_26);
        WL_IDX = 0;
      }
      r0 = _f_31;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else if (term_aux(_c_0) == CID_Telomare_TwGW) {
      u64 _sp_16 = term_peek(e.mem, _c_0);
      Term _f_32 = e.mem[_sp_16 + 0];
      Term _f_33 = e.mem[_sp_16 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_33;
        STK(1) = FID_Telomare_weigh_k248;
        WL_PUSHN(2);
      } else {
        u64 _t_27 = task_node(e, FID_Telomare_weigh_k248, WL_CONT, WL_IDX, 1);
        e.mem[_t_27 + 0] = _f_33;
        WL_CONT = term_tsk(FID_Telomare_weigh_k248, _t_27);
        WL_IDX = 1;
      }
      r0 = _f_32;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    } else {
      u64 _sp_17 = term_peek(e.mem, _c_0);
      Term _f_35 = e.mem[_sp_17 + 0];
      Term _f_36 = e.mem[_sp_17 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_36;
        STK(1) = FID_Telomare_weigh_k250;
        WL_PUSHN(2);
      } else {
        u64 _t_30 = task_node(e, FID_Telomare_weigh_k250, WL_CONT, WL_IDX, 1);
        e.mem[_t_30 + 0] = _f_36;
        WL_CONT = term_tsk(FID_Telomare_weigh_k250, _t_30);
        WL_IDX = 1;
      }
      r0 = _f_35;
      _c_0 = r0;
      WL_AGAIN(FID_Telomare_weigh);
    }
    WL_SPUN
  }}

  WL_CASE(FID_Telomare_weigh_k227)
    u32 _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    Term _o_4[2];
    if (spin_29(e, _o_4, _h_0, _h_1) == 0) {
      return 0;
    }
    r0 = (u32)_o_4[0];
    r1 = _o_4[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k228)
    WL_POPN(1);
    Term _f_5 = STK(0);
    u32 _h_2 = r0;
    Term _h_3 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_2;
      STK(1) = _h_3;
      STK(2) = FID_Telomare_weigh_k229;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_Telomare_weigh_k229, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _h_2;
      e.mem[_t_2 + 1] = _h_3;
      WL_CONT = term_tsk(FID_Telomare_weigh_k229, _t_2);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_weigh)) {
      u64 _t_3 = task_node(e, FID_Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _f_5;
      return term_tsk(FID_Telomare_weigh, _t_3);
    }
    r0 = _f_5;
    WL_JMP(FID_Telomare_weigh);
  }}

  WL_CASE(FID_Telomare_weigh_k229)
    WL_POPN(2);
    u32 _h_6 = STK(0);
    Term _h_7 = STK(1);
    u32 _h_4 = r0;
    Term _h_5 = r1;
    WL_OPEN
    Term _o_7[2];
    if (spin_30(e, _o_7, _h_6, _h_7, _h_4, _h_5) == 0) {
      return 0;
    }
    r0 = (u32)_o_7[0];
    r1 = _o_7[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k230)
    WL_POPN(1);
    Term _f_8 = STK(0);
    u32 _h_8 = r0;
    Term _h_9 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_8;
      STK(1) = _h_9;
      STK(2) = FID_Telomare_weigh_k231;
      WL_PUSHN(3);
    } else {
      u64 _t_5 = task_node(e, FID_Telomare_weigh_k231, WL_CONT, WL_IDX, 1);
      e.mem[_t_5 + 0] = _h_8;
      e.mem[_t_5 + 1] = _h_9;
      WL_CONT = term_tsk(FID_Telomare_weigh_k231, _t_5);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_weigh)) {
      u64 _t_6 = task_node(e, FID_Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_6 + 0] = _f_8;
      return term_tsk(FID_Telomare_weigh, _t_6);
    }
    r0 = _f_8;
    WL_JMP(FID_Telomare_weigh);
  }}

  WL_CASE(FID_Telomare_weigh_k231)
    WL_POPN(2);
    u32 _h_12 = STK(0);
    Term _h_13 = STK(1);
    u32 _h_10 = r0;
    Term _h_11 = r1;
    WL_OPEN
    Term _o_13[2];
    if (spin_31(e, _o_13, _h_12, _h_13, _h_10, _h_11) == 0) {
      return 0;
    }
    r0 = (u32)_o_13[0];
    r1 = _o_13[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k232)
    WL_POPN(1);
    Term _f_11 = STK(0);
    u32 _h_14 = r0;
    Term _h_15 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_14;
      STK(1) = _h_15;
      STK(2) = FID_Telomare_weigh_k233;
      WL_PUSHN(3);
    } else {
      u64 _t_8 = task_node(e, FID_Telomare_weigh_k233, WL_CONT, WL_IDX, 1);
      e.mem[_t_8 + 0] = _h_14;
      e.mem[_t_8 + 1] = _h_15;
      WL_CONT = term_tsk(FID_Telomare_weigh_k233, _t_8);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_weigh)) {
      u64 _t_9 = task_node(e, FID_Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_9 + 0] = _f_11;
      return term_tsk(FID_Telomare_weigh, _t_9);
    }
    r0 = _f_11;
    WL_JMP(FID_Telomare_weigh);
  }}

  WL_CASE(FID_Telomare_weigh_k233)
    WL_POPN(2);
    u32 _h_18 = STK(0);
    Term _h_19 = STK(1);
    u32 _h_16 = r0;
    Term _h_17 = r1;
    WL_OPEN
    Term _o_19[2];
    if (spin_32(e, _o_19, _h_18, _h_19, _h_16, _h_17) == 0) {
      return 0;
    }
    r0 = (u32)_o_19[0];
    r1 = _o_19[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k234)
    WL_POPN(1);
    Term _f_14 = STK(0);
    u32 _h_20 = r0;
    Term _h_21 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_20;
      STK(1) = _h_21;
      STK(2) = FID_Telomare_weigh_k235;
      WL_PUSHN(3);
    } else {
      u64 _t_11 = task_node(e, FID_Telomare_weigh_k235, WL_CONT, WL_IDX, 1);
      e.mem[_t_11 + 0] = _h_20;
      e.mem[_t_11 + 1] = _h_21;
      WL_CONT = term_tsk(FID_Telomare_weigh_k235, _t_11);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_weigh)) {
      u64 _t_12 = task_node(e, FID_Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _f_14;
      return term_tsk(FID_Telomare_weigh, _t_12);
    }
    r0 = _f_14;
    WL_JMP(FID_Telomare_weigh);
  }}

  WL_CASE(FID_Telomare_weigh_k235)
    WL_POPN(2);
    u32 _h_24 = STK(0);
    Term _h_25 = STK(1);
    u32 _h_22 = r0;
    Term _h_23 = r1;
    WL_OPEN
    Term _o_20[2];
    if (spin_32(e, _o_20, _h_24, _h_25, _h_22, _h_23) == 0) {
      return 0;
    }
    r0 = (u32)_o_20[0];
    r1 = _o_20[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k236)
    u32 _h_26 = r0;
    Term _h_27 = r1;
    WL_OPEN
    Term _o_21[2];
    if (spin_29(e, _o_21, _h_26, _h_27) == 0) {
      return 0;
    }
    r0 = (u32)_o_21[0];
    r1 = _o_21[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k237)
    u32 _h_28 = r0;
    Term _h_29 = r1;
    WL_OPEN
    Term _o_22[2];
    if (spin_29(e, _o_22, _h_28, _h_29) == 0) {
      return 0;
    }
    r0 = (u32)_o_22[0];
    r1 = _o_22[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k238)
    u32 _h_30 = r0;
    Term _h_31 = r1;
    WL_OPEN
    Term _o_23[2];
    if (spin_29(e, _o_23, _h_30, _h_31) == 0) {
      return 0;
    }
    r0 = (u32)_o_23[0];
    r1 = _o_23[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k239)
    WL_POPN(1);
    Term _f_21 = STK(0);
    u32 _h_32 = r0;
    Term _h_33 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_32;
      STK(1) = _h_33;
      STK(2) = FID_Telomare_weigh_k240;
      WL_PUSHN(3);
    } else {
      u64 _t_17 = task_node(e, FID_Telomare_weigh_k240, WL_CONT, WL_IDX, 1);
      e.mem[_t_17 + 0] = _h_32;
      e.mem[_t_17 + 1] = _h_33;
      WL_CONT = term_tsk(FID_Telomare_weigh_k240, _t_17);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_weigh)) {
      u64 _t_18 = task_node(e, FID_Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = _f_21;
      return term_tsk(FID_Telomare_weigh, _t_18);
    }
    r0 = _f_21;
    WL_JMP(FID_Telomare_weigh);
  }}

  WL_CASE(FID_Telomare_weigh_k240)
    WL_POPN(2);
    u32 _h_36 = STK(0);
    Term _h_37 = STK(1);
    u32 _h_34 = r0;
    Term _h_35 = r1;
    WL_OPEN
    Term _o_24[2];
    if (spin_30(e, _o_24, _h_36, _h_37, _h_34, _h_35) == 0) {
      return 0;
    }
    r0 = (u32)_o_24[0];
    r1 = _o_24[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k241)
    WL_POPN(1);
    Term _f_24 = STK(0);
    u32 _h_38 = r0;
    Term _h_39 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_38;
      STK(1) = _h_39;
      STK(2) = FID_Telomare_weigh_k242;
      WL_PUSHN(3);
    } else {
      u64 _t_20 = task_node(e, FID_Telomare_weigh_k242, WL_CONT, WL_IDX, 1);
      e.mem[_t_20 + 0] = _h_38;
      e.mem[_t_20 + 1] = _h_39;
      WL_CONT = term_tsk(FID_Telomare_weigh_k242, _t_20);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_weigh)) {
      u64 _t_21 = task_node(e, FID_Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_21 + 0] = _f_24;
      return term_tsk(FID_Telomare_weigh, _t_21);
    }
    r0 = _f_24;
    WL_JMP(FID_Telomare_weigh);
  }}

  WL_CASE(FID_Telomare_weigh_k242)
    WL_POPN(2);
    u32 _h_42 = STK(0);
    Term _h_43 = STK(1);
    u32 _h_40 = r0;
    Term _h_41 = r1;
    WL_OPEN
    Term _o_25[2];
    if (spin_30(e, _o_25, _h_42, _h_43, _h_40, _h_41) == 0) {
      return 0;
    }
    r0 = (u32)_o_25[0];
    r1 = _o_25[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k243)
    u32 _h_44 = r0;
    Term _h_45 = r1;
    WL_OPEN
    Term _o_26[2];
    if (spin_29(e, _o_26, _h_44, _h_45) == 0) {
      return 0;
    }
    r0 = (u32)_o_26[0];
    r1 = _o_26[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k244)
    u32 _h_46 = r0;
    Term _h_47 = r1;
    WL_OPEN
    Term _o_27[2];
    if (spin_29(e, _o_27, _h_46, _h_47) == 0) {
      return 0;
    }
    r0 = (u32)_o_27[0];
    r1 = _o_27[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k245)
    u32 _h_48 = r0;
    Term _h_49 = r1;
    WL_OPEN
    Term _o_30[2];
    if (spin_33(e, _o_30, _h_48, _h_49) == 0) {
      return 0;
    }
    r0 = (u32)_o_30[0];
    r1 = _o_30[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k246)
    u32 _h_50 = r0;
    Term _h_51 = r1;
    WL_OPEN
    u32 _v_16 = 0;
    Term _o_32[1];
    if (spin_34(e, _o_32, _h_50, _h_51) == 0) {
      return 0;
    }
    _v_16 = (u32)_o_32[0];
    r0 = _v_16;
    r1 = term_pak(CID_Telomare_PRun, 0);
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k247)
    u32 _h_52 = r0;
    Term _h_53 = r1;
    WL_OPEN
    u32 _v_17 = 0;
    Term _o_33[1];
    if (spin_34(e, _o_33, _h_52, _h_53) == 0) {
      return 0;
    }
    _v_17 = (u32)_o_33[0];
    r0 = _v_17;
    r1 = term_pak(CID_Telomare_PRun, 0);
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k248)
    WL_POPN(1);
    Term _f_34 = STK(0);
    u32 _h_54 = r0;
    Term _h_55 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_54;
      STK(1) = _h_55;
      STK(2) = FID_Telomare_weigh_k249;
      WL_PUSHN(3);
    } else {
      u64 _t_28 = task_node(e, FID_Telomare_weigh_k249, WL_CONT, WL_IDX, 1);
      e.mem[_t_28 + 0] = _h_54;
      e.mem[_t_28 + 1] = _h_55;
      WL_CONT = term_tsk(FID_Telomare_weigh_k249, _t_28);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_weigh)) {
      u64 _t_29 = task_node(e, FID_Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_29 + 0] = _f_34;
      return term_tsk(FID_Telomare_weigh, _t_29);
    }
    r0 = _f_34;
    WL_JMP(FID_Telomare_weigh);
  }}

  WL_CASE(FID_Telomare_weigh_k249)
    WL_POPN(2);
    u32 _h_58 = STK(0);
    Term _h_59 = STK(1);
    u32 _h_56 = r0;
    Term _h_57 = r1;
    WL_OPEN
    u32 _v_18 = 0;
    u32 _v_19 = 0;
    Term _v_20 = 0;
    Term _o_34[2];
    if (spin_30(e, _o_34, _h_58, _h_59, _h_56, _h_57) == 0) {
      return 0;
    }
    _v_19 = (u32)_o_34[0];
    _v_20 = _o_34[1];
    Term _o_35[1];
    if (spin_34(e, _o_35, _v_19, _v_20) == 0) {
      return 0;
    }
    _v_18 = (u32)_o_35[0];
    r0 = _v_18;
    r1 = term_pak(CID_Telomare_PRun, 0);
    WL_RETN(2);
  }}

  WL_CASE(FID_Telomare_weigh_k250)
    WL_POPN(1);
    Term _f_37 = STK(0);
    u32 _h_60 = r0;
    Term _h_61 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_60;
      STK(1) = _h_61;
      STK(2) = FID_Telomare_weigh_k251;
      WL_PUSHN(3);
    } else {
      u64 _t_31 = task_node(e, FID_Telomare_weigh_k251, WL_CONT, WL_IDX, 1);
      e.mem[_t_31 + 0] = _h_60;
      e.mem[_t_31 + 1] = _h_61;
      WL_CONT = term_tsk(FID_Telomare_weigh_k251, _t_31);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_weigh)) {
      u64 _t_32 = task_node(e, FID_Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_32 + 0] = _f_37;
      return term_tsk(FID_Telomare_weigh, _t_32);
    }
    r0 = _f_37;
    WL_JMP(FID_Telomare_weigh);
  }}

  WL_CASE(FID_Telomare_weigh_k251)
    WL_POPN(2);
    u32 _h_64 = STK(0);
    Term _h_65 = STK(1);
    u32 _h_62 = r0;
    Term _h_63 = r1;
    WL_OPEN
    u32 _v_21 = 0;
    u32 _v_22 = 0;
    Term _v_23 = 0;
    Term _o_36[2];
    if (spin_30(e, _o_36, _h_64, _h_65, _h_62, _h_63) == 0) {
      return 0;
    }
    _v_22 = (u32)_o_36[0];
    _v_23 = _o_36[1];
    Term _o_37[1];
    if (spin_34(e, _o_37, _v_22, _v_23) == 0) {
      return 0;
    }
    _v_21 = (u32)_o_37[0];
    r0 = _v_21;
    r1 = term_pak(CID_Telomare_PRun, 0);
    WL_RETN(2);
  }}

#if !DEVICE
  WL_CASE(FID_dig)
    Term _k_0 = r0;
    Term _d_0 = r1;
    WL_OPEN
    WL_SPIN
    if (_k_0 == 0) {
      term_sink(e, _d_0);
      r0 = 7ull;
      WL_RETN(1);
    } else {
      Term _p_0 = (_k_0 - 1);
      if (term_aux(_d_0) == CID____Spec_Atom) {
        r0 = 3ull;
        WL_RETN(1);
      } else {
        Term _fb_0[2];
        u64 _sp_0 = ctr_take(e, _d_0, 2, _fb_0);
        Term _f_0 = _fb_0[0];
        Term _f_1 = _fb_0[1];
        spare_free(e, cls_fit(2), _sp_0);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _p_0;
          STK(1) = _f_1;
          STK(2) = FID_dig_k261;
          WL_PUSHN(3);
        } else {
          u64 _t_0 = task_node(e, FID_dig_k261, WL_CONT, WL_IDX, 1);
          e.mem[_t_0 + 0] = _p_0;
          e.mem[_t_0 + 1] = _f_1;
          WL_CONT = term_tsk(FID_dig_k261, _t_0);
          WL_IDX = 2;
        }
        r0 = _p_0;
        r1 = _f_0;
        _k_0 = r0;
        _d_0 = r1;
        WL_AGAIN(FID_dig);
      }
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_dig_k261)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _f_2 = STK(1);
    u32 _x_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _x_0;
      STK(1) = FID_dig_k262;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_dig_k262, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _x_0;
      WL_CONT = term_tsk(FID_dig_k262, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_dig)) {
      u64 _t_2 = task_node(e, FID_dig, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _p_1;
      e.mem[_t_2 + 1] = _f_2;
      return term_tsk(FID_dig, _t_2);
    }
    r0 = _p_1;
    r1 = _f_2;
    WL_JMP(FID_dig);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_dig_k262)
    WL_POPN(1);
    u32 _x_1 = STK(0);
    u32 _y_0 = r0;
    WL_OPEN
    r0 = U32_BIN(U32_BIN(U32_BIN(_x_1, *, 31ull), +, U32_BIN(_y_0, *, 17ull)), +, 1ull);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cells)
    Term _f_0 = r0;
    Term _n_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_Telomare_Same) {
      r0 = _n_0;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Drop) {
      r0 = _n_0;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Both) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _f_2 = e.mem[_sp_0 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_2;
        STK(1) = _n_0;
        STK(2) = FID_Telomare_cells_k265;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_Telomare_cells_k265, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        e.mem[_t_0 + 1] = _n_0;
        WL_CONT = term_tsk(FID_Telomare_cells_k265, _t_0);
        WL_IDX = 2;
      }
      r0 = _f_1;
      r1 = _n_0;
      _f_0 = r0;
      _n_0 = r1;
      WL_AGAIN(FID_Telomare_cells);
    } else if (term_aux(_f_0) == CID_Telomare_Left) {
      r0 = _n_0;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Right) {
      r0 = _n_0;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Then) {
      u64 _sp_1 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_1 + 0];
      Term _f_5 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(4);
        STK(0) = _f_4;
        STK(1) = _f_5;
        STK(2) = _n_0;
        STK(3) = FID_Telomare_cells_k267;
        WL_PUSHN(4);
      } else {
        u64 _t_3 = task_node(e, FID_Telomare_cells_k267, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_4;
        e.mem[_t_3 + 1] = _f_5;
        e.mem[_t_3 + 2] = _n_0;
        WL_CONT = term_tsk(FID_Telomare_cells_k267, _t_3);
        WL_IDX = 3;
      }
      r0 = _f_4;
      r1 = _n_0;
      _f_0 = r0;
      _n_0 = r1;
      WL_AGAIN(FID_Telomare_cells);
    } else if (term_aux(_f_0) == CID_Telomare_If) {
      u64 _sp_2 = term_peek(e.mem, _f_0);
      Term _f_9 = e.mem[_sp_2 + 0];
      Term _f_10 = e.mem[_sp_2 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_10;
        STK(1) = _n_0;
        STK(2) = FID_Telomare_cells_k270;
        WL_PUSHN(3);
      } else {
        u64 _t_8 = task_node(e, FID_Telomare_cells_k270, WL_CONT, WL_IDX, 1);
        e.mem[_t_8 + 0] = _f_10;
        e.mem[_t_8 + 1] = _n_0;
        WL_CONT = term_tsk(FID_Telomare_cells_k270, _t_8);
        WL_IDX = 2;
      }
      r0 = _f_9;
      r1 = _n_0;
      _f_0 = r0;
      _n_0 = r1;
      WL_AGAIN(FID_Telomare_cells);
    } else if (term_aux(_f_0) == CID_Telomare_Br) {
      u64 _sp_3 = term_peek(e.mem, _f_0);
      Term _f_12 = e.mem[_sp_3 + 0];
      Term _f_13 = e.mem[_sp_3 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_13;
        STK(1) = _n_0;
        STK(2) = FID_Telomare_cells_k272;
        WL_PUSHN(3);
      } else {
        u64 _t_11 = task_node(e, FID_Telomare_cells_k272, WL_CONT, WL_IDX, 1);
        e.mem[_t_11 + 0] = _f_13;
        e.mem[_t_11 + 1] = _n_0;
        WL_CONT = term_tsk(FID_Telomare_cells_k272, _t_11);
        WL_IDX = 2;
      }
      r0 = _f_12;
      r1 = _n_0;
      _f_0 = r0;
      _n_0 = r1;
      WL_AGAIN(FID_Telomare_cells);
    } else {
      u64 _sp_4 = term_peek(e.mem, _f_0);
      Term _f_15 = e.mem[_sp_4 + 0];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_15;
        STK(1) = _n_0;
        STK(2) = FID_Telomare_cells_k274;
        WL_PUSHN(3);
      } else {
        u64 _t_14 = task_node(e, FID_Telomare_cells_k274, WL_CONT, WL_IDX, 1);
        e.mem[_t_14 + 0] = _f_15;
        e.mem[_t_14 + 1] = _n_0;
        WL_CONT = term_tsk(FID_Telomare_cells_k274, _t_14);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_grow)) {
        u64 _t_15 = task_node(e, FID_Telomare_grow, WL_CONT, WL_IDX, 0);
        e.mem[_t_15 + 0] = _f_15;
        e.mem[_t_15 + 1] = _n_0;
        return term_tsk(FID_Telomare_grow, _t_15);
      }
      r0 = _f_15;
      r1 = _n_0;
      WL_JMP(FID_Telomare_grow);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cells_k265)
    WL_POPN(2);
    Term _f_3 = STK(0);
    Term _n_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_Telomare_cells_k266;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_Telomare_cells_k266, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_Telomare_cells_k266, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_cells)) {
      u64 _t_2 = task_node(e, FID_Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      e.mem[_t_2 + 1] = _n_1;
      return term_tsk(FID_Telomare_cells, _t_2);
    }
    r0 = _f_3;
    r1 = _n_1;
    WL_JMP(FID_Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cells_k266)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_2 + _h_1) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cells_k267)
    WL_POPN(3);
    Term _f_6 = STK(0);
    Term _f_7 = STK(1);
    Term _n_2 = STK(2);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_7;
      STK(1) = _h_3;
      STK(2) = FID_Telomare_cells_k268;
      WL_PUSHN(3);
    } else {
      u64 _t_4 = task_node(e, FID_Telomare_cells_k268, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _f_7;
      e.mem[_t_4 + 1] = _h_3;
      WL_CONT = term_tsk(FID_Telomare_cells_k268, _t_4);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_grow)) {
      u64 _t_5 = task_node(e, FID_Telomare_grow, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      e.mem[_t_5 + 1] = _n_2;
      return term_tsk(FID_Telomare_grow, _t_5);
    }
    r0 = _f_6;
    r1 = _n_2;
    WL_JMP(FID_Telomare_grow);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cells_k268)
    WL_POPN(2);
    Term _f_8 = STK(0);
    Term _h_5 = STK(1);
    Term _h_4 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_5;
      STK(1) = FID_Telomare_cells_k269;
      WL_PUSHN(2);
    } else {
      u64 _t_6 = task_node(e, FID_Telomare_cells_k269, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _h_5;
      WL_CONT = term_tsk(FID_Telomare_cells_k269, _t_6);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_cells)) {
      u64 _t_7 = task_node(e, FID_Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _f_8;
      e.mem[_t_7 + 1] = _h_4;
      return term_tsk(FID_Telomare_cells, _t_7);
    }
    r0 = _f_8;
    r1 = _h_4;
    WL_JMP(FID_Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cells_k269)
    WL_POPN(1);
    Term _h_7 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    r0 = (_h_7 > _h_6 ? _h_7 : _h_6);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cells_k270)
    WL_POPN(2);
    Term _f_11 = STK(0);
    Term _n_3 = STK(1);
    Term _h_8 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _n_3;
      STK(1) = _h_8;
      STK(2) = FID_Telomare_cells_k271;
      WL_PUSHN(3);
    } else {
      u64 _t_9 = task_node(e, FID_Telomare_cells_k271, WL_CONT, WL_IDX, 1);
      e.mem[_t_9 + 0] = _n_3;
      e.mem[_t_9 + 1] = _h_8;
      WL_CONT = term_tsk(FID_Telomare_cells_k271, _t_9);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_cells)) {
      u64 _t_10 = task_node(e, FID_Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_10 + 0] = _f_11;
      e.mem[_t_10 + 1] = _n_3;
      return term_tsk(FID_Telomare_cells, _t_10);
    }
    r0 = _f_11;
    r1 = _n_3;
    WL_JMP(FID_Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cells_k271)
    WL_POPN(2);
    Term _n_4 = STK(0);
    Term _h_10 = STK(1);
    Term _h_9 = r0;
    WL_OPEN
    Term _a_0 = nat_chk(e, _n_4 + _h_10);
    r0 = (_a_0 > _h_9 ? _a_0 : _h_9);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cells_k272)
    WL_POPN(2);
    Term _f_14 = STK(0);
    Term _n_5 = STK(1);
    Term _h_11 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_11;
      STK(1) = FID_Telomare_cells_k273;
      WL_PUSHN(2);
    } else {
      u64 _t_12 = task_node(e, FID_Telomare_cells_k273, WL_CONT, WL_IDX, 1);
      e.mem[_t_12 + 0] = _h_11;
      WL_CONT = term_tsk(FID_Telomare_cells_k273, _t_12);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_cells)) {
      u64 _t_13 = task_node(e, FID_Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = _f_14;
      e.mem[_t_13 + 1] = _n_5;
      return term_tsk(FID_Telomare_cells, _t_13);
    }
    r0 = _f_14;
    r1 = _n_5;
    WL_JMP(FID_Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cells_k273)
    WL_POPN(1);
    Term _h_13 = STK(0);
    Term _h_12 = r0;
    WL_OPEN
    r0 = (_h_13 > _h_12 ? _h_13 : _h_12);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_cells_k274)
    WL_POPN(2);
    Term _f_16 = STK(0);
    Term _n_6 = STK(1);
    Term _h_14 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_cells)) {
      u64 _t_16 = task_node(e, FID_Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_16 + 0] = _f_16;
      e.mem[_t_16 + 1] = (_n_6 > _h_14 ? _n_6 : _h_14);
      return term_tsk(FID_Telomare_cells, _t_16);
    }
    r0 = _f_16;
    r1 = (_n_6 > _h_14 ? _n_6 : _h_14);
    WL_JMP(FID_Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_grow)
    Term _f_0 = r0;
    Term _n_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _n_0;
      STK(1) = FID_Telomare_grow_k276;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_Telomare_grow_k276, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _n_0;
      WL_CONT = term_tsk(FID_Telomare_grow_k276, _t_0);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_lin)) {
      u64 _t_1 = task_node(e, FID_Telomare_lin, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _f_0;
      return term_tsk(FID_Telomare_lin, _t_1);
    }
    r0 = _f_0;
    WL_JMP(FID_Telomare_lin);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_grow_k276)
    WL_POPN(1);
    Term _n_1 = STK(0);
    Term _l_0 = r0;
    Term _l_1 = r1;
    WL_OPEN
    Term _v_0 = 0;
    _l_0 = term_keep(e, _l_0, 1);
    Term _o_0[1];
    if (spin_10(e, _o_0, _l_0, _l_1) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    if (seq) {
      WL_ROOM(4);
      STK(0) = _n_1;
      STK(1) = _l_0;
      STK(2) = _l_1;
      STK(3) = FID_Telomare_grow_k277;
      WL_PUSHN(4);
    } else {
      u64 _t_2 = task_node(e, FID_Telomare_grow_k277, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _n_1;
      e.mem[_t_2 + 1] = _l_0;
      e.mem[_t_2 + 2] = _l_1;
      WL_CONT = term_tsk(FID_Telomare_grow_k277, _t_2);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_maxw)) {
      u64 _t_3 = task_node(e, FID_Telomare_maxw, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _v_0;
      return term_tsk(FID_Telomare_maxw, _t_3);
    }
    r0 = _v_0;
    WL_JMP(FID_Telomare_maxw);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_grow_k277)
    WL_POPN(3);
    Term _n_2 = STK(0);
    Term _l_2 = STK(1);
    Term _l_3 = STK(2);
    Term _h_0 = r0;
    WL_OPEN
    Term _v_1 = 0;
    Term _o_1[1];
    if (spin_11(e, _o_1, _l_2, _l_3) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    r0 = nat_chk(e, nat_mul(e, _n_2, _h_0) + _v_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_steps)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_Telomare_Same) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Drop) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Both) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _f_2 = e.mem[_sp_0 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID_Telomare_steps_k279;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_Telomare_steps_k279, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID_Telomare_steps_k279, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_steps);
    } else if (term_aux(_f_0) == CID_Telomare_Left) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Right) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Then) {
      u64 _sp_1 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_1 + 0];
      Term _f_5 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_Telomare_steps_k281;
        WL_PUSHN(2);
      } else {
        u64 _t_3 = task_node(e, FID_Telomare_steps_k281, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_5;
        WL_CONT = term_tsk(FID_Telomare_steps_k281, _t_3);
        WL_IDX = 1;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_steps);
    } else if (term_aux(_f_0) == CID_Telomare_If) {
      u64 _sp_2 = term_peek(e.mem, _f_0);
      Term _f_7 = e.mem[_sp_2 + 0];
      Term _f_8 = e.mem[_sp_2 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_8;
        STK(1) = FID_Telomare_steps_k283;
        WL_PUSHN(2);
      } else {
        u64 _t_6 = task_node(e, FID_Telomare_steps_k283, WL_CONT, WL_IDX, 1);
        e.mem[_t_6 + 0] = _f_8;
        WL_CONT = term_tsk(FID_Telomare_steps_k283, _t_6);
        WL_IDX = 1;
      }
      r0 = _f_7;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_steps);
    } else if (term_aux(_f_0) == CID_Telomare_Br) {
      u64 _sp_3 = term_peek(e.mem, _f_0);
      Term _f_10 = e.mem[_sp_3 + 0];
      Term _f_11 = e.mem[_sp_3 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_11;
        STK(1) = FID_Telomare_steps_k285;
        WL_PUSHN(2);
      } else {
        u64 _t_9 = task_node(e, FID_Telomare_steps_k285, WL_CONT, WL_IDX, 1);
        e.mem[_t_9 + 0] = _f_11;
        WL_CONT = term_tsk(FID_Telomare_steps_k285, _t_9);
        WL_IDX = 1;
      }
      r0 = _f_10;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_steps);
    } else {
      u64 _sp_4 = term_peek(e.mem, _f_0);
      Term _f_13 = e.mem[_sp_4 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_steps_k287;
        WL_PUSHN(1);
      } else {
        u64 _t_12 = task_node(e, FID_Telomare_steps_k287, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_steps_k287, _t_12);
        WL_IDX = 0;
      }
      r0 = _f_13;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_steps);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_steps_k279)
    WL_POPN(1);
    Term _f_3 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_Telomare_steps_k280;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_Telomare_steps_k280, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_Telomare_steps_k280, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_steps)) {
      u64 _t_2 = task_node(e, FID_Telomare_steps, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID_Telomare_steps, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID_Telomare_steps);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_steps_k280)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_2 + _h_1) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_steps_k281)
    WL_POPN(1);
    Term _f_6 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_3;
      STK(1) = FID_Telomare_steps_k282;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID_Telomare_steps_k282, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_3;
      WL_CONT = term_tsk(FID_Telomare_steps_k282, _t_4);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_steps)) {
      u64 _t_5 = task_node(e, FID_Telomare_steps, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      return term_tsk(FID_Telomare_steps, _t_5);
    }
    r0 = _f_6;
    WL_JMP(FID_Telomare_steps);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_steps_k282)
    WL_POPN(1);
    Term _h_5 = STK(0);
    Term _h_4 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_5 + _h_4) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_steps_k283)
    WL_POPN(1);
    Term _f_9 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_6;
      STK(1) = FID_Telomare_steps_k284;
      WL_PUSHN(2);
    } else {
      u64 _t_7 = task_node(e, FID_Telomare_steps_k284, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _h_6;
      WL_CONT = term_tsk(FID_Telomare_steps_k284, _t_7);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_steps)) {
      u64 _t_8 = task_node(e, FID_Telomare_steps, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_9;
      return term_tsk(FID_Telomare_steps, _t_8);
    }
    r0 = _f_9;
    WL_JMP(FID_Telomare_steps);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_steps_k284)
    WL_POPN(1);
    Term _h_8 = STK(0);
    Term _h_7 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_8 + _h_7) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_steps_k285)
    WL_POPN(1);
    Term _f_12 = STK(0);
    Term _h_9 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_9;
      STK(1) = FID_Telomare_steps_k286;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_Telomare_steps_k286, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _h_9;
      WL_CONT = term_tsk(FID_Telomare_steps_k286, _t_10);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_steps)) {
      u64 _t_11 = task_node(e, FID_Telomare_steps, WL_CONT, WL_IDX, 0);
      e.mem[_t_11 + 0] = _f_12;
      return term_tsk(FID_Telomare_steps, _t_11);
    }
    r0 = _f_12;
    WL_JMP(FID_Telomare_steps);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_steps_k286)
    WL_POPN(1);
    Term _h_11 = STK(0);
    Term _h_10 = r0;
    WL_OPEN
    r0 = (_h_11 > _h_10 ? _h_11 : _h_10);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_steps_k287)
    Term _s_0 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _s_0 + _s_0) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_forms)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_Telomare_Same) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Drop) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Both) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _f_2 = e.mem[_sp_0 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID_Telomare_forms_k289;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_Telomare_forms_k289, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID_Telomare_forms_k289, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_forms);
    } else if (term_aux(_f_0) == CID_Telomare_Left) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Right) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_Telomare_Then) {
      u64 _sp_1 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_1 + 0];
      Term _f_5 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_Telomare_forms_k291;
        WL_PUSHN(2);
      } else {
        u64 _t_3 = task_node(e, FID_Telomare_forms_k291, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_5;
        WL_CONT = term_tsk(FID_Telomare_forms_k291, _t_3);
        WL_IDX = 1;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_forms);
    } else if (term_aux(_f_0) == CID_Telomare_If) {
      u64 _sp_2 = term_peek(e.mem, _f_0);
      Term _f_7 = e.mem[_sp_2 + 0];
      Term _f_8 = e.mem[_sp_2 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_8;
        STK(1) = FID_Telomare_forms_k293;
        WL_PUSHN(2);
      } else {
        u64 _t_6 = task_node(e, FID_Telomare_forms_k293, WL_CONT, WL_IDX, 1);
        e.mem[_t_6 + 0] = _f_8;
        WL_CONT = term_tsk(FID_Telomare_forms_k293, _t_6);
        WL_IDX = 1;
      }
      r0 = _f_7;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_forms);
    } else if (term_aux(_f_0) == CID_Telomare_Br) {
      u64 _sp_3 = term_peek(e.mem, _f_0);
      Term _f_10 = e.mem[_sp_3 + 0];
      Term _f_11 = e.mem[_sp_3 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_11;
        STK(1) = FID_Telomare_forms_k295;
        WL_PUSHN(2);
      } else {
        u64 _t_9 = task_node(e, FID_Telomare_forms_k295, WL_CONT, WL_IDX, 1);
        e.mem[_t_9 + 0] = _f_11;
        WL_CONT = term_tsk(FID_Telomare_forms_k295, _t_9);
        WL_IDX = 1;
      }
      r0 = _f_10;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_forms);
    } else {
      u64 _sp_4 = term_peek(e.mem, _f_0);
      Term _f_13 = e.mem[_sp_4 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_forms_k297;
        WL_PUSHN(1);
      } else {
        u64 _t_12 = task_node(e, FID_Telomare_forms_k297, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_forms_k297, _t_12);
        WL_IDX = 0;
      }
      r0 = _f_13;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_forms);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_forms_k289)
    WL_POPN(1);
    Term _f_3 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_Telomare_forms_k290;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_Telomare_forms_k290, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_Telomare_forms_k290, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_forms)) {
      u64 _t_2 = task_node(e, FID_Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID_Telomare_forms, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID_Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_forms_k290)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_2 + _h_1) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_forms_k291)
    WL_POPN(1);
    Term _f_6 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_3;
      STK(1) = FID_Telomare_forms_k292;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID_Telomare_forms_k292, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_3;
      WL_CONT = term_tsk(FID_Telomare_forms_k292, _t_4);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_forms)) {
      u64 _t_5 = task_node(e, FID_Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      return term_tsk(FID_Telomare_forms, _t_5);
    }
    r0 = _f_6;
    WL_JMP(FID_Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_forms_k292)
    WL_POPN(1);
    Term _h_5 = STK(0);
    Term _h_4 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_5 + _h_4) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_forms_k293)
    WL_POPN(1);
    Term _f_9 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_6;
      STK(1) = FID_Telomare_forms_k294;
      WL_PUSHN(2);
    } else {
      u64 _t_7 = task_node(e, FID_Telomare_forms_k294, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _h_6;
      WL_CONT = term_tsk(FID_Telomare_forms_k294, _t_7);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_forms)) {
      u64 _t_8 = task_node(e, FID_Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_9;
      return term_tsk(FID_Telomare_forms, _t_8);
    }
    r0 = _f_9;
    WL_JMP(FID_Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_forms_k294)
    WL_POPN(1);
    Term _h_8 = STK(0);
    Term _h_7 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_8 + _h_7) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_forms_k295)
    WL_POPN(1);
    Term _f_12 = STK(0);
    Term _h_9 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_9;
      STK(1) = FID_Telomare_forms_k296;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_Telomare_forms_k296, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _h_9;
      WL_CONT = term_tsk(FID_Telomare_forms_k296, _t_10);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_forms)) {
      u64 _t_11 = task_node(e, FID_Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_11 + 0] = _f_12;
      return term_tsk(FID_Telomare_forms, _t_11);
    }
    r0 = _f_12;
    WL_JMP(FID_Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_forms_k296)
    WL_POPN(1);
    Term _h_11 = STK(0);
    Term _h_10 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_11 + _h_10) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_forms_k297)
    Term _h_12 = r0;
    WL_OPEN
    r0 = nat_chk(e, _h_12 + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_String_length)
    Term _s_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_s_0) == CID_SNil) {
      r0 = 0;
      WL_RETN(1);
    } else {
      u64 _sp_0 = term_peek(e.mem, _s_0);
      u32 _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_String_length_k302;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_String_length_k302, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_String_length_k302, _t_0);
        WL_IDX = 0;
      }
      r0 = _f_1;
      _s_0 = r0;
      WL_AGAIN(FID_String_length);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_String_length_k302)
    Term _h_0 = r0;
    WL_OPEN
    r0 = nat_chk(e, _h_0 + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Nat_read_go)
    Term _s_0 = r0;
    Term _acc_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_s_0) == CID_SNil) {
      r0 = 1;
      r1 = _acc_0;
      WL_RETN(2);
    } else {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _s_0, 2, _fb_0);
      u32 _f_0 = _fb_0[0];
      Term _f_1 = _fb_0[1];
      u32 _d_0 = U32_BIN(_f_0, -, 48ull);
      u32 _s_1 = U32_BIN(_d_0, <, 10ull);
      if (_s_1 == 1) {
        spare_free(e, cls_fit(2), _sp_0);
        r0 = _f_1;
        r1 = nat_chk(e, nat_mul(e, _acc_0, 10ull) + ((u64)_d_0));
        _s_0 = r0;
        _acc_0 = r1;
        WL_AGAIN(FID_Nat_read_go);
      } else {
        term_sink(e, _f_1);
        spare_free(e, cls_fit(2), _sp_0);
        r0 = 0;
        r1 = 0;
        WL_RETN(2);
      }
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_U32_show_go)
    Term _f_0 = r0;
    u32 _n_0 = r1;
    Term _acc_0 = r2;
    WL_OPEN
    WL_SPIN
    if (_f_0 == 0) {
      r0 = _acc_0;
      WL_RETN(1);
    } else {
      Term _g_0 = (_f_0 - 1);
      u32 _s_0 = U32_BIN(_n_0, ==, 0);
      if (_s_0 == 1) {
        r0 = _acc_0;
        WL_RETN(1);
      } else {
        Term _a_0 = 10ull;
        Term _a_1 = 10ull;
        u64 _nd_0 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_0 + 0] = rfc_seal(e, U32_BIN(48ull, +, ((u32)(_a_1) == 0 ? _n_0 : U32_BIN(_n_0, -, U32_QUO((u32)(_n_0), (u32)(_a_1)) * _a_1))));
        e.mem[_nd_0 + 1] = rfc_seal(e, _acc_0);
        r0 = _g_0;
        r1 = ((u32)(_a_0) == 0 ? 0 : (u64)U32_QUO((u32)(_n_0), (u32)(_a_0)));
        r2 = term_ctr(CID_SCon, _nd_0);
        _f_0 = r0;
        _n_0 = r1;
        _acc_0 = r2;
        WL_AGAIN(FID_U32_show_go);
      }
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_one)
    Term _p_0 = r0;
    Term _d_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _d_0;
      STK(1) = FID_Telomare_one_k309;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_Telomare_one_k309, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _d_0;
      WL_CONT = term_tsk(FID_Telomare_one_k309, _t_0);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_compile)) {
      u64 _t_1 = task_node(e, FID_Telomare_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _p_0;
      return term_tsk(FID_Telomare_compile, _t_1);
    }
    r0 = _p_0;
    WL_JMP(FID_Telomare_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_one_k309)
    WL_POPN(1);
    Term _d_1 = STK(0);
    u32 _h_0 = r0;
    Term _h_1 = r1;
    Term _h_2 = r2;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_37(e, _o_0, _h_0, _h_1, _h_2) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    _v_0 = term_keep(e, _v_0, 1);
    if (seq) {
      WL_ROOM(2);
      STK(0) = _v_0;
      STK(1) = FID_Telomare_one_k310;
      WL_PUSHN(2);
    } else {
      u64 _t_2 = task_node(e, FID_Telomare_one_k310, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _v_0;
      WL_CONT = term_tsk(FID_Telomare_one_k310, _t_2);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
      u64 _t_3 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _v_0;
      e.mem[_t_3 + 1] = _d_1;
      e.mem[_t_3 + 2] = 0;
      return term_tsk(FID_Telomare_exec, _t_3);
    }
    r0 = _v_0;
    r1 = _d_1;
    r2 = 0;
    WL_JMP(FID_Telomare_exec);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_one_k310)
    WL_POPN(1);
    Term _v_1 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    Term _o_1[1];
    if (spin_4(e, _o_1, _h_3, _v_1) == 0) {
      return 0;
    }
    r0 = _o_1[0];
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive)
    Term _f_0 = r0;
    Term _m_0 = r1;
    Term _d_0 = r2;
    u32 _c_0 = r3;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_Telomare_Seq) {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _f_0, 2, _fb_0);
      Term _f_1 = _fb_0[0];
      Term _f_2 = _fb_0[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        Term _fb_1[2];
        u64 _sp_1 = ctr_take(e, _m_0, 2, _fb_1);
        Term _f_3 = _fb_1[0];
        Term _f_4 = _fb_1[1];
        spare_free(e, cls_fit(2), _sp_1);
        spare_free(e, cls_fit(2), _sp_0);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_2;
          STK(1) = _f_4;
          STK(2) = FID_Gpu_drive_k314;
          WL_PUSHN(3);
        } else {
          u64 _t_0 = task_node(e, FID_Gpu_drive_k314, WL_CONT, WL_IDX, 1);
          e.mem[_t_0 + 0] = _f_2;
          e.mem[_t_0 + 1] = _f_4;
          WL_CONT = term_tsk(FID_Gpu_drive_k314, _t_0);
          WL_IDX = 2;
        }
        r0 = _f_1;
        r1 = _f_3;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_drive);
      } else {
        _f_1 = term_keep(e, _f_1, 1);
        _f_2 = term_keep(e, _f_2, 1);
        u64 _nd_2 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_2 + 0] = rfc_seal(e, _f_1);
        e.mem[_nd_2 + 1] = rfc_seal(e, _f_2);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_1;
          STK(1) = _f_2;
          STK(2) = _m_0;
          STK(3) = FID_Gpu_drive_k317;
          WL_PUSHN(4);
        } else {
          u64 _t_3 = task_node(e, FID_Gpu_drive_k317, WL_CONT, WL_IDX, 1);
          e.mem[_t_3 + 0] = _f_1;
          e.mem[_t_3 + 1] = _f_2;
          e.mem[_t_3 + 2] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k317, _t_3);
          WL_IDX = 3;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_4 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_4 + 0] = term_ctr(CID_Telomare_Seq, _nd_2);
          e.mem[_t_4 + 1] = _m_0;
          e.mem[_t_4 + 2] = _d_0;
          e.mem[_t_4 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_4);
        }
        r0 = term_ctr(CID_Telomare_Seq, _nd_2);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Rep) {
      Term _fb_2[1];
      u64 _sp_2 = ctr_take(e, _f_0, 1, _fb_2);
      Term _f_15 = _fb_2[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        Term _fb_3[1];
        u64 _sp_3 = ctr_take(e, _m_0, 1, _fb_3);
        Term _f_16 = _fb_3[0];
        _f_15 = term_keep(e, _f_15, 1);
        _f_16 = term_keep(e, _f_16, 1);
        spare_free(e, cls_fit(1), _sp_3);
        spare_free(e, cls_fit(1), _sp_2);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_15;
          STK(1) = _f_16;
          STK(2) = FID_Gpu_drive_k319;
          WL_PUSHN(3);
        } else {
          u64 _t_6 = task_node(e, FID_Gpu_drive_k319, WL_CONT, WL_IDX, 1);
          e.mem[_t_6 + 0] = _f_15;
          e.mem[_t_6 + 1] = _f_16;
          WL_CONT = term_tsk(FID_Gpu_drive_k319, _t_6);
          WL_IDX = 2;
        }
        r0 = _f_15;
        r1 = _f_16;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_drive);
      } else {
        _f_15 = term_keep(e, _f_15, 1);
        u64 _nd_7 = _sp_2 >= HEAP_OFF ? _sp_2 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_7 + 0] = rfc_seal(e, _f_15);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_15;
          STK(1) = _m_0;
          STK(2) = FID_Gpu_drive_k322;
          WL_PUSHN(3);
        } else {
          u64 _t_9 = task_node(e, FID_Gpu_drive_k322, WL_CONT, WL_IDX, 1);
          e.mem[_t_9 + 0] = _f_15;
          e.mem[_t_9 + 1] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k322, _t_9);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_10 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_10 + 0] = term_ctr(CID_Telomare_Rep, _nd_7);
          e.mem[_t_10 + 1] = _m_0;
          e.mem[_t_10 + 2] = _d_0;
          e.mem[_t_10 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_10);
        }
        r0 = term_ctr(CID_Telomare_Rep, _nd_7);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_On) {
      Term _fb_4[2];
      u64 _sp_4 = ctr_take(e, _f_0, 2, _fb_4);
      Term _f_25 = _fb_4[0];
      Term _f_26 = _fb_4[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        Term _fb_5[1];
        u64 _sp_5 = ctr_take(e, _m_0, 1, _fb_5);
        Term _f_27 = _fb_5[0];
        Term _v_4 = 0;
        Term _o_4[1];
        if (spin_12(e, _o_4, _f_25, _d_0) == 0) {
          return 0;
        }
        _v_4 = _o_4[0];
        spare_free(e, cls_fit(1), _sp_5);
        spare_free(e, cls_fit(2), _sp_4);
        r0 = _f_26;
        r1 = _f_27;
        r2 = _v_4;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_drive);
      } else {
        _f_25 = term_keep(e, _f_25, 1);
        _f_26 = term_keep(e, _f_26, 1);
        u64 _nd_10 = _sp_4 >= HEAP_OFF ? _sp_4 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_10 + 0] = rfc_seal(e, _f_25);
        e.mem[_nd_10 + 1] = rfc_seal(e, _f_26);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_25;
          STK(1) = _f_26;
          STK(2) = _m_0;
          STK(3) = FID_Gpu_drive_k324;
          WL_PUSHN(4);
        } else {
          u64 _t_12 = task_node(e, FID_Gpu_drive_k324, WL_CONT, WL_IDX, 1);
          e.mem[_t_12 + 0] = _f_25;
          e.mem[_t_12 + 1] = _f_26;
          e.mem[_t_12 + 2] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k324, _t_12);
          WL_IDX = 3;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_13 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_13 + 0] = term_ctr(CID_Telomare_On, _nd_10);
          e.mem[_t_13 + 1] = _m_0;
          e.mem[_t_13 + 2] = _d_0;
          e.mem[_t_13 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_13);
        }
        r0 = term_ctr(CID_Telomare_On, _nd_10);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Tst) {
      Term _fb_6[2];
      u64 _sp_6 = ctr_take(e, _f_0, 2, _fb_6);
      Term _f_32 = _fb_6[0];
      Term _f_33 = _fb_6[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        Term _fb_7[1];
        u64 _sp_7 = ctr_take(e, _m_0, 1, _fb_7);
        Term _f_34 = _fb_7[0];
        _f_32 = term_keep(e, _f_32, 1);
        _d_0 = term_keep(e, _d_0, 1);
        spare_free(e, cls_fit(1), _sp_7);
        spare_free(e, cls_fit(2), _sp_6);
        if (seq) {
          WL_ROOM(5);
          STK(0) = _f_32;
          STK(1) = _f_33;
          STK(2) = _f_34;
          STK(3) = _d_0;
          STK(4) = FID_Gpu_drive_k326;
          WL_PUSHN(5);
        } else {
          u64 _t_15 = task_node(e, FID_Gpu_drive_k326, WL_CONT, WL_IDX, 1);
          e.mem[_t_15 + 0] = _f_32;
          e.mem[_t_15 + 1] = _f_33;
          e.mem[_t_15 + 2] = _f_34;
          e.mem[_t_15 + 3] = _d_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k326, _t_15);
          WL_IDX = 4;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_exec)) {
          u64 _t_16 = task_node(e, FID_Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_16 + 0] = _f_32;
          e.mem[_t_16 + 1] = _d_0;
          e.mem[_t_16 + 2] = 0;
          return term_tsk(FID_Telomare_exec, _t_16);
        }
        r0 = _f_32;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_Telomare_exec);
      } else {
        _f_32 = term_keep(e, _f_32, 1);
        _f_33 = term_keep(e, _f_33, 1);
        u64 _nd_13 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_13 + 0] = rfc_seal(e, _f_32);
        e.mem[_nd_13 + 1] = rfc_seal(e, _f_33);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_32;
          STK(1) = _f_33;
          STK(2) = _m_0;
          STK(3) = FID_Gpu_drive_k327;
          WL_PUSHN(4);
        } else {
          u64 _t_18 = task_node(e, FID_Gpu_drive_k327, WL_CONT, WL_IDX, 1);
          e.mem[_t_18 + 0] = _f_32;
          e.mem[_t_18 + 1] = _f_33;
          e.mem[_t_18 + 2] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k327, _t_18);
          WL_IDX = 3;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_19 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_19 + 0] = term_ctr(CID_Telomare_Tst, _nd_13);
          e.mem[_t_19 + 1] = _m_0;
          e.mem[_t_19 + 2] = _d_0;
          e.mem[_t_19 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_19);
        }
        r0 = term_ctr(CID_Telomare_Tst, _nd_13);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Sel) {
      Term _fb_8[2];
      u64 _sp_8 = ctr_take(e, _f_0, 2, _fb_8);
      Term _f_42 = _fb_8[0];
      Term _f_43 = _fb_8[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        Term _fb_9[1];
        u64 _sp_9 = ctr_take(e, _m_0, 1, _fb_9);
        Term _f_44 = _fb_9[0];
        u32 _v_11 = 0;
        Term _o_11[1];
        if (spin_15(e, _o_11, _f_42, _d_0) == 0) {
          return 0;
        }
        _v_11 = (u32)_o_11[0];
        spare_free(e, cls_fit(1), _sp_9);
        spare_free(e, cls_fit(2), _sp_8);
        r0 = _f_43;
        r1 = _f_44;
        r2 = _d_0;
        r3 = _v_11;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_drive);
      } else {
        _f_42 = term_keep(e, _f_42, 1);
        _f_43 = term_keep(e, _f_43, 1);
        u64 _nd_16 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_16 + 0] = rfc_seal(e, _f_42);
        e.mem[_nd_16 + 1] = rfc_seal(e, _f_43);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_42;
          STK(1) = _f_43;
          STK(2) = _m_0;
          STK(3) = FID_Gpu_drive_k329;
          WL_PUSHN(4);
        } else {
          u64 _t_21 = task_node(e, FID_Gpu_drive_k329, WL_CONT, WL_IDX, 1);
          e.mem[_t_21 + 0] = _f_42;
          e.mem[_t_21 + 1] = _f_43;
          e.mem[_t_21 + 2] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k329, _t_21);
          WL_IDX = 3;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_22 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_22 + 0] = term_ctr(CID_Telomare_Sel, _nd_16);
          e.mem[_t_22 + 1] = _m_0;
          e.mem[_t_22 + 2] = _d_0;
          e.mem[_t_22 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_22);
        }
        r0 = term_ctr(CID_Telomare_Sel, _nd_16);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Alt) {
      Term _fb_10[2];
      u64 _sp_10 = ctr_take(e, _f_0, 2, _fb_10);
      Term _f_49 = _fb_10[0];
      Term _f_50 = _fb_10[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        Term _fb_11[2];
        u64 _sp_11 = ctr_take(e, _m_0, 2, _fb_11);
        Term _f_51 = _fb_11[0];
        Term _f_52 = _fb_11[1];
        if (_c_0 == 1) {
          term_sink(e, _f_50);
          term_sink(e, _f_52);
          spare_free(e, cls_fit(2), _sp_11);
          spare_free(e, cls_fit(2), _sp_10);
          r0 = _f_49;
          r1 = _f_51;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_drive);
        } else {
          term_sink(e, _f_49);
          term_sink(e, _f_51);
          spare_free(e, cls_fit(2), _sp_11);
          spare_free(e, cls_fit(2), _sp_10);
          r0 = _f_50;
          r1 = _f_52;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_drive);
        }
      } else {
        _f_49 = term_keep(e, _f_49, 1);
        _f_50 = term_keep(e, _f_50, 1);
        u64 _nd_19 = _sp_10 >= HEAP_OFF ? _sp_10 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_19 + 0] = rfc_seal(e, _f_49);
        e.mem[_nd_19 + 1] = rfc_seal(e, _f_50);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_49;
          STK(1) = _f_50;
          STK(2) = _m_0;
          STK(3) = FID_Gpu_drive_k331;
          WL_PUSHN(4);
        } else {
          u64 _t_24 = task_node(e, FID_Gpu_drive_k331, WL_CONT, WL_IDX, 1);
          e.mem[_t_24 + 0] = _f_49;
          e.mem[_t_24 + 1] = _f_50;
          e.mem[_t_24 + 2] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k331, _t_24);
          WL_IDX = 3;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_25 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_25 + 0] = term_ctr(CID_Telomare_Alt, _nd_19);
          e.mem[_t_25 + 1] = _m_0;
          e.mem[_t_25 + 2] = _d_0;
          e.mem[_t_25 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_25);
        }
        r0 = term_ctr(CID_Telomare_Alt, _nd_19);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Opt) {
      Term _fb_12[1];
      u64 _sp_12 = ctr_take(e, _f_0, 1, _fb_12);
      Term _f_57 = _fb_12[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        Term _fb_13[1];
        u64 _sp_13 = ctr_take(e, _m_0, 1, _fb_13);
        Term _f_58 = _fb_13[0];
        if (_c_0 == 1) {
          spare_free(e, cls_fit(1), _sp_13);
          spare_free(e, cls_fit(1), _sp_12);
          r0 = _f_57;
          r1 = _f_58;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_drive);
        } else {
          term_sink(e, _f_57);
          term_sink(e, _f_58);
          u64 _nd_22 = heap_alloc(e, cls_fit(1));
          e.mem[_nd_22 + 0] = _d_0;
          spare_free(e, cls_fit(1), _sp_13);
          spare_free(e, cls_fit(1), _sp_12);
          r0 = term_clo(FID_Gpu_drive_c333, _nd_22);
          WL_RETN(1);
        }
      } else {
        _f_57 = term_keep(e, _f_57, 1);
        u64 _nd_23 = _sp_12 >= HEAP_OFF ? _sp_12 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_23 + 0] = rfc_seal(e, _f_57);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_57;
          STK(1) = _m_0;
          STK(2) = FID_Gpu_drive_k334;
          WL_PUSHN(3);
        } else {
          u64 _t_28 = task_node(e, FID_Gpu_drive_k334, WL_CONT, WL_IDX, 1);
          e.mem[_t_28 + 0] = _f_57;
          e.mem[_t_28 + 1] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k334, _t_28);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_29 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_29 + 0] = term_ctr(CID_Telomare_Opt, _nd_23);
          e.mem[_t_29 + 1] = _m_0;
          e.mem[_t_29 + 2] = _d_0;
          e.mem[_t_29 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_29);
        }
        r0 = term_ctr(CID_Telomare_Opt, _nd_23);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Opn) {
      Term _fb_14[1];
      u64 _sp_14 = ctr_take(e, _f_0, 1, _fb_14);
      Term _f_61 = _fb_14[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        Term _fb_15[1];
        u64 _sp_15 = ctr_take(e, _m_0, 1, _fb_15);
        Term _f_62 = _fb_15[0];
        if (_c_0 == 1) {
          term_sink(e, _f_61);
          term_sink(e, _f_62);
          u64 _nd_26 = heap_alloc(e, cls_fit(1));
          e.mem[_nd_26 + 0] = _d_0;
          spare_free(e, cls_fit(1), _sp_15);
          spare_free(e, cls_fit(1), _sp_14);
          r0 = term_clo(FID_Gpu_drive_c336, _nd_26);
          WL_RETN(1);
        } else {
          spare_free(e, cls_fit(1), _sp_15);
          spare_free(e, cls_fit(1), _sp_14);
          r0 = _f_61;
          r1 = _f_62;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_Gpu_drive);
        }
      } else {
        _f_61 = term_keep(e, _f_61, 1);
        u64 _nd_27 = _sp_14 >= HEAP_OFF ? _sp_14 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_27 + 0] = rfc_seal(e, _f_61);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_61;
          STK(1) = _m_0;
          STK(2) = FID_Gpu_drive_k337;
          WL_PUSHN(3);
        } else {
          u64 _t_32 = task_node(e, FID_Gpu_drive_k337, WL_CONT, WL_IDX, 1);
          e.mem[_t_32 + 0] = _f_61;
          e.mem[_t_32 + 1] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k337, _t_32);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_33 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_33 + 0] = term_ctr(CID_Telomare_Opn, _nd_27);
          e.mem[_t_33 + 1] = _m_0;
          e.mem[_t_33 + 2] = _d_0;
          e.mem[_t_33 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_33);
        }
        r0 = term_ctr(CID_Telomare_Opn, _nd_27);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_KR) {
      Term _fb_16[1];
      u64 _sp_16 = ctr_take(e, _f_0, 1, _fb_16);
      Term _f_65 = _fb_16[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        Term _fb_17[1];
        u64 _sp_17 = ctr_take(e, _m_0, 1, _fb_17);
        Term _f_66 = _fb_17[0];
        spare_free(e, cls_fit(1), _sp_17);
        spare_free(e, cls_fit(1), _sp_16);
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_Gpu_drive_k339;
          WL_PUSHN(1);
        } else {
          u64 _t_35 = task_node(e, FID_Gpu_drive_k339, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_Gpu_drive_k339, _t_35);
          WL_IDX = 0;
        }
        r0 = _f_65;
        r1 = _f_66;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_drive);
      } else {
        _f_65 = term_keep(e, _f_65, 1);
        u64 _nd_33 = _sp_16 >= HEAP_OFF ? _sp_16 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_33 + 0] = rfc_seal(e, _f_65);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_65;
          STK(1) = _m_0;
          STK(2) = FID_Gpu_drive_k343;
          WL_PUSHN(3);
        } else {
          u64 _t_38 = task_node(e, FID_Gpu_drive_k343, WL_CONT, WL_IDX, 1);
          e.mem[_t_38 + 0] = _f_65;
          e.mem[_t_38 + 1] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k343, _t_38);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_39 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_39 + 0] = term_ctr(CID_Telomare_KR, _nd_33);
          e.mem[_t_39 + 1] = _m_0;
          e.mem[_t_39 + 2] = _d_0;
          e.mem[_t_39 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_39);
        }
        r0 = term_ctr(CID_Telomare_KR, _nd_33);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_KL) {
      Term _fb_18[1];
      u64 _sp_18 = ctr_take(e, _f_0, 1, _fb_18);
      Term _f_69 = _fb_18[0];
      if (term_aux(_m_0) == CID_Telomare_PWalk1) {
        Term _fb_19[1];
        u64 _sp_19 = ctr_take(e, _m_0, 1, _fb_19);
        Term _f_70 = _fb_19[0];
        spare_free(e, cls_fit(1), _sp_19);
        spare_free(e, cls_fit(1), _sp_18);
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_Gpu_drive_k345;
          WL_PUSHN(1);
        } else {
          u64 _t_41 = task_node(e, FID_Gpu_drive_k345, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_Gpu_drive_k345, _t_41);
          WL_IDX = 0;
        }
        r0 = _f_69;
        r1 = _f_70;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_Gpu_drive);
      } else {
        _f_69 = term_keep(e, _f_69, 1);
        u64 _nd_39 = _sp_18 >= HEAP_OFF ? _sp_18 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_39 + 0] = rfc_seal(e, _f_69);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_69;
          STK(1) = _m_0;
          STK(2) = FID_Gpu_drive_k349;
          WL_PUSHN(3);
        } else {
          u64 _t_44 = task_node(e, FID_Gpu_drive_k349, WL_CONT, WL_IDX, 1);
          e.mem[_t_44 + 0] = _f_69;
          e.mem[_t_44 + 1] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k349, _t_44);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_45 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_45 + 0] = term_ctr(CID_Telomare_KL, _nd_39);
          e.mem[_t_45 + 1] = _m_0;
          e.mem[_t_45 + 2] = _d_0;
          e.mem[_t_45 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_45);
        }
        r0 = term_ctr(CID_Telomare_KL, _nd_39);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Dup) {
      Term _fb_20[2];
      u64 _sp_20 = ctr_take(e, _f_0, 2, _fb_20);
      Term _f_73 = _fb_20[0];
      Term _f_74 = _fb_20[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        Term _fb_21[2];
        u64 _sp_21 = ctr_take(e, _m_0, 2, _fb_21);
        Term _f_75 = _fb_21[0];
        Term _f_76 = _fb_21[1];
        u64 _nd_42 = _sp_20 >= HEAP_OFF ? _sp_20 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_42 + 0] = rfc_seal(e, _f_73);
        e.mem[_nd_42 + 1] = rfc_seal(e, _f_74);
        u64 _nd_43 = _sp_21 >= HEAP_OFF ? _sp_21 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_43 + 0] = rfc_seal(e, _f_75);
        e.mem[_nd_43 + 1] = rfc_seal(e, _f_76);
        if (!DEVICE && !seq && fid_nofk(FID_Gpu_fork)) {
          u64 _t_47 = task_node(e, FID_Gpu_fork, WL_CONT, WL_IDX, 0);
          e.mem[_t_47 + 0] = term_ctr(CID_Telomare_Dup, _nd_42);
          e.mem[_t_47 + 1] = term_ctr(CID_Telomare_PWalk2, _nd_43);
          e.mem[_t_47 + 2] = _d_0;
          e.mem[_t_47 + 3] = _c_0;
          return term_tsk(FID_Gpu_fork, _t_47);
        }
        r0 = term_ctr(CID_Telomare_Dup, _nd_42);
        r1 = term_ctr(CID_Telomare_PWalk2, _nd_43);
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Gpu_fork);
      } else if (term_aux(_m_0) == CID_Telomare_PFork) {
        Term _fb_22[2];
        u64 _sp_22 = ctr_take(e, _m_0, 2, _fb_22);
        Term _f_77 = _fb_22[0];
        Term _f_78 = _fb_22[1];
        u64 _nd_44 = _sp_20 >= HEAP_OFF ? _sp_20 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_44 + 0] = rfc_seal(e, _f_73);
        e.mem[_nd_44 + 1] = rfc_seal(e, _f_74);
        u64 _nd_45 = _sp_22 >= HEAP_OFF ? _sp_22 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_45 + 0] = rfc_seal(e, _f_77);
        e.mem[_nd_45 + 1] = rfc_seal(e, _f_78);
        if (!DEVICE && !seq && fid_nofk(FID_Gpu_fork)) {
          u64 _t_48 = task_node(e, FID_Gpu_fork, WL_CONT, WL_IDX, 0);
          e.mem[_t_48 + 0] = term_ctr(CID_Telomare_Dup, _nd_44);
          e.mem[_t_48 + 1] = term_ctr(CID_Telomare_PFork, _nd_45);
          e.mem[_t_48 + 2] = _d_0;
          e.mem[_t_48 + 3] = _c_0;
          return term_tsk(FID_Gpu_fork, _t_48);
        }
        r0 = term_ctr(CID_Telomare_Dup, _nd_44);
        r1 = term_ctr(CID_Telomare_PFork, _nd_45);
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Gpu_fork);
      } else {
        _f_73 = term_keep(e, _f_73, 1);
        _f_74 = term_keep(e, _f_74, 1);
        u64 _nd_46 = _sp_20 >= HEAP_OFF ? _sp_20 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_46 + 0] = rfc_seal(e, _f_73);
        e.mem[_nd_46 + 1] = rfc_seal(e, _f_74);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_73;
          STK(1) = _f_74;
          STK(2) = _m_0;
          STK(3) = FID_Gpu_drive_k351;
          WL_PUSHN(4);
        } else {
          u64 _t_49 = task_node(e, FID_Gpu_drive_k351, WL_CONT, WL_IDX, 1);
          e.mem[_t_49 + 0] = _f_73;
          e.mem[_t_49 + 1] = _f_74;
          e.mem[_t_49 + 2] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k351, _t_49);
          WL_IDX = 3;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_50 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_50 + 0] = term_ctr(CID_Telomare_Dup, _nd_46);
          e.mem[_t_50 + 1] = _m_0;
          e.mem[_t_50 + 2] = _d_0;
          e.mem[_t_50 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_50);
        }
        r0 = term_ctr(CID_Telomare_Dup, _nd_46);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Par) {
      Term _fb_23[2];
      u64 _sp_23 = ctr_take(e, _f_0, 2, _fb_23);
      Term _f_83 = _fb_23[0];
      Term _f_84 = _fb_23[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        Term _fb_24[2];
        u64 _sp_24 = ctr_take(e, _m_0, 2, _fb_24);
        Term _f_85 = _fb_24[0];
        Term _f_86 = _fb_24[1];
        u64 _nd_49 = _sp_23 >= HEAP_OFF ? _sp_23 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_49 + 0] = rfc_seal(e, _f_83);
        e.mem[_nd_49 + 1] = rfc_seal(e, _f_84);
        u64 _nd_50 = _sp_24 >= HEAP_OFF ? _sp_24 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_50 + 0] = rfc_seal(e, _f_85);
        e.mem[_nd_50 + 1] = rfc_seal(e, _f_86);
        if (!DEVICE && !seq && fid_nofk(FID_Gpu_fork)) {
          u64 _t_52 = task_node(e, FID_Gpu_fork, WL_CONT, WL_IDX, 0);
          e.mem[_t_52 + 0] = term_ctr(CID_Telomare_Par, _nd_49);
          e.mem[_t_52 + 1] = term_ctr(CID_Telomare_PWalk2, _nd_50);
          e.mem[_t_52 + 2] = _d_0;
          e.mem[_t_52 + 3] = _c_0;
          return term_tsk(FID_Gpu_fork, _t_52);
        }
        r0 = term_ctr(CID_Telomare_Par, _nd_49);
        r1 = term_ctr(CID_Telomare_PWalk2, _nd_50);
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Gpu_fork);
      } else if (term_aux(_m_0) == CID_Telomare_PFork) {
        Term _fb_25[2];
        u64 _sp_25 = ctr_take(e, _m_0, 2, _fb_25);
        Term _f_87 = _fb_25[0];
        Term _f_88 = _fb_25[1];
        u64 _nd_51 = _sp_23 >= HEAP_OFF ? _sp_23 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_51 + 0] = rfc_seal(e, _f_83);
        e.mem[_nd_51 + 1] = rfc_seal(e, _f_84);
        u64 _nd_52 = _sp_25 >= HEAP_OFF ? _sp_25 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_52 + 0] = rfc_seal(e, _f_87);
        e.mem[_nd_52 + 1] = rfc_seal(e, _f_88);
        if (!DEVICE && !seq && fid_nofk(FID_Gpu_fork)) {
          u64 _t_53 = task_node(e, FID_Gpu_fork, WL_CONT, WL_IDX, 0);
          e.mem[_t_53 + 0] = term_ctr(CID_Telomare_Par, _nd_51);
          e.mem[_t_53 + 1] = term_ctr(CID_Telomare_PFork, _nd_52);
          e.mem[_t_53 + 2] = _d_0;
          e.mem[_t_53 + 3] = _c_0;
          return term_tsk(FID_Gpu_fork, _t_53);
        }
        r0 = term_ctr(CID_Telomare_Par, _nd_51);
        r1 = term_ctr(CID_Telomare_PFork, _nd_52);
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Gpu_fork);
      } else {
        _f_83 = term_keep(e, _f_83, 1);
        _f_84 = term_keep(e, _f_84, 1);
        u64 _nd_53 = _sp_23 >= HEAP_OFF ? _sp_23 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_53 + 0] = rfc_seal(e, _f_83);
        e.mem[_nd_53 + 1] = rfc_seal(e, _f_84);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_83;
          STK(1) = _f_84;
          STK(2) = _m_0;
          STK(3) = FID_Gpu_drive_k353;
          WL_PUSHN(4);
        } else {
          u64 _t_54 = task_node(e, FID_Gpu_drive_k353, WL_CONT, WL_IDX, 1);
          e.mem[_t_54 + 0] = _f_83;
          e.mem[_t_54 + 1] = _f_84;
          e.mem[_t_54 + 2] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k353, _t_54);
          WL_IDX = 3;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_55 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_55 + 0] = term_ctr(CID_Telomare_Par, _nd_53);
          e.mem[_t_55 + 1] = _m_0;
          e.mem[_t_55 + 2] = _d_0;
          e.mem[_t_55 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_55);
        }
        r0 = term_ctr(CID_Telomare_Par, _nd_53);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else if (term_aux(_f_0) == CID_Telomare_Swp) {
      Term _fb_26[2];
      u64 _sp_26 = ctr_take(e, _f_0, 2, _fb_26);
      Term _f_93 = _fb_26[0];
      Term _f_94 = _fb_26[1];
      if (term_aux(_m_0) == CID_Telomare_PWalk2) {
        Term _fb_27[2];
        u64 _sp_27 = ctr_take(e, _m_0, 2, _fb_27);
        Term _f_95 = _fb_27[0];
        Term _f_96 = _fb_27[1];
        u64 _nd_56 = _sp_26 >= HEAP_OFF ? _sp_26 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_56 + 0] = rfc_seal(e, _f_93);
        e.mem[_nd_56 + 1] = rfc_seal(e, _f_94);
        u64 _nd_57 = _sp_27 >= HEAP_OFF ? _sp_27 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_57 + 0] = rfc_seal(e, _f_95);
        e.mem[_nd_57 + 1] = rfc_seal(e, _f_96);
        if (!DEVICE && !seq && fid_nofk(FID_Gpu_fork)) {
          u64 _t_57 = task_node(e, FID_Gpu_fork, WL_CONT, WL_IDX, 0);
          e.mem[_t_57 + 0] = term_ctr(CID_Telomare_Swp, _nd_56);
          e.mem[_t_57 + 1] = term_ctr(CID_Telomare_PWalk2, _nd_57);
          e.mem[_t_57 + 2] = _d_0;
          e.mem[_t_57 + 3] = _c_0;
          return term_tsk(FID_Gpu_fork, _t_57);
        }
        r0 = term_ctr(CID_Telomare_Swp, _nd_56);
        r1 = term_ctr(CID_Telomare_PWalk2, _nd_57);
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Gpu_fork);
      } else if (term_aux(_m_0) == CID_Telomare_PFork) {
        Term _fb_28[2];
        u64 _sp_28 = ctr_take(e, _m_0, 2, _fb_28);
        Term _f_97 = _fb_28[0];
        Term _f_98 = _fb_28[1];
        u64 _nd_58 = _sp_26 >= HEAP_OFF ? _sp_26 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_58 + 0] = rfc_seal(e, _f_93);
        e.mem[_nd_58 + 1] = rfc_seal(e, _f_94);
        u64 _nd_59 = _sp_28 >= HEAP_OFF ? _sp_28 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_59 + 0] = rfc_seal(e, _f_97);
        e.mem[_nd_59 + 1] = rfc_seal(e, _f_98);
        if (!DEVICE && !seq && fid_nofk(FID_Gpu_fork)) {
          u64 _t_58 = task_node(e, FID_Gpu_fork, WL_CONT, WL_IDX, 0);
          e.mem[_t_58 + 0] = term_ctr(CID_Telomare_Swp, _nd_58);
          e.mem[_t_58 + 1] = term_ctr(CID_Telomare_PFork, _nd_59);
          e.mem[_t_58 + 2] = _d_0;
          e.mem[_t_58 + 3] = _c_0;
          return term_tsk(FID_Gpu_fork, _t_58);
        }
        r0 = term_ctr(CID_Telomare_Swp, _nd_58);
        r1 = term_ctr(CID_Telomare_PFork, _nd_59);
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Gpu_fork);
      } else {
        _f_93 = term_keep(e, _f_93, 1);
        _f_94 = term_keep(e, _f_94, 1);
        u64 _nd_60 = _sp_26 >= HEAP_OFF ? _sp_26 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_60 + 0] = rfc_seal(e, _f_93);
        e.mem[_nd_60 + 1] = rfc_seal(e, _f_94);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_93;
          STK(1) = _f_94;
          STK(2) = _m_0;
          STK(3) = FID_Gpu_drive_k355;
          WL_PUSHN(4);
        } else {
          u64 _t_59 = task_node(e, FID_Gpu_drive_k355, WL_CONT, WL_IDX, 1);
          e.mem[_t_59 + 0] = _f_93;
          e.mem[_t_59 + 1] = _f_94;
          e.mem[_t_59 + 2] = _m_0;
          WL_CONT = term_tsk(FID_Gpu_drive_k355, _t_59);
          WL_IDX = 3;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
          u64 _t_60 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
          e.mem[_t_60 + 0] = term_ctr(CID_Telomare_Swp, _nd_60);
          e.mem[_t_60 + 1] = _m_0;
          e.mem[_t_60 + 2] = _d_0;
          e.mem[_t_60 + 3] = _c_0;
          return term_tsk(FID_Telomare_pexec, _t_60);
        }
        r0 = term_ctr(CID_Telomare_Swp, _nd_60);
        r1 = _m_0;
        r2 = _d_0;
        r3 = _c_0;
        WL_JMP(FID_Telomare_pexec);
      }
    } else {
      _f_0 = term_keep(e, _f_0, 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_0;
        STK(1) = _m_0;
        STK(2) = FID_Gpu_drive_k357;
        WL_PUSHN(3);
      } else {
        u64 _t_62 = task_node(e, FID_Gpu_drive_k357, WL_CONT, WL_IDX, 1);
        e.mem[_t_62 + 0] = _f_0;
        e.mem[_t_62 + 1] = _m_0;
        WL_CONT = term_tsk(FID_Gpu_drive_k357, _t_62);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_pexec)) {
        u64 _t_63 = task_node(e, FID_Telomare_pexec, WL_CONT, WL_IDX, 0);
        e.mem[_t_63 + 0] = _f_0;
        e.mem[_t_63 + 1] = _m_0;
        e.mem[_t_63 + 2] = _d_0;
        e.mem[_t_63 + 3] = _c_0;
        return term_tsk(FID_Telomare_pexec, _t_63);
      }
      r0 = _f_0;
      r1 = _m_0;
      r2 = _d_0;
      r3 = _c_0;
      WL_JMP(FID_Telomare_pexec);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k314)
    WL_POPN(2);
    Term _f_5 = STK(0);
    Term _f_6 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_0 + 0] = _f_5;
    e.mem[_nd_0 + 1] = _f_6;
    e.mem[_nd_0 + 2] = _h_0;
    r0 = term_clo(FID_Gpu_drive_c315, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c315)
    Term _f_7 = r0;
    Term _f_8 = r1;
    Term _h_1 = r2;
    Term _x_0 = r3;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = _f_7;
    e.mem[_nd_1 + 1] = _f_8;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_2 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _h_1;
      e.mem[_t_2 + 1] = term_clo(FID_Gpu_drive_c316, _nd_1);
      e.mem[_t_2 + 2] = _x_0;
      return term_tsk(FID_IO_bind, _t_2);
    }
    r0 = _h_1;
    r1 = term_clo(FID_Gpu_drive_c316, _nd_1);
    r2 = _x_0;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c316)
    Term _f_9 = r0;
    Term _f_10 = r1;
    Term _x_1 = r2;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_drive)) {
      u64 _t_1 = task_node(e, FID_Gpu_drive, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _f_9;
      e.mem[_t_1 + 1] = _f_10;
      e.mem[_t_1 + 2] = _x_1;
      e.mem[_t_1 + 3] = 0;
      return term_tsk(FID_Gpu_drive, _t_1);
    }
    r0 = _f_9;
    r1 = _f_10;
    r2 = _x_1;
    r3 = 0;
    WL_JMP(FID_Gpu_drive);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k317)
    WL_POPN(3);
    Term _f_11 = STK(0);
    Term _f_12 = STK(1);
    Term _m_1 = STK(2);
    Term _h_2 = r0;
    WL_OPEN
    u64 _nd_3 = heap_alloc(e, cls_fit(4));
    e.mem[_nd_3 + 0] = _f_11;
    e.mem[_nd_3 + 1] = _f_12;
    e.mem[_nd_3 + 2] = _m_1;
    e.mem[_nd_3 + 3] = _h_2;
    r0 = term_clo(FID_Gpu_drive_c318, _nd_3);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c318)
    Term _f_13 = r0;
    Term _f_14 = r1;
    Term _m_2 = r2;
    Term _h_3 = r3;
    Term _x_2 = r4;
    WL_OPEN
    Term _v_0 = 0;
    Term _v_1 = 0;
    u64 _nd_4 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_4 + 0] = rfc_seal(e, _f_13);
    e.mem[_nd_4 + 1] = rfc_seal(e, _f_14);
    Term _o_0[1];
    if (spin_4(e, _o_0, _h_3, term_ctr(CID_Telomare_Seq, _nd_4)) == 0) {
      return 0;
    }
    _v_1 = _o_0[0];
    Term _o_1[1];
    if (spin_5(e, _o_1, _v_1, _m_2) == 0) {
      return 0;
    }
    _v_0 = _o_1[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_5 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _v_0;
      e.mem[_t_5 + 1] = _x_2;
      return term_tsk(FID_IO_pure, _t_5);
    }
    r0 = _v_0;
    r1 = _x_2;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k319)
    WL_POPN(2);
    Term _f_17 = STK(0);
    Term _f_18 = STK(1);
    Term _h_4 = r0;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_5 + 0] = _f_17;
    e.mem[_nd_5 + 1] = _f_18;
    e.mem[_nd_5 + 2] = _h_4;
    r0 = term_clo(FID_Gpu_drive_c320, _nd_5);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c320)
    Term _f_19 = r0;
    Term _f_20 = r1;
    Term _h_5 = r2;
    Term _x_3 = r3;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_6 + 0] = _f_19;
    e.mem[_nd_6 + 1] = _f_20;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_8 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _h_5;
      e.mem[_t_8 + 1] = term_clo(FID_Gpu_drive_c321, _nd_6);
      e.mem[_t_8 + 2] = _x_3;
      return term_tsk(FID_IO_bind, _t_8);
    }
    r0 = _h_5;
    r1 = term_clo(FID_Gpu_drive_c321, _nd_6);
    r2 = _x_3;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c321)
    Term _f_21 = r0;
    Term _f_22 = r1;
    Term _x_4 = r2;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_drive)) {
      u64 _t_7 = task_node(e, FID_Gpu_drive, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _f_21;
      e.mem[_t_7 + 1] = _f_22;
      e.mem[_t_7 + 2] = _x_4;
      e.mem[_t_7 + 3] = 0;
      return term_tsk(FID_Gpu_drive, _t_7);
    }
    r0 = _f_21;
    r1 = _f_22;
    r2 = _x_4;
    r3 = 0;
    WL_JMP(FID_Gpu_drive);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k322)
    WL_POPN(2);
    Term _f_23 = STK(0);
    Term _m_3 = STK(1);
    Term _h_6 = r0;
    WL_OPEN
    u64 _nd_8 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_8 + 0] = _f_23;
    e.mem[_nd_8 + 1] = _m_3;
    e.mem[_nd_8 + 2] = _h_6;
    r0 = term_clo(FID_Gpu_drive_c323, _nd_8);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c323)
    Term _f_24 = r0;
    Term _m_4 = r1;
    Term _h_7 = r2;
    Term _x_5 = r3;
    WL_OPEN
    Term _v_2 = 0;
    Term _v_3 = 0;
    u64 _nd_9 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_9 + 0] = rfc_seal(e, _f_24);
    Term _o_2[1];
    if (spin_4(e, _o_2, _h_7, term_ctr(CID_Telomare_Rep, _nd_9)) == 0) {
      return 0;
    }
    _v_3 = _o_2[0];
    Term _o_3[1];
    if (spin_5(e, _o_3, _v_3, _m_4) == 0) {
      return 0;
    }
    _v_2 = _o_3[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_11 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_11 + 0] = _v_2;
      e.mem[_t_11 + 1] = _x_5;
      return term_tsk(FID_IO_pure, _t_11);
    }
    r0 = _v_2;
    r1 = _x_5;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k324)
    WL_POPN(3);
    Term _f_28 = STK(0);
    Term _f_29 = STK(1);
    Term _m_5 = STK(2);
    Term _h_8 = r0;
    WL_OPEN
    u64 _nd_11 = heap_alloc(e, cls_fit(4));
    e.mem[_nd_11 + 0] = _f_28;
    e.mem[_nd_11 + 1] = _f_29;
    e.mem[_nd_11 + 2] = _m_5;
    e.mem[_nd_11 + 3] = _h_8;
    r0 = term_clo(FID_Gpu_drive_c325, _nd_11);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c325)
    Term _f_30 = r0;
    Term _f_31 = r1;
    Term _m_6 = r2;
    Term _h_9 = r3;
    Term _x_6 = r4;
    WL_OPEN
    Term _v_5 = 0;
    Term _v_6 = 0;
    u64 _nd_12 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_12 + 0] = rfc_seal(e, _f_30);
    e.mem[_nd_12 + 1] = rfc_seal(e, _f_31);
    Term _o_5[1];
    if (spin_4(e, _o_5, _h_9, term_ctr(CID_Telomare_On, _nd_12)) == 0) {
      return 0;
    }
    _v_6 = _o_5[0];
    Term _o_6[1];
    if (spin_5(e, _o_6, _v_6, _m_6) == 0) {
      return 0;
    }
    _v_5 = _o_6[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_14 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_14 + 0] = _v_5;
      e.mem[_t_14 + 1] = _x_6;
      return term_tsk(FID_IO_pure, _t_14);
    }
    r0 = _v_5;
    r1 = _x_6;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k326)
    WL_POPN(4);
    Term _f_35 = STK(0);
    Term _f_36 = STK(1);
    Term _f_37 = STK(2);
    Term _d_1 = STK(3);
    Term _h_10 = r0;
    WL_OPEN
    u32 _v_7 = 0;
    Term _v_8 = 0;
    Term _o_7[1];
    if (spin_4(e, _o_7, _h_10, _f_35) == 0) {
      return 0;
    }
    _v_8 = _o_7[0];
    Term _o_8[1];
    if (spin_27(e, _o_8, _v_8) == 0) {
      return 0;
    }
    _v_7 = (u32)_o_8[0];
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_drive)) {
      u64 _t_17 = task_node(e, FID_Gpu_drive, WL_CONT, WL_IDX, 0);
      e.mem[_t_17 + 0] = _f_36;
      e.mem[_t_17 + 1] = _f_37;
      e.mem[_t_17 + 2] = _d_1;
      e.mem[_t_17 + 3] = _v_7;
      return term_tsk(FID_Gpu_drive, _t_17);
    }
    r0 = _f_36;
    r1 = _f_37;
    r2 = _d_1;
    r3 = _v_7;
    WL_JMP(FID_Gpu_drive);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k327)
    WL_POPN(3);
    Term _f_38 = STK(0);
    Term _f_39 = STK(1);
    Term _m_7 = STK(2);
    Term _h_11 = r0;
    WL_OPEN
    u64 _nd_14 = heap_alloc(e, cls_fit(4));
    e.mem[_nd_14 + 0] = _f_38;
    e.mem[_nd_14 + 1] = _f_39;
    e.mem[_nd_14 + 2] = _m_7;
    e.mem[_nd_14 + 3] = _h_11;
    r0 = term_clo(FID_Gpu_drive_c328, _nd_14);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c328)
    Term _f_40 = r0;
    Term _f_41 = r1;
    Term _m_8 = r2;
    Term _h_12 = r3;
    Term _x_7 = r4;
    WL_OPEN
    Term _v_9 = 0;
    Term _v_10 = 0;
    u64 _nd_15 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_15 + 0] = rfc_seal(e, _f_40);
    e.mem[_nd_15 + 1] = rfc_seal(e, _f_41);
    Term _o_9[1];
    if (spin_4(e, _o_9, _h_12, term_ctr(CID_Telomare_Tst, _nd_15)) == 0) {
      return 0;
    }
    _v_10 = _o_9[0];
    Term _o_10[1];
    if (spin_5(e, _o_10, _v_10, _m_8) == 0) {
      return 0;
    }
    _v_9 = _o_10[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_20 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = _v_9;
      e.mem[_t_20 + 1] = _x_7;
      return term_tsk(FID_IO_pure, _t_20);
    }
    r0 = _v_9;
    r1 = _x_7;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k329)
    WL_POPN(3);
    Term _f_45 = STK(0);
    Term _f_46 = STK(1);
    Term _m_9 = STK(2);
    Term _h_13 = r0;
    WL_OPEN
    u64 _nd_17 = heap_alloc(e, cls_fit(4));
    e.mem[_nd_17 + 0] = _f_45;
    e.mem[_nd_17 + 1] = _f_46;
    e.mem[_nd_17 + 2] = _m_9;
    e.mem[_nd_17 + 3] = _h_13;
    r0 = term_clo(FID_Gpu_drive_c330, _nd_17);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c330)
    Term _f_47 = r0;
    Term _f_48 = r1;
    Term _m_10 = r2;
    Term _h_14 = r3;
    Term _x_8 = r4;
    WL_OPEN
    Term _v_12 = 0;
    Term _v_13 = 0;
    u64 _nd_18 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_18 + 0] = rfc_seal(e, _f_47);
    e.mem[_nd_18 + 1] = rfc_seal(e, _f_48);
    Term _o_12[1];
    if (spin_4(e, _o_12, _h_14, term_ctr(CID_Telomare_Sel, _nd_18)) == 0) {
      return 0;
    }
    _v_13 = _o_12[0];
    Term _o_13[1];
    if (spin_5(e, _o_13, _v_13, _m_10) == 0) {
      return 0;
    }
    _v_12 = _o_13[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_23 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_23 + 0] = _v_12;
      e.mem[_t_23 + 1] = _x_8;
      return term_tsk(FID_IO_pure, _t_23);
    }
    r0 = _v_12;
    r1 = _x_8;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k331)
    WL_POPN(3);
    Term _f_53 = STK(0);
    Term _f_54 = STK(1);
    Term _m_11 = STK(2);
    Term _h_15 = r0;
    WL_OPEN
    u64 _nd_20 = heap_alloc(e, cls_fit(4));
    e.mem[_nd_20 + 0] = _f_53;
    e.mem[_nd_20 + 1] = _f_54;
    e.mem[_nd_20 + 2] = _m_11;
    e.mem[_nd_20 + 3] = _h_15;
    r0 = term_clo(FID_Gpu_drive_c332, _nd_20);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c332)
    Term _f_55 = r0;
    Term _f_56 = r1;
    Term _m_12 = r2;
    Term _h_16 = r3;
    Term _x_9 = r4;
    WL_OPEN
    Term _v_14 = 0;
    Term _v_15 = 0;
    u64 _nd_21 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_21 + 0] = rfc_seal(e, _f_55);
    e.mem[_nd_21 + 1] = rfc_seal(e, _f_56);
    Term _o_14[1];
    if (spin_4(e, _o_14, _h_16, term_ctr(CID_Telomare_Alt, _nd_21)) == 0) {
      return 0;
    }
    _v_15 = _o_14[0];
    Term _o_15[1];
    if (spin_5(e, _o_15, _v_15, _m_12) == 0) {
      return 0;
    }
    _v_14 = _o_15[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_26 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_26 + 0] = _v_14;
      e.mem[_t_26 + 1] = _x_9;
      return term_tsk(FID_IO_pure, _t_26);
    }
    r0 = _v_14;
    r1 = _x_9;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c333)
    Term _d_2 = r0;
    Term _x_10 = r1;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_27 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_27 + 0] = _d_2;
      e.mem[_t_27 + 1] = _x_10;
      return term_tsk(FID_IO_pure, _t_27);
    }
    r0 = _d_2;
    r1 = _x_10;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k334)
    WL_POPN(2);
    Term _f_59 = STK(0);
    Term _m_13 = STK(1);
    Term _h_17 = r0;
    WL_OPEN
    u64 _nd_24 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_24 + 0] = _f_59;
    e.mem[_nd_24 + 1] = _m_13;
    e.mem[_nd_24 + 2] = _h_17;
    r0 = term_clo(FID_Gpu_drive_c335, _nd_24);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c335)
    Term _f_60 = r0;
    Term _m_14 = r1;
    Term _h_18 = r2;
    Term _x_11 = r3;
    WL_OPEN
    Term _v_16 = 0;
    Term _v_17 = 0;
    u64 _nd_25 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_25 + 0] = rfc_seal(e, _f_60);
    Term _o_16[1];
    if (spin_4(e, _o_16, _h_18, term_ctr(CID_Telomare_Opt, _nd_25)) == 0) {
      return 0;
    }
    _v_17 = _o_16[0];
    Term _o_17[1];
    if (spin_5(e, _o_17, _v_17, _m_14) == 0) {
      return 0;
    }
    _v_16 = _o_17[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_30 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_30 + 0] = _v_16;
      e.mem[_t_30 + 1] = _x_11;
      return term_tsk(FID_IO_pure, _t_30);
    }
    r0 = _v_16;
    r1 = _x_11;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c336)
    Term _d_3 = r0;
    Term _x_12 = r1;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_31 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_31 + 0] = _d_3;
      e.mem[_t_31 + 1] = _x_12;
      return term_tsk(FID_IO_pure, _t_31);
    }
    r0 = _d_3;
    r1 = _x_12;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k337)
    WL_POPN(2);
    Term _f_63 = STK(0);
    Term _m_15 = STK(1);
    Term _h_19 = r0;
    WL_OPEN
    u64 _nd_28 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_28 + 0] = _f_63;
    e.mem[_nd_28 + 1] = _m_15;
    e.mem[_nd_28 + 2] = _h_19;
    r0 = term_clo(FID_Gpu_drive_c338, _nd_28);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c338)
    Term _f_64 = r0;
    Term _m_16 = r1;
    Term _h_20 = r2;
    Term _x_13 = r3;
    WL_OPEN
    Term _v_18 = 0;
    Term _v_19 = 0;
    u64 _nd_29 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_29 + 0] = rfc_seal(e, _f_64);
    Term _o_18[1];
    if (spin_4(e, _o_18, _h_20, term_ctr(CID_Telomare_Opn, _nd_29)) == 0) {
      return 0;
    }
    _v_19 = _o_18[0];
    Term _o_19[1];
    if (spin_5(e, _o_19, _v_19, _m_16) == 0) {
      return 0;
    }
    _v_18 = _o_19[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_34 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_34 + 0] = _v_18;
      e.mem[_t_34 + 1] = _x_13;
      return term_tsk(FID_IO_pure, _t_34);
    }
    r0 = _v_18;
    r1 = _x_13;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k339)
    Term _h_21 = r0;
    WL_OPEN
    u64 _nd_30 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_30 + 0] = _h_21;
    r0 = term_clo(FID_Gpu_drive_c340, _nd_30);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c340)
    Term _h_22 = r0;
    Term _x_14 = r1;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_37 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_37 + 0] = _h_22;
      e.mem[_t_37 + 1] = term_clo(FID_Gpu_drive_c341, 0);
      e.mem[_t_37 + 2] = _x_14;
      return term_tsk(FID_IO_bind, _t_37);
    }
    r0 = _h_22;
    r1 = term_clo(FID_Gpu_drive_c341, 0);
    r2 = _x_14;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c341)
    Term _x_15 = r0;
    WL_OPEN
    u64 _nd_31 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_31 + 0] = _x_15;
    r0 = term_clo(FID_Gpu_drive_c342, _nd_31);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c342)
    Term _x_17 = r0;
    Term _x_16 = r1;
    WL_OPEN
    u64 _nd_32 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_32 + 0] = rfc_seal(e, _x_17);
    e.mem[_nd_32 + 1] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_36 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_36 + 0] = term_ctr(CID____Spec_Pair, _nd_32);
      e.mem[_t_36 + 1] = _x_16;
      return term_tsk(FID_IO_pure, _t_36);
    }
    r0 = term_ctr(CID____Spec_Pair, _nd_32);
    r1 = _x_16;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k343)
    WL_POPN(2);
    Term _f_67 = STK(0);
    Term _m_17 = STK(1);
    Term _h_23 = r0;
    WL_OPEN
    u64 _nd_34 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_34 + 0] = _f_67;
    e.mem[_nd_34 + 1] = _m_17;
    e.mem[_nd_34 + 2] = _h_23;
    r0 = term_clo(FID_Gpu_drive_c344, _nd_34);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c344)
    Term _f_68 = r0;
    Term _m_18 = r1;
    Term _h_24 = r2;
    Term _x_18 = r3;
    WL_OPEN
    Term _v_20 = 0;
    Term _v_21 = 0;
    u64 _nd_35 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_35 + 0] = rfc_seal(e, _f_68);
    Term _o_20[1];
    if (spin_4(e, _o_20, _h_24, term_ctr(CID_Telomare_KR, _nd_35)) == 0) {
      return 0;
    }
    _v_21 = _o_20[0];
    Term _o_21[1];
    if (spin_5(e, _o_21, _v_21, _m_18) == 0) {
      return 0;
    }
    _v_20 = _o_21[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_40 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_40 + 0] = _v_20;
      e.mem[_t_40 + 1] = _x_18;
      return term_tsk(FID_IO_pure, _t_40);
    }
    r0 = _v_20;
    r1 = _x_18;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k345)
    Term _h_25 = r0;
    WL_OPEN
    u64 _nd_36 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_36 + 0] = _h_25;
    r0 = term_clo(FID_Gpu_drive_c346, _nd_36);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c346)
    Term _h_26 = r0;
    Term _x_19 = r1;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_43 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_43 + 0] = _h_26;
      e.mem[_t_43 + 1] = term_clo(FID_Gpu_drive_c347, 0);
      e.mem[_t_43 + 2] = _x_19;
      return term_tsk(FID_IO_bind, _t_43);
    }
    r0 = _h_26;
    r1 = term_clo(FID_Gpu_drive_c347, 0);
    r2 = _x_19;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c347)
    Term _x_20 = r0;
    WL_OPEN
    u64 _nd_37 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_37 + 0] = _x_20;
    r0 = term_clo(FID_Gpu_drive_c348, _nd_37);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c348)
    Term _x_22 = r0;
    Term _x_21 = r1;
    WL_OPEN
    u64 _nd_38 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_38 + 0] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    e.mem[_nd_38 + 1] = rfc_seal(e, _x_22);
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_42 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_42 + 0] = term_ctr(CID____Spec_Pair, _nd_38);
      e.mem[_t_42 + 1] = _x_21;
      return term_tsk(FID_IO_pure, _t_42);
    }
    r0 = term_ctr(CID____Spec_Pair, _nd_38);
    r1 = _x_21;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k349)
    WL_POPN(2);
    Term _f_71 = STK(0);
    Term _m_19 = STK(1);
    Term _h_27 = r0;
    WL_OPEN
    u64 _nd_40 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_40 + 0] = _f_71;
    e.mem[_nd_40 + 1] = _m_19;
    e.mem[_nd_40 + 2] = _h_27;
    r0 = term_clo(FID_Gpu_drive_c350, _nd_40);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c350)
    Term _f_72 = r0;
    Term _m_20 = r1;
    Term _h_28 = r2;
    Term _x_23 = r3;
    WL_OPEN
    Term _v_22 = 0;
    Term _v_23 = 0;
    u64 _nd_41 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_41 + 0] = rfc_seal(e, _f_72);
    Term _o_22[1];
    if (spin_4(e, _o_22, _h_28, term_ctr(CID_Telomare_KL, _nd_41)) == 0) {
      return 0;
    }
    _v_23 = _o_22[0];
    Term _o_23[1];
    if (spin_5(e, _o_23, _v_23, _m_20) == 0) {
      return 0;
    }
    _v_22 = _o_23[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_46 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_46 + 0] = _v_22;
      e.mem[_t_46 + 1] = _x_23;
      return term_tsk(FID_IO_pure, _t_46);
    }
    r0 = _v_22;
    r1 = _x_23;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k351)
    WL_POPN(3);
    Term _f_79 = STK(0);
    Term _f_80 = STK(1);
    Term _m_21 = STK(2);
    Term _h_29 = r0;
    WL_OPEN
    u64 _nd_47 = heap_alloc(e, cls_fit(4));
    e.mem[_nd_47 + 0] = _f_79;
    e.mem[_nd_47 + 1] = _f_80;
    e.mem[_nd_47 + 2] = _m_21;
    e.mem[_nd_47 + 3] = _h_29;
    r0 = term_clo(FID_Gpu_drive_c352, _nd_47);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c352)
    Term _f_81 = r0;
    Term _f_82 = r1;
    Term _m_22 = r2;
    Term _h_30 = r3;
    Term _x_24 = r4;
    WL_OPEN
    Term _v_24 = 0;
    Term _v_25 = 0;
    u64 _nd_48 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_48 + 0] = rfc_seal(e, _f_81);
    e.mem[_nd_48 + 1] = rfc_seal(e, _f_82);
    Term _o_24[1];
    if (spin_4(e, _o_24, _h_30, term_ctr(CID_Telomare_Dup, _nd_48)) == 0) {
      return 0;
    }
    _v_25 = _o_24[0];
    Term _o_25[1];
    if (spin_5(e, _o_25, _v_25, _m_22) == 0) {
      return 0;
    }
    _v_24 = _o_25[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_51 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_51 + 0] = _v_24;
      e.mem[_t_51 + 1] = _x_24;
      return term_tsk(FID_IO_pure, _t_51);
    }
    r0 = _v_24;
    r1 = _x_24;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k353)
    WL_POPN(3);
    Term _f_89 = STK(0);
    Term _f_90 = STK(1);
    Term _m_23 = STK(2);
    Term _h_31 = r0;
    WL_OPEN
    u64 _nd_54 = heap_alloc(e, cls_fit(4));
    e.mem[_nd_54 + 0] = _f_89;
    e.mem[_nd_54 + 1] = _f_90;
    e.mem[_nd_54 + 2] = _m_23;
    e.mem[_nd_54 + 3] = _h_31;
    r0 = term_clo(FID_Gpu_drive_c354, _nd_54);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c354)
    Term _f_91 = r0;
    Term _f_92 = r1;
    Term _m_24 = r2;
    Term _h_32 = r3;
    Term _x_25 = r4;
    WL_OPEN
    Term _v_26 = 0;
    Term _v_27 = 0;
    u64 _nd_55 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_55 + 0] = rfc_seal(e, _f_91);
    e.mem[_nd_55 + 1] = rfc_seal(e, _f_92);
    Term _o_26[1];
    if (spin_4(e, _o_26, _h_32, term_ctr(CID_Telomare_Par, _nd_55)) == 0) {
      return 0;
    }
    _v_27 = _o_26[0];
    Term _o_27[1];
    if (spin_5(e, _o_27, _v_27, _m_24) == 0) {
      return 0;
    }
    _v_26 = _o_27[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_56 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_56 + 0] = _v_26;
      e.mem[_t_56 + 1] = _x_25;
      return term_tsk(FID_IO_pure, _t_56);
    }
    r0 = _v_26;
    r1 = _x_25;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k355)
    WL_POPN(3);
    Term _f_99 = STK(0);
    Term _f_100 = STK(1);
    Term _m_25 = STK(2);
    Term _h_33 = r0;
    WL_OPEN
    u64 _nd_61 = heap_alloc(e, cls_fit(4));
    e.mem[_nd_61 + 0] = _f_99;
    e.mem[_nd_61 + 1] = _f_100;
    e.mem[_nd_61 + 2] = _m_25;
    e.mem[_nd_61 + 3] = _h_33;
    r0 = term_clo(FID_Gpu_drive_c356, _nd_61);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c356)
    Term _f_101 = r0;
    Term _f_102 = r1;
    Term _m_26 = r2;
    Term _h_34 = r3;
    Term _x_26 = r4;
    WL_OPEN
    Term _v_28 = 0;
    Term _v_29 = 0;
    u64 _nd_62 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_62 + 0] = rfc_seal(e, _f_101);
    e.mem[_nd_62 + 1] = rfc_seal(e, _f_102);
    Term _o_28[1];
    if (spin_4(e, _o_28, _h_34, term_ctr(CID_Telomare_Swp, _nd_62)) == 0) {
      return 0;
    }
    _v_29 = _o_28[0];
    Term _o_29[1];
    if (spin_5(e, _o_29, _v_29, _m_26) == 0) {
      return 0;
    }
    _v_28 = _o_29[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_61 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_61 + 0] = _v_28;
      e.mem[_t_61 + 1] = _x_26;
      return term_tsk(FID_IO_pure, _t_61);
    }
    r0 = _v_28;
    r1 = _x_26;
    WL_JMP(FID_IO_pure);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_k357)
    WL_POPN(2);
    Term _f_103 = STK(0);
    Term _m_27 = STK(1);
    Term _h_35 = r0;
    WL_OPEN
    u64 _nd_63 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_63 + 0] = _f_103;
    e.mem[_nd_63 + 1] = _m_27;
    e.mem[_nd_63 + 2] = _h_35;
    r0 = term_clo(FID_Gpu_drive_c358, _nd_63);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_drive_c358)
    Term _f_104 = r0;
    Term _m_28 = r1;
    Term _h_36 = r2;
    Term _x_27 = r3;
    WL_OPEN
    Term _v_30 = 0;
    Term _v_31 = 0;
    Term _o_30[1];
    if (spin_4(e, _o_30, _h_36, _f_104) == 0) {
      return 0;
    }
    _v_31 = _o_30[0];
    Term _o_31[1];
    if (spin_5(e, _o_31, _v_31, _m_28) == 0) {
      return 0;
    }
    _v_30 = _o_31[0];
    if (!DEVICE && !seq && fid_nofk(FID_IO_pure)) {
      u64 _t_64 = task_node(e, FID_IO_pure, WL_CONT, WL_IDX, 0);
      e.mem[_t_64 + 0] = _v_30;
      e.mem[_t_64 + 1] = _x_27;
      return term_tsk(FID_IO_pure, _t_64);
    }
    r0 = _v_30;
    r1 = _x_27;
    WL_JMP(FID_IO_pure);
  }}
#endif

  WL_CASE(FID_Telomare_plan)
    Term _c_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_Telomare_plan_k360;
      WL_PUSHN(1);
    } else {
      u64 _t_0 = task_node(e, FID_Telomare_plan_k360, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_Telomare_plan_k360, _t_0);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_weigh)) {
      u64 _t_1 = task_node(e, FID_Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _c_0;
      return term_tsk(FID_Telomare_weigh, _t_1);
    }
    r0 = _c_0;
    WL_JMP(FID_Telomare_weigh);
  }}

  WL_CASE(FID_Telomare_plan_k360)
    u32 _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    Term _o_0[1];
    if (spin_47(e, _o_0, _h_0, _h_1) == 0) {
      return 0;
    }
    r0 = _o_0[0];
    WL_RETN(1);
  }}

#if !DEVICE
  WL_CASE(FID_Telomare_compile)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_Telomare_Same) {
      r0 = 0;
      r1 = term_pak(CID_Telomare_PEnd, 0);
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID_Telomare_Drop) {
      r0 = 1;
      r1 = 0;
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID_Telomare_Both) {
      u64 _sp_0 = term_loc(_f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _f_2 = e.mem[_sp_0 + 1];
      heap_free(e, cls_fit(2), _sp_0);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID_Telomare_compile_k362;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_Telomare_compile_k362, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID_Telomare_compile_k362, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_compile);
    } else if (term_aux(_f_0) == CID_Telomare_Left) {
      r0 = 0;
      r1 = term_ctr(CID_Telomare_PL, STAT_OFF + 0);
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID_Telomare_Right) {
      r0 = 0;
      r1 = term_ctr(CID_Telomare_PR, STAT_OFF + 0);
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID_Telomare_Then) {
      u64 _sp_1 = term_loc(_f_0);
      Term _f_4 = e.mem[_sp_1 + 0];
      Term _f_5 = e.mem[_sp_1 + 1];
      heap_free(e, cls_fit(2), _sp_1);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_Telomare_compile_k364;
        WL_PUSHN(2);
      } else {
        u64 _t_3 = task_node(e, FID_Telomare_compile_k364, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_5;
        WL_CONT = term_tsk(FID_Telomare_compile_k364, _t_3);
        WL_IDX = 1;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_compile);
    } else if (term_aux(_f_0) == CID_Telomare_If) {
      u64 _sp_2 = term_loc(_f_0);
      Term _f_7 = e.mem[_sp_2 + 0];
      Term _f_8 = e.mem[_sp_2 + 1];
      heap_free(e, cls_fit(2), _sp_2);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_8;
        STK(1) = FID_Telomare_compile_k368;
        WL_PUSHN(2);
      } else {
        u64 _t_10 = task_node(e, FID_Telomare_compile_k368, WL_CONT, WL_IDX, 1);
        e.mem[_t_10 + 0] = _f_8;
        WL_CONT = term_tsk(FID_Telomare_compile_k368, _t_10);
        WL_IDX = 1;
      }
      r0 = _f_7;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_compile);
    } else if (term_aux(_f_0) == CID_Telomare_Br) {
      u64 _sp_3 = term_loc(_f_0);
      Term _f_10 = e.mem[_sp_3 + 0];
      Term _f_11 = e.mem[_sp_3 + 1];
      heap_free(e, cls_fit(2), _sp_3);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_11;
        STK(1) = FID_Telomare_compile_k370;
        WL_PUSHN(2);
      } else {
        u64 _t_16 = task_node(e, FID_Telomare_compile_k370, WL_CONT, WL_IDX, 1);
        e.mem[_t_16 + 0] = _f_11;
        WL_CONT = term_tsk(FID_Telomare_compile_k370, _t_16);
        WL_IDX = 1;
      }
      r0 = _f_10;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_compile);
    } else {
      u64 _sp_4 = term_loc(_f_0);
      Term _f_13 = e.mem[_sp_4 + 0];
      heap_free(e, cls_fit(1), _sp_4);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_compile_k372;
        WL_PUSHN(1);
      } else {
        u64 _t_19 = task_node(e, FID_Telomare_compile_k372, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_compile_k372, _t_19);
        WL_IDX = 0;
      }
      r0 = _f_13;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_compile);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_compile_k362)
    WL_POPN(1);
    Term _f_3 = STK(0);
    u32 _h_0 = r0;
    Term _h_1 = r1;
    Term _h_2 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _h_0;
      STK(1) = _h_1;
      STK(2) = _h_2;
      STK(3) = FID_Telomare_compile_k363;
      WL_PUSHN(4);
    } else {
      u64 _t_1 = task_node(e, FID_Telomare_compile_k363, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      e.mem[_t_1 + 1] = _h_1;
      e.mem[_t_1 + 2] = _h_2;
      WL_CONT = term_tsk(FID_Telomare_compile_k363, _t_1);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_compile)) {
      u64 _t_2 = task_node(e, FID_Telomare_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID_Telomare_compile, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID_Telomare_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_compile_k363)
    WL_POPN(3);
    u32 _h_6 = STK(0);
    Term _h_7 = STK(1);
    Term _h_8 = STK(2);
    u32 _h_3 = r0;
    Term _h_4 = r1;
    Term _h_5 = r2;
    WL_OPEN
    Term _o_3[3];
    if (spin_48(e, _o_3, _h_6, _h_7, _h_8, _h_3, _h_4, _h_5) == 0) {
      return 0;
    }
    r0 = (u32)_o_3[0];
    r1 = _o_3[1];
    r2 = _o_3[2];
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_compile_k364)
    WL_POPN(1);
    Term _f_6 = STK(0);
    u32 _h_9 = r0;
    Term _h_10 = r1;
    Term _h_11 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _h_9;
      STK(1) = _h_10;
      STK(2) = _h_11;
      STK(3) = FID_Telomare_compile_k365;
      WL_PUSHN(4);
    } else {
      u64 _t_4 = task_node(e, FID_Telomare_compile_k365, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_9;
      e.mem[_t_4 + 1] = _h_10;
      e.mem[_t_4 + 2] = _h_11;
      WL_CONT = term_tsk(FID_Telomare_compile_k365, _t_4);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_compile)) {
      u64 _t_5 = task_node(e, FID_Telomare_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      return term_tsk(FID_Telomare_compile, _t_5);
    }
    r0 = _f_6;
    WL_JMP(FID_Telomare_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_compile_k365)
    WL_POPN(3);
    u32 _h_15 = STK(0);
    Term _h_16 = STK(1);
    Term _h_17 = STK(2);
    u32 _h_12 = r0;
    Term _h_13 = r1;
    Term _h_14 = r2;
    WL_OPEN
    if (_h_15 == 0) {
      if (_h_12 == 0) {
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_Telomare_compile_k366;
          WL_PUSHN(1);
        } else {
          u64 _t_6 = task_node(e, FID_Telomare_compile_k366, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_Telomare_compile_k366, _t_6);
          WL_IDX = 0;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_cat)) {
          u64 _t_7 = task_node(e, FID_Telomare_cat, WL_CONT, WL_IDX, 0);
          e.mem[_t_7 + 0] = _h_16;
          e.mem[_t_7 + 1] = _h_13;
          return term_tsk(FID_Telomare_cat, _t_7);
        }
        r0 = _h_16;
        r1 = _h_13;
        WL_JMP(FID_Telomare_cat);
      } else if (_h_12 == 1) {
        term_sink(e, _h_16);
        r0 = 1;
        r1 = 0;
        r2 = 0;
        WL_RETN(3);
      } else if (_h_12 == 2) {
        if (seq) {
          WL_ROOM(2);
          STK(0) = _h_14;
          STK(1) = FID_Telomare_compile_k367;
          WL_PUSHN(2);
        } else {
          u64 _t_8 = task_node(e, FID_Telomare_compile_k367, WL_CONT, WL_IDX, 1);
          e.mem[_t_8 + 0] = _h_14;
          WL_CONT = term_tsk(FID_Telomare_compile_k367, _t_8);
          WL_IDX = 1;
        }
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_cat)) {
          u64 _t_9 = task_node(e, FID_Telomare_cat, WL_CONT, WL_IDX, 0);
          e.mem[_t_9 + 0] = _h_16;
          e.mem[_t_9 + 1] = _h_13;
          return term_tsk(FID_Telomare_cat, _t_9);
        }
        r0 = _h_16;
        r1 = _h_13;
        WL_JMP(FID_Telomare_cat);
      } else if (_h_12 == 3) {
        u64 _nd_0 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_0 + 0] = rfc_seal(e, _h_13);
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_Telomare_Opt, _nd_0);
        WL_RETN(3);
      } else if (_h_12 == 4) {
        u64 _nd_1 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_1 + 0] = rfc_seal(e, _h_13);
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_Telomare_Opn, _nd_1);
        WL_RETN(3);
      } else if (_h_12 == 5) {
        u64 _nd_2 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_2 + 0] = rfc_seal(e, _h_14);
        u64 _nd_3 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_3 + 0] = rfc_seal(e, _h_13);
        e.mem[_nd_3 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_2));
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_Telomare_Sel, _nd_3);
        WL_RETN(3);
      } else if (_h_12 == 6) {
        u64 _nd_4 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_4 + 0] = rfc_seal(e, _h_14);
        u64 _nd_5 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_5 + 0] = rfc_seal(e, _h_13);
        e.mem[_nd_5 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_4));
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_Telomare_Sel, _nd_5);
        WL_RETN(3);
      } else if (_h_12 == 7) {
        u64 _nd_6 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_6 + 0] = rfc_seal(e, _h_14);
        u64 _nd_7 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_7 + 0] = rfc_seal(e, _h_13);
        e.mem[_nd_7 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_6));
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_Telomare_Tst, _nd_7);
        WL_RETN(3);
      } else if (_h_12 == 8) {
        u64 _nd_8 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_8 + 0] = rfc_seal(e, _h_14);
        u64 _nd_9 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_9 + 0] = rfc_seal(e, _h_13);
        e.mem[_nd_9 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_8));
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_Telomare_Tst, _nd_9);
        WL_RETN(3);
      } else {
        r0 = 2;
        r1 = _h_16;
        r2 = _h_13;
        WL_RETN(3);
      }
    } else if (_h_15 == 1) {
      Term _v_4 = 0;
      Term _o_4[1];
      if (spin_37(e, _o_4, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_4 = _o_4[0];
      u64 _nd_10 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_10 + 0] = rfc_seal(e, term_pak(CID_Telomare_Zap, 0));
      e.mem[_nd_10 + 1] = rfc_seal(e, _v_4);
      r0 = 9;
      r1 = term_ctr(CID_Telomare_Seq, _nd_10);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 2) {
      Term _v_5 = 0;
      Term _o_5[1];
      if (spin_37(e, _o_5, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_5 = _o_5[0];
      u64 _nd_11 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_11 + 0] = rfc_seal(e, _h_17);
      e.mem[_nd_11 + 1] = rfc_seal(e, _v_5);
      r0 = 2;
      r1 = _h_16;
      r2 = term_ctr(CID_Telomare_Seq, _nd_11);
      WL_RETN(3);
    } else if (_h_15 == 3) {
      u64 _nd_12 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_12 + 0] = rfc_seal(e, _h_16);
      Term _v_6 = 0;
      Term _o_6[1];
      if (spin_37(e, _o_6, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_6 = _o_6[0];
      u64 _nd_13 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_13 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_12));
      e.mem[_nd_13 + 1] = rfc_seal(e, _v_6);
      r0 = 9;
      r1 = term_ctr(CID_Telomare_Seq, _nd_13);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 4) {
      u64 _nd_14 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_14 + 0] = rfc_seal(e, _h_16);
      Term _v_7 = 0;
      Term _o_7[1];
      if (spin_37(e, _o_7, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_7 = _o_7[0];
      u64 _nd_15 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_15 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_14));
      e.mem[_nd_15 + 1] = rfc_seal(e, _v_7);
      r0 = 9;
      r1 = term_ctr(CID_Telomare_Seq, _nd_15);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 5) {
      u64 _nd_16 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_16 + 0] = rfc_seal(e, _h_17);
      u64 _nd_17 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_17 + 0] = rfc_seal(e, _h_16);
      e.mem[_nd_17 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_16));
      Term _v_8 = 0;
      Term _o_8[1];
      if (spin_37(e, _o_8, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_8 = _o_8[0];
      u64 _nd_18 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_18 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Sel, _nd_17));
      e.mem[_nd_18 + 1] = rfc_seal(e, _v_8);
      r0 = 9;
      r1 = term_ctr(CID_Telomare_Seq, _nd_18);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 6) {
      u64 _nd_19 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_19 + 0] = rfc_seal(e, _h_17);
      u64 _nd_20 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_20 + 0] = rfc_seal(e, _h_16);
      e.mem[_nd_20 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_19));
      Term _v_9 = 0;
      Term _o_9[1];
      if (spin_37(e, _o_9, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_9 = _o_9[0];
      u64 _nd_21 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_21 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Sel, _nd_20));
      e.mem[_nd_21 + 1] = rfc_seal(e, _v_9);
      r0 = 9;
      r1 = term_ctr(CID_Telomare_Seq, _nd_21);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 7) {
      u64 _nd_22 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_22 + 0] = rfc_seal(e, _h_17);
      u64 _nd_23 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_23 + 0] = rfc_seal(e, _h_16);
      e.mem[_nd_23 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opt, _nd_22));
      Term _v_10 = 0;
      Term _o_10[1];
      if (spin_37(e, _o_10, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_10 = _o_10[0];
      u64 _nd_24 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_24 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Tst, _nd_23));
      e.mem[_nd_24 + 1] = rfc_seal(e, _v_10);
      r0 = 9;
      r1 = term_ctr(CID_Telomare_Seq, _nd_24);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 8) {
      u64 _nd_25 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_25 + 0] = rfc_seal(e, _h_17);
      u64 _nd_26 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_26 + 0] = rfc_seal(e, _h_16);
      e.mem[_nd_26 + 1] = rfc_seal(e, term_ctr(CID_Telomare_Opn, _nd_25));
      Term _v_11 = 0;
      Term _o_11[1];
      if (spin_37(e, _o_11, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_11 = _o_11[0];
      u64 _nd_27 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_27 + 0] = rfc_seal(e, term_ctr(CID_Telomare_Tst, _nd_26));
      e.mem[_nd_27 + 1] = rfc_seal(e, _v_11);
      r0 = 9;
      r1 = term_ctr(CID_Telomare_Seq, _nd_27);
      r2 = 0;
      WL_RETN(3);
    } else {
      Term _v_12 = 0;
      Term _o_12[1];
      if (spin_37(e, _o_12, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_12 = _o_12[0];
      u64 _nd_28 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_28 + 0] = rfc_seal(e, _h_16);
      e.mem[_nd_28 + 1] = rfc_seal(e, _v_12);
      r0 = 9;
      r1 = term_ctr(CID_Telomare_Seq, _nd_28);
      r2 = 0;
      WL_RETN(3);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_compile_k366)
    Term _h_18 = r0;
    WL_OPEN
    r0 = 0;
    r1 = _h_18;
    r2 = 0;
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_compile_k367)
    WL_POPN(1);
    Term _h_20 = STK(0);
    Term _h_19 = r0;
    WL_OPEN
    r0 = 2;
    r1 = _h_19;
    r2 = _h_20;
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_compile_k368)
    WL_POPN(1);
    Term _f_9 = STK(0);
    u32 _h_21 = r0;
    Term _h_22 = r1;
    Term _h_23 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _h_21;
      STK(1) = _h_22;
      STK(2) = _h_23;
      STK(3) = FID_Telomare_compile_k369;
      WL_PUSHN(4);
    } else {
      u64 _t_11 = task_node(e, FID_Telomare_compile_k369, WL_CONT, WL_IDX, 1);
      e.mem[_t_11 + 0] = _h_21;
      e.mem[_t_11 + 1] = _h_22;
      e.mem[_t_11 + 2] = _h_23;
      WL_CONT = term_tsk(FID_Telomare_compile_k369, _t_11);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_compile)) {
      u64 _t_12 = task_node(e, FID_Telomare_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _f_9;
      return term_tsk(FID_Telomare_compile, _t_12);
    }
    r0 = _f_9;
    WL_JMP(FID_Telomare_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_compile_k369)
    WL_POPN(3);
    u32 _h_27 = STK(0);
    Term _h_28 = STK(1);
    Term _h_29 = STK(2);
    u32 _h_24 = r0;
    Term _h_25 = r1;
    Term _h_26 = r2;
    WL_OPEN
    Term _o_23[3];
    if (spin_49(e, _o_23, _h_27, _h_28, _h_29, _h_24, _h_25, _h_26) == 0) {
      return 0;
    }
    r0 = (u32)_o_23[0];
    r1 = _o_23[1];
    r2 = _o_23[2];
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_compile_k370)
    WL_POPN(1);
    Term _f_12 = STK(0);
    u32 _h_30 = r0;
    Term _h_31 = r1;
    Term _h_32 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _h_30;
      STK(1) = _h_31;
      STK(2) = _h_32;
      STK(3) = FID_Telomare_compile_k371;
      WL_PUSHN(4);
    } else {
      u64 _t_17 = task_node(e, FID_Telomare_compile_k371, WL_CONT, WL_IDX, 1);
      e.mem[_t_17 + 0] = _h_30;
      e.mem[_t_17 + 1] = _h_31;
      e.mem[_t_17 + 2] = _h_32;
      WL_CONT = term_tsk(FID_Telomare_compile_k371, _t_17);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_compile)) {
      u64 _t_18 = task_node(e, FID_Telomare_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = _f_12;
      return term_tsk(FID_Telomare_compile, _t_18);
    }
    r0 = _f_12;
    WL_JMP(FID_Telomare_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_compile_k371)
    WL_POPN(3);
    u32 _h_36 = STK(0);
    Term _h_37 = STK(1);
    Term _h_38 = STK(2);
    u32 _h_33 = r0;
    Term _h_34 = r1;
    Term _h_35 = r2;
    WL_OPEN
    Term _o_29[3];
    if (spin_50(e, _o_29, _h_36, _h_37, _h_38, _h_33, _h_34, _h_35) == 0) {
      return 0;
    }
    r0 = (u32)_o_29[0];
    r1 = _o_29[1];
    r2 = _o_29[2];
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_compile_k372)
    u32 _h_39 = r0;
    Term _h_40 = r1;
    Term _h_41 = r2;
    WL_OPEN
    Term _o_31[3];
    if (spin_51(e, _o_31, _h_39, _h_40, _h_41) == 0) {
      return 0;
    }
    r0 = (u32)_o_31[0];
    r1 = _o_31[1];
    r2 = _o_31[2];
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show)
    Term _r_0 = r0;
    WL_OPEN
    u32 _v_0 = 0;
    Term _o_0[1];
    if (spin_52(e, _o_0, _r_0, 0ull) == 0) {
      return 0;
    }
    _v_0 = (u32)_o_0[0];
    if (seq) {
      WL_ROOM(2);
      STK(0) = _r_0;
      STK(1) = FID_show_k375;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_show_k375, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _r_0;
      WL_CONT = term_tsk(FID_show_k375, _t_0);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_U32_show)) {
      u64 _t_1 = task_node(e, FID_U32_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _v_0;
      return term_tsk(FID_U32_show, _t_1);
    }
    r0 = _v_0;
    WL_JMP(FID_U32_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show_k375)
    WL_POPN(1);
    Term _r_1 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    u32 _v_1 = 0;
    Term _o_1[1];
    if (spin_53(e, _o_1, _r_1, 0ull) == 0) {
      return 0;
    }
    _v_1 = (u32)_o_1[0];
    if (seq) {
      WL_ROOM(3);
      STK(0) = _r_1;
      STK(1) = _h_0;
      STK(2) = FID_show_k376;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_show_k376, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _r_1;
      e.mem[_t_2 + 1] = _h_0;
      WL_CONT = term_tsk(FID_show_k376, _t_2);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_U32_show)) {
      u64 _t_3 = task_node(e, FID_U32_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _v_1;
      return term_tsk(FID_U32_show, _t_3);
    }
    r0 = _v_1;
    WL_JMP(FID_U32_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show_k376)
    WL_POPN(2);
    Term _r_2 = STK(0);
    Term _h_2 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_2;
      STK(1) = _h_1;
      STK(2) = FID_show_k377;
      WL_PUSHN(3);
    } else {
      u64 _t_4 = task_node(e, FID_show_k377, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_2;
      e.mem[_t_4 + 1] = _h_1;
      WL_CONT = term_tsk(FID_show_k377, _t_4);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_dig)) {
      u64 _t_5 = task_node(e, FID_dig, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = 12ull;
      e.mem[_t_5 + 1] = _r_2;
      return term_tsk(FID_dig, _t_5);
    }
    r0 = 12ull;
    r1 = _r_2;
    WL_JMP(FID_dig);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show_k377)
    WL_POPN(2);
    Term _h_4 = STK(0);
    Term _h_5 = STK(1);
    u32 _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_4;
      STK(1) = _h_5;
      STK(2) = FID_show_k378;
      WL_PUSHN(3);
    } else {
      u64 _t_6 = task_node(e, FID_show_k378, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _h_4;
      e.mem[_t_6 + 1] = _h_5;
      WL_CONT = term_tsk(FID_show_k378, _t_6);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_U32_show)) {
      u64 _t_7 = task_node(e, FID_U32_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _h_3;
      return term_tsk(FID_U32_show, _t_7);
    }
    r0 = _h_3;
    WL_JMP(FID_U32_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show_k378)
    WL_POPN(2);
    Term _h_7 = STK(0);
    Term _h_8 = STK(1);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_7;
      STK(1) = _h_8;
      STK(2) = FID_show_k379;
      WL_PUSHN(3);
    } else {
      u64 _t_8 = task_node(e, FID_show_k379, WL_CONT, WL_IDX, 1);
      e.mem[_t_8 + 0] = _h_7;
      e.mem[_t_8 + 1] = _h_8;
      WL_CONT = term_tsk(FID_show_k379, _t_8);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_9 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_9 + 0] = term_ctr(CID_SCon, STAT_OFF + 11);
      e.mem[_t_9 + 1] = _h_6;
      return term_tsk(FID_String_append, _t_9);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 11);
    r1 = _h_6;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show_k379)
    WL_POPN(2);
    Term _h_10 = STK(0);
    Term _h_11 = STK(1);
    Term _h_9 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_10;
      STK(1) = FID_show_k380;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_show_k380, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _h_10;
      WL_CONT = term_tsk(FID_show_k380, _t_10);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_11 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_11 + 0] = _h_11;
      e.mem[_t_11 + 1] = _h_9;
      return term_tsk(FID_String_append, _t_11);
    }
    r0 = _h_11;
    r1 = _h_9;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show_k380)
    WL_POPN(1);
    Term _h_13 = STK(0);
    Term _h_12 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_13;
      STK(1) = FID_show_k381;
      WL_PUSHN(2);
    } else {
      u64 _t_12 = task_node(e, FID_show_k381, WL_CONT, WL_IDX, 1);
      e.mem[_t_12 + 0] = _h_13;
      WL_CONT = term_tsk(FID_show_k381, _t_12);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_13 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = term_ctr(CID_SCon, STAT_OFF + 11);
      e.mem[_t_13 + 1] = _h_12;
      return term_tsk(FID_String_append, _t_13);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 11);
    r1 = _h_12;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show_k381)
    WL_POPN(1);
    Term _h_15 = STK(0);
    Term _h_14 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_14 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_14 + 0] = _h_15;
      e.mem[_t_14 + 1] = _h_14;
      return term_tsk(FID_String_append, _t_14);
    }
    r0 = _h_15;
    r1 = _h_14;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_space)
    Term _p_0 = r0;
    Term _n_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _p_0;
      STK(1) = _n_0;
      STK(2) = FID_Telomare_space_k384;
      WL_PUSHN(3);
    } else {
      u64 _t_0 = task_node(e, FID_Telomare_space_k384, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _p_0;
      e.mem[_t_0 + 1] = _n_0;
      WL_CONT = term_tsk(FID_Telomare_space_k384, _t_0);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_forms)) {
      u64 _t_1 = task_node(e, FID_Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _p_0;
      return term_tsk(FID_Telomare_forms, _t_1);
    }
    r0 = _p_0;
    WL_JMP(FID_Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_space_k384)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _n_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _p_1;
      STK(1) = _h_0;
      STK(2) = FID_Telomare_space_k385;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_Telomare_space_k385, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _p_1;
      e.mem[_t_2 + 1] = _h_0;
      WL_CONT = term_tsk(FID_Telomare_space_k385, _t_2);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_cells)) {
      u64 _t_3 = task_node(e, FID_Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _p_1;
      e.mem[_t_3 + 1] = _n_1;
      return term_tsk(FID_Telomare_cells, _t_3);
    }
    r0 = _p_1;
    r1 = _n_1;
    WL_JMP(FID_Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_space_k385)
    WL_POPN(2);
    Term _p_2 = STK(0);
    Term _h_2 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    term_sink(e, _p_2);
    r0 = nat_chk(e, _h_2 + _h_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_time)
    Term _p_0 = r0;
    Term _n_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _p_0;
      STK(1) = _n_0;
      STK(2) = FID_Telomare_time_k387;
      WL_PUSHN(3);
    } else {
      u64 _t_0 = task_node(e, FID_Telomare_time_k387, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _p_0;
      e.mem[_t_0 + 1] = _n_0;
      WL_CONT = term_tsk(FID_Telomare_time_k387, _t_0);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_forms)) {
      u64 _t_1 = task_node(e, FID_Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _p_0;
      return term_tsk(FID_Telomare_forms, _t_1);
    }
    r0 = _p_0;
    WL_JMP(FID_Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_time_k387)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _n_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _p_1;
      STK(1) = _n_1;
      STK(2) = _h_0;
      STK(3) = FID_Telomare_time_k388;
      WL_PUSHN(4);
    } else {
      u64 _t_2 = task_node(e, FID_Telomare_time_k388, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _p_1;
      e.mem[_t_2 + 1] = _n_1;
      e.mem[_t_2 + 2] = _h_0;
      WL_CONT = term_tsk(FID_Telomare_time_k388, _t_2);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_steps)) {
      u64 _t_3 = task_node(e, FID_Telomare_steps, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _p_1;
      return term_tsk(FID_Telomare_steps, _t_3);
    }
    r0 = _p_1;
    WL_JMP(FID_Telomare_steps);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_time_k388)
    WL_POPN(3);
    Term _p_2 = STK(0);
    Term _n_2 = STK(1);
    Term _h_2 = STK(2);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _n_2;
      STK(1) = _h_2;
      STK(2) = _h_1;
      STK(3) = FID_Telomare_time_k389;
      WL_PUSHN(4);
    } else {
      u64 _t_4 = task_node(e, FID_Telomare_time_k389, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _n_2;
      e.mem[_t_4 + 1] = _h_2;
      e.mem[_t_4 + 2] = _h_1;
      WL_CONT = term_tsk(FID_Telomare_time_k389, _t_4);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_grow)) {
      u64 _t_5 = task_node(e, FID_Telomare_grow, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _p_2;
      e.mem[_t_5 + 1] = _n_2;
      return term_tsk(FID_Telomare_grow, _t_5);
    }
    r0 = _p_2;
    r1 = _n_2;
    WL_JMP(FID_Telomare_grow);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_time_k389)
    WL_POPN(3);
    Term _n_3 = STK(0);
    Term _h_4 = STK(1);
    Term _h_5 = STK(2);
    Term _h_3 = r0;
    WL_OPEN
    r0 = nat_chk(e, _h_4 + nat_chk(e, _n_3 + nat_chk(e, _h_5 + _h_3)));
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Spec_size)
    Term _d_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_d_0) == CID____Spec_Atom) {
      r0 = 0;
      WL_RETN(1);
    } else {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _d_0, 2, _fb_0);
      Term _f_0 = _fb_0[0];
      Term _f_1 = _fb_0[1];
      spare_free(e, cls_fit(2), _sp_0);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_1;
        STK(1) = FID____Spec_size_k391;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID____Spec_size_k391, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_1;
        WL_CONT = term_tsk(FID____Spec_size_k391, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_0;
      _d_0 = r0;
      WL_AGAIN(FID____Spec_size);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Spec_size_k391)
    WL_POPN(1);
    Term _f_2 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID____Spec_size_k392;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID____Spec_size_k392, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID____Spec_size_k392, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID____Spec_size)) {
      u64 _t_2 = task_node(e, FID____Spec_size, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_2;
      return term_tsk(FID____Spec_size, _t_2);
    }
    r0 = _f_2;
    WL_JMP(FID____Spec_size);
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Spec_size_k392)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_2 + _h_1) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Nat_read_fits)
    Term _s_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _s_0;
      STK(1) = FID_Nat_read_fits_k394;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_Nat_read_fits_k394, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _s_0;
      WL_CONT = term_tsk(FID_Nat_read_fits_k394, _t_0);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_length)) {
      u64 _t_1 = task_node(e, FID_String_length, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _s_0;
      return term_tsk(FID_String_length, _t_1);
    }
    r0 = _s_0;
    WL_JMP(FID_String_length);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Nat_read_fits_k394)
    WL_POPN(1);
    Term _s_1 = STK(0);
    Term _n_0 = r0;
    WL_OPEN
    u32 _v_0 = 0;
    u32 _v_1 = 0;
    Term _o_1[1];
    if (spin_54(e, _o_1, _n_0, 15ull) == 0) {
      return 0;
    }
    _v_1 = (u32)_o_1[0];
    u32 _v_2 = 0;
    Term _o_4[1];
    if (spin_55(e, _o_4, _s_1, term_ctr(CID_SCon, STAT_OFF + 57)) == 0) {
      return 0;
    }
    _v_2 = (u32)_o_4[0];
    Term _o_5[1];
    if (spin_56(e, _o_5, _v_1, _v_2) == 0) {
      return 0;
    }
    _v_0 = (u32)_o_5[0];
    r0 = (((_n_0 < 15ull)) | (_v_0));
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Nat_show_fin)
    Term _g_0 = r0;
    Term _acc_0 = r1;
    u32 _dq_0 = r2;
    Term _dq_1 = r3;
    WL_OPEN
    WL_SPIN
    if (_dq_1 == 0) {
      u64 _nd_0 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_0 + 0] = rfc_seal(e, _dq_0);
      e.mem[_nd_0 + 1] = rfc_seal(e, _acc_0);
      r0 = term_ctr(CID_SCon, _nd_0);
      WL_RETN(1);
    } else {
      Term _p_0 = (_dq_1 - 1);
      u64 _nd_1 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_1 + 0] = rfc_seal(e, _dq_0);
      e.mem[_nd_1 + 1] = rfc_seal(e, _acc_0);
      if (_g_0 == 0) {
        Term _n_0 = nat_chk(e, _p_0 + 1);
        Term _acc_1 = term_ctr(CID_SCon, _nd_1);
        r0 = _acc_1;
        WL_RETN(1);
      } else {
        Term _g_1 = (_g_0 - 1);
        Term _n_1 = nat_chk(e, _p_0 + 1);
        Term _acc_2 = term_ctr(CID_SCon, _nd_1);
        u32 _v_0 = 0;
        Term _v_1 = 0;
        Term _a_0 = 10ull;
        Term _a_1 = (_a_0 == 0 ? 0 : _n_1 / _a_0);
        Term _a_2 = (_a_0 == 0 ? _n_1 : _n_1 % _a_0);
        Term _o_0[2];
        if (spin_46(e, _o_0, _a_1, _a_2) == 0) {
          return 0;
        }
        _v_0 = (u32)_o_0[0];
        _v_1 = _o_0[1];
        r0 = _g_1;
        r1 = _acc_2;
        r2 = _v_0;
        r3 = _v_1;
        _g_0 = r0;
        _acc_0 = r1;
        _dq_0 = r2;
        _dq_1 = r3;
        WL_AGAIN(FID_Nat_show_fin);
      }
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_of)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID____Spec_Same) {
      r0 = term_pak(CID_Telomare_Same, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID____Spec_Drop) {
      r0 = term_pak(CID_Telomare_Drop, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID____Spec_Both) {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _f_0, 2, _fb_0);
      Term _f_1 = _fb_0[0];
      Term _f_2 = _fb_0[1];
      spare_free(e, cls_fit(2), _sp_0);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID_Telomare_of_k401;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_Telomare_of_k401, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID_Telomare_of_k401, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_of);
    } else if (term_aux(_f_0) == CID____Spec_Left) {
      r0 = term_pak(CID_Telomare_Left, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID____Spec_Right) {
      r0 = term_pak(CID_Telomare_Right, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID____Spec_Then) {
      Term _fb_1[2];
      u64 _sp_1 = ctr_take(e, _f_0, 2, _fb_1);
      Term _f_4 = _fb_1[0];
      Term _f_5 = _fb_1[1];
      spare_free(e, cls_fit(2), _sp_1);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_Telomare_of_k403;
        WL_PUSHN(2);
      } else {
        u64 _t_3 = task_node(e, FID_Telomare_of_k403, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_5;
        WL_CONT = term_tsk(FID_Telomare_of_k403, _t_3);
        WL_IDX = 1;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_of);
    } else if (term_aux(_f_0) == CID____Spec_If) {
      Term _fb_2[3];
      u64 _sp_2 = ctr_take(e, _f_0, 3, _fb_2);
      Term _f_7 = _fb_2[0];
      Term _f_8 = _fb_2[1];
      Term _f_9 = _fb_2[2];
      spare_free(e, cls_fit(3), _sp_2);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_8;
        STK(1) = _f_9;
        STK(2) = FID_Telomare_of_k405;
        WL_PUSHN(3);
      } else {
        u64 _t_6 = task_node(e, FID_Telomare_of_k405, WL_CONT, WL_IDX, 1);
        e.mem[_t_6 + 0] = _f_8;
        e.mem[_t_6 + 1] = _f_9;
        WL_CONT = term_tsk(FID_Telomare_of_k405, _t_6);
        WL_IDX = 2;
      }
      r0 = _f_7;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_of);
    } else {
      Term _fb_3[1];
      u64 _sp_3 = ctr_take(e, _f_0, 1, _fb_3);
      Term _f_13 = _fb_3[0];
      spare_free(e, cls_fit(1), _sp_3);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_Telomare_of_k408;
        WL_PUSHN(1);
      } else {
        u64 _t_11 = task_node(e, FID_Telomare_of_k408, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_Telomare_of_k408, _t_11);
        WL_IDX = 0;
      }
      r0 = _f_13;
      _f_0 = r0;
      WL_AGAIN(FID_Telomare_of);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_of_k401)
    WL_POPN(1);
    Term _f_3 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_Telomare_of_k402;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_Telomare_of_k402, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_Telomare_of_k402, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_of)) {
      u64 _t_2 = task_node(e, FID_Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID_Telomare_of, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID_Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_of_k402)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = _h_2;
    e.mem[_nd_0 + 1] = _h_1;
    r0 = term_ctr(CID_Telomare_Both, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_of_k403)
    WL_POPN(1);
    Term _f_6 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_3;
      STK(1) = FID_Telomare_of_k404;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID_Telomare_of_k404, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_3;
      WL_CONT = term_tsk(FID_Telomare_of_k404, _t_4);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_of)) {
      u64 _t_5 = task_node(e, FID_Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      return term_tsk(FID_Telomare_of, _t_5);
    }
    r0 = _f_6;
    WL_JMP(FID_Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_of_k404)
    WL_POPN(1);
    Term _h_5 = STK(0);
    Term _h_4 = r0;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = _h_5;
    e.mem[_nd_1 + 1] = _h_4;
    r0 = term_ctr(CID_Telomare_Then, _nd_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_of_k405)
    WL_POPN(2);
    Term _f_10 = STK(0);
    Term _f_11 = STK(1);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_11;
      STK(1) = _h_6;
      STK(2) = FID_Telomare_of_k406;
      WL_PUSHN(3);
    } else {
      u64 _t_7 = task_node(e, FID_Telomare_of_k406, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _f_11;
      e.mem[_t_7 + 1] = _h_6;
      WL_CONT = term_tsk(FID_Telomare_of_k406, _t_7);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_of)) {
      u64 _t_8 = task_node(e, FID_Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_10;
      return term_tsk(FID_Telomare_of, _t_8);
    }
    r0 = _f_10;
    WL_JMP(FID_Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_of_k406)
    WL_POPN(2);
    Term _f_12 = STK(0);
    Term _h_8 = STK(1);
    Term _h_7 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_8;
      STK(1) = _h_7;
      STK(2) = FID_Telomare_of_k407;
      WL_PUSHN(3);
    } else {
      u64 _t_9 = task_node(e, FID_Telomare_of_k407, WL_CONT, WL_IDX, 1);
      e.mem[_t_9 + 0] = _h_8;
      e.mem[_t_9 + 1] = _h_7;
      WL_CONT = term_tsk(FID_Telomare_of_k407, _t_9);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_of)) {
      u64 _t_10 = task_node(e, FID_Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_10 + 0] = _f_12;
      return term_tsk(FID_Telomare_of, _t_10);
    }
    r0 = _f_12;
    WL_JMP(FID_Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_of_k407)
    WL_POPN(2);
    Term _h_10 = STK(0);
    Term _h_11 = STK(1);
    Term _h_9 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = _h_11;
    e.mem[_nd_2 + 1] = _h_9;
    u64 _nd_3 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_3 + 0] = _h_10;
    e.mem[_nd_3 + 1] = term_ctr(CID_Telomare_Br, _nd_2);
    r0 = term_ctr(CID_Telomare_If, _nd_3);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Telomare_of_k408)
    Term _h_12 = r0;
    WL_OPEN
    u64 _nd_4 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_4 + 0] = _h_12;
    r0 = term_ctr(CID_Telomare_Twice, _nd_4);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_exec)
    Term _chip_0 = r0;
    Term _p_0 = r1;
    Term _d_0 = r2;
    WL_OPEN
    if (term_aux(_chip_0) == CID_SCon) {
      u64 _sp_0 = term_peek(e.mem, _chip_0);
      u32 _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      if (_f_0 == 109) {
        if (term_aux(_f_1) == CID_SCon) {
          u64 _sp_1 = term_peek(e.mem, _f_1);
          u32 _f_2 = e.mem[_sp_1 + 0];
          Term _f_3 = e.mem[_sp_1 + 1];
          if (_f_2 == 97) {
            if (term_aux(_f_3) == CID_SCon) {
              u64 _sp_2 = term_peek(e.mem, _f_3);
              u32 _f_4 = e.mem[_sp_2 + 0];
              Term _f_5 = e.mem[_sp_2 + 1];
              if (_f_4 == 110) {
                if (term_aux(_f_5) == CID_SCon) {
                  u64 _sp_3 = term_peek(e.mem, _f_5);
                  u32 _f_6 = e.mem[_sp_3 + 0];
                  Term _f_7 = e.mem[_sp_3 + 1];
                  if (_f_6 == 121) {
                    if (term_aux(_f_7) == CID_SNil) {
                      if (seq) {
                        WL_ROOM(2);
                        STK(0) = _d_0;
                        STK(1) = FID_exec_k410;
                        WL_PUSHN(2);
                      } else {
                        u64 _t_0 = task_node(e, FID_exec_k410, WL_CONT, WL_IDX, 1);
                        e.mem[_t_0 + 0] = _d_0;
                        WL_CONT = term_tsk(FID_exec_k410, _t_0);
                        WL_IDX = 1;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_Telomare_compile)) {
                        u64 _t_1 = task_node(e, FID_Telomare_compile, WL_CONT, WL_IDX, 0);
                        e.mem[_t_1 + 0] = _p_0;
                        return term_tsk(FID_Telomare_compile, _t_1);
                      }
                      r0 = _p_0;
                      WL_JMP(FID_Telomare_compile);
                    } else {
                      if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
                        u64 _t_3 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
                        e.mem[_t_3 + 0] = _p_0;
                        e.mem[_t_3 + 1] = _d_0;
                        return term_tsk(FID_Telomare_one, _t_3);
                      }
                      r0 = _p_0;
                      r1 = _d_0;
                      WL_JMP(FID_Telomare_one);
                    }
                  } else {
                    u32 _214_0 = ((_f_6 >> 0) & 1);
                    u32 _215_0 = ((_f_6 >> 1) & 1);
                    u32 _215_1 = ((_f_6 >> 2) & 1);
                    u32 _215_2 = ((_f_6 >> 3) & 1);
                    u32 _215_3 = ((_f_6 >> 4) & 1);
                    u32 _215_4 = ((_f_6 >> 5) & 1);
                    u32 _215_5 = ((_f_6 >> 6) & 1);
                    u32 _215_6 = ((_f_6 >> 7) & 1);
                    u32 _215_7 = ((_f_6 >> 8) & 1);
                    u32 _215_8 = ((_f_6 >> 9) & 1);
                    u32 _215_9 = ((_f_6 >> 10) & 1);
                    u32 _215_10 = ((_f_6 >> 11) & 1);
                    u32 _215_11 = ((_f_6 >> 12) & 1);
                    u32 _215_12 = ((_f_6 >> 13) & 1);
                    u32 _215_13 = ((_f_6 >> 14) & 1);
                    u32 _215_14 = ((_f_6 >> 15) & 1);
                    u32 _215_15 = ((_f_6 >> 16) & 1);
                    u32 _215_16 = ((_f_6 >> 17) & 1);
                    u32 _215_17 = ((_f_6 >> 18) & 1);
                    u32 _215_18 = ((_f_6 >> 19) & 1);
                    u32 _215_19 = ((_f_6 >> 20) & 1);
                    u32 _215_20 = ((_f_6 >> 21) & 1);
                    u32 _215_21 = ((_f_6 >> 22) & 1);
                    u32 _215_22 = ((_f_6 >> 23) & 1);
                    u32 _215_23 = ((_f_6 >> 24) & 1);
                    u32 _215_24 = ((_f_6 >> 25) & 1);
                    u32 _215_25 = ((_f_6 >> 26) & 1);
                    u32 _215_26 = ((_f_6 >> 27) & 1);
                    u32 _215_27 = ((_f_6 >> 28) & 1);
                    u32 _215_28 = ((_f_6 >> 29) & 1);
                    u32 _215_29 = ((_f_6 >> 30) & 1);
                    u32 _215_30 = ((_f_6 >> 31) & 1);
                    if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
                      u64 _t_4 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
                      e.mem[_t_4 + 0] = _p_0;
                      e.mem[_t_4 + 1] = _d_0;
                      return term_tsk(FID_Telomare_one, _t_4);
                    }
                    r0 = _p_0;
                    r1 = _d_0;
                    WL_JMP(FID_Telomare_one);
                  }
                } else {
                  if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
                    u64 _t_5 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
                    e.mem[_t_5 + 0] = _p_0;
                    e.mem[_t_5 + 1] = _d_0;
                    return term_tsk(FID_Telomare_one, _t_5);
                  }
                  r0 = _p_0;
                  r1 = _d_0;
                  WL_JMP(FID_Telomare_one);
                }
              } else {
                u32 _146_0 = ((_f_4 >> 0) & 1);
                u32 _147_0 = ((_f_4 >> 1) & 1);
                u32 _147_1 = ((_f_4 >> 2) & 1);
                u32 _147_2 = ((_f_4 >> 3) & 1);
                u32 _147_3 = ((_f_4 >> 4) & 1);
                u32 _147_4 = ((_f_4 >> 5) & 1);
                u32 _147_5 = ((_f_4 >> 6) & 1);
                u32 _147_6 = ((_f_4 >> 7) & 1);
                u32 _147_7 = ((_f_4 >> 8) & 1);
                u32 _147_8 = ((_f_4 >> 9) & 1);
                u32 _147_9 = ((_f_4 >> 10) & 1);
                u32 _147_10 = ((_f_4 >> 11) & 1);
                u32 _147_11 = ((_f_4 >> 12) & 1);
                u32 _147_12 = ((_f_4 >> 13) & 1);
                u32 _147_13 = ((_f_4 >> 14) & 1);
                u32 _147_14 = ((_f_4 >> 15) & 1);
                u32 _147_15 = ((_f_4 >> 16) & 1);
                u32 _147_16 = ((_f_4 >> 17) & 1);
                u32 _147_17 = ((_f_4 >> 18) & 1);
                u32 _147_18 = ((_f_4 >> 19) & 1);
                u32 _147_19 = ((_f_4 >> 20) & 1);
                u32 _147_20 = ((_f_4 >> 21) & 1);
                u32 _147_21 = ((_f_4 >> 22) & 1);
                u32 _147_22 = ((_f_4 >> 23) & 1);
                u32 _147_23 = ((_f_4 >> 24) & 1);
                u32 _147_24 = ((_f_4 >> 25) & 1);
                u32 _147_25 = ((_f_4 >> 26) & 1);
                u32 _147_26 = ((_f_4 >> 27) & 1);
                u32 _147_27 = ((_f_4 >> 28) & 1);
                u32 _147_28 = ((_f_4 >> 29) & 1);
                u32 _147_29 = ((_f_4 >> 30) & 1);
                u32 _147_30 = ((_f_4 >> 31) & 1);
                if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
                  u64 _t_6 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
                  e.mem[_t_6 + 0] = _p_0;
                  e.mem[_t_6 + 1] = _d_0;
                  return term_tsk(FID_Telomare_one, _t_6);
                }
                r0 = _p_0;
                r1 = _d_0;
                WL_JMP(FID_Telomare_one);
              }
            } else {
              if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
                u64 _t_7 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
                e.mem[_t_7 + 0] = _p_0;
                e.mem[_t_7 + 1] = _d_0;
                return term_tsk(FID_Telomare_one, _t_7);
              }
              r0 = _p_0;
              r1 = _d_0;
              WL_JMP(FID_Telomare_one);
            }
          } else {
            u32 _78_0 = ((_f_2 >> 0) & 1);
            u32 _79_0 = ((_f_2 >> 1) & 1);
            u32 _79_1 = ((_f_2 >> 2) & 1);
            u32 _79_2 = ((_f_2 >> 3) & 1);
            u32 _79_3 = ((_f_2 >> 4) & 1);
            u32 _79_4 = ((_f_2 >> 5) & 1);
            u32 _79_5 = ((_f_2 >> 6) & 1);
            u32 _79_6 = ((_f_2 >> 7) & 1);
            u32 _79_7 = ((_f_2 >> 8) & 1);
            u32 _79_8 = ((_f_2 >> 9) & 1);
            u32 _79_9 = ((_f_2 >> 10) & 1);
            u32 _79_10 = ((_f_2 >> 11) & 1);
            u32 _79_11 = ((_f_2 >> 12) & 1);
            u32 _79_12 = ((_f_2 >> 13) & 1);
            u32 _79_13 = ((_f_2 >> 14) & 1);
            u32 _79_14 = ((_f_2 >> 15) & 1);
            u32 _79_15 = ((_f_2 >> 16) & 1);
            u32 _79_16 = ((_f_2 >> 17) & 1);
            u32 _79_17 = ((_f_2 >> 18) & 1);
            u32 _79_18 = ((_f_2 >> 19) & 1);
            u32 _79_19 = ((_f_2 >> 20) & 1);
            u32 _79_20 = ((_f_2 >> 21) & 1);
            u32 _79_21 = ((_f_2 >> 22) & 1);
            u32 _79_22 = ((_f_2 >> 23) & 1);
            u32 _79_23 = ((_f_2 >> 24) & 1);
            u32 _79_24 = ((_f_2 >> 25) & 1);
            u32 _79_25 = ((_f_2 >> 26) & 1);
            u32 _79_26 = ((_f_2 >> 27) & 1);
            u32 _79_27 = ((_f_2 >> 28) & 1);
            u32 _79_28 = ((_f_2 >> 29) & 1);
            u32 _79_29 = ((_f_2 >> 30) & 1);
            u32 _79_30 = ((_f_2 >> 31) & 1);
            if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
              u64 _t_8 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
              e.mem[_t_8 + 0] = _p_0;
              e.mem[_t_8 + 1] = _d_0;
              return term_tsk(FID_Telomare_one, _t_8);
            }
            r0 = _p_0;
            r1 = _d_0;
            WL_JMP(FID_Telomare_one);
          }
        } else {
          if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
            u64 _t_9 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
            e.mem[_t_9 + 0] = _p_0;
            e.mem[_t_9 + 1] = _d_0;
            return term_tsk(FID_Telomare_one, _t_9);
          }
          r0 = _p_0;
          r1 = _d_0;
          WL_JMP(FID_Telomare_one);
        }
      } else if (_f_0 == 103) {
        if (term_aux(_f_1) == CID_SCon) {
          u64 _sp_4 = term_peek(e.mem, _f_1);
          u32 _f_8 = e.mem[_sp_4 + 0];
          Term _f_9 = e.mem[_sp_4 + 1];
          if (_f_8 == 112) {
            if (term_aux(_f_9) == CID_SCon) {
              u64 _sp_5 = term_peek(e.mem, _f_9);
              u32 _f_10 = e.mem[_sp_5 + 0];
              Term _f_11 = e.mem[_sp_5 + 1];
              if (_f_10 == 117) {
                if (term_aux(_f_11) == CID_SNil) {
                  if (seq) {
                    WL_ROOM(2);
                    STK(0) = _d_0;
                    STK(1) = FID_exec_k411;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_10 = task_node(e, FID_exec_k411, WL_CONT, WL_IDX, 1);
                    e.mem[_t_10 + 0] = _d_0;
                    WL_CONT = term_tsk(FID_exec_k411, _t_10);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_Telomare_compile)) {
                    u64 _t_11 = task_node(e, FID_Telomare_compile, WL_CONT, WL_IDX, 0);
                    e.mem[_t_11 + 0] = _p_0;
                    return term_tsk(FID_Telomare_compile, _t_11);
                  }
                  r0 = _p_0;
                  WL_JMP(FID_Telomare_compile);
                } else {
                  if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
                    u64 _t_13 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
                    e.mem[_t_13 + 0] = _p_0;
                    e.mem[_t_13 + 1] = _d_0;
                    return term_tsk(FID_Telomare_one, _t_13);
                  }
                  r0 = _p_0;
                  r1 = _d_0;
                  WL_JMP(FID_Telomare_one);
                }
              } else {
                u32 _410_0 = ((_f_10 >> 0) & 1);
                u32 _411_0 = ((_f_10 >> 1) & 1);
                u32 _411_1 = ((_f_10 >> 2) & 1);
                u32 _411_2 = ((_f_10 >> 3) & 1);
                u32 _411_3 = ((_f_10 >> 4) & 1);
                u32 _411_4 = ((_f_10 >> 5) & 1);
                u32 _411_5 = ((_f_10 >> 6) & 1);
                u32 _411_6 = ((_f_10 >> 7) & 1);
                u32 _411_7 = ((_f_10 >> 8) & 1);
                u32 _411_8 = ((_f_10 >> 9) & 1);
                u32 _411_9 = ((_f_10 >> 10) & 1);
                u32 _411_10 = ((_f_10 >> 11) & 1);
                u32 _411_11 = ((_f_10 >> 12) & 1);
                u32 _411_12 = ((_f_10 >> 13) & 1);
                u32 _411_13 = ((_f_10 >> 14) & 1);
                u32 _411_14 = ((_f_10 >> 15) & 1);
                u32 _411_15 = ((_f_10 >> 16) & 1);
                u32 _411_16 = ((_f_10 >> 17) & 1);
                u32 _411_17 = ((_f_10 >> 18) & 1);
                u32 _411_18 = ((_f_10 >> 19) & 1);
                u32 _411_19 = ((_f_10 >> 20) & 1);
                u32 _411_20 = ((_f_10 >> 21) & 1);
                u32 _411_21 = ((_f_10 >> 22) & 1);
                u32 _411_22 = ((_f_10 >> 23) & 1);
                u32 _411_23 = ((_f_10 >> 24) & 1);
                u32 _411_24 = ((_f_10 >> 25) & 1);
                u32 _411_25 = ((_f_10 >> 26) & 1);
                u32 _411_26 = ((_f_10 >> 27) & 1);
                u32 _411_27 = ((_f_10 >> 28) & 1);
                u32 _411_28 = ((_f_10 >> 29) & 1);
                u32 _411_29 = ((_f_10 >> 30) & 1);
                u32 _411_30 = ((_f_10 >> 31) & 1);
                if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
                  u64 _t_14 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
                  e.mem[_t_14 + 0] = _p_0;
                  e.mem[_t_14 + 1] = _d_0;
                  return term_tsk(FID_Telomare_one, _t_14);
                }
                r0 = _p_0;
                r1 = _d_0;
                WL_JMP(FID_Telomare_one);
              }
            } else {
              if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
                u64 _t_15 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
                e.mem[_t_15 + 0] = _p_0;
                e.mem[_t_15 + 1] = _d_0;
                return term_tsk(FID_Telomare_one, _t_15);
              }
              r0 = _p_0;
              r1 = _d_0;
              WL_JMP(FID_Telomare_one);
            }
          } else {
            u32 _342_0 = ((_f_8 >> 0) & 1);
            u32 _343_0 = ((_f_8 >> 1) & 1);
            u32 _343_1 = ((_f_8 >> 2) & 1);
            u32 _343_2 = ((_f_8 >> 3) & 1);
            u32 _343_3 = ((_f_8 >> 4) & 1);
            u32 _343_4 = ((_f_8 >> 5) & 1);
            u32 _343_5 = ((_f_8 >> 6) & 1);
            u32 _343_6 = ((_f_8 >> 7) & 1);
            u32 _343_7 = ((_f_8 >> 8) & 1);
            u32 _343_8 = ((_f_8 >> 9) & 1);
            u32 _343_9 = ((_f_8 >> 10) & 1);
            u32 _343_10 = ((_f_8 >> 11) & 1);
            u32 _343_11 = ((_f_8 >> 12) & 1);
            u32 _343_12 = ((_f_8 >> 13) & 1);
            u32 _343_13 = ((_f_8 >> 14) & 1);
            u32 _343_14 = ((_f_8 >> 15) & 1);
            u32 _343_15 = ((_f_8 >> 16) & 1);
            u32 _343_16 = ((_f_8 >> 17) & 1);
            u32 _343_17 = ((_f_8 >> 18) & 1);
            u32 _343_18 = ((_f_8 >> 19) & 1);
            u32 _343_19 = ((_f_8 >> 20) & 1);
            u32 _343_20 = ((_f_8 >> 21) & 1);
            u32 _343_21 = ((_f_8 >> 22) & 1);
            u32 _343_22 = ((_f_8 >> 23) & 1);
            u32 _343_23 = ((_f_8 >> 24) & 1);
            u32 _343_24 = ((_f_8 >> 25) & 1);
            u32 _343_25 = ((_f_8 >> 26) & 1);
            u32 _343_26 = ((_f_8 >> 27) & 1);
            u32 _343_27 = ((_f_8 >> 28) & 1);
            u32 _343_28 = ((_f_8 >> 29) & 1);
            u32 _343_29 = ((_f_8 >> 30) & 1);
            u32 _343_30 = ((_f_8 >> 31) & 1);
            if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
              u64 _t_16 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
              e.mem[_t_16 + 0] = _p_0;
              e.mem[_t_16 + 1] = _d_0;
              return term_tsk(FID_Telomare_one, _t_16);
            }
            r0 = _p_0;
            r1 = _d_0;
            WL_JMP(FID_Telomare_one);
          }
        } else {
          if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
            u64 _t_17 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
            e.mem[_t_17 + 0] = _p_0;
            e.mem[_t_17 + 1] = _d_0;
            return term_tsk(FID_Telomare_one, _t_17);
          }
          r0 = _p_0;
          r1 = _d_0;
          WL_JMP(FID_Telomare_one);
        }
      } else {
        u32 _10_0 = ((_f_0 >> 0) & 1);
        u32 _11_0 = ((_f_0 >> 1) & 1);
        u32 _11_1 = ((_f_0 >> 2) & 1);
        u32 _11_2 = ((_f_0 >> 3) & 1);
        u32 _11_3 = ((_f_0 >> 4) & 1);
        u32 _11_4 = ((_f_0 >> 5) & 1);
        u32 _11_5 = ((_f_0 >> 6) & 1);
        u32 _11_6 = ((_f_0 >> 7) & 1);
        u32 _11_7 = ((_f_0 >> 8) & 1);
        u32 _11_8 = ((_f_0 >> 9) & 1);
        u32 _11_9 = ((_f_0 >> 10) & 1);
        u32 _11_10 = ((_f_0 >> 11) & 1);
        u32 _11_11 = ((_f_0 >> 12) & 1);
        u32 _11_12 = ((_f_0 >> 13) & 1);
        u32 _11_13 = ((_f_0 >> 14) & 1);
        u32 _11_14 = ((_f_0 >> 15) & 1);
        u32 _11_15 = ((_f_0 >> 16) & 1);
        u32 _11_16 = ((_f_0 >> 17) & 1);
        u32 _11_17 = ((_f_0 >> 18) & 1);
        u32 _11_18 = ((_f_0 >> 19) & 1);
        u32 _11_19 = ((_f_0 >> 20) & 1);
        u32 _11_20 = ((_f_0 >> 21) & 1);
        u32 _11_21 = ((_f_0 >> 22) & 1);
        u32 _11_22 = ((_f_0 >> 23) & 1);
        u32 _11_23 = ((_f_0 >> 24) & 1);
        u32 _11_24 = ((_f_0 >> 25) & 1);
        u32 _11_25 = ((_f_0 >> 26) & 1);
        u32 _11_26 = ((_f_0 >> 27) & 1);
        u32 _11_27 = ((_f_0 >> 28) & 1);
        u32 _11_28 = ((_f_0 >> 29) & 1);
        u32 _11_29 = ((_f_0 >> 30) & 1);
        u32 _11_30 = ((_f_0 >> 31) & 1);
        if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
          u64 _t_18 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
          e.mem[_t_18 + 0] = _p_0;
          e.mem[_t_18 + 1] = _d_0;
          return term_tsk(FID_Telomare_one, _t_18);
        }
        r0 = _p_0;
        r1 = _d_0;
        WL_JMP(FID_Telomare_one);
      }
    } else {
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_one)) {
        u64 _t_19 = task_node(e, FID_Telomare_one, WL_CONT, WL_IDX, 0);
        e.mem[_t_19 + 0] = _p_0;
        e.mem[_t_19 + 1] = _d_0;
        return term_tsk(FID_Telomare_one, _t_19);
      }
      r0 = _p_0;
      r1 = _d_0;
      WL_JMP(FID_Telomare_one);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_exec_k410)
    WL_POPN(1);
    Term _d_1 = STK(0);
    u32 _h_0 = r0;
    Term _h_1 = r1;
    Term _h_2 = r2;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_37(e, _o_0, _h_0, _h_1, _h_2) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_pgo)) {
      u64 _t_2 = task_node(e, FID_Telomare_pgo, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _v_0;
      e.mem[_t_2 + 1] = _d_1;
      return term_tsk(FID_Telomare_pgo, _t_2);
    }
    r0 = _v_0;
    r1 = _d_1;
    WL_JMP(FID_Telomare_pgo);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_exec_k411)
    WL_POPN(1);
    Term _d_2 = STK(0);
    u32 _h_3 = r0;
    Term _h_4 = r1;
    Term _h_5 = r2;
    WL_OPEN
    Term _v_1 = 0;
    Term _o_1[1];
    if (spin_37(e, _o_1, _h_3, _h_4, _h_5) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    if (!seq) {
      u64 _t_12 = task_node(e, FID_Telomare_pgo, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _v_1;
      e.mem[_t_12 + 1] = _d_2;
      return term_tsk(FID_Telomare_pgo, _t_12);
    }
    r0 = _v_1;
    r1 = _d_2;
    WL_JMP(FID_Telomare_pgo);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_fullc)
    Term _k_0 = r0;
    Term _m_0 = r1;
    WL_OPEN
    WL_SPIN
    if (_k_0 == 0) {
      Term _v_0 = 0;
      Term _o_0[1];
      if (spin_57(e, _o_0, _m_0, term_pak(CID____Spec_Atom, 0)) == 0) {
        return 0;
      }
      _v_0 = _o_0[0];
      u64 _nd_1 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_1 + 0] = rfc_seal(e, _v_0);
      e.mem[_nd_1 + 1] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
      r0 = term_ctr(CID____Spec_Pair, _nd_1);
      WL_RETN(1);
    } else {
      Term _p_1 = (_k_0 - 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _p_1;
        STK(1) = _m_0;
        STK(2) = FID_fullc_k414;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_fullc_k414, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_1;
        e.mem[_t_0 + 1] = _m_0;
        WL_CONT = term_tsk(FID_fullc_k414, _t_0);
        WL_IDX = 2;
      }
      r0 = _p_1;
      r1 = _m_0;
      _k_0 = r0;
      _m_0 = r1;
      WL_AGAIN(FID_fullc);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_fullc_k414)
    WL_POPN(2);
    Term _p_2 = STK(0);
    Term _m_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_fullc_k415;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_fullc_k415, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_fullc_k415, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_fullc)) {
      u64 _t_2 = task_node(e, FID_fullc, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _p_2;
      e.mem[_t_2 + 1] = _m_1;
      return term_tsk(FID_fullc, _t_2);
    }
    r0 = _p_2;
    r1 = _m_1;
    WL_JMP(FID_fullc);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_fullc_k415)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _h_2);
    e.mem[_nd_2 + 1] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID____Spec_Pair, _nd_2);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_dupt)
    Term _k_0 = r0;
    Term _w_0 = r1;
    WL_OPEN
    WL_SPIN
    if (_k_0 == 0) {
      r0 = _w_0;
      WL_RETN(1);
    } else {
      Term _p_0 = (_k_0 - 1);
      _w_0 = term_keep(e, _w_0, 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _p_0;
        STK(1) = _w_0;
        STK(2) = FID_dupt_k417;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_dupt_k417, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_0;
        e.mem[_t_0 + 1] = _w_0;
        WL_CONT = term_tsk(FID_dupt_k417, _t_0);
        WL_IDX = 2;
      }
      r0 = _p_0;
      r1 = _w_0;
      _k_0 = r0;
      _w_0 = r1;
      WL_AGAIN(FID_dupt);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_dupt_k417)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _w_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_dupt_k418;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_dupt_k418, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_dupt_k418, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_dupt)) {
      u64 _t_2 = task_node(e, FID_dupt, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _p_1;
      e.mem[_t_2 + 1] = _w_1;
      return term_tsk(FID_dupt, _t_2);
    }
    r0 = _p_1;
    r1 = _w_1;
    WL_JMP(FID_dupt);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_dupt_k418)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_2);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID____Spec_Both, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_full)
    Term _k_0 = r0;
    Term _leaf_0 = r1;
    WL_OPEN
    WL_SPIN
    if (_k_0 == 0) {
      r0 = _leaf_0;
      WL_RETN(1);
    } else {
      Term _p_0 = (_k_0 - 1);
      _leaf_0 = term_keep(e, _leaf_0, 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _p_0;
        STK(1) = _leaf_0;
        STK(2) = FID_full_k421;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_full_k421, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_0;
        e.mem[_t_0 + 1] = _leaf_0;
        WL_CONT = term_tsk(FID_full_k421, _t_0);
        WL_IDX = 2;
      }
      r0 = _p_0;
      r1 = _leaf_0;
      _k_0 = r0;
      _leaf_0 = r1;
      WL_AGAIN(FID_full);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_full_k421)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _leaf_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_full_k422;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_full_k422, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_full_k422, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_full)) {
      u64 _t_2 = task_node(e, FID_full, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _p_1;
      e.mem[_t_2 + 1] = _leaf_1;
      return term_tsk(FID_full, _t_2);
    }
    r0 = _p_1;
    r1 = _leaf_1;
    WL_JMP(FID_full);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_full_k422)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_2);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID____Spec_Pair, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_mapt)
    Term _k_0 = r0;
    Term _w_0 = r1;
    WL_OPEN
    WL_SPIN
    if (_k_0 == 0) {
      r0 = _w_0;
      WL_RETN(1);
    } else {
      Term _p_0 = (_k_0 - 1);
      _w_0 = term_keep(e, _w_0, 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _p_0;
        STK(1) = _w_0;
        STK(2) = FID_mapt_k425;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_mapt_k425, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_0;
        e.mem[_t_0 + 1] = _w_0;
        WL_CONT = term_tsk(FID_mapt_k425, _t_0);
        WL_IDX = 2;
      }
      r0 = _p_0;
      r1 = _w_0;
      _k_0 = r0;
      _w_0 = r1;
      WL_AGAIN(FID_mapt);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_mapt_k425)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _w_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_mapt_k426;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_mapt_k426, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_mapt_k426, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_mapt)) {
      u64 _t_2 = task_node(e, FID_mapt, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _p_1;
      e.mem[_t_2 + 1] = _w_1;
      return term_tsk(FID_mapt, _t_2);
    }
    r0 = _p_1;
    r1 = _w_1;
    WL_JMP(FID_mapt);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_mapt_k426)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, term_pak(CID____Spec_Left, 0));
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_2);
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, term_pak(CID____Spec_Right, 0));
    e.mem[_nd_1 + 1] = rfc_seal(e, _h_1);
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, term_ctr(CID____Spec_Then, _nd_0));
    e.mem[_nd_2 + 1] = rfc_seal(e, term_ctr(CID____Spec_Then, _nd_1));
    r0 = term_ctr(CID____Spec_Both, _nd_2);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_tw)
    Term _n_0 = r0;
    Term _f_0 = r1;
    WL_OPEN
    WL_SPIN
    if (_n_0 == 0) {
      r0 = _f_0;
      WL_RETN(1);
    } else {
      Term _p_0 = (_n_0 - 1);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_tw_k429;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_tw_k429, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_tw_k429, _t_0);
        WL_IDX = 0;
      }
      r0 = _p_0;
      r1 = _f_0;
      _n_0 = r0;
      _f_0 = r1;
      WL_AGAIN(FID_tw);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_tw_k429)
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_0);
    r0 = term_ctr(CID____Spec_Twice, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed)
    Term _chip_0 = r0;
    Term _j_0 = r1;
    Term _j_1 = r2;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_0 + 0] = _chip_0;
    e.mem[_nd_0 + 1] = _j_0;
    e.mem[_nd_0 + 2] = _j_1;
    r0 = term_clo(FID_timed_c454, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c454)
    Term _chip_1 = r0;
    Term _j_2 = r1;
    Term _j_3 = r2;
    Term _x_0 = r3;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_1 + 0] = _chip_1;
    e.mem[_nd_1 + 1] = _j_2;
    e.mem[_nd_1 + 2] = _j_3;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_20 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_20 + 1] = term_clo(FID_timed_c455, _nd_1);
      e.mem[_t_20 + 2] = _x_0;
      return term_tsk(FID_IO_bind, _t_20);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_timed_c455, _nd_1);
    r2 = _x_0;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c455)
    Term _chip_2 = r0;
    Term _j_4 = r1;
    Term _j_5 = r2;
    Term _x_1 = r3;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _chip_2;
      STK(1) = _j_5;
      STK(2) = _x_1;
      STK(3) = FID_timed_k456;
      WL_PUSHN(4);
    } else {
      u64 _t_0 = task_node(e, FID_timed_k456, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _chip_2;
      e.mem[_t_0 + 1] = _j_5;
      e.mem[_t_0 + 2] = _x_1;
      WL_CONT = term_tsk(FID_timed_k456, _t_0);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_of)) {
      u64 _t_1 = task_node(e, FID_Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _j_4;
      return term_tsk(FID_Telomare_of, _t_1);
    }
    r0 = _j_4;
    WL_JMP(FID_Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k456)
    WL_POPN(3);
    Term _chip_3 = STK(0);
    Term _j_6 = STK(1);
    Term _x_2 = STK(2);
    Term _p_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _chip_3;
      STK(1) = _x_2;
      STK(2) = FID_timed_k457;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_timed_k457, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _chip_3;
      e.mem[_t_2 + 1] = _x_2;
      WL_CONT = term_tsk(FID_timed_k457, _t_2);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_exec)) {
      u64 _t_3 = task_node(e, FID_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _chip_3;
      e.mem[_t_3 + 1] = _p_0;
      e.mem[_t_3 + 2] = _j_6;
      return term_tsk(FID_exec, _t_3);
    }
    r0 = _chip_3;
    r1 = _p_0;
    r2 = _j_6;
    WL_JMP(FID_exec);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k457)
    WL_POPN(2);
    Term _chip_4 = STK(0);
    Term _x_3 = STK(1);
    Term _r_0 = r0;
    WL_OPEN
    term_sink(e, _chip_4);
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = _x_3;
    e.mem[_nd_2 + 1] = _r_0;
    r0 = term_clo(FID_timed_c458, _nd_2);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c458)
    Term _x_5 = r0;
    Term _r_1 = r1;
    Term _x_4 = r2;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_58(e, _o_0, _r_1) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    u64 _nd_3 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_3 + 0] = _v_0;
    u64 _nd_4 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_4 + 0] = _x_5;
    e.mem[_nd_4 + 1] = _r_1;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_19 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_19 + 0] = term_clo(FID_IO_print_err, _nd_3);
      e.mem[_t_19 + 1] = term_clo(FID_timed_c459, _nd_4);
      e.mem[_t_19 + 2] = _x_4;
      return term_tsk(FID_IO_bind, _t_19);
    }
    r0 = term_clo(FID_IO_print_err, _nd_3);
    r1 = term_clo(FID_timed_c459, _nd_4);
    r2 = _x_4;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c459)
    Term _x_7 = r0;
    Term _r_2 = r1;
    Term _x_6 = r2;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_5 + 0] = _x_7;
    e.mem[_nd_5 + 1] = _r_2;
    r0 = term_clo(FID_timed_c460, _nd_5);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c460)
    Term _x_9 = r0;
    Term _r_3 = r1;
    Term _x_8 = r2;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_6 + 0] = _x_9;
    e.mem[_nd_6 + 1] = _r_3;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_18 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_18 + 1] = term_clo(FID_timed_c461, _nd_6);
      e.mem[_t_18 + 2] = _x_8;
      return term_tsk(FID_IO_bind, _t_18);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_timed_c461, _nd_6);
    r2 = _x_8;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c461)
    Term _x_11 = r0;
    Term _r_4 = r1;
    Term _x_10 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _x_11;
      STK(1) = _x_10;
      STK(2) = FID_timed_k462;
      WL_PUSHN(3);
    } else {
      u64 _t_4 = task_node(e, FID_timed_k462, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _x_11;
      e.mem[_t_4 + 1] = _x_10;
      WL_CONT = term_tsk(FID_timed_k462, _t_4);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_show)) {
      u64 _t_5 = task_node(e, FID_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _r_4;
      return term_tsk(FID_show, _t_5);
    }
    r0 = _r_4;
    WL_JMP(FID_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k462)
    WL_POPN(2);
    Term _x_12 = STK(0);
    Term _x_13 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_7 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_7 + 0] = _x_12;
    e.mem[_nd_7 + 1] = _x_13;
    e.mem[_nd_7 + 2] = _h_0;
    r0 = term_clo(FID_timed_c463, _nd_7);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c463)
    Term _x_15 = r0;
    Term _x_16 = r1;
    Term _h_1 = r2;
    Term _x_14 = r3;
    WL_OPEN
    u64 _nd_8 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_8 + 0] = _h_1;
    u64 _nd_9 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_9 + 0] = _x_15;
    e.mem[_nd_9 + 1] = _x_16;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_17 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_17 + 0] = term_clo(FID_IO_print, _nd_8);
      e.mem[_t_17 + 1] = term_clo(FID_timed_c464, _nd_9);
      e.mem[_t_17 + 2] = _x_14;
      return term_tsk(FID_IO_bind, _t_17);
    }
    r0 = term_clo(FID_IO_print, _nd_8);
    r1 = term_clo(FID_timed_c464, _nd_9);
    r2 = _x_14;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c464)
    Term _x_18 = r0;
    Term _x_19 = r1;
    Term _x_17 = r2;
    WL_OPEN
    u64 _nd_10 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_10 + 0] = _x_18;
    e.mem[_nd_10 + 1] = _x_19;
    r0 = term_clo(FID_timed_c465, _nd_10);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c465)
    Term _x_21 = r0;
    Term _x_22 = r1;
    Term _x_20 = r2;
    WL_OPEN
    u64 _nd_11 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_11 + 0] = _x_21;
    e.mem[_nd_11 + 1] = _x_22;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_16 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_16 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_16 + 1] = term_clo(FID_timed_c466, _nd_11);
      e.mem[_t_16 + 2] = _x_20;
      return term_tsk(FID_IO_bind, _t_16);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_timed_c466, _nd_11);
    r2 = _x_20;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c466)
    Term _x_24 = r0;
    Term _x_25 = r1;
    Term _x_23 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _x_25;
      STK(1) = _x_23;
      STK(2) = FID_timed_k467;
      WL_PUSHN(3);
    } else {
      u64 _t_6 = task_node(e, FID_timed_k467, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _x_25;
      e.mem[_t_6 + 1] = _x_23;
      WL_CONT = term_tsk(FID_timed_k467, _t_6);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Nat_show)) {
      u64 _t_7 = task_node(e, FID_Nat_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = (_x_25 < _x_24 ? 0 : _x_25 - _x_24);
      return term_tsk(FID_Nat_show, _t_7);
    }
    r0 = (_x_25 < _x_24 ? 0 : _x_25 - _x_24);
    WL_JMP(FID_Nat_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k467)
    WL_POPN(2);
    Term _x_26 = STK(0);
    Term _x_27 = STK(1);
    Term _h_2 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_2;
      STK(1) = FID_timed_k468;
      WL_PUSHN(2);
    } else {
      u64 _t_8 = task_node(e, FID_timed_k468, WL_CONT, WL_IDX, 1);
      e.mem[_t_8 + 0] = _h_2;
      WL_CONT = term_tsk(FID_timed_k468, _t_8);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Nat_show)) {
      u64 _t_9 = task_node(e, FID_Nat_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_9 + 0] = (_x_27 < _x_26 ? 0 : _x_27 - _x_26);
      return term_tsk(FID_Nat_show, _t_9);
    }
    r0 = (_x_27 < _x_26 ? 0 : _x_27 - _x_26);
    WL_JMP(FID_Nat_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k468)
    WL_POPN(1);
    Term _h_4 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_4;
      STK(1) = FID_timed_k469;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_timed_k469, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _h_4;
      WL_CONT = term_tsk(FID_timed_k469, _t_10);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_11 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_11 + 0] = term_ctr(CID_SCon, STAT_OFF + 80);
      e.mem[_t_11 + 1] = _h_3;
      return term_tsk(FID_String_append, _t_11);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 80);
    r1 = _h_3;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k469)
    WL_POPN(1);
    Term _h_6 = STK(0);
    Term _h_5 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_timed_k470;
      WL_PUSHN(1);
    } else {
      u64 _t_12 = task_node(e, FID_timed_k470, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_timed_k470, _t_12);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_13 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = _h_6;
      e.mem[_t_13 + 1] = _h_5;
      return term_tsk(FID_String_append, _t_13);
    }
    r0 = _h_6;
    r1 = _h_5;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k470)
    Term _h_7 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_timed_k471;
      WL_PUSHN(1);
    } else {
      u64 _t_14 = task_node(e, FID_timed_k471, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_timed_k471, _t_14);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_15 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_15 + 0] = term_ctr(CID_SCon, STAT_OFF + 84);
      e.mem[_t_15 + 1] = _h_7;
      return term_tsk(FID_String_append, _t_15);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 84);
    r1 = _h_7;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k471)
    Term _h_8 = r0;
    WL_OPEN
    u64 _nd_12 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_12 + 0] = _h_8;
    r0 = term_clo(FID_IO_print_err, _nd_12);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Nat_read)
    Term _s_0 = r0;
    WL_OPEN
    if (term_aux(_s_0) == CID_SNil) {
      r0 = 0;
      r1 = 0;
      WL_RETN(2);
    } else {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _s_0, 2, _fb_0);
      u32 _f_0 = _fb_0[0];
      Term _f_1 = _fb_0[1];
      Term _v_0 = 0;
      u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(2));
      e.mem[_nd_0 + 0] = rfc_seal(e, _f_0);
      e.mem[_nd_0 + 1] = rfc_seal(e, _f_1);
      Term _o_0[1];
      if (spin_59(e, _o_0, term_ctr(CID_SCon, _nd_0)) == 0) {
        return 0;
      }
      _v_0 = _o_0[0];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _v_0;
        STK(1) = FID_Nat_read_k486;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_Nat_read_k486, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _v_0;
        WL_CONT = term_tsk(FID_Nat_read_k486, _t_0);
        WL_IDX = 1;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Nat_read_fits)) {
        u64 _t_1 = task_node(e, FID_Nat_read_fits, WL_CONT, WL_IDX, 0);
        e.mem[_t_1 + 0] = _v_0;
        return term_tsk(FID_Nat_read_fits, _t_1);
      }
      r0 = _v_0;
      WL_JMP(FID_Nat_read_fits);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Nat_read_k486)
    WL_POPN(1);
    Term _v_1 = STK(0);
    u32 _h_0 = r0;
    WL_OPEN
    if (_h_0 == 1) {
      if (!DEVICE && !seq && fid_nofk(FID_Nat_read_go)) {
        u64 _t_2 = task_node(e, FID_Nat_read_go, WL_CONT, WL_IDX, 0);
        e.mem[_t_2 + 0] = _v_1;
        e.mem[_t_2 + 1] = 0;
        return term_tsk(FID_Nat_read_go, _t_2);
      }
      r0 = _v_1;
      r1 = 0;
      WL_JMP(FID_Nat_read_go);
    } else {
      term_sink(e, _v_1);
      r0 = 0;
      r1 = 0;
      WL_RETN(2);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Nat_show)
    Term _n_0 = r0;
    WL_OPEN
    u32 _v_0 = 0;
    Term _v_1 = 0;
    Term _a_0 = 10ull;
    Term _a_1 = (_a_0 == 0 ? 0 : _n_0 / _a_0);
    Term _a_2 = (_a_0 == 0 ? _n_0 : _n_0 % _a_0);
    Term _o_0[2];
    if (spin_46(e, _o_0, _a_1, _a_2) == 0) {
      return 0;
    }
    _v_0 = (u32)_o_0[0];
    _v_1 = _o_0[1];
    if (!DEVICE && !seq && fid_nofk(FID_Nat_show_fin)) {
      u64 _t_0 = task_node(e, FID_Nat_show_fin, WL_CONT, WL_IDX, 0);
      e.mem[_t_0 + 0] = _n_0;
      e.mem[_t_0 + 1] = term_pak(CID_SNil, 0);
      e.mem[_t_0 + 2] = _v_0;
      e.mem[_t_0 + 3] = _v_1;
      return term_tsk(FID_Nat_show_fin, _t_0);
    }
    r0 = _n_0;
    r1 = term_pak(CID_SNil, 0);
    r2 = _v_0;
    r3 = _v_1;
    WL_JMP(FID_Nat_show_fin);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_U32_show)
    u32 _a_0 = r0;
    WL_OPEN
    u32 _s_0 = U32_BIN(_a_0, ==, 0);
    if (_s_0 == 1) {
      r0 = term_ctr(CID_SCon, STAT_OFF + 59);
      WL_RETN(1);
    } else {
      if (!DEVICE && !seq && fid_nofk(FID_U32_show_go)) {
        u64 _t_0 = task_node(e, FID_U32_show_go, WL_CONT, WL_IDX, 0);
        e.mem[_t_0 + 0] = 10ull;
        e.mem[_t_0 + 1] = _a_0;
        e.mem[_t_0 + 2] = term_pak(CID_SNil, 0);
        return term_tsk(FID_U32_show_go, _t_0);
      }
      r0 = 10ull;
      r1 = _a_0;
      r2 = term_pak(CID_SNil, 0);
      WL_JMP(FID_U32_show_go);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_String_append)
    Term _a_0 = r0;
    Term _b_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_a_0) == CID_SNil) {
      r0 = _b_0;
      WL_RETN(1);
    } else {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _a_0, 2, _fb_0);
      u32 _f_0 = _fb_0[0];
      Term _f_1 = _fb_0[1];
      spare_free(e, cls_fit(2), _sp_0);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_0;
        STK(1) = FID_String_append_k491;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_String_append_k491, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_0;
        WL_CONT = term_tsk(FID_String_append_k491, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      r1 = _b_0;
      _a_0 = r0;
      _b_0 = r1;
      WL_AGAIN(FID_String_append);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_String_append_k491)
    WL_POPN(1);
    u32 _f_2 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _f_2);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_0);
    r0 = term_ctr(CID_SCon, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_run_all)
    Term _chip_0 = r0;
    Term _js_0 = r1;
    u32 _acc_0 = r2;
    WL_OPEN
    if (term_aux(_js_0) == CID_Nil) {
      term_sink(e, _chip_0);
      r0 = _acc_0;
      WL_RETN(1);
    } else {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _js_0, 2, _fb_0);
      Term _f_0 = _fb_0[0];
      Term _f_1 = _fb_0[1];
      Term _fb_1[2];
      u64 _sp_1 = ctr_take(e, _f_0, 2, _fb_1);
      Term _f_2 = _fb_1[0];
      Term _f_3 = _fb_1[1];
      spare_free(e, cls_fit(2), _sp_1);
      spare_free(e, cls_fit(2), _sp_0);
      if (seq) {
        WL_ROOM(5);
        STK(0) = _chip_0;
        STK(1) = _f_3;
        STK(2) = _f_1;
        STK(3) = _acc_0;
        STK(4) = FID_run_all_k493;
        WL_PUSHN(5);
      } else {
        u64 _t_0 = task_node(e, FID_run_all_k493, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _chip_0;
        e.mem[_t_0 + 1] = _f_3;
        e.mem[_t_0 + 2] = _f_1;
        e.mem[_t_0 + 3] = _acc_0;
        WL_CONT = term_tsk(FID_run_all_k493, _t_0);
        WL_IDX = 4;
      }
      if (!DEVICE && !seq && fid_nofk(FID_Telomare_of)) {
        u64 _t_1 = task_node(e, FID_Telomare_of, WL_CONT, WL_IDX, 0);
        e.mem[_t_1 + 0] = _f_2;
        return term_tsk(FID_Telomare_of, _t_1);
      }
      r0 = _f_2;
      WL_JMP(FID_Telomare_of);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_run_all_k493)
    WL_POPN(4);
    Term _chip_1 = STK(0);
    Term _f_4 = STK(1);
    Term _f_5 = STK(2);
    u32 _acc_1 = STK(3);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _chip_1;
      STK(1) = _f_5;
      STK(2) = _acc_1;
      STK(3) = FID_run_all_k494;
      WL_PUSHN(4);
    } else {
      u64 _t_2 = task_node(e, FID_run_all_k494, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _chip_1;
      e.mem[_t_2 + 1] = _f_5;
      e.mem[_t_2 + 2] = _acc_1;
      WL_CONT = term_tsk(FID_run_all_k494, _t_2);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_exec)) {
      u64 _t_3 = task_node(e, FID_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _chip_1;
      e.mem[_t_3 + 1] = _h_0;
      e.mem[_t_3 + 2] = _f_4;
      return term_tsk(FID_exec, _t_3);
    }
    r0 = _chip_1;
    r1 = _h_0;
    r2 = _f_4;
    WL_JMP(FID_exec);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_run_all_k494)
    WL_POPN(3);
    Term _chip_2 = STK(0);
    Term _f_6 = STK(1);
    u32 _acc_2 = STK(2);
    Term _h_1 = r0;
    WL_OPEN
    u32 _v_0 = 0;
    Term _o_0[1];
    if (spin_52(e, _o_0, _h_1, 0ull) == 0) {
      return 0;
    }
    term_sink(e, _h_1);
    _v_0 = (u32)_o_0[0];
    if (!DEVICE && !seq && fid_nofk(FID_run_all)) {
      u64 _t_4 = task_node(e, FID_run_all, WL_CONT, WL_IDX, 0);
      e.mem[_t_4 + 0] = _chip_2;
      e.mem[_t_4 + 1] = _f_6;
      e.mem[_t_4 + 2] = U32_BIN(_acc_2, +, _v_0);
      return term_tsk(FID_run_all, _t_4);
    }
    r0 = _chip_2;
    r1 = _f_6;
    r2 = U32_BIN(_acc_2, +, _v_0);
    WL_JMP(FID_run_all);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job)
    Term _name_0 = r0;
    Term _k_0 = r1;
    Term _m_0 = r2;
    WL_OPEN
    if (term_aux(_name_0) == CID_SCon) {
      u64 _sp_0 = term_peek(e.mem, _name_0);
      u32 _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      if (_f_0 == 117) {
        if (term_aux(_f_1) == CID_SCon) {
          u64 _sp_1 = term_peek(e.mem, _f_1);
          u32 _f_2 = e.mem[_sp_1 + 0];
          Term _f_3 = e.mem[_sp_1 + 1];
          if (_f_2 == 112) {
            if (term_aux(_f_3) == CID_SNil) {
              if (seq) {
                WL_ROOM(1);
                STK(0) = FID_job_k496;
                WL_PUSHN(1);
              } else {
                u64 _t_0 = task_node(e, FID_job_k496, WL_CONT, WL_IDX, 1);
                WL_CONT = term_tsk(FID_job_k496, _t_0);
                WL_IDX = 0;
              }
              if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                u64 _t_1 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                e.mem[_t_1 + 0] = _k_0;
                e.mem[_t_1 + 1] = term_ctr(CID____Spec_Both, STAT_OFF + 70);
                return term_tsk(FID_tw, _t_1);
              }
              r0 = _k_0;
              r1 = term_ctr(CID____Spec_Both, STAT_OFF + 70);
              WL_JMP(FID_tw);
            } else {
              r0 = term_pak(CID____Spec_Same, 0);
              r1 = term_pak(CID____Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _108_0 = ((_f_2 >> 0) & 1);
            u32 _109_0 = ((_f_2 >> 1) & 1);
            u32 _109_1 = ((_f_2 >> 2) & 1);
            u32 _109_2 = ((_f_2 >> 3) & 1);
            u32 _109_3 = ((_f_2 >> 4) & 1);
            u32 _109_4 = ((_f_2 >> 5) & 1);
            u32 _109_5 = ((_f_2 >> 6) & 1);
            u32 _109_6 = ((_f_2 >> 7) & 1);
            u32 _109_7 = ((_f_2 >> 8) & 1);
            u32 _109_8 = ((_f_2 >> 9) & 1);
            u32 _109_9 = ((_f_2 >> 10) & 1);
            u32 _109_10 = ((_f_2 >> 11) & 1);
            u32 _109_11 = ((_f_2 >> 12) & 1);
            u32 _109_12 = ((_f_2 >> 13) & 1);
            u32 _109_13 = ((_f_2 >> 14) & 1);
            u32 _109_14 = ((_f_2 >> 15) & 1);
            u32 _109_15 = ((_f_2 >> 16) & 1);
            u32 _109_16 = ((_f_2 >> 17) & 1);
            u32 _109_17 = ((_f_2 >> 18) & 1);
            u32 _109_18 = ((_f_2 >> 19) & 1);
            u32 _109_19 = ((_f_2 >> 20) & 1);
            u32 _109_20 = ((_f_2 >> 21) & 1);
            u32 _109_21 = ((_f_2 >> 22) & 1);
            u32 _109_22 = ((_f_2 >> 23) & 1);
            u32 _109_23 = ((_f_2 >> 24) & 1);
            u32 _109_24 = ((_f_2 >> 25) & 1);
            u32 _109_25 = ((_f_2 >> 26) & 1);
            u32 _109_26 = ((_f_2 >> 27) & 1);
            u32 _109_27 = ((_f_2 >> 28) & 1);
            u32 _109_28 = ((_f_2 >> 29) & 1);
            u32 _109_29 = ((_f_2 >> 30) & 1);
            u32 _109_30 = ((_f_2 >> 31) & 1);
            r0 = term_pak(CID____Spec_Same, 0);
            r1 = term_pak(CID____Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID____Spec_Same, 0);
          r1 = term_pak(CID____Spec_Atom, 0);
          WL_RETN(2);
        }
      } else if (_f_0 == 109) {
        if (term_aux(_f_1) == CID_SCon) {
          u64 _sp_2 = term_peek(e.mem, _f_1);
          u32 _f_4 = e.mem[_sp_2 + 0];
          Term _f_5 = e.mem[_sp_2 + 1];
          if (_f_4 == 97) {
            if (term_aux(_f_5) == CID_SCon) {
              u64 _sp_3 = term_peek(e.mem, _f_5);
              u32 _f_6 = e.mem[_sp_3 + 0];
              Term _f_7 = e.mem[_sp_3 + 1];
              if (_f_6 == 112) {
                if (term_aux(_f_7) == CID_SNil) {
                  if (seq) {
                    WL_ROOM(2);
                    STK(0) = _k_0;
                    STK(1) = FID_job_k497;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_2 = task_node(e, FID_job_k497, WL_CONT, WL_IDX, 1);
                    e.mem[_t_2 + 0] = _k_0;
                    WL_CONT = term_tsk(FID_job_k497, _t_2);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_3 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_3 + 0] = _m_0;
                    e.mem[_t_3 + 1] = term_ctr(CID____Spec_If, STAT_OFF + 67);
                    return term_tsk(FID_tw, _t_3);
                  }
                  r0 = _m_0;
                  r1 = term_ctr(CID____Spec_If, STAT_OFF + 67);
                  WL_JMP(FID_tw);
                } else {
                  r0 = term_pak(CID____Spec_Same, 0);
                  r1 = term_pak(CID____Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _300_0 = ((_f_6 >> 0) & 1);
                u32 _301_0 = ((_f_6 >> 1) & 1);
                u32 _301_1 = ((_f_6 >> 2) & 1);
                u32 _301_2 = ((_f_6 >> 3) & 1);
                u32 _301_3 = ((_f_6 >> 4) & 1);
                u32 _301_4 = ((_f_6 >> 5) & 1);
                u32 _301_5 = ((_f_6 >> 6) & 1);
                u32 _301_6 = ((_f_6 >> 7) & 1);
                u32 _301_7 = ((_f_6 >> 8) & 1);
                u32 _301_8 = ((_f_6 >> 9) & 1);
                u32 _301_9 = ((_f_6 >> 10) & 1);
                u32 _301_10 = ((_f_6 >> 11) & 1);
                u32 _301_11 = ((_f_6 >> 12) & 1);
                u32 _301_12 = ((_f_6 >> 13) & 1);
                u32 _301_13 = ((_f_6 >> 14) & 1);
                u32 _301_14 = ((_f_6 >> 15) & 1);
                u32 _301_15 = ((_f_6 >> 16) & 1);
                u32 _301_16 = ((_f_6 >> 17) & 1);
                u32 _301_17 = ((_f_6 >> 18) & 1);
                u32 _301_18 = ((_f_6 >> 19) & 1);
                u32 _301_19 = ((_f_6 >> 20) & 1);
                u32 _301_20 = ((_f_6 >> 21) & 1);
                u32 _301_21 = ((_f_6 >> 22) & 1);
                u32 _301_22 = ((_f_6 >> 23) & 1);
                u32 _301_23 = ((_f_6 >> 24) & 1);
                u32 _301_24 = ((_f_6 >> 25) & 1);
                u32 _301_25 = ((_f_6 >> 26) & 1);
                u32 _301_26 = ((_f_6 >> 27) & 1);
                u32 _301_27 = ((_f_6 >> 28) & 1);
                u32 _301_28 = ((_f_6 >> 29) & 1);
                u32 _301_29 = ((_f_6 >> 30) & 1);
                u32 _301_30 = ((_f_6 >> 31) & 1);
                r0 = term_pak(CID____Spec_Same, 0);
                r1 = term_pak(CID____Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID____Spec_Same, 0);
              r1 = term_pak(CID____Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _232_0 = ((_f_4 >> 0) & 1);
            u32 _233_0 = ((_f_4 >> 1) & 1);
            u32 _233_1 = ((_f_4 >> 2) & 1);
            u32 _233_2 = ((_f_4 >> 3) & 1);
            u32 _233_3 = ((_f_4 >> 4) & 1);
            u32 _233_4 = ((_f_4 >> 5) & 1);
            u32 _233_5 = ((_f_4 >> 6) & 1);
            u32 _233_6 = ((_f_4 >> 7) & 1);
            u32 _233_7 = ((_f_4 >> 8) & 1);
            u32 _233_8 = ((_f_4 >> 9) & 1);
            u32 _233_9 = ((_f_4 >> 10) & 1);
            u32 _233_10 = ((_f_4 >> 11) & 1);
            u32 _233_11 = ((_f_4 >> 12) & 1);
            u32 _233_12 = ((_f_4 >> 13) & 1);
            u32 _233_13 = ((_f_4 >> 14) & 1);
            u32 _233_14 = ((_f_4 >> 15) & 1);
            u32 _233_15 = ((_f_4 >> 16) & 1);
            u32 _233_16 = ((_f_4 >> 17) & 1);
            u32 _233_17 = ((_f_4 >> 18) & 1);
            u32 _233_18 = ((_f_4 >> 19) & 1);
            u32 _233_19 = ((_f_4 >> 20) & 1);
            u32 _233_20 = ((_f_4 >> 21) & 1);
            u32 _233_21 = ((_f_4 >> 22) & 1);
            u32 _233_22 = ((_f_4 >> 23) & 1);
            u32 _233_23 = ((_f_4 >> 24) & 1);
            u32 _233_24 = ((_f_4 >> 25) & 1);
            u32 _233_25 = ((_f_4 >> 26) & 1);
            u32 _233_26 = ((_f_4 >> 27) & 1);
            u32 _233_27 = ((_f_4 >> 28) & 1);
            u32 _233_28 = ((_f_4 >> 29) & 1);
            u32 _233_29 = ((_f_4 >> 30) & 1);
            u32 _233_30 = ((_f_4 >> 31) & 1);
            r0 = term_pak(CID____Spec_Same, 0);
            r1 = term_pak(CID____Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID____Spec_Same, 0);
          r1 = term_pak(CID____Spec_Atom, 0);
          WL_RETN(2);
        }
      } else if (_f_0 == 97) {
        if (term_aux(_f_1) == CID_SCon) {
          u64 _sp_4 = term_peek(e.mem, _f_1);
          u32 _f_8 = e.mem[_sp_4 + 0];
          Term _f_9 = e.mem[_sp_4 + 1];
          if (_f_8 == 100) {
            if (term_aux(_f_9) == CID_SCon) {
              u64 _sp_5 = term_peek(e.mem, _f_9);
              u32 _f_10 = e.mem[_sp_5 + 0];
              Term _f_11 = e.mem[_sp_5 + 1];
              if (_f_10 == 100) {
                if (term_aux(_f_11) == CID_SNil) {
                  if (seq) {
                    WL_ROOM(2);
                    STK(0) = _m_0;
                    STK(1) = FID_job_k500;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_8 = task_node(e, FID_job_k500, WL_CONT, WL_IDX, 1);
                    e.mem[_t_8 + 0] = _m_0;
                    WL_CONT = term_tsk(FID_job_k500, _t_8);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_9 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_9 + 0] = _k_0;
                    e.mem[_t_9 + 1] = term_ctr(CID____Spec_If, STAT_OFF + 67);
                    return term_tsk(FID_tw, _t_9);
                  }
                  r0 = _k_0;
                  r1 = term_ctr(CID____Spec_If, STAT_OFF + 67);
                  WL_JMP(FID_tw);
                } else {
                  r0 = term_pak(CID____Spec_Same, 0);
                  r1 = term_pak(CID____Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _494_0 = ((_f_10 >> 0) & 1);
                u32 _495_0 = ((_f_10 >> 1) & 1);
                u32 _495_1 = ((_f_10 >> 2) & 1);
                u32 _495_2 = ((_f_10 >> 3) & 1);
                u32 _495_3 = ((_f_10 >> 4) & 1);
                u32 _495_4 = ((_f_10 >> 5) & 1);
                u32 _495_5 = ((_f_10 >> 6) & 1);
                u32 _495_6 = ((_f_10 >> 7) & 1);
                u32 _495_7 = ((_f_10 >> 8) & 1);
                u32 _495_8 = ((_f_10 >> 9) & 1);
                u32 _495_9 = ((_f_10 >> 10) & 1);
                u32 _495_10 = ((_f_10 >> 11) & 1);
                u32 _495_11 = ((_f_10 >> 12) & 1);
                u32 _495_12 = ((_f_10 >> 13) & 1);
                u32 _495_13 = ((_f_10 >> 14) & 1);
                u32 _495_14 = ((_f_10 >> 15) & 1);
                u32 _495_15 = ((_f_10 >> 16) & 1);
                u32 _495_16 = ((_f_10 >> 17) & 1);
                u32 _495_17 = ((_f_10 >> 18) & 1);
                u32 _495_18 = ((_f_10 >> 19) & 1);
                u32 _495_19 = ((_f_10 >> 20) & 1);
                u32 _495_20 = ((_f_10 >> 21) & 1);
                u32 _495_21 = ((_f_10 >> 22) & 1);
                u32 _495_22 = ((_f_10 >> 23) & 1);
                u32 _495_23 = ((_f_10 >> 24) & 1);
                u32 _495_24 = ((_f_10 >> 25) & 1);
                u32 _495_25 = ((_f_10 >> 26) & 1);
                u32 _495_26 = ((_f_10 >> 27) & 1);
                u32 _495_27 = ((_f_10 >> 28) & 1);
                u32 _495_28 = ((_f_10 >> 29) & 1);
                u32 _495_29 = ((_f_10 >> 30) & 1);
                u32 _495_30 = ((_f_10 >> 31) & 1);
                r0 = term_pak(CID____Spec_Same, 0);
                r1 = term_pak(CID____Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID____Spec_Same, 0);
              r1 = term_pak(CID____Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _426_0 = ((_f_8 >> 0) & 1);
            u32 _427_0 = ((_f_8 >> 1) & 1);
            u32 _427_1 = ((_f_8 >> 2) & 1);
            u32 _427_2 = ((_f_8 >> 3) & 1);
            u32 _427_3 = ((_f_8 >> 4) & 1);
            u32 _427_4 = ((_f_8 >> 5) & 1);
            u32 _427_5 = ((_f_8 >> 6) & 1);
            u32 _427_6 = ((_f_8 >> 7) & 1);
            u32 _427_7 = ((_f_8 >> 8) & 1);
            u32 _427_8 = ((_f_8 >> 9) & 1);
            u32 _427_9 = ((_f_8 >> 10) & 1);
            u32 _427_10 = ((_f_8 >> 11) & 1);
            u32 _427_11 = ((_f_8 >> 12) & 1);
            u32 _427_12 = ((_f_8 >> 13) & 1);
            u32 _427_13 = ((_f_8 >> 14) & 1);
            u32 _427_14 = ((_f_8 >> 15) & 1);
            u32 _427_15 = ((_f_8 >> 16) & 1);
            u32 _427_16 = ((_f_8 >> 17) & 1);
            u32 _427_17 = ((_f_8 >> 18) & 1);
            u32 _427_18 = ((_f_8 >> 19) & 1);
            u32 _427_19 = ((_f_8 >> 20) & 1);
            u32 _427_20 = ((_f_8 >> 21) & 1);
            u32 _427_21 = ((_f_8 >> 22) & 1);
            u32 _427_22 = ((_f_8 >> 23) & 1);
            u32 _427_23 = ((_f_8 >> 24) & 1);
            u32 _427_24 = ((_f_8 >> 25) & 1);
            u32 _427_25 = ((_f_8 >> 26) & 1);
            u32 _427_26 = ((_f_8 >> 27) & 1);
            u32 _427_27 = ((_f_8 >> 28) & 1);
            u32 _427_28 = ((_f_8 >> 29) & 1);
            u32 _427_29 = ((_f_8 >> 30) & 1);
            u32 _427_30 = ((_f_8 >> 31) & 1);
            r0 = term_pak(CID____Spec_Same, 0);
            r1 = term_pak(CID____Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID____Spec_Same, 0);
          r1 = term_pak(CID____Spec_Atom, 0);
          WL_RETN(2);
        }
      } else if ((_f_0 & 1) == 1) {
        u32 _42_0 = ((_f_0 >> 1) & 1);
        u32 _43_0 = ((_f_0 >> 2) & 1);
        u32 _43_1 = ((_f_0 >> 3) & 1);
        u32 _43_2 = ((_f_0 >> 4) & 1);
        u32 _43_3 = ((_f_0 >> 5) & 1);
        u32 _43_4 = ((_f_0 >> 6) & 1);
        u32 _43_5 = ((_f_0 >> 7) & 1);
        u32 _43_6 = ((_f_0 >> 8) & 1);
        u32 _43_7 = ((_f_0 >> 9) & 1);
        u32 _43_8 = ((_f_0 >> 10) & 1);
        u32 _43_9 = ((_f_0 >> 11) & 1);
        u32 _43_10 = ((_f_0 >> 12) & 1);
        u32 _43_11 = ((_f_0 >> 13) & 1);
        u32 _43_12 = ((_f_0 >> 14) & 1);
        u32 _43_13 = ((_f_0 >> 15) & 1);
        u32 _43_14 = ((_f_0 >> 16) & 1);
        u32 _43_15 = ((_f_0 >> 17) & 1);
        u32 _43_16 = ((_f_0 >> 18) & 1);
        u32 _43_17 = ((_f_0 >> 19) & 1);
        u32 _43_18 = ((_f_0 >> 20) & 1);
        u32 _43_19 = ((_f_0 >> 21) & 1);
        u32 _43_20 = ((_f_0 >> 22) & 1);
        u32 _43_21 = ((_f_0 >> 23) & 1);
        u32 _43_22 = ((_f_0 >> 24) & 1);
        u32 _43_23 = ((_f_0 >> 25) & 1);
        u32 _43_24 = ((_f_0 >> 26) & 1);
        u32 _43_25 = ((_f_0 >> 27) & 1);
        u32 _43_26 = ((_f_0 >> 28) & 1);
        u32 _43_27 = ((_f_0 >> 29) & 1);
        u32 _43_28 = ((_f_0 >> 30) & 1);
        u32 _43_29 = ((_f_0 >> 31) & 1);
        r0 = term_pak(CID____Spec_Same, 0);
        r1 = term_pak(CID____Spec_Atom, 0);
        WL_RETN(2);
      } else if (_f_0 == 100) {
        if (term_aux(_f_1) == CID_SCon) {
          u64 _sp_6 = term_peek(e.mem, _f_1);
          u32 _f_12 = e.mem[_sp_6 + 0];
          Term _f_13 = e.mem[_sp_6 + 1];
          if (_f_12 == 111) {
            if (term_aux(_f_13) == CID_SCon) {
              u64 _sp_7 = term_peek(e.mem, _f_13);
              u32 _f_14 = e.mem[_sp_7 + 0];
              Term _f_15 = e.mem[_sp_7 + 1];
              if (_f_14 == 119) {
                if (term_aux(_f_15) == CID_SCon) {
                  u64 _sp_8 = term_peek(e.mem, _f_15);
                  u32 _f_16 = e.mem[_sp_8 + 0];
                  Term _f_17 = e.mem[_sp_8 + 1];
                  if (_f_16 == 110) {
                    if (term_aux(_f_17) == CID_SNil) {
                      if (seq) {
                        WL_ROOM(2);
                        STK(0) = _m_0;
                        STK(1) = FID_job_k501;
                        WL_PUSHN(2);
                      } else {
                        u64 _t_10 = task_node(e, FID_job_k501, WL_CONT, WL_IDX, 1);
                        e.mem[_t_10 + 0] = _m_0;
                        WL_CONT = term_tsk(FID_job_k501, _t_10);
                        WL_IDX = 1;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                        u64 _t_11 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                        e.mem[_t_11 + 0] = _k_0;
                        e.mem[_t_11 + 1] = term_ctr(CID____Spec_If, STAT_OFF + 112);
                        return term_tsk(FID_tw, _t_11);
                      }
                      r0 = _k_0;
                      r1 = term_ctr(CID____Spec_If, STAT_OFF + 112);
                      WL_JMP(FID_tw);
                    } else {
                      r0 = term_pak(CID____Spec_Same, 0);
                      r1 = term_pak(CID____Spec_Atom, 0);
                      WL_RETN(2);
                    }
                  } else {
                    u32 _760_0 = ((_f_16 >> 0) & 1);
                    u32 _761_0 = ((_f_16 >> 1) & 1);
                    u32 _761_1 = ((_f_16 >> 2) & 1);
                    u32 _761_2 = ((_f_16 >> 3) & 1);
                    u32 _761_3 = ((_f_16 >> 4) & 1);
                    u32 _761_4 = ((_f_16 >> 5) & 1);
                    u32 _761_5 = ((_f_16 >> 6) & 1);
                    u32 _761_6 = ((_f_16 >> 7) & 1);
                    u32 _761_7 = ((_f_16 >> 8) & 1);
                    u32 _761_8 = ((_f_16 >> 9) & 1);
                    u32 _761_9 = ((_f_16 >> 10) & 1);
                    u32 _761_10 = ((_f_16 >> 11) & 1);
                    u32 _761_11 = ((_f_16 >> 12) & 1);
                    u32 _761_12 = ((_f_16 >> 13) & 1);
                    u32 _761_13 = ((_f_16 >> 14) & 1);
                    u32 _761_14 = ((_f_16 >> 15) & 1);
                    u32 _761_15 = ((_f_16 >> 16) & 1);
                    u32 _761_16 = ((_f_16 >> 17) & 1);
                    u32 _761_17 = ((_f_16 >> 18) & 1);
                    u32 _761_18 = ((_f_16 >> 19) & 1);
                    u32 _761_19 = ((_f_16 >> 20) & 1);
                    u32 _761_20 = ((_f_16 >> 21) & 1);
                    u32 _761_21 = ((_f_16 >> 22) & 1);
                    u32 _761_22 = ((_f_16 >> 23) & 1);
                    u32 _761_23 = ((_f_16 >> 24) & 1);
                    u32 _761_24 = ((_f_16 >> 25) & 1);
                    u32 _761_25 = ((_f_16 >> 26) & 1);
                    u32 _761_26 = ((_f_16 >> 27) & 1);
                    u32 _761_27 = ((_f_16 >> 28) & 1);
                    u32 _761_28 = ((_f_16 >> 29) & 1);
                    u32 _761_29 = ((_f_16 >> 30) & 1);
                    u32 _761_30 = ((_f_16 >> 31) & 1);
                    r0 = term_pak(CID____Spec_Same, 0);
                    r1 = term_pak(CID____Spec_Atom, 0);
                    WL_RETN(2);
                  }
                } else {
                  r0 = term_pak(CID____Spec_Same, 0);
                  r1 = term_pak(CID____Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _692_0 = ((_f_14 >> 0) & 1);
                u32 _693_0 = ((_f_14 >> 1) & 1);
                u32 _693_1 = ((_f_14 >> 2) & 1);
                u32 _693_2 = ((_f_14 >> 3) & 1);
                u32 _693_3 = ((_f_14 >> 4) & 1);
                u32 _693_4 = ((_f_14 >> 5) & 1);
                u32 _693_5 = ((_f_14 >> 6) & 1);
                u32 _693_6 = ((_f_14 >> 7) & 1);
                u32 _693_7 = ((_f_14 >> 8) & 1);
                u32 _693_8 = ((_f_14 >> 9) & 1);
                u32 _693_9 = ((_f_14 >> 10) & 1);
                u32 _693_10 = ((_f_14 >> 11) & 1);
                u32 _693_11 = ((_f_14 >> 12) & 1);
                u32 _693_12 = ((_f_14 >> 13) & 1);
                u32 _693_13 = ((_f_14 >> 14) & 1);
                u32 _693_14 = ((_f_14 >> 15) & 1);
                u32 _693_15 = ((_f_14 >> 16) & 1);
                u32 _693_16 = ((_f_14 >> 17) & 1);
                u32 _693_17 = ((_f_14 >> 18) & 1);
                u32 _693_18 = ((_f_14 >> 19) & 1);
                u32 _693_19 = ((_f_14 >> 20) & 1);
                u32 _693_20 = ((_f_14 >> 21) & 1);
                u32 _693_21 = ((_f_14 >> 22) & 1);
                u32 _693_22 = ((_f_14 >> 23) & 1);
                u32 _693_23 = ((_f_14 >> 24) & 1);
                u32 _693_24 = ((_f_14 >> 25) & 1);
                u32 _693_25 = ((_f_14 >> 26) & 1);
                u32 _693_26 = ((_f_14 >> 27) & 1);
                u32 _693_27 = ((_f_14 >> 28) & 1);
                u32 _693_28 = ((_f_14 >> 29) & 1);
                u32 _693_29 = ((_f_14 >> 30) & 1);
                u32 _693_30 = ((_f_14 >> 31) & 1);
                r0 = term_pak(CID____Spec_Same, 0);
                r1 = term_pak(CID____Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID____Spec_Same, 0);
              r1 = term_pak(CID____Spec_Atom, 0);
              WL_RETN(2);
            }
          } else if ((_f_12 & 3) == 3) {
            u32 _628_0 = ((_f_12 >> 2) & 1);
            u32 _629_0 = ((_f_12 >> 3) & 1);
            u32 _629_1 = ((_f_12 >> 4) & 1);
            u32 _629_2 = ((_f_12 >> 5) & 1);
            u32 _629_3 = ((_f_12 >> 6) & 1);
            u32 _629_4 = ((_f_12 >> 7) & 1);
            u32 _629_5 = ((_f_12 >> 8) & 1);
            u32 _629_6 = ((_f_12 >> 9) & 1);
            u32 _629_7 = ((_f_12 >> 10) & 1);
            u32 _629_8 = ((_f_12 >> 11) & 1);
            u32 _629_9 = ((_f_12 >> 12) & 1);
            u32 _629_10 = ((_f_12 >> 13) & 1);
            u32 _629_11 = ((_f_12 >> 14) & 1);
            u32 _629_12 = ((_f_12 >> 15) & 1);
            u32 _629_13 = ((_f_12 >> 16) & 1);
            u32 _629_14 = ((_f_12 >> 17) & 1);
            u32 _629_15 = ((_f_12 >> 18) & 1);
            u32 _629_16 = ((_f_12 >> 19) & 1);
            u32 _629_17 = ((_f_12 >> 20) & 1);
            u32 _629_18 = ((_f_12 >> 21) & 1);
            u32 _629_19 = ((_f_12 >> 22) & 1);
            u32 _629_20 = ((_f_12 >> 23) & 1);
            u32 _629_21 = ((_f_12 >> 24) & 1);
            u32 _629_22 = ((_f_12 >> 25) & 1);
            u32 _629_23 = ((_f_12 >> 26) & 1);
            u32 _629_24 = ((_f_12 >> 27) & 1);
            u32 _629_25 = ((_f_12 >> 28) & 1);
            u32 _629_26 = ((_f_12 >> 29) & 1);
            u32 _629_27 = ((_f_12 >> 30) & 1);
            u32 _629_28 = ((_f_12 >> 31) & 1);
            r0 = term_pak(CID____Spec_Same, 0);
            r1 = term_pak(CID____Spec_Atom, 0);
            WL_RETN(2);
          } else if (_f_12 == 117) {
            if (term_aux(_f_13) == CID_SCon) {
              u64 _sp_9 = term_peek(e.mem, _f_13);
              u32 _f_18 = e.mem[_sp_9 + 0];
              Term _f_19 = e.mem[_sp_9 + 1];
              if (_f_18 == 112) {
                if (term_aux(_f_19) == CID_SNil) {
                  if (seq) {
                    WL_ROOM(2);
                    STK(0) = _k_0;
                    STK(1) = FID_job_k502;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_12 = task_node(e, FID_job_k502, WL_CONT, WL_IDX, 1);
                    e.mem[_t_12 + 0] = _k_0;
                    WL_CONT = term_tsk(FID_job_k502, _t_12);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_13 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_13 + 0] = _m_0;
                    e.mem[_t_13 + 1] = term_ctr(CID____Spec_If, STAT_OFF + 67);
                    return term_tsk(FID_tw, _t_13);
                  }
                  r0 = _m_0;
                  r1 = term_ctr(CID____Spec_If, STAT_OFF + 67);
                  WL_JMP(FID_tw);
                } else {
                  r0 = term_pak(CID____Spec_Same, 0);
                  r1 = term_pak(CID____Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _888_0 = ((_f_18 >> 0) & 1);
                u32 _889_0 = ((_f_18 >> 1) & 1);
                u32 _889_1 = ((_f_18 >> 2) & 1);
                u32 _889_2 = ((_f_18 >> 3) & 1);
                u32 _889_3 = ((_f_18 >> 4) & 1);
                u32 _889_4 = ((_f_18 >> 5) & 1);
                u32 _889_5 = ((_f_18 >> 6) & 1);
                u32 _889_6 = ((_f_18 >> 7) & 1);
                u32 _889_7 = ((_f_18 >> 8) & 1);
                u32 _889_8 = ((_f_18 >> 9) & 1);
                u32 _889_9 = ((_f_18 >> 10) & 1);
                u32 _889_10 = ((_f_18 >> 11) & 1);
                u32 _889_11 = ((_f_18 >> 12) & 1);
                u32 _889_12 = ((_f_18 >> 13) & 1);
                u32 _889_13 = ((_f_18 >> 14) & 1);
                u32 _889_14 = ((_f_18 >> 15) & 1);
                u32 _889_15 = ((_f_18 >> 16) & 1);
                u32 _889_16 = ((_f_18 >> 17) & 1);
                u32 _889_17 = ((_f_18 >> 18) & 1);
                u32 _889_18 = ((_f_18 >> 19) & 1);
                u32 _889_19 = ((_f_18 >> 20) & 1);
                u32 _889_20 = ((_f_18 >> 21) & 1);
                u32 _889_21 = ((_f_18 >> 22) & 1);
                u32 _889_22 = ((_f_18 >> 23) & 1);
                u32 _889_23 = ((_f_18 >> 24) & 1);
                u32 _889_24 = ((_f_18 >> 25) & 1);
                u32 _889_25 = ((_f_18 >> 26) & 1);
                u32 _889_26 = ((_f_18 >> 27) & 1);
                u32 _889_27 = ((_f_18 >> 28) & 1);
                u32 _889_28 = ((_f_18 >> 29) & 1);
                u32 _889_29 = ((_f_18 >> 30) & 1);
                u32 _889_30 = ((_f_18 >> 31) & 1);
                r0 = term_pak(CID____Spec_Same, 0);
                r1 = term_pak(CID____Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID____Spec_Same, 0);
              r1 = term_pak(CID____Spec_Atom, 0);
              WL_RETN(2);
            }
          } else if ((_f_12 & 3) == 1) {
            u32 _824_0 = ((_f_12 >> 2) & 1);
            u32 _825_0 = ((_f_12 >> 3) & 1);
            u32 _825_1 = ((_f_12 >> 4) & 1);
            u32 _825_2 = ((_f_12 >> 5) & 1);
            u32 _825_3 = ((_f_12 >> 6) & 1);
            u32 _825_4 = ((_f_12 >> 7) & 1);
            u32 _825_5 = ((_f_12 >> 8) & 1);
            u32 _825_6 = ((_f_12 >> 9) & 1);
            u32 _825_7 = ((_f_12 >> 10) & 1);
            u32 _825_8 = ((_f_12 >> 11) & 1);
            u32 _825_9 = ((_f_12 >> 12) & 1);
            u32 _825_10 = ((_f_12 >> 13) & 1);
            u32 _825_11 = ((_f_12 >> 14) & 1);
            u32 _825_12 = ((_f_12 >> 15) & 1);
            u32 _825_13 = ((_f_12 >> 16) & 1);
            u32 _825_14 = ((_f_12 >> 17) & 1);
            u32 _825_15 = ((_f_12 >> 18) & 1);
            u32 _825_16 = ((_f_12 >> 19) & 1);
            u32 _825_17 = ((_f_12 >> 20) & 1);
            u32 _825_18 = ((_f_12 >> 21) & 1);
            u32 _825_19 = ((_f_12 >> 22) & 1);
            u32 _825_20 = ((_f_12 >> 23) & 1);
            u32 _825_21 = ((_f_12 >> 24) & 1);
            u32 _825_22 = ((_f_12 >> 25) & 1);
            u32 _825_23 = ((_f_12 >> 26) & 1);
            u32 _825_24 = ((_f_12 >> 27) & 1);
            u32 _825_25 = ((_f_12 >> 28) & 1);
            u32 _825_26 = ((_f_12 >> 29) & 1);
            u32 _825_27 = ((_f_12 >> 30) & 1);
            u32 _825_28 = ((_f_12 >> 31) & 1);
            r0 = term_pak(CID____Spec_Same, 0);
            r1 = term_pak(CID____Spec_Atom, 0);
            WL_RETN(2);
          } else if (_f_12 == 98) {
            if (term_aux(_f_13) == CID_SCon) {
              u64 _sp_10 = term_peek(e.mem, _f_13);
              u32 _f_20 = e.mem[_sp_10 + 0];
              Term _f_21 = e.mem[_sp_10 + 1];
              if (_f_20 == 108) {
                if (term_aux(_f_21) == CID_SNil) {
                  if (seq) {
                    WL_ROOM(1);
                    STK(0) = FID_job_k504;
                    WL_PUSHN(1);
                  } else {
                    u64 _t_16 = task_node(e, FID_job_k504, WL_CONT, WL_IDX, 1);
                    WL_CONT = term_tsk(FID_job_k504, _t_16);
                    WL_IDX = 0;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_17 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_17 + 0] = _k_0;
                    e.mem[_t_17 + 1] = term_ctr(CID____Spec_Both, STAT_OFF + 115);
                    return term_tsk(FID_tw, _t_17);
                  }
                  r0 = _k_0;
                  r1 = term_ctr(CID____Spec_Both, STAT_OFF + 115);
                  WL_JMP(FID_tw);
                } else {
                  r0 = term_pak(CID____Spec_Same, 0);
                  r1 = term_pak(CID____Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _1018_0 = ((_f_20 >> 0) & 1);
                u32 _1019_0 = ((_f_20 >> 1) & 1);
                u32 _1019_1 = ((_f_20 >> 2) & 1);
                u32 _1019_2 = ((_f_20 >> 3) & 1);
                u32 _1019_3 = ((_f_20 >> 4) & 1);
                u32 _1019_4 = ((_f_20 >> 5) & 1);
                u32 _1019_5 = ((_f_20 >> 6) & 1);
                u32 _1019_6 = ((_f_20 >> 7) & 1);
                u32 _1019_7 = ((_f_20 >> 8) & 1);
                u32 _1019_8 = ((_f_20 >> 9) & 1);
                u32 _1019_9 = ((_f_20 >> 10) & 1);
                u32 _1019_10 = ((_f_20 >> 11) & 1);
                u32 _1019_11 = ((_f_20 >> 12) & 1);
                u32 _1019_12 = ((_f_20 >> 13) & 1);
                u32 _1019_13 = ((_f_20 >> 14) & 1);
                u32 _1019_14 = ((_f_20 >> 15) & 1);
                u32 _1019_15 = ((_f_20 >> 16) & 1);
                u32 _1019_16 = ((_f_20 >> 17) & 1);
                u32 _1019_17 = ((_f_20 >> 18) & 1);
                u32 _1019_18 = ((_f_20 >> 19) & 1);
                u32 _1019_19 = ((_f_20 >> 20) & 1);
                u32 _1019_20 = ((_f_20 >> 21) & 1);
                u32 _1019_21 = ((_f_20 >> 22) & 1);
                u32 _1019_22 = ((_f_20 >> 23) & 1);
                u32 _1019_23 = ((_f_20 >> 24) & 1);
                u32 _1019_24 = ((_f_20 >> 25) & 1);
                u32 _1019_25 = ((_f_20 >> 26) & 1);
                u32 _1019_26 = ((_f_20 >> 27) & 1);
                u32 _1019_27 = ((_f_20 >> 28) & 1);
                u32 _1019_28 = ((_f_20 >> 29) & 1);
                u32 _1019_29 = ((_f_20 >> 30) & 1);
                u32 _1019_30 = ((_f_20 >> 31) & 1);
                r0 = term_pak(CID____Spec_Same, 0);
                r1 = term_pak(CID____Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID____Spec_Same, 0);
              r1 = term_pak(CID____Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _952_0 = ((_f_12 >> 1) & 1);
            u32 _953_0 = ((_f_12 >> 2) & 1);
            u32 _953_1 = ((_f_12 >> 3) & 1);
            u32 _953_2 = ((_f_12 >> 4) & 1);
            u32 _953_3 = ((_f_12 >> 5) & 1);
            u32 _953_4 = ((_f_12 >> 6) & 1);
            u32 _953_5 = ((_f_12 >> 7) & 1);
            u32 _953_6 = ((_f_12 >> 8) & 1);
            u32 _953_7 = ((_f_12 >> 9) & 1);
            u32 _953_8 = ((_f_12 >> 10) & 1);
            u32 _953_9 = ((_f_12 >> 11) & 1);
            u32 _953_10 = ((_f_12 >> 12) & 1);
            u32 _953_11 = ((_f_12 >> 13) & 1);
            u32 _953_12 = ((_f_12 >> 14) & 1);
            u32 _953_13 = ((_f_12 >> 15) & 1);
            u32 _953_14 = ((_f_12 >> 16) & 1);
            u32 _953_15 = ((_f_12 >> 17) & 1);
            u32 _953_16 = ((_f_12 >> 18) & 1);
            u32 _953_17 = ((_f_12 >> 19) & 1);
            u32 _953_18 = ((_f_12 >> 20) & 1);
            u32 _953_19 = ((_f_12 >> 21) & 1);
            u32 _953_20 = ((_f_12 >> 22) & 1);
            u32 _953_21 = ((_f_12 >> 23) & 1);
            u32 _953_22 = ((_f_12 >> 24) & 1);
            u32 _953_23 = ((_f_12 >> 25) & 1);
            u32 _953_24 = ((_f_12 >> 26) & 1);
            u32 _953_25 = ((_f_12 >> 27) & 1);
            u32 _953_26 = ((_f_12 >> 28) & 1);
            u32 _953_27 = ((_f_12 >> 29) & 1);
            u32 _953_28 = ((_f_12 >> 30) & 1);
            u32 _953_29 = ((_f_12 >> 31) & 1);
            r0 = term_pak(CID____Spec_Same, 0);
            r1 = term_pak(CID____Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID____Spec_Same, 0);
          r1 = term_pak(CID____Spec_Atom, 0);
          WL_RETN(2);
        }
      } else if (_f_0 == 116) {
        if (term_aux(_f_1) == CID_SCon) {
          u64 _sp_11 = term_peek(e.mem, _f_1);
          u32 _f_22 = e.mem[_sp_11 + 0];
          Term _f_23 = e.mem[_sp_11 + 1];
          if (_f_22 == 114) {
            if (term_aux(_f_23) == CID_SCon) {
              u64 _sp_12 = term_peek(e.mem, _f_23);
              u32 _f_24 = e.mem[_sp_12 + 0];
              Term _f_25 = e.mem[_sp_12 + 1];
              if (_f_24 == 101) {
                if (term_aux(_f_25) == CID_SCon) {
                  u64 _sp_13 = term_peek(e.mem, _f_25);
                  u32 _f_26 = e.mem[_sp_13 + 0];
                  Term _f_27 = e.mem[_sp_13 + 1];
                  if (_f_26 == 101) {
                    if (term_aux(_f_27) == CID_SNil) {
                      if (seq) {
                        WL_ROOM(3);
                        STK(0) = _k_0;
                        STK(1) = _m_0;
                        STK(2) = FID_job_k505;
                        WL_PUSHN(3);
                      } else {
                        u64 _t_18 = task_node(e, FID_job_k505, WL_CONT, WL_IDX, 1);
                        e.mem[_t_18 + 0] = _k_0;
                        e.mem[_t_18 + 1] = _m_0;
                        WL_CONT = term_tsk(FID_job_k505, _t_18);
                        WL_IDX = 2;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                        u64 _t_19 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                        e.mem[_t_19 + 0] = 20ull;
                        e.mem[_t_19 + 1] = term_ctr(CID____Spec_If, STAT_OFF + 67);
                        return term_tsk(FID_tw, _t_19);
                      }
                      r0 = 20ull;
                      r1 = term_ctr(CID____Spec_If, STAT_OFF + 67);
                      WL_JMP(FID_tw);
                    } else {
                      r0 = term_pak(CID____Spec_Same, 0);
                      r1 = term_pak(CID____Spec_Atom, 0);
                      WL_RETN(2);
                    }
                  } else {
                    u32 _1276_0 = ((_f_26 >> 0) & 1);
                    u32 _1277_0 = ((_f_26 >> 1) & 1);
                    u32 _1277_1 = ((_f_26 >> 2) & 1);
                    u32 _1277_2 = ((_f_26 >> 3) & 1);
                    u32 _1277_3 = ((_f_26 >> 4) & 1);
                    u32 _1277_4 = ((_f_26 >> 5) & 1);
                    u32 _1277_5 = ((_f_26 >> 6) & 1);
                    u32 _1277_6 = ((_f_26 >> 7) & 1);
                    u32 _1277_7 = ((_f_26 >> 8) & 1);
                    u32 _1277_8 = ((_f_26 >> 9) & 1);
                    u32 _1277_9 = ((_f_26 >> 10) & 1);
                    u32 _1277_10 = ((_f_26 >> 11) & 1);
                    u32 _1277_11 = ((_f_26 >> 12) & 1);
                    u32 _1277_12 = ((_f_26 >> 13) & 1);
                    u32 _1277_13 = ((_f_26 >> 14) & 1);
                    u32 _1277_14 = ((_f_26 >> 15) & 1);
                    u32 _1277_15 = ((_f_26 >> 16) & 1);
                    u32 _1277_16 = ((_f_26 >> 17) & 1);
                    u32 _1277_17 = ((_f_26 >> 18) & 1);
                    u32 _1277_18 = ((_f_26 >> 19) & 1);
                    u32 _1277_19 = ((_f_26 >> 20) & 1);
                    u32 _1277_20 = ((_f_26 >> 21) & 1);
                    u32 _1277_21 = ((_f_26 >> 22) & 1);
                    u32 _1277_22 = ((_f_26 >> 23) & 1);
                    u32 _1277_23 = ((_f_26 >> 24) & 1);
                    u32 _1277_24 = ((_f_26 >> 25) & 1);
                    u32 _1277_25 = ((_f_26 >> 26) & 1);
                    u32 _1277_26 = ((_f_26 >> 27) & 1);
                    u32 _1277_27 = ((_f_26 >> 28) & 1);
                    u32 _1277_28 = ((_f_26 >> 29) & 1);
                    u32 _1277_29 = ((_f_26 >> 30) & 1);
                    u32 _1277_30 = ((_f_26 >> 31) & 1);
                    r0 = term_pak(CID____Spec_Same, 0);
                    r1 = term_pak(CID____Spec_Atom, 0);
                    WL_RETN(2);
                  }
                } else {
                  r0 = term_pak(CID____Spec_Same, 0);
                  r1 = term_pak(CID____Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _1208_0 = ((_f_24 >> 0) & 1);
                u32 _1209_0 = ((_f_24 >> 1) & 1);
                u32 _1209_1 = ((_f_24 >> 2) & 1);
                u32 _1209_2 = ((_f_24 >> 3) & 1);
                u32 _1209_3 = ((_f_24 >> 4) & 1);
                u32 _1209_4 = ((_f_24 >> 5) & 1);
                u32 _1209_5 = ((_f_24 >> 6) & 1);
                u32 _1209_6 = ((_f_24 >> 7) & 1);
                u32 _1209_7 = ((_f_24 >> 8) & 1);
                u32 _1209_8 = ((_f_24 >> 9) & 1);
                u32 _1209_9 = ((_f_24 >> 10) & 1);
                u32 _1209_10 = ((_f_24 >> 11) & 1);
                u32 _1209_11 = ((_f_24 >> 12) & 1);
                u32 _1209_12 = ((_f_24 >> 13) & 1);
                u32 _1209_13 = ((_f_24 >> 14) & 1);
                u32 _1209_14 = ((_f_24 >> 15) & 1);
                u32 _1209_15 = ((_f_24 >> 16) & 1);
                u32 _1209_16 = ((_f_24 >> 17) & 1);
                u32 _1209_17 = ((_f_24 >> 18) & 1);
                u32 _1209_18 = ((_f_24 >> 19) & 1);
                u32 _1209_19 = ((_f_24 >> 20) & 1);
                u32 _1209_20 = ((_f_24 >> 21) & 1);
                u32 _1209_21 = ((_f_24 >> 22) & 1);
                u32 _1209_22 = ((_f_24 >> 23) & 1);
                u32 _1209_23 = ((_f_24 >> 24) & 1);
                u32 _1209_24 = ((_f_24 >> 25) & 1);
                u32 _1209_25 = ((_f_24 >> 26) & 1);
                u32 _1209_26 = ((_f_24 >> 27) & 1);
                u32 _1209_27 = ((_f_24 >> 28) & 1);
                u32 _1209_28 = ((_f_24 >> 29) & 1);
                u32 _1209_29 = ((_f_24 >> 30) & 1);
                u32 _1209_30 = ((_f_24 >> 31) & 1);
                r0 = term_pak(CID____Spec_Same, 0);
                r1 = term_pak(CID____Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID____Spec_Same, 0);
              r1 = term_pak(CID____Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _1140_0 = ((_f_22 >> 0) & 1);
            u32 _1141_0 = ((_f_22 >> 1) & 1);
            u32 _1141_1 = ((_f_22 >> 2) & 1);
            u32 _1141_2 = ((_f_22 >> 3) & 1);
            u32 _1141_3 = ((_f_22 >> 4) & 1);
            u32 _1141_4 = ((_f_22 >> 5) & 1);
            u32 _1141_5 = ((_f_22 >> 6) & 1);
            u32 _1141_6 = ((_f_22 >> 7) & 1);
            u32 _1141_7 = ((_f_22 >> 8) & 1);
            u32 _1141_8 = ((_f_22 >> 9) & 1);
            u32 _1141_9 = ((_f_22 >> 10) & 1);
            u32 _1141_10 = ((_f_22 >> 11) & 1);
            u32 _1141_11 = ((_f_22 >> 12) & 1);
            u32 _1141_12 = ((_f_22 >> 13) & 1);
            u32 _1141_13 = ((_f_22 >> 14) & 1);
            u32 _1141_14 = ((_f_22 >> 15) & 1);
            u32 _1141_15 = ((_f_22 >> 16) & 1);
            u32 _1141_16 = ((_f_22 >> 17) & 1);
            u32 _1141_17 = ((_f_22 >> 18) & 1);
            u32 _1141_18 = ((_f_22 >> 19) & 1);
            u32 _1141_19 = ((_f_22 >> 20) & 1);
            u32 _1141_20 = ((_f_22 >> 21) & 1);
            u32 _1141_21 = ((_f_22 >> 22) & 1);
            u32 _1141_22 = ((_f_22 >> 23) & 1);
            u32 _1141_23 = ((_f_22 >> 24) & 1);
            u32 _1141_24 = ((_f_22 >> 25) & 1);
            u32 _1141_25 = ((_f_22 >> 26) & 1);
            u32 _1141_26 = ((_f_22 >> 27) & 1);
            u32 _1141_27 = ((_f_22 >> 28) & 1);
            u32 _1141_28 = ((_f_22 >> 29) & 1);
            u32 _1141_29 = ((_f_22 >> 30) & 1);
            u32 _1141_30 = ((_f_22 >> 31) & 1);
            r0 = term_pak(CID____Spec_Same, 0);
            r1 = term_pak(CID____Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID____Spec_Same, 0);
          r1 = term_pak(CID____Spec_Atom, 0);
          WL_RETN(2);
        }
      } else if (_f_0 == 108) {
        if (term_aux(_f_1) == CID_SCon) {
          u64 _sp_14 = term_peek(e.mem, _f_1);
          u32 _f_28 = e.mem[_sp_14 + 0];
          Term _f_29 = e.mem[_sp_14 + 1];
          if (_f_28 == 97) {
            if (term_aux(_f_29) == CID_SCon) {
              u64 _sp_15 = term_peek(e.mem, _f_29);
              u32 _f_30 = e.mem[_sp_15 + 0];
              Term _f_31 = e.mem[_sp_15 + 1];
              if (_f_30 == 122) {
                if (term_aux(_f_31) == CID_SCon) {
                  u64 _sp_16 = term_peek(e.mem, _f_31);
                  u32 _f_32 = e.mem[_sp_16 + 0];
                  Term _f_33 = e.mem[_sp_16 + 1];
                  if (_f_32 == 121) {
                    if (term_aux(_f_33) == CID_SNil) {
                      if (seq) {
                        WL_ROOM(2);
                        STK(0) = _k_0;
                        STK(1) = FID_job_k508;
                        WL_PUSHN(2);
                      } else {
                        u64 _t_24 = task_node(e, FID_job_k508, WL_CONT, WL_IDX, 1);
                        e.mem[_t_24 + 0] = _k_0;
                        WL_CONT = term_tsk(FID_job_k508, _t_24);
                        WL_IDX = 1;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                        u64 _t_25 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                        e.mem[_t_25 + 0] = _m_0;
                        e.mem[_t_25 + 1] = term_ctr(CID____Spec_If, STAT_OFF + 67);
                        return term_tsk(FID_tw, _t_25);
                      }
                      r0 = _m_0;
                      r1 = term_ctr(CID____Spec_If, STAT_OFF + 67);
                      WL_JMP(FID_tw);
                    } else {
                      r0 = term_pak(CID____Spec_Same, 0);
                      r1 = term_pak(CID____Spec_Atom, 0);
                      WL_RETN(2);
                    }
                  } else {
                    u32 _1536_0 = ((_f_32 >> 0) & 1);
                    u32 _1537_0 = ((_f_32 >> 1) & 1);
                    u32 _1537_1 = ((_f_32 >> 2) & 1);
                    u32 _1537_2 = ((_f_32 >> 3) & 1);
                    u32 _1537_3 = ((_f_32 >> 4) & 1);
                    u32 _1537_4 = ((_f_32 >> 5) & 1);
                    u32 _1537_5 = ((_f_32 >> 6) & 1);
                    u32 _1537_6 = ((_f_32 >> 7) & 1);
                    u32 _1537_7 = ((_f_32 >> 8) & 1);
                    u32 _1537_8 = ((_f_32 >> 9) & 1);
                    u32 _1537_9 = ((_f_32 >> 10) & 1);
                    u32 _1537_10 = ((_f_32 >> 11) & 1);
                    u32 _1537_11 = ((_f_32 >> 12) & 1);
                    u32 _1537_12 = ((_f_32 >> 13) & 1);
                    u32 _1537_13 = ((_f_32 >> 14) & 1);
                    u32 _1537_14 = ((_f_32 >> 15) & 1);
                    u32 _1537_15 = ((_f_32 >> 16) & 1);
                    u32 _1537_16 = ((_f_32 >> 17) & 1);
                    u32 _1537_17 = ((_f_32 >> 18) & 1);
                    u32 _1537_18 = ((_f_32 >> 19) & 1);
                    u32 _1537_19 = ((_f_32 >> 20) & 1);
                    u32 _1537_20 = ((_f_32 >> 21) & 1);
                    u32 _1537_21 = ((_f_32 >> 22) & 1);
                    u32 _1537_22 = ((_f_32 >> 23) & 1);
                    u32 _1537_23 = ((_f_32 >> 24) & 1);
                    u32 _1537_24 = ((_f_32 >> 25) & 1);
                    u32 _1537_25 = ((_f_32 >> 26) & 1);
                    u32 _1537_26 = ((_f_32 >> 27) & 1);
                    u32 _1537_27 = ((_f_32 >> 28) & 1);
                    u32 _1537_28 = ((_f_32 >> 29) & 1);
                    u32 _1537_29 = ((_f_32 >> 30) & 1);
                    u32 _1537_30 = ((_f_32 >> 31) & 1);
                    r0 = term_pak(CID____Spec_Same, 0);
                    r1 = term_pak(CID____Spec_Atom, 0);
                    WL_RETN(2);
                  }
                } else {
                  r0 = term_pak(CID____Spec_Same, 0);
                  r1 = term_pak(CID____Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _1468_0 = ((_f_30 >> 0) & 1);
                u32 _1469_0 = ((_f_30 >> 1) & 1);
                u32 _1469_1 = ((_f_30 >> 2) & 1);
                u32 _1469_2 = ((_f_30 >> 3) & 1);
                u32 _1469_3 = ((_f_30 >> 4) & 1);
                u32 _1469_4 = ((_f_30 >> 5) & 1);
                u32 _1469_5 = ((_f_30 >> 6) & 1);
                u32 _1469_6 = ((_f_30 >> 7) & 1);
                u32 _1469_7 = ((_f_30 >> 8) & 1);
                u32 _1469_8 = ((_f_30 >> 9) & 1);
                u32 _1469_9 = ((_f_30 >> 10) & 1);
                u32 _1469_10 = ((_f_30 >> 11) & 1);
                u32 _1469_11 = ((_f_30 >> 12) & 1);
                u32 _1469_12 = ((_f_30 >> 13) & 1);
                u32 _1469_13 = ((_f_30 >> 14) & 1);
                u32 _1469_14 = ((_f_30 >> 15) & 1);
                u32 _1469_15 = ((_f_30 >> 16) & 1);
                u32 _1469_16 = ((_f_30 >> 17) & 1);
                u32 _1469_17 = ((_f_30 >> 18) & 1);
                u32 _1469_18 = ((_f_30 >> 19) & 1);
                u32 _1469_19 = ((_f_30 >> 20) & 1);
                u32 _1469_20 = ((_f_30 >> 21) & 1);
                u32 _1469_21 = ((_f_30 >> 22) & 1);
                u32 _1469_22 = ((_f_30 >> 23) & 1);
                u32 _1469_23 = ((_f_30 >> 24) & 1);
                u32 _1469_24 = ((_f_30 >> 25) & 1);
                u32 _1469_25 = ((_f_30 >> 26) & 1);
                u32 _1469_26 = ((_f_30 >> 27) & 1);
                u32 _1469_27 = ((_f_30 >> 28) & 1);
                u32 _1469_28 = ((_f_30 >> 29) & 1);
                u32 _1469_29 = ((_f_30 >> 30) & 1);
                u32 _1469_30 = ((_f_30 >> 31) & 1);
                r0 = term_pak(CID____Spec_Same, 0);
                r1 = term_pak(CID____Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID____Spec_Same, 0);
              r1 = term_pak(CID____Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _1400_0 = ((_f_28 >> 0) & 1);
            u32 _1401_0 = ((_f_28 >> 1) & 1);
            u32 _1401_1 = ((_f_28 >> 2) & 1);
            u32 _1401_2 = ((_f_28 >> 3) & 1);
            u32 _1401_3 = ((_f_28 >> 4) & 1);
            u32 _1401_4 = ((_f_28 >> 5) & 1);
            u32 _1401_5 = ((_f_28 >> 6) & 1);
            u32 _1401_6 = ((_f_28 >> 7) & 1);
            u32 _1401_7 = ((_f_28 >> 8) & 1);
            u32 _1401_8 = ((_f_28 >> 9) & 1);
            u32 _1401_9 = ((_f_28 >> 10) & 1);
            u32 _1401_10 = ((_f_28 >> 11) & 1);
            u32 _1401_11 = ((_f_28 >> 12) & 1);
            u32 _1401_12 = ((_f_28 >> 13) & 1);
            u32 _1401_13 = ((_f_28 >> 14) & 1);
            u32 _1401_14 = ((_f_28 >> 15) & 1);
            u32 _1401_15 = ((_f_28 >> 16) & 1);
            u32 _1401_16 = ((_f_28 >> 17) & 1);
            u32 _1401_17 = ((_f_28 >> 18) & 1);
            u32 _1401_18 = ((_f_28 >> 19) & 1);
            u32 _1401_19 = ((_f_28 >> 20) & 1);
            u32 _1401_20 = ((_f_28 >> 21) & 1);
            u32 _1401_21 = ((_f_28 >> 22) & 1);
            u32 _1401_22 = ((_f_28 >> 23) & 1);
            u32 _1401_23 = ((_f_28 >> 24) & 1);
            u32 _1401_24 = ((_f_28 >> 25) & 1);
            u32 _1401_25 = ((_f_28 >> 26) & 1);
            u32 _1401_26 = ((_f_28 >> 27) & 1);
            u32 _1401_27 = ((_f_28 >> 28) & 1);
            u32 _1401_28 = ((_f_28 >> 29) & 1);
            u32 _1401_29 = ((_f_28 >> 30) & 1);
            u32 _1401_30 = ((_f_28 >> 31) & 1);
            r0 = term_pak(CID____Spec_Same, 0);
            r1 = term_pak(CID____Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID____Spec_Same, 0);
          r1 = term_pak(CID____Spec_Atom, 0);
          WL_RETN(2);
        }
      } else if (_f_0 == 112) {
        if (term_aux(_f_1) == CID_SCon) {
          u64 _sp_17 = term_peek(e.mem, _f_1);
          u32 _f_34 = e.mem[_sp_17 + 0];
          Term _f_35 = e.mem[_sp_17 + 1];
          if (_f_34 == 111) {
            if (term_aux(_f_35) == CID_SCon) {
              u64 _sp_18 = term_peek(e.mem, _f_35);
              u32 _f_36 = e.mem[_sp_18 + 0];
              Term _f_37 = e.mem[_sp_18 + 1];
              if (_f_36 == 110) {
                if (term_aux(_f_37) == CID_SCon) {
                  u64 _sp_19 = term_peek(e.mem, _f_37);
                  u32 _f_38 = e.mem[_sp_19 + 0];
                  Term _f_39 = e.mem[_sp_19 + 1];
                  if (_f_38 == 103) {
                    if (term_aux(_f_39) == CID_SNil) {
                      if (seq) {
                        WL_ROOM(2);
                        STK(0) = _m_0;
                        STK(1) = FID_job_k511;
                        WL_PUSHN(2);
                      } else {
                        u64 _t_30 = task_node(e, FID_job_k511, WL_CONT, WL_IDX, 1);
                        e.mem[_t_30 + 0] = _m_0;
                        WL_CONT = term_tsk(FID_job_k511, _t_30);
                        WL_IDX = 1;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                        u64 _t_31 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                        e.mem[_t_31 + 0] = _k_0;
                        e.mem[_t_31 + 1] = term_ctr(CID____Spec_If, STAT_OFF + 119);
                        return term_tsk(FID_tw, _t_31);
                      }
                      r0 = _k_0;
                      r1 = term_ctr(CID____Spec_If, STAT_OFF + 119);
                      WL_JMP(FID_tw);
                    } else {
                      r0 = term_pak(CID____Spec_Same, 0);
                      r1 = term_pak(CID____Spec_Atom, 0);
                      WL_RETN(2);
                    }
                  } else {
                    u32 _1798_0 = ((_f_38 >> 0) & 1);
                    u32 _1799_0 = ((_f_38 >> 1) & 1);
                    u32 _1799_1 = ((_f_38 >> 2) & 1);
                    u32 _1799_2 = ((_f_38 >> 3) & 1);
                    u32 _1799_3 = ((_f_38 >> 4) & 1);
                    u32 _1799_4 = ((_f_38 >> 5) & 1);
                    u32 _1799_5 = ((_f_38 >> 6) & 1);
                    u32 _1799_6 = ((_f_38 >> 7) & 1);
                    u32 _1799_7 = ((_f_38 >> 8) & 1);
                    u32 _1799_8 = ((_f_38 >> 9) & 1);
                    u32 _1799_9 = ((_f_38 >> 10) & 1);
                    u32 _1799_10 = ((_f_38 >> 11) & 1);
                    u32 _1799_11 = ((_f_38 >> 12) & 1);
                    u32 _1799_12 = ((_f_38 >> 13) & 1);
                    u32 _1799_13 = ((_f_38 >> 14) & 1);
                    u32 _1799_14 = ((_f_38 >> 15) & 1);
                    u32 _1799_15 = ((_f_38 >> 16) & 1);
                    u32 _1799_16 = ((_f_38 >> 17) & 1);
                    u32 _1799_17 = ((_f_38 >> 18) & 1);
                    u32 _1799_18 = ((_f_38 >> 19) & 1);
                    u32 _1799_19 = ((_f_38 >> 20) & 1);
                    u32 _1799_20 = ((_f_38 >> 21) & 1);
                    u32 _1799_21 = ((_f_38 >> 22) & 1);
                    u32 _1799_22 = ((_f_38 >> 23) & 1);
                    u32 _1799_23 = ((_f_38 >> 24) & 1);
                    u32 _1799_24 = ((_f_38 >> 25) & 1);
                    u32 _1799_25 = ((_f_38 >> 26) & 1);
                    u32 _1799_26 = ((_f_38 >> 27) & 1);
                    u32 _1799_27 = ((_f_38 >> 28) & 1);
                    u32 _1799_28 = ((_f_38 >> 29) & 1);
                    u32 _1799_29 = ((_f_38 >> 30) & 1);
                    u32 _1799_30 = ((_f_38 >> 31) & 1);
                    r0 = term_pak(CID____Spec_Same, 0);
                    r1 = term_pak(CID____Spec_Atom, 0);
                    WL_RETN(2);
                  }
                } else {
                  r0 = term_pak(CID____Spec_Same, 0);
                  r1 = term_pak(CID____Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _1730_0 = ((_f_36 >> 0) & 1);
                u32 _1731_0 = ((_f_36 >> 1) & 1);
                u32 _1731_1 = ((_f_36 >> 2) & 1);
                u32 _1731_2 = ((_f_36 >> 3) & 1);
                u32 _1731_3 = ((_f_36 >> 4) & 1);
                u32 _1731_4 = ((_f_36 >> 5) & 1);
                u32 _1731_5 = ((_f_36 >> 6) & 1);
                u32 _1731_6 = ((_f_36 >> 7) & 1);
                u32 _1731_7 = ((_f_36 >> 8) & 1);
                u32 _1731_8 = ((_f_36 >> 9) & 1);
                u32 _1731_9 = ((_f_36 >> 10) & 1);
                u32 _1731_10 = ((_f_36 >> 11) & 1);
                u32 _1731_11 = ((_f_36 >> 12) & 1);
                u32 _1731_12 = ((_f_36 >> 13) & 1);
                u32 _1731_13 = ((_f_36 >> 14) & 1);
                u32 _1731_14 = ((_f_36 >> 15) & 1);
                u32 _1731_15 = ((_f_36 >> 16) & 1);
                u32 _1731_16 = ((_f_36 >> 17) & 1);
                u32 _1731_17 = ((_f_36 >> 18) & 1);
                u32 _1731_18 = ((_f_36 >> 19) & 1);
                u32 _1731_19 = ((_f_36 >> 20) & 1);
                u32 _1731_20 = ((_f_36 >> 21) & 1);
                u32 _1731_21 = ((_f_36 >> 22) & 1);
                u32 _1731_22 = ((_f_36 >> 23) & 1);
                u32 _1731_23 = ((_f_36 >> 24) & 1);
                u32 _1731_24 = ((_f_36 >> 25) & 1);
                u32 _1731_25 = ((_f_36 >> 26) & 1);
                u32 _1731_26 = ((_f_36 >> 27) & 1);
                u32 _1731_27 = ((_f_36 >> 28) & 1);
                u32 _1731_28 = ((_f_36 >> 29) & 1);
                u32 _1731_29 = ((_f_36 >> 30) & 1);
                u32 _1731_30 = ((_f_36 >> 31) & 1);
                r0 = term_pak(CID____Spec_Same, 0);
                r1 = term_pak(CID____Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID____Spec_Same, 0);
              r1 = term_pak(CID____Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _1662_0 = ((_f_34 >> 0) & 1);
            u32 _1663_0 = ((_f_34 >> 1) & 1);
            u32 _1663_1 = ((_f_34 >> 2) & 1);
            u32 _1663_2 = ((_f_34 >> 3) & 1);
            u32 _1663_3 = ((_f_34 >> 4) & 1);
            u32 _1663_4 = ((_f_34 >> 5) & 1);
            u32 _1663_5 = ((_f_34 >> 6) & 1);
            u32 _1663_6 = ((_f_34 >> 7) & 1);
            u32 _1663_7 = ((_f_34 >> 8) & 1);
            u32 _1663_8 = ((_f_34 >> 9) & 1);
            u32 _1663_9 = ((_f_34 >> 10) & 1);
            u32 _1663_10 = ((_f_34 >> 11) & 1);
            u32 _1663_11 = ((_f_34 >> 12) & 1);
            u32 _1663_12 = ((_f_34 >> 13) & 1);
            u32 _1663_13 = ((_f_34 >> 14) & 1);
            u32 _1663_14 = ((_f_34 >> 15) & 1);
            u32 _1663_15 = ((_f_34 >> 16) & 1);
            u32 _1663_16 = ((_f_34 >> 17) & 1);
            u32 _1663_17 = ((_f_34 >> 18) & 1);
            u32 _1663_18 = ((_f_34 >> 19) & 1);
            u32 _1663_19 = ((_f_34 >> 20) & 1);
            u32 _1663_20 = ((_f_34 >> 21) & 1);
            u32 _1663_21 = ((_f_34 >> 22) & 1);
            u32 _1663_22 = ((_f_34 >> 23) & 1);
            u32 _1663_23 = ((_f_34 >> 24) & 1);
            u32 _1663_24 = ((_f_34 >> 25) & 1);
            u32 _1663_25 = ((_f_34 >> 26) & 1);
            u32 _1663_26 = ((_f_34 >> 27) & 1);
            u32 _1663_27 = ((_f_34 >> 28) & 1);
            u32 _1663_28 = ((_f_34 >> 29) & 1);
            u32 _1663_29 = ((_f_34 >> 30) & 1);
            u32 _1663_30 = ((_f_34 >> 31) & 1);
            r0 = term_pak(CID____Spec_Same, 0);
            r1 = term_pak(CID____Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID____Spec_Same, 0);
          r1 = term_pak(CID____Spec_Atom, 0);
          WL_RETN(2);
        }
      } else {
        u32 _558_0 = ((_f_0 >> 1) & 1);
        u32 _559_0 = ((_f_0 >> 2) & 1);
        u32 _559_1 = ((_f_0 >> 3) & 1);
        u32 _559_2 = ((_f_0 >> 4) & 1);
        u32 _559_3 = ((_f_0 >> 5) & 1);
        u32 _559_4 = ((_f_0 >> 6) & 1);
        u32 _559_5 = ((_f_0 >> 7) & 1);
        u32 _559_6 = ((_f_0 >> 8) & 1);
        u32 _559_7 = ((_f_0 >> 9) & 1);
        u32 _559_8 = ((_f_0 >> 10) & 1);
        u32 _559_9 = ((_f_0 >> 11) & 1);
        u32 _559_10 = ((_f_0 >> 12) & 1);
        u32 _559_11 = ((_f_0 >> 13) & 1);
        u32 _559_12 = ((_f_0 >> 14) & 1);
        u32 _559_13 = ((_f_0 >> 15) & 1);
        u32 _559_14 = ((_f_0 >> 16) & 1);
        u32 _559_15 = ((_f_0 >> 17) & 1);
        u32 _559_16 = ((_f_0 >> 18) & 1);
        u32 _559_17 = ((_f_0 >> 19) & 1);
        u32 _559_18 = ((_f_0 >> 20) & 1);
        u32 _559_19 = ((_f_0 >> 21) & 1);
        u32 _559_20 = ((_f_0 >> 22) & 1);
        u32 _559_21 = ((_f_0 >> 23) & 1);
        u32 _559_22 = ((_f_0 >> 24) & 1);
        u32 _559_23 = ((_f_0 >> 25) & 1);
        u32 _559_24 = ((_f_0 >> 26) & 1);
        u32 _559_25 = ((_f_0 >> 27) & 1);
        u32 _559_26 = ((_f_0 >> 28) & 1);
        u32 _559_27 = ((_f_0 >> 29) & 1);
        u32 _559_28 = ((_f_0 >> 30) & 1);
        u32 _559_29 = ((_f_0 >> 31) & 1);
        r0 = term_pak(CID____Spec_Same, 0);
        r1 = term_pak(CID____Spec_Atom, 0);
        WL_RETN(2);
      }
    } else {
      r0 = term_pak(CID____Spec_Same, 0);
      r1 = term_pak(CID____Spec_Atom, 0);
      WL_RETN(2);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k496)
    Term _h_0 = r0;
    WL_OPEN
    r0 = _h_0;
    r1 = term_pak(CID____Spec_Atom, 0);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k497)
    WL_POPN(1);
    Term _k_1 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _k_1;
      STK(1) = FID_job_k498;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID_job_k498, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _k_1;
      WL_CONT = term_tsk(FID_job_k498, _t_4);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_mapt)) {
      u64 _t_5 = task_node(e, FID_mapt, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _k_1;
      e.mem[_t_5 + 1] = _h_1;
      return term_tsk(FID_mapt, _t_5);
    }
    r0 = _k_1;
    r1 = _h_1;
    WL_JMP(FID_mapt);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k498)
    WL_POPN(1);
    Term _k_2 = STK(0);
    Term _h_2 = r0;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_57(e, _o_0, ((u64)1000ull), term_pak(CID____Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _v_0);
    e.mem[_nd_0 + 1] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_2;
      STK(1) = FID_job_k499;
      WL_PUSHN(2);
    } else {
      u64 _t_6 = task_node(e, FID_job_k499, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _h_2;
      WL_CONT = term_tsk(FID_job_k499, _t_6);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_full)) {
      u64 _t_7 = task_node(e, FID_full, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _k_2;
      e.mem[_t_7 + 1] = term_ctr(CID____Spec_Pair, _nd_0);
      return term_tsk(FID_full, _t_7);
    }
    r0 = _k_2;
    r1 = term_ctr(CID____Spec_Pair, _nd_0);
    WL_JMP(FID_full);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k499)
    WL_POPN(1);
    Term _h_4 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    r0 = _h_4;
    r1 = _h_3;
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k500)
    WL_POPN(1);
    Term _m_1 = STK(0);
    Term _h_5 = r0;
    WL_OPEN
    Term _v_1 = 0;
    Term _o_1[1];
    if (spin_57(e, _o_1, _m_1, term_pak(CID____Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, _v_1);
    e.mem[_nd_1 + 1] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    r0 = _h_5;
    r1 = term_ctr(CID____Spec_Pair, _nd_1);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k501)
    WL_POPN(1);
    Term _m_2 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    Term _v_2 = 0;
    Term _o_2[1];
    if (spin_57(e, _o_2, _m_2, term_pak(CID____Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_2 = _o_2[0];
    r0 = _h_6;
    r1 = _v_2;
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k502)
    WL_POPN(1);
    Term _k_3 = STK(0);
    Term _h_7 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_job_k503;
      WL_PUSHN(1);
    } else {
      u64 _t_14 = task_node(e, FID_job_k503, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_job_k503, _t_14);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_dupt)) {
      u64 _t_15 = task_node(e, FID_dupt, WL_CONT, WL_IDX, 0);
      e.mem[_t_15 + 0] = _k_3;
      e.mem[_t_15 + 1] = _h_7;
      return term_tsk(FID_dupt, _t_15);
    }
    r0 = _k_3;
    r1 = _h_7;
    WL_JMP(FID_dupt);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k503)
    Term _h_8 = r0;
    WL_OPEN
    Term _v_3 = 0;
    Term _o_3[1];
    if (spin_57(e, _o_3, ((u64)1000ull), term_pak(CID____Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_3 = _o_3[0];
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _v_3);
    e.mem[_nd_2 + 1] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    r0 = _h_8;
    r1 = term_ctr(CID____Spec_Pair, _nd_2);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k504)
    Term _h_9 = r0;
    WL_OPEN
    r0 = _h_9;
    r1 = term_pak(CID____Spec_Atom, 0);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k505)
    WL_POPN(2);
    Term _k_4 = STK(0);
    Term _m_3 = STK(1);
    Term _h_10 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _k_4;
      STK(1) = _m_3;
      STK(2) = FID_job_k506;
      WL_PUSHN(3);
    } else {
      u64 _t_20 = task_node(e, FID_job_k506, WL_CONT, WL_IDX, 1);
      e.mem[_t_20 + 0] = _k_4;
      e.mem[_t_20 + 1] = _m_3;
      WL_CONT = term_tsk(FID_job_k506, _t_20);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_mapt)) {
      u64 _t_21 = task_node(e, FID_mapt, WL_CONT, WL_IDX, 0);
      e.mem[_t_21 + 0] = _k_4;
      e.mem[_t_21 + 1] = _h_10;
      return term_tsk(FID_mapt, _t_21);
    }
    r0 = _k_4;
    r1 = _h_10;
    WL_JMP(FID_mapt);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k506)
    WL_POPN(2);
    Term _k_5 = STK(0);
    Term _m_4 = STK(1);
    Term _h_11 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_11;
      STK(1) = FID_job_k507;
      WL_PUSHN(2);
    } else {
      u64 _t_22 = task_node(e, FID_job_k507, WL_CONT, WL_IDX, 1);
      e.mem[_t_22 + 0] = _h_11;
      WL_CONT = term_tsk(FID_job_k507, _t_22);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_fullc)) {
      u64 _t_23 = task_node(e, FID_fullc, WL_CONT, WL_IDX, 0);
      e.mem[_t_23 + 0] = _k_5;
      e.mem[_t_23 + 1] = _m_4;
      return term_tsk(FID_fullc, _t_23);
    }
    r0 = _k_5;
    r1 = _m_4;
    WL_JMP(FID_fullc);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k507)
    WL_POPN(1);
    Term _h_13 = STK(0);
    Term _h_12 = r0;
    WL_OPEN
    r0 = _h_13;
    r1 = _h_12;
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k508)
    WL_POPN(1);
    Term _k_6 = STK(0);
    Term _h_14 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _k_6;
      STK(1) = FID_job_k509;
      WL_PUSHN(2);
    } else {
      u64 _t_26 = task_node(e, FID_job_k509, WL_CONT, WL_IDX, 1);
      e.mem[_t_26 + 0] = _k_6;
      WL_CONT = term_tsk(FID_job_k509, _t_26);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_mapt)) {
      u64 _t_27 = task_node(e, FID_mapt, WL_CONT, WL_IDX, 0);
      e.mem[_t_27 + 0] = _k_6;
      e.mem[_t_27 + 1] = _h_14;
      return term_tsk(FID_mapt, _t_27);
    }
    r0 = _k_6;
    r1 = _h_14;
    WL_JMP(FID_mapt);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k509)
    WL_POPN(1);
    Term _k_7 = STK(0);
    Term _h_15 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_15;
      STK(1) = FID_job_k510;
      WL_PUSHN(2);
    } else {
      u64 _t_28 = task_node(e, FID_job_k510, WL_CONT, WL_IDX, 1);
      e.mem[_t_28 + 0] = _h_15;
      WL_CONT = term_tsk(FID_job_k510, _t_28);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_full)) {
      u64 _t_29 = task_node(e, FID_full, WL_CONT, WL_IDX, 0);
      e.mem[_t_29 + 0] = _k_7;
      e.mem[_t_29 + 1] = term_pak(CID____Spec_Atom, 0);
      return term_tsk(FID_full, _t_29);
    }
    r0 = _k_7;
    r1 = term_pak(CID____Spec_Atom, 0);
    WL_JMP(FID_full);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k510)
    WL_POPN(1);
    Term _h_17 = STK(0);
    Term _h_16 = r0;
    WL_OPEN
    r0 = _h_17;
    r1 = _h_16;
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k511)
    WL_POPN(1);
    Term _m_5 = STK(0);
    Term _h_18 = r0;
    WL_OPEN
    Term _v_4 = 0;
    Term _o_4[1];
    if (spin_57(e, _o_4, _m_5, term_pak(CID____Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_4 = _o_4[0];
    u64 _nd_3 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_3 + 0] = rfc_seal(e, _v_4);
    e.mem[_nd_3 + 1] = rfc_seal(e, term_pak(CID____Spec_Atom, 0));
    r0 = _h_18;
    r1 = term_ctr(CID____Spec_Pair, _nd_3);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_nat)
    Term _s_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_nat_k548;
      WL_PUSHN(1);
    } else {
      u64 _t_0 = task_node(e, FID_nat_k548, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_nat_k548, _t_0);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Nat_read)) {
      u64 _t_1 = task_node(e, FID_Nat_read, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _s_0;
      return term_tsk(FID_Nat_read, _t_1);
    }
    r0 = _s_0;
    WL_JMP(FID_Nat_read);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_nat_k548)
    u32 _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    Term _o_0[1];
    if (spin_60(e, _o_0, _h_0, _h_1, 0) == 0) {
      return 0;
    }
    r0 = _o_0[0];
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_jobs)
    Term _r_0 = r0;
    Term _name_0 = r1;
    Term _k_0 = r2;
    Term _m_0 = r3;
    WL_OPEN
    if (_r_0 == 0) {
      term_sink(e, _name_0);
      r0 = term_pak(CID_Nil, 0);
      WL_RETN(1);
    } else {
      Term _p_0 = (_r_0 - 1);
      if (seq) {
        WL_ROOM(5);
        STK(0) = _p_0;
        STK(1) = _name_0;
        STK(2) = _k_0;
        STK(3) = _m_0;
        STK(4) = FID_jobs_k550;
        WL_PUSHN(5);
      } else {
        u64 _t_0 = task_node(e, FID_jobs_k550, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_0;
        e.mem[_t_0 + 1] = _name_0;
        e.mem[_t_0 + 2] = _k_0;
        e.mem[_t_0 + 3] = _m_0;
        WL_CONT = term_tsk(FID_jobs_k550, _t_0);
        WL_IDX = 4;
      }
      if (!DEVICE && !seq && fid_nofk(FID_job)) {
        u64 _t_1 = task_node(e, FID_job, WL_CONT, WL_IDX, 0);
        e.mem[_t_1 + 0] = _name_0;
        e.mem[_t_1 + 1] = _k_0;
        e.mem[_t_1 + 2] = _m_0;
        return term_tsk(FID_job, _t_1);
      }
      r0 = _name_0;
      r1 = _k_0;
      r2 = _m_0;
      WL_JMP(FID_job);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_jobs_k550)
    WL_POPN(4);
    Term _p_1 = STK(0);
    Term _name_1 = STK(1);
    Term _k_1 = STK(2);
    Term _m_1 = STK(3);
    Term _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_0;
      STK(1) = _h_1;
      STK(2) = FID_jobs_k551;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_jobs_k551, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _h_0;
      e.mem[_t_2 + 1] = _h_1;
      WL_CONT = term_tsk(FID_jobs_k551, _t_2);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_jobs)) {
      u64 _t_3 = task_node(e, FID_jobs, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _p_1;
      e.mem[_t_3 + 1] = _name_1;
      e.mem[_t_3 + 2] = _k_1;
      e.mem[_t_3 + 3] = _m_1;
      return term_tsk(FID_jobs, _t_3);
    }
    r0 = _p_1;
    r1 = _name_1;
    r2 = _k_1;
    r3 = _m_1;
    WL_JMP(FID_jobs);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_jobs_k551)
    WL_POPN(2);
    Term _h_3 = STK(0);
    Term _h_4 = STK(1);
    Term _h_2 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_3);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_4);
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, term_ctr(CID_Job, _nd_0));
    e.mem[_nd_1 + 1] = rfc_seal(e, _h_2);
    r0 = term_ctr(CID_Con, _nd_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_IO_bind)
    Term _m_0 = r0;
    Term _f_0 = r1;
    Term _k_0 = r2;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = _f_0;
    e.mem[_nd_0 + 1] = _k_0;
    if (!DEVICE && !seq && fid_nofk(FID_Clo_apply)) {
      u64 _t_3 = task_node(e, FID_Clo_apply, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _m_0;
      e.mem[_t_3 + 1] = term_clo(FID_IO_bind_c618, _nd_0);
      return term_tsk(FID_Clo_apply, _t_3);
    }
    r0 = _m_0;
    r1 = term_clo(FID_IO_bind_c618, _nd_0);
    WL_JMP(FID_Clo_apply);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_IO_bind_c618)
    Term _f_1 = r0;
    Term _k_1 = r1;
    Term _x_0 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _k_1;
      STK(1) = FID_IO_bind_k619;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_IO_bind_k619, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _k_1;
      WL_CONT = term_tsk(FID_IO_bind_k619, _t_0);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Clo_apply)) {
      u64 _t_1 = task_node(e, FID_Clo_apply, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _f_1;
      e.mem[_t_1 + 1] = _x_0;
      return term_tsk(FID_Clo_apply, _t_1);
    }
    r0 = _f_1;
    r1 = _x_0;
    WL_JMP(FID_Clo_apply);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_IO_bind_k619)
    WL_POPN(1);
    Term _k_2 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_Clo_apply)) {
      u64 _t_2 = task_node(e, FID_Clo_apply, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _h_0;
      e.mem[_t_2 + 1] = _k_2;
      return term_tsk(FID_Clo_apply, _t_2);
    }
    r0 = _h_0;
    r1 = _k_2;
    WL_JMP(FID_Clo_apply);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main)
    WL_OPEN
    r0 = term_clo(FID_main_c621, 0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c621)
    Term _x_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_92 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_92 + 0] = term_clo(FID_IO_args, 0);
      e.mem[_t_92 + 1] = term_clo(FID_main_c622, 0);
      e.mem[_t_92 + 2] = _x_0;
      return term_tsk(FID_IO_bind, _t_92);
    }
    r0 = term_clo(FID_IO_args, 0);
    r1 = term_clo(FID_main_c622, 0);
    r2 = _x_0;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c622)
    Term _x_1 = r0;
    WL_OPEN
    if (term_aux(_x_1) == CID_Con) {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _x_1, 2, _fb_0);
      Term _f_0 = _fb_0[0];
      Term _f_1 = _fb_0[1];
      term_sink(e, _f_0);
      if (term_aux(_f_1) == CID_Con) {
        Term _fb_1[2];
        u64 _sp_1 = ctr_take(e, _f_1, 2, _fb_1);
        Term _f_2 = _fb_1[0];
        Term _f_3 = _fb_1[1];
        if (term_aux(_f_3) == CID_Con) {
          Term _fb_2[2];
          u64 _sp_2 = ctr_take(e, _f_3, 2, _fb_2);
          Term _f_4 = _fb_2[0];
          Term _f_5 = _fb_2[1];
          if (term_aux(_f_5) == CID_Con) {
            Term _fb_3[2];
            u64 _sp_3 = ctr_take(e, _f_5, 2, _fb_3);
            Term _f_6 = _fb_3[0];
            Term _f_7 = _fb_3[1];
            if (term_aux(_f_7) == CID_Con) {
              Term _fb_4[2];
              u64 _sp_4 = ctr_take(e, _f_7, 2, _fb_4);
              Term _f_8 = _fb_4[0];
              Term _f_9 = _fb_4[1];
              if (term_aux(_f_9) == CID_Con) {
                Term _fb_5[2];
                u64 _sp_5 = ctr_take(e, _f_9, 2, _fb_5);
                Term _f_10 = _fb_5[0];
                Term _f_11 = _fb_5[1];
                term_sink(e, _f_11);
                spare_free(e, cls_fit(2), _sp_5);
                spare_free(e, cls_fit(2), _sp_4);
                spare_free(e, cls_fit(2), _sp_3);
                spare_free(e, cls_fit(2), _sp_2);
                spare_free(e, cls_fit(2), _sp_1);
                spare_free(e, cls_fit(2), _sp_0);
                if (seq) {
                  WL_ROOM(5);
                  STK(0) = _f_2;
                  STK(1) = _f_4;
                  STK(2) = _f_6;
                  STK(3) = _f_8;
                  STK(4) = FID_main_k623;
                  WL_PUSHN(5);
                } else {
                  u64 _t_0 = task_node(e, FID_main_k623, WL_CONT, WL_IDX, 1);
                  e.mem[_t_0 + 0] = _f_2;
                  e.mem[_t_0 + 1] = _f_4;
                  e.mem[_t_0 + 2] = _f_6;
                  e.mem[_t_0 + 3] = _f_8;
                  WL_CONT = term_tsk(FID_main_k623, _t_0);
                  WL_IDX = 4;
                }
                if (!DEVICE && !seq && fid_nofk(FID_nat)) {
                  u64 _t_1 = task_node(e, FID_nat, WL_CONT, WL_IDX, 0);
                  e.mem[_t_1 + 0] = _f_10;
                  return term_tsk(FID_nat, _t_1);
                }
                r0 = _f_10;
                WL_JMP(FID_nat);
              } else {
                term_sink(e, _f_9);
                spare_free(e, cls_fit(2), _sp_4);
                spare_free(e, cls_fit(2), _sp_3);
                spare_free(e, cls_fit(2), _sp_2);
                spare_free(e, cls_fit(2), _sp_1);
                spare_free(e, cls_fit(2), _sp_0);
                if (seq) {
                  WL_ROOM(4);
                  STK(0) = _f_2;
                  STK(1) = _f_4;
                  STK(2) = _f_8;
                  STK(3) = FID_main_k638;
                  WL_PUSHN(4);
                } else {
                  u64 _t_21 = task_node(e, FID_main_k638, WL_CONT, WL_IDX, 1);
                  e.mem[_t_21 + 0] = _f_2;
                  e.mem[_t_21 + 1] = _f_4;
                  e.mem[_t_21 + 2] = _f_8;
                  WL_CONT = term_tsk(FID_main_k638, _t_21);
                  WL_IDX = 3;
                }
                if (!DEVICE && !seq && fid_nofk(FID_nat)) {
                  u64 _t_22 = task_node(e, FID_nat, WL_CONT, WL_IDX, 0);
                  e.mem[_t_22 + 0] = _f_6;
                  return term_tsk(FID_nat, _t_22);
                }
                r0 = _f_6;
                WL_JMP(FID_nat);
              }
            } else {
              term_sink(e, _f_2);
              term_sink(e, _f_4);
              term_sink(e, _f_6);
              term_sink(e, _f_7);
              u64 _nd_60 = heap_alloc(e, cls_fit(1));
              e.mem[_nd_60 + 0] = term_ctr(CID_SCon, STAT_OFF + 282);
              spare_free(e, cls_fit(2), _sp_3);
              spare_free(e, cls_fit(2), _sp_2);
              spare_free(e, cls_fit(2), _sp_1);
              spare_free(e, cls_fit(2), _sp_0);
              r0 = term_clo(FID_IO_print, _nd_60);
              WL_RETN(1);
            }
          } else {
            term_sink(e, _f_2);
            term_sink(e, _f_4);
            term_sink(e, _f_5);
            u64 _nd_61 = heap_alloc(e, cls_fit(1));
            e.mem[_nd_61 + 0] = term_ctr(CID_SCon, STAT_OFF + 282);
            spare_free(e, cls_fit(2), _sp_2);
            spare_free(e, cls_fit(2), _sp_1);
            spare_free(e, cls_fit(2), _sp_0);
            r0 = term_clo(FID_IO_print, _nd_61);
            WL_RETN(1);
          }
        } else {
          term_sink(e, _f_2);
          term_sink(e, _f_3);
          u64 _nd_62 = heap_alloc(e, cls_fit(1));
          e.mem[_nd_62 + 0] = term_ctr(CID_SCon, STAT_OFF + 282);
          spare_free(e, cls_fit(2), _sp_1);
          spare_free(e, cls_fit(2), _sp_0);
          r0 = term_clo(FID_IO_print, _nd_62);
          WL_RETN(1);
        }
      } else {
        term_sink(e, _f_1);
        u64 _nd_63 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_63 + 0] = term_ctr(CID_SCon, STAT_OFF + 282);
        spare_free(e, cls_fit(2), _sp_0);
        r0 = term_clo(FID_IO_print, _nd_63);
        WL_RETN(1);
      }
    } else {
      term_sink(e, _x_1);
      u64 _nd_64 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_64 + 0] = term_ctr(CID_SCon, STAT_OFF + 282);
      r0 = term_clo(FID_IO_print, _nd_64);
      WL_RETN(1);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k623)
    WL_POPN(4);
    Term _f_12 = STK(0);
    Term _f_13 = STK(1);
    Term _f_14 = STK(2);
    Term _f_15 = STK(3);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(5);
      STK(0) = _f_12;
      STK(1) = _f_13;
      STK(2) = _f_15;
      STK(3) = _h_0;
      STK(4) = FID_main_k624;
      WL_PUSHN(5);
    } else {
      u64 _t_2 = task_node(e, FID_main_k624, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _f_12;
      e.mem[_t_2 + 1] = _f_13;
      e.mem[_t_2 + 2] = _f_15;
      e.mem[_t_2 + 3] = _h_0;
      WL_CONT = term_tsk(FID_main_k624, _t_2);
      WL_IDX = 4;
    }
    if (!DEVICE && !seq && fid_nofk(FID_nat)) {
      u64 _t_3 = task_node(e, FID_nat, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _f_14;
      return term_tsk(FID_nat, _t_3);
    }
    r0 = _f_14;
    WL_JMP(FID_nat);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k624)
    WL_POPN(4);
    Term _f_16 = STK(0);
    Term _f_17 = STK(1);
    Term _f_18 = STK(2);
    Term _h_2 = STK(3);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(5);
      STK(0) = _f_16;
      STK(1) = _f_17;
      STK(2) = _h_2;
      STK(3) = _h_1;
      STK(4) = FID_main_k625;
      WL_PUSHN(5);
    } else {
      u64 _t_4 = task_node(e, FID_main_k625, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _f_16;
      e.mem[_t_4 + 1] = _f_17;
      e.mem[_t_4 + 2] = _h_2;
      e.mem[_t_4 + 3] = _h_1;
      WL_CONT = term_tsk(FID_main_k625, _t_4);
      WL_IDX = 4;
    }
    if (!DEVICE && !seq && fid_nofk(FID_nat)) {
      u64 _t_5 = task_node(e, FID_nat, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_18;
      return term_tsk(FID_nat, _t_5);
    }
    r0 = _f_18;
    WL_JMP(FID_nat);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k625)
    WL_POPN(4);
    Term _f_19 = STK(0);
    Term _f_20 = STK(1);
    Term _h_4 = STK(2);
    Term _h_5 = STK(3);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _f_19;
      STK(1) = FID_main_k626;
      WL_PUSHN(2);
    } else {
      u64 _t_6 = task_node(e, FID_main_k626, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _f_19;
      WL_CONT = term_tsk(FID_main_k626, _t_6);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_jobs)) {
      u64 _t_7 = task_node(e, FID_jobs, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _h_4;
      e.mem[_t_7 + 1] = _f_20;
      e.mem[_t_7 + 2] = _h_5;
      e.mem[_t_7 + 3] = _h_3;
      return term_tsk(FID_jobs, _t_7);
    }
    r0 = _h_4;
    r1 = _f_20;
    r2 = _h_5;
    r3 = _h_3;
    WL_JMP(FID_jobs);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k626)
    WL_POPN(1);
    Term _f_21 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = _f_21;
    e.mem[_nd_0 + 1] = _h_6;
    r0 = term_clo(FID_main_c627, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c627)
    Term _f_22 = r0;
    Term _h_7 = r1;
    Term _x_2 = r2;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = _f_22;
    e.mem[_nd_1 + 1] = _h_7;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_20 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_20 + 1] = term_clo(FID_main_c628, _nd_1);
      e.mem[_t_20 + 2] = _x_2;
      return term_tsk(FID_IO_bind, _t_20);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_main_c628, _nd_1);
    r2 = _x_2;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c628)
    Term _f_23 = r0;
    Term _h_8 = r1;
    Term _x_3 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _x_3;
      STK(1) = FID_main_k629;
      WL_PUSHN(2);
    } else {
      u64 _t_8 = task_node(e, FID_main_k629, WL_CONT, WL_IDX, 1);
      e.mem[_t_8 + 0] = _x_3;
      WL_CONT = term_tsk(FID_main_k629, _t_8);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_run_all)) {
      u64 _t_9 = task_node(e, FID_run_all, WL_CONT, WL_IDX, 0);
      e.mem[_t_9 + 0] = _f_23;
      e.mem[_t_9 + 1] = _h_8;
      e.mem[_t_9 + 2] = 0ull;
      return term_tsk(FID_run_all, _t_9);
    }
    r0 = _f_23;
    r1 = _h_8;
    r2 = 0ull;
    WL_JMP(FID_run_all);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k629)
    WL_POPN(1);
    Term _x_4 = STK(0);
    u32 _s_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _x_4;
      STK(1) = FID_main_k630;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_main_k630, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _x_4;
      WL_CONT = term_tsk(FID_main_k630, _t_10);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_U32_show)) {
      u64 _t_11 = task_node(e, FID_U32_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_11 + 0] = _s_0;
      return term_tsk(FID_U32_show, _t_11);
    }
    r0 = _s_0;
    WL_JMP(FID_U32_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k630)
    WL_POPN(1);
    Term _x_5 = STK(0);
    Term _h_9 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _x_5;
      STK(1) = FID_main_k631;
      WL_PUSHN(2);
    } else {
      u64 _t_12 = task_node(e, FID_main_k631, WL_CONT, WL_IDX, 1);
      e.mem[_t_12 + 0] = _x_5;
      WL_CONT = term_tsk(FID_main_k631, _t_12);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_13 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = term_ctr(CID_SCon, STAT_OFF + 126);
      e.mem[_t_13 + 1] = _h_9;
      return term_tsk(FID_String_append, _t_13);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 126);
    r1 = _h_9;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k631)
    WL_POPN(1);
    Term _x_6 = STK(0);
    Term _h_10 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = _x_6;
    e.mem[_nd_2 + 1] = _h_10;
    r0 = term_clo(FID_main_c632, _nd_2);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c632)
    Term _x_8 = r0;
    Term _h_11 = r1;
    Term _x_7 = r2;
    WL_OPEN
    u64 _nd_3 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_3 + 0] = _h_11;
    u64 _nd_4 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_4 + 0] = _x_8;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_19 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_19 + 0] = term_clo(FID_IO_print_err, _nd_3);
      e.mem[_t_19 + 1] = term_clo(FID_main_c633, _nd_4);
      e.mem[_t_19 + 2] = _x_7;
      return term_tsk(FID_IO_bind, _t_19);
    }
    r0 = term_clo(FID_IO_print_err, _nd_3);
    r1 = term_clo(FID_main_c633, _nd_4);
    r2 = _x_7;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c633)
    Term _x_10 = r0;
    Term _x_9 = r1;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_5 + 0] = _x_10;
    r0 = term_clo(FID_main_c634, _nd_5);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c634)
    Term _x_12 = r0;
    Term _x_11 = r1;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_6 + 0] = _x_12;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_18 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_18 + 1] = term_clo(FID_main_c635, _nd_6);
      e.mem[_t_18 + 2] = _x_11;
      return term_tsk(FID_IO_bind, _t_18);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_main_c635, _nd_6);
    r2 = _x_11;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c635)
    Term _x_14 = r0;
    Term _x_13 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k636;
      WL_PUSHN(1);
    } else {
      u64 _t_14 = task_node(e, FID_main_k636, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k636, _t_14);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Nat_show)) {
      u64 _t_15 = task_node(e, FID_Nat_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_15 + 0] = (_x_13 < _x_14 ? 0 : _x_13 - _x_14);
      return term_tsk(FID_Nat_show, _t_15);
    }
    r0 = (_x_13 < _x_14 ? 0 : _x_13 - _x_14);
    WL_JMP(FID_Nat_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k636)
    Term _h_12 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k637;
      WL_PUSHN(1);
    } else {
      u64 _t_16 = task_node(e, FID_main_k637, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k637, _t_16);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_17 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_17 + 0] = term_ctr(CID_SCon, STAT_OFF + 138);
      e.mem[_t_17 + 1] = _h_12;
      return term_tsk(FID_String_append, _t_17);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 138);
    r1 = _h_12;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k637)
    Term _h_13 = r0;
    WL_OPEN
    u64 _nd_7 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_7 + 0] = _h_13;
    r0 = term_clo(FID_IO_print, _nd_7);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k638)
    WL_POPN(3);
    Term _f_24 = STK(0);
    Term _f_25 = STK(1);
    Term _f_26 = STK(2);
    Term _h_14 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _f_24;
      STK(1) = _f_25;
      STK(2) = _h_14;
      STK(3) = FID_main_k639;
      WL_PUSHN(4);
    } else {
      u64 _t_23 = task_node(e, FID_main_k639, WL_CONT, WL_IDX, 1);
      e.mem[_t_23 + 0] = _f_24;
      e.mem[_t_23 + 1] = _f_25;
      e.mem[_t_23 + 2] = _h_14;
      WL_CONT = term_tsk(FID_main_k639, _t_23);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_nat)) {
      u64 _t_24 = task_node(e, FID_nat, WL_CONT, WL_IDX, 0);
      e.mem[_t_24 + 0] = _f_26;
      return term_tsk(FID_nat, _t_24);
    }
    r0 = _f_26;
    WL_JMP(FID_nat);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k639)
    WL_POPN(3);
    Term _f_27 = STK(0);
    Term _f_28 = STK(1);
    Term _h_16 = STK(2);
    Term _h_15 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_27;
      STK(1) = _f_28;
      STK(2) = FID_main_k640;
      WL_PUSHN(3);
    } else {
      u64 _t_25 = task_node(e, FID_main_k640, WL_CONT, WL_IDX, 1);
      e.mem[_t_25 + 0] = _f_27;
      e.mem[_t_25 + 1] = _f_28;
      WL_CONT = term_tsk(FID_main_k640, _t_25);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_job)) {
      u64 _t_26 = task_node(e, FID_job, WL_CONT, WL_IDX, 0);
      e.mem[_t_26 + 0] = _f_28;
      e.mem[_t_26 + 1] = _h_16;
      e.mem[_t_26 + 2] = _h_15;
      return term_tsk(FID_job, _t_26);
    }
    r0 = _f_28;
    r1 = _h_16;
    r2 = _h_15;
    WL_JMP(FID_job);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k640)
    WL_POPN(2);
    Term _f_29 = STK(0);
    Term _f_30 = STK(1);
    Term _h_17 = r0;
    Term _h_18 = r1;
    WL_OPEN
    term_sink(e, _f_30);
    if (term_aux(_f_29) == CID_SCon) {
      Term _fb_6[2];
      u64 _sp_6 = ctr_take(e, _f_29, 2, _fb_6);
      u32 _f_31 = _fb_6[0];
      Term _f_32 = _fb_6[1];
      if (_f_31 == 98) {
        if (term_aux(_f_32) == CID_SCon) {
          Term _fb_7[2];
          u64 _sp_7 = ctr_take(e, _f_32, 2, _fb_7);
          u32 _f_33 = _fb_7[0];
          Term _f_34 = _fb_7[1];
          if (_f_33 == 111) {
            if (term_aux(_f_34) == CID_SCon) {
              Term _fb_8[2];
              u64 _sp_8 = ctr_take(e, _f_34, 2, _fb_8);
              u32 _f_35 = _fb_8[0];
              Term _f_36 = _fb_8[1];
              if (_f_35 == 117) {
                if (term_aux(_f_36) == CID_SCon) {
                  Term _fb_9[2];
                  u64 _sp_9 = ctr_take(e, _f_36, 2, _fb_9);
                  u32 _f_37 = _fb_9[0];
                  Term _f_38 = _fb_9[1];
                  if (_f_37 == 110) {
                    if (term_aux(_f_38) == CID_SCon) {
                      Term _fb_10[2];
                      u64 _sp_10 = ctr_take(e, _f_38, 2, _fb_10);
                      u32 _f_39 = _fb_10[0];
                      Term _f_40 = _fb_10[1];
                      if (_f_39 == 100) {
                        if (term_aux(_f_40) == CID_SNil) {
                          spare_free(e, cls_fit(2), _sp_10);
                          spare_free(e, cls_fit(2), _sp_9);
                          spare_free(e, cls_fit(2), _sp_8);
                          spare_free(e, cls_fit(2), _sp_7);
                          spare_free(e, cls_fit(2), _sp_6);
                          if (seq) {
                            WL_ROOM(2);
                            STK(0) = _h_18;
                            STK(1) = FID_main_k641;
                            WL_PUSHN(2);
                          } else {
                            u64 _t_27 = task_node(e, FID_main_k641, WL_CONT, WL_IDX, 1);
                            e.mem[_t_27 + 0] = _h_18;
                            WL_CONT = term_tsk(FID_main_k641, _t_27);
                            WL_IDX = 1;
                          }
                          if (!DEVICE && !seq && fid_nofk(FID_Telomare_of)) {
                            u64 _t_28 = task_node(e, FID_Telomare_of, WL_CONT, WL_IDX, 0);
                            e.mem[_t_28 + 0] = _h_17;
                            return term_tsk(FID_Telomare_of, _t_28);
                          }
                          r0 = _h_17;
                          WL_JMP(FID_Telomare_of);
                        } else {
                          u64 _nd_9 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
                          e.mem[_nd_9 + 0] = rfc_seal(e, 100ull);
                          e.mem[_nd_9 + 1] = rfc_seal(e, _f_40);
                          u64 _nd_10 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                          e.mem[_nd_10 + 0] = rfc_seal(e, 110ull);
                          e.mem[_nd_10 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_9));
                          u64 _nd_11 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                          e.mem[_nd_11 + 0] = rfc_seal(e, 117ull);
                          e.mem[_nd_11 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_10));
                          u64 _nd_12 = _sp_9 >= HEAP_OFF ? _sp_9 : heap_alloc(e, cls_fit(2));
                          e.mem[_nd_12 + 0] = rfc_seal(e, 111ull);
                          e.mem[_nd_12 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_11));
                          u64 _nd_13 = _sp_10 >= HEAP_OFF ? _sp_10 : heap_alloc(e, cls_fit(2));
                          e.mem[_nd_13 + 0] = rfc_seal(e, 98ull);
                          e.mem[_nd_13 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_12));
                          if (!DEVICE && !seq && fid_nofk(FID_timed)) {
                            u64 _t_51 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
                            e.mem[_t_51 + 0] = term_ctr(CID_SCon, _nd_13);
                            e.mem[_t_51 + 1] = _h_17;
                            e.mem[_t_51 + 2] = _h_18;
                            return term_tsk(FID_timed, _t_51);
                          }
                          r0 = term_ctr(CID_SCon, _nd_13);
                          r1 = _h_17;
                          r2 = _h_18;
                          WL_JMP(FID_timed);
                        }
                      } else {
                        u32 _287_0 = ((_f_39 >> 0) & 1);
                        u32 _288_0 = ((_f_39 >> 1) & 1);
                        u32 _288_1 = ((_f_39 >> 2) & 1);
                        u32 _288_2 = ((_f_39 >> 3) & 1);
                        u32 _288_3 = ((_f_39 >> 4) & 1);
                        u32 _288_4 = ((_f_39 >> 5) & 1);
                        u32 _288_5 = ((_f_39 >> 6) & 1);
                        u32 _288_6 = ((_f_39 >> 7) & 1);
                        u32 _288_7 = ((_f_39 >> 8) & 1);
                        u32 _288_8 = ((_f_39 >> 9) & 1);
                        u32 _288_9 = ((_f_39 >> 10) & 1);
                        u32 _288_10 = ((_f_39 >> 11) & 1);
                        u32 _288_11 = ((_f_39 >> 12) & 1);
                        u32 _288_12 = ((_f_39 >> 13) & 1);
                        u32 _288_13 = ((_f_39 >> 14) & 1);
                        u32 _288_14 = ((_f_39 >> 15) & 1);
                        u32 _288_15 = ((_f_39 >> 16) & 1);
                        u32 _288_16 = ((_f_39 >> 17) & 1);
                        u32 _288_17 = ((_f_39 >> 18) & 1);
                        u32 _288_18 = ((_f_39 >> 19) & 1);
                        u32 _288_19 = ((_f_39 >> 20) & 1);
                        u32 _288_20 = ((_f_39 >> 21) & 1);
                        u32 _288_21 = ((_f_39 >> 22) & 1);
                        u32 _288_22 = ((_f_39 >> 23) & 1);
                        u32 _288_23 = ((_f_39 >> 24) & 1);
                        u32 _288_24 = ((_f_39 >> 25) & 1);
                        u32 _288_25 = ((_f_39 >> 26) & 1);
                        u32 _288_26 = ((_f_39 >> 27) & 1);
                        u32 _288_27 = ((_f_39 >> 28) & 1);
                        u32 _288_28 = ((_f_39 >> 29) & 1);
                        u32 _288_29 = ((_f_39 >> 30) & 1);
                        u32 _288_30 = ((_f_39 >> 31) & 1);
                        u64 _nd_14 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
                        e.mem[_nd_14 + 0] = rfc_seal(e, (((u64)_287_0 << 0) | ((u64)_288_0 << 1) | ((u64)_288_1 << 2) | ((u64)_288_2 << 3) | ((u64)_288_3 << 4) | ((u64)_288_4 << 5) | ((u64)_288_5 << 6) | ((u64)_288_6 << 7) | ((u64)_288_7 << 8) | ((u64)_288_8 << 9) | ((u64)_288_9 << 10) | ((u64)_288_10 << 11) | ((u64)_288_11 << 12) | ((u64)_288_12 << 13) | ((u64)_288_13 << 14) | ((u64)_288_14 << 15) | ((u64)_288_15 << 16) | ((u64)_288_16 << 17) | ((u64)_288_17 << 18) | ((u64)_288_18 << 19) | ((u64)_288_19 << 20) | ((u64)_288_20 << 21) | ((u64)_288_21 << 22) | ((u64)_288_22 << 23) | ((u64)_288_23 << 24) | ((u64)_288_24 << 25) | ((u64)_288_25 << 26) | ((u64)_288_26 << 27) | ((u64)_288_27 << 28) | ((u64)_288_28 << 29) | ((u64)_288_29 << 30) | ((u64)_288_30 << 31)));
                        e.mem[_nd_14 + 1] = rfc_seal(e, _f_40);
                        u64 _nd_15 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                        e.mem[_nd_15 + 0] = rfc_seal(e, 110ull);
                        e.mem[_nd_15 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_14));
                        u64 _nd_16 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                        e.mem[_nd_16 + 0] = rfc_seal(e, 117ull);
                        e.mem[_nd_16 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_15));
                        u64 _nd_17 = _sp_9 >= HEAP_OFF ? _sp_9 : heap_alloc(e, cls_fit(2));
                        e.mem[_nd_17 + 0] = rfc_seal(e, 111ull);
                        e.mem[_nd_17 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_16));
                        u64 _nd_18 = _sp_10 >= HEAP_OFF ? _sp_10 : heap_alloc(e, cls_fit(2));
                        e.mem[_nd_18 + 0] = rfc_seal(e, 98ull);
                        e.mem[_nd_18 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_17));
                        if (!DEVICE && !seq && fid_nofk(FID_timed)) {
                          u64 _t_52 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
                          e.mem[_t_52 + 0] = term_ctr(CID_SCon, _nd_18);
                          e.mem[_t_52 + 1] = _h_17;
                          e.mem[_t_52 + 2] = _h_18;
                          return term_tsk(FID_timed, _t_52);
                        }
                        r0 = term_ctr(CID_SCon, _nd_18);
                        r1 = _h_17;
                        r2 = _h_18;
                        WL_JMP(FID_timed);
                      }
                    } else {
                      u64 _nd_19 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
                      e.mem[_nd_19 + 0] = rfc_seal(e, 110ull);
                      e.mem[_nd_19 + 1] = rfc_seal(e, _f_38);
                      u64 _nd_20 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                      e.mem[_nd_20 + 0] = rfc_seal(e, 117ull);
                      e.mem[_nd_20 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_19));
                      u64 _nd_21 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                      e.mem[_nd_21 + 0] = rfc_seal(e, 111ull);
                      e.mem[_nd_21 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_20));
                      u64 _nd_22 = _sp_9 >= HEAP_OFF ? _sp_9 : heap_alloc(e, cls_fit(2));
                      e.mem[_nd_22 + 0] = rfc_seal(e, 98ull);
                      e.mem[_nd_22 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_21));
                      if (!DEVICE && !seq && fid_nofk(FID_timed)) {
                        u64 _t_53 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
                        e.mem[_t_53 + 0] = term_ctr(CID_SCon, _nd_22);
                        e.mem[_t_53 + 1] = _h_17;
                        e.mem[_t_53 + 2] = _h_18;
                        return term_tsk(FID_timed, _t_53);
                      }
                      r0 = term_ctr(CID_SCon, _nd_22);
                      r1 = _h_17;
                      r2 = _h_18;
                      WL_JMP(FID_timed);
                    }
                  } else {
                    u32 _219_0 = ((_f_37 >> 0) & 1);
                    u32 _220_0 = ((_f_37 >> 1) & 1);
                    u32 _220_1 = ((_f_37 >> 2) & 1);
                    u32 _220_2 = ((_f_37 >> 3) & 1);
                    u32 _220_3 = ((_f_37 >> 4) & 1);
                    u32 _220_4 = ((_f_37 >> 5) & 1);
                    u32 _220_5 = ((_f_37 >> 6) & 1);
                    u32 _220_6 = ((_f_37 >> 7) & 1);
                    u32 _220_7 = ((_f_37 >> 8) & 1);
                    u32 _220_8 = ((_f_37 >> 9) & 1);
                    u32 _220_9 = ((_f_37 >> 10) & 1);
                    u32 _220_10 = ((_f_37 >> 11) & 1);
                    u32 _220_11 = ((_f_37 >> 12) & 1);
                    u32 _220_12 = ((_f_37 >> 13) & 1);
                    u32 _220_13 = ((_f_37 >> 14) & 1);
                    u32 _220_14 = ((_f_37 >> 15) & 1);
                    u32 _220_15 = ((_f_37 >> 16) & 1);
                    u32 _220_16 = ((_f_37 >> 17) & 1);
                    u32 _220_17 = ((_f_37 >> 18) & 1);
                    u32 _220_18 = ((_f_37 >> 19) & 1);
                    u32 _220_19 = ((_f_37 >> 20) & 1);
                    u32 _220_20 = ((_f_37 >> 21) & 1);
                    u32 _220_21 = ((_f_37 >> 22) & 1);
                    u32 _220_22 = ((_f_37 >> 23) & 1);
                    u32 _220_23 = ((_f_37 >> 24) & 1);
                    u32 _220_24 = ((_f_37 >> 25) & 1);
                    u32 _220_25 = ((_f_37 >> 26) & 1);
                    u32 _220_26 = ((_f_37 >> 27) & 1);
                    u32 _220_27 = ((_f_37 >> 28) & 1);
                    u32 _220_28 = ((_f_37 >> 29) & 1);
                    u32 _220_29 = ((_f_37 >> 30) & 1);
                    u32 _220_30 = ((_f_37 >> 31) & 1);
                    u64 _nd_23 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
                    e.mem[_nd_23 + 0] = rfc_seal(e, (((u64)_219_0 << 0) | ((u64)_220_0 << 1) | ((u64)_220_1 << 2) | ((u64)_220_2 << 3) | ((u64)_220_3 << 4) | ((u64)_220_4 << 5) | ((u64)_220_5 << 6) | ((u64)_220_6 << 7) | ((u64)_220_7 << 8) | ((u64)_220_8 << 9) | ((u64)_220_9 << 10) | ((u64)_220_10 << 11) | ((u64)_220_11 << 12) | ((u64)_220_12 << 13) | ((u64)_220_13 << 14) | ((u64)_220_14 << 15) | ((u64)_220_15 << 16) | ((u64)_220_16 << 17) | ((u64)_220_17 << 18) | ((u64)_220_18 << 19) | ((u64)_220_19 << 20) | ((u64)_220_20 << 21) | ((u64)_220_21 << 22) | ((u64)_220_22 << 23) | ((u64)_220_23 << 24) | ((u64)_220_24 << 25) | ((u64)_220_25 << 26) | ((u64)_220_26 << 27) | ((u64)_220_27 << 28) | ((u64)_220_28 << 29) | ((u64)_220_29 << 30) | ((u64)_220_30 << 31)));
                    e.mem[_nd_23 + 1] = rfc_seal(e, _f_38);
                    u64 _nd_24 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                    e.mem[_nd_24 + 0] = rfc_seal(e, 117ull);
                    e.mem[_nd_24 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_23));
                    u64 _nd_25 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                    e.mem[_nd_25 + 0] = rfc_seal(e, 111ull);
                    e.mem[_nd_25 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_24));
                    u64 _nd_26 = _sp_9 >= HEAP_OFF ? _sp_9 : heap_alloc(e, cls_fit(2));
                    e.mem[_nd_26 + 0] = rfc_seal(e, 98ull);
                    e.mem[_nd_26 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_25));
                    if (!DEVICE && !seq && fid_nofk(FID_timed)) {
                      u64 _t_54 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
                      e.mem[_t_54 + 0] = term_ctr(CID_SCon, _nd_26);
                      e.mem[_t_54 + 1] = _h_17;
                      e.mem[_t_54 + 2] = _h_18;
                      return term_tsk(FID_timed, _t_54);
                    }
                    r0 = term_ctr(CID_SCon, _nd_26);
                    r1 = _h_17;
                    r2 = _h_18;
                    WL_JMP(FID_timed);
                  }
                } else {
                  u64 _nd_27 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
                  e.mem[_nd_27 + 0] = rfc_seal(e, 117ull);
                  e.mem[_nd_27 + 1] = rfc_seal(e, _f_36);
                  u64 _nd_28 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                  e.mem[_nd_28 + 0] = rfc_seal(e, 111ull);
                  e.mem[_nd_28 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_27));
                  u64 _nd_29 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                  e.mem[_nd_29 + 0] = rfc_seal(e, 98ull);
                  e.mem[_nd_29 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_28));
                  if (!DEVICE && !seq && fid_nofk(FID_timed)) {
                    u64 _t_55 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
                    e.mem[_t_55 + 0] = term_ctr(CID_SCon, _nd_29);
                    e.mem[_t_55 + 1] = _h_17;
                    e.mem[_t_55 + 2] = _h_18;
                    return term_tsk(FID_timed, _t_55);
                  }
                  r0 = term_ctr(CID_SCon, _nd_29);
                  r1 = _h_17;
                  r2 = _h_18;
                  WL_JMP(FID_timed);
                }
              } else {
                u32 _151_0 = ((_f_35 >> 0) & 1);
                u32 _152_0 = ((_f_35 >> 1) & 1);
                u32 _152_1 = ((_f_35 >> 2) & 1);
                u32 _152_2 = ((_f_35 >> 3) & 1);
                u32 _152_3 = ((_f_35 >> 4) & 1);
                u32 _152_4 = ((_f_35 >> 5) & 1);
                u32 _152_5 = ((_f_35 >> 6) & 1);
                u32 _152_6 = ((_f_35 >> 7) & 1);
                u32 _152_7 = ((_f_35 >> 8) & 1);
                u32 _152_8 = ((_f_35 >> 9) & 1);
                u32 _152_9 = ((_f_35 >> 10) & 1);
                u32 _152_10 = ((_f_35 >> 11) & 1);
                u32 _152_11 = ((_f_35 >> 12) & 1);
                u32 _152_12 = ((_f_35 >> 13) & 1);
                u32 _152_13 = ((_f_35 >> 14) & 1);
                u32 _152_14 = ((_f_35 >> 15) & 1);
                u32 _152_15 = ((_f_35 >> 16) & 1);
                u32 _152_16 = ((_f_35 >> 17) & 1);
                u32 _152_17 = ((_f_35 >> 18) & 1);
                u32 _152_18 = ((_f_35 >> 19) & 1);
                u32 _152_19 = ((_f_35 >> 20) & 1);
                u32 _152_20 = ((_f_35 >> 21) & 1);
                u32 _152_21 = ((_f_35 >> 22) & 1);
                u32 _152_22 = ((_f_35 >> 23) & 1);
                u32 _152_23 = ((_f_35 >> 24) & 1);
                u32 _152_24 = ((_f_35 >> 25) & 1);
                u32 _152_25 = ((_f_35 >> 26) & 1);
                u32 _152_26 = ((_f_35 >> 27) & 1);
                u32 _152_27 = ((_f_35 >> 28) & 1);
                u32 _152_28 = ((_f_35 >> 29) & 1);
                u32 _152_29 = ((_f_35 >> 30) & 1);
                u32 _152_30 = ((_f_35 >> 31) & 1);
                u64 _nd_30 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
                e.mem[_nd_30 + 0] = rfc_seal(e, (((u64)_151_0 << 0) | ((u64)_152_0 << 1) | ((u64)_152_1 << 2) | ((u64)_152_2 << 3) | ((u64)_152_3 << 4) | ((u64)_152_4 << 5) | ((u64)_152_5 << 6) | ((u64)_152_6 << 7) | ((u64)_152_7 << 8) | ((u64)_152_8 << 9) | ((u64)_152_9 << 10) | ((u64)_152_10 << 11) | ((u64)_152_11 << 12) | ((u64)_152_12 << 13) | ((u64)_152_13 << 14) | ((u64)_152_14 << 15) | ((u64)_152_15 << 16) | ((u64)_152_16 << 17) | ((u64)_152_17 << 18) | ((u64)_152_18 << 19) | ((u64)_152_19 << 20) | ((u64)_152_20 << 21) | ((u64)_152_21 << 22) | ((u64)_152_22 << 23) | ((u64)_152_23 << 24) | ((u64)_152_24 << 25) | ((u64)_152_25 << 26) | ((u64)_152_26 << 27) | ((u64)_152_27 << 28) | ((u64)_152_28 << 29) | ((u64)_152_29 << 30) | ((u64)_152_30 << 31)));
                e.mem[_nd_30 + 1] = rfc_seal(e, _f_36);
                u64 _nd_31 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                e.mem[_nd_31 + 0] = rfc_seal(e, 111ull);
                e.mem[_nd_31 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_30));
                u64 _nd_32 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                e.mem[_nd_32 + 0] = rfc_seal(e, 98ull);
                e.mem[_nd_32 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_31));
                if (!DEVICE && !seq && fid_nofk(FID_timed)) {
                  u64 _t_56 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
                  e.mem[_t_56 + 0] = term_ctr(CID_SCon, _nd_32);
                  e.mem[_t_56 + 1] = _h_17;
                  e.mem[_t_56 + 2] = _h_18;
                  return term_tsk(FID_timed, _t_56);
                }
                r0 = term_ctr(CID_SCon, _nd_32);
                r1 = _h_17;
                r2 = _h_18;
                WL_JMP(FID_timed);
              }
            } else {
              u64 _nd_33 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
              e.mem[_nd_33 + 0] = rfc_seal(e, 111ull);
              e.mem[_nd_33 + 1] = rfc_seal(e, _f_34);
              u64 _nd_34 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
              e.mem[_nd_34 + 0] = rfc_seal(e, 98ull);
              e.mem[_nd_34 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_33));
              if (!DEVICE && !seq && fid_nofk(FID_timed)) {
                u64 _t_57 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
                e.mem[_t_57 + 0] = term_ctr(CID_SCon, _nd_34);
                e.mem[_t_57 + 1] = _h_17;
                e.mem[_t_57 + 2] = _h_18;
                return term_tsk(FID_timed, _t_57);
              }
              r0 = term_ctr(CID_SCon, _nd_34);
              r1 = _h_17;
              r2 = _h_18;
              WL_JMP(FID_timed);
            }
          } else {
            u32 _83_0 = ((_f_33 >> 0) & 1);
            u32 _84_0 = ((_f_33 >> 1) & 1);
            u32 _84_1 = ((_f_33 >> 2) & 1);
            u32 _84_2 = ((_f_33 >> 3) & 1);
            u32 _84_3 = ((_f_33 >> 4) & 1);
            u32 _84_4 = ((_f_33 >> 5) & 1);
            u32 _84_5 = ((_f_33 >> 6) & 1);
            u32 _84_6 = ((_f_33 >> 7) & 1);
            u32 _84_7 = ((_f_33 >> 8) & 1);
            u32 _84_8 = ((_f_33 >> 9) & 1);
            u32 _84_9 = ((_f_33 >> 10) & 1);
            u32 _84_10 = ((_f_33 >> 11) & 1);
            u32 _84_11 = ((_f_33 >> 12) & 1);
            u32 _84_12 = ((_f_33 >> 13) & 1);
            u32 _84_13 = ((_f_33 >> 14) & 1);
            u32 _84_14 = ((_f_33 >> 15) & 1);
            u32 _84_15 = ((_f_33 >> 16) & 1);
            u32 _84_16 = ((_f_33 >> 17) & 1);
            u32 _84_17 = ((_f_33 >> 18) & 1);
            u32 _84_18 = ((_f_33 >> 19) & 1);
            u32 _84_19 = ((_f_33 >> 20) & 1);
            u32 _84_20 = ((_f_33 >> 21) & 1);
            u32 _84_21 = ((_f_33 >> 22) & 1);
            u32 _84_22 = ((_f_33 >> 23) & 1);
            u32 _84_23 = ((_f_33 >> 24) & 1);
            u32 _84_24 = ((_f_33 >> 25) & 1);
            u32 _84_25 = ((_f_33 >> 26) & 1);
            u32 _84_26 = ((_f_33 >> 27) & 1);
            u32 _84_27 = ((_f_33 >> 28) & 1);
            u32 _84_28 = ((_f_33 >> 29) & 1);
            u32 _84_29 = ((_f_33 >> 30) & 1);
            u32 _84_30 = ((_f_33 >> 31) & 1);
            u64 _nd_35 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
            e.mem[_nd_35 + 0] = rfc_seal(e, (((u64)_83_0 << 0) | ((u64)_84_0 << 1) | ((u64)_84_1 << 2) | ((u64)_84_2 << 3) | ((u64)_84_3 << 4) | ((u64)_84_4 << 5) | ((u64)_84_5 << 6) | ((u64)_84_6 << 7) | ((u64)_84_7 << 8) | ((u64)_84_8 << 9) | ((u64)_84_9 << 10) | ((u64)_84_10 << 11) | ((u64)_84_11 << 12) | ((u64)_84_12 << 13) | ((u64)_84_13 << 14) | ((u64)_84_14 << 15) | ((u64)_84_15 << 16) | ((u64)_84_16 << 17) | ((u64)_84_17 << 18) | ((u64)_84_18 << 19) | ((u64)_84_19 << 20) | ((u64)_84_20 << 21) | ((u64)_84_21 << 22) | ((u64)_84_22 << 23) | ((u64)_84_23 << 24) | ((u64)_84_24 << 25) | ((u64)_84_25 << 26) | ((u64)_84_26 << 27) | ((u64)_84_27 << 28) | ((u64)_84_28 << 29) | ((u64)_84_29 << 30) | ((u64)_84_30 << 31)));
            e.mem[_nd_35 + 1] = rfc_seal(e, _f_34);
            u64 _nd_36 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
            e.mem[_nd_36 + 0] = rfc_seal(e, 98ull);
            e.mem[_nd_36 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_35));
            if (!DEVICE && !seq && fid_nofk(FID_timed)) {
              u64 _t_58 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
              e.mem[_t_58 + 0] = term_ctr(CID_SCon, _nd_36);
              e.mem[_t_58 + 1] = _h_17;
              e.mem[_t_58 + 2] = _h_18;
              return term_tsk(FID_timed, _t_58);
            }
            r0 = term_ctr(CID_SCon, _nd_36);
            r1 = _h_17;
            r2 = _h_18;
            WL_JMP(FID_timed);
          }
        } else {
          u64 _nd_37 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
          e.mem[_nd_37 + 0] = rfc_seal(e, 98ull);
          e.mem[_nd_37 + 1] = rfc_seal(e, _f_32);
          if (!DEVICE && !seq && fid_nofk(FID_timed)) {
            u64 _t_59 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
            e.mem[_t_59 + 0] = term_ctr(CID_SCon, _nd_37);
            e.mem[_t_59 + 1] = _h_17;
            e.mem[_t_59 + 2] = _h_18;
            return term_tsk(FID_timed, _t_59);
          }
          r0 = term_ctr(CID_SCon, _nd_37);
          r1 = _h_17;
          r2 = _h_18;
          WL_JMP(FID_timed);
        }
      } else if ((_f_31 & 1) == 0) {
        u32 _17_0 = ((_f_31 >> 1) & 1);
        u32 _18_0 = ((_f_31 >> 2) & 1);
        u32 _18_1 = ((_f_31 >> 3) & 1);
        u32 _18_2 = ((_f_31 >> 4) & 1);
        u32 _18_3 = ((_f_31 >> 5) & 1);
        u32 _18_4 = ((_f_31 >> 6) & 1);
        u32 _18_5 = ((_f_31 >> 7) & 1);
        u32 _18_6 = ((_f_31 >> 8) & 1);
        u32 _18_7 = ((_f_31 >> 9) & 1);
        u32 _18_8 = ((_f_31 >> 10) & 1);
        u32 _18_9 = ((_f_31 >> 11) & 1);
        u32 _18_10 = ((_f_31 >> 12) & 1);
        u32 _18_11 = ((_f_31 >> 13) & 1);
        u32 _18_12 = ((_f_31 >> 14) & 1);
        u32 _18_13 = ((_f_31 >> 15) & 1);
        u32 _18_14 = ((_f_31 >> 16) & 1);
        u32 _18_15 = ((_f_31 >> 17) & 1);
        u32 _18_16 = ((_f_31 >> 18) & 1);
        u32 _18_17 = ((_f_31 >> 19) & 1);
        u32 _18_18 = ((_f_31 >> 20) & 1);
        u32 _18_19 = ((_f_31 >> 21) & 1);
        u32 _18_20 = ((_f_31 >> 22) & 1);
        u32 _18_21 = ((_f_31 >> 23) & 1);
        u32 _18_22 = ((_f_31 >> 24) & 1);
        u32 _18_23 = ((_f_31 >> 25) & 1);
        u32 _18_24 = ((_f_31 >> 26) & 1);
        u32 _18_25 = ((_f_31 >> 27) & 1);
        u32 _18_26 = ((_f_31 >> 28) & 1);
        u32 _18_27 = ((_f_31 >> 29) & 1);
        u32 _18_28 = ((_f_31 >> 30) & 1);
        u32 _18_29 = ((_f_31 >> 31) & 1);
        u64 _nd_38 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_38 + 0] = rfc_seal(e, (((u64)0 << 0) | ((u64)_17_0 << 1) | ((u64)_18_0 << 2) | ((u64)_18_1 << 3) | ((u64)_18_2 << 4) | ((u64)_18_3 << 5) | ((u64)_18_4 << 6) | ((u64)_18_5 << 7) | ((u64)_18_6 << 8) | ((u64)_18_7 << 9) | ((u64)_18_8 << 10) | ((u64)_18_9 << 11) | ((u64)_18_10 << 12) | ((u64)_18_11 << 13) | ((u64)_18_12 << 14) | ((u64)_18_13 << 15) | ((u64)_18_14 << 16) | ((u64)_18_15 << 17) | ((u64)_18_16 << 18) | ((u64)_18_17 << 19) | ((u64)_18_18 << 20) | ((u64)_18_19 << 21) | ((u64)_18_20 << 22) | ((u64)_18_21 << 23) | ((u64)_18_22 << 24) | ((u64)_18_23 << 25) | ((u64)_18_24 << 26) | ((u64)_18_25 << 27) | ((u64)_18_26 << 28) | ((u64)_18_27 << 29) | ((u64)_18_28 << 30) | ((u64)_18_29 << 31)));
        e.mem[_nd_38 + 1] = rfc_seal(e, _f_32);
        if (!DEVICE && !seq && fid_nofk(FID_timed)) {
          u64 _t_60 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
          e.mem[_t_60 + 0] = term_ctr(CID_SCon, _nd_38);
          e.mem[_t_60 + 1] = _h_17;
          e.mem[_t_60 + 2] = _h_18;
          return term_tsk(FID_timed, _t_60);
        }
        r0 = term_ctr(CID_SCon, _nd_38);
        r1 = _h_17;
        r2 = _h_18;
        WL_JMP(FID_timed);
      } else if (_f_31 == 99) {
        if (term_aux(_f_32) == CID_SCon) {
          Term _fb_11[2];
          u64 _sp_11 = ctr_take(e, _f_32, 2, _fb_11);
          u32 _f_41 = _fb_11[0];
          Term _f_42 = _fb_11[1];
          if (_f_41 == 108) {
            if (term_aux(_f_42) == CID_SNil) {
              u64 _nd_39 = heap_alloc(e, cls_fit(2));
              e.mem[_nd_39 + 0] = _h_17;
              e.mem[_nd_39 + 1] = _h_18;
              spare_free(e, cls_fit(2), _sp_11);
              spare_free(e, cls_fit(2), _sp_6);
              r0 = term_clo(FID_main_c653, _nd_39);
              WL_RETN(1);
            } else {
              u64 _nd_54 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
              e.mem[_nd_54 + 0] = rfc_seal(e, 108ull);
              e.mem[_nd_54 + 1] = rfc_seal(e, _f_42);
              u64 _nd_55 = _sp_11 >= HEAP_OFF ? _sp_11 : heap_alloc(e, cls_fit(2));
              e.mem[_nd_55 + 0] = rfc_seal(e, 99ull);
              e.mem[_nd_55 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_54));
              if (!DEVICE && !seq && fid_nofk(FID_timed)) {
                u64 _t_87 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
                e.mem[_t_87 + 0] = term_ctr(CID_SCon, _nd_55);
                e.mem[_t_87 + 1] = _h_17;
                e.mem[_t_87 + 2] = _h_18;
                return term_tsk(FID_timed, _t_87);
              }
              r0 = term_ctr(CID_SCon, _nd_55);
              r1 = _h_17;
              r2 = _h_18;
              WL_JMP(FID_timed);
            }
          } else {
            u32 _417_0 = ((_f_41 >> 0) & 1);
            u32 _418_0 = ((_f_41 >> 1) & 1);
            u32 _418_1 = ((_f_41 >> 2) & 1);
            u32 _418_2 = ((_f_41 >> 3) & 1);
            u32 _418_3 = ((_f_41 >> 4) & 1);
            u32 _418_4 = ((_f_41 >> 5) & 1);
            u32 _418_5 = ((_f_41 >> 6) & 1);
            u32 _418_6 = ((_f_41 >> 7) & 1);
            u32 _418_7 = ((_f_41 >> 8) & 1);
            u32 _418_8 = ((_f_41 >> 9) & 1);
            u32 _418_9 = ((_f_41 >> 10) & 1);
            u32 _418_10 = ((_f_41 >> 11) & 1);
            u32 _418_11 = ((_f_41 >> 12) & 1);
            u32 _418_12 = ((_f_41 >> 13) & 1);
            u32 _418_13 = ((_f_41 >> 14) & 1);
            u32 _418_14 = ((_f_41 >> 15) & 1);
            u32 _418_15 = ((_f_41 >> 16) & 1);
            u32 _418_16 = ((_f_41 >> 17) & 1);
            u32 _418_17 = ((_f_41 >> 18) & 1);
            u32 _418_18 = ((_f_41 >> 19) & 1);
            u32 _418_19 = ((_f_41 >> 20) & 1);
            u32 _418_20 = ((_f_41 >> 21) & 1);
            u32 _418_21 = ((_f_41 >> 22) & 1);
            u32 _418_22 = ((_f_41 >> 23) & 1);
            u32 _418_23 = ((_f_41 >> 24) & 1);
            u32 _418_24 = ((_f_41 >> 25) & 1);
            u32 _418_25 = ((_f_41 >> 26) & 1);
            u32 _418_26 = ((_f_41 >> 27) & 1);
            u32 _418_27 = ((_f_41 >> 28) & 1);
            u32 _418_28 = ((_f_41 >> 29) & 1);
            u32 _418_29 = ((_f_41 >> 30) & 1);
            u32 _418_30 = ((_f_41 >> 31) & 1);
            u64 _nd_56 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
            e.mem[_nd_56 + 0] = rfc_seal(e, (((u64)_417_0 << 0) | ((u64)_418_0 << 1) | ((u64)_418_1 << 2) | ((u64)_418_2 << 3) | ((u64)_418_3 << 4) | ((u64)_418_4 << 5) | ((u64)_418_5 << 6) | ((u64)_418_6 << 7) | ((u64)_418_7 << 8) | ((u64)_418_8 << 9) | ((u64)_418_9 << 10) | ((u64)_418_10 << 11) | ((u64)_418_11 << 12) | ((u64)_418_12 << 13) | ((u64)_418_13 << 14) | ((u64)_418_14 << 15) | ((u64)_418_15 << 16) | ((u64)_418_16 << 17) | ((u64)_418_17 << 18) | ((u64)_418_18 << 19) | ((u64)_418_19 << 20) | ((u64)_418_20 << 21) | ((u64)_418_21 << 22) | ((u64)_418_22 << 23) | ((u64)_418_23 << 24) | ((u64)_418_24 << 25) | ((u64)_418_25 << 26) | ((u64)_418_26 << 27) | ((u64)_418_27 << 28) | ((u64)_418_28 << 29) | ((u64)_418_29 << 30) | ((u64)_418_30 << 31)));
            e.mem[_nd_56 + 1] = rfc_seal(e, _f_42);
            u64 _nd_57 = _sp_11 >= HEAP_OFF ? _sp_11 : heap_alloc(e, cls_fit(2));
            e.mem[_nd_57 + 0] = rfc_seal(e, 99ull);
            e.mem[_nd_57 + 1] = rfc_seal(e, term_ctr(CID_SCon, _nd_56));
            if (!DEVICE && !seq && fid_nofk(FID_timed)) {
              u64 _t_88 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
              e.mem[_t_88 + 0] = term_ctr(CID_SCon, _nd_57);
              e.mem[_t_88 + 1] = _h_17;
              e.mem[_t_88 + 2] = _h_18;
              return term_tsk(FID_timed, _t_88);
            }
            r0 = term_ctr(CID_SCon, _nd_57);
            r1 = _h_17;
            r2 = _h_18;
            WL_JMP(FID_timed);
          }
        } else {
          u64 _nd_58 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
          e.mem[_nd_58 + 0] = rfc_seal(e, 99ull);
          e.mem[_nd_58 + 1] = rfc_seal(e, _f_32);
          if (!DEVICE && !seq && fid_nofk(FID_timed)) {
            u64 _t_89 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
            e.mem[_t_89 + 0] = term_ctr(CID_SCon, _nd_58);
            e.mem[_t_89 + 1] = _h_17;
            e.mem[_t_89 + 2] = _h_18;
            return term_tsk(FID_timed, _t_89);
          }
          r0 = term_ctr(CID_SCon, _nd_58);
          r1 = _h_17;
          r2 = _h_18;
          WL_JMP(FID_timed);
        }
      } else {
        u32 _351_0 = ((_f_31 >> 1) & 1);
        u32 _352_0 = ((_f_31 >> 2) & 1);
        u32 _352_1 = ((_f_31 >> 3) & 1);
        u32 _352_2 = ((_f_31 >> 4) & 1);
        u32 _352_3 = ((_f_31 >> 5) & 1);
        u32 _352_4 = ((_f_31 >> 6) & 1);
        u32 _352_5 = ((_f_31 >> 7) & 1);
        u32 _352_6 = ((_f_31 >> 8) & 1);
        u32 _352_7 = ((_f_31 >> 9) & 1);
        u32 _352_8 = ((_f_31 >> 10) & 1);
        u32 _352_9 = ((_f_31 >> 11) & 1);
        u32 _352_10 = ((_f_31 >> 12) & 1);
        u32 _352_11 = ((_f_31 >> 13) & 1);
        u32 _352_12 = ((_f_31 >> 14) & 1);
        u32 _352_13 = ((_f_31 >> 15) & 1);
        u32 _352_14 = ((_f_31 >> 16) & 1);
        u32 _352_15 = ((_f_31 >> 17) & 1);
        u32 _352_16 = ((_f_31 >> 18) & 1);
        u32 _352_17 = ((_f_31 >> 19) & 1);
        u32 _352_18 = ((_f_31 >> 20) & 1);
        u32 _352_19 = ((_f_31 >> 21) & 1);
        u32 _352_20 = ((_f_31 >> 22) & 1);
        u32 _352_21 = ((_f_31 >> 23) & 1);
        u32 _352_22 = ((_f_31 >> 24) & 1);
        u32 _352_23 = ((_f_31 >> 25) & 1);
        u32 _352_24 = ((_f_31 >> 26) & 1);
        u32 _352_25 = ((_f_31 >> 27) & 1);
        u32 _352_26 = ((_f_31 >> 28) & 1);
        u32 _352_27 = ((_f_31 >> 29) & 1);
        u32 _352_28 = ((_f_31 >> 30) & 1);
        u32 _352_29 = ((_f_31 >> 31) & 1);
        u64 _nd_59 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_59 + 0] = rfc_seal(e, (((u64)1 << 0) | ((u64)_351_0 << 1) | ((u64)_352_0 << 2) | ((u64)_352_1 << 3) | ((u64)_352_2 << 4) | ((u64)_352_3 << 5) | ((u64)_352_4 << 6) | ((u64)_352_5 << 7) | ((u64)_352_6 << 8) | ((u64)_352_7 << 9) | ((u64)_352_8 << 10) | ((u64)_352_9 << 11) | ((u64)_352_10 << 12) | ((u64)_352_11 << 13) | ((u64)_352_12 << 14) | ((u64)_352_13 << 15) | ((u64)_352_14 << 16) | ((u64)_352_15 << 17) | ((u64)_352_16 << 18) | ((u64)_352_17 << 19) | ((u64)_352_18 << 20) | ((u64)_352_19 << 21) | ((u64)_352_20 << 22) | ((u64)_352_21 << 23) | ((u64)_352_22 << 24) | ((u64)_352_23 << 25) | ((u64)_352_24 << 26) | ((u64)_352_25 << 27) | ((u64)_352_26 << 28) | ((u64)_352_27 << 29) | ((u64)_352_28 << 30) | ((u64)_352_29 << 31)));
        e.mem[_nd_59 + 1] = rfc_seal(e, _f_32);
        if (!DEVICE && !seq && fid_nofk(FID_timed)) {
          u64 _t_90 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
          e.mem[_t_90 + 0] = term_ctr(CID_SCon, _nd_59);
          e.mem[_t_90 + 1] = _h_17;
          e.mem[_t_90 + 2] = _h_18;
          return term_tsk(FID_timed, _t_90);
        }
        r0 = term_ctr(CID_SCon, _nd_59);
        r1 = _h_17;
        r2 = _h_18;
        WL_JMP(FID_timed);
      }
    } else {
      if (!DEVICE && !seq && fid_nofk(FID_timed)) {
        u64 _t_91 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
        e.mem[_t_91 + 0] = _f_29;
        e.mem[_t_91 + 1] = _h_17;
        e.mem[_t_91 + 2] = _h_18;
        return term_tsk(FID_timed, _t_91);
      }
      r0 = _f_29;
      r1 = _h_17;
      r2 = _h_18;
      WL_JMP(FID_timed);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k641)
    WL_POPN(1);
    Term _h_19 = STK(0);
    Term _p_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _p_0;
      STK(1) = FID_main_k642;
      WL_PUSHN(2);
    } else {
      u64 _t_29 = task_node(e, FID_main_k642, WL_CONT, WL_IDX, 1);
      e.mem[_t_29 + 0] = _p_0;
      WL_CONT = term_tsk(FID_main_k642, _t_29);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID____Spec_size)) {
      u64 _t_30 = task_node(e, FID____Spec_size, WL_CONT, WL_IDX, 0);
      e.mem[_t_30 + 0] = _h_19;
      return term_tsk(FID____Spec_size, _t_30);
    }
    r0 = _h_19;
    WL_JMP(FID____Spec_size);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k642)
    WL_POPN(1);
    Term _p_1 = STK(0);
    Term _n_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _p_1;
      STK(1) = _n_0;
      STK(2) = FID_main_k643;
      WL_PUSHN(3);
    } else {
      u64 _t_31 = task_node(e, FID_main_k643, WL_CONT, WL_IDX, 1);
      e.mem[_t_31 + 0] = _p_1;
      e.mem[_t_31 + 1] = _n_0;
      WL_CONT = term_tsk(FID_main_k643, _t_31);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Nat_show)) {
      u64 _t_32 = task_node(e, FID_Nat_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_32 + 0] = _n_0;
      return term_tsk(FID_Nat_show, _t_32);
    }
    r0 = _n_0;
    WL_JMP(FID_Nat_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k643)
    WL_POPN(2);
    Term _p_2 = STK(0);
    Term _n_1 = STK(1);
    Term _h_20 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _p_2;
      STK(1) = _n_1;
      STK(2) = _h_20;
      STK(3) = FID_main_k644;
      WL_PUSHN(4);
    } else {
      u64 _t_33 = task_node(e, FID_main_k644, WL_CONT, WL_IDX, 1);
      e.mem[_t_33 + 0] = _p_2;
      e.mem[_t_33 + 1] = _n_1;
      e.mem[_t_33 + 2] = _h_20;
      WL_CONT = term_tsk(FID_main_k644, _t_33);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_time)) {
      u64 _t_34 = task_node(e, FID_Telomare_time, WL_CONT, WL_IDX, 0);
      e.mem[_t_34 + 0] = _p_2;
      e.mem[_t_34 + 1] = _n_1;
      return term_tsk(FID_Telomare_time, _t_34);
    }
    r0 = _p_2;
    r1 = _n_1;
    WL_JMP(FID_Telomare_time);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k644)
    WL_POPN(3);
    Term _p_3 = STK(0);
    Term _n_2 = STK(1);
    Term _h_22 = STK(2);
    Term _h_21 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _p_3;
      STK(1) = _n_2;
      STK(2) = _h_22;
      STK(3) = FID_main_k645;
      WL_PUSHN(4);
    } else {
      u64 _t_35 = task_node(e, FID_main_k645, WL_CONT, WL_IDX, 1);
      e.mem[_t_35 + 0] = _p_3;
      e.mem[_t_35 + 1] = _n_2;
      e.mem[_t_35 + 2] = _h_22;
      WL_CONT = term_tsk(FID_main_k645, _t_35);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Nat_show)) {
      u64 _t_36 = task_node(e, FID_Nat_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_36 + 0] = _h_21;
      return term_tsk(FID_Nat_show, _t_36);
    }
    r0 = _h_21;
    WL_JMP(FID_Nat_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k645)
    WL_POPN(3);
    Term _p_4 = STK(0);
    Term _n_3 = STK(1);
    Term _h_24 = STK(2);
    Term _h_23 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_24;
      STK(1) = _h_23;
      STK(2) = FID_main_k646;
      WL_PUSHN(3);
    } else {
      u64 _t_37 = task_node(e, FID_main_k646, WL_CONT, WL_IDX, 1);
      e.mem[_t_37 + 0] = _h_24;
      e.mem[_t_37 + 1] = _h_23;
      WL_CONT = term_tsk(FID_main_k646, _t_37);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_space)) {
      u64 _t_38 = task_node(e, FID_Telomare_space, WL_CONT, WL_IDX, 0);
      e.mem[_t_38 + 0] = _p_4;
      e.mem[_t_38 + 1] = _n_3;
      return term_tsk(FID_Telomare_space, _t_38);
    }
    r0 = _p_4;
    r1 = _n_3;
    WL_JMP(FID_Telomare_space);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k646)
    WL_POPN(2);
    Term _h_26 = STK(0);
    Term _h_27 = STK(1);
    Term _h_25 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_26;
      STK(1) = _h_27;
      STK(2) = FID_main_k647;
      WL_PUSHN(3);
    } else {
      u64 _t_39 = task_node(e, FID_main_k647, WL_CONT, WL_IDX, 1);
      e.mem[_t_39 + 0] = _h_26;
      e.mem[_t_39 + 1] = _h_27;
      WL_CONT = term_tsk(FID_main_k647, _t_39);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Nat_show)) {
      u64 _t_40 = task_node(e, FID_Nat_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_40 + 0] = _h_25;
      return term_tsk(FID_Nat_show, _t_40);
    }
    r0 = _h_25;
    WL_JMP(FID_Nat_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k647)
    WL_POPN(2);
    Term _h_29 = STK(0);
    Term _h_30 = STK(1);
    Term _h_28 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_29;
      STK(1) = _h_30;
      STK(2) = FID_main_k648;
      WL_PUSHN(3);
    } else {
      u64 _t_41 = task_node(e, FID_main_k648, WL_CONT, WL_IDX, 1);
      e.mem[_t_41 + 0] = _h_29;
      e.mem[_t_41 + 1] = _h_30;
      WL_CONT = term_tsk(FID_main_k648, _t_41);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_42 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_42 + 0] = term_ctr(CID_SCon, STAT_OFF + 96);
      e.mem[_t_42 + 1] = _h_28;
      return term_tsk(FID_String_append, _t_42);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 96);
    r1 = _h_28;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k648)
    WL_POPN(2);
    Term _h_32 = STK(0);
    Term _h_33 = STK(1);
    Term _h_31 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_32;
      STK(1) = FID_main_k649;
      WL_PUSHN(2);
    } else {
      u64 _t_43 = task_node(e, FID_main_k649, WL_CONT, WL_IDX, 1);
      e.mem[_t_43 + 0] = _h_32;
      WL_CONT = term_tsk(FID_main_k649, _t_43);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_44 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_44 + 0] = _h_33;
      e.mem[_t_44 + 1] = _h_31;
      return term_tsk(FID_String_append, _t_44);
    }
    r0 = _h_33;
    r1 = _h_31;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k649)
    WL_POPN(1);
    Term _h_35 = STK(0);
    Term _h_34 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_35;
      STK(1) = FID_main_k650;
      WL_PUSHN(2);
    } else {
      u64 _t_45 = task_node(e, FID_main_k650, WL_CONT, WL_IDX, 1);
      e.mem[_t_45 + 0] = _h_35;
      WL_CONT = term_tsk(FID_main_k650, _t_45);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_46 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_46 + 0] = term_ctr(CID_SCon, STAT_OFF + 104);
      e.mem[_t_46 + 1] = _h_34;
      return term_tsk(FID_String_append, _t_46);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 104);
    r1 = _h_34;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k650)
    WL_POPN(1);
    Term _h_37 = STK(0);
    Term _h_36 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k651;
      WL_PUSHN(1);
    } else {
      u64 _t_47 = task_node(e, FID_main_k651, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k651, _t_47);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_48 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_48 + 0] = _h_37;
      e.mem[_t_48 + 1] = _h_36;
      return term_tsk(FID_String_append, _t_48);
    }
    r0 = _h_37;
    r1 = _h_36;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k651)
    Term _h_38 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k652;
      WL_PUSHN(1);
    } else {
      u64 _t_49 = task_node(e, FID_main_k652, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k652, _t_49);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_50 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_50 + 0] = term_ctr(CID_SCon, STAT_OFF + 110);
      e.mem[_t_50 + 1] = _h_38;
      return term_tsk(FID_String_append, _t_50);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 110);
    r1 = _h_38;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k652)
    Term _h_39 = r0;
    WL_OPEN
    u64 _nd_8 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_8 + 0] = _h_39;
    r0 = term_clo(FID_IO_print, _nd_8);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c653)
    Term _h_40 = r0;
    Term _h_41 = r1;
    Term _x_15 = r2;
    WL_OPEN
    u64 _nd_40 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_40 + 0] = _h_40;
    e.mem[_nd_40 + 1] = _h_41;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_86 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_86 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_86 + 1] = term_clo(FID_main_c654, _nd_40);
      e.mem[_t_86 + 2] = _x_15;
      return term_tsk(FID_IO_bind, _t_86);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_main_c654, _nd_40);
    r2 = _x_15;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c654)
    Term _h_42 = r0;
    Term _h_43 = r1;
    Term _x_16 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_43;
      STK(1) = _x_16;
      STK(2) = FID_main_k655;
      WL_PUSHN(3);
    } else {
      u64 _t_61 = task_node(e, FID_main_k655, WL_CONT, WL_IDX, 1);
      e.mem[_t_61 + 0] = _h_43;
      e.mem[_t_61 + 1] = _x_16;
      WL_CONT = term_tsk(FID_main_k655, _t_61);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_of)) {
      u64 _t_62 = task_node(e, FID_Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_62 + 0] = _h_42;
      return term_tsk(FID_Telomare_of, _t_62);
    }
    r0 = _h_42;
    WL_JMP(FID_Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k655)
    WL_POPN(2);
    Term _h_45 = STK(0);
    Term _x_17 = STK(1);
    Term _h_44 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_45;
      STK(1) = _x_17;
      STK(2) = FID_main_k656;
      WL_PUSHN(3);
    } else {
      u64 _t_63 = task_node(e, FID_main_k656, WL_CONT, WL_IDX, 1);
      e.mem[_t_63 + 0] = _h_45;
      e.mem[_t_63 + 1] = _x_17;
      WL_CONT = term_tsk(FID_main_k656, _t_63);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_compile)) {
      u64 _t_64 = task_node(e, FID_Telomare_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_64 + 0] = _h_44;
      return term_tsk(FID_Telomare_compile, _t_64);
    }
    r0 = _h_44;
    WL_JMP(FID_Telomare_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k656)
    WL_POPN(2);
    Term _h_49 = STK(0);
    Term _x_18 = STK(1);
    u32 _h_46 = r0;
    Term _h_47 = r1;
    Term _h_48 = r2;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_37(e, _o_0, _h_46, _h_47, _h_48) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    if (seq) {
      WL_ROOM(4);
      STK(0) = _h_49;
      STK(1) = _x_18;
      STK(2) = _v_0;
      STK(3) = FID_main_k657;
      WL_PUSHN(4);
    } else {
      u64 _t_65 = task_node(e, FID_main_k657, WL_CONT, WL_IDX, 1);
      e.mem[_t_65 + 0] = _h_49;
      e.mem[_t_65 + 1] = _x_18;
      e.mem[_t_65 + 2] = _v_0;
      WL_CONT = term_tsk(FID_main_k657, _t_65);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Telomare_plan)) {
      u64 _t_66 = task_node(e, FID_Telomare_plan, WL_CONT, WL_IDX, 0);
      e.mem[_t_66 + 0] = _v_0;
      return term_tsk(FID_Telomare_plan, _t_66);
    }
    r0 = _v_0;
    WL_JMP(FID_Telomare_plan);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k657)
    WL_POPN(3);
    Term _h_50 = STK(0);
    Term _x_19 = STK(1);
    Term _v_1 = STK(2);
    Term _pl_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _x_19;
      STK(1) = FID_main_k658;
      WL_PUSHN(2);
    } else {
      u64 _t_67 = task_node(e, FID_main_k658, WL_CONT, WL_IDX, 1);
      e.mem[_t_67 + 0] = _x_19;
      WL_CONT = term_tsk(FID_main_k658, _t_67);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Gpu_drive)) {
      u64 _t_68 = task_node(e, FID_Gpu_drive, WL_CONT, WL_IDX, 0);
      e.mem[_t_68 + 0] = _v_1;
      e.mem[_t_68 + 1] = _pl_0;
      e.mem[_t_68 + 2] = _h_50;
      e.mem[_t_68 + 3] = 0;
      return term_tsk(FID_Gpu_drive, _t_68);
    }
    r0 = _v_1;
    r1 = _pl_0;
    r2 = _h_50;
    r3 = 0;
    WL_JMP(FID_Gpu_drive);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k658)
    WL_POPN(1);
    Term _x_20 = STK(0);
    Term _h_51 = r0;
    WL_OPEN
    u64 _nd_41 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_41 + 0] = _x_20;
    e.mem[_nd_41 + 1] = _h_51;
    r0 = term_clo(FID_main_c659, _nd_41);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c659)
    Term _x_22 = r0;
    Term _h_52 = r1;
    Term _x_21 = r2;
    WL_OPEN
    u64 _nd_42 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_42 + 0] = _x_22;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_85 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_85 + 0] = _h_52;
      e.mem[_t_85 + 1] = term_clo(FID_main_c660, _nd_42);
      e.mem[_t_85 + 2] = _x_21;
      return term_tsk(FID_IO_bind, _t_85);
    }
    r0 = _h_52;
    r1 = term_clo(FID_main_c660, _nd_42);
    r2 = _x_21;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c660)
    Term _x_24 = r0;
    Term _x_23 = r1;
    WL_OPEN
    u64 _nd_43 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_43 + 0] = _x_24;
    e.mem[_nd_43 + 1] = _x_23;
    r0 = term_clo(FID_main_c661, _nd_43);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c661)
    Term _x_26 = r0;
    Term _x_27 = r1;
    Term _x_25 = r2;
    WL_OPEN
    Term _v_2 = 0;
    Term _o_1[1];
    if (spin_58(e, _o_1, _x_27) == 0) {
      return 0;
    }
    _v_2 = _o_1[0];
    u64 _nd_44 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_44 + 0] = _v_2;
    u64 _nd_45 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_45 + 0] = _x_26;
    e.mem[_nd_45 + 1] = _x_27;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_84 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_84 + 0] = term_clo(FID_IO_print_err, _nd_44);
      e.mem[_t_84 + 1] = term_clo(FID_main_c662, _nd_45);
      e.mem[_t_84 + 2] = _x_25;
      return term_tsk(FID_IO_bind, _t_84);
    }
    r0 = term_clo(FID_IO_print_err, _nd_44);
    r1 = term_clo(FID_main_c662, _nd_45);
    r2 = _x_25;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c662)
    Term _x_29 = r0;
    Term _x_30 = r1;
    Term _x_28 = r2;
    WL_OPEN
    u64 _nd_46 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_46 + 0] = _x_29;
    e.mem[_nd_46 + 1] = _x_30;
    r0 = term_clo(FID_main_c663, _nd_46);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c663)
    Term _x_32 = r0;
    Term _x_33 = r1;
    Term _x_31 = r2;
    WL_OPEN
    u64 _nd_47 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_47 + 0] = _x_32;
    e.mem[_nd_47 + 1] = _x_33;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_83 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_83 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_83 + 1] = term_clo(FID_main_c664, _nd_47);
      e.mem[_t_83 + 2] = _x_31;
      return term_tsk(FID_IO_bind, _t_83);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_main_c664, _nd_47);
    r2 = _x_31;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c664)
    Term _x_35 = r0;
    Term _x_36 = r1;
    Term _x_34 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _x_35;
      STK(1) = _x_34;
      STK(2) = FID_main_k665;
      WL_PUSHN(3);
    } else {
      u64 _t_69 = task_node(e, FID_main_k665, WL_CONT, WL_IDX, 1);
      e.mem[_t_69 + 0] = _x_35;
      e.mem[_t_69 + 1] = _x_34;
      WL_CONT = term_tsk(FID_main_k665, _t_69);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_show)) {
      u64 _t_70 = task_node(e, FID_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_70 + 0] = _x_36;
      return term_tsk(FID_show, _t_70);
    }
    r0 = _x_36;
    WL_JMP(FID_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k665)
    WL_POPN(2);
    Term _x_37 = STK(0);
    Term _x_38 = STK(1);
    Term _h_53 = r0;
    WL_OPEN
    u64 _nd_48 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_48 + 0] = _x_37;
    e.mem[_nd_48 + 1] = _x_38;
    e.mem[_nd_48 + 2] = _h_53;
    r0 = term_clo(FID_main_c666, _nd_48);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c666)
    Term _x_40 = r0;
    Term _x_41 = r1;
    Term _h_54 = r2;
    Term _x_39 = r3;
    WL_OPEN
    u64 _nd_49 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_49 + 0] = _h_54;
    u64 _nd_50 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_50 + 0] = _x_40;
    e.mem[_nd_50 + 1] = _x_41;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_82 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_82 + 0] = term_clo(FID_IO_print, _nd_49);
      e.mem[_t_82 + 1] = term_clo(FID_main_c667, _nd_50);
      e.mem[_t_82 + 2] = _x_39;
      return term_tsk(FID_IO_bind, _t_82);
    }
    r0 = term_clo(FID_IO_print, _nd_49);
    r1 = term_clo(FID_main_c667, _nd_50);
    r2 = _x_39;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c667)
    Term _x_43 = r0;
    Term _x_44 = r1;
    Term _x_42 = r2;
    WL_OPEN
    u64 _nd_51 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_51 + 0] = _x_43;
    e.mem[_nd_51 + 1] = _x_44;
    r0 = term_clo(FID_main_c668, _nd_51);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c668)
    Term _x_46 = r0;
    Term _x_47 = r1;
    Term _x_45 = r2;
    WL_OPEN
    u64 _nd_52 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_52 + 0] = _x_46;
    e.mem[_nd_52 + 1] = _x_47;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_81 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_81 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_81 + 1] = term_clo(FID_main_c669, _nd_52);
      e.mem[_t_81 + 2] = _x_45;
      return term_tsk(FID_IO_bind, _t_81);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_main_c669, _nd_52);
    r2 = _x_45;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c669)
    Term _x_49 = r0;
    Term _x_50 = r1;
    Term _x_48 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _x_50;
      STK(1) = _x_48;
      STK(2) = FID_main_k670;
      WL_PUSHN(3);
    } else {
      u64 _t_71 = task_node(e, FID_main_k670, WL_CONT, WL_IDX, 1);
      e.mem[_t_71 + 0] = _x_50;
      e.mem[_t_71 + 1] = _x_48;
      WL_CONT = term_tsk(FID_main_k670, _t_71);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Nat_show)) {
      u64 _t_72 = task_node(e, FID_Nat_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_72 + 0] = (_x_50 < _x_49 ? 0 : _x_50 - _x_49);
      return term_tsk(FID_Nat_show, _t_72);
    }
    r0 = (_x_50 < _x_49 ? 0 : _x_50 - _x_49);
    WL_JMP(FID_Nat_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k670)
    WL_POPN(2);
    Term _x_51 = STK(0);
    Term _x_52 = STK(1);
    Term _h_55 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_55;
      STK(1) = FID_main_k671;
      WL_PUSHN(2);
    } else {
      u64 _t_73 = task_node(e, FID_main_k671, WL_CONT, WL_IDX, 1);
      e.mem[_t_73 + 0] = _h_55;
      WL_CONT = term_tsk(FID_main_k671, _t_73);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Nat_show)) {
      u64 _t_74 = task_node(e, FID_Nat_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_74 + 0] = (_x_52 < _x_51 ? 0 : _x_52 - _x_51);
      return term_tsk(FID_Nat_show, _t_74);
    }
    r0 = (_x_52 < _x_51 ? 0 : _x_52 - _x_51);
    WL_JMP(FID_Nat_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k671)
    WL_POPN(1);
    Term _h_57 = STK(0);
    Term _h_56 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_57;
      STK(1) = FID_main_k672;
      WL_PUSHN(2);
    } else {
      u64 _t_75 = task_node(e, FID_main_k672, WL_CONT, WL_IDX, 1);
      e.mem[_t_75 + 0] = _h_57;
      WL_CONT = term_tsk(FID_main_k672, _t_75);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_76 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_76 + 0] = term_ctr(CID_SCon, STAT_OFF + 80);
      e.mem[_t_76 + 1] = _h_56;
      return term_tsk(FID_String_append, _t_76);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 80);
    r1 = _h_56;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k672)
    WL_POPN(1);
    Term _h_59 = STK(0);
    Term _h_58 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k673;
      WL_PUSHN(1);
    } else {
      u64 _t_77 = task_node(e, FID_main_k673, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k673, _t_77);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_78 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_78 + 0] = _h_59;
      e.mem[_t_78 + 1] = _h_58;
      return term_tsk(FID_String_append, _t_78);
    }
    r0 = _h_59;
    r1 = _h_58;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k673)
    Term _h_60 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k674;
      WL_PUSHN(1);
    } else {
      u64 _t_79 = task_node(e, FID_main_k674, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k674, _t_79);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_80 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_80 + 0] = term_ctr(CID_SCon, STAT_OFF + 84);
      e.mem[_t_80 + 1] = _h_60;
      return term_tsk(FID_String_append, _t_80);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 84);
    r1 = _h_60;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k674)
    Term _h_61 = r0;
    WL_OPEN
    u64 _nd_53 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_53 + 0] = _h_61;
    r0 = term_clo(FID_IO_print_err, _nd_53);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_IO_args)
    Term _k_0 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_0 + 0] = _k_0;
    r0 = term_ctr(CID_IO_args, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_IO_print)
    Term _text_0 = r0;
    Term _k_0 = r1;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = _text_0;
    e.mem[_nd_0 + 1] = _k_0;
    r0 = term_ctr(CID_IO_print, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_IO_now)
    Term _k_0 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_0 + 0] = _k_0;
    r0 = term_ctr(CID_IO_now, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_IO_print_err)
    Term _text_0 = r0;
    Term _k_0 = r1;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = _text_0;
    e.mem[_nd_0 + 1] = _k_0;
    r0 = term_ctr(CID_IO_print_err, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_Gpu_Gpu_run)
    Term _jobs_0 = r0;
    Term _k_0 = r1;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = _jobs_0;
    e.mem[_nd_0 + 1] = _k_0;
    r0 = term_ctr(CID_Gpu_Gpu_run, _nd_0);
    WL_RETN(1);
  }}
#endif

  WL_CASE(FID_ENTER)
    Term t = r0;
    WL_OPEN
    u32 f   = (u32)term_aux(t);
    u64 a   = term_loc(t);
    u32 war = fid_arity(f);
    WL_FRAME(t)
    seq |= fid_nofk(f) << 1;
    u32 rw = fid_resw(f);
    if (rw) {
      WL_LOAD(a + war - rw, rw)
      WL_ARGS(a, war - rw)
    } else {
      WL_LOAD(a, war)
    }
    heap_free(e, cls_fit(war + 2), a);
    WL_DYN(f);
  }}

  WL_CASE(FID_IO_emit)
    Term x = r0;
    WL_OPEN
    u64 l = heap_alloc(e, 0);
    e.mem[l] = x;
    r0 = term_ctr(CID_Emit, l);
    WL_RETN(1);
  }}

  WL_CASE(FID_Clo_apply)
    Term fun = r0;
    Term arg = r1;
    WL_OPEN
    u32 f    = (u32)term_aux(fun);
    u32 war  = fid_arity(f) - 1;
    u64 a    = term_loc(fun);
    WL_LOAD(a, war)
    spare_free(e, cls_fit(war), a);
    WL_LAST(arg)
    WL_DYN(f);
  }}

  WL_CASE(FID_EXIT)
    u32  n = rn;
    Term rv[WL_RESW];
    WL_SAVE(rv)
    WL_OPEN
    if (err_seen(e.mem)) {
      return 0;
    }
    WL_POPN(2);
    Term cont = STK(0);
    u32  idx  = (u32)STK(1);
    u32  wf   = (u32)term_aux(cont);
    if (cont != TERM_HOLE && fid_resw(wf)) {
      u64 wa = term_loc(cont);
      u32 wn = fid_arity(wf);
      WL_FRAME(cont)
      seq = (seq & 1) | fid_nofk(wf) << 1;
      WL_ARGS(wa, wn - n)
      heap_free(e, cls_fit(wn + 2), wa);
      WL_TAKE(rv)
      WL_DYN(wf);
    }
    return task_deliver(e.mem, cont, idx, rv, n);
  }}

#if DEVICE
  default: {
    err_post(e.mem, ERR_FIDS);
    return 0;
  }
  }
  }
}
#endif

// Monk
// ====

// One turn on a ring: its head task below put0 runs (a growing lane skips a
// fork-free one, unless on the host a forking frame follows it).
INLINE u32 monk_step(Env e, DEV Term* stk, u32 rg, u32 put0, u32 base, u32 stride,
  TG u32* cur) {
  DEV u64* H   = e.mem;
  bool     seq = stride == 0;
  DEV u32* get = ring_get(H, rg);
  if (*get == put0) {
    return 0;
  }
  DEV u32* lo = (DEV u32*)ring_slot(H, rg, *get);
  u32      hi = a32_load_acq(lo + 1);
  Term     t  = (((u64)hi << 32) | a32_load(lo)) & ~RFC_BIT;
  if ((hi >> 31) != ring_lap(*get) || (!seq && fid_nofk((u32)term_aux(t)))) {
    return 0;
  }
  a32_store(get, *get + 1);
  u32 spin = 0;
  for (;;) {
    Term r = work_loop(e, stk, t, seq);
    if (r == 0) {
      return 2;
    }
    if ((u32)H[task_tail(r) + 1] == 0) {
      bool nofk = fid_nofk((u32)term_aux(r));
      Term k    = H[task_tail(r)];
      if (err_spun(H, &spin)) {
        return 2;
      }
      if (stride != 0 && nofk && (DEVICE || k == TERM_HOLE
        || !fid_resw((u32)term_aux(k)) || fid_nofk((u32)term_aux(k)))) {
        ring_push(H, ring_pick(base, stride, cur), r);
        return 2;
      }
      t      = r;
      seq    = false;
      stride = nofk ? stride : 0;
      continue;
    }
    task_deal(H, r, base, stride, cur);
    return 1;
  }
}

// Dev
// ===

// One kernel: pass 0 grows the frontier until its group is full or nothing
// grew, pass 1 runs the c-th deal on lane c, pass 3 is pass 1 on the lane's
// own ring after a small grow, and pass 2 slides each bank's [top, wr) onto
// rd in one group. TG_HOLD words of threadgroup memory keep one group per
// Apple core.

#if DEVICE

INLINE void dev_cut(Env e) {
  if (err_seen(e.mem)) {
    return;
  }
  for (u32 c = 0; c < NCLS_ALL; c += 1) {
    u64 gen = (u64)KEEP(c) << c;
    while (ALC_LEN(e, c) >= gen) {
      u64 head = ALC_AT(e, c);
      u64 tail = head;
      for (u32 i = 1; i < KEEP(c); i += 1) {
        tail = e.mem[tail];
      }
      ALC_AT(e, c)    = e.mem[tail];
      ALC_LEN(e, c)  -= gen;
      e.mem[tail]     = 0;
      bank_push(e.mem, c, head);
    }
  }
}

INLINE void bank_pack(DEV u64* H, u32 lane) {
  for (u32 c = 0; c < NCLS_ALL; c += 1) {
    DEV Bank* b  = bank_at(H, c);
    u32       rd = b->rd;
    u32       n  = b->wr - b->top;
    for (u32 i = 0; i < n; i += CUBE_T) {
      Term v = i + lane < n ? H[b->off + b->top + i + lane] : 0;
      BAR();
      if (i + lane < n) {
        H[b->off + rd + i + lane] = v;
      }
    }
    BAR();
    if (lane == 0) {
      b->rd = b->wr = b->top = rd + n;
    }
  }
}

#ifdef __METAL_VERSION__
kernel void bend_dev(DEV u64* H [[buffer(0)]], constant u32& pass [[buffer(1)]],
  TG u32* vote [[threadgroup(0)]],
  u32 grids [[threadgroups_per_grid]],
  u32 row [[threadgroup_position_in_grid]],
  u32 lane [[thread_position_in_threadgroup]]) {
#else
extern "C" __global__ void bend_dev(DEV u64* H, u32 pass, u32 at) {
  __shared__ u32 vote[3];
  u32 grids = gridDim.x;
  u32 row   = blockIdx.x;
  u32 lane  = threadIdx.x;
  if (!turn_groups(H[H_FRONT], at)) {
    return;
  }
#endif
  if (pass == 2) {
    bank_pack(H, lane);
    if (lane == 0) {
      turn_set(H, root_done(H) || err_seen(H) ? 0
        : a32_exch(a32_at(H, H_CURSOR), 0));
    }
    return;
  }
  u32 stride = grids == 1 ? CUBE_G : 1;
  u32 me     = row * CUBE_T + stride * lane;
  u32 rg     = pass == 1 ? ring_flip(me) : me;
  Env e      = { H, H + ALC_OFF + me };
  DEV Term* stk = (DEV Term*)(H + STAK_OFF + me);
  if (lane == 0) {
    for (u32 i = 0; i < 3; i += 1) {
      a32_store(vote + i, 0);
    }
  }
  BAR();
  u32 put0      = a32_load(pass == 3 ? ring_held(H, rg) : ring_put(H, rg));
  u32 seen_has  = 0;
  u32 seen_grew = 0;
  for (;;) {
    if (pass) {
      if (*ring_get(H, rg) == put0 || err_seen(H)) {
        break;
      }
    } else {
      put0 = a32_load(ring_put(H, rg));
      u32 has = put0 != a32_load(ring_get(H, rg));
      if (lane == 0 && (err_seen(H) || root_done(H))) {
        has = CUBE_T;
      }
      a32_add(vote + 2, has);
      BAR();
      has = a32_load(vote + 2);
      if (has - seen_has >= CUBE_T) {
        break;
      }
      seen_has = has;
    }
    u32 ran = monk_step(e, stk, rg, put0, row * CUBE_T, pass ? 0 : stride,
      vote);
    if (!pass) {
      if (ran == 1) {
        a32_add(vote + 1, 1);
      }
      BARD();
      u32 grew = a32_load(vote + 1);
      if (grew == seen_grew) {
        break;
      }
      seen_grew = grew;
    }
  }
  if (pass == 0) {
    a32_store(ring_held(H, rg), a32_load(ring_put(H, rg)));
  }
  dev_cut(e);
}

#endif

// Window
// ======

// Linux's window fill (the Mac's is window_msl): an Image is a quadtree over
// 2^k x 2^k (Qua splits tl, tr, bl, br; Pix is 0xRRGGBB).
#if __linux__ || BEND_RTC

INLINE u32 window_pix(DEV u64* H, Term t, u32 k, u32 x, u32 y) {
  for (u32 i = k; term_tag(t) == TAG_CTR;) {
    u32 j = 0;
    if (i > 0) {
      i -= 1;
      j = ((y >> i) & 1) * 2 + ((x >> i) & 1);
    }
    t = H[term_peek(H, t) + j];
  }
  return (u32)term_loc(t) & 0xFFFFFF;
}

#ifdef BEND_RTC
extern "C" __global__ void window_dev(DEV u64* H, Term root, u32 w, u32 h,
  u32 k, u32* out) {
  u32 x = blockIdx.x * blockDim.x + threadIdx.x;
  u32 y = blockIdx.y * blockDim.y + threadIdx.y;
  if (x < w && y < h) {
    out[y * w + x] = window_pix(H, root, k, x, y);
  }
}
#endif

#endif

#if !DEVICE

// Row
// ===

static u64 io_tick(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec * 1000000000ull + ts.tv_nsec;
}

// A row runs what precedes its forks on one thread; with fewer rows than
// threads, a grow past 1 ms deals its forks over the rows for idle threads.
static u32 row_grow(Env e, DEV Term* stk, u32 base, u32 stride, u32 want,
  u32 rows) {
  u64* H = e.mem;
  u32 cur = 0;
  u64 end = rows < pool_size ? io_tick() + 1000000 : ~0ull;
  for (;;) {
    u32 put0[CUBE_T];
    u32 has = 0;
    for (u32 i = 0; i < CUBE_T; i += 1) {
      put0[i] = *ring_put(H, base + i * stride);
      has += put0[i] != *ring_get(H, base + i * stride);
    }
    if (root_done(H) || has >= want) {
      return cur;
    }
    bool slow = io_tick() > end;
    u32 grew = 0;
    u32 ran  = 0;
    for (u32 i = 0; i < CUBE_T && ran != 2; i += 1) {
      ran   = monk_step(e, stk, base + i * stride, put0[i], slow ? 0 : base,
        slow ? CUBE_G : stride, slow ? a32_at(H, H_CURSOR) : &cur);
      grew += ran == 1;
    }
    if (grew == 0 || slow) {
      return cur;
    }
  }
}

// Pool
// ====

static void* pool_try(void* at, u64 bytes) {
  return mmap(at, bytes, PROT_READ | PROT_WRITE,
    MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
}

static void* pool_mmap(u64 bytes) {
  void* p = pool_try(NULL, bytes);
  if (p == MAP_FAILED) {
    err_fail("reservation failed");
  }
  return p;
}

static Term* pool_stack(void) {
  u64   len = 1ull << 31;
  u64   alt = 4 * SIGSTKSZ;
  char* p   = pool_mmap(len + 16384 + alt);
  if (mprotect(p + len, 16384, PROT_NONE)) {
    err_fail("stack guard failed");
  }
  stack_t ss = { .ss_sp = p + len + 16384, .ss_size = alt };
  sigaltstack(&ss, NULL);
  struct sigaction sa = { .sa_handler = err_trap,
    .sa_flags = SA_ONSTACK | SA_NODEFER };
  sigaction(SIGSEGV, &sa, NULL);
  sigaction(SIGBUS, &sa, NULL);
  return (Term*)p;
}

// A wait yields a while before it sleeps, so a short turn pays no wake.

#define POOL_WAIT(c, cv) \
  for (u32 s = 0; s < 128 && (c); s += 1) { \
    sched_yield(); \
  } \
  pthread_mutex_lock(&pool_lock); \
  while (c) { \
    pthread_cond_wait(&cv, &pool_lock); \
  } \
  pthread_mutex_unlock(&pool_lock);

static u32 pool_step(u32 rows) {
  u32 per = rows * CUBE_T / (32 * pool_size);
  return CUBE_T >> (31 - CLZ(per < LINE ? per | 1 : LINE));
}

static u32 pool_rows(Env e, DEV Term* stk) {
  u32 n = 0;
  for (;;) {
    u32 c    = a32_add(&pool_row, 1);
    u32 r    = c & 32767;
    u32 rows = c >> 15 & 255;
    u32 step = c >> 23 & 1 ? 1 : pool_step(rows);
    if (r >= rows * step) {
      if (n != 0 && a32_sub_rel(&pool_done, n) == n) {
        pthread_mutex_lock(&pool_lock);
        pthread_cond_signal(&pool_join);
        pthread_mutex_unlock(&pool_lock);
      }
      return c >> 24;
    }
    a32_acq(&pool_row);
    if (c >> 23 & 1) {
      row_grow(e, stk, r * CUBE_T, 1, CUBE_T, rows);
    } else {
      u32 row = r / step * CUBE_T;
      for (u32 rg = row + r % step; rg < row + CUBE_T; rg += step) {
        u32 put0 = a32_load(ring_put(e.mem, rg));
        while (*ring_get(e.mem, rg) != put0) {
          monk_step(e, stk, rg, put0, rg, 0, NULL);
        }
      }
    }
    n += 1;
  }
}

static void* pool_work(void* arg) {
  Term* stk  = pool_stack();
  u32   seen = 0;
  for (;;) {
    POOL_WAIT(a32_load(&pool_row) >> 24 == seen, pool_wake)
    seen = pool_rows((Env){ CORPUS, ALC[(uintptr_t)arg] }, stk);
  }
}

OUTLINE void pool_open(void) {
  static bool up;
  if (up) {
    return;
  }
  up = true;
  for (u32 w = 1; w < pool_size; w += 1) {
    pthread_t tid;
    if (pthread_create(&tid, NULL, pool_work, (void*)(uintptr_t)w)) {
      err_fail("pthread_create");
    }
  }
}

static int cpu_read(const char* path, long* a, long* b) {
  FILE* f = fopen(path, "r");
  if (f == NULL) {
    return 0;
  }
  int n = fscanf(f, "%ld %ld", a, b);
  fclose(f);
  return n;
}

static long cpu_count(void) {
  long n = sysconf(_SC_NPROCESSORS_ONLN);
#ifdef __linux__
  cpu_set_t set;
  if (sched_getaffinity(0, sizeof set, &set) == 0) {
    n = CPU_COUNT(&set);
  }
  long q = 0;
  long p = 0;
  if (cpu_read("/sys/fs/cgroup/cpu.max", &q, &p) != 2) {
    cpu_read("/sys/fs/cgroup/cpu/cpu.cfs_quota_us", &q, &p);
    cpu_read("/sys/fs/cgroup/cpu/cpu.cfs_period_us", &p, &p);
  }
  if (q > 0 && p > 0 && (q + p - 1) / p < n) {
    n = (q + p - 1) / p;
  }
#endif
  return n;
}

OUTLINE void pool_turn(bool grow, u32 rows) {
  static u32 turn;
  u32 n = rows < CUBE_G ? rows : CUBE_G;
  turn += 1;
  a32_store(&pool_done, grow ? n : n * pool_step(n));
  pthread_mutex_lock(&pool_lock);
  a32_store_rel(&pool_row, turn << 24 | grow << 23 | n << 15);
  pthread_cond_broadcast(&pool_wake);
  pthread_mutex_unlock(&pool_lock);
  pool_rows((Env){ CORPUS, ALC[0] }, io_stk);
  POOL_WAIT(a32_load_acq(&pool_done) != 0, pool_join)
}

// Gpu
// ===

// gpu_make compiles the device program into <binary>.gpu: Metal's binary
// archive, or CUDA's cubin behind a hash of the text; a launch loads it or
// compiles. CUDA sizes the bag by L2 (a group per 64 KB, 16..128) and runs
// one stream, which starts faster.

static const char* gpu_path(void) {
  static char path[4096];
  u32 n = sizeof path - 8;
#ifdef __APPLE__
  _NSGetExecutablePath(path, &n);
#else
  path[readlink("/proc/self/exe", path, n)] = 0;
#endif
  return strcat(path, ".gpu");
}

static void gpu_note(const char* path) {
  fprintf(stderr, "bend: compiling the GPU program (%s is missing or"
    " stale)\n", path);
}

#if !BEND_CUDA
#define gpu_map pool_mmap
#endif

#if BEND_METAL || BEND_CUDA

static void gpu_kernel(u32 pass, u32 at);

// Dispatch at runs on TURN_ROWS(at) groups.
static void gpu_run(void) {
  for (u32 i = 0; i < 5; i += 1) {
    gpu_kernel((u32[]){ 0, 0, 1, 3, 2 }[i], i);
  }
}

#endif

#if BEND_METAL

static void gpu_fail(NSError* err) {
  err_fail([[err localizedDescription] UTF8String]);
}

static const char* gpu_probe(void) {
  gpu_dev = MTLCreateSystemDefaultDevice();
  return gpu_dev == nil ? "this binary found no usable Metal GPU" : NULL;
}

static MTLComputePipelineDescriptor* gpu_desc(void) {
  NSError* err = nil;
  MTLCompileOptions* opts = [MTLCompileOptions new];
  opts.mathMode = MTLMathModeSafe;
  opts.preprocessorMacros = @{ @"CUBE_LOG": @(CUBE_LOG) };
  id<MTLLibrary> lib = [gpu_dev newLibraryWithSource:@(BEND_SRC) options:opts
    error:&err];
  if (!lib) {
    gpu_fail(err);
  }
  MTLComputePipelineDescriptor* d = [MTLComputePipelineDescriptor new];
  d.computeFunction = [lib newFunctionWithName:@"bend_dev"];
  return d;
}

static bool gpu_make(const char* path) {
  NSError* err = nil;
  id<MTLBinaryArchive> ar = [gpu_dev
    newBinaryArchiveWithDescriptor:[MTLBinaryArchiveDescriptor new] error:&err];
  if (![ar addComputePipelineFunctionsWithDescriptor:gpu_desc() error:&err]) {
    gpu_fail(err);
  }
  return [ar serializeToURL:[NSURL fileURLWithPath:@(path)] error:&err];
}

static id<MTLComputePipelineState> gpu_pipe(MTLComputePipelineDescriptor* d,
  id<MTLBinaryArchive> ar) {
  NSError* err = nil;
  d.binaryArchives = ar ? @[ar] : @[];
  id<MTLComputePipelineState> pso = [gpu_dev
    newComputePipelineStateWithDescriptor:d
    options:ar ? MTLPipelineOptionFailOnBinaryArchiveMiss : 0 reflection:nil
    error:&err];
  if (!pso && !ar) {
    gpu_fail(err);
  }
  return pso;
}

static u64 gpu_span(void) {
  u64 span = [gpu_dev recommendedMaxWorkingSetSize];
  u64 most = [gpu_dev maxBufferLength];
  span = span < most ? span : most;
  return span < (2ull << 30) ? span : 2ull << 30;
}

static void gpu_load(u64 bytes) {
  gpu_buf = [gpu_dev newBufferWithBytesNoCopy:CORPUS length:bytes
    options:MTLResourceStorageModeShared
      | MTLResourceHazardTrackingModeUntracked deallocator:nil];
  if (!gpu_buf) {
    u64  most = [gpu_dev maxBufferLength];
    char msg[96];
    snprintf(msg, sizeof msg, "--gpu %lluMB is over the device's %lluMB",
      (unsigned long long)(bytes >> 20), (unsigned long long)(most >> 20));
    err_fail(bytes > most ? msg : "the GPU span is more than the device has");
  }
  @autoreleasepool {
    gpu_que = [gpu_dev newCommandQueue];
    const char* path = gpu_path();
    MTLBinaryArchiveDescriptor* ad = [MTLBinaryArchiveDescriptor new];
    ad.url = [NSURL fileURLWithPath:@(path)];
    MTLComputePipelineDescriptor* d = gpu_desc();
    id<MTLBinaryArchive> ar = [gpu_dev newBinaryArchiveWithDescriptor:ad
      error:nil];
    gpu_pso = ar ? gpu_pipe(d, ar) : nil;
    if (!gpu_pso) {
      gpu_note(path);
      gpu_pso = gpu_pipe(d, nil);
    }
  }
}

static void gpu_kernel(u32 pass, u32 at) {
  [gpu_enc setBytes:&pass length:sizeof pass atIndex:1];
  [gpu_enc dispatchThreadgroupsWithIndirectBuffer:gpu_buf
    indirectBufferOffset:H_GROUPS * 8 + at * 12
    threadsPerThreadgroup:MTLSizeMake(CUBE_T, 1, 1)];
  [gpu_enc memoryBarrierWithScope:MTLBarrierScopeBuffers];
}

// A bang queues each round in its own command buffer, GPU_DEEP in flight,
// chained by one event, until the pack empties the frontier (a round queued
// past that dispatches no groups).

#define GPU_DEEP 3

static id<MTLEvent> gpu_ev;
static u64          gpu_ev_at;

static void gpu_pass(u64* H) {
  id<MTLCommandBuffer> cb[GPU_DEEP] = { nil };
  gpu_ev = gpu_ev ? gpu_ev : [gpu_dev newEvent];
  for (u32 i = 0, left = GPU_DEEP; left != 0; i += 1) {
    @autoreleasepool {
      id<MTLCommandBuffer> c = cb[i % GPU_DEEP];
      [c waitUntilCompleted];
      if ([c error]) {
        gpu_fail([c error]);
      }
      left -= left < GPU_DEEP || ((volatile u64*)H)[H_FRONT] == 0;
      cb[i % GPU_DEEP] = c = left == GPU_DEEP ? [gpu_que commandBuffer] : nil;
      if (c) {
        [c encodeWaitForEvent:gpu_ev value:gpu_ev_at];
        gpu_enc = [c computeCommandEncoder];
        [gpu_enc setComputePipelineState:gpu_pso];
        [gpu_enc setBuffer:gpu_buf offset:0 atIndex:0];
        [gpu_enc setThreadgroupMemoryLength:TG_HOLD * 8 atIndex:0];
        gpu_run();
        [gpu_enc endEncoding];
        [c encodeSignalEvent:gpu_ev value:++gpu_ev_at];
        [c commit];
      }
    }
  }
}

#elif BEND_CUDA

static u64 gpu_hash(void) {
  u64 key = 14695981039346656037ull ^ CUBE_LOG;
  for (const char* p = BEND_SRC; *p != 0; p += 1) {
    key = (key ^ (u8)*p) * 1099511628211ull;
  }
  return key;
}

#define GPU_CHECK(fn, ...) do { \
  if ((result = fn(__VA_ARGS__)) != CUDA_SUCCESS) { why = #fn; goto fail; } \
} while (0)

static const char* gpu_probe(void) {
  static char error[192];
  const char* why;
  CUresult result;
  int managed = 0;
  CUcontext ctx;
  setenv("CUDA_DEVICE_MAX_CONNECTIONS", "1", 0);
  GPU_CHECK(cuInit, 0);
  GPU_CHECK(cuDeviceGet, &gpu_dev, 0);
  GPU_CHECK(cuDeviceGetAttribute, &managed,
    CU_DEVICE_ATTRIBUTE_CONCURRENT_MANAGED_ACCESS, gpu_dev);
  if (managed == 0) {
    return "CUDA device lacks concurrent managed access (WSL2 lacks it)";
  }
  int l2 = 1 << 23;
  cuDeviceGetAttribute(&l2, CU_DEVICE_ATTRIBUTE_L2_CACHE_SIZE, gpu_dev);
  int units = l2 >> 16;
  CUBE_LOG  = 31 - CLZ(units < 16 ? 16 : units > 128 ? 128 : units);
  GPU_CHECK(cuDevicePrimaryCtxRetain, &ctx, gpu_dev);
  result = cuCtxSetCurrent(ctx);
  if (result != CUDA_SUCCESS) {
    cuDevicePrimaryCtxRelease(gpu_dev);
    why = "cuCtxSetCurrent";
    goto fail;
  }
  return NULL;
fail:;
  const char* name = NULL;
  if (cuGetErrorName(result, &name) != CUDA_SUCCESS || name == NULL) {
    name = "unknown CUDA error";
  }
  snprintf(error, sizeof error, "%s failed: %s", why, name);
  return error;
}

#undef GPU_CHECK

static u64* gpu_map(u64 bytes) {
  CUdeviceptr p = 0;
  if (cuMemAllocManaged(&p, bytes, CU_MEM_ATTACH_GLOBAL) != CUDA_SUCCESS) {
    err_fail("corpus reservation failed");
  }
#if CUDA_VERSION >= 13000
  cuMemAdvise(p, bytes, CU_MEM_ADVISE_SET_PREFERRED_LOCATION,
    (CUmemLocation){ CU_MEM_LOCATION_TYPE_DEVICE, gpu_dev });
#else
  cuMemAdvise(p, bytes, CU_MEM_ADVISE_SET_PREFERRED_LOCATION, gpu_dev);
#endif
  return (u64*)(uintptr_t)p;
}

static bool gpu_make(const char* path) {
  int cc[2] = {0, 0};
  cuDeviceGetAttribute(cc,
    CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, gpu_dev);
  cuDeviceGetAttribute(cc + 1,
    CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, gpu_dev);
  char arch[40];
  char bag[24];
  snprintf(arch, sizeof arch, "--gpu-architecture=sm_%d%d", cc[0], cc[1]);
  snprintf(bag, sizeof bag, "-DCUBE_LOG=%u", CUBE_LOG);
  const char* opts[] = { arch, bag, "--fmad=false", "-default-device" };
  nvrtcProgram prog;
  if (nvrtcCreateProgram(&prog, BEND_SRC, "bend.cu", 0, NULL, NULL)
    != NVRTC_SUCCESS) {
    err_fail("cannot compile the CUDA library");
  }
  if (nvrtcCompileProgram(prog, 4, opts) != NVRTC_SUCCESS) {
    size_t n = 0;
    nvrtcGetProgramLogSize(prog, &n);
    char* log = calloc(n + 1, 1);
    if (log != NULL && nvrtcGetProgramLog(prog, log) == NVRTC_SUCCESS) {
      fprintf(stderr, "%s\n", log);
    }
    err_fail("cannot compile the CUDA library");
  }
  size_t len = 0;
  nvrtcGetCUBINSize(prog, &len);
  char* bin = malloc(len);
  if (bin == NULL || nvrtcGetCUBIN(prog, bin) != NVRTC_SUCCESS) {
    err_fail("cannot load the CUDA library");
  }
  nvrtcDestroyProgram(&prog);
  u64   key = gpu_hash();
  FILE* out = fopen(path, "wb");
  bool  ok  = out != NULL && fwrite(&key, 8, 1, out) == 1
    && fwrite(bin, 1, len, out) == len && fclose(out) == 0;
  if (cuModuleLoadData(&gpu_lib, bin) != CUDA_SUCCESS) {
    err_fail("cannot load the CUDA library");
  }
  free(bin);
  return ok;
}

static u64 gpu_span(void) {
  size_t span = 0;
  cuDeviceTotalMem(&span, gpu_dev);
  return span;
}

static void gpu_load(u64 bytes) {
  const char* path = gpu_path();
  int         fd   = open(path, O_RDONLY);
  struct stat st   = { 0 };
  u64         key  = 0;
  char*       bin  = fd < 0 || fstat(fd, &st) != 0 || st.st_size <= 8 ? NULL
    : mmap(NULL, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
  if (bin != NULL && bin != MAP_FAILED) {
    memcpy(&key, bin, 8);
  }
  if (key != gpu_hash()
    || cuModuleLoadData(&gpu_lib, bin + 8) != CUDA_SUCCESS) {
    gpu_note(path);
    gpu_make(path);
  }
  if (cuModuleGetFunction(&gpu_pso, gpu_lib, "bend_dev") != CUDA_SUCCESS) {
    err_fail("cannot load the GPU program");
  }
}

static void gpu_kernel(u32 pass, u32 at) {
  void* args[] = { &CORPUS, &pass, &at };
  if (cuLaunchKernel(gpu_pso, TURN_ROWS(at), 1, 1, CUBE_T, 1, 1, 0, NULL,
    args, NULL) != CUDA_SUCCESS) {
    err_fail("device launch failed");
  }
}

// A bang launches 1, 2, 4 .. 64 rounds between syncs, until the pack
// empties the frontier. A pass launched past that returns at once.
static void gpu_pass(u64* H) {
  for (u32 n = 1; H[H_FRONT] != 0; n = n < 32 ? 2 * n : 64) {
    for (u32 i = 0; i < n; i += 1) {
      gpu_run();
    }
    if (cuCtxSynchronize() != CUDA_SUCCESS) {
      err_fail("device fault");
    }
  }
}

#else

#define gpu_probe() "this binary has no CUDA or Metal GPU support"
#define gpu_make(p) true
#define gpu_span()  0
#define gpu_load(b)
#define gpu_pass(H)

#endif

// Cube
// ====

// The host's column grows only to a LINE of tasks a thread, as every task a
// grow starts is live at once; pool_step splits the few rows instead. A turn
// visits only the rows below its bound, which hold every task: a drain deals
// task g to ring_flip(g), at row g at most, and a grow's cur tasks land in
// rows 0 to cur - 1. A slow grow deals task g to row g % CUBE_T.

static void ring_rewind(u64* H, u32 rows) {
  Term keep[RING_LEN];
  for (u32 r = 0; r < (rows < CUBE_G ? rows : CUBE_G) * CUBE_T; r += 1) {
    u32 g = *ring_get(H, r);
    u32 n = *ring_put(H, r) - g;
    if (g == 0) {
      continue;
    }
    for (u32 i = 0; i < n; i += 1) {
      keep[i] = *ring_slot(H, r, g + i) & ~RFC_BIT;
    }
    for (u32 i = n; i < g + n && i < RING_LEN; i += 1) {
      ((u32*)ring_slot(H, r, i))[1] = 0;
    }
    *ring_get(H, r) = *ring_put(H, r) = 0;
    for (u32 i = 0; i < n; i += 1) {
      ring_push(H, r, keep[i]);
    }
  }
}

static void cube_run(u64* H, bool gpu) {
  u32 f = a32_exch(a32_at(H, H_CURSOR), 0);
  if (gpu) {
    turn_set(H, f);
  }
  while (!root_done(H)) {
    if (f == 0) {
      err_fail("frontier drained without a result");
    }
    if (gpu) {
      gpu_pass(H);
      f = (u32)H[H_FRONT];
    } else {
      u32 rows = f;
      u32 want = (pool_size - 1) / (CUBE_T / LINE) + 1;
      if (f < want) {
        u32 cur = row_grow((Env){ H, ALC[0] }, io_stk, 0, CUBE_G, want, f);
        rows = cur > f ? cur : f;
      }
      for (u32 g = f; g != 0 && f < CUBE;
        g = a32_exch(a32_at(H, H_CURSOR), 0)) {
        rows = g > rows ? g : rows;
        pool_turn(true, rows);
      }
      pool_turn(false, rows);
      f = a32_exch(a32_at(H, H_CURSOR), 0);
      ring_rewind(H, f > rows ? f : rows);
    }
    u32 ec = a32_load(a32_at(H, H_ERROR_CODE));
    if (ec != 0) {
      err_post(H, ec);
    }
  }
  a32_store(a32_at(H, H_CURSOR), 0);
}

// Corpus
// ======

// The cores map 8 GiB at a high base and double it in place; the banks move
// up past the pages. The GPU maps its whole span once.

static u64 corpus_size;

static bool corpus_at(void* at, u64 size) {
  void* p = pool_try(at, size);
  if (p != MAP_FAILED && p != at) {
    munmap(p, size);
  }
  return p == at;
}

static void* corpus_map(u64 size) {
  for (u64 hint = 1ull << 45; hint > size; hint /= 2) {
    if (corpus_at((void*)hint, size)) {
      return (void*)hint;
    }
  }
  return pool_mmap(size);
}

static void corpus_lay(u64* H, u64 size) {
  u64 span = size / 8;
  u64 cap  = span > HEAP_OFF ? (span - HEAP_OFF) / (PAGE_LEN + 10) : 0;
  if (cap <= CUBE) {
    err_fail("the GPU span is under the rings, stacks and a page per lane");
  }
  cap = cap < ~0u ? cap : ~0u - 1;
  u64 at = HEAP_OFF + (cap << PAGE_BITS);
  for (u32 c = 0; c < NCLS_ALL; c += 1) {
    Bank* b = bank_at(H, c);
    memcpy(H + at, H + b->off, b->wr * sizeof(u64));
    b->off  = at;
    at     += 2 * (cap >> ((c < NCLS ? NCLS : c) - PAGE_BITS));
  }
  corpus_size = size;
  a32_store_rel(a32_at(H, H_CAP), (u32)cap);
}

static bool corpus_grow(u64* H, u64 need) {
  bool ok = true;
  LOCK(bank_lock);
  while (ok && need > a32_load(a32_at(H, H_CAP))) {
    u64 more = corpus_size;
    ok = !io_gpu && more < 1ull << 43 && corpus_at((char*)H + more, more);
    if (ok) {
      corpus_lay(H, more * 2);
    }
  }
  UNLOCK(bank_lock);
  return ok;
}

static u64* corpus_setup(bool gpu, long threads, u64 bytes) {
  io_gpu     = gpu;
  KEEP_WORDS = gpu ? CHUNK : CAP_WORDS;
  u64 size   = (!gpu ? 1ull << 33 : bytes != 0 ? bytes : gpu_span())
    & ~16383ull;
  CORPUS     = gpu ? gpu_map(size) : corpus_map(size);
  u64* H     = CORPUS;
#if BEND_CUDA
  if (gpu) {
    cuMemsetD8((CUdeviceptr)(uintptr_t)H, 0, STAK_OFF * 8);
    cuCtxSynchronize();
  }
#endif
  corpus_lay(H, size);
  memcpy(H + STAT_OFF, STAT_IMG, STAT_LEN * sizeof(u64));
  a32_store(a32_at(H, H_BUMP), 1);
  if (gpu) {
    gpu_load(size);
  }
  pool_size = threads < 1 ? 1 : threads < CUBE_T ? threads : CUBE_T;
  return H;
}

OUTLINE Term corpus_eval(u64* H, Term t) {
  Env  e = { H, ALC[0] };
  Term rv[WL_RESW];
  while ((t = work_loop(e, io_stk, t, !BANGS && pool_size == 1)) != 0) {
    u64 tl = task_tail(t);
    if ((u32)H[tl + 1] != 0) {
      task_deal(H, t, 0, 0, NULL);
      pool_open();
      cube_run(H, false);
      break;
    }
    if (io_gpu && fid_bangs((u32)term_aux(t))) {
      Term cont = H[tl];
      u32  idx  = (u32)(H[tl + 1] >> 32) & 0xFFFF;
      H[tl]     = TERM_HOLE;
      a32_store(a32_at(H, H_CURSOR), 1);
      ring_push(H, 0, t);
      cube_run(H, true);
      t = task_deliver(H, cont, idx, rv, root_take(H, rv));
      if (t == 0) {
        break;
      }
    }
  }
  if (!root_done(H)) {
    err_fail("a delivery lost");
  }
  root_take(H, rv);
  return rv[0];
}

// Io
// ==

// Base's opaque, linear handles pack host fds or pointers into aux and loc.
// A request's cont applied to its item is the next request. A parked
// request keeps its fd, deadline and events in word, time and evts; once
// due, pack resumes it or parks it again (IO_PARK). Text is UTF-8, decoded
// as WHATWG does. io_sys_addr refuses a leading zero (octal to some libcs).
// macOS poll misses FIFO EOF, so io_wait selects, sized to the highest fd.

#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <sys/socket.h>

#define IO_PARK TERM_HOLE

#define io_hand(v)   term_make(TAG_PAK, (u64)(v) >> 40, (u64)(v) & LOC_MASK)
#define io_hand_v(t) ((term_aux(t) << 40) | term_loc(t))

typedef struct IoWork IoWork;
typedef void (*IoCall)(IoWork* w);
typedef Term (*IoPack)(Env e, IoWork* w);

struct IoWork {
  intptr_t hand;
  intptr_t made;
  u32      word;
  u64      size;
  char*    data;
  char*    text;
  u32      code;
  IoCall   call;
  IoPack   pack;
  Term     cont;
  Term     item;
  u64      time;
  short    evts;
  IoWork*  next;
  IoWork*  prev;
};

typedef Term (*Effect)(Env e, Term* f, IoWork* w);

Effect io_eff_rows[sizeof CID_T / sizeof *CID_T];
static u32    io_live;

OUTLINE void* io_mem(void* mem) {
  if (mem == NULL) {
    err_fail("host allocation failed");
  }
  return mem;
}

static int io_sys_addr(const char* host, u32 port, struct sockaddr_in* at) {
  *at = (struct sockaddr_in){ .sin_family = AF_INET,
    .sin_port = htons((uint16_t)port) };
  for (const char* p = host; *p != 0; p += 1) {
    if ((p == host || p[-1] == '.') && *p == '0'
      && p[1] >= '0' && p[1] <= '9') {
      return -1;
    }
  }
  return port > 65535 || inet_pton(AF_INET, host, &at->sin_addr) != 1
    ? -1 : 0;
}

static int    io_argc;
static char** io_argv;

static void io_eff(u32 cid, Effect run) {
  if (io_eff_rows[cid] != NULL) {
    err_fail("two effects register one request");
  }
  io_eff_rows[cid] = run;
}

static u64 io_sys_end(IoWork* w, ssize_t n) {
  w->code = n < 0 ? (u32)errno : 0;
  return n < 0 ? 0 : (u64)n;
}

static IoWork* io_runs;
static IoWork* io_park;
static IoWork* io_jobs;

static void io_push(IoWork** q, IoWork* a) {
  IoWork* l = *q != NULL ? *q : a;
  a->next = l->next;
  l->next = a;
  *q      = a;
}

static IoWork* io_pop(IoWork** q) {
  IoWork* a  = (*q)->next;
  (*q)->next = a->next;
  *q         = a != *q ? *q : NULL;
  return a;
}

static void io_spawn(Term m) {
  IoWork* a = io_mem(calloc(1, sizeof(IoWork)));
  a->cont  = m;
  a->item  = term_clo(FID_IO_emit, 0);
  io_push(&io_runs, a);
  io_live += 1;
}

// io_park stays in deadline order (time 0, none, sorts last; ties keep
// their park order).
static void io_park_add(IoWork* w) {
  IoWork* p = io_park;
  if (p == NULL || p->time - 1 <= w->time - 1) {
    io_push(&io_park, w);
  } else {
    while (p->next->time - 1 <= w->time - 1) {
      p = p->next;
    }
    io_push(&p, w);
  }
  w->prev       = w->next == w ? w : w->next->prev;
  w->next->prev = w;
}

static void io_park_cut(IoWork* w) {
  w->prev->next = w->next;
  w->next->prev = w->prev;
  io_park = w->next == w ? NULL : io_park == w ? w->prev : io_park;
}

#define io_parked(a) for (IoWork* a = io_park; a != NULL; \
  a = a->next != io_park ? a->next : NULL)

static Term io_wait_on(IoWork* w, int fd, short evts, u64 time, IoPack more) {
  w->word = (u32)fd;
  w->pack = more;
  w->time = time;
  w->evts = evts;
  io_park_add(w);
  return IO_PARK;
}

static void io_lost(void) {
  if (errno == EPIPE) {
    signal(SIGPIPE, SIG_DFL);
    raise(SIGPIPE);
  }
  err_fail("a short write on a standard stream");
}

OUTLINE void io_out(FILE* h, const char* data, u64 len) {
  if (fwrite(data, 1, len, h) != len) {
    io_lost();
  }
}

OUTLINE void io_sync(void) {
  if (fflush(stdout) != 0) {
    io_lost();
  }
}

static u64 io_utf8(char* buf, u64 c) {
  c = c > 0x10FFFF || (c >= 0xD800 && c <= 0xDFFF) ? 0xFFFD : c;
  u64 k = c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
  for (u64 i = k; i > 1; i -= 1) {
    buf[i - 1] = (char)(0x80 | (c & 0x3F));
    c >>= 6;
  }
  buf[0] = (char)(k == 1 ? c : (0xF00 >> k) | c);
  return k;
}

// io_cbuf writes a String (cons SCon) as UTF-8, or a List (cons Con) as
// its bytes, with no UTF-8: NULL if a value is past 255.
OUTLINE char* io_cbuf(Env e, Term s, u64* len, u64 cons) {
  u64   cap = 64, n = 0, bad = 0;
  char* buf = io_mem(malloc(cap));
  while (term_aux(s) == cons) {
    Term fb[2];
    spare_free(e, cls_fit(2), ctr_take(e, s, 2, fb));
    if (n + 5 > cap) {
      cap *= 2;
      buf = io_mem(realloc(buf, cap));
    }
    if (cons == CID_SCon) {
      n += io_utf8(buf + n, fb[0]);
    } else {
      bad |= fb[0] > 255;
      buf[n++] = (char)fb[0];
    }
    s = fb[1];
  }
  buf[n] = 0;
  *len = n;
  if (bad) {
    free(buf);
    return NULL;
  }
  return buf;
}

#define io_cstr(e, s, len) io_cbuf(e, s, len, CID_SCon)

OUTLINE void io_errs(Env e, Term s) {
  u64   n;
  char* text = io_cstr(e, s, &n);
  io_sync();
  text[n] = '\n';
  io_out(stderr, text, n + 1);
  free(text);
}

#define io_nul(s, n) (strlen(s) != (n))

#define io_seal(e, t, cid) (cid_hot(cid) ? rfc_seal(e, t) : (t))

static Term io_node(Env e, u64 cid, Term a, Term b) {
  u64 l = heap_alloc(e, 1);
  e.mem[l]     = io_seal(e, a, cid);
  e.mem[l + 1] = io_seal(e, b, cid);
  return term_ctr(cid, l);
}

static Term io_str(Env e, const char* p, u64 n) {
  Term  s;
  Term* hole = &s;
  u64  c = 0, need = 0, lo = 0x80, hi = 0xBF;
  for (u64 i = 0; i < n || need > 0; i += 1) {
    u64 b = i < n ? (uint8_t)p[i] : 0x100;
    if (need > 0 && (b < lo || b > hi)) {
      need = 0;
      c    = 0xFFFD;
      i   -= 1;
    } else if (need > 0) {
      lo = 0x80;
      hi = 0xBF;
      c  = (c << 6) | (b & 0x3F);
      if (--need > 0) {
        continue;
      }
    } else if (b < 0x80) {
      c = b;
    } else if (b < 0xC2 || b > 0xF4) {
      c = 0xFFFD;
    } else {
      need = b < 0xE0 ? 1 : b < 0xF0 ? 2 : 3;
      lo   = b == 0xE0 ? 0xA0 : b == 0xF0 ? 0x90 : 0x80;
      hi   = b == 0xED ? 0x9F : b == 0xF4 ? 0x8F : 0xBF;
      c    = b & (0x3F >> need);
      continue;
    }
    u64  l = heap_alloc(e, 1);
    Term t = term_ctr(CID_SCon, l);
    e.mem[l] = c;
    *hole = hole == &s ? t : io_seal(e, t, CID_SCon);
    hole = &e.mem[l + 1];
  }
  *hole = term_pak(CID_SNil, 0);
  return s;
}

#ifdef CID_Con

static Term io_list(Env e, const char* p, u64 n) {
  Term xs = term_pak(CID_Nil, 0);
  for (u64 i = n; i > 0; i -= 1) {
    xs = io_node(e, CID_Con, (uint8_t)p[i - 1], xs);
  }
  return xs;
}

#endif

#define io_tup(e, a, b) io_node(e, CID_Tuple, a, b)
#define io_done(e, v)   io_box(e, CID_Done, v)
#define io_res(e, w, v) ((w)->code ? io_fail(e, (w)->code, NULL) \
  : io_done(e, v))
#define io_until(ms)    (io_tick() + (u64)(ms) * 1000000ull)
#define io_again(w) ((w)->code == EAGAIN \
  && ((w)->time == 0 || io_tick() < (w)->time))
#define io_poll_end(e, w, rest, r) ((w)->code == EAGAIN \
  ? io_box(e, CID_Wait, rest) : (w)->time ? io_box(e, CID_Ready, r) : (r))

static Term io_box(Env e, u64 cid, Term v) {
  u64 l = heap_alloc(e, 0);
  e.mem[l] = io_seal(e, v, cid);
  return term_ctr(cid, l);
}

static Term io_err(Env e, u32 code, const char* text) {
  const char* s = text != NULL ? text : strerror((int)code);
  return io_tup(e, code, io_str(e, s, strlen(s)));
}

#define io_fail(e, code, text) io_box(e, CID_Fail, io_err(e, code, text))

static pthread_mutex_t io_gate = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t  io_bell = PTHREAD_COND_INITIALIZER;
static u32             io_busy;
static u32             io_size;
static int             io_wake_fd[2];

static void io_take(Env e) {
  IoWork* acts[64];
  ssize_t n;
  while ((n = read(io_wake_fd[0], acts, sizeof acts)) > 0) {
    for (u32 i = 0; i < (u32)n / sizeof(IoWork*); i += 1) {
      IoWork* a = acts[i];
      a->item   = a->pack(e, a);
      io_push(&io_runs, a);
      io_busy -= 1;
    }
  }
}

static void* io_help(void* arg) {
  for (;;) {
    pthread_mutex_lock(&io_gate);
    while (io_jobs == NULL) {
      pthread_cond_wait(&io_bell, &io_gate);
    }
    IoWork* a = io_pop(&io_jobs);
    pthread_mutex_unlock(&io_gate);
    a->call(a);
    while (write(io_wake_fd[1], &a, sizeof a) != sizeof a) {
    }
  }
}

static Term io_work(IoWork* w, IoCall call, IoPack pack) {
  w->call  = call;
  w->pack  = pack;
  io_busy += 1;
  if (io_busy > io_size && io_size < IO_HELP) {
    pthread_t tid;
    if (pthread_create(&tid, NULL, io_help, NULL)) {
      err_fail("pthread_create");
    }
    pthread_detach(tid);
    io_size += 1;
  }
  pthread_mutex_lock(&io_gate);
  io_push(&io_jobs, w);
  pthread_cond_signal(&io_bell);
  pthread_mutex_unlock(&io_gate);
  return IO_PARK;
}

static bool io_bit(u8* set, int fd, bool put) {
  u8* at = set + fd / 8;
  *at |= put << fd % 8;
  return *at >> fd % 8 & 1;
}

static void io_wait(Env e, bool block) {
  int top  = io_wake_fd[0];
  u64 soon = io_park != NULL ? io_park->next->time : 0;
  io_parked(a) {
    if (a->evts != 0 && (int)a->word > top) {
      top = (int)a->word;
    }
  }
  u64 len = (u64)top / 64 * 8 + 8;
  u8* set = io_mem(calloc(2, len));
  io_bit(set, io_wake_fd[0], true);
  io_parked(a) {
    if (a->evts != 0) {
      io_bit(set + (a->evts == POLLOUT) * len, (int)a->word, true);
    }
  }
  u64 tick = io_tick();
  u64 ms = soon > tick && block ? (soon - tick) / 1000000 + 1 : 0;
  struct timeval tv = { ms / 1000, ms % 1000 * 1000 };
  io_sync();
  if (select(top + 1, (fd_set*)set, (fd_set*)(set + len), NULL,
    soon == 0 && block ? NULL : &tv) < 0) {
    if (errno != EINTR) {
      err_fail("the poller failed");
    }
    memset(set, 0, 2 * len);
  }
  if (io_bit(set, io_wake_fd[0], false)) {
    io_take(e);
  }
  u64     now  = io_tick();
  IoWork* todo = io_park;
  io_park = NULL;
  while (todo != NULL) {
    IoWork* a   = io_pop(&todo);
    bool    due = (a->evts != 0
        && io_bit(set + (a->evts == POLLOUT) * len, (int)a->word, false))
      || (a->time != 0 && a->time <= now);
    if (!due) {
      io_park_add(a);
      continue;
    }
    Term x = a->pack(e, a);
    if (x != IO_PARK) {
      a->item = x;
      io_push(&io_runs, a);
    }
  }
  free(set);
}

static int f32_text(char* buf, f32 v) {
  int n = 0;
  int p = 0;
  if (v != v) {
    return sprintf(buf, "nan");
  }
  for (; p < 9; p += 1) {
    n = snprintf(buf, 40, "%.*e", p, (double)v);
    if (strtof(buf, NULL) == v) {
      break;
    }
  }
  char* ep = strchr(buf, 'e');
  if (ep == NULL) {
    return n;
  }
  int ex = atoi(ep + 1);
  if (ex >= 21 || ex <= -7) {
    return (int)(ep - buf) + sprintf(ep, "e%+d", ex);
  }
  // The scientific form has the rounded digits d, d[i] at the place ex - i:
  // write each place from the highest down, with a point before place -1.
  int  s = *buf == '-';
  char d[9];
  d[0] = buf[s];
  memcpy(d + 1, buf + s + 2, p);
  n = s;
  for (int q = ex > 0 ? ex : 0; q >= 0 || q >= ex - p; q -= 1) {
    if (q == -1) {
      buf[n++] = '.';
    }
    buf[n++] = q <= ex && q >= ex - p ? d[ex - q] : '0';
  }
  buf[n] = 0;
  return n;
}

static Term f32_show(Env e, Term x) {
  char buf[40];
  return io_str(e, buf, f32_text(buf, f32_unbox(x)));
}

static Term f32_read(Env e, Term s) {
  u64 n;
  char* text = io_cstr(e, s, &n);
  char* end;
  f32 v = strtof(text, &end);
  Term out = n > 0 && (u64)(end - text) == n && strpbrk(text, "xX(") == NULL
    ? io_box(e, CID_Some, f32_rewrap(v)) : term_pak(CID_None, 0);
  free(text);
  return out;
}


// Show
// ====

// show_val prints a pure main's value as term_show does: d is a SHOW_DESC
// node (see show_main), w its words, chain the bracket of the list or tuple
// the value continues, or 0.

#if MAIN_PURE

static void show_chr(u64 c, char q) {
  char b[4];
  int  k = c == 10 ? 'n' : c == 9 ? 't' : c == 13 ? 'r' : c == 0 ? '0'
    : c == 92 || c == (u64)q ? (int)c : 0;
  if (k != 0) {
    printf("\\%c", k);
  } else if (c < 32 || c == 127 || (c >= 0xD800 && c <= 0xDFFF)
    || c > 0x10FFFF) {
    printf("\\u{%llx}", (unsigned long long)c);
  } else {
    fwrite(b, 1, io_utf8(b, c), stdout);
  }
}

static void show_f32(Term x) {
  char buf[40];
  f32_text(buf, f32_unbox(x));
  int  m = (int)strcspn(buf, "e");
  if (strpbrk(buf, ".ni") == NULL) {
    printf("%.*s.0%s", m, buf, buf + m);
  } else {
    fputs(buf, stdout);
  }
}

static void show_val(Env e, u32 d, const Term* w, char chain) {
  const u32* D = SHOW_DESC;
  Term one;
  char zs[4];
  u32  zn = 0;
  for (bool tail = true; tail;) switch (tail = false, D[d]) {
    case 0:
      printf("%u", (u32)w[0]);
      break;
    case 1:
      show_f32(w[0]);
      break;
    case 2:
      printf("%llun", (unsigned long long)w[0]);
      break;
    case 3:
      putchar('\'');
      show_chr(D[d + 1] != 0 ? term_loc(w[0]) : w[0], '\'');
      putchar('\'');
      break;
    case 4:
      putchar('"');
      for (Term s = w[0]; term_aux(s) == CID_SCon;) {
        u64 l = term_peek(e.mem, s);
        show_chr(e.mem[l], '"');
        s = e.mem[l + 1];
      }
      putchar('"');
      break;
    case 5:
      fputs("{==}", stdout);
      break;
    case 6:
      putchar('[');
      for (u32 i = 0, g = D[d + 2]; i < 1u << (blk_cls(w[0]) - g); i += 1) {
        Term v[1u << g];
        for (u32 j = 0; j < 1u << g; j += 1) {
          v[j] = blk_read(e.mem, term_tag(w[0]) == TAG_ARR,
            term_peek(e.mem, w[0]), (i << g) + j);
        }
        fputs(i > 0 ? ", " : "", stdout);
        show_val(e, D[d + 1], v, 0);
      }
      putchar(']');
      break;
    default: {
      Term t   = w[0];
      bool box = D[d + 1] != 0;
      u32  key = box ? (u32)term_aux(t) : D[d + 2] > 1 ? (u32)t : 0;
      u32  a   = d + 3;
      for (u32 i = 0; box ? D[a + 1] != key : i != key; i += 1) {
        a += 4 + 2 * D[a + 2];
      }
      if (box) {
        one = term_loc(t);
        w   = term_tag(t) == TAG_PAK ? &one : e.mem + term_peek(e.mem, t);
      }
      char o = "{[("[D[a + 3]];
      if (o == '{') {
        fputs(SHOW_NAMES[D[a]], stdout);
      }
      if (chain != o) {
        putchar(o);
        zs[zn++] = "}])"[D[a + 3]];
      }
      for (u32 j = 0; j < D[a + 2]; j += 1) {
        if (o == '[' ? j == 0 && chain == o : j > 0) {
          fputs(", ", stdout);
        }
        if (j == 1 && o != '{') {
          tail  = true;
          chain = o;
          d     = D[a + 5 + 2 * j];
          w    += D[a + 4 + 2 * j];
        } else {
          show_val(e, D[a + 5 + 2 * j], w + D[a + 4 + 2 * j], 0);
        }
      }
    }
  }
  while (zn > 0) {
    putchar(zs[--zn]);
  }
}

#endif

// Run
// ===

static void io_step(Env e, IoWork* a) {
  for (u32 step = 0; step < 64; step += 1) {
    u64  ap  = task_node(e, FID_Clo_apply, TERM_HOLE, 0, 0);
    e.mem[ap]     = a->cont;
    e.mem[ap + 1] = a->item;
    Term req = corpus_eval(e.mem, term_tsk(FID_Clo_apply, ap));
    u32  c   = (u32)term_aux(req);
    if (c == CID_Emit) {
      term_drop(e, req);
      free(a);
      io_live -= 1;
      return;
    }
    Term fs[256];
    u32  n = cid_arity(c);
    if (term_tag(req) == TAG_PAK) fs[0] = term_loc(req);
    else spare_free(e, cls_fit(n), ctr_take(e, req, n, fs));
    if (c == CID_Halt || c == CID_Exit) {
      if (c == CID_Halt) io_errs(e, fs[1]);
      if ((u32)fs[0] > 255) err_fail("exit code must be in 0..255");
      io_sync();
      exit((int)(u32)fs[0]);
    }
    if (io_eff_rows[c] == NULL) {
      err_fail("an alien request");
    }
    a->cont = fs[n - 1];
    Term x  = io_eff_rows[c](e, fs, a);
    if (x == IO_PARK) {
      return;
    }
    a->item = x;
  }
  io_push(&io_runs, a);
}

OUTLINE void io_loop(u64* H) {
  Env e = { H, ALC[0] };
  io_stk = pool_stack();
  signal(SIGPIPE, SIG_IGN);
  if (pipe(io_wake_fd) | fcntl(io_wake_fd[0], F_SETFL, O_NONBLOCK)) {
    err_fail("the event loop failed to open");
  }
  Term m = corpus_eval(H, term_tsk(MAIN_FID, task_node(e, MAIN_FID,
    TERM_HOLE, 0, 0)));
#if MAIN_PURE
  show_val(e, 0, H + H_ROOT_WORD, 0);
  putchar('\n');
  return;
#endif
  io_spawn(m);
  u64 look = 0;
  for (u32 n = 0;; n += 1) {
    if (io_runs == NULL) {
      if (io_live == 0) {
        return;
      }
      if (io_park == NULL && io_busy == 0) {
        io_sync();
        err_fail("deadlock: every computation waits on a channel");
      }
      io_wait(e, true);
      continue;
    }
    // A busy loop still checks due timers, and fds periodically.
    if ((n & 63) == 0) {
      if (io_busy != 0) {
        io_take(e);
      }
      if (io_park != NULL) {
        u64 now = io_tick();
        if (now >= look || io_park->next->time - 1 < now) {
          look = now + 10000000;
          io_wait(e, false);
        }
      }
    }
    io_step(e, io_pop(&io_runs));
  }
}

// Requests
// ========

// IO
// ==

// str makes an argument's value from its bytes: io_str's String, or
// io_list's bytes for IO.args_bytes.
static Term io_args_with(Env e, Term (*str)(Env e, const char* p, u64 n)) {
  Term xs = term_pak(CID_Nil, 0);
  for (int i = io_argc; i > 0; i -= 1) {
    const char* a = io_argv[i - 1];
    xs = io_node(e, CID_Con, str(e, a, strlen(a)), xs);
  }
  return xs;
}

#ifdef CID_IO_args

Term io_args_run(Env e, Term* f, IoWork* w) {
  return io_args_with(e, io_str);
}

static void __attribute__((constructor)) io_args_use(void) {
  io_eff(CID_IO_args, io_args_run);
}

#endif

#ifdef CID_IO_args_bytes

Term io_args_bytes_run(Env e, Term* f, IoWork* w) {
  return io_args_with(e, io_list);
}

static void __attribute__((constructor)) io_args_bytes_use(void) {
  io_eff(CID_IO_args_bytes, io_args_bytes_run);
}

#endif
// IO
// ==

Term io_print_run(Env e, Term* f, IoWork* w) {
  uint64_t n = 0;
  char* text = io_cstr(e, f[0], &n);
  text[n] = '\n';
  io_out(stdout, text, n + 1);
  free(text);
  return term_pak(CID_Unit, 0);
}

static void __attribute__((constructor)) io_print_use(void) {
  io_eff(CID_IO_print, io_print_run);
}
// IO
// ==

Term io_now_run(Env e, Term* f, IoWork* w) {
  return (Term)(io_tick() / 1000000);
}

static void __attribute__((constructor)) io_now_use(void) {
  io_eff(CID_IO_now, io_now_run);
}
// IO
// ==

Term io_print_err_run(Env e, Term* f, IoWork* w) {
  io_errs(e, f[0]);
  return term_pak(CID_Unit, 0);
}

static void __attribute__((constructor)) io_print_err_use(void) {
  io_eff(CID_IO_print_err, io_print_err_run);
}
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

#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

// The constructor ids Bend gives Spec's and Telomare's types, named after
// the file paths as impl/Main.bend and impl/Bench.bend import them.
#if !defined(CID____Spec_Pair) || !defined(CID_Telomare_Get)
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
"uint get(__global const uint *P, uint p, uint d, __global uint *L, __global uint *R) {\n"
"  uint n = P[p];\n"
"  for (uint i = 0; i < n && d; i++) {\n"
"    uint w = P[p + 1 + (i >> 5)];\n"
"    d = ((w >> (i & 31)) & 1) ? R[d] : L[d];\n"
"  }\n"
"  return d;\n"
"}\n"
"__kernel void run(__global const uint *C, __global const uint *P,\n"
"    __global uint *L, __global uint *R, __global uint *ST, __global uint *S,\n"
"    uint N, uint nin, uint K, uint SL, uint fuel, uint jobs) {\n"
"  uint x = get_global_id(0);\n"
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
static cl_kernel tg_krun, tg_kpack, tg_kemit;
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
  if (tg_verbose) {
    char name[256] = {0};
    cl.GetDeviceInfo(dev, CL_DEVICE_NAME, sizeof name - 1, name, NULL);
    fprintf(stderr, "gpu: %s\n", name);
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

// Data, read: each pair a cell (shared pairs once), 0 the atom
static uint32_t tg_data(Env e, Term t, V32* L, V32* R, Memo* seen, V64* stk) {
  // post-order on an explicit stack: a term is pushed, then its halves
  stk->n = 0;
  v64_push(stk, t);
  uint32_t last = 0;
  while (stk->n) {
    Term u = stk->a[stk->n - 1];
    if (term_tag(u) != TAG_CTR || term_aux(u) != CID____Spec_Pair) { stk->n--; last = 0; continue; }
    uint64_t key = term_peek(e.mem, u);
    int fresh;
    uint32_t* slot = memo_at(seen, key, &fresh);
    if (!fresh && *slot != 0xFFFFFFFFu) { stk->n--; last = *slot; continue; }
    if (fresh) {  // first visit: push the halves
      *slot = 0xFFFFFFFFu;
      v64_push(stk, FIELD(e, u, 1));
      v64_push(stk, FIELD(e, u, 0));
      continue;
    }
    // both halves done (they were visited first, so they are in the memo)
    uint32_t a = 0, b = 0;
    Term ta = FIELD(e, u, 0), tb = FIELD(e, u, 1);
    if (term_tag(ta) == TAG_CTR && term_aux(ta) == CID____Spec_Pair) { int f; a = *memo_at(seen, term_peek(e.mem, ta), &f); }
    if (term_tag(tb) == TAG_CTR && term_aux(tb) == CID____Spec_Pair) { int f; b = *memo_at(seen, term_peek(e.mem, tb), &f); }
    uint32_t id = (uint32_t)L->n;
    v32_push(L, a); v32_push(R, b);
    slot = memo_at(seen, key, &fresh);
    *slot = id;
    stk->n--;
    last = id;
  }
  return last;
}

// Paths, read: the steps, 32 to a word
static uint32_t tg_path(Env e, Term p, V32* P) {
  uint32_t at = (uint32_t)P->n, n = 0;
  v32_push(P, 0);
  for (Term q = p; term_tag(q) == TAG_CTR; q = FIELD(e, q, 0)) {
    if ((n & 31) == 0) v32_push(P, 0);
    if (term_aux(q) == CID_Telomare_PR) P->a[at + 1 + (n >> 5)] |= 1u << (n & 31);
    n++;
  }
  P->a[at] = n;
  return at;
}

enum { OP_ZAP, OP_GET, OP_ON, OP_SEQ, OP_DUP, OP_PAR, OP_SWP, OP_KR, OP_KL, OP_SEL,
  OP_TST, OP_ALT, OP_OPT, OP_OPN, OP_REP, OP_TWW, OP_TWU, OP_TWGW, OP_TWGU };

// which op a T.Code constructor is, and which of its fields are paths
static int tg_op(u64 cid, int* path_x) {
  *path_x = 0;
  if (cid == CID_Telomare_Zap) return OP_ZAP;
  if (cid == CID_Telomare_Get) { *path_x = 1; return OP_GET; }
#define OP2(C, O, PX) if (cid == CID_Telomare_##C) { *path_x = PX; return O; }
#ifdef CID_Telomare_On
  OP2(On, OP_ON, 1)
#endif
#ifdef CID_Telomare_Seq
  OP2(Seq, OP_SEQ, 0)
#endif
#ifdef CID_Telomare_Dup
  OP2(Dup, OP_DUP, 0)
#endif
#ifdef CID_Telomare_Par
  OP2(Par, OP_PAR, 0)
#endif
#ifdef CID_Telomare_Swp
  OP2(Swp, OP_SWP, 0)
#endif
#ifdef CID_Telomare_KR
  OP2(KR, OP_KR, 0)
#endif
#ifdef CID_Telomare_KL
  OP2(KL, OP_KL, 0)
#endif
#ifdef CID_Telomare_Sel
  OP2(Sel, OP_SEL, 1)
#endif
#ifdef CID_Telomare_Tst
  OP2(Tst, OP_TST, 0)
#endif
#ifdef CID_Telomare_Alt
  OP2(Alt, OP_ALT, 0)
#endif
#ifdef CID_Telomare_Opt
  OP2(Opt, OP_OPT, 0)
#endif
#ifdef CID_Telomare_Opn
  OP2(Opn, OP_OPN, 0)
#endif
#ifdef CID_Telomare_Rep
  OP2(Rep, OP_REP, 0)
#endif
#ifdef CID_Telomare_TwW
  OP2(TwW, OP_TWW, 1)
#endif
#ifdef CID_Telomare_TwU
  OP2(TwU, OP_TWU, 1)
#endif
#ifdef CID_Telomare_TwGW
  OP2(TwGW, OP_TWGW, 0)
#endif
#ifdef CID_Telomare_TwGU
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

// Code, read: 3 words a node; a node met twice (shared) is written once.
// Returns the root's index, or -1 for a term that is not a T.Code.
static int64_t tg_code(Env e, Term t, V32* C, V32* P, Memo* seen, V64* stk) {
  stk->n = 0;
  v64_push(stk, t);
  int64_t last = -1;
  while (stk->n) {
    Term u = stk->a[stk->n - 1];
    int px, op = tg_op(term_aux(u), &px);
    if (op < 0) return -1;
    if (op == OP_ZAP || term_tag(u) != TAG_CTR) {  // an immediate
      stk->n--;
      last = (int64_t)(C->n / 3);
      v32_push(C, OP_ZAP); v32_push(C, 0); v32_push(C, 0);
      continue;
    }
    uint64_t key = term_peek(e.mem, u);
    int fresh;
    uint32_t* slot = memo_at(seen, key, &fresh);
    if (!fresh && *slot != 0xFFFFFFFFu) { stk->n--; last = *slot; continue; }
    int nf = tg_nfields(op);
    if (fresh) {
      *slot = 0xFFFFFFFFu;
      for (int i = nf - 1; i >= 0; i--) {
        if (i == 0 && px) continue;  // a path: read below
        v64_push(stk, FIELD(e, u, i));
      }
      continue;
    }
    uint32_t w[2] = {0, 0};
    for (int i = 0; i < nf; i++) {
      Term f = FIELD(e, u, i);
      if (i == 0 && px) { w[i] = tg_path(e, f, P); continue; }
      int f2, pxf, opf = tg_op(term_aux(f), &pxf);
      if (opf == OP_ZAP || term_tag(f) != TAG_CTR) {
        w[i] = (uint32_t)(C->n / 3);
        v32_push(C, OP_ZAP); v32_push(C, 0); v32_push(C, 0);
      } else {
        w[i] = *memo_at(seen, term_peek(e.mem, f), &f2);
      }
    }
    // a one-field node keeps its field in the second word (x is unused)
    if (nf == 1 && !px) { w[1] = w[0]; w[0] = w[1]; }
    uint32_t id = (uint32_t)(C->n / 3);
    v32_push(C, (uint32_t)op);
    if (nf == 1 && px) { v32_push(C, w[0]); v32_push(C, 0); }
    else if (nf == 1) { v32_push(C, w[0]); v32_push(C, w[0]); }
    else { v32_push(C, w[0]); v32_push(C, w[1]); }
    slot = memo_at(seen, key, &fresh);
    *slot = id;
    stk->n--;
    last = id;
  }
  return last;
}

// The answers, built: out cells (from `emit`) above nin, inputs below.
// Shared cells are counted first, so that each is one Bend node with the
// right count.
typedef struct { Env e; uint32_t *L, *R; uint32_t nin; uint32_t *OL, *OR; } Src;
static inline uint32_t src_l(Src* s, uint32_t i) { return i <= s->nin ? s->L[i] : s->OL[i - s->nin - 1]; }
static inline uint32_t src_r(Src* s, uint32_t i) { return i <= s->nin ? s->R[i] : s->OR[i - s->nin - 1]; }

static Term tg_build(Src* s, uint32_t root, uint32_t* refs, Term* made, V64* stk) {
  Env e = s->e;
  if (root == 0) return term_pak(CID____Spec_Atom, 0);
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
    Term tl = l ? made[l] : term_pak(CID____Spec_Atom, 0);
    Term tr = r ? made[r] : term_pak(CID____Spec_Atom, 0);
    Term t = io_node(e, CID____Spec_Pair, tl, tr);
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

static double tg_ms(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

#define GPU_CK(x) do { if ((x) != 0) { if (tg_verbose) fprintf(stderr, "gpu: %s failed\n", #x); goto fail; } } while (0)

Term gpu_run_run(Env e, Term* f, IoWork* w) {
  Term jobs = f[0];
  Term nil = term_pak(CID_Nil, 0);
  if (!tg_init()) { term_drop(e, jobs); return nil; }
  double t0 = tg_ms();
  V32 C = {0}, P = {0}, L = {0}, R = {0}, J = {0};
  V64 stk = {0};
  Memo cm, dm;
  memo_init(&cm, 1024);
  memo_init(&dm, 1024);
  v32_push(&L, 0); v32_push(&R, 0);  // cell 0: the atom
  // the jobs: Job{code, datum, cond}, a List of them
  size_t nj = 0;
  for (Term js = jobs; term_tag(js) == TAG_CTR && term_aux(js) == CID_Con; js = FIELD(e, js, 1)) {
    Term job = FIELD(e, js, 0);
    int64_t root = tg_code(e, FIELD(e, job, 0), &C, &P, &cm, &stk);
    if (root < 0) { memo_free(&cm); memo_free(&dm); goto bail; }
    uint32_t d = tg_data(e, FIELD(e, job, 1), &L, &R, &dm, &stk);
    Term k = FIELD(e, job, 2);
    v32_push(&J, (uint32_t)root); v32_push(&J, d);
    v32_push(&J, term_aux(k) == CID_True ? 1 : 0);
    nj++;
  }
  memo_free(&cm);
  memo_free(&dm);
  if (P.n == 0) v32_push(&P, 0);
  {
    uint32_t nin = (uint32_t)(L.n - 1);
    uint32_t N = 64; while (N < nj) N <<= 1;
    // room: K cells a half for each lane, as much as fits in a quarter of
    // a gigabyte of cells (two halves), between 1024 and 1<<16
    size_t cap = ((size_t)256 << 20) / 8 / 2;
    uint32_t K = (uint32_t)(cap / N);
    if (K > (1u << 16)) K = 1u << 16;
    if (K < 1024) goto bail;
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
    uint32_t fuel = 1u << 16, ujobs = (uint32_t)nj;
    cl_kernel k = tg_krun;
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
    for (size_t x = 0; x < nj; x++) tg_count(&s, st[3 * N + x], refs, &stk);
    Term out = nil;
    Term* ans = io_mem(malloc(nj * 8));
    for (size_t x = 0; x < nj; x++) ans[x] = tg_build(&s, st[3 * N + x], refs, made, &stk);
    for (size_t x = nj; x-- > 0;) out = io_node(e, CID_Con, ans[x], out);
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
  io_eff(CID_Gpu_Gpu_run, gpu_run_run);
}


// Main
// ====

int main(int argc, char** argv) {
  long   thr = cpu_count();
  int    gpu = -1;
  u64    mem = 0;
  char*  env = strdup(getenv("BENDRTS") != NULL ? getenv("BENDRTS") : "");
  char** rts = malloc((argc + strlen(env) + 1) * sizeof(char*));
  int    nr  = 0;
  bool   in  = false;
  for (char* w = strtok(env, " \t\n"); w != NULL; w = strtok(NULL, " \t\n")) {
    rts[nr++] = w;
  }
  rts[nr++] = NULL;
  io_argv = argv;
  io_argc = argc > 0;
  for (int i = 1; i < argc; i += 1) {
    char* a = argv[i];
    if (!strcmp(a, "--RTS")) {
      for (i += 1; i < argc; i += 1) {
        io_argv[io_argc++] = argv[i];
      }
    } else if (!strcmp(a, "+RTS") || !strcmp(a, "-RTS")) {
      in        = a[0] == '+';
      rts[nr++] = NULL;
    } else if (in) {
      rts[nr++] = a;
    } else {
      io_argv[io_argc++] = a;
    }
  }
  for (int i = 0; i < nr; i += 1) {
    const char* a = rts[i];
    const char* v = i + 1 < nr && rts[i + 1] != NULL ? rts[i + 1] : "";
    char*       end;
    if (a == NULL) {
      continue;
    } else if (!strcmp(a, "--help")) {
      printf(CLI_HELP, argv[0]);
      return 0;
    } else if (!strcmp(a, "--gpu-build")) {
      if (gpu_probe() == NULL && !gpu_make(gpu_path())) {
        fprintf(stderr, "bend: cannot write %s\n", gpu_path());
        return 1;
      }
      return 0;
    } else if (!strcmp(a, "--threads")) {
      thr = strtol(v, NULL, 10);
      if (thr < 1 || v[strspn(v, "0123456789")] != 0) {
        err_fail("expected a thread count of 1 or more after --threads");
      }
      i += 1;
    } else if (!strcmp(a, "--gpu")) {
      double n   = strtod(v, &end);
      u64    mul = !strcmp(end, "GB") ? 1ull << 30
        : !strcmp(end, "MB") ? 1ull << 20 : 0;
      mem = (u64)(n * (double)mul);
      if (!strcmp(v, "off")) {
        gpu = 0;
      } else if (!strcmp(v, "on")
        || (mem >= 16384 && end == v + strspn(v, "0123456789."))) {
        gpu = 1;
      } else {
        err_fail("expected on, off or a size like 4GB after --gpu");
      }
      i += 1;
    } else {
      fprintf(stderr, "bend: unknown runtime option %s\n", a);
      return 1;
    }
  }
  const char* why = gpu != 0 && BANGS != 0 ? gpu_probe() : "";
  if (gpu == 1 && BANGS != 0 && why != NULL) {
    err_fail(why);
  }
  io_loop(corpus_setup(why == NULL, thr, mem));
  io_sync();
  return 0;
}

#endif
