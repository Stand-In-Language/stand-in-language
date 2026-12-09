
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
#define CID__________Spec_Same 20
#define CID__________Spec_Drop 21
#define CID__________Spec_Both 22
#define CID__________Spec_Left 23
#define CID__________Spec_Right 24
#define CID__________Spec_Then 25
#define CID__________Spec_If 26
#define CID__________Spec_Twice 27
#define CID__________Spec_Atom 28
#define CID__________Spec_Pair 29
#define CID_WNil 30
#define CID_______Telomare_Same 31
#define CID_______Telomare_Drop 32
#define CID_______Telomare_Both 33
#define CID_______Telomare_Left 34
#define CID_______Telomare_Right 35
#define CID_______Telomare_Then 36
#define CID_______Telomare_If 37
#define CID_______Telomare_Br 38
#define CID_______Telomare_Twice 39
#define CID_______Telomare_Zap 40
#define CID_______Telomare_Get 41
#define CID_______Telomare_On 42
#define CID_______Telomare_Seq 43
#define CID_______Telomare_Dup 44
#define CID_______Telomare_Par 45
#define CID_______Telomare_Swp 46
#define CID_______Telomare_KR 47
#define CID_______Telomare_KL 48
#define CID_______Telomare_Sel 49
#define CID_______Telomare_Tst 50
#define CID_______Telomare_Alt 51
#define CID_______Telomare_Opt 52
#define CID_______Telomare_Opn 53
#define CID_______Telomare_Rep 54
#define CID_______Telomare_TwW 55
#define CID_______Telomare_TwU 56
#define CID_______Telomare_TwGW 57
#define CID_______Telomare_TwGU 58
#define CID_______Telomare_HGet 59
#define CID_______Telomare_HNil 60
#define CID_______Telomare_HOn 61
#define CID_______Telomare_HOptT 62
#define CID_______Telomare_HOptF 63
#define CID_______Telomare_HWhen 64
#define CID_______Telomare_HUnls 65
#define CID_______Telomare_HWhenG 66
#define CID_______Telomare_HUnlsG 67
#define CID_______Telomare_HAny 68
#define CID_LT 69
#define CID_EQ 70
#define CID_GT 71
#define CID_______Telomare_Lin 72
#define CID_______Telomare_W 73
#define CID_______Telomare_MN 74
#define CID_______Telomare_PEnd 75
#define CID_______Telomare_PL 76
#define CID_______Telomare_PR 77
#define CID_______Telomare_PRun 78
#define CID_______Telomare_PWalk1 79
#define CID_______Telomare_PWalk2 80
#define CID_______Telomare_PFork 81
#define CID_______Telomare_WP 82
#define CID_______Telomare_SL 83
#define CID_______Telomare_SR 84
#define CID_______Telomare_SN 85
#define CID_______Telomare_SX 86
#define CID_IO_args 87
#define CID_IO_print 88
#define CID_IO_now 89
#define CID_IO_print_err 90
#define FID_______Telomare_cat 0
#define FID_______Telomare_cat_k14 1
#define FID_______Telomare_cat_k15 2
#define FID_______Telomare_mscale 3
#define FID_______Telomare_mscale_k26 4
#define FID_______Telomare_mscale_k27 5
#define FID_______Telomare_mmax 6
#define FID_______Telomare_mmax_k29 7
#define FID_______Telomare_mmax_k30 8
#define FID_______Telomare_mmax_k31 9
#define FID_______Telomare_mmax_k32 10
#define FID_______Telomare_mmax_k33 11
#define FID_______Telomare_mmax_k34 12
#define FID_______Telomare_madd 13
#define FID_______Telomare_madd_k36 14
#define FID_______Telomare_madd_k37 15
#define FID_______Telomare_madd_k38 16
#define FID_______Telomare_madd_k39 17
#define FID_______Telomare_madd_k40 18
#define FID_______Telomare_madd_k41 19
#define FID_______Telomare_weigh 20
#define FID_______Telomare_weigh_k56 21
#define FID_______Telomare_weigh_k57 22
#define FID_______Telomare_weigh_k58 23
#define FID_______Telomare_weigh_k59 24
#define FID_______Telomare_weigh_k60 25
#define FID_______Telomare_weigh_k61 26
#define FID_______Telomare_weigh_k62 27
#define FID_______Telomare_weigh_k63 28
#define FID_______Telomare_weigh_k64 29
#define FID_______Telomare_weigh_k65 30
#define FID_______Telomare_weigh_k66 31
#define FID_______Telomare_weigh_k67 32
#define FID_______Telomare_weigh_k68 33
#define FID_______Telomare_weigh_k69 34
#define FID_______Telomare_weigh_k70 35
#define FID_______Telomare_weigh_k71 36
#define FID_______Telomare_weigh_k72 37
#define FID_______Telomare_weigh_k73 38
#define FID_______Telomare_weigh_k74 39
#define FID_______Telomare_weigh_k75 40
#define FID_______Telomare_weigh_k76 41
#define FID_______Telomare_weigh_k77 42
#define FID_______Telomare_weigh_k78 43
#define FID_______Telomare_weigh_k79 44
#define FID_______Telomare_weigh_k80 45
#define FID_______Telomare_pexec 46
#define FID_______Telomare_pexec_k83 47
#define FID_______Telomare_pexec_k84 48
#define FID_______Telomare_pexec_k85 49
#define FID_______Telomare_pexec_k86 50
#define FID_______Telomare_pexec_k87 51
#define FID_______Telomare_pexec_k88 52
#define FID_______Telomare_pexec_j87 53
#define FID_______Telomare_pexec_k90 54
#define FID_______Telomare_pexec_k91 55
#define FID_______Telomare_pexec_k92 56
#define FID_______Telomare_pexec_k93 57
#define FID_______Telomare_pexec_k94 58
#define FID_______Telomare_pexec_k95 59
#define FID_______Telomare_pexec_k96 60
#define FID_______Telomare_pexec_k97 61
#define FID_______Telomare_pexec_j96 62
#define FID_______Telomare_pexec_k99 63
#define FID_______Telomare_pexec_k100 64
#define FID_______Telomare_pexec_j99 65
#define FID_______Telomare_pexec_k102 66
#define FID_______Telomare_pexec_k103 67
#define FID_______Telomare_pexec_k104 68
#define FID_______Telomare_pexec_k105 69
#define FID_______Telomare_pexec_k106 70
#define FID_______Telomare_pexec_k107 71
#define FID_______Telomare_pexec_k108 72
#define FID_______Telomare_pexec_k109 73
#define FID_______Telomare_pexec_k110 74
#define FID_______Telomare_pexec_k111 75
#define FID_______Telomare_pexec_j110 76
#define FID_______Telomare_pexec_k113 77
#define FID_______Telomare_pexec_k114 78
#define FID_______Telomare_pexec_j113 79
#define FID_______Telomare_pexec_k116 80
#define FID_______Telomare_pexec_k117 81
#define FID_______Telomare_pexec_k118 82
#define FID_______Telomare_pexec_k119 83
#define FID_______Telomare_pexec_k120 84
#define FID_______Telomare_pexec_k121 85
#define FID_______Telomare_pexec_k122 86
#define FID_______Telomare_pexec_k123 87
#define FID_______Telomare_pexec_k124 88
#define FID_______Telomare_pexec_k125 89
#define FID_______Telomare_pexec_k126 90
#define FID_______Telomare_pexec_k127 91
#define FID_______Telomare_pexec_k128 92
#define FID_______Telomare_pexec_k129 93
#define FID_______Telomare_pexec_k130 94
#define FID_______Telomare_pexec_k131 95
#define FID_______Telomare_pexec_k132 96
#define FID_______Telomare_pexec_k133 97
#define FID_______Telomare_lseq 98
#define FID_______Telomare_lseq_k136 99
#define FID_______Telomare_lseq_k137 100
#define FID_______Telomare_lseq_k138 101
#define FID_______Telomare_exec 102
#define FID_______Telomare_exec_k146 103
#define FID_______Telomare_exec_k147 104
#define FID_______Telomare_exec_k148 105
#define FID_______Telomare_exec_k149 106
#define FID_______Telomare_exec_k150 107
#define FID_______Telomare_exec_k151 108
#define FID_______Telomare_exec_k152 109
#define FID_______Telomare_exec_k153 110
#define FID_______Telomare_exec_k154 111
#define FID_______Telomare_exec_k155 112
#define FID_______Telomare_exec_k156 113
#define FID_______Telomare_exec_k157 114
#define FID_______Telomare_exec_k158 115
#define FID_______Telomare_exec_k159 116
#define FID_______Telomare_exec_k160 117
#define FID_______Telomare_exec_k161 118
#define FID_______Telomare_exec_k162 119
#define FID_______Telomare_exec_k163 120
#define FID_______Telomare_exec_k164 121
#define FID_______Telomare_exec_k165 122
#define FID_______Telomare_exec_k166 123
#define FID_______Telomare_plan 124
#define FID_______Telomare_plan_k176 125
#define FID_______Telomare_maxw 126
#define FID_______Telomare_maxw_k182 127
#define FID_______Telomare_maxw_k183 128
#define FID_______Telomare_lin 129
#define FID_______Telomare_lin_k185 130
#define FID_______Telomare_lin_k186 131
#define FID_______Telomare_lin_k187 132
#define FID_______Telomare_lin_k188 133
#define FID_______Telomare_lin_k189 134
#define FID_______Telomare_lin_k190 135
#define FID_______Telomare_lin_k191 136
#define FID_______Telomare_lin_k192 137
#define FID_______Telomare_lin_k193 138
#define FID_______Telomare_compile 139
#define FID_______Telomare_compile_k202 140
#define FID_______Telomare_compile_k203 141
#define FID_______Telomare_compile_k204 142
#define FID_______Telomare_compile_k205 143
#define FID_______Telomare_compile_k206 144
#define FID_______Telomare_compile_k207 145
#define FID_______Telomare_compile_k208 146
#define FID_______Telomare_compile_k209 147
#define FID_______Telomare_compile_k210 148
#define FID_______Telomare_compile_k211 149
#define FID_______Telomare_compile_k212 150
#define FID_______Telomare_pgo 151
#define FID_______Telomare_pgo_k215 152
#define FID_______Telomare_pgo_k216 153
#define FID_dig 154
#define FID_dig_k218 155
#define FID_dig_k219 156
#define FID_______Telomare_cells 157
#define FID_______Telomare_cells_k222 158
#define FID_______Telomare_cells_k223 159
#define FID_______Telomare_cells_k224 160
#define FID_______Telomare_cells_k225 161
#define FID_______Telomare_cells_k226 162
#define FID_______Telomare_cells_k227 163
#define FID_______Telomare_cells_k228 164
#define FID_______Telomare_cells_k229 165
#define FID_______Telomare_cells_k230 166
#define FID_______Telomare_cells_k231 167
#define FID_______Telomare_grow 168
#define FID_______Telomare_grow_k233 169
#define FID_______Telomare_grow_k234 170
#define FID_______Telomare_steps 171
#define FID_______Telomare_steps_k236 172
#define FID_______Telomare_steps_k237 173
#define FID_______Telomare_steps_k238 174
#define FID_______Telomare_steps_k239 175
#define FID_______Telomare_steps_k240 176
#define FID_______Telomare_steps_k241 177
#define FID_______Telomare_steps_k242 178
#define FID_______Telomare_steps_k243 179
#define FID_______Telomare_steps_k244 180
#define FID_______Telomare_forms 181
#define FID_______Telomare_forms_k246 182
#define FID_______Telomare_forms_k247 183
#define FID_______Telomare_forms_k248 184
#define FID_______Telomare_forms_k249 185
#define FID_______Telomare_forms_k250 186
#define FID_______Telomare_forms_k251 187
#define FID_______Telomare_forms_k252 188
#define FID_______Telomare_forms_k253 189
#define FID_______Telomare_forms_k254 190
#define FID_String_length 191
#define FID_String_length_k259 192
#define FID_Nat_read_go 193
#define FID_U32_show_go 194
#define FID_______Telomare_one 195
#define FID_______Telomare_one_k266 196
#define FID_______Telomare_one_k267 197
#define FID_show 198
#define FID_show_k271 199
#define FID_show_k272 200
#define FID_show_k273 201
#define FID_show_k274 202
#define FID_show_k275 203
#define FID_show_k276 204
#define FID_show_k277 205
#define FID_______Telomare_space 206
#define FID_______Telomare_space_k280 207
#define FID_______Telomare_space_k281 208
#define FID_______Telomare_time 209
#define FID_______Telomare_time_k283 210
#define FID_______Telomare_time_k284 211
#define FID_______Telomare_time_k285 212
#define FID__________Spec_size 213
#define FID__________Spec_size_k287 214
#define FID__________Spec_size_k288 215
#define FID_Nat_read_fits 216
#define FID_Nat_read_fits_k290 217
#define FID_Nat_show_fin 218
#define FID_______Telomare_of 219
#define FID_______Telomare_of_k297 220
#define FID_______Telomare_of_k298 221
#define FID_______Telomare_of_k299 222
#define FID_______Telomare_of_k300 223
#define FID_______Telomare_of_k301 224
#define FID_______Telomare_of_k302 225
#define FID_______Telomare_of_k303 226
#define FID_______Telomare_of_k304 227
#define FID_exec 228
#define FID_exec_k306 229
#define FID_exec_k307 230
#define FID_fullc 231
#define FID_fullc_k310 232
#define FID_fullc_k311 233
#define FID_dupt 234
#define FID_dupt_k313 235
#define FID_dupt_k314 236
#define FID_full 237
#define FID_full_k317 238
#define FID_full_k318 239
#define FID_mapt 240
#define FID_mapt_k321 241
#define FID_mapt_k322 242
#define FID_tw 243
#define FID_tw_k325 244
#define FID_timed 245
#define FID_timed_c327 246
#define FID_timed_c328 247
#define FID_timed_k329 248
#define FID_timed_k330 249
#define FID_timed_c331 250
#define FID_timed_c332 251
#define FID_timed_c333 252
#define FID_timed_c334 253
#define FID_timed_k335 254
#define FID_timed_c336 255
#define FID_timed_c337 256
#define FID_timed_c338 257
#define FID_timed_c339 258
#define FID_timed_k340 259
#define FID_timed_k341 260
#define FID_timed_k342 261
#define FID_timed_k343 262
#define FID_timed_k344 263
#define FID_Nat_read 264
#define FID_Nat_read_k359 265
#define FID_Nat_show 266
#define FID_U32_show 267
#define FID_String_append 268
#define FID_String_append_k364 269
#define FID_run_all 270
#define FID_run_all_k366 271
#define FID_run_all_k367 272
#define FID_job 273
#define FID_job_k369 274
#define FID_job_k370 275
#define FID_job_k371 276
#define FID_job_k372 277
#define FID_job_k373 278
#define FID_job_k374 279
#define FID_job_k375 280
#define FID_job_k376 281
#define FID_job_k377 282
#define FID_job_k378 283
#define FID_job_k379 284
#define FID_job_k380 285
#define FID_job_k381 286
#define FID_job_k382 287
#define FID_job_k383 288
#define FID_job_k384 289
#define FID_nat 290
#define FID_nat_k399 291
#define FID_jobs 292
#define FID_jobs_k401 293
#define FID_jobs_k402 294
#define FID_IO_bind 295
#define FID_IO_bind_c447 296
#define FID_IO_bind_k448 297
#define FID_main 298
#define FID_main_c450 299
#define FID_main_c451 300
#define FID_main_k452 301
#define FID_main_k453 302
#define FID_main_k454 303
#define FID_main_k455 304
#define FID_main_c456 305
#define FID_main_c457 306
#define FID_main_k458 307
#define FID_main_k459 308
#define FID_main_k460 309
#define FID_main_c461 310
#define FID_main_c462 311
#define FID_main_c463 312
#define FID_main_c464 313
#define FID_main_k465 314
#define FID_main_k466 315
#define FID_main_k467 316
#define FID_main_k468 317
#define FID_main_k469 318
#define FID_main_k470 319
#define FID_main_k471 320
#define FID_main_k472 321
#define FID_main_k473 322
#define FID_main_k474 323
#define FID_main_k475 324
#define FID_main_k476 325
#define FID_main_k477 326
#define FID_main_k478 327
#define FID_main_k479 328
#define FID_main_k480 329
#define FID_main_k481 330
#define FID_IO_args 331
#define FID_IO_print 332
#define FID_IO_now 333
#define FID_IO_print_err 334
#define FID_IO_emit 335
#define FID_Clo_apply 336
#define FID_EXIT 337
#define FID_ENTER 338
CONSTV Fid FID_T[] = { { 2, 0, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 5, 1, 0, 1 }, { 4, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 5, 1, 0, 1 }, { 4, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 4, 0, 0, 0 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 4, 1, 0, 0 }, { 3, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 4, 0, 0, 1 }, { 5, 1, 0, 1 }, { 5, 1, 0, 1 }, { 6, 1, 0, 1 }, { 3, 0, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 2, 0, 1 }, { 1, 0, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 1, 0, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 5, 1, 0, 1 }, { 4, 2, 0, 1 }, { 5, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 5, 1, 0, 1 }, { 2, 2, 0, 1 }, { 1, 0, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 1, 1, 0, 1 }, { 2, 1, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 3, 3, 0, 1 }, { 2, 0, 1, 0 }, { 3, 1, 0, 0 }, { 3, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 4, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 2, 0, 1 }, { 4, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 1, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 0, 0, 1 }, { 2, 0, 0, 1 }, { 4, 3, 0, 1 }, { 2, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 4, 0, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 1, 1, 0, 1 }, { 3, 0, 0, 0 }, { 4, 3, 0, 0 }, { 4, 3, 0, 0 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 1, 1, 0, 1 }, { 3, 0, 0, 0 }, { 4, 0, 0, 0 }, { 4, 0, 0, 0 }, { 4, 1, 0, 0 }, { 3, 1, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 1, 0, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 1 }, { 2, 1, 0, 1 }, { 3, 0, 0, 0 }, { 5, 1, 0, 0 }, { 4, 1, 0, 0 }, { 3, 0, 0, 1 }, { 1, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 2, 0, 1 }, { 4, 0, 0, 1 }, { 6, 2, 0, 1 }, { 3, 1, 0, 1 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 2, 1, 0, 0 }, { 0, 0, 0, 0 }, { 1, 0, 0, 0 }, { 1, 0, 0, 0 }, { 5, 1, 0, 0 }, { 5, 1, 0, 0 }, { 5, 1, 0, 0 }, { 2, 1, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 2, 1, 0, 0 }, { 2, 1, 0, 0 }, { 2, 1, 0, 0 }, { 3, 0, 0, 0 }, { 2, 0, 0, 0 }, { 2, 0, 0, 0 }, { 2, 0, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 4, 1, 0, 0 }, { 4, 1, 0, 0 }, { 4, 2, 0, 0 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 4, 1, 0, 1 }, { 4, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 0 } };
CONSTV Cid CID_T[] = { { 2, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 0, 1, 0 }, { 0, 1, 0 }, { 2, 1, 0 }, { 0, 1, 0 }, { 0, 1, 0 }, { 2, 1, 0 }, { 3, 1, 0 }, { 1, 1, 0 }, { 0, 1, 0 }, { 2, 1, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 0, 1, 0 }, { 1, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 1, 1, 0 }, { 1, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 1, 1, 0 }, { 1, 1, 0 }, { 1, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 2, 1, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 2, 1, 0 }, { 1, 1, 0 }, { 3, 1, 0 }, { 0, 1, 0 }, { 1, 1, 0 }, { 1, 1, 0 }, { 0, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 } };
#define STAT_LEN 283

#define WL_RESW 3
#define BANGS   1

#define WL_BANK Term r0, r1, r2, r3;

#define WL_LOAD(A, N) \
  do { \
    if ((N) <= 0) break; r0 = e.mem[(A) + 0]; \
    if ((N) <= 1) break; r1 = e.mem[(A) + 1]; \
    if ((N) <= 2) break; r2 = e.mem[(A) + 2]; \
    if ((N) <= 3) break; r3 = e.mem[(A) + 3]; \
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
  }

#define WL_SAVE(V) (V)[0] = r0; (V)[1] = r1; (V)[2] = r2;

#define WL_TAKE(V) r0 = (V)[0]; r1 = (V)[1]; r2 = (V)[2];

#define WL_SIG Env e, DEV Term* sp, u32 seq, u32 rn, Term r0, Term r1, Term r2, Term r3

#define WL_ALL e, sp, seq, rn, r0, r1, r2, r3

#define WL_TABLE WL_X(FID_______Telomare_cat) WL_X(FID_______Telomare_cat_k14) WL_X(FID_______Telomare_cat_k15) WL_X(FID_______Telomare_mscale) WL_X(FID_______Telomare_mscale_k26) WL_X(FID_______Telomare_mscale_k27) WL_X(FID_______Telomare_mmax) WL_X(FID_______Telomare_mmax_k29) WL_X(FID_______Telomare_mmax_k30) WL_X(FID_______Telomare_mmax_k31) WL_X(FID_______Telomare_mmax_k32) WL_X(FID_______Telomare_mmax_k33) WL_X(FID_______Telomare_mmax_k34) WL_X(FID_______Telomare_madd) WL_X(FID_______Telomare_madd_k36) WL_X(FID_______Telomare_madd_k37) WL_X(FID_______Telomare_madd_k38) WL_X(FID_______Telomare_madd_k39) WL_X(FID_______Telomare_madd_k40) WL_X(FID_______Telomare_madd_k41) WL_X(FID_______Telomare_weigh) WL_X(FID_______Telomare_weigh_k56) WL_X(FID_______Telomare_weigh_k57) WL_X(FID_______Telomare_weigh_k58) WL_X(FID_______Telomare_weigh_k59) WL_X(FID_______Telomare_weigh_k60) WL_X(FID_______Telomare_weigh_k61) WL_X(FID_______Telomare_weigh_k62) WL_X(FID_______Telomare_weigh_k63) WL_X(FID_______Telomare_weigh_k64) WL_X(FID_______Telomare_weigh_k65) WL_X(FID_______Telomare_weigh_k66) WL_X(FID_______Telomare_weigh_k67) WL_X(FID_______Telomare_weigh_k68) WL_X(FID_______Telomare_weigh_k69) WL_X(FID_______Telomare_weigh_k70) WL_X(FID_______Telomare_weigh_k71) WL_X(FID_______Telomare_weigh_k72) WL_X(FID_______Telomare_weigh_k73) WL_X(FID_______Telomare_weigh_k74) WL_X(FID_______Telomare_weigh_k75) WL_X(FID_______Telomare_weigh_k76) WL_X(FID_______Telomare_weigh_k77) WL_X(FID_______Telomare_weigh_k78) WL_X(FID_______Telomare_weigh_k79) WL_X(FID_______Telomare_weigh_k80) WL_X(FID_______Telomare_pexec) WL_X(FID_______Telomare_pexec_k83) WL_X(FID_______Telomare_pexec_k84) WL_X(FID_______Telomare_pexec_k85) WL_X(FID_______Telomare_pexec_k86) WL_X(FID_______Telomare_pexec_k87) WL_X(FID_______Telomare_pexec_k88) WL_X(FID_______Telomare_pexec_j87) WL_X(FID_______Telomare_pexec_k90) WL_X(FID_______Telomare_pexec_k91) WL_X(FID_______Telomare_pexec_k92) WL_X(FID_______Telomare_pexec_k93) WL_X(FID_______Telomare_pexec_k94) WL_X(FID_______Telomare_pexec_k95) WL_X(FID_______Telomare_pexec_k96) WL_X(FID_______Telomare_pexec_k97) WL_X(FID_______Telomare_pexec_j96) WL_X(FID_______Telomare_pexec_k99) WL_X(FID_______Telomare_pexec_k100) WL_X(FID_______Telomare_pexec_j99) WL_X(FID_______Telomare_pexec_k102) WL_X(FID_______Telomare_pexec_k103) WL_X(FID_______Telomare_pexec_k104) WL_X(FID_______Telomare_pexec_k105) WL_X(FID_______Telomare_pexec_k106) WL_X(FID_______Telomare_pexec_k107) WL_X(FID_______Telomare_pexec_k108) WL_X(FID_______Telomare_pexec_k109) WL_X(FID_______Telomare_pexec_k110) WL_X(FID_______Telomare_pexec_k111) WL_X(FID_______Telomare_pexec_j110) WL_X(FID_______Telomare_pexec_k113) WL_X(FID_______Telomare_pexec_k114) WL_X(FID_______Telomare_pexec_j113) WL_X(FID_______Telomare_pexec_k116) WL_X(FID_______Telomare_pexec_k117) WL_X(FID_______Telomare_pexec_k118) WL_X(FID_______Telomare_pexec_k119) WL_X(FID_______Telomare_pexec_k120) WL_X(FID_______Telomare_pexec_k121) WL_X(FID_______Telomare_pexec_k122) WL_X(FID_______Telomare_pexec_k123) WL_X(FID_______Telomare_pexec_k124) WL_X(FID_______Telomare_pexec_k125) WL_X(FID_______Telomare_pexec_k126) WL_X(FID_______Telomare_pexec_k127) WL_X(FID_______Telomare_pexec_k128) WL_X(FID_______Telomare_pexec_k129) WL_X(FID_______Telomare_pexec_k130) WL_X(FID_______Telomare_pexec_k131) WL_X(FID_______Telomare_pexec_k132) WL_X(FID_______Telomare_pexec_k133) WL_X(FID_______Telomare_lseq) WL_X(FID_______Telomare_lseq_k136) WL_X(FID_______Telomare_lseq_k137) WL_X(FID_______Telomare_lseq_k138) WL_X(FID_______Telomare_exec) WL_X(FID_______Telomare_exec_k146) WL_X(FID_______Telomare_exec_k147) WL_X(FID_______Telomare_exec_k148) WL_X(FID_______Telomare_exec_k149) WL_X(FID_______Telomare_exec_k150) WL_X(FID_______Telomare_exec_k151) WL_X(FID_______Telomare_exec_k152) WL_X(FID_______Telomare_exec_k153) WL_X(FID_______Telomare_exec_k154) WL_X(FID_______Telomare_exec_k155) WL_X(FID_______Telomare_exec_k156) WL_X(FID_______Telomare_exec_k157) WL_X(FID_______Telomare_exec_k158) WL_X(FID_______Telomare_exec_k159) WL_X(FID_______Telomare_exec_k160) WL_X(FID_______Telomare_exec_k161) WL_X(FID_______Telomare_exec_k162) WL_X(FID_______Telomare_exec_k163) WL_X(FID_______Telomare_exec_k164) WL_X(FID_______Telomare_exec_k165) WL_X(FID_______Telomare_exec_k166) WL_X(FID_______Telomare_plan) WL_X(FID_______Telomare_plan_k176) WL_X(FID_______Telomare_maxw) WL_X(FID_______Telomare_maxw_k182) WL_X(FID_______Telomare_maxw_k183) WL_X(FID_______Telomare_lin) WL_X(FID_______Telomare_lin_k185) WL_X(FID_______Telomare_lin_k186) WL_X(FID_______Telomare_lin_k187) WL_X(FID_______Telomare_lin_k188) WL_X(FID_______Telomare_lin_k189) WL_X(FID_______Telomare_lin_k190) WL_X(FID_______Telomare_lin_k191) WL_X(FID_______Telomare_lin_k192) WL_X(FID_______Telomare_lin_k193) WL_X(FID_______Telomare_compile) WL_X(FID_______Telomare_compile_k202) WL_X(FID_______Telomare_compile_k203) WL_X(FID_______Telomare_compile_k204) WL_X(FID_______Telomare_compile_k205) WL_X(FID_______Telomare_compile_k206) WL_X(FID_______Telomare_compile_k207) WL_X(FID_______Telomare_compile_k208) WL_X(FID_______Telomare_compile_k209) WL_X(FID_______Telomare_compile_k210) WL_X(FID_______Telomare_compile_k211) WL_X(FID_______Telomare_compile_k212) WL_X(FID_______Telomare_pgo) WL_X(FID_______Telomare_pgo_k215) WL_X(FID_______Telomare_pgo_k216) WL_X(FID_dig) WL_X(FID_dig_k218) WL_X(FID_dig_k219) WL_X(FID_______Telomare_cells) WL_X(FID_______Telomare_cells_k222) WL_X(FID_______Telomare_cells_k223) WL_X(FID_______Telomare_cells_k224) WL_X(FID_______Telomare_cells_k225) WL_X(FID_______Telomare_cells_k226) WL_X(FID_______Telomare_cells_k227) WL_X(FID_______Telomare_cells_k228) WL_X(FID_______Telomare_cells_k229) WL_X(FID_______Telomare_cells_k230) WL_X(FID_______Telomare_cells_k231) WL_X(FID_______Telomare_grow) WL_X(FID_______Telomare_grow_k233) WL_X(FID_______Telomare_grow_k234) WL_X(FID_______Telomare_steps) WL_X(FID_______Telomare_steps_k236) WL_X(FID_______Telomare_steps_k237) WL_X(FID_______Telomare_steps_k238) WL_X(FID_______Telomare_steps_k239) WL_X(FID_______Telomare_steps_k240) WL_X(FID_______Telomare_steps_k241) WL_X(FID_______Telomare_steps_k242) WL_X(FID_______Telomare_steps_k243) WL_X(FID_______Telomare_steps_k244) WL_X(FID_______Telomare_forms) WL_X(FID_______Telomare_forms_k246) WL_X(FID_______Telomare_forms_k247) WL_X(FID_______Telomare_forms_k248) WL_X(FID_______Telomare_forms_k249) WL_X(FID_______Telomare_forms_k250) WL_X(FID_______Telomare_forms_k251) WL_X(FID_______Telomare_forms_k252) WL_X(FID_______Telomare_forms_k253) WL_X(FID_______Telomare_forms_k254) WL_X(FID_String_length) WL_X(FID_String_length_k259) WL_X(FID_Nat_read_go) WL_X(FID_U32_show_go) WL_X(FID_______Telomare_one) WL_X(FID_______Telomare_one_k266) WL_X(FID_______Telomare_one_k267) WL_X(FID_show) WL_X(FID_show_k271) WL_X(FID_show_k272) WL_X(FID_show_k273) WL_X(FID_show_k274) WL_X(FID_show_k275) WL_X(FID_show_k276) WL_X(FID_show_k277) WL_X(FID_______Telomare_space) WL_X(FID_______Telomare_space_k280) WL_X(FID_______Telomare_space_k281) WL_X(FID_______Telomare_time) WL_X(FID_______Telomare_time_k283) WL_X(FID_______Telomare_time_k284) WL_X(FID_______Telomare_time_k285) WL_X(FID__________Spec_size) WL_X(FID__________Spec_size_k287) WL_X(FID__________Spec_size_k288) WL_X(FID_Nat_read_fits) WL_X(FID_Nat_read_fits_k290) WL_X(FID_Nat_show_fin) WL_X(FID_______Telomare_of) WL_X(FID_______Telomare_of_k297) WL_X(FID_______Telomare_of_k298) WL_X(FID_______Telomare_of_k299) WL_X(FID_______Telomare_of_k300) WL_X(FID_______Telomare_of_k301) WL_X(FID_______Telomare_of_k302) WL_X(FID_______Telomare_of_k303) WL_X(FID_______Telomare_of_k304) WL_X(FID_exec) WL_X(FID_exec_k306) WL_X(FID_exec_k307) WL_X(FID_fullc) WL_X(FID_fullc_k310) WL_X(FID_fullc_k311) WL_X(FID_dupt) WL_X(FID_dupt_k313) WL_X(FID_dupt_k314) WL_X(FID_full) WL_X(FID_full_k317) WL_X(FID_full_k318) WL_X(FID_mapt) WL_X(FID_mapt_k321) WL_X(FID_mapt_k322) WL_X(FID_tw) WL_X(FID_tw_k325) WL_X(FID_timed) WL_X(FID_timed_c327) WL_X(FID_timed_c328) WL_X(FID_timed_k329) WL_X(FID_timed_k330) WL_X(FID_timed_c331) WL_X(FID_timed_c332) WL_X(FID_timed_c333) WL_X(FID_timed_c334) WL_X(FID_timed_k335) WL_X(FID_timed_c336) WL_X(FID_timed_c337) WL_X(FID_timed_c338) WL_X(FID_timed_c339) WL_X(FID_timed_k340) WL_X(FID_timed_k341) WL_X(FID_timed_k342) WL_X(FID_timed_k343) WL_X(FID_timed_k344) WL_X(FID_Nat_read) WL_X(FID_Nat_read_k359) WL_X(FID_Nat_show) WL_X(FID_U32_show) WL_X(FID_String_append) WL_X(FID_String_append_k364) WL_X(FID_run_all) WL_X(FID_run_all_k366) WL_X(FID_run_all_k367) WL_X(FID_job) WL_X(FID_job_k369) WL_X(FID_job_k370) WL_X(FID_job_k371) WL_X(FID_job_k372) WL_X(FID_job_k373) WL_X(FID_job_k374) WL_X(FID_job_k375) WL_X(FID_job_k376) WL_X(FID_job_k377) WL_X(FID_job_k378) WL_X(FID_job_k379) WL_X(FID_job_k380) WL_X(FID_job_k381) WL_X(FID_job_k382) WL_X(FID_job_k383) WL_X(FID_job_k384) WL_X(FID_nat) WL_X(FID_nat_k399) WL_X(FID_jobs) WL_X(FID_jobs_k401) WL_X(FID_jobs_k402) WL_X(FID_IO_bind) WL_X(FID_IO_bind_c447) WL_X(FID_IO_bind_k448) WL_X(FID_main) WL_X(FID_main_c450) WL_X(FID_main_c451) WL_X(FID_main_k452) WL_X(FID_main_k453) WL_X(FID_main_k454) WL_X(FID_main_k455) WL_X(FID_main_c456) WL_X(FID_main_c457) WL_X(FID_main_k458) WL_X(FID_main_k459) WL_X(FID_main_k460) WL_X(FID_main_c461) WL_X(FID_main_c462) WL_X(FID_main_c463) WL_X(FID_main_c464) WL_X(FID_main_k465) WL_X(FID_main_k466) WL_X(FID_main_k467) WL_X(FID_main_k468) WL_X(FID_main_k469) WL_X(FID_main_k470) WL_X(FID_main_k471) WL_X(FID_main_k472) WL_X(FID_main_k473) WL_X(FID_main_k474) WL_X(FID_main_k475) WL_X(FID_main_k476) WL_X(FID_main_k477) WL_X(FID_main_k478) WL_X(FID_main_k479) WL_X(FID_main_k480) WL_X(FID_main_k481) WL_X(FID_IO_args) WL_X(FID_IO_print) WL_X(FID_IO_now) WL_X(FID_IO_print_err) WL_X(FID_IO_emit) WL_X(FID_Clo_apply) WL_X(FID_EXIT)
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

CONSTV u64 STAT_IMG[] = { term_pak(CID_______Telomare_PEnd, 0), term_pak(CID_______Telomare_Zap, 0), 0, 1ull, 0, term_ctr(CID_______Telomare_W, STAT_OFF + 3), term_ctr(CID_______Telomare_W, STAT_OFF + 2), 0, term_ctr(CID_______Telomare_W, STAT_OFF + 2), term_ctr(CID_______Telomare_W, STAT_OFF + 3), 32ull, term_pak(CID_SNil, 0), 109ull, term_pak(CID_SNil, 0), 111ull, term_ctr(CID_SCon, STAT_OFF + 12), 116ull, term_ctr(CID_SCon, STAT_OFF + 14), 97ull, term_ctr(CID_SCon, STAT_OFF + 16), 114ull, term_pak(CID_SNil, 0), 105ull, term_ctr(CID_SCon, STAT_OFF + 20), 97ull, term_ctr(CID_SCon, STAT_OFF + 22), 112ull, term_ctr(CID_SCon, STAT_OFF + 24), 53ull, term_pak(CID_SNil, 0), 53ull, term_ctr(CID_SCon, STAT_OFF + 28), 54ull, term_ctr(CID_SCon, STAT_OFF + 30), 48ull, term_ctr(CID_SCon, STAT_OFF + 32), 49ull, term_ctr(CID_SCon, STAT_OFF + 34), 55ull, term_ctr(CID_SCon, STAT_OFF + 36), 54ull, term_ctr(CID_SCon, STAT_OFF + 38), 55ull, term_ctr(CID_SCon, STAT_OFF + 40), 57ull, term_ctr(CID_SCon, STAT_OFF + 42), 52ull, term_ctr(CID_SCon, STAT_OFF + 44), 55ull, term_ctr(CID_SCon, STAT_OFF + 46), 52ull, term_ctr(CID_SCon, STAT_OFF + 48), 49ull, term_ctr(CID_SCon, STAT_OFF + 50), 56ull, term_ctr(CID_SCon, STAT_OFF + 52), 50ull, term_ctr(CID_SCon, STAT_OFF + 54), 48ull, term_pak(CID_SNil, 0), term_pak(CID__________Spec_Left, 0), term_pak(CID__________Spec_Left, 0), term_pak(CID__________Spec_Right, 0), term_pak(CID__________Spec_Drop, 0), term_ctr(CID__________Spec_Then, STAT_OFF + 60), term_ctr(CID__________Spec_Both, STAT_OFF + 62), term_pak(CID__________Spec_Left, 0), term_ctr(CID__________Spec_Both, STAT_OFF + 64), term_pak(CID__________Spec_Same, 0), term_pak(CID__________Spec_Same, 0), term_pak(CID__________Spec_Drop, 0), 119ull, term_ctr(CID_SCon, STAT_OFF + 10), 111ull, term_ctr(CID_SCon, STAT_OFF + 71), 104ull, term_ctr(CID_SCon, STAT_OFF + 73), 115ull, term_ctr(CID_SCon, STAT_OFF + 75), 32ull, term_ctr(CID_SCon, STAT_OFF + 77), 115ull, term_ctr(CID_SCon, STAT_OFF + 10), 109ull, term_ctr(CID_SCon, STAT_OFF + 81), 101ull, term_ctr(CID_SCon, STAT_OFF + 10), 99ull, term_ctr(CID_SCon, STAT_OFF + 85), 97ull, term_ctr(CID_SCon, STAT_OFF + 87), 112ull, term_ctr(CID_SCon, STAT_OFF + 89), 115ull, term_ctr(CID_SCon, STAT_OFF + 91), 32ull, term_ctr(CID_SCon, STAT_OFF + 93), 109ull, term_ctr(CID_SCon, STAT_OFF + 85), 105ull, term_ctr(CID_SCon, STAT_OFF + 97), 116ull, term_ctr(CID_SCon, STAT_OFF + 99), 32ull, term_ctr(CID_SCon, STAT_OFF + 101), 122ull, term_ctr(CID_SCon, STAT_OFF + 85), 105ull, term_ctr(CID_SCon, STAT_OFF + 105), 115ull, term_ctr(CID_SCon, STAT_OFF + 107), term_pak(CID__________Spec_Same, 0), term_pak(CID__________Spec_Left, 0), term_pak(CID__________Spec_Same, 0), term_pak(CID__________Spec_Same, 0), term_pak(CID__________Spec_Same, 0), term_pak(CID__________Spec_Right, 0), term_pak(CID__________Spec_Left, 0), term_pak(CID__________Spec_Left, 0), term_ctr(CID__________Spec_Both, STAT_OFF + 64), term_ctr(CID__________Spec_Both, STAT_OFF + 116), 109ull, term_ctr(CID_SCon, STAT_OFF + 10), 117ull, term_ctr(CID_SCon, STAT_OFF + 121), 115ull, term_ctr(CID_SCon, STAT_OFF + 123), 32ull, term_ctr(CID_SCon, STAT_OFF + 83), 108ull, term_ctr(CID_SCon, STAT_OFF + 127), 97ull, term_ctr(CID_SCon, STAT_OFF + 129), 116ull, term_ctr(CID_SCon, STAT_OFF + 131), 111ull, term_ctr(CID_SCon, STAT_OFF + 133), 116ull, term_ctr(CID_SCon, STAT_OFF + 135), 62ull, term_pak(CID_SNil, 0), 109ull, term_ctr(CID_SCon, STAT_OFF + 139), 60ull, term_ctr(CID_SCon, STAT_OFF + 141), 32ull, term_ctr(CID_SCon, STAT_OFF + 143), 62ull, term_ctr(CID_SCon, STAT_OFF + 145), 107ull, term_ctr(CID_SCon, STAT_OFF + 147), 60ull, term_ctr(CID_SCon, STAT_OFF + 149), 32ull, term_ctr(CID_SCon, STAT_OFF + 151), 62ull, term_ctr(CID_SCon, STAT_OFF + 153), 103ull, term_ctr(CID_SCon, STAT_OFF + 155), 110ull, term_ctr(CID_SCon, STAT_OFF + 157), 111ull, term_ctr(CID_SCon, STAT_OFF + 159), 112ull, term_ctr(CID_SCon, STAT_OFF + 161), 124ull, term_ctr(CID_SCon, STAT_OFF + 163), 108ull, term_ctr(CID_SCon, STAT_OFF + 165), 98ull, term_ctr(CID_SCon, STAT_OFF + 167), 100ull, term_ctr(CID_SCon, STAT_OFF + 169), 124ull, term_ctr(CID_SCon, STAT_OFF + 171), 112ull, term_ctr(CID_SCon, STAT_OFF + 173), 117ull, term_ctr(CID_SCon, STAT_OFF + 175), 100ull, term_ctr(CID_SCon, STAT_OFF + 177), 124ull, term_ctr(CID_SCon, STAT_OFF + 179), 112ull, term_ctr(CID_SCon, STAT_OFF + 181), 97ull, term_ctr(CID_SCon, STAT_OFF + 183), 109ull, term_ctr(CID_SCon, STAT_OFF + 185), 124ull, term_ctr(CID_SCon, STAT_OFF + 187), 100ull, term_ctr(CID_SCon, STAT_OFF + 189), 100ull, term_ctr(CID_SCon, STAT_OFF + 191), 97ull, term_ctr(CID_SCon, STAT_OFF + 193), 124ull, term_ctr(CID_SCon, STAT_OFF + 195), 110ull, term_ctr(CID_SCon, STAT_OFF + 197), 119ull, term_ctr(CID_SCon, STAT_OFF + 199), 111ull, term_ctr(CID_SCon, STAT_OFF + 201), 100ull, term_ctr(CID_SCon, STAT_OFF + 203), 124ull, term_ctr(CID_SCon, STAT_OFF + 205), 112ull, term_ctr(CID_SCon, STAT_OFF + 207), 117ull, term_ctr(CID_SCon, STAT_OFF + 209), 60ull, term_ctr(CID_SCon, STAT_OFF + 211), 32ull, term_ctr(CID_SCon, STAT_OFF + 213), 62ull, term_ctr(CID_SCon, STAT_OFF + 215), 100ull, term_ctr(CID_SCon, STAT_OFF + 217), 110ull, term_ctr(CID_SCon, STAT_OFF + 219), 117ull, term_ctr(CID_SCon, STAT_OFF + 221), 111ull, term_ctr(CID_SCon, STAT_OFF + 223), 98ull, term_ctr(CID_SCon, STAT_OFF + 225), 124ull, term_ctr(CID_SCon, STAT_OFF + 227), 117ull, term_ctr(CID_SCon, STAT_OFF + 229), 112ull, term_ctr(CID_SCon, STAT_OFF + 231), 103ull, term_ctr(CID_SCon, STAT_OFF + 233), 124ull, term_ctr(CID_SCon, STAT_OFF + 235), 121ull, term_ctr(CID_SCon, STAT_OFF + 237), 110ull, term_ctr(CID_SCon, STAT_OFF + 239), 97ull, term_ctr(CID_SCon, STAT_OFF + 241), 109ull, term_ctr(CID_SCon, STAT_OFF + 243), 124ull, term_ctr(CID_SCon, STAT_OFF + 245), 101ull, term_ctr(CID_SCon, STAT_OFF + 247), 110ull, term_ctr(CID_SCon, STAT_OFF + 249), 111ull, term_ctr(CID_SCon, STAT_OFF + 251), 60ull, term_ctr(CID_SCon, STAT_OFF + 253), 32ull, term_ctr(CID_SCon, STAT_OFF + 255), 104ull, term_ctr(CID_SCon, STAT_OFF + 257), 99ull, term_ctr(CID_SCon, STAT_OFF + 259), 110ull, term_ctr(CID_SCon, STAT_OFF + 261), 101ull, term_ctr(CID_SCon, STAT_OFF + 263), 98ull, term_ctr(CID_SCon, STAT_OFF + 265), 32ull, term_ctr(CID_SCon, STAT_OFF + 267), 58ull, term_ctr(CID_SCon, STAT_OFF + 269), 101ull, term_ctr(CID_SCon, STAT_OFF + 271), 103ull, term_ctr(CID_SCon, STAT_OFF + 273), 97ull, term_ctr(CID_SCon, STAT_OFF + 275), 115ull, term_ctr(CID_SCon, STAT_OFF + 277), 117ull, term_ctr(CID_SCon, STAT_OFF + 279) };

INLINE Term spin_0(Env e, THR Term* o, u32 r0, u32 r1, u32 r2) {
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

INLINE Term spin_1(Env e, THR Term* o, u32 r0, u32 r1) {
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
    if (spin_0(e, _o_0, U32_BIN((((u64)_x_0 << 0) | ((u64)_x_1 << 1) | ((u64)_x_2 << 2) | ((u64)_x_3 << 3) | ((u64)_x_4 << 4) | ((u64)_x_5 << 5) | ((u64)_x_6 << 6) | ((u64)_x_7 << 7) | ((u64)_x_8 << 8) | ((u64)_x_9 << 9) | ((u64)_x_10 << 10) | ((u64)_x_11 << 11) | ((u64)_x_12 << 12) | ((u64)_x_13 << 13) | ((u64)_x_14 << 14) | ((u64)_x_15 << 15) | ((u64)_x_16 << 16) | ((u64)_x_17 << 17) | ((u64)_x_18 << 18) | ((u64)_x_19 << 19) | ((u64)_x_20 << 20) | ((u64)_x_21 << 21) | ((u64)_x_22 << 22) | ((u64)_x_23 << 23) | ((u64)_x_24 << 24) | ((u64)_x_25 << 25) | ((u64)_x_26 << 26) | ((u64)_x_27 << 27) | ((u64)_x_28 << 28) | ((u64)_x_29 << 29) | ((u64)_x_30 << 30) | ((u64)_x_31 << 31)), <, (((u64)_y_0 << 0) | ((u64)_y_1 << 1) | ((u64)_y_2 << 2) | ((u64)_y_3 << 3) | ((u64)_y_4 << 4) | ((u64)_y_5 << 5) | ((u64)_y_6 << 6) | ((u64)_y_7 << 7) | ((u64)_y_8 << 8) | ((u64)_y_9 << 9) | ((u64)_y_10 << 10) | ((u64)_y_11 << 11) | ((u64)_y_12 << 12) | ((u64)_y_13 << 13) | ((u64)_y_14 << 14) | ((u64)_y_15 << 15) | ((u64)_y_16 << 16) | ((u64)_y_17 << 17) | ((u64)_y_18 << 18) | ((u64)_y_19 << 19) | ((u64)_y_20 << 20) | ((u64)_y_21 << 21) | ((u64)_y_22 << 22) | ((u64)_y_23 << 23) | ((u64)_y_24 << 24) | ((u64)_y_25 << 25) | ((u64)_y_26 << 26) | ((u64)_y_27 << 27) | ((u64)_y_28 << 28) | ((u64)_y_29 << 29) | ((u64)_y_30 << 30) | ((u64)_y_31 << 31))), (((u64)_x_0 << 0) | ((u64)_x_1 << 1) | ((u64)_x_2 << 2) | ((u64)_x_3 << 3) | ((u64)_x_4 << 4) | ((u64)_x_5 << 5) | ((u64)_x_6 << 6) | ((u64)_x_7 << 7) | ((u64)_x_8 << 8) | ((u64)_x_9 << 9) | ((u64)_x_10 << 10) | ((u64)_x_11 << 11) | ((u64)_x_12 << 12) | ((u64)_x_13 << 13) | ((u64)_x_14 << 14) | ((u64)_x_15 << 15) | ((u64)_x_16 << 16) | ((u64)_x_17 << 17) | ((u64)_x_18 << 18) | ((u64)_x_19 << 19) | ((u64)_x_20 << 20) | ((u64)_x_21 << 21) | ((u64)_x_22 << 22) | ((u64)_x_23 << 23) | ((u64)_x_24 << 24) | ((u64)_x_25 << 25) | ((u64)_x_26 << 26) | ((u64)_x_27 << 27) | ((u64)_x_28 << 28) | ((u64)_x_29 << 29) | ((u64)_x_30 << 30) | ((u64)_x_31 << 31)), (((u64)_y_0 << 0) | ((u64)_y_1 << 1) | ((u64)_y_2 << 2) | ((u64)_y_3 << 3) | ((u64)_y_4 << 4) | ((u64)_y_5 << 5) | ((u64)_y_6 << 6) | ((u64)_y_7 << 7) | ((u64)_y_8 << 8) | ((u64)_y_9 << 9) | ((u64)_y_10 << 10) | ((u64)_y_11 << 11) | ((u64)_y_12 << 12) | ((u64)_y_13 << 13) | ((u64)_y_14 << 14) | ((u64)_y_15 << 15) | ((u64)_y_16 << 16) | ((u64)_y_17 << 17) | ((u64)_y_18 << 18) | ((u64)_y_19 << 19) | ((u64)_y_20 << 20) | ((u64)_y_21 << 21) | ((u64)_y_22 << 22) | ((u64)_y_23 << 23) | ((u64)_y_24 << 24) | ((u64)_y_25 << 25) | ((u64)_y_26 << 26) | ((u64)_y_27 << 27) | ((u64)_y_28 << 28) | ((u64)_y_29 << 29) | ((u64)_y_30 << 30) | ((u64)_y_31 << 31))) == 0) {
      return 0;
    }
    o[0] = (u32)_o_0[0];
  break;
  }
  return 1;
}

INLINE Term spin_2(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _a_1 = r0;
  Term _b_1 = r1;
  WL_SPIN
    if (term_aux(_a_1) == CID_______Telomare_PRun) {
      if (term_aux(_b_1) == CID_______Telomare_PRun) {
        o[0] = term_pak(CID_______Telomare_PRun, 0);
      } else {
        u64 _nd_1 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_1 + 0] = term_pak(CID_______Telomare_PRun, 0);
        e.mem[_nd_1 + 1] = _b_1;
        o[0] = term_ctr(CID_______Telomare_PWalk2, _nd_1);
      }
    } else {
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = _a_1;
      e.mem[_nd_2 + 1] = _b_1;
      o[0] = term_ctr(CID_______Telomare_PWalk2, _nd_2);
    }
  break;
  }
  return 1;
}

INLINE Term spin_3(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _r_0 = r0;
  Term _x_1 = r1;
  WL_SPIN
    if (term_aux(_r_0) == CID_______Telomare_PEnd) {
      o[0] = _x_1;
    } else if (term_aux(_r_0) == CID_______Telomare_PL) {
      Term _fb_1[1];
      u64 _sp_1 = ctr_take(e, _r_0, 1, _fb_1);
      Term _f_1 = _fb_1[0];
      u64 _nd_1 = _sp_1 >= HEAP_OFF ? _sp_1 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = rfc_seal(e, _f_1);
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_PL, _nd_1));
      e.mem[_nd_2 + 1] = rfc_seal(e, _x_1);
      o[0] = term_ctr(CID_______Telomare_On, _nd_2);
    } else {
      Term _fb_2[1];
      u64 _sp_2 = ctr_take(e, _r_0, 1, _fb_2);
      Term _f_2 = _fb_2[0];
      u64 _nd_3 = _sp_2 >= HEAP_OFF ? _sp_2 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_3 + 0] = rfc_seal(e, _f_2);
      u64 _nd_4 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_4 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_PR, _nd_3));
      e.mem[_nd_4 + 1] = rfc_seal(e, _x_1);
      o[0] = term_ctr(CID_______Telomare_On, _nd_4);
    }
  break;
  }
  return 1;
}

INLINE Term spin_4(Env e, THR Term* o, u32 r0) {
  u32 wpoll = 0;
  u32 _a_2 = r0;
  WL_SPIN
    Term _o_0[1];
    if (spin_1(e, _o_0, 65536ull, U32_BIN(_a_2, *, 2ull)) == 0) {
      return 0;
    }
    o[0] = (u32)_o_0[0];
  break;
  }
  return 1;
}

INLINE Term spin_5(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _a_2 = r0;
  WL_SPIN
    if (term_aux(_a_2) == CID_______Telomare_PRun) {
      o[0] = term_pak(CID_______Telomare_PRun, 0);
    } else if (term_aux(_a_2) == CID_______Telomare_PWalk1) {
      u64 _sp_0 = term_loc(_a_2);
      Term _f_0 = e.mem[_sp_0 + 0];
      u64 _nd_0 = _sp_0;
      e.mem[_nd_0 + 0] = _f_0;
      u64 _nd_1 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = term_ctr(CID_______Telomare_PWalk1, _nd_0);
      o[0] = term_ctr(CID_______Telomare_PWalk1, _nd_1);
    } else if (term_aux(_a_2) == CID_______Telomare_PWalk2) {
      u64 _sp_1 = term_loc(_a_2);
      Term _f_1 = e.mem[_sp_1 + 0];
      Term _f_2 = e.mem[_sp_1 + 1];
      u64 _nd_2 = _sp_1;
      e.mem[_nd_2 + 0] = _f_1;
      e.mem[_nd_2 + 1] = _f_2;
      u64 _nd_3 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_3 + 0] = term_ctr(CID_______Telomare_PWalk2, _nd_2);
      o[0] = term_ctr(CID_______Telomare_PWalk1, _nd_3);
    } else {
      u64 _sp_2 = term_loc(_a_2);
      Term _f_3 = e.mem[_sp_2 + 0];
      Term _f_4 = e.mem[_sp_2 + 1];
      u64 _nd_4 = _sp_2;
      e.mem[_nd_4 + 0] = _f_3;
      e.mem[_nd_4 + 1] = _f_4;
      u64 _nd_5 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_5 + 0] = term_ctr(CID_______Telomare_PFork, _nd_4);
      o[0] = term_ctr(CID_______Telomare_PWalk1, _nd_5);
    }
  break;
  }
  return 1;
}

INLINE Term spin_6(Env e, THR Term* o, u32 r0, u32 r1) {
  u32 wpoll = 0;
  u32 _a_2 = r0;
  u32 _b_2 = r1;
  WL_SPIN
    Term _o_0[1];
    if (spin_1(e, _o_0, 65536ull, U32_BIN(_a_2, +, _b_2)) == 0) {
      return 0;
    }
    o[0] = (u32)_o_0[0];
  break;
  }
  return 1;
}

INLINE Term spin_7(Env e, THR Term* o, u32 r0) {
  u32 wpoll = 0;
  u32 _w_0 = r0;
  WL_SPIN
    o[0] = U32_BIN(4096ull, <=, _w_0);
  break;
  }
  return 1;
}

INLINE Term spin_8(Env e, THR Term* o, u32 r0, u32 r1, Term r2, Term r3) {
  u32 wpoll = 0;
  u32 _hp_0 = r0;
  u32 _hq_0 = r1;
  Term _a_3 = r2;
  Term _b_3 = r3;
  WL_SPIN
    if (_hp_0 == 1) {
      if (_hq_0 == 1) {
        u64 _nd_0 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_0 + 0] = _a_3;
        e.mem[_nd_0 + 1] = _b_3;
        o[0] = term_ctr(CID_______Telomare_PFork, _nd_0);
      } else {
        Term _o_5[1];
        if (spin_2(e, _o_5, _a_3, _b_3) == 0) {
          return 0;
        }
        o[0] = _o_5[0];
      }
    } else {
      if (_hq_0 == 1) {
        Term _o_6[1];
        if (spin_2(e, _o_6, _a_3, _b_3) == 0) {
          return 0;
        }
        o[0] = _o_6[0];
      } else {
        Term _o_7[1];
        if (spin_2(e, _o_7, _a_3, _b_3) == 0) {
          return 0;
        }
        o[0] = _o_7[0];
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_9(Env e, THR Term* o, u32 r0) {
  u32 wpoll = 0;
  u32 _w_0 = r0;
  WL_SPIN
    o[0] = U32_BIN(65536ull, <=, _w_0);
  break;
  }
  return 1;
}

INLINE Term spin_10(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _d_1 = r0;
  WL_SPIN
    if (term_aux(_d_1) == CID__________Spec_Atom) {
      o[0] = term_pak(CID__________Spec_Atom, 0);
    } else {
      Term _fb_0[2];
      u64 _sp_1 = ctr_take(e, _d_1, 2, _fb_0);
      Term _f_1 = _fb_0[0];
      Term _f_2 = _fb_0[1];
      term_sink(e, _f_2);
      o[0] = _f_1;
      spare_free(e, cls_fit(2), _sp_1);
    }
  break;
  }
  return 1;
}

INLINE Term spin_11(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _d_2 = r0;
  WL_SPIN
    if (term_aux(_d_2) == CID__________Spec_Atom) {
      o[0] = term_pak(CID__________Spec_Atom, 0);
    } else {
      Term _fb_1[2];
      u64 _sp_3 = ctr_take(e, _d_2, 2, _fb_1);
      Term _f_4 = _fb_1[0];
      Term _f_5 = _fb_1[1];
      term_sink(e, _f_4);
      o[0] = _f_5;
      spare_free(e, cls_fit(2), _sp_3);
    }
  break;
  }
  return 1;
}

INLINE Term spin_12(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  WL_SPIN
    if (term_aux(_p_0) == CID_______Telomare_PEnd) {
      o[0] = 1;
    } else if (term_aux(_p_0) == CID_______Telomare_PL) {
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

INLINE Term spin_13(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  WL_SPIN
    if (term_aux(_p_0) == CID_______Telomare_PEnd) {
      o[0] = 3;
      o[1] = term_ctr(CID_______Telomare_Get, STAT_OFF + 0);
    } else if (term_aux(_p_0) == CID_______Telomare_PL) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _p_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, _f_0);
      o[0] = 0;
      o[1] = term_ctr(CID_______Telomare_Get, _nd_0);
    } else {
      Term _fb_1[1];
      u64 _sp_1 = ctr_take(e, _p_0, 1, _fb_1);
      Term _f_1 = _fb_1[0];
      u64 _nd_1 = _sp_1 >= HEAP_OFF ? _sp_1 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = rfc_seal(e, _f_1);
      o[0] = 1;
      o[1] = term_ctr(CID_______Telomare_Get, _nd_1);
    }
  break;
  }
  return 1;
}

INLINE Term spin_14(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _p_1 = r0;
  Term _x_0 = r1;
  WL_SPIN
    if (term_aux(_p_1) == CID_______Telomare_PEnd) {
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = rfc_seal(e, term_pak(CID_______Telomare_PEnd, 0));
      e.mem[_nd_2 + 1] = rfc_seal(e, _x_0);
      o[0] = 3;
      o[1] = term_ctr(CID_______Telomare_On, _nd_2);
    } else if (term_aux(_p_1) == CID_______Telomare_PL) {
      Term _fb_2[1];
      u64 _sp_2 = ctr_take(e, _p_1, 1, _fb_2);
      Term _f_2 = _fb_2[0];
      Term _v_0 = 0;
      Term _o_1[1];
      if (spin_3(e, _o_1, _f_2, _x_0) == 0) {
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
      if (spin_3(e, _o_2, _f_3, _x_0) == 0) {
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

INLINE Term spin_15(Env e, THR Term* o) {
  u32 wpoll = 0;
  WL_SPIN
    o[0] = 1ull;
    o[1] = term_pak(CID_______Telomare_PRun, 0);
  break;
  }
  return 1;
}

INLINE Term spin_16(Env e, THR Term* o, u32 r0, Term r1) {
  u32 wpoll = 0;
  u32 _a_0 = r0;
  Term _a_1 = r1;
  WL_SPIN
    u32 _v_0 = 0;
    Term _o_2[1];
    if (spin_6(e, _o_2, 1ull, _a_0) == 0) {
      return 0;
    }
    _v_0 = (u32)_o_2[0];
    Term _v_1 = 0;
    Term _o_3[1];
    if (spin_5(e, _o_3, _a_1) == 0) {
      return 0;
    }
    _v_1 = _o_3[0];
    o[0] = _v_0;
    o[1] = _v_1;
  break;
  }
  return 1;
}

INLINE Term spin_17(Env e, THR Term* o, u32 r0, Term r1, u32 r2, Term r3) {
  u32 wpoll = 0;
  u32 _a_2 = r0;
  Term _a_3 = r1;
  u32 _b_0 = r2;
  Term _b_1 = r3;
  WL_SPIN
    u32 _v_2 = 0;
    Term _o_5[1];
    if (spin_6(e, _o_5, _a_2, _b_0) == 0) {
      return 0;
    }
    _v_2 = (u32)_o_5[0];
    Term _v_3 = 0;
    Term _o_6[1];
    if (spin_2(e, _o_6, _a_3, _b_1) == 0) {
      return 0;
    }
    _v_3 = _o_6[0];
    o[0] = _v_2;
    o[1] = _v_3;
  break;
  }
  return 1;
}

INLINE Term spin_18(Env e, THR Term* o, u32 r0, Term r1, u32 r2, Term r3) {
  u32 wpoll = 0;
  u32 _a_4 = r0;
  Term _a_5 = r1;
  u32 _b_2 = r2;
  Term _b_3 = r3;
  WL_SPIN
    u32 _v_4 = 0;
    u32 _v_5 = 0;
    Term _o_8[1];
    if (spin_6(e, _o_8, _a_4, _b_2) == 0) {
      return 0;
    }
    _v_5 = (u32)_o_8[0];
    Term _o_9[1];
    if (spin_6(e, _o_9, 1ull, _v_5) == 0) {
      return 0;
    }
    _v_4 = (u32)_o_9[0];
    Term _v_6 = 0;
    u32 _v_7 = 0;
    Term _o_10[1];
    if (spin_9(e, _o_10, _a_4) == 0) {
      return 0;
    }
    _v_7 = (u32)_o_10[0];
    u32 _v_8 = 0;
    Term _o_11[1];
    if (spin_9(e, _o_11, _b_2) == 0) {
      return 0;
    }
    _v_8 = (u32)_o_11[0];
    Term _o_12[1];
    if (spin_8(e, _o_12, _v_7, _v_8, _a_5, _b_3) == 0) {
      return 0;
    }
    _v_6 = _o_12[0];
    o[0] = _v_4;
    o[1] = _v_6;
  break;
  }
  return 1;
}

INLINE Term spin_19(Env e, THR Term* o, u32 r0, Term r1, u32 r2, Term r3) {
  u32 wpoll = 0;
  u32 _a_6 = r0;
  Term _a_7 = r1;
  u32 _b_4 = r2;
  Term _b_5 = r3;
  WL_SPIN
    u32 _v_9 = 0;
    u32 _v_10 = 0;
    Term _o_14[1];
    if (spin_6(e, _o_14, _a_6, _b_4) == 0) {
      return 0;
    }
    _v_10 = (u32)_o_14[0];
    Term _o_15[1];
    if (spin_6(e, _o_15, 1ull, _v_10) == 0) {
      return 0;
    }
    _v_9 = (u32)_o_15[0];
    Term _v_11 = 0;
    u32 _v_12 = 0;
    Term _o_16[1];
    if (spin_7(e, _o_16, _a_6) == 0) {
      return 0;
    }
    _v_12 = (u32)_o_16[0];
    u32 _v_13 = 0;
    Term _o_17[1];
    if (spin_7(e, _o_17, _b_4) == 0) {
      return 0;
    }
    _v_13 = (u32)_o_17[0];
    Term _o_18[1];
    if (spin_8(e, _o_18, _v_12, _v_13, _a_7, _b_5) == 0) {
      return 0;
    }
    _v_11 = _o_18[0];
    o[0] = _v_9;
    o[1] = _v_11;
  break;
  }
  return 1;
}

INLINE Term spin_20(Env e, THR Term* o, u32 r0, Term r1) {
  u32 wpoll = 0;
  u32 _a_8 = r0;
  Term _a_9 = r1;
  WL_SPIN
    u32 _v_14 = 0;
    Term _o_28[1];
    if (spin_4(e, _o_28, _a_8) == 0) {
      return 0;
    }
    _v_14 = (u32)_o_28[0];
    Term _v_15 = 0;
    Term _o_29[1];
    if (spin_5(e, _o_29, _a_9) == 0) {
      return 0;
    }
    _v_15 = _o_29[0];
    o[0] = _v_14;
    o[1] = _v_15;
  break;
  }
  return 1;
}

INLINE Term spin_21(Env e, THR Term* o, u32 r0, Term r1) {
  u32 wpoll = 0;
  u32 _a_10 = r0;
  Term _a_11 = r1;
  WL_SPIN
    term_sink(e, _a_11);
    Term _o_31[1];
    if (spin_4(e, _o_31, _a_10) == 0) {
      return 0;
    }
    o[0] = (u32)_o_31[0];
  break;
  }
  return 1;
}

INLINE Term spin_22(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  Term _d_1 = r1;
  WL_SPIN
    if (term_aux(_p_0) == CID_______Telomare_PEnd) {
      o[0] = _d_1;
    } else if (term_aux(_p_0) == CID_______Telomare_PL) {
      u64 _sp_1 = term_peek(e.mem, _p_0);
      Term _f_2 = e.mem[_sp_1 + 0];
      Term _v_0 = 0;
      Term _o_0[1];
      if (spin_10(e, _o_0, _d_1) == 0) {
        return 0;
      }
      _v_0 = _o_0[0];
      r0 = _f_2;
      r1 = _v_0;
      _p_0 = r0;
      _d_1 = r1;
      WL_AGAIN(spin_22);
    } else {
      u64 _sp_2 = term_peek(e.mem, _p_0);
      Term _f_3 = e.mem[_sp_2 + 0];
      Term _v_1 = 0;
      Term _o_1[1];
      if (spin_11(e, _o_1, _d_1) == 0) {
        return 0;
      }
      _v_1 = _o_1[0];
      r0 = _f_3;
      r1 = _v_1;
      _p_0 = r0;
      _d_1 = r1;
      WL_AGAIN(spin_22);
    }
  break;
  }
  return 1;
}

INLINE Term spin_23(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _p_1 = r0;
  Term _d_5 = r1;
  WL_SPIN
    if (term_aux(_p_1) == CID_______Telomare_PEnd) {
      if (term_aux(_d_5) == CID__________Spec_Atom) {
        o[0] = 0;
      } else {
        u64 _sp_28 = term_peek(e.mem, _d_5);
        Term _f_82 = e.mem[_sp_28 + 0];
        Term _f_83 = e.mem[_sp_28 + 1];
        o[0] = 1;
      }
    } else if (term_aux(_p_1) == CID_______Telomare_PL) {
      u64 _sp_29 = term_peek(e.mem, _p_1);
      Term _f_84 = e.mem[_sp_29 + 0];
      if (term_aux(_d_5) == CID__________Spec_Atom) {
        o[0] = 0;
      } else {
        u64 _sp_30 = term_peek(e.mem, _d_5);
        Term _f_85 = e.mem[_sp_30 + 0];
        Term _f_86 = e.mem[_sp_30 + 1];
        r0 = _f_84;
        r1 = _f_85;
        _p_1 = r0;
        _d_5 = r1;
        WL_AGAIN(spin_23);
      }
    } else {
      u64 _sp_31 = term_peek(e.mem, _p_1);
      Term _f_87 = e.mem[_sp_31 + 0];
      if (term_aux(_d_5) == CID__________Spec_Atom) {
        o[0] = 0;
      } else {
        u64 _sp_32 = term_peek(e.mem, _d_5);
        Term _f_88 = e.mem[_sp_32 + 0];
        Term _f_89 = e.mem[_sp_32 + 1];
        r0 = _f_87;
        r1 = _f_89;
        _p_1 = r0;
        _d_5 = r1;
        WL_AGAIN(spin_23);
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_24(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _d_7 = r0;
  WL_SPIN
    if (term_aux(_d_7) == CID__________Spec_Atom) {
      o[0] = 0;
    } else {
      Term _fb_6[2];
      u64 _sp_35 = ctr_take(e, _d_7, 2, _fb_6);
      Term _f_95 = _fb_6[0];
      Term _f_96 = _fb_6[1];
      term_sink(e, _f_95);
      term_sink(e, _f_96);
      o[0] = 1;
      spare_free(e, cls_fit(2), _sp_35);
    }
  break;
  }
  return 1;
}

INLINE Term spin_25(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _l_0 = r0;
  Term _l_1 = r1;
  WL_SPIN
    o[0] = _l_0;
  break;
  }
  return 1;
}

INLINE Term spin_26(Env e, THR Term* o, Term r0, Term r1) {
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

INLINE Term spin_27(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  WL_SPIN
    if (term_aux(_p_0) == CID_______Telomare_PEnd) {
      o[0] = 0;
      o[1] = term_pak(CID_______Telomare_PEnd, 0);
      o[2] = 0;
    } else if (term_aux(_p_0) == CID_______Telomare_PL) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _p_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, _f_0);
      u64 _nd_1 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_PL, _nd_0));
      u64 _nd_2 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_2 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_Get, _nd_1));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Rep, _nd_2);
      o[2] = 0;
    } else {
      Term _fb_1[1];
      u64 _sp_1 = ctr_take(e, _p_0, 1, _fb_1);
      Term _f_1 = _fb_1[0];
      u64 _nd_3 = _sp_1 >= HEAP_OFF ? _sp_1 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_3 + 0] = rfc_seal(e, _f_1);
      u64 _nd_4 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_4 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_PR, _nd_3));
      u64 _nd_5 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_5 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_Get, _nd_4));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Rep, _nd_5);
      o[2] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_28(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
  u32 wpoll = 0;
  u32 _s_0 = r0;
  Term _s_1 = r1;
  Term _s_2 = r2;
  WL_SPIN
    if (_s_0 == 0) {
      Term _o_0[1];
      if (spin_12(e, _o_0, _s_1) == 0) {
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

INLINE Term spin_29(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
  u32 wpoll = 0;
  u32 _s_3 = r0;
  Term _s_4 = r1;
  Term _s_5 = r2;
  WL_SPIN
    if (_s_3 == 0) {
      u64 _nd_0 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, _s_4);
      o[0] = term_ctr(CID_______Telomare_Get, _nd_0);
    } else if (_s_3 == 1) {
      o[0] = term_pak(CID_______Telomare_Zap, 0);
    } else if (_s_3 == 2) {
      u64 _nd_1 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_1 + 0] = rfc_seal(e, _s_4);
      e.mem[_nd_1 + 1] = rfc_seal(e, _s_5);
      o[0] = term_ctr(CID_______Telomare_On, _nd_1);
    } else if (_s_3 == 3) {
      u64 _nd_2 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_2 + 0] = rfc_seal(e, _s_4);
      o[0] = term_ctr(CID_______Telomare_Opt, _nd_2);
    } else if (_s_3 == 4) {
      u64 _nd_3 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_3 + 0] = rfc_seal(e, _s_4);
      o[0] = term_ctr(CID_______Telomare_Opn, _nd_3);
    } else if (_s_3 == 5) {
      u64 _nd_4 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_4 + 0] = rfc_seal(e, _s_5);
      u64 _nd_5 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_5 + 0] = rfc_seal(e, _s_4);
      e.mem[_nd_5 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_4));
      o[0] = term_ctr(CID_______Telomare_Sel, _nd_5);
    } else if (_s_3 == 6) {
      u64 _nd_6 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_6 + 0] = rfc_seal(e, _s_5);
      u64 _nd_7 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_7 + 0] = rfc_seal(e, _s_4);
      e.mem[_nd_7 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_6));
      o[0] = term_ctr(CID_______Telomare_Sel, _nd_7);
    } else if (_s_3 == 7) {
      u64 _nd_8 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_8 + 0] = rfc_seal(e, _s_5);
      u64 _nd_9 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_9 + 0] = rfc_seal(e, _s_4);
      e.mem[_nd_9 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_8));
      o[0] = term_ctr(CID_______Telomare_Tst, _nd_9);
    } else if (_s_3 == 8) {
      u64 _nd_10 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_10 + 0] = rfc_seal(e, _s_5);
      u64 _nd_11 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_11 + 0] = rfc_seal(e, _s_4);
      e.mem[_nd_11 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_10));
      o[0] = term_ctr(CID_______Telomare_Tst, _nd_11);
    } else {
      o[0] = _s_4;
    }
  break;
  }
  return 1;
}

INLINE Term spin_30(Env e, THR Term* o, u32 r0, u32 r1, Term r2, Term r3) {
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
        o[1] = term_ctr(CID_______Telomare_Alt, _nd_12);
        o[2] = 0;
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_31(Env e, THR Term* o, Term r0, u32 r1, Term r2, Term r3) {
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
      e.mem[_nd_1 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Get, _nd_0));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Sel, _nd_1);
      o[2] = 0;
    } else if (_b_3 == 1) {
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_2 + 1] = rfc_seal(e, term_pak(CID_______Telomare_Zap, 0));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Sel, _nd_2);
      o[2] = 0;
    } else if (_b_3 == 2) {
      u64 _nd_3 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_3 + 0] = rfc_seal(e, _b_4);
      e.mem[_nd_3 + 1] = rfc_seal(e, _b_5);
      u64 _nd_4 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_4 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_4 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_On, _nd_3));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Sel, _nd_4);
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
      e.mem[_nd_6 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_5));
      u64 _nd_7 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_7 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_7 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Sel, _nd_6));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Sel, _nd_7);
      o[2] = 0;
    } else if (_b_3 == 6) {
      u64 _nd_8 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_8 + 0] = rfc_seal(e, _b_5);
      u64 _nd_9 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_9 + 0] = rfc_seal(e, _b_4);
      e.mem[_nd_9 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_8));
      u64 _nd_10 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_10 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_10 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Sel, _nd_9));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Sel, _nd_10);
      o[2] = 0;
    } else if (_b_3 == 7) {
      u64 _nd_11 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_11 + 0] = rfc_seal(e, _b_5);
      u64 _nd_12 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_12 + 0] = rfc_seal(e, _b_4);
      e.mem[_nd_12 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_11));
      u64 _nd_13 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_13 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_13 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Tst, _nd_12));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Sel, _nd_13);
      o[2] = 0;
    } else if (_b_3 == 8) {
      u64 _nd_14 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_14 + 0] = rfc_seal(e, _b_5);
      u64 _nd_15 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_15 + 0] = rfc_seal(e, _b_4);
      e.mem[_nd_15 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_14));
      u64 _nd_16 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_16 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_16 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Tst, _nd_15));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Sel, _nd_16);
      o[2] = 0;
    } else {
      u64 _nd_17 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_17 + 0] = rfc_seal(e, _p_0);
      e.mem[_nd_17 + 1] = rfc_seal(e, _b_4);
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Sel, _nd_17);
      o[2] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_32(Env e, THR Term* o, Term r0, u32 r1, Term r2, Term r3) {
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
      e.mem[_nd_19 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Get, _nd_18));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Tst, _nd_19);
      o[2] = 0;
    } else if (_b_6 == 1) {
      u64 _nd_20 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_20 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_20 + 1] = rfc_seal(e, term_pak(CID_______Telomare_Zap, 0));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Tst, _nd_20);
      o[2] = 0;
    } else if (_b_6 == 2) {
      u64 _nd_21 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_21 + 0] = rfc_seal(e, _b_7);
      e.mem[_nd_21 + 1] = rfc_seal(e, _b_8);
      u64 _nd_22 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_22 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_22 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_On, _nd_21));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Tst, _nd_22);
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
      e.mem[_nd_24 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_23));
      u64 _nd_25 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_25 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_25 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Sel, _nd_24));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Tst, _nd_25);
      o[2] = 0;
    } else if (_b_6 == 6) {
      u64 _nd_26 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_26 + 0] = rfc_seal(e, _b_8);
      u64 _nd_27 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_27 + 0] = rfc_seal(e, _b_7);
      e.mem[_nd_27 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_26));
      u64 _nd_28 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_28 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_28 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Sel, _nd_27));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Tst, _nd_28);
      o[2] = 0;
    } else if (_b_6 == 7) {
      u64 _nd_29 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_29 + 0] = rfc_seal(e, _b_8);
      u64 _nd_30 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_30 + 0] = rfc_seal(e, _b_7);
      e.mem[_nd_30 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_29));
      u64 _nd_31 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_31 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_31 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Tst, _nd_30));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Tst, _nd_31);
      o[2] = 0;
    } else if (_b_6 == 8) {
      u64 _nd_32 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_32 + 0] = rfc_seal(e, _b_8);
      u64 _nd_33 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_33 + 0] = rfc_seal(e, _b_7);
      e.mem[_nd_33 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_32));
      u64 _nd_34 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_34 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_34 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Tst, _nd_33));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Tst, _nd_34);
      o[2] = 0;
    } else {
      u64 _nd_35 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_35 + 0] = rfc_seal(e, _tc_0);
      e.mem[_nd_35 + 1] = rfc_seal(e, _b_7);
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Tst, _nd_35);
      o[2] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_33(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
  u32 wpoll = 0;
  u32 _s_0 = r0;
  Term _s_1 = r1;
  Term _s_2 = r2;
  WL_SPIN
    if (_s_0 == 0) {
      Term _o_0[2];
      if (spin_13(e, _o_0, _s_1) == 0) {
        return 0;
      }
      o[0] = (u32)_o_0[0];
      o[1] = _o_0[1];
    } else if (_s_0 == 1) {
      o[0] = 2;
      o[1] = 0;
    } else if (_s_0 == 2) {
      Term _o_1[2];
      if (spin_14(e, _o_1, _s_1, _s_2) == 0) {
        return 0;
      }
      o[0] = (u32)_o_1[0];
      o[1] = _o_1[1];
    } else if (_s_0 == 3) {
      u64 _nd_0 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, _s_1);
      o[0] = 3;
      o[1] = term_ctr(CID_______Telomare_Opt, _nd_0);
    } else if (_s_0 == 4) {
      u64 _nd_1 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = rfc_seal(e, _s_1);
      o[0] = 3;
      o[1] = term_ctr(CID_______Telomare_Opn, _nd_1);
    } else if (_s_0 == 5) {
      u64 _nd_2 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_2 + 0] = rfc_seal(e, _s_2);
      u64 _nd_3 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_3 + 0] = rfc_seal(e, _s_1);
      e.mem[_nd_3 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_2));
      o[0] = 3;
      o[1] = term_ctr(CID_______Telomare_Sel, _nd_3);
    } else if (_s_0 == 6) {
      u64 _nd_4 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_4 + 0] = rfc_seal(e, _s_2);
      u64 _nd_5 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_5 + 0] = rfc_seal(e, _s_1);
      e.mem[_nd_5 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_4));
      o[0] = 3;
      o[1] = term_ctr(CID_______Telomare_Sel, _nd_5);
    } else if (_s_0 == 7) {
      u64 _nd_6 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_6 + 0] = rfc_seal(e, _s_2);
      u64 _nd_7 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_7 + 0] = rfc_seal(e, _s_1);
      e.mem[_nd_7 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_6));
      o[0] = 3;
      o[1] = term_ctr(CID_______Telomare_Tst, _nd_7);
    } else if (_s_0 == 8) {
      u64 _nd_8 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_8 + 0] = rfc_seal(e, _s_2);
      u64 _nd_9 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_9 + 0] = rfc_seal(e, _s_1);
      e.mem[_nd_9 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_8));
      o[0] = 3;
      o[1] = term_ctr(CID_______Telomare_Tst, _nd_9);
    } else {
      o[0] = 3;
      o[1] = _s_1;
    }
  break;
  }
  return 1;
}

INLINE Term spin_34(Env e, THR Term* o, u32 r0, Term r1, u32 r2, Term r3) {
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
        o[1] = term_ctr(CID_______Telomare_PL, STAT_OFF + 0);
        o[2] = term_ctr(CID_______Telomare_Dup, _nd_10);
      } else if (_b_3 == 1) {
        u64 _nd_11 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_11 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_11 + 1] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_______Telomare_Par, _nd_11);
        o[2] = 0;
      } else if (_b_3 == 2) {
        u64 _nd_12 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_12 + 0] = rfc_seal(e, _a_4);
        o[0] = 2;
        o[1] = term_ctr(CID_______Telomare_PL, STAT_OFF + 0);
        o[2] = term_ctr(CID_______Telomare_KR, _nd_12);
      } else {
        u64 _nd_13 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_13 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_PL, STAT_OFF + 0));
        e.mem[_nd_13 + 1] = rfc_seal(e, _a_4);
        u64 _nd_14 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_14 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_On, _nd_13));
        e.mem[_nd_14 + 1] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_______Telomare_Dup, _nd_14);
        o[2] = 0;
      }
    } else if (_a_3 == 1) {
      if (_b_3 == 0) {
        u64 _nd_15 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_15 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_15 + 1] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_______Telomare_Swp, _nd_15);
        o[2] = 0;
      } else if (_b_3 == 1) {
        u64 _nd_16 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_16 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_16 + 1] = rfc_seal(e, _b_4);
        o[0] = 2;
        o[1] = term_ctr(CID_______Telomare_PR, STAT_OFF + 0);
        o[2] = term_ctr(CID_______Telomare_Dup, _nd_16);
      } else if (_b_3 == 2) {
        u64 _nd_17 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_17 + 0] = rfc_seal(e, _a_4);
        o[0] = 2;
        o[1] = term_ctr(CID_______Telomare_PR, STAT_OFF + 0);
        o[2] = term_ctr(CID_______Telomare_KR, _nd_17);
      } else {
        u64 _nd_18 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_18 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_PR, STAT_OFF + 0));
        e.mem[_nd_18 + 1] = rfc_seal(e, _a_4);
        u64 _nd_19 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_19 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_On, _nd_18));
        e.mem[_nd_19 + 1] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_______Telomare_Dup, _nd_19);
        o[2] = 0;
      }
    } else if (_a_3 == 2) {
      if (_b_3 == 0) {
        u64 _nd_20 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_20 + 0] = rfc_seal(e, _b_4);
        o[0] = 2;
        o[1] = term_ctr(CID_______Telomare_PL, STAT_OFF + 0);
        o[2] = term_ctr(CID_______Telomare_KL, _nd_20);
      } else if (_b_3 == 1) {
        u64 _nd_21 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_21 + 0] = rfc_seal(e, _b_4);
        o[0] = 2;
        o[1] = term_ctr(CID_______Telomare_PR, STAT_OFF + 0);
        o[2] = term_ctr(CID_______Telomare_KL, _nd_21);
      } else if (_b_3 == 2) {
        o[0] = 9;
        o[1] = term_ctr(CID_______Telomare_KR, STAT_OFF + 1);
        o[2] = 0;
      } else {
        u64 _nd_22 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_22 + 0] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_______Telomare_KL, _nd_22);
        o[2] = 0;
      }
    } else {
      if (_b_3 == 0) {
        u64 _nd_23 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_23 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_PL, STAT_OFF + 0));
        e.mem[_nd_23 + 1] = rfc_seal(e, _b_4);
        u64 _nd_24 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_24 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_24 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_On, _nd_23));
        o[0] = 9;
        o[1] = term_ctr(CID_______Telomare_Dup, _nd_24);
        o[2] = 0;
      } else if (_b_3 == 1) {
        u64 _nd_25 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_25 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_PR, STAT_OFF + 0));
        e.mem[_nd_25 + 1] = rfc_seal(e, _b_4);
        u64 _nd_26 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_26 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_26 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_On, _nd_25));
        o[0] = 9;
        o[1] = term_ctr(CID_______Telomare_Dup, _nd_26);
        o[2] = 0;
      } else if (_b_3 == 2) {
        u64 _nd_27 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_27 + 0] = rfc_seal(e, _a_4);
        o[0] = 9;
        o[1] = term_ctr(CID_______Telomare_KR, _nd_27);
        o[2] = 0;
      } else {
        u64 _nd_28 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_28 + 0] = rfc_seal(e, _a_4);
        e.mem[_nd_28 + 1] = rfc_seal(e, _b_4);
        o[0] = 9;
        o[1] = term_ctr(CID_______Telomare_Dup, _nd_28);
        o[2] = 0;
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_35(Env e, THR Term* o, u32 r0, Term r1) {
  u32 wpoll = 0;
  u32 _a_0 = r0;
  Term _a_1 = r1;
  WL_SPIN
    o[0] = _a_1;
  break;
  }
  return 1;
}

INLINE Term spin_36(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _r_0 = r0;
  Term _f_0 = r1;
  WL_SPIN
    if (term_aux(_f_0) == CID_______Telomare_Zap) {
      o[0] = _r_0;
    } else if (term_aux(_f_0) == CID_______Telomare_Get) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _f_0, 1, _fb_0);
      Term _f_1 = _fb_0[0];
      term_sink(e, _f_1);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_0);
    } else if (term_aux(_f_0) == CID_______Telomare_On) {
      Term _fb_1[2];
      u64 _sp_1 = ctr_take(e, _f_0, 2, _fb_1);
      Term _f_2 = _fb_1[0];
      Term _f_3 = _fb_1[1];
      term_sink(e, _f_2);
      term_sink(e, _f_3);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_1);
    } else if (term_aux(_f_0) == CID_______Telomare_Seq) {
      Term _fb_2[2];
      u64 _sp_2 = ctr_take(e, _f_0, 2, _fb_2);
      Term _f_4 = _fb_2[0];
      Term _f_5 = _fb_2[1];
      term_sink(e, _f_4);
      term_sink(e, _f_5);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_2);
    } else if (term_aux(_f_0) == CID_______Telomare_Dup) {
      Term _fb_3[2];
      u64 _sp_3 = ctr_take(e, _f_0, 2, _fb_3);
      Term _f_6 = _fb_3[0];
      Term _f_7 = _fb_3[1];
      term_sink(e, _f_6);
      term_sink(e, _f_7);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_3);
    } else if (term_aux(_f_0) == CID_______Telomare_Par) {
      Term _fb_4[2];
      u64 _sp_4 = ctr_take(e, _f_0, 2, _fb_4);
      Term _f_8 = _fb_4[0];
      Term _f_9 = _fb_4[1];
      term_sink(e, _f_8);
      term_sink(e, _f_9);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_4);
    } else if (term_aux(_f_0) == CID_______Telomare_Swp) {
      Term _fb_5[2];
      u64 _sp_5 = ctr_take(e, _f_0, 2, _fb_5);
      Term _f_10 = _fb_5[0];
      Term _f_11 = _fb_5[1];
      term_sink(e, _f_10);
      term_sink(e, _f_11);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_5);
    } else if (term_aux(_f_0) == CID_______Telomare_KR) {
      Term _fb_6[1];
      u64 _sp_6 = ctr_take(e, _f_0, 1, _fb_6);
      Term _f_12 = _fb_6[0];
      term_sink(e, _f_12);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_6);
    } else if (term_aux(_f_0) == CID_______Telomare_KL) {
      Term _fb_7[1];
      u64 _sp_7 = ctr_take(e, _f_0, 1, _fb_7);
      Term _f_13 = _fb_7[0];
      term_sink(e, _f_13);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_7);
    } else if (term_aux(_f_0) == CID_______Telomare_Sel) {
      Term _fb_8[2];
      u64 _sp_8 = ctr_take(e, _f_0, 2, _fb_8);
      Term _f_14 = _fb_8[0];
      Term _f_15 = _fb_8[1];
      term_sink(e, _f_14);
      term_sink(e, _f_15);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_8);
    } else if (term_aux(_f_0) == CID_______Telomare_Tst) {
      Term _fb_9[2];
      u64 _sp_9 = ctr_take(e, _f_0, 2, _fb_9);
      Term _f_16 = _fb_9[0];
      Term _f_17 = _fb_9[1];
      term_sink(e, _f_16);
      term_sink(e, _f_17);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_9);
    } else if (term_aux(_f_0) == CID_______Telomare_Alt) {
      Term _fb_10[2];
      u64 _sp_10 = ctr_take(e, _f_0, 2, _fb_10);
      Term _f_18 = _fb_10[0];
      Term _f_19 = _fb_10[1];
      term_sink(e, _f_18);
      term_sink(e, _f_19);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_10);
    } else if (term_aux(_f_0) == CID_______Telomare_Opt) {
      Term _fb_11[1];
      u64 _sp_11 = ctr_take(e, _f_0, 1, _fb_11);
      Term _f_20 = _fb_11[0];
      term_sink(e, _f_20);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_11);
    } else if (term_aux(_f_0) == CID_______Telomare_Opn) {
      Term _fb_12[1];
      u64 _sp_12 = ctr_take(e, _f_0, 1, _fb_12);
      Term _f_21 = _fb_12[0];
      term_sink(e, _f_21);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_12);
    } else if (term_aux(_f_0) == CID_______Telomare_Rep) {
      Term _fb_13[1];
      u64 _sp_13 = ctr_take(e, _f_0, 1, _fb_13);
      Term _f_22 = _fb_13[0];
      term_sink(e, _f_22);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_13);
    } else if (term_aux(_f_0) == CID_______Telomare_TwW) {
      Term _fb_14[2];
      u64 _sp_14 = ctr_take(e, _f_0, 2, _fb_14);
      Term _f_23 = _fb_14[0];
      Term _f_24 = _fb_14[1];
      term_sink(e, _f_23);
      term_sink(e, _f_24);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_14);
    } else if (term_aux(_f_0) == CID_______Telomare_TwU) {
      Term _fb_15[2];
      u64 _sp_15 = ctr_take(e, _f_0, 2, _fb_15);
      Term _f_25 = _fb_15[0];
      Term _f_26 = _fb_15[1];
      term_sink(e, _f_25);
      term_sink(e, _f_26);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_15);
    } else if (term_aux(_f_0) == CID_______Telomare_TwGW) {
      Term _fb_16[2];
      u64 _sp_16 = ctr_take(e, _f_0, 2, _fb_16);
      Term _f_27 = _fb_16[0];
      Term _f_28 = _fb_16[1];
      term_sink(e, _f_27);
      term_sink(e, _f_28);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_16);
    } else {
      Term _fb_17[2];
      u64 _sp_17 = ctr_take(e, _f_0, 2, _fb_17);
      Term _f_29 = _fb_17[0];
      Term _f_30 = _fb_17[1];
      term_sink(e, _f_29);
      term_sink(e, _f_30);
      o[0] = _r_0;
      spare_free(e, cls_fit(2), _sp_17);
    }
  break;
  }
  return 1;
}

INLINE Term spin_37(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _r_1 = r0;
  Term _m_2 = r1;
  WL_SPIN
    if (term_aux(_m_2) == CID_______Telomare_PRun) {
      o[0] = _r_1;
    } else if (term_aux(_m_2) == CID_______Telomare_PWalk1) {
      u64 _sp_18 = term_loc(_m_2);
      Term _f_31 = e.mem[_sp_18 + 0];
      term_sink(e, _f_31);
      o[0] = _r_1;
      heap_free(e, cls_fit(1), _sp_18);
    } else if (term_aux(_m_2) == CID_______Telomare_PWalk2) {
      u64 _sp_19 = term_loc(_m_2);
      Term _f_32 = e.mem[_sp_19 + 0];
      Term _f_33 = e.mem[_sp_19 + 1];
      term_sink(e, _f_32);
      term_sink(e, _f_33);
      o[0] = _r_1;
      heap_free(e, cls_fit(2), _sp_19);
    } else {
      u64 _sp_20 = term_loc(_m_2);
      Term _f_34 = e.mem[_sp_20 + 0];
      Term _f_35 = e.mem[_sp_20 + 1];
      term_sink(e, _f_34);
      term_sink(e, _f_35);
      o[0] = _r_1;
      heap_free(e, cls_fit(2), _sp_20);
    }
  break;
  }
  return 1;
}

INLINE Term spin_38(Env e, THR Term* o, Term r0, Term r1, u32 r2) {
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
          WL_AGAIN(spin_38);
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

INLINE Term spin_39(Env e, THR Term* o, u32 r0, Term r1, Term r2, u32 r3, Term r4, Term r5) {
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
    if (spin_33(e, _o_0, _a_0, _a_1, _a_2) == 0) {
      return 0;
    }
    _v_0 = (u32)_o_0[0];
    _v_1 = _o_0[1];
    u32 _v_2 = 0;
    Term _v_3 = 0;
    Term _o_1[2];
    if (spin_33(e, _o_1, _b_0, _b_1, _b_2) == 0) {
      return 0;
    }
    _v_2 = (u32)_o_1[0];
    _v_3 = _o_1[1];
    Term _o_2[3];
    if (spin_34(e, _o_2, _v_0, _v_1, _v_2, _v_3) == 0) {
      return 0;
    }
    o[0] = (u32)_o_2[0];
    o[1] = _o_2[1];
    o[2] = _o_2[2];
  break;
  }
  return 1;
}

INLINE Term spin_40(Env e, THR Term* o, u32 r0, Term r1, Term r2, u32 r3, Term r4, Term r5) {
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
      if (spin_31(e, _o_13, _t_14, _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_13[0];
      o[1] = _o_13[1];
      o[2] = _o_13[2];
    } else if (_t_13 == 1) {
      Term _o_14[3];
      if (spin_32(e, _o_14, term_pak(CID_______Telomare_Zap, 0), _b_3, _b_4, _b_5) == 0) {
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
      if (spin_32(e, _o_15, term_ctr(CID_______Telomare_On, _nd_29), _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_15[0];
      o[1] = _o_15[1];
      o[2] = _o_15[2];
    } else if (_t_13 == 3) {
      u64 _nd_30 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_30 + 0] = rfc_seal(e, _t_14);
      Term _o_16[3];
      if (spin_32(e, _o_16, term_ctr(CID_______Telomare_Opt, _nd_30), _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_16[0];
      o[1] = _o_16[1];
      o[2] = _o_16[2];
    } else if (_t_13 == 4) {
      u64 _nd_31 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_31 + 0] = rfc_seal(e, _t_14);
      Term _o_17[3];
      if (spin_32(e, _o_17, term_ctr(CID_______Telomare_Opn, _nd_31), _b_3, _b_4, _b_5) == 0) {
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
      e.mem[_nd_33 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_32));
      Term _o_18[3];
      if (spin_32(e, _o_18, term_ctr(CID_______Telomare_Sel, _nd_33), _b_3, _b_4, _b_5) == 0) {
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
      e.mem[_nd_35 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_34));
      Term _o_19[3];
      if (spin_32(e, _o_19, term_ctr(CID_______Telomare_Sel, _nd_35), _b_3, _b_4, _b_5) == 0) {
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
      e.mem[_nd_37 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_36));
      Term _o_20[3];
      if (spin_32(e, _o_20, term_ctr(CID_______Telomare_Tst, _nd_37), _b_3, _b_4, _b_5) == 0) {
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
      e.mem[_nd_39 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_38));
      Term _o_21[3];
      if (spin_32(e, _o_21, term_ctr(CID_______Telomare_Tst, _nd_39), _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_21[0];
      o[1] = _o_21[1];
      o[2] = _o_21[2];
    } else {
      Term _o_22[3];
      if (spin_32(e, _o_22, _t_14, _b_3, _b_4, _b_5) == 0) {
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

INLINE Term spin_41(Env e, THR Term* o, u32 r0, Term r1, Term r2, u32 r3, Term r4, Term r5) {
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
    if (spin_28(e, _o_24, _a_3, _a_4, _a_5) == 0) {
      return 0;
    }
    _v_13 = (u32)_o_24[0];
    u32 _v_14 = 0;
    Term _o_25[1];
    if (spin_28(e, _o_25, _b_6, _b_7, _b_8) == 0) {
      return 0;
    }
    _v_14 = (u32)_o_25[0];
    Term _v_15 = 0;
    Term _o_26[1];
    if (spin_29(e, _o_26, _a_3, _a_4, _a_5) == 0) {
      return 0;
    }
    _v_15 = _o_26[0];
    Term _v_16 = 0;
    Term _o_27[1];
    if (spin_29(e, _o_27, _b_6, _b_7, _b_8) == 0) {
      return 0;
    }
    _v_16 = _o_27[0];
    Term _o_28[3];
    if (spin_30(e, _o_28, _v_13, _v_14, _v_15, _v_16) == 0) {
      return 0;
    }
    o[0] = (u32)_o_28[0];
    o[1] = _o_28[1];
    o[2] = _o_28[2];
  break;
  }
  return 1;
}

INLINE Term spin_42(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
  u32 wpoll = 0;
  u32 _a_6 = r0;
  Term _a_7 = r1;
  Term _a_8 = r2;
  WL_SPIN
    if (_a_6 == 0) {
      Term _o_30[3];
      if (spin_27(e, _o_30, _a_7) == 0) {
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
      e.mem[_nd_41 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_On, _nd_40));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Rep, _nd_41);
      o[2] = 0;
    } else if (_a_6 == 3) {
      u64 _nd_42 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_42 + 0] = rfc_seal(e, _a_7);
      u64 _nd_43 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_43 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_42));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Rep, _nd_43);
      o[2] = 0;
    } else if (_a_6 == 4) {
      u64 _nd_44 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_44 + 0] = rfc_seal(e, _a_7);
      u64 _nd_45 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_45 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_44));
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Rep, _nd_45);
      o[2] = 0;
    } else if (_a_6 == 5) {
      _a_7 = term_keep(e, _a_7, 1);
      u64 _nd_46 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_46 + 0] = rfc_seal(e, _a_8);
      u64 _nd_47 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_47 + 0] = rfc_seal(e, _a_7);
      e.mem[_nd_47 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_46));
      o[0] = 5;
      o[1] = _a_7;
      o[2] = term_ctr(CID_______Telomare_TwW, _nd_47);
    } else if (_a_6 == 6) {
      _a_7 = term_keep(e, _a_7, 1);
      u64 _nd_48 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_48 + 0] = rfc_seal(e, _a_8);
      u64 _nd_49 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_49 + 0] = rfc_seal(e, _a_7);
      e.mem[_nd_49 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_48));
      o[0] = 6;
      o[1] = _a_7;
      o[2] = term_ctr(CID_______Telomare_TwU, _nd_49);
    } else if (_a_6 == 7) {
      _a_7 = term_keep(e, _a_7, 1);
      u64 _nd_50 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_50 + 0] = rfc_seal(e, _a_8);
      u64 _nd_51 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_51 + 0] = rfc_seal(e, _a_7);
      e.mem[_nd_51 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_50));
      o[0] = 7;
      o[1] = _a_7;
      o[2] = term_ctr(CID_______Telomare_TwGW, _nd_51);
    } else if (_a_6 == 8) {
      _a_7 = term_keep(e, _a_7, 1);
      u64 _nd_52 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_52 + 0] = rfc_seal(e, _a_8);
      u64 _nd_53 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_53 + 0] = rfc_seal(e, _a_7);
      e.mem[_nd_53 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_52));
      o[0] = 8;
      o[1] = _a_7;
      o[2] = term_ctr(CID_______Telomare_TwGU, _nd_53);
    } else {
      u64 _nd_54 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_54 + 0] = rfc_seal(e, _a_7);
      o[0] = 9;
      o[1] = term_ctr(CID_______Telomare_Rep, _nd_54);
      o[2] = 0;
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
    if (spin_38(e, _o_0, _a_1, _b_1, 1) == 0) {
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

INLINE Term spin_47(Env e, THR Term* o, Term r0, u32 r1) {
  u32 wpoll = 0;
  Term _d_0 = r0;
  u32 _acc_0 = r1;
  WL_SPIN
    if (term_aux(_d_0) == CID__________Spec_Atom) {
      o[0] = _acc_0;
    } else {
      u64 _sp_0 = term_peek(e.mem, _d_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      r0 = _f_0;
      r1 = U32_BIN(_acc_0, +, 1ull);
      _d_0 = r0;
      _acc_0 = r1;
      WL_AGAIN(spin_47);
    }
  break;
  }
  return 1;
}

INLINE Term spin_48(Env e, THR Term* o, Term r0, u32 r1) {
  u32 wpoll = 0;
  Term _d_1 = r0;
  u32 _acc_1 = r1;
  WL_SPIN
    if (term_aux(_d_1) == CID__________Spec_Atom) {
      o[0] = _acc_1;
    } else {
      u64 _sp_1 = term_peek(e.mem, _d_1);
      Term _f_2 = e.mem[_sp_1 + 0];
      Term _f_3 = e.mem[_sp_1 + 1];
      r0 = _f_3;
      r1 = U32_BIN(_acc_1, +, 1ull);
      _d_1 = r0;
      _acc_1 = r1;
      WL_AGAIN(spin_48);
    }
  break;
  }
  return 1;
}

INLINE Term spin_49(Env e, THR Term* o, Term r0, Term r1) {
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

INLINE Term spin_50(Env e, THR Term* o, Term r0, Term r1) {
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

INLINE Term spin_51(Env e, THR Term* o, u32 r0, u32 r1) {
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

INLINE Term spin_52(Env e, THR Term* o, Term r0, Term r1) {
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
      e.mem[_nd_0 + 1] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
      r0 = _p_0;
      r1 = term_ctr(CID__________Spec_Pair, _nd_0);
      _n_0 = r0;
      _acc_0 = r1;
      WL_AGAIN(spin_52);
    }
  break;
  }
  return 1;
}

INLINE Term spin_53(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _r_2 = r0;
  WL_SPIN
    if (term_aux(_r_2) == CID__________Spec_Atom) {
      o[0] = term_ctr(CID_SCon, STAT_OFF + 18);
    } else {
      u64 _sp_0 = term_peek(e.mem, _r_2);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      o[0] = term_ctr(CID_SCon, STAT_OFF + 26);
    }
  break;
  }
  return 1;
}

INLINE Term spin_54(Env e, THR Term* o, Term r0) {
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
        WL_AGAIN(spin_54);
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
        e.mem[_nd_1 + 0] = (((u64)_10_0 << 0) | ((u64)_11_0 << 1) | ((u64)_11_1 << 2) | ((u64)_11_2 << 3) | ((u64)_11_3 << 4) | ((u64)_11_4 << 5) | ((u64)_11_5 << 6) | ((u64)_11_6 << 7) | ((u64)_11_7 << 8) | ((u64)_11_8 << 9) | ((u64)_11_9 << 10) | ((u64)_11_10 << 11) | ((u64)_11_11 << 12) | ((u64)_11_12 << 13) | ((u64)_11_13 << 14) | ((u64)_11_14 << 15) | ((u64)_11_15 << 16) | ((u64)_11_16 << 17) | ((u64)_11_17 << 18) | ((u64)_11_18 << 19) | ((u64)_11_19 << 20) | ((u64)_11_20 << 21) | ((u64)_11_21 << 22) | ((u64)_11_22 << 23) | ((u64)_11_23 << 24) | ((u64)_11_24 << 25) | ((u64)_11_25 << 26) | ((u64)_11_26 << 27) | ((u64)_11_27 << 28) | ((u64)_11_28 << 29) | ((u64)_11_29 << 30) | ((u64)_11_30 << 31));
        e.mem[_nd_1 + 1] = _f_3;
        o[0] = term_ctr(CID_SCon, _nd_1);
      }
    } else {
      o[0] = _s_1;
    }
  break;
  }
  return 1;
}

INLINE Term spin_55(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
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
  WL_CASE(FID_______Telomare_cat)
    Term _p_0 = r0;
    Term _q_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_p_0) == CID_______Telomare_PEnd) {
      r0 = _q_0;
      WL_RETN(1);
    } else if (term_aux(_p_0) == CID_______Telomare_PL) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _p_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      spare_free(e, cls_fit(1), _sp_0);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_cat_k14;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_______Telomare_cat_k14, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_cat_k14, _t_0);
        WL_IDX = 0;
      }
      r0 = _f_0;
      r1 = _q_0;
      _p_0 = r0;
      _q_0 = r1;
      WL_AGAIN(FID_______Telomare_cat);
    } else {
      Term _fb_1[1];
      u64 _sp_1 = ctr_take(e, _p_0, 1, _fb_1);
      Term _f_1 = _fb_1[0];
      spare_free(e, cls_fit(1), _sp_1);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_cat_k15;
        WL_PUSHN(1);
      } else {
        u64 _t_1 = task_node(e, FID_______Telomare_cat_k15, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_cat_k15, _t_1);
        WL_IDX = 0;
      }
      r0 = _f_1;
      r1 = _q_0;
      _p_0 = r0;
      _q_0 = r1;
      WL_AGAIN(FID_______Telomare_cat);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cat_k14)
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_0);
    r0 = term_ctr(CID_______Telomare_PL, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cat_k15)
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_1 + 0] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID_______Telomare_PR, _nd_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_mscale)
    Term _w_0 = r0;
    Term _m_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_m_0) == CID_______Telomare_W) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _m_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = rfc_seal(e, nat_mul(e, _f_0, _w_0));
      r0 = term_ctr(CID_______Telomare_W, _nd_0);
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
        STK(3) = FID_______Telomare_mscale_k26;
        WL_PUSHN(4);
      } else {
        u64 _t_0 = task_node(e, FID_______Telomare_mscale_k26, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _w_0;
        e.mem[_t_0 + 1] = _f_1;
        e.mem[_t_0 + 2] = _f_3;
        WL_CONT = term_tsk(FID_______Telomare_mscale_k26, _t_0);
        WL_IDX = 3;
      }
      r0 = _w_0;
      r1 = _f_2;
      _w_0 = r0;
      _m_0 = r1;
      WL_AGAIN(FID_______Telomare_mscale);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_mscale_k26)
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
      STK(3) = FID_______Telomare_mscale_k27;
      WL_PUSHN(4);
    } else {
      u64 _t_1 = task_node(e, FID_______Telomare_mscale_k27, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _w_1;
      e.mem[_t_1 + 1] = _f_4;
      e.mem[_t_1 + 2] = _h_0;
      WL_CONT = term_tsk(FID_______Telomare_mscale_k27, _t_1);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_mscale)) {
      u64 _t_2 = task_node(e, FID_______Telomare_mscale, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _w_1;
      e.mem[_t_2 + 1] = _f_5;
      return term_tsk(FID_______Telomare_mscale, _t_2);
    }
    r0 = _w_1;
    r1 = _f_5;
    WL_JMP(FID_______Telomare_mscale);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_mscale_k27)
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
    r0 = term_ctr(CID_______Telomare_MN, _nd_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_mmax)
    Term _a_0 = r0;
    Term _b_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_a_0) == CID_______Telomare_W) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _a_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      if (term_aux(_b_0) == CID_______Telomare_W) {
        Term _fb_1[1];
        u64 _sp_1 = ctr_take(e, _b_0, 1, _fb_1);
        Term _f_1 = _fb_1[0];
        u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_0 + 0] = rfc_seal(e, (_f_0 > _f_1 ? _f_0 : _f_1));
        spare_free(e, cls_fit(1), _sp_1);
        r0 = term_ctr(CID_______Telomare_W, _nd_0);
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
          STK(3) = FID_______Telomare_mmax_k29;
          WL_PUSHN(4);
        } else {
          u64 _t_0 = task_node(e, FID_______Telomare_mmax_k29, WL_CONT, WL_IDX, 1);
          e.mem[_t_0 + 0] = _f_0;
          e.mem[_t_0 + 1] = _f_2;
          e.mem[_t_0 + 2] = _f_4;
          WL_CONT = term_tsk(FID_______Telomare_mmax_k29, _t_0);
          WL_IDX = 3;
        }
        r0 = term_ctr(CID_______Telomare_W, _nd_1);
        r1 = _f_3;
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_______Telomare_mmax);
      }
    } else {
      Term _fb_3[3];
      u64 _sp_3 = ctr_take(e, _a_0, 3, _fb_3);
      Term _f_10 = _fb_3[0];
      Term _f_11 = _fb_3[1];
      Term _f_12 = _fb_3[2];
      if (term_aux(_b_0) == CID_______Telomare_W) {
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
          STK(3) = FID_______Telomare_mmax_k31;
          WL_PUSHN(4);
        } else {
          u64 _t_3 = task_node(e, FID_______Telomare_mmax_k31, WL_CONT, WL_IDX, 1);
          e.mem[_t_3 + 0] = _f_10;
          e.mem[_t_3 + 1] = _f_12;
          e.mem[_t_3 + 2] = _f_13;
          WL_CONT = term_tsk(FID_______Telomare_mmax_k31, _t_3);
          WL_IDX = 3;
        }
        r0 = _f_11;
        r1 = term_ctr(CID_______Telomare_W, _nd_4);
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_______Telomare_mmax);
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
          STK(4) = FID_______Telomare_mmax_k33;
          WL_PUSHN(5);
        } else {
          u64 _t_6 = task_node(e, FID_______Telomare_mmax_k33, WL_CONT, WL_IDX, 1);
          e.mem[_t_6 + 0] = _f_10;
          e.mem[_t_6 + 1] = _f_12;
          e.mem[_t_6 + 2] = _f_19;
          e.mem[_t_6 + 3] = _f_21;
          WL_CONT = term_tsk(FID_______Telomare_mmax_k33, _t_6);
          WL_IDX = 4;
        }
        r0 = _f_11;
        r1 = _f_20;
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_______Telomare_mmax);
      }
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_mmax_k29)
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
      STK(3) = FID_______Telomare_mmax_k30;
      WL_PUSHN(4);
    } else {
      u64 _t_1 = task_node(e, FID_______Telomare_mmax_k30, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _f_5;
      e.mem[_t_1 + 1] = _f_6;
      e.mem[_t_1 + 2] = _h_0;
      WL_CONT = term_tsk(FID_______Telomare_mmax_k30, _t_1);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_mmax)) {
      u64 _t_2 = task_node(e, FID_______Telomare_mmax, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = term_ctr(CID_______Telomare_W, _nd_2);
      e.mem[_t_2 + 1] = _f_7;
      return term_tsk(FID_______Telomare_mmax, _t_2);
    }
    r0 = term_ctr(CID_______Telomare_W, _nd_2);
    r1 = _f_7;
    WL_JMP(FID_______Telomare_mmax);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_mmax_k30)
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
    r0 = term_ctr(CID_______Telomare_MN, _nd_3);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_mmax_k31)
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
      STK(3) = FID_______Telomare_mmax_k32;
      WL_PUSHN(4);
    } else {
      u64 _t_4 = task_node(e, FID_______Telomare_mmax_k32, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _f_14;
      e.mem[_t_4 + 1] = _f_16;
      e.mem[_t_4 + 2] = _h_3;
      WL_CONT = term_tsk(FID_______Telomare_mmax_k32, _t_4);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_mmax)) {
      u64 _t_5 = task_node(e, FID_______Telomare_mmax, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_15;
      e.mem[_t_5 + 1] = term_ctr(CID_______Telomare_W, _nd_5);
      return term_tsk(FID_______Telomare_mmax, _t_5);
    }
    r0 = _f_15;
    r1 = term_ctr(CID_______Telomare_W, _nd_5);
    WL_JMP(FID_______Telomare_mmax);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_mmax_k32)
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
    r0 = term_ctr(CID_______Telomare_MN, _nd_6);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_mmax_k33)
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
      STK(3) = FID_______Telomare_mmax_k34;
      WL_PUSHN(4);
    } else {
      u64 _t_7 = task_node(e, FID_______Telomare_mmax_k34, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _f_22;
      e.mem[_t_7 + 1] = _f_24;
      e.mem[_t_7 + 2] = _h_6;
      WL_CONT = term_tsk(FID_______Telomare_mmax_k34, _t_7);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_mmax)) {
      u64 _t_8 = task_node(e, FID_______Telomare_mmax, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_23;
      e.mem[_t_8 + 1] = _f_25;
      return term_tsk(FID_______Telomare_mmax, _t_8);
    }
    r0 = _f_23;
    r1 = _f_25;
    WL_JMP(FID_______Telomare_mmax);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_mmax_k34)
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
    r0 = term_ctr(CID_______Telomare_MN, _nd_7);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_madd)
    Term _a_0 = r0;
    Term _b_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_a_0) == CID_______Telomare_W) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _a_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      if (term_aux(_b_0) == CID_______Telomare_W) {
        Term _fb_1[1];
        u64 _sp_1 = ctr_take(e, _b_0, 1, _fb_1);
        Term _f_1 = _fb_1[0];
        u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
        e.mem[_nd_0 + 0] = rfc_seal(e, nat_chk(e, _f_0 + _f_1));
        spare_free(e, cls_fit(1), _sp_1);
        r0 = term_ctr(CID_______Telomare_W, _nd_0);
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
          STK(3) = FID_______Telomare_madd_k36;
          WL_PUSHN(4);
        } else {
          u64 _t_0 = task_node(e, FID_______Telomare_madd_k36, WL_CONT, WL_IDX, 1);
          e.mem[_t_0 + 0] = _f_0;
          e.mem[_t_0 + 1] = _f_2;
          e.mem[_t_0 + 2] = _f_4;
          WL_CONT = term_tsk(FID_______Telomare_madd_k36, _t_0);
          WL_IDX = 3;
        }
        r0 = term_ctr(CID_______Telomare_W, _nd_1);
        r1 = _f_3;
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_______Telomare_madd);
      }
    } else {
      Term _fb_3[3];
      u64 _sp_3 = ctr_take(e, _a_0, 3, _fb_3);
      Term _f_10 = _fb_3[0];
      Term _f_11 = _fb_3[1];
      Term _f_12 = _fb_3[2];
      if (term_aux(_b_0) == CID_______Telomare_W) {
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
          STK(3) = FID_______Telomare_madd_k38;
          WL_PUSHN(4);
        } else {
          u64 _t_3 = task_node(e, FID_______Telomare_madd_k38, WL_CONT, WL_IDX, 1);
          e.mem[_t_3 + 0] = _f_10;
          e.mem[_t_3 + 1] = _f_12;
          e.mem[_t_3 + 2] = _f_13;
          WL_CONT = term_tsk(FID_______Telomare_madd_k38, _t_3);
          WL_IDX = 3;
        }
        r0 = _f_11;
        r1 = term_ctr(CID_______Telomare_W, _nd_4);
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_______Telomare_madd);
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
          STK(4) = FID_______Telomare_madd_k40;
          WL_PUSHN(5);
        } else {
          u64 _t_6 = task_node(e, FID_______Telomare_madd_k40, WL_CONT, WL_IDX, 1);
          e.mem[_t_6 + 0] = _f_10;
          e.mem[_t_6 + 1] = _f_12;
          e.mem[_t_6 + 2] = _f_19;
          e.mem[_t_6 + 3] = _f_21;
          WL_CONT = term_tsk(FID_______Telomare_madd_k40, _t_6);
          WL_IDX = 4;
        }
        r0 = _f_11;
        r1 = _f_20;
        _a_0 = r0;
        _b_0 = r1;
        WL_AGAIN(FID_______Telomare_madd);
      }
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_madd_k36)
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
      STK(3) = FID_______Telomare_madd_k37;
      WL_PUSHN(4);
    } else {
      u64 _t_1 = task_node(e, FID_______Telomare_madd_k37, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _f_5;
      e.mem[_t_1 + 1] = _f_6;
      e.mem[_t_1 + 2] = _h_0;
      WL_CONT = term_tsk(FID_______Telomare_madd_k37, _t_1);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_madd)) {
      u64 _t_2 = task_node(e, FID_______Telomare_madd, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = term_ctr(CID_______Telomare_W, _nd_2);
      e.mem[_t_2 + 1] = _f_7;
      return term_tsk(FID_______Telomare_madd, _t_2);
    }
    r0 = term_ctr(CID_______Telomare_W, _nd_2);
    r1 = _f_7;
    WL_JMP(FID_______Telomare_madd);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_madd_k37)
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
    r0 = term_ctr(CID_______Telomare_MN, _nd_3);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_madd_k38)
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
      STK(3) = FID_______Telomare_madd_k39;
      WL_PUSHN(4);
    } else {
      u64 _t_4 = task_node(e, FID_______Telomare_madd_k39, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _f_14;
      e.mem[_t_4 + 1] = _f_16;
      e.mem[_t_4 + 2] = _h_3;
      WL_CONT = term_tsk(FID_______Telomare_madd_k39, _t_4);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_madd)) {
      u64 _t_5 = task_node(e, FID_______Telomare_madd, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_15;
      e.mem[_t_5 + 1] = term_ctr(CID_______Telomare_W, _nd_5);
      return term_tsk(FID_______Telomare_madd, _t_5);
    }
    r0 = _f_15;
    r1 = term_ctr(CID_______Telomare_W, _nd_5);
    WL_JMP(FID_______Telomare_madd);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_madd_k39)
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
    r0 = term_ctr(CID_______Telomare_MN, _nd_6);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_madd_k40)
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
      STK(3) = FID_______Telomare_madd_k41;
      WL_PUSHN(4);
    } else {
      u64 _t_7 = task_node(e, FID_______Telomare_madd_k41, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _f_22;
      e.mem[_t_7 + 1] = _f_24;
      e.mem[_t_7 + 2] = _h_6;
      WL_CONT = term_tsk(FID_______Telomare_madd_k41, _t_7);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_madd)) {
      u64 _t_8 = task_node(e, FID_______Telomare_madd, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_23;
      e.mem[_t_8 + 1] = _f_25;
      return term_tsk(FID_______Telomare_madd, _t_8);
    }
    r0 = _f_23;
    r1 = _f_25;
    WL_JMP(FID_______Telomare_madd);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_madd_k41)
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
    r0 = term_ctr(CID_______Telomare_MN, _nd_7);
    WL_RETN(1);
  }}
#endif

  WL_CASE(FID_______Telomare_weigh)
    Term _c_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_c_0) == CID_______Telomare_Zap) {
      Term _o_0[2];
      if (spin_15(e, _o_0) == 0) {
        return 0;
      }
      r0 = (u32)_o_0[0];
      r1 = _o_0[1];
      WL_RETN(2);
    } else if (term_aux(_c_0) == CID_______Telomare_Get) {
      u64 _sp_0 = term_peek(e.mem, _c_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _o_1[2];
      if (spin_15(e, _o_1) == 0) {
        return 0;
      }
      r0 = (u32)_o_1[0];
      r1 = _o_1[1];
      WL_RETN(2);
    } else if (term_aux(_c_0) == CID_______Telomare_On) {
      u64 _sp_1 = term_peek(e.mem, _c_0);
      Term _f_1 = e.mem[_sp_1 + 0];
      Term _f_2 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_weigh_k56;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_______Telomare_weigh_k56, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_weigh_k56, _t_0);
        WL_IDX = 0;
      }
      r0 = _f_2;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_Seq) {
      u64 _sp_2 = term_peek(e.mem, _c_0);
      Term _f_3 = e.mem[_sp_2 + 0];
      Term _f_4 = e.mem[_sp_2 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_4;
        STK(1) = FID_______Telomare_weigh_k57;
        WL_PUSHN(2);
      } else {
        u64 _t_1 = task_node(e, FID_______Telomare_weigh_k57, WL_CONT, WL_IDX, 1);
        e.mem[_t_1 + 0] = _f_4;
        WL_CONT = term_tsk(FID_______Telomare_weigh_k57, _t_1);
        WL_IDX = 1;
      }
      r0 = _f_3;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_Dup) {
      u64 _sp_3 = term_peek(e.mem, _c_0);
      Term _f_6 = e.mem[_sp_3 + 0];
      Term _f_7 = e.mem[_sp_3 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_7;
        STK(1) = FID_______Telomare_weigh_k59;
        WL_PUSHN(2);
      } else {
        u64 _t_4 = task_node(e, FID_______Telomare_weigh_k59, WL_CONT, WL_IDX, 1);
        e.mem[_t_4 + 0] = _f_7;
        WL_CONT = term_tsk(FID_______Telomare_weigh_k59, _t_4);
        WL_IDX = 1;
      }
      r0 = _f_6;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_Par) {
      u64 _sp_4 = term_peek(e.mem, _c_0);
      Term _f_9 = e.mem[_sp_4 + 0];
      Term _f_10 = e.mem[_sp_4 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_10;
        STK(1) = FID_______Telomare_weigh_k61;
        WL_PUSHN(2);
      } else {
        u64 _t_7 = task_node(e, FID_______Telomare_weigh_k61, WL_CONT, WL_IDX, 1);
        e.mem[_t_7 + 0] = _f_10;
        WL_CONT = term_tsk(FID_______Telomare_weigh_k61, _t_7);
        WL_IDX = 1;
      }
      r0 = _f_9;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_Swp) {
      u64 _sp_5 = term_peek(e.mem, _c_0);
      Term _f_12 = e.mem[_sp_5 + 0];
      Term _f_13 = e.mem[_sp_5 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_13;
        STK(1) = FID_______Telomare_weigh_k63;
        WL_PUSHN(2);
      } else {
        u64 _t_10 = task_node(e, FID_______Telomare_weigh_k63, WL_CONT, WL_IDX, 1);
        e.mem[_t_10 + 0] = _f_13;
        WL_CONT = term_tsk(FID_______Telomare_weigh_k63, _t_10);
        WL_IDX = 1;
      }
      r0 = _f_12;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_KR) {
      u64 _sp_6 = term_peek(e.mem, _c_0);
      Term _f_15 = e.mem[_sp_6 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_weigh_k65;
        WL_PUSHN(1);
      } else {
        u64 _t_13 = task_node(e, FID_______Telomare_weigh_k65, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_weigh_k65, _t_13);
        WL_IDX = 0;
      }
      r0 = _f_15;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_KL) {
      u64 _sp_7 = term_peek(e.mem, _c_0);
      Term _f_16 = e.mem[_sp_7 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_weigh_k66;
        WL_PUSHN(1);
      } else {
        u64 _t_14 = task_node(e, FID_______Telomare_weigh_k66, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_weigh_k66, _t_14);
        WL_IDX = 0;
      }
      r0 = _f_16;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_Sel) {
      u64 _sp_8 = term_peek(e.mem, _c_0);
      Term _f_17 = e.mem[_sp_8 + 0];
      Term _f_18 = e.mem[_sp_8 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_weigh_k67;
        WL_PUSHN(1);
      } else {
        u64 _t_15 = task_node(e, FID_______Telomare_weigh_k67, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_weigh_k67, _t_15);
        WL_IDX = 0;
      }
      r0 = _f_18;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_Tst) {
      u64 _sp_9 = term_peek(e.mem, _c_0);
      Term _f_19 = e.mem[_sp_9 + 0];
      Term _f_20 = e.mem[_sp_9 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_20;
        STK(1) = FID_______Telomare_weigh_k68;
        WL_PUSHN(2);
      } else {
        u64 _t_16 = task_node(e, FID_______Telomare_weigh_k68, WL_CONT, WL_IDX, 1);
        e.mem[_t_16 + 0] = _f_20;
        WL_CONT = term_tsk(FID_______Telomare_weigh_k68, _t_16);
        WL_IDX = 1;
      }
      r0 = _f_19;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_Alt) {
      u64 _sp_10 = term_peek(e.mem, _c_0);
      Term _f_22 = e.mem[_sp_10 + 0];
      Term _f_23 = e.mem[_sp_10 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_23;
        STK(1) = FID_______Telomare_weigh_k70;
        WL_PUSHN(2);
      } else {
        u64 _t_19 = task_node(e, FID_______Telomare_weigh_k70, WL_CONT, WL_IDX, 1);
        e.mem[_t_19 + 0] = _f_23;
        WL_CONT = term_tsk(FID_______Telomare_weigh_k70, _t_19);
        WL_IDX = 1;
      }
      r0 = _f_22;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_Opt) {
      u64 _sp_11 = term_peek(e.mem, _c_0);
      Term _f_25 = e.mem[_sp_11 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_weigh_k72;
        WL_PUSHN(1);
      } else {
        u64 _t_22 = task_node(e, FID_______Telomare_weigh_k72, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_weigh_k72, _t_22);
        WL_IDX = 0;
      }
      r0 = _f_25;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_Opn) {
      u64 _sp_12 = term_peek(e.mem, _c_0);
      Term _f_26 = e.mem[_sp_12 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_weigh_k73;
        WL_PUSHN(1);
      } else {
        u64 _t_23 = task_node(e, FID_______Telomare_weigh_k73, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_weigh_k73, _t_23);
        WL_IDX = 0;
      }
      r0 = _f_26;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_Rep) {
      u64 _sp_13 = term_peek(e.mem, _c_0);
      Term _f_27 = e.mem[_sp_13 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_weigh_k74;
        WL_PUSHN(1);
      } else {
        u64 _t_24 = task_node(e, FID_______Telomare_weigh_k74, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_weigh_k74, _t_24);
        WL_IDX = 0;
      }
      r0 = _f_27;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_TwW) {
      u64 _sp_14 = term_peek(e.mem, _c_0);
      Term _f_28 = e.mem[_sp_14 + 0];
      Term _f_29 = e.mem[_sp_14 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_weigh_k75;
        WL_PUSHN(1);
      } else {
        u64 _t_25 = task_node(e, FID_______Telomare_weigh_k75, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_weigh_k75, _t_25);
        WL_IDX = 0;
      }
      r0 = _f_29;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_TwU) {
      u64 _sp_15 = term_peek(e.mem, _c_0);
      Term _f_30 = e.mem[_sp_15 + 0];
      Term _f_31 = e.mem[_sp_15 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_weigh_k76;
        WL_PUSHN(1);
      } else {
        u64 _t_26 = task_node(e, FID_______Telomare_weigh_k76, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_weigh_k76, _t_26);
        WL_IDX = 0;
      }
      r0 = _f_31;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else if (term_aux(_c_0) == CID_______Telomare_TwGW) {
      u64 _sp_16 = term_peek(e.mem, _c_0);
      Term _f_32 = e.mem[_sp_16 + 0];
      Term _f_33 = e.mem[_sp_16 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_33;
        STK(1) = FID_______Telomare_weigh_k77;
        WL_PUSHN(2);
      } else {
        u64 _t_27 = task_node(e, FID_______Telomare_weigh_k77, WL_CONT, WL_IDX, 1);
        e.mem[_t_27 + 0] = _f_33;
        WL_CONT = term_tsk(FID_______Telomare_weigh_k77, _t_27);
        WL_IDX = 1;
      }
      r0 = _f_32;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    } else {
      u64 _sp_17 = term_peek(e.mem, _c_0);
      Term _f_35 = e.mem[_sp_17 + 0];
      Term _f_36 = e.mem[_sp_17 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_36;
        STK(1) = FID_______Telomare_weigh_k79;
        WL_PUSHN(2);
      } else {
        u64 _t_30 = task_node(e, FID_______Telomare_weigh_k79, WL_CONT, WL_IDX, 1);
        e.mem[_t_30 + 0] = _f_36;
        WL_CONT = term_tsk(FID_______Telomare_weigh_k79, _t_30);
        WL_IDX = 1;
      }
      r0 = _f_35;
      _c_0 = r0;
      WL_AGAIN(FID_______Telomare_weigh);
    }
    WL_SPUN
  }}

  WL_CASE(FID_______Telomare_weigh_k56)
    u32 _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    Term _o_4[2];
    if (spin_16(e, _o_4, _h_0, _h_1) == 0) {
      return 0;
    }
    r0 = (u32)_o_4[0];
    r1 = _o_4[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k57)
    WL_POPN(1);
    Term _f_5 = STK(0);
    u32 _h_2 = r0;
    Term _h_3 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_2;
      STK(1) = _h_3;
      STK(2) = FID_______Telomare_weigh_k58;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_______Telomare_weigh_k58, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _h_2;
      e.mem[_t_2 + 1] = _h_3;
      WL_CONT = term_tsk(FID_______Telomare_weigh_k58, _t_2);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_weigh)) {
      u64 _t_3 = task_node(e, FID_______Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _f_5;
      return term_tsk(FID_______Telomare_weigh, _t_3);
    }
    r0 = _f_5;
    WL_JMP(FID_______Telomare_weigh);
  }}

  WL_CASE(FID_______Telomare_weigh_k58)
    WL_POPN(2);
    u32 _h_6 = STK(0);
    Term _h_7 = STK(1);
    u32 _h_4 = r0;
    Term _h_5 = r1;
    WL_OPEN
    Term _o_7[2];
    if (spin_17(e, _o_7, _h_6, _h_7, _h_4, _h_5) == 0) {
      return 0;
    }
    r0 = (u32)_o_7[0];
    r1 = _o_7[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k59)
    WL_POPN(1);
    Term _f_8 = STK(0);
    u32 _h_8 = r0;
    Term _h_9 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_8;
      STK(1) = _h_9;
      STK(2) = FID_______Telomare_weigh_k60;
      WL_PUSHN(3);
    } else {
      u64 _t_5 = task_node(e, FID_______Telomare_weigh_k60, WL_CONT, WL_IDX, 1);
      e.mem[_t_5 + 0] = _h_8;
      e.mem[_t_5 + 1] = _h_9;
      WL_CONT = term_tsk(FID_______Telomare_weigh_k60, _t_5);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_weigh)) {
      u64 _t_6 = task_node(e, FID_______Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_6 + 0] = _f_8;
      return term_tsk(FID_______Telomare_weigh, _t_6);
    }
    r0 = _f_8;
    WL_JMP(FID_______Telomare_weigh);
  }}

  WL_CASE(FID_______Telomare_weigh_k60)
    WL_POPN(2);
    u32 _h_12 = STK(0);
    Term _h_13 = STK(1);
    u32 _h_10 = r0;
    Term _h_11 = r1;
    WL_OPEN
    Term _o_13[2];
    if (spin_18(e, _o_13, _h_12, _h_13, _h_10, _h_11) == 0) {
      return 0;
    }
    r0 = (u32)_o_13[0];
    r1 = _o_13[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k61)
    WL_POPN(1);
    Term _f_11 = STK(0);
    u32 _h_14 = r0;
    Term _h_15 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_14;
      STK(1) = _h_15;
      STK(2) = FID_______Telomare_weigh_k62;
      WL_PUSHN(3);
    } else {
      u64 _t_8 = task_node(e, FID_______Telomare_weigh_k62, WL_CONT, WL_IDX, 1);
      e.mem[_t_8 + 0] = _h_14;
      e.mem[_t_8 + 1] = _h_15;
      WL_CONT = term_tsk(FID_______Telomare_weigh_k62, _t_8);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_weigh)) {
      u64 _t_9 = task_node(e, FID_______Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_9 + 0] = _f_11;
      return term_tsk(FID_______Telomare_weigh, _t_9);
    }
    r0 = _f_11;
    WL_JMP(FID_______Telomare_weigh);
  }}

  WL_CASE(FID_______Telomare_weigh_k62)
    WL_POPN(2);
    u32 _h_18 = STK(0);
    Term _h_19 = STK(1);
    u32 _h_16 = r0;
    Term _h_17 = r1;
    WL_OPEN
    Term _o_19[2];
    if (spin_19(e, _o_19, _h_18, _h_19, _h_16, _h_17) == 0) {
      return 0;
    }
    r0 = (u32)_o_19[0];
    r1 = _o_19[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k63)
    WL_POPN(1);
    Term _f_14 = STK(0);
    u32 _h_20 = r0;
    Term _h_21 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_20;
      STK(1) = _h_21;
      STK(2) = FID_______Telomare_weigh_k64;
      WL_PUSHN(3);
    } else {
      u64 _t_11 = task_node(e, FID_______Telomare_weigh_k64, WL_CONT, WL_IDX, 1);
      e.mem[_t_11 + 0] = _h_20;
      e.mem[_t_11 + 1] = _h_21;
      WL_CONT = term_tsk(FID_______Telomare_weigh_k64, _t_11);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_weigh)) {
      u64 _t_12 = task_node(e, FID_______Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _f_14;
      return term_tsk(FID_______Telomare_weigh, _t_12);
    }
    r0 = _f_14;
    WL_JMP(FID_______Telomare_weigh);
  }}

  WL_CASE(FID_______Telomare_weigh_k64)
    WL_POPN(2);
    u32 _h_24 = STK(0);
    Term _h_25 = STK(1);
    u32 _h_22 = r0;
    Term _h_23 = r1;
    WL_OPEN
    Term _o_20[2];
    if (spin_19(e, _o_20, _h_24, _h_25, _h_22, _h_23) == 0) {
      return 0;
    }
    r0 = (u32)_o_20[0];
    r1 = _o_20[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k65)
    u32 _h_26 = r0;
    Term _h_27 = r1;
    WL_OPEN
    Term _o_21[2];
    if (spin_16(e, _o_21, _h_26, _h_27) == 0) {
      return 0;
    }
    r0 = (u32)_o_21[0];
    r1 = _o_21[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k66)
    u32 _h_28 = r0;
    Term _h_29 = r1;
    WL_OPEN
    Term _o_22[2];
    if (spin_16(e, _o_22, _h_28, _h_29) == 0) {
      return 0;
    }
    r0 = (u32)_o_22[0];
    r1 = _o_22[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k67)
    u32 _h_30 = r0;
    Term _h_31 = r1;
    WL_OPEN
    Term _o_23[2];
    if (spin_16(e, _o_23, _h_30, _h_31) == 0) {
      return 0;
    }
    r0 = (u32)_o_23[0];
    r1 = _o_23[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k68)
    WL_POPN(1);
    Term _f_21 = STK(0);
    u32 _h_32 = r0;
    Term _h_33 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_32;
      STK(1) = _h_33;
      STK(2) = FID_______Telomare_weigh_k69;
      WL_PUSHN(3);
    } else {
      u64 _t_17 = task_node(e, FID_______Telomare_weigh_k69, WL_CONT, WL_IDX, 1);
      e.mem[_t_17 + 0] = _h_32;
      e.mem[_t_17 + 1] = _h_33;
      WL_CONT = term_tsk(FID_______Telomare_weigh_k69, _t_17);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_weigh)) {
      u64 _t_18 = task_node(e, FID_______Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = _f_21;
      return term_tsk(FID_______Telomare_weigh, _t_18);
    }
    r0 = _f_21;
    WL_JMP(FID_______Telomare_weigh);
  }}

  WL_CASE(FID_______Telomare_weigh_k69)
    WL_POPN(2);
    u32 _h_36 = STK(0);
    Term _h_37 = STK(1);
    u32 _h_34 = r0;
    Term _h_35 = r1;
    WL_OPEN
    Term _o_24[2];
    if (spin_17(e, _o_24, _h_36, _h_37, _h_34, _h_35) == 0) {
      return 0;
    }
    r0 = (u32)_o_24[0];
    r1 = _o_24[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k70)
    WL_POPN(1);
    Term _f_24 = STK(0);
    u32 _h_38 = r0;
    Term _h_39 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_38;
      STK(1) = _h_39;
      STK(2) = FID_______Telomare_weigh_k71;
      WL_PUSHN(3);
    } else {
      u64 _t_20 = task_node(e, FID_______Telomare_weigh_k71, WL_CONT, WL_IDX, 1);
      e.mem[_t_20 + 0] = _h_38;
      e.mem[_t_20 + 1] = _h_39;
      WL_CONT = term_tsk(FID_______Telomare_weigh_k71, _t_20);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_weigh)) {
      u64 _t_21 = task_node(e, FID_______Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_21 + 0] = _f_24;
      return term_tsk(FID_______Telomare_weigh, _t_21);
    }
    r0 = _f_24;
    WL_JMP(FID_______Telomare_weigh);
  }}

  WL_CASE(FID_______Telomare_weigh_k71)
    WL_POPN(2);
    u32 _h_42 = STK(0);
    Term _h_43 = STK(1);
    u32 _h_40 = r0;
    Term _h_41 = r1;
    WL_OPEN
    Term _o_25[2];
    if (spin_17(e, _o_25, _h_42, _h_43, _h_40, _h_41) == 0) {
      return 0;
    }
    r0 = (u32)_o_25[0];
    r1 = _o_25[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k72)
    u32 _h_44 = r0;
    Term _h_45 = r1;
    WL_OPEN
    Term _o_26[2];
    if (spin_16(e, _o_26, _h_44, _h_45) == 0) {
      return 0;
    }
    r0 = (u32)_o_26[0];
    r1 = _o_26[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k73)
    u32 _h_46 = r0;
    Term _h_47 = r1;
    WL_OPEN
    Term _o_27[2];
    if (spin_16(e, _o_27, _h_46, _h_47) == 0) {
      return 0;
    }
    r0 = (u32)_o_27[0];
    r1 = _o_27[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k74)
    u32 _h_48 = r0;
    Term _h_49 = r1;
    WL_OPEN
    Term _o_30[2];
    if (spin_20(e, _o_30, _h_48, _h_49) == 0) {
      return 0;
    }
    r0 = (u32)_o_30[0];
    r1 = _o_30[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k75)
    u32 _h_50 = r0;
    Term _h_51 = r1;
    WL_OPEN
    u32 _v_16 = 0;
    Term _o_32[1];
    if (spin_21(e, _o_32, _h_50, _h_51) == 0) {
      return 0;
    }
    _v_16 = (u32)_o_32[0];
    r0 = _v_16;
    r1 = term_pak(CID_______Telomare_PRun, 0);
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k76)
    u32 _h_52 = r0;
    Term _h_53 = r1;
    WL_OPEN
    u32 _v_17 = 0;
    Term _o_33[1];
    if (spin_21(e, _o_33, _h_52, _h_53) == 0) {
      return 0;
    }
    _v_17 = (u32)_o_33[0];
    r0 = _v_17;
    r1 = term_pak(CID_______Telomare_PRun, 0);
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k77)
    WL_POPN(1);
    Term _f_34 = STK(0);
    u32 _h_54 = r0;
    Term _h_55 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_54;
      STK(1) = _h_55;
      STK(2) = FID_______Telomare_weigh_k78;
      WL_PUSHN(3);
    } else {
      u64 _t_28 = task_node(e, FID_______Telomare_weigh_k78, WL_CONT, WL_IDX, 1);
      e.mem[_t_28 + 0] = _h_54;
      e.mem[_t_28 + 1] = _h_55;
      WL_CONT = term_tsk(FID_______Telomare_weigh_k78, _t_28);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_weigh)) {
      u64 _t_29 = task_node(e, FID_______Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_29 + 0] = _f_34;
      return term_tsk(FID_______Telomare_weigh, _t_29);
    }
    r0 = _f_34;
    WL_JMP(FID_______Telomare_weigh);
  }}

  WL_CASE(FID_______Telomare_weigh_k78)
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
    if (spin_17(e, _o_34, _h_58, _h_59, _h_56, _h_57) == 0) {
      return 0;
    }
    _v_19 = (u32)_o_34[0];
    _v_20 = _o_34[1];
    Term _o_35[1];
    if (spin_21(e, _o_35, _v_19, _v_20) == 0) {
      return 0;
    }
    _v_18 = (u32)_o_35[0];
    r0 = _v_18;
    r1 = term_pak(CID_______Telomare_PRun, 0);
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_weigh_k79)
    WL_POPN(1);
    Term _f_37 = STK(0);
    u32 _h_60 = r0;
    Term _h_61 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_60;
      STK(1) = _h_61;
      STK(2) = FID_______Telomare_weigh_k80;
      WL_PUSHN(3);
    } else {
      u64 _t_31 = task_node(e, FID_______Telomare_weigh_k80, WL_CONT, WL_IDX, 1);
      e.mem[_t_31 + 0] = _h_60;
      e.mem[_t_31 + 1] = _h_61;
      WL_CONT = term_tsk(FID_______Telomare_weigh_k80, _t_31);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_weigh)) {
      u64 _t_32 = task_node(e, FID_______Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_32 + 0] = _f_37;
      return term_tsk(FID_______Telomare_weigh, _t_32);
    }
    r0 = _f_37;
    WL_JMP(FID_______Telomare_weigh);
  }}

  WL_CASE(FID_______Telomare_weigh_k80)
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
    if (spin_17(e, _o_36, _h_64, _h_65, _h_62, _h_63) == 0) {
      return 0;
    }
    _v_22 = (u32)_o_36[0];
    _v_23 = _o_36[1];
    Term _o_37[1];
    if (spin_21(e, _o_37, _v_22, _v_23) == 0) {
      return 0;
    }
    _v_21 = (u32)_o_37[0];
    r0 = _v_21;
    r1 = term_pak(CID_______Telomare_PRun, 0);
    WL_RETN(2);
  }}

  WL_CASE(FID_______Telomare_pexec)
    Term _f_0 = r0;
    Term _m_0 = r1;
    Term _d_0 = r2;
    u32 _c_0 = r3;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_______Telomare_Zap) {
      term_sink(e, _d_0);
      r0 = term_pak(CID__________Spec_Atom, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Get) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _o_2[1];
      if (spin_22(e, _o_2, _f_1, _d_0) == 0) {
        return 0;
      }
      r0 = _o_2[0];
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_On) {
      u64 _sp_3 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_3 + 0];
      Term _f_5 = e.mem[_sp_3 + 1];
      if (term_aux(_m_0) == CID_______Telomare_PWalk1) {
        u64 _sp_4 = term_peek(e.mem, _m_0);
        Term _f_6 = e.mem[_sp_4 + 0];
        Term _v_2 = 0;
        Term _o_3[1];
        if (spin_22(e, _o_3, _f_4, _d_0) == 0) {
          return 0;
        }
        _v_2 = _o_3[0];
        r0 = _f_5;
        r1 = _f_6;
        r2 = _v_2;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_______Telomare_pexec);
      } else {
        Term _v_3 = 0;
        Term _o_4[1];
        if (spin_22(e, _o_4, _f_4, _d_0) == 0) {
          return 0;
        }
        _v_3 = _o_4[0];
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
          u64 _t_0 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_0 + 0] = _f_5;
          e.mem[_t_0 + 1] = _v_3;
          e.mem[_t_0 + 2] = 0;
          return term_tsk(FID_______Telomare_exec, _t_0);
        }
        r0 = _f_5;
        r1 = _v_3;
        r2 = 0;
        WL_JMP(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Seq) {
      u64 _sp_5 = term_peek(e.mem, _f_0);
      Term _f_7 = e.mem[_sp_5 + 0];
      Term _f_8 = e.mem[_sp_5 + 1];
      if (term_aux(_m_0) == CID_______Telomare_PWalk2) {
        u64 _sp_6 = term_peek(e.mem, _m_0);
        Term _f_9 = e.mem[_sp_6 + 0];
        Term _f_10 = e.mem[_sp_6 + 1];
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_8;
          STK(1) = _f_10;
          STK(2) = FID_______Telomare_pexec_k83;
          WL_PUSHN(3);
        } else {
          u64 _t_1 = task_node(e, FID_______Telomare_pexec_k83, WL_CONT, WL_IDX, 1);
          e.mem[_t_1 + 0] = _f_8;
          e.mem[_t_1 + 1] = _f_10;
          WL_CONT = term_tsk(FID_______Telomare_pexec_k83, _t_1);
          WL_IDX = 2;
        }
        r0 = _f_7;
        r1 = _f_9;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_______Telomare_pexec);
      } else {
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_8;
          STK(1) = FID_______Telomare_pexec_k84;
          WL_PUSHN(2);
        } else {
          u64 _t_3 = task_node(e, FID_______Telomare_pexec_k84, WL_CONT, WL_IDX, 1);
          e.mem[_t_3 + 0] = _f_8;
          WL_CONT = term_tsk(FID_______Telomare_pexec_k84, _t_3);
          WL_IDX = 1;
        }
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
          u64 _t_4 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_4 + 0] = _f_7;
          e.mem[_t_4 + 1] = _d_0;
          e.mem[_t_4 + 2] = 0;
          return term_tsk(FID_______Telomare_exec, _t_4);
        }
        r0 = _f_7;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Dup) {
      u64 _sp_7 = term_peek(e.mem, _f_0);
      Term _f_14 = e.mem[_sp_7 + 0];
      Term _f_15 = e.mem[_sp_7 + 1];
      if (term_aux(_m_0) == CID_______Telomare_PWalk2) {
        u64 _sp_8 = term_peek(e.mem, _m_0);
        Term _f_16 = e.mem[_sp_8 + 0];
        Term _f_17 = e.mem[_sp_8 + 1];
        _d_0 = term_keep(e, _d_0, 1);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_15;
          STK(1) = _f_17;
          STK(2) = _d_0;
          STK(3) = FID_______Telomare_pexec_k85;
          WL_PUSHN(4);
        } else {
          u64 _t_6 = task_node(e, FID_______Telomare_pexec_k85, WL_CONT, WL_IDX, 1);
          e.mem[_t_6 + 0] = _f_15;
          e.mem[_t_6 + 1] = _f_17;
          e.mem[_t_6 + 2] = _d_0;
          WL_CONT = term_tsk(FID_______Telomare_pexec_k85, _t_6);
          WL_IDX = 3;
        }
        r0 = _f_14;
        r1 = _f_16;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_______Telomare_pexec);
      } else if (term_aux(_m_0) == CID_______Telomare_PFork) {
        u64 _sp_9 = term_peek(e.mem, _m_0);
        Term _f_20 = e.mem[_sp_9 + 0];
        Term _f_21 = e.mem[_sp_9 + 1];
        if (!seq) {
          _d_0 = term_keep(e, _d_0, 1);
          u64 _t_9 = task_node(e, FID_______Telomare_pexec_j87, WL_CONT, WL_IDX, 2);
          u64 _t_10 = task_node(e, FID_______Telomare_pexec, term_tsk(FID_______Telomare_pexec_j87, _t_9), 0, 0);
          e.mem[_t_10 + 0] = _f_14;
          e.mem[_t_10 + 1] = _f_20;
          e.mem[_t_10 + 2] = _d_0;
          e.mem[_t_10 + 3] = 0;
          e.mem[_t_9 + 0] = term_tsk(FID_______Telomare_pexec, _t_10);
          u64 _t_11 = task_node(e, FID_______Telomare_pexec, term_tsk(FID_______Telomare_pexec_j87, _t_9), 1, 0);
          e.mem[_t_11 + 0] = _f_15;
          e.mem[_t_11 + 1] = _f_21;
          e.mem[_t_11 + 2] = _d_0;
          e.mem[_t_11 + 3] = 0;
          e.mem[_t_9 + 1] = term_tsk(FID_______Telomare_pexec, _t_11);
          return term_tsk(FID_______Telomare_pexec_j87, _t_9);
        }
        _d_0 = term_keep(e, _d_0, 1);
        WL_ROOM(4);
        STK(0) = _f_15;
        STK(1) = _f_21;
        STK(2) = _d_0;
        STK(3) = FID_______Telomare_pexec_k87;
        WL_PUSHN(4);
        r0 = _f_14;
        r1 = _f_20;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_______Telomare_pexec);
      } else {
        _d_0 = term_keep(e, _d_0, 1);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_15;
          STK(1) = _d_0;
          STK(2) = FID_______Telomare_pexec_k90;
          WL_PUSHN(3);
        } else {
          u64 _t_14 = task_node(e, FID_______Telomare_pexec_k90, WL_CONT, WL_IDX, 1);
          e.mem[_t_14 + 0] = _f_15;
          e.mem[_t_14 + 1] = _d_0;
          WL_CONT = term_tsk(FID_______Telomare_pexec_k90, _t_14);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
          u64 _t_15 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_15 + 0] = _f_14;
          e.mem[_t_15 + 1] = _d_0;
          e.mem[_t_15 + 2] = 0;
          return term_tsk(FID_______Telomare_exec, _t_15);
        }
        r0 = _f_14;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Par) {
      u64 _sp_10 = term_peek(e.mem, _f_0);
      Term _f_25 = e.mem[_sp_10 + 0];
      Term _f_26 = e.mem[_sp_10 + 1];
      if (term_aux(_m_0) == CID_______Telomare_PWalk2) {
        u64 _sp_11 = term_peek(e.mem, _m_0);
        Term _f_27 = e.mem[_sp_11 + 0];
        Term _f_28 = e.mem[_sp_11 + 1];
        if (term_aux(_d_0) == CID__________Spec_Atom) {
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_26;
            STK(1) = _f_28;
            STK(2) = FID_______Telomare_pexec_k92;
            WL_PUSHN(3);
          } else {
            u64 _t_18 = task_node(e, FID_______Telomare_pexec_k92, WL_CONT, WL_IDX, 1);
            e.mem[_t_18 + 0] = _f_26;
            e.mem[_t_18 + 1] = _f_28;
            WL_CONT = term_tsk(FID_______Telomare_pexec_k92, _t_18);
            WL_IDX = 2;
          }
          r0 = _f_25;
          r1 = _f_27;
          r2 = term_pak(CID__________Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        } else {
          Term _fb_0[2];
          u64 _sp_12 = ctr_take(e, _d_0, 2, _fb_0);
          Term _f_31 = _fb_0[0];
          Term _f_32 = _fb_0[1];
          spare_free(e, cls_fit(2), _sp_12);
          if (seq) {
            WL_ROOM(4);
            STK(0) = _f_26;
            STK(1) = _f_28;
            STK(2) = _f_32;
            STK(3) = FID_______Telomare_pexec_k94;
            WL_PUSHN(4);
          } else {
            u64 _t_21 = task_node(e, FID_______Telomare_pexec_k94, WL_CONT, WL_IDX, 1);
            e.mem[_t_21 + 0] = _f_26;
            e.mem[_t_21 + 1] = _f_28;
            e.mem[_t_21 + 2] = _f_32;
            WL_CONT = term_tsk(FID_______Telomare_pexec_k94, _t_21);
            WL_IDX = 3;
          }
          r0 = _f_25;
          r1 = _f_27;
          r2 = _f_31;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        }
      } else if (term_aux(_m_0) == CID_______Telomare_PFork) {
        u64 _sp_13 = term_peek(e.mem, _m_0);
        Term _f_36 = e.mem[_sp_13 + 0];
        Term _f_37 = e.mem[_sp_13 + 1];
        if (term_aux(_d_0) == CID__________Spec_Atom) {
          if (!seq) {
            u64 _t_24 = task_node(e, FID_______Telomare_pexec_j96, WL_CONT, WL_IDX, 2);
            u64 _t_25 = task_node(e, FID_______Telomare_pexec, term_tsk(FID_______Telomare_pexec_j96, _t_24), 0, 0);
            e.mem[_t_25 + 0] = _f_25;
            e.mem[_t_25 + 1] = _f_36;
            e.mem[_t_25 + 2] = term_pak(CID__________Spec_Atom, 0);
            e.mem[_t_25 + 3] = 0;
            e.mem[_t_24 + 0] = term_tsk(FID_______Telomare_pexec, _t_25);
            u64 _t_26 = task_node(e, FID_______Telomare_pexec, term_tsk(FID_______Telomare_pexec_j96, _t_24), 1, 0);
            e.mem[_t_26 + 0] = _f_26;
            e.mem[_t_26 + 1] = _f_37;
            e.mem[_t_26 + 2] = term_pak(CID__________Spec_Atom, 0);
            e.mem[_t_26 + 3] = 0;
            e.mem[_t_24 + 1] = term_tsk(FID_______Telomare_pexec, _t_26);
            return term_tsk(FID_______Telomare_pexec_j96, _t_24);
          }
          WL_ROOM(3);
          STK(0) = _f_26;
          STK(1) = _f_37;
          STK(2) = FID_______Telomare_pexec_k96;
          WL_PUSHN(3);
          r0 = _f_25;
          r1 = _f_36;
          r2 = term_pak(CID__________Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        } else {
          Term _fb_1[2];
          u64 _sp_14 = ctr_take(e, _d_0, 2, _fb_1);
          Term _f_40 = _fb_1[0];
          Term _f_41 = _fb_1[1];
          spare_free(e, cls_fit(2), _sp_14);
          if (!seq) {
            u64 _t_29 = task_node(e, FID_______Telomare_pexec_j99, WL_CONT, WL_IDX, 2);
            u64 _t_30 = task_node(e, FID_______Telomare_pexec, term_tsk(FID_______Telomare_pexec_j99, _t_29), 0, 0);
            e.mem[_t_30 + 0] = _f_25;
            e.mem[_t_30 + 1] = _f_36;
            e.mem[_t_30 + 2] = _f_40;
            e.mem[_t_30 + 3] = 0;
            e.mem[_t_29 + 0] = term_tsk(FID_______Telomare_pexec, _t_30);
            u64 _t_31 = task_node(e, FID_______Telomare_pexec, term_tsk(FID_______Telomare_pexec_j99, _t_29), 1, 0);
            e.mem[_t_31 + 0] = _f_26;
            e.mem[_t_31 + 1] = _f_37;
            e.mem[_t_31 + 2] = _f_41;
            e.mem[_t_31 + 3] = 0;
            e.mem[_t_29 + 1] = term_tsk(FID_______Telomare_pexec, _t_31);
            return term_tsk(FID_______Telomare_pexec_j99, _t_29);
          }
          WL_ROOM(4);
          STK(0) = _f_26;
          STK(1) = _f_37;
          STK(2) = _f_41;
          STK(3) = FID_______Telomare_pexec_k99;
          WL_PUSHN(4);
          r0 = _f_25;
          r1 = _f_36;
          r2 = _f_40;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        }
      } else {
        if (term_aux(_d_0) == CID__________Spec_Atom) {
          if (seq) {
            WL_ROOM(2);
            STK(0) = _f_26;
            STK(1) = FID_______Telomare_pexec_k102;
            WL_PUSHN(2);
          } else {
            u64 _t_34 = task_node(e, FID_______Telomare_pexec_k102, WL_CONT, WL_IDX, 1);
            e.mem[_t_34 + 0] = _f_26;
            WL_CONT = term_tsk(FID_______Telomare_pexec_k102, _t_34);
            WL_IDX = 1;
          }
          if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
            u64 _t_35 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_35 + 0] = _f_25;
            e.mem[_t_35 + 1] = term_pak(CID__________Spec_Atom, 0);
            e.mem[_t_35 + 2] = 0;
            return term_tsk(FID_______Telomare_exec, _t_35);
          }
          r0 = _f_25;
          r1 = term_pak(CID__________Spec_Atom, 0);
          r2 = 0;
          WL_JMP(FID_______Telomare_exec);
        } else {
          Term _fb_2[2];
          u64 _sp_15 = ctr_take(e, _d_0, 2, _fb_2);
          Term _f_46 = _fb_2[0];
          Term _f_47 = _fb_2[1];
          spare_free(e, cls_fit(2), _sp_15);
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_26;
            STK(1) = _f_47;
            STK(2) = FID_______Telomare_pexec_k104;
            WL_PUSHN(3);
          } else {
            u64 _t_38 = task_node(e, FID_______Telomare_pexec_k104, WL_CONT, WL_IDX, 1);
            e.mem[_t_38 + 0] = _f_26;
            e.mem[_t_38 + 1] = _f_47;
            WL_CONT = term_tsk(FID_______Telomare_pexec_k104, _t_38);
            WL_IDX = 2;
          }
          if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
            u64 _t_39 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_39 + 0] = _f_25;
            e.mem[_t_39 + 1] = _f_46;
            e.mem[_t_39 + 2] = 0;
            return term_tsk(FID_______Telomare_exec, _t_39);
          }
          r0 = _f_25;
          r1 = _f_46;
          r2 = 0;
          WL_JMP(FID_______Telomare_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Swp) {
      u64 _sp_16 = term_peek(e.mem, _f_0);
      Term _f_50 = e.mem[_sp_16 + 0];
      Term _f_51 = e.mem[_sp_16 + 1];
      if (term_aux(_m_0) == CID_______Telomare_PWalk2) {
        u64 _sp_17 = term_peek(e.mem, _m_0);
        Term _f_52 = e.mem[_sp_17 + 0];
        Term _f_53 = e.mem[_sp_17 + 1];
        if (term_aux(_d_0) == CID__________Spec_Atom) {
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_51;
            STK(1) = _f_53;
            STK(2) = FID_______Telomare_pexec_k106;
            WL_PUSHN(3);
          } else {
            u64 _t_42 = task_node(e, FID_______Telomare_pexec_k106, WL_CONT, WL_IDX, 1);
            e.mem[_t_42 + 0] = _f_51;
            e.mem[_t_42 + 1] = _f_53;
            WL_CONT = term_tsk(FID_______Telomare_pexec_k106, _t_42);
            WL_IDX = 2;
          }
          r0 = _f_50;
          r1 = _f_52;
          r2 = term_pak(CID__________Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        } else {
          Term _fb_3[2];
          u64 _sp_18 = ctr_take(e, _d_0, 2, _fb_3);
          Term _f_56 = _fb_3[0];
          Term _f_57 = _fb_3[1];
          spare_free(e, cls_fit(2), _sp_18);
          if (seq) {
            WL_ROOM(4);
            STK(0) = _f_51;
            STK(1) = _f_53;
            STK(2) = _f_56;
            STK(3) = FID_______Telomare_pexec_k108;
            WL_PUSHN(4);
          } else {
            u64 _t_45 = task_node(e, FID_______Telomare_pexec_k108, WL_CONT, WL_IDX, 1);
            e.mem[_t_45 + 0] = _f_51;
            e.mem[_t_45 + 1] = _f_53;
            e.mem[_t_45 + 2] = _f_56;
            WL_CONT = term_tsk(FID_______Telomare_pexec_k108, _t_45);
            WL_IDX = 3;
          }
          r0 = _f_50;
          r1 = _f_52;
          r2 = _f_57;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        }
      } else if (term_aux(_m_0) == CID_______Telomare_PFork) {
        u64 _sp_19 = term_peek(e.mem, _m_0);
        Term _f_61 = e.mem[_sp_19 + 0];
        Term _f_62 = e.mem[_sp_19 + 1];
        if (term_aux(_d_0) == CID__________Spec_Atom) {
          if (!seq) {
            u64 _t_48 = task_node(e, FID_______Telomare_pexec_j110, WL_CONT, WL_IDX, 2);
            u64 _t_49 = task_node(e, FID_______Telomare_pexec, term_tsk(FID_______Telomare_pexec_j110, _t_48), 0, 0);
            e.mem[_t_49 + 0] = _f_50;
            e.mem[_t_49 + 1] = _f_61;
            e.mem[_t_49 + 2] = term_pak(CID__________Spec_Atom, 0);
            e.mem[_t_49 + 3] = 0;
            e.mem[_t_48 + 0] = term_tsk(FID_______Telomare_pexec, _t_49);
            u64 _t_50 = task_node(e, FID_______Telomare_pexec, term_tsk(FID_______Telomare_pexec_j110, _t_48), 1, 0);
            e.mem[_t_50 + 0] = _f_51;
            e.mem[_t_50 + 1] = _f_62;
            e.mem[_t_50 + 2] = term_pak(CID__________Spec_Atom, 0);
            e.mem[_t_50 + 3] = 0;
            e.mem[_t_48 + 1] = term_tsk(FID_______Telomare_pexec, _t_50);
            return term_tsk(FID_______Telomare_pexec_j110, _t_48);
          }
          WL_ROOM(3);
          STK(0) = _f_51;
          STK(1) = _f_62;
          STK(2) = FID_______Telomare_pexec_k110;
          WL_PUSHN(3);
          r0 = _f_50;
          r1 = _f_61;
          r2 = term_pak(CID__________Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        } else {
          Term _fb_4[2];
          u64 _sp_20 = ctr_take(e, _d_0, 2, _fb_4);
          Term _f_65 = _fb_4[0];
          Term _f_66 = _fb_4[1];
          spare_free(e, cls_fit(2), _sp_20);
          if (!seq) {
            u64 _t_53 = task_node(e, FID_______Telomare_pexec_j113, WL_CONT, WL_IDX, 2);
            u64 _t_54 = task_node(e, FID_______Telomare_pexec, term_tsk(FID_______Telomare_pexec_j113, _t_53), 0, 0);
            e.mem[_t_54 + 0] = _f_50;
            e.mem[_t_54 + 1] = _f_61;
            e.mem[_t_54 + 2] = _f_66;
            e.mem[_t_54 + 3] = 0;
            e.mem[_t_53 + 0] = term_tsk(FID_______Telomare_pexec, _t_54);
            u64 _t_55 = task_node(e, FID_______Telomare_pexec, term_tsk(FID_______Telomare_pexec_j113, _t_53), 1, 0);
            e.mem[_t_55 + 0] = _f_51;
            e.mem[_t_55 + 1] = _f_62;
            e.mem[_t_55 + 2] = _f_65;
            e.mem[_t_55 + 3] = 0;
            e.mem[_t_53 + 1] = term_tsk(FID_______Telomare_pexec, _t_55);
            return term_tsk(FID_______Telomare_pexec_j113, _t_53);
          }
          WL_ROOM(4);
          STK(0) = _f_51;
          STK(1) = _f_62;
          STK(2) = _f_65;
          STK(3) = FID_______Telomare_pexec_k113;
          WL_PUSHN(4);
          r0 = _f_50;
          r1 = _f_61;
          r2 = _f_66;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        }
      } else {
        if (term_aux(_d_0) == CID__________Spec_Atom) {
          if (seq) {
            WL_ROOM(2);
            STK(0) = _f_51;
            STK(1) = FID_______Telomare_pexec_k116;
            WL_PUSHN(2);
          } else {
            u64 _t_58 = task_node(e, FID_______Telomare_pexec_k116, WL_CONT, WL_IDX, 1);
            e.mem[_t_58 + 0] = _f_51;
            WL_CONT = term_tsk(FID_______Telomare_pexec_k116, _t_58);
            WL_IDX = 1;
          }
          if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
            u64 _t_59 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_59 + 0] = _f_50;
            e.mem[_t_59 + 1] = term_pak(CID__________Spec_Atom, 0);
            e.mem[_t_59 + 2] = 0;
            return term_tsk(FID_______Telomare_exec, _t_59);
          }
          r0 = _f_50;
          r1 = term_pak(CID__________Spec_Atom, 0);
          r2 = 0;
          WL_JMP(FID_______Telomare_exec);
        } else {
          Term _fb_5[2];
          u64 _sp_21 = ctr_take(e, _d_0, 2, _fb_5);
          Term _f_71 = _fb_5[0];
          Term _f_72 = _fb_5[1];
          spare_free(e, cls_fit(2), _sp_21);
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_51;
            STK(1) = _f_71;
            STK(2) = FID_______Telomare_pexec_k118;
            WL_PUSHN(3);
          } else {
            u64 _t_62 = task_node(e, FID_______Telomare_pexec_k118, WL_CONT, WL_IDX, 1);
            e.mem[_t_62 + 0] = _f_51;
            e.mem[_t_62 + 1] = _f_71;
            WL_CONT = term_tsk(FID_______Telomare_pexec_k118, _t_62);
            WL_IDX = 2;
          }
          if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
            u64 _t_63 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_63 + 0] = _f_50;
            e.mem[_t_63 + 1] = _f_72;
            e.mem[_t_63 + 2] = 0;
            return term_tsk(FID_______Telomare_exec, _t_63);
          }
          r0 = _f_50;
          r1 = _f_72;
          r2 = 0;
          WL_JMP(FID_______Telomare_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_______Telomare_KR) {
      u64 _sp_22 = term_peek(e.mem, _f_0);
      Term _f_75 = e.mem[_sp_22 + 0];
      if (term_aux(_m_0) == CID_______Telomare_PWalk1) {
        u64 _sp_23 = term_peek(e.mem, _m_0);
        Term _f_76 = e.mem[_sp_23 + 0];
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_______Telomare_pexec_k120;
          WL_PUSHN(1);
        } else {
          u64 _t_66 = task_node(e, FID_______Telomare_pexec_k120, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_______Telomare_pexec_k120, _t_66);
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
        WL_AGAIN(FID_______Telomare_pexec);
      } else {
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_______Telomare_pexec_k121;
          WL_PUSHN(1);
        } else {
          u64 _t_67 = task_node(e, FID_______Telomare_pexec_k121, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_______Telomare_pexec_k121, _t_67);
          WL_IDX = 0;
        }
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
          u64 _t_68 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_68 + 0] = _f_75;
          e.mem[_t_68 + 1] = _d_0;
          e.mem[_t_68 + 2] = 0;
          return term_tsk(FID_______Telomare_exec, _t_68);
        }
        r0 = _f_75;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_KL) {
      u64 _sp_24 = term_peek(e.mem, _f_0);
      Term _f_77 = e.mem[_sp_24 + 0];
      if (term_aux(_m_0) == CID_______Telomare_PWalk1) {
        u64 _sp_25 = term_peek(e.mem, _m_0);
        Term _f_78 = e.mem[_sp_25 + 0];
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_______Telomare_pexec_k122;
          WL_PUSHN(1);
        } else {
          u64 _t_69 = task_node(e, FID_______Telomare_pexec_k122, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_______Telomare_pexec_k122, _t_69);
          WL_IDX = 0;
        }
        r0 = _f_77;
        r1 = _f_78;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_______Telomare_pexec);
      } else {
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_______Telomare_pexec_k123;
          WL_PUSHN(1);
        } else {
          u64 _t_70 = task_node(e, FID_______Telomare_pexec_k123, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_______Telomare_pexec_k123, _t_70);
          WL_IDX = 0;
        }
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
          u64 _t_71 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_71 + 0] = _f_77;
          e.mem[_t_71 + 1] = _d_0;
          e.mem[_t_71 + 2] = 0;
          return term_tsk(FID_______Telomare_exec, _t_71);
        }
        r0 = _f_77;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Sel) {
      u64 _sp_26 = term_peek(e.mem, _f_0);
      Term _f_79 = e.mem[_sp_26 + 0];
      Term _f_80 = e.mem[_sp_26 + 1];
      if (term_aux(_m_0) == CID_______Telomare_PWalk1) {
        u64 _sp_27 = term_peek(e.mem, _m_0);
        Term _f_81 = e.mem[_sp_27 + 0];
        u32 _v_14 = 0;
        Term _o_5[1];
        if (spin_23(e, _o_5, _f_79, _d_0) == 0) {
          return 0;
        }
        _v_14 = (u32)_o_5[0];
        r0 = _f_80;
        r1 = _f_81;
        r2 = _d_0;
        r3 = _v_14;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_______Telomare_pexec);
      } else {
        u32 _v_15 = 0;
        Term _o_6[1];
        if (spin_23(e, _o_6, _f_79, _d_0) == 0) {
          return 0;
        }
        _v_15 = (u32)_o_6[0];
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
          u64 _t_72 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_72 + 0] = _f_80;
          e.mem[_t_72 + 1] = _d_0;
          e.mem[_t_72 + 2] = _v_15;
          return term_tsk(FID_______Telomare_exec, _t_72);
        }
        r0 = _f_80;
        r1 = _d_0;
        r2 = _v_15;
        WL_JMP(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Tst) {
      u64 _sp_33 = term_peek(e.mem, _f_0);
      Term _f_90 = e.mem[_sp_33 + 0];
      Term _f_91 = e.mem[_sp_33 + 1];
      if (term_aux(_m_0) == CID_______Telomare_PWalk1) {
        u64 _sp_34 = term_peek(e.mem, _m_0);
        Term _f_92 = e.mem[_sp_34 + 0];
        _d_0 = term_keep(e, _d_0, 1);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_91;
          STK(1) = _f_92;
          STK(2) = _d_0;
          STK(3) = FID_______Telomare_pexec_k124;
          WL_PUSHN(4);
        } else {
          u64 _t_73 = task_node(e, FID_______Telomare_pexec_k124, WL_CONT, WL_IDX, 1);
          e.mem[_t_73 + 0] = _f_91;
          e.mem[_t_73 + 1] = _f_92;
          e.mem[_t_73 + 2] = _d_0;
          WL_CONT = term_tsk(FID_______Telomare_pexec_k124, _t_73);
          WL_IDX = 3;
        }
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
          u64 _t_74 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_74 + 0] = _f_90;
          e.mem[_t_74 + 1] = _d_0;
          e.mem[_t_74 + 2] = 0;
          return term_tsk(FID_______Telomare_exec, _t_74);
        }
        r0 = _f_90;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_______Telomare_exec);
      } else {
        _d_0 = term_keep(e, _d_0, 1);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_91;
          STK(1) = _d_0;
          STK(2) = FID_______Telomare_pexec_k125;
          WL_PUSHN(3);
        } else {
          u64 _t_76 = task_node(e, FID_______Telomare_pexec_k125, WL_CONT, WL_IDX, 1);
          e.mem[_t_76 + 0] = _f_91;
          e.mem[_t_76 + 1] = _d_0;
          WL_CONT = term_tsk(FID_______Telomare_pexec_k125, _t_76);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
          u64 _t_77 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_77 + 0] = _f_90;
          e.mem[_t_77 + 1] = _d_0;
          e.mem[_t_77 + 2] = 0;
          return term_tsk(FID_______Telomare_exec, _t_77);
        }
        r0 = _f_90;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Alt) {
      u64 _sp_36 = term_peek(e.mem, _f_0);
      Term _f_98 = e.mem[_sp_36 + 0];
      Term _f_99 = e.mem[_sp_36 + 1];
      if (term_aux(_m_0) == CID_______Telomare_PWalk2) {
        u64 _sp_37 = term_peek(e.mem, _m_0);
        Term _f_100 = e.mem[_sp_37 + 0];
        Term _f_101 = e.mem[_sp_37 + 1];
        if (_c_0 == 1) {
          r0 = _f_98;
          r1 = _f_100;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        } else {
          r0 = _f_99;
          r1 = _f_101;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        }
      } else {
        if (_c_0 == 1) {
          if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
            u64 _t_79 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_79 + 0] = _f_98;
            e.mem[_t_79 + 1] = _d_0;
            e.mem[_t_79 + 2] = 0;
            return term_tsk(FID_______Telomare_exec, _t_79);
          }
          r0 = _f_98;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_______Telomare_exec);
        } else {
          if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
            u64 _t_80 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_80 + 0] = _f_99;
            e.mem[_t_80 + 1] = _d_0;
            e.mem[_t_80 + 2] = 0;
            return term_tsk(FID_______Telomare_exec, _t_80);
          }
          r0 = _f_99;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_______Telomare_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Opt) {
      u64 _sp_38 = term_peek(e.mem, _f_0);
      Term _f_102 = e.mem[_sp_38 + 0];
      if (term_aux(_m_0) == CID_______Telomare_PWalk1) {
        u64 _sp_39 = term_peek(e.mem, _m_0);
        Term _f_103 = e.mem[_sp_39 + 0];
        if (_c_0 == 1) {
          r0 = _f_102;
          r1 = _f_103;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        } else {
          r0 = _d_0;
          WL_RETN(1);
        }
      } else {
        if (_c_0 == 1) {
          if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
            u64 _t_81 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_81 + 0] = _f_102;
            e.mem[_t_81 + 1] = _d_0;
            e.mem[_t_81 + 2] = 0;
            return term_tsk(FID_______Telomare_exec, _t_81);
          }
          r0 = _f_102;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_______Telomare_exec);
        } else {
          r0 = _d_0;
          WL_RETN(1);
        }
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Opn) {
      u64 _sp_40 = term_peek(e.mem, _f_0);
      Term _f_104 = e.mem[_sp_40 + 0];
      if (term_aux(_m_0) == CID_______Telomare_PWalk1) {
        u64 _sp_41 = term_peek(e.mem, _m_0);
        Term _f_105 = e.mem[_sp_41 + 0];
        if (_c_0 == 1) {
          r0 = _d_0;
          WL_RETN(1);
        } else {
          r0 = _f_104;
          r1 = _f_105;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_______Telomare_pexec);
        }
      } else {
        if (_c_0 == 1) {
          r0 = _d_0;
          WL_RETN(1);
        } else {
          if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
            u64 _t_82 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_82 + 0] = _f_104;
            e.mem[_t_82 + 1] = _d_0;
            e.mem[_t_82 + 2] = 0;
            return term_tsk(FID_______Telomare_exec, _t_82);
          }
          r0 = _f_104;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_______Telomare_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Rep) {
      u64 _sp_42 = term_peek(e.mem, _f_0);
      Term _f_106 = e.mem[_sp_42 + 0];
      if (term_aux(_m_0) == CID_______Telomare_PWalk1) {
        u64 _sp_43 = term_peek(e.mem, _m_0);
        Term _f_107 = e.mem[_sp_43 + 0];
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_106;
          STK(1) = _f_107;
          STK(2) = FID_______Telomare_pexec_k126;
          WL_PUSHN(3);
        } else {
          u64 _t_83 = task_node(e, FID_______Telomare_pexec_k126, WL_CONT, WL_IDX, 1);
          e.mem[_t_83 + 0] = _f_106;
          e.mem[_t_83 + 1] = _f_107;
          WL_CONT = term_tsk(FID_______Telomare_pexec_k126, _t_83);
          WL_IDX = 2;
        }
        r0 = _f_106;
        r1 = _f_107;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_______Telomare_pexec);
      } else {
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_106;
          STK(1) = FID_______Telomare_pexec_k127;
          WL_PUSHN(2);
        } else {
          u64 _t_85 = task_node(e, FID_______Telomare_pexec_k127, WL_CONT, WL_IDX, 1);
          e.mem[_t_85 + 0] = _f_106;
          WL_CONT = term_tsk(FID_______Telomare_pexec_k127, _t_85);
          WL_IDX = 1;
        }
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
          u64 _t_86 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_86 + 0] = _f_106;
          e.mem[_t_86 + 1] = _d_0;
          e.mem[_t_86 + 2] = 0;
          return term_tsk(FID_______Telomare_exec, _t_86);
        }
        r0 = _f_106;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_TwW) {
      u64 _sp_44 = term_peek(e.mem, _f_0);
      Term _f_111 = e.mem[_sp_44 + 0];
      Term _f_112 = e.mem[_sp_44 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_111;
        STK(1) = _f_112;
        STK(2) = FID_______Telomare_pexec_k128;
        WL_PUSHN(3);
      } else {
        u64 _t_88 = task_node(e, FID_______Telomare_pexec_k128, WL_CONT, WL_IDX, 1);
        e.mem[_t_88 + 0] = _f_111;
        e.mem[_t_88 + 1] = _f_112;
        WL_CONT = term_tsk(FID_______Telomare_pexec_k128, _t_88);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
        u64 _t_89 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
        e.mem[_t_89 + 0] = _f_112;
        e.mem[_t_89 + 1] = _d_0;
        e.mem[_t_89 + 2] = 1;
        return term_tsk(FID_______Telomare_exec, _t_89);
      }
      r0 = _f_112;
      r1 = _d_0;
      r2 = 1;
      WL_JMP(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_TwU) {
      u64 _sp_45 = term_peek(e.mem, _f_0);
      Term _f_115 = e.mem[_sp_45 + 0];
      Term _f_116 = e.mem[_sp_45 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_115;
        STK(1) = _f_116;
        STK(2) = FID_______Telomare_pexec_k129;
        WL_PUSHN(3);
      } else {
        u64 _t_91 = task_node(e, FID_______Telomare_pexec_k129, WL_CONT, WL_IDX, 1);
        e.mem[_t_91 + 0] = _f_115;
        e.mem[_t_91 + 1] = _f_116;
        WL_CONT = term_tsk(FID_______Telomare_pexec_k129, _t_91);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
        u64 _t_92 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
        e.mem[_t_92 + 0] = _f_116;
        e.mem[_t_92 + 1] = _d_0;
        e.mem[_t_92 + 2] = 0;
        return term_tsk(FID_______Telomare_exec, _t_92);
      }
      r0 = _f_116;
      r1 = _d_0;
      r2 = 0;
      WL_JMP(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_TwGW) {
      u64 _sp_46 = term_peek(e.mem, _f_0);
      Term _f_119 = e.mem[_sp_46 + 0];
      Term _f_120 = e.mem[_sp_46 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_119;
        STK(1) = _f_120;
        STK(2) = FID_______Telomare_pexec_k130;
        WL_PUSHN(3);
      } else {
        u64 _t_94 = task_node(e, FID_______Telomare_pexec_k130, WL_CONT, WL_IDX, 1);
        e.mem[_t_94 + 0] = _f_119;
        e.mem[_t_94 + 1] = _f_120;
        WL_CONT = term_tsk(FID_______Telomare_pexec_k130, _t_94);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
        u64 _t_95 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
        e.mem[_t_95 + 0] = _f_120;
        e.mem[_t_95 + 1] = _d_0;
        e.mem[_t_95 + 2] = 1;
        return term_tsk(FID_______Telomare_exec, _t_95);
      }
      r0 = _f_120;
      r1 = _d_0;
      r2 = 1;
      WL_JMP(FID_______Telomare_exec);
    } else {
      u64 _sp_47 = term_peek(e.mem, _f_0);
      Term _f_124 = e.mem[_sp_47 + 0];
      Term _f_125 = e.mem[_sp_47 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_124;
        STK(1) = _f_125;
        STK(2) = FID_______Telomare_pexec_k132;
        WL_PUSHN(3);
      } else {
        u64 _t_99 = task_node(e, FID_______Telomare_pexec_k132, WL_CONT, WL_IDX, 1);
        e.mem[_t_99 + 0] = _f_124;
        e.mem[_t_99 + 1] = _f_125;
        WL_CONT = term_tsk(FID_______Telomare_pexec_k132, _t_99);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
        u64 _t_100 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
        e.mem[_t_100 + 0] = _f_125;
        e.mem[_t_100 + 1] = _d_0;
        e.mem[_t_100 + 2] = 0;
        return term_tsk(FID_______Telomare_exec, _t_100);
      }
      r0 = _f_125;
      r1 = _d_0;
      r2 = 0;
      WL_JMP(FID_______Telomare_exec);
    }
    WL_SPUN
  }}

  WL_CASE(FID_______Telomare_pexec_k83)
    WL_POPN(2);
    Term _f_11 = STK(0);
    Term _f_12 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_2 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_11;
      e.mem[_t_2 + 1] = _f_12;
      e.mem[_t_2 + 2] = _h_0;
      e.mem[_t_2 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_2);
    }
    r0 = _f_11;
    r1 = _f_12;
    r2 = _h_0;
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k84)
    WL_POPN(1);
    Term _f_13 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_5 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_13;
      e.mem[_t_5 + 1] = _h_1;
      e.mem[_t_5 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_5);
    }
    r0 = _f_13;
    r1 = _h_1;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k85)
    WL_POPN(3);
    Term _f_18 = STK(0);
    Term _f_19 = STK(1);
    Term _d_2 = STK(2);
    Term _h_2 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_2;
      STK(1) = FID_______Telomare_pexec_k86;
      WL_PUSHN(2);
    } else {
      u64 _t_7 = task_node(e, FID_______Telomare_pexec_k86, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _h_2;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k86, _t_7);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_8 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_18;
      e.mem[_t_8 + 1] = _f_19;
      e.mem[_t_8 + 2] = _d_2;
      e.mem[_t_8 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_8);
    }
    r0 = _f_18;
    r1 = _f_19;
    r2 = _d_2;
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k86)
    WL_POPN(1);
    Term _h_4 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_4);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_3);
    r0 = term_ctr(CID__________Spec_Pair, _nd_0);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k87)
    Term _f_22 = STK(-3);
    Term _f_23 = STK(-2);
    Term _d_3 = STK(-1);
    Term _u_0 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_0;
    STK(1) = FID_______Telomare_pexec_k88;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_12 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _f_22;
      e.mem[_t_12 + 1] = _f_23;
      e.mem[_t_12 + 2] = _d_3;
      e.mem[_t_12 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_12);
    }
    r0 = _f_22;
    r1 = _f_23;
    r2 = _d_3;
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k88)
    WL_POPN(4);
    Term _u_1 = STK(3);
    Term _v_4 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec_j87)) {
      u64 _t_13 = task_node(e, FID_______Telomare_pexec_j87, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = _u_1;
      e.mem[_t_13 + 1] = _v_4;
      return term_tsk(FID_______Telomare_pexec_j87, _t_13);
    }
    r0 = _u_1;
    r1 = _v_4;
    WL_JMP(FID_______Telomare_pexec_j87);
  }}

  WL_CASE(FID_______Telomare_pexec_j87)
    Term _u_2 = r0;
    Term _v_5 = r1;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, _u_2);
    e.mem[_nd_1 + 1] = rfc_seal(e, _v_5);
    r0 = term_ctr(CID__________Spec_Pair, _nd_1);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k90)
    WL_POPN(2);
    Term _f_24 = STK(0);
    Term _d_4 = STK(1);
    Term _h_5 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_5;
      STK(1) = FID_______Telomare_pexec_k91;
      WL_PUSHN(2);
    } else {
      u64 _t_16 = task_node(e, FID_______Telomare_pexec_k91, WL_CONT, WL_IDX, 1);
      e.mem[_t_16 + 0] = _h_5;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k91, _t_16);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_17 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_17 + 0] = _f_24;
      e.mem[_t_17 + 1] = _d_4;
      e.mem[_t_17 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_17);
    }
    r0 = _f_24;
    r1 = _d_4;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k91)
    WL_POPN(1);
    Term _h_7 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _h_7);
    e.mem[_nd_2 + 1] = rfc_seal(e, _h_6);
    r0 = term_ctr(CID__________Spec_Pair, _nd_2);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k92)
    WL_POPN(2);
    Term _f_29 = STK(0);
    Term _f_30 = STK(1);
    Term _h_8 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_8;
      STK(1) = FID_______Telomare_pexec_k93;
      WL_PUSHN(2);
    } else {
      u64 _t_19 = task_node(e, FID_______Telomare_pexec_k93, WL_CONT, WL_IDX, 1);
      e.mem[_t_19 + 0] = _h_8;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k93, _t_19);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_20 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = _f_29;
      e.mem[_t_20 + 1] = _f_30;
      e.mem[_t_20 + 2] = term_pak(CID__________Spec_Atom, 0);
      e.mem[_t_20 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_20);
    }
    r0 = _f_29;
    r1 = _f_30;
    r2 = term_pak(CID__________Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k93)
    WL_POPN(1);
    Term _h_10 = STK(0);
    Term _h_9 = r0;
    WL_OPEN
    u64 _nd_3 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_3 + 0] = rfc_seal(e, _h_10);
    e.mem[_nd_3 + 1] = rfc_seal(e, _h_9);
    r0 = term_ctr(CID__________Spec_Pair, _nd_3);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k94)
    WL_POPN(3);
    Term _f_33 = STK(0);
    Term _f_34 = STK(1);
    Term _f_35 = STK(2);
    Term _h_11 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_11;
      STK(1) = FID_______Telomare_pexec_k95;
      WL_PUSHN(2);
    } else {
      u64 _t_22 = task_node(e, FID_______Telomare_pexec_k95, WL_CONT, WL_IDX, 1);
      e.mem[_t_22 + 0] = _h_11;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k95, _t_22);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_23 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_23 + 0] = _f_33;
      e.mem[_t_23 + 1] = _f_34;
      e.mem[_t_23 + 2] = _f_35;
      e.mem[_t_23 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_23);
    }
    r0 = _f_33;
    r1 = _f_34;
    r2 = _f_35;
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k95)
    WL_POPN(1);
    Term _h_13 = STK(0);
    Term _h_12 = r0;
    WL_OPEN
    u64 _nd_4 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_4 + 0] = rfc_seal(e, _h_13);
    e.mem[_nd_4 + 1] = rfc_seal(e, _h_12);
    r0 = term_ctr(CID__________Spec_Pair, _nd_4);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k96)
    Term _f_38 = STK(-2);
    Term _f_39 = STK(-1);
    Term _u_3 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_3;
    STK(1) = FID_______Telomare_pexec_k97;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_27 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_27 + 0] = _f_38;
      e.mem[_t_27 + 1] = _f_39;
      e.mem[_t_27 + 2] = term_pak(CID__________Spec_Atom, 0);
      e.mem[_t_27 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_27);
    }
    r0 = _f_38;
    r1 = _f_39;
    r2 = term_pak(CID__________Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k97)
    WL_POPN(3);
    Term _u_4 = STK(2);
    Term _v_6 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec_j96)) {
      u64 _t_28 = task_node(e, FID_______Telomare_pexec_j96, WL_CONT, WL_IDX, 0);
      e.mem[_t_28 + 0] = _u_4;
      e.mem[_t_28 + 1] = _v_6;
      return term_tsk(FID_______Telomare_pexec_j96, _t_28);
    }
    r0 = _u_4;
    r1 = _v_6;
    WL_JMP(FID_______Telomare_pexec_j96);
  }}

  WL_CASE(FID_______Telomare_pexec_j96)
    Term _u_5 = r0;
    Term _v_7 = r1;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_5 + 0] = rfc_seal(e, _u_5);
    e.mem[_nd_5 + 1] = rfc_seal(e, _v_7);
    r0 = term_ctr(CID__________Spec_Pair, _nd_5);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k99)
    Term _f_42 = STK(-3);
    Term _f_43 = STK(-2);
    Term _f_44 = STK(-1);
    Term _u_6 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_6;
    STK(1) = FID_______Telomare_pexec_k100;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_32 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_32 + 0] = _f_42;
      e.mem[_t_32 + 1] = _f_43;
      e.mem[_t_32 + 2] = _f_44;
      e.mem[_t_32 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_32);
    }
    r0 = _f_42;
    r1 = _f_43;
    r2 = _f_44;
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k100)
    WL_POPN(4);
    Term _u_7 = STK(3);
    Term _v_8 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec_j99)) {
      u64 _t_33 = task_node(e, FID_______Telomare_pexec_j99, WL_CONT, WL_IDX, 0);
      e.mem[_t_33 + 0] = _u_7;
      e.mem[_t_33 + 1] = _v_8;
      return term_tsk(FID_______Telomare_pexec_j99, _t_33);
    }
    r0 = _u_7;
    r1 = _v_8;
    WL_JMP(FID_______Telomare_pexec_j99);
  }}

  WL_CASE(FID_______Telomare_pexec_j99)
    Term _u_8 = r0;
    Term _v_9 = r1;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_6 + 0] = rfc_seal(e, _u_8);
    e.mem[_nd_6 + 1] = rfc_seal(e, _v_9);
    r0 = term_ctr(CID__________Spec_Pair, _nd_6);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k102)
    WL_POPN(1);
    Term _f_45 = STK(0);
    Term _h_14 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_14;
      STK(1) = FID_______Telomare_pexec_k103;
      WL_PUSHN(2);
    } else {
      u64 _t_36 = task_node(e, FID_______Telomare_pexec_k103, WL_CONT, WL_IDX, 1);
      e.mem[_t_36 + 0] = _h_14;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k103, _t_36);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_37 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_37 + 0] = _f_45;
      e.mem[_t_37 + 1] = term_pak(CID__________Spec_Atom, 0);
      e.mem[_t_37 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_37);
    }
    r0 = _f_45;
    r1 = term_pak(CID__________Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k103)
    WL_POPN(1);
    Term _h_16 = STK(0);
    Term _h_15 = r0;
    WL_OPEN
    u64 _nd_7 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_7 + 0] = rfc_seal(e, _h_16);
    e.mem[_nd_7 + 1] = rfc_seal(e, _h_15);
    r0 = term_ctr(CID__________Spec_Pair, _nd_7);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k104)
    WL_POPN(2);
    Term _f_48 = STK(0);
    Term _f_49 = STK(1);
    Term _h_17 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_17;
      STK(1) = FID_______Telomare_pexec_k105;
      WL_PUSHN(2);
    } else {
      u64 _t_40 = task_node(e, FID_______Telomare_pexec_k105, WL_CONT, WL_IDX, 1);
      e.mem[_t_40 + 0] = _h_17;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k105, _t_40);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_41 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_41 + 0] = _f_48;
      e.mem[_t_41 + 1] = _f_49;
      e.mem[_t_41 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_41);
    }
    r0 = _f_48;
    r1 = _f_49;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k105)
    WL_POPN(1);
    Term _h_19 = STK(0);
    Term _h_18 = r0;
    WL_OPEN
    u64 _nd_8 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_8 + 0] = rfc_seal(e, _h_19);
    e.mem[_nd_8 + 1] = rfc_seal(e, _h_18);
    r0 = term_ctr(CID__________Spec_Pair, _nd_8);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k106)
    WL_POPN(2);
    Term _f_54 = STK(0);
    Term _f_55 = STK(1);
    Term _h_20 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_20;
      STK(1) = FID_______Telomare_pexec_k107;
      WL_PUSHN(2);
    } else {
      u64 _t_43 = task_node(e, FID_______Telomare_pexec_k107, WL_CONT, WL_IDX, 1);
      e.mem[_t_43 + 0] = _h_20;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k107, _t_43);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_44 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_44 + 0] = _f_54;
      e.mem[_t_44 + 1] = _f_55;
      e.mem[_t_44 + 2] = term_pak(CID__________Spec_Atom, 0);
      e.mem[_t_44 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_44);
    }
    r0 = _f_54;
    r1 = _f_55;
    r2 = term_pak(CID__________Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k107)
    WL_POPN(1);
    Term _h_22 = STK(0);
    Term _h_21 = r0;
    WL_OPEN
    u64 _nd_9 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_9 + 0] = rfc_seal(e, _h_22);
    e.mem[_nd_9 + 1] = rfc_seal(e, _h_21);
    r0 = term_ctr(CID__________Spec_Pair, _nd_9);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k108)
    WL_POPN(3);
    Term _f_58 = STK(0);
    Term _f_59 = STK(1);
    Term _f_60 = STK(2);
    Term _h_23 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_23;
      STK(1) = FID_______Telomare_pexec_k109;
      WL_PUSHN(2);
    } else {
      u64 _t_46 = task_node(e, FID_______Telomare_pexec_k109, WL_CONT, WL_IDX, 1);
      e.mem[_t_46 + 0] = _h_23;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k109, _t_46);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_47 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_47 + 0] = _f_58;
      e.mem[_t_47 + 1] = _f_59;
      e.mem[_t_47 + 2] = _f_60;
      e.mem[_t_47 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_47);
    }
    r0 = _f_58;
    r1 = _f_59;
    r2 = _f_60;
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k109)
    WL_POPN(1);
    Term _h_25 = STK(0);
    Term _h_24 = r0;
    WL_OPEN
    u64 _nd_10 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_10 + 0] = rfc_seal(e, _h_25);
    e.mem[_nd_10 + 1] = rfc_seal(e, _h_24);
    r0 = term_ctr(CID__________Spec_Pair, _nd_10);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k110)
    Term _f_63 = STK(-2);
    Term _f_64 = STK(-1);
    Term _u_9 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_9;
    STK(1) = FID_______Telomare_pexec_k111;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_51 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_51 + 0] = _f_63;
      e.mem[_t_51 + 1] = _f_64;
      e.mem[_t_51 + 2] = term_pak(CID__________Spec_Atom, 0);
      e.mem[_t_51 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_51);
    }
    r0 = _f_63;
    r1 = _f_64;
    r2 = term_pak(CID__________Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k111)
    WL_POPN(3);
    Term _u_10 = STK(2);
    Term _v_10 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec_j110)) {
      u64 _t_52 = task_node(e, FID_______Telomare_pexec_j110, WL_CONT, WL_IDX, 0);
      e.mem[_t_52 + 0] = _u_10;
      e.mem[_t_52 + 1] = _v_10;
      return term_tsk(FID_______Telomare_pexec_j110, _t_52);
    }
    r0 = _u_10;
    r1 = _v_10;
    WL_JMP(FID_______Telomare_pexec_j110);
  }}

  WL_CASE(FID_______Telomare_pexec_j110)
    Term _u_11 = r0;
    Term _v_11 = r1;
    WL_OPEN
    u64 _nd_11 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_11 + 0] = rfc_seal(e, _u_11);
    e.mem[_nd_11 + 1] = rfc_seal(e, _v_11);
    r0 = term_ctr(CID__________Spec_Pair, _nd_11);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k113)
    Term _f_67 = STK(-3);
    Term _f_68 = STK(-2);
    Term _f_69 = STK(-1);
    Term _u_12 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_12;
    STK(1) = FID_______Telomare_pexec_k114;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_56 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_56 + 0] = _f_67;
      e.mem[_t_56 + 1] = _f_68;
      e.mem[_t_56 + 2] = _f_69;
      e.mem[_t_56 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_56);
    }
    r0 = _f_67;
    r1 = _f_68;
    r2 = _f_69;
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k114)
    WL_POPN(4);
    Term _u_13 = STK(3);
    Term _v_12 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec_j113)) {
      u64 _t_57 = task_node(e, FID_______Telomare_pexec_j113, WL_CONT, WL_IDX, 0);
      e.mem[_t_57 + 0] = _u_13;
      e.mem[_t_57 + 1] = _v_12;
      return term_tsk(FID_______Telomare_pexec_j113, _t_57);
    }
    r0 = _u_13;
    r1 = _v_12;
    WL_JMP(FID_______Telomare_pexec_j113);
  }}

  WL_CASE(FID_______Telomare_pexec_j113)
    Term _u_14 = r0;
    Term _v_13 = r1;
    WL_OPEN
    u64 _nd_12 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_12 + 0] = rfc_seal(e, _u_14);
    e.mem[_nd_12 + 1] = rfc_seal(e, _v_13);
    r0 = term_ctr(CID__________Spec_Pair, _nd_12);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k116)
    WL_POPN(1);
    Term _f_70 = STK(0);
    Term _h_26 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_26;
      STK(1) = FID_______Telomare_pexec_k117;
      WL_PUSHN(2);
    } else {
      u64 _t_60 = task_node(e, FID_______Telomare_pexec_k117, WL_CONT, WL_IDX, 1);
      e.mem[_t_60 + 0] = _h_26;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k117, _t_60);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_61 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_61 + 0] = _f_70;
      e.mem[_t_61 + 1] = term_pak(CID__________Spec_Atom, 0);
      e.mem[_t_61 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_61);
    }
    r0 = _f_70;
    r1 = term_pak(CID__________Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k117)
    WL_POPN(1);
    Term _h_28 = STK(0);
    Term _h_27 = r0;
    WL_OPEN
    u64 _nd_13 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_13 + 0] = rfc_seal(e, _h_28);
    e.mem[_nd_13 + 1] = rfc_seal(e, _h_27);
    r0 = term_ctr(CID__________Spec_Pair, _nd_13);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k118)
    WL_POPN(2);
    Term _f_73 = STK(0);
    Term _f_74 = STK(1);
    Term _h_29 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_29;
      STK(1) = FID_______Telomare_pexec_k119;
      WL_PUSHN(2);
    } else {
      u64 _t_64 = task_node(e, FID_______Telomare_pexec_k119, WL_CONT, WL_IDX, 1);
      e.mem[_t_64 + 0] = _h_29;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k119, _t_64);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_65 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_65 + 0] = _f_73;
      e.mem[_t_65 + 1] = _f_74;
      e.mem[_t_65 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_65);
    }
    r0 = _f_73;
    r1 = _f_74;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k119)
    WL_POPN(1);
    Term _h_31 = STK(0);
    Term _h_30 = r0;
    WL_OPEN
    u64 _nd_14 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_14 + 0] = rfc_seal(e, _h_31);
    e.mem[_nd_14 + 1] = rfc_seal(e, _h_30);
    r0 = term_ctr(CID__________Spec_Pair, _nd_14);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k120)
    Term _h_32 = r0;
    WL_OPEN
    u64 _nd_15 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_15 + 0] = rfc_seal(e, _h_32);
    e.mem[_nd_15 + 1] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
    r0 = term_ctr(CID__________Spec_Pair, _nd_15);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k121)
    Term _h_33 = r0;
    WL_OPEN
    u64 _nd_16 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_16 + 0] = rfc_seal(e, _h_33);
    e.mem[_nd_16 + 1] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
    r0 = term_ctr(CID__________Spec_Pair, _nd_16);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k122)
    Term _h_34 = r0;
    WL_OPEN
    u64 _nd_17 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_17 + 0] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
    e.mem[_nd_17 + 1] = rfc_seal(e, _h_34);
    r0 = term_ctr(CID__________Spec_Pair, _nd_17);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k123)
    Term _h_35 = r0;
    WL_OPEN
    u64 _nd_18 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_18 + 0] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
    e.mem[_nd_18 + 1] = rfc_seal(e, _h_35);
    r0 = term_ctr(CID__________Spec_Pair, _nd_18);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_pexec_k124)
    WL_POPN(3);
    Term _f_93 = STK(0);
    Term _f_94 = STK(1);
    Term _d_6 = STK(2);
    Term _h_36 = r0;
    WL_OPEN
    u32 _v_16 = 0;
    Term _o_7[1];
    if (spin_24(e, _o_7, _h_36) == 0) {
      return 0;
    }
    _v_16 = (u32)_o_7[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_75 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_75 + 0] = _f_93;
      e.mem[_t_75 + 1] = _f_94;
      e.mem[_t_75 + 2] = _d_6;
      e.mem[_t_75 + 3] = _v_16;
      return term_tsk(FID_______Telomare_pexec, _t_75);
    }
    r0 = _f_93;
    r1 = _f_94;
    r2 = _d_6;
    r3 = _v_16;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k125)
    WL_POPN(2);
    Term _f_97 = STK(0);
    Term _d_8 = STK(1);
    Term _h_37 = r0;
    WL_OPEN
    u32 _v_17 = 0;
    Term _o_8[1];
    if (spin_24(e, _o_8, _h_37) == 0) {
      return 0;
    }
    _v_17 = (u32)_o_8[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_78 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_78 + 0] = _f_97;
      e.mem[_t_78 + 1] = _d_8;
      e.mem[_t_78 + 2] = _v_17;
      return term_tsk(FID_______Telomare_exec, _t_78);
    }
    r0 = _f_97;
    r1 = _d_8;
    r2 = _v_17;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k126)
    WL_POPN(2);
    Term _f_108 = STK(0);
    Term _f_109 = STK(1);
    Term _h_38 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_84 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_84 + 0] = _f_108;
      e.mem[_t_84 + 1] = _f_109;
      e.mem[_t_84 + 2] = _h_38;
      e.mem[_t_84 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_84);
    }
    r0 = _f_108;
    r1 = _f_109;
    r2 = _h_38;
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pexec_k127)
    WL_POPN(1);
    Term _f_110 = STK(0);
    Term _h_39 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_87 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_87 + 0] = _f_110;
      e.mem[_t_87 + 1] = _h_39;
      e.mem[_t_87 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_87);
    }
    r0 = _f_110;
    r1 = _h_39;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k128)
    WL_POPN(2);
    Term _f_113 = STK(0);
    Term _f_114 = STK(1);
    Term _d1_0 = r0;
    WL_OPEN
    u32 _v_18 = 0;
    Term _o_9[1];
    if (spin_23(e, _o_9, _f_113, _d1_0) == 0) {
      return 0;
    }
    _v_18 = (u32)_o_9[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_90 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_90 + 0] = _f_114;
      e.mem[_t_90 + 1] = _d1_0;
      e.mem[_t_90 + 2] = _v_18;
      return term_tsk(FID_______Telomare_exec, _t_90);
    }
    r0 = _f_114;
    r1 = _d1_0;
    r2 = _v_18;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k129)
    WL_POPN(2);
    Term _f_117 = STK(0);
    Term _f_118 = STK(1);
    Term _d1_1 = r0;
    WL_OPEN
    u32 _v_19 = 0;
    Term _o_10[1];
    if (spin_23(e, _o_10, _f_117, _d1_1) == 0) {
      return 0;
    }
    _v_19 = (u32)_o_10[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_93 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_93 + 0] = _f_118;
      e.mem[_t_93 + 1] = _d1_1;
      e.mem[_t_93 + 2] = _v_19;
      return term_tsk(FID_______Telomare_exec, _t_93);
    }
    r0 = _f_118;
    r1 = _d1_1;
    r2 = _v_19;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k130)
    WL_POPN(2);
    Term _f_121 = STK(0);
    Term _f_122 = STK(1);
    Term _d1_2 = r0;
    WL_OPEN
    _d1_2 = term_keep(e, _d1_2, 1);
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_122;
      STK(1) = _d1_2;
      STK(2) = FID_______Telomare_pexec_k131;
      WL_PUSHN(3);
    } else {
      u64 _t_96 = task_node(e, FID_______Telomare_pexec_k131, WL_CONT, WL_IDX, 1);
      e.mem[_t_96 + 0] = _f_122;
      e.mem[_t_96 + 1] = _d1_2;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k131, _t_96);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_97 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_97 + 0] = _f_121;
      e.mem[_t_97 + 1] = _d1_2;
      e.mem[_t_97 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_97);
    }
    r0 = _f_121;
    r1 = _d1_2;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k131)
    WL_POPN(2);
    Term _f_123 = STK(0);
    Term _d1_3 = STK(1);
    Term _h_40 = r0;
    WL_OPEN
    u32 _v_20 = 0;
    Term _o_11[1];
    if (spin_24(e, _o_11, _h_40) == 0) {
      return 0;
    }
    _v_20 = (u32)_o_11[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_98 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_98 + 0] = _f_123;
      e.mem[_t_98 + 1] = _d1_3;
      e.mem[_t_98 + 2] = _v_20;
      return term_tsk(FID_______Telomare_exec, _t_98);
    }
    r0 = _f_123;
    r1 = _d1_3;
    r2 = _v_20;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k132)
    WL_POPN(2);
    Term _f_126 = STK(0);
    Term _f_127 = STK(1);
    Term _d1_4 = r0;
    WL_OPEN
    _d1_4 = term_keep(e, _d1_4, 1);
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_127;
      STK(1) = _d1_4;
      STK(2) = FID_______Telomare_pexec_k133;
      WL_PUSHN(3);
    } else {
      u64 _t_101 = task_node(e, FID_______Telomare_pexec_k133, WL_CONT, WL_IDX, 1);
      e.mem[_t_101 + 0] = _f_127;
      e.mem[_t_101 + 1] = _d1_4;
      WL_CONT = term_tsk(FID_______Telomare_pexec_k133, _t_101);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_102 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_102 + 0] = _f_126;
      e.mem[_t_102 + 1] = _d1_4;
      e.mem[_t_102 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_102);
    }
    r0 = _f_126;
    r1 = _d1_4;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_pexec_k133)
    WL_POPN(2);
    Term _f_128 = STK(0);
    Term _d1_5 = STK(1);
    Term _h_41 = r0;
    WL_OPEN
    u32 _v_21 = 0;
    Term _o_12[1];
    if (spin_24(e, _o_12, _h_41) == 0) {
      return 0;
    }
    _v_21 = (u32)_o_12[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_103 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_103 + 0] = _f_128;
      e.mem[_t_103 + 1] = _d1_5;
      e.mem[_t_103 + 2] = _v_21;
      return term_tsk(FID_______Telomare_exec, _t_103);
    }
    r0 = _f_128;
    r1 = _d1_5;
    r2 = _v_21;
    WL_JMP(FID_______Telomare_exec);
  }}

#if !DEVICE
  WL_CASE(FID_______Telomare_lseq)
    Term _a_0 = r0;
    Term _a_1 = r1;
    Term _b_0 = r2;
    Term _b_1 = r3;
    WL_OPEN
    Term _v_0 = 0;
    _b_0 = term_keep(e, _b_0, 1);
    Term _o_0[1];
    if (spin_25(e, _o_0, _b_0, _b_1) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    if (seq) {
      WL_ROOM(5);
      STK(0) = _a_0;
      STK(1) = _a_1;
      STK(2) = _b_0;
      STK(3) = _b_1;
      STK(4) = FID_______Telomare_lseq_k136;
      WL_PUSHN(5);
    } else {
      u64 _t_0 = task_node(e, FID_______Telomare_lseq_k136, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _a_0;
      e.mem[_t_0 + 1] = _a_1;
      e.mem[_t_0 + 2] = _b_0;
      e.mem[_t_0 + 3] = _b_1;
      WL_CONT = term_tsk(FID_______Telomare_lseq_k136, _t_0);
      WL_IDX = 4;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_maxw)) {
      u64 _t_1 = task_node(e, FID_______Telomare_maxw, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _v_0;
      return term_tsk(FID_______Telomare_maxw, _t_1);
    }
    r0 = _v_0;
    WL_JMP(FID_______Telomare_maxw);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lseq_k136)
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
    if (spin_25(e, _o_1, _a_2, _a_3) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    if (seq) {
      WL_ROOM(5);
      STK(0) = _a_2;
      STK(1) = _a_3;
      STK(2) = _b_2;
      STK(3) = _b_3;
      STK(4) = FID_______Telomare_lseq_k137;
      WL_PUSHN(5);
    } else {
      u64 _t_2 = task_node(e, FID_______Telomare_lseq_k137, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _a_2;
      e.mem[_t_2 + 1] = _a_3;
      e.mem[_t_2 + 2] = _b_2;
      e.mem[_t_2 + 3] = _b_3;
      WL_CONT = term_tsk(FID_______Telomare_lseq_k137, _t_2);
      WL_IDX = 4;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_mscale)) {
      u64 _t_3 = task_node(e, FID_______Telomare_mscale, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _h_0;
      e.mem[_t_3 + 1] = _v_1;
      return term_tsk(FID_______Telomare_mscale, _t_3);
    }
    r0 = _h_0;
    r1 = _v_1;
    WL_JMP(FID_______Telomare_mscale);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lseq_k137)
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
    if (spin_25(e, _o_2, _b_4, _b_5) == 0) {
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
      STK(5) = FID_______Telomare_lseq_k138;
      WL_PUSHN(6);
    } else {
      u64 _t_4 = task_node(e, FID_______Telomare_lseq_k138, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _a_4;
      e.mem[_t_4 + 1] = _a_5;
      e.mem[_t_4 + 2] = _b_4;
      e.mem[_t_4 + 3] = _b_5;
      e.mem[_t_4 + 4] = _h_1;
      WL_CONT = term_tsk(FID_______Telomare_lseq_k138, _t_4);
      WL_IDX = 5;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_maxw)) {
      u64 _t_5 = task_node(e, FID_______Telomare_maxw, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _v_2;
      return term_tsk(FID_______Telomare_maxw, _t_5);
    }
    r0 = _v_2;
    WL_JMP(FID_______Telomare_maxw);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lseq_k138)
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
    if (spin_26(e, _o_3, _a_6, _a_7) == 0) {
      return 0;
    }
    _v_3 = _o_3[0];
    Term _v_4 = 0;
    Term _o_4[1];
    if (spin_26(e, _o_4, _b_6, _b_7) == 0) {
      return 0;
    }
    _v_4 = _o_4[0];
    r0 = _h_3;
    r1 = nat_chk(e, nat_mul(e, _v_3, _h_2) + _v_4);
    WL_RETN(2);
  }}
#endif

  WL_CASE(FID_______Telomare_exec)
    Term _f_0 = r0;
    Term _d_0 = r1;
    u32 _c_0 = r2;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_______Telomare_Zap) {
      term_sink(e, _d_0);
      r0 = term_pak(CID__________Spec_Atom, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Get) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _o_0[1];
      if (spin_22(e, _o_0, _f_1, _d_0) == 0) {
        return 0;
      }
      r0 = _o_0[0];
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_On) {
      u64 _sp_1 = term_peek(e.mem, _f_0);
      Term _f_2 = e.mem[_sp_1 + 0];
      Term _f_3 = e.mem[_sp_1 + 1];
      Term _v_0 = 0;
      Term _o_1[1];
      if (spin_22(e, _o_1, _f_2, _d_0) == 0) {
        return 0;
      }
      _v_0 = _o_1[0];
      r0 = _f_3;
      r1 = _v_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_Seq) {
      u64 _sp_2 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_2 + 0];
      Term _f_5 = e.mem[_sp_2 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_______Telomare_exec_k146;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_______Telomare_exec_k146, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_5;
        WL_CONT = term_tsk(FID_______Telomare_exec_k146, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_4;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_Dup) {
      u64 _sp_3 = term_peek(e.mem, _f_0);
      Term _f_7 = e.mem[_sp_3 + 0];
      Term _f_8 = e.mem[_sp_3 + 1];
      _d_0 = term_keep(e, _d_0, 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_8;
        STK(1) = _d_0;
        STK(2) = FID_______Telomare_exec_k147;
        WL_PUSHN(3);
      } else {
        u64 _t_2 = task_node(e, FID_______Telomare_exec_k147, WL_CONT, WL_IDX, 1);
        e.mem[_t_2 + 0] = _f_8;
        e.mem[_t_2 + 1] = _d_0;
        WL_CONT = term_tsk(FID_______Telomare_exec_k147, _t_2);
        WL_IDX = 2;
      }
      r0 = _f_7;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_Par) {
      u64 _sp_4 = term_peek(e.mem, _f_0);
      Term _f_10 = e.mem[_sp_4 + 0];
      Term _f_11 = e.mem[_sp_4 + 1];
      if (term_aux(_d_0) == CID__________Spec_Atom) {
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_11;
          STK(1) = FID_______Telomare_exec_k149;
          WL_PUSHN(2);
        } else {
          u64 _t_5 = task_node(e, FID_______Telomare_exec_k149, WL_CONT, WL_IDX, 1);
          e.mem[_t_5 + 0] = _f_11;
          WL_CONT = term_tsk(FID_______Telomare_exec_k149, _t_5);
          WL_IDX = 1;
        }
        r0 = _f_10;
        r1 = term_pak(CID__________Spec_Atom, 0);
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_______Telomare_exec);
      } else {
        Term _fb_0[2];
        u64 _sp_5 = ctr_take(e, _d_0, 2, _fb_0);
        Term _f_13 = _fb_0[0];
        Term _f_14 = _fb_0[1];
        spare_free(e, cls_fit(2), _sp_5);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_11;
          STK(1) = _f_14;
          STK(2) = FID_______Telomare_exec_k151;
          WL_PUSHN(3);
        } else {
          u64 _t_8 = task_node(e, FID_______Telomare_exec_k151, WL_CONT, WL_IDX, 1);
          e.mem[_t_8 + 0] = _f_11;
          e.mem[_t_8 + 1] = _f_14;
          WL_CONT = term_tsk(FID_______Telomare_exec_k151, _t_8);
          WL_IDX = 2;
        }
        r0 = _f_10;
        r1 = _f_13;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Swp) {
      u64 _sp_6 = term_peek(e.mem, _f_0);
      Term _f_17 = e.mem[_sp_6 + 0];
      Term _f_18 = e.mem[_sp_6 + 1];
      if (term_aux(_d_0) == CID__________Spec_Atom) {
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_18;
          STK(1) = FID_______Telomare_exec_k153;
          WL_PUSHN(2);
        } else {
          u64 _t_11 = task_node(e, FID_______Telomare_exec_k153, WL_CONT, WL_IDX, 1);
          e.mem[_t_11 + 0] = _f_18;
          WL_CONT = term_tsk(FID_______Telomare_exec_k153, _t_11);
          WL_IDX = 1;
        }
        r0 = _f_17;
        r1 = term_pak(CID__________Spec_Atom, 0);
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_______Telomare_exec);
      } else {
        Term _fb_1[2];
        u64 _sp_7 = ctr_take(e, _d_0, 2, _fb_1);
        Term _f_20 = _fb_1[0];
        Term _f_21 = _fb_1[1];
        spare_free(e, cls_fit(2), _sp_7);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_18;
          STK(1) = _f_20;
          STK(2) = FID_______Telomare_exec_k155;
          WL_PUSHN(3);
        } else {
          u64 _t_14 = task_node(e, FID_______Telomare_exec_k155, WL_CONT, WL_IDX, 1);
          e.mem[_t_14 + 0] = _f_18;
          e.mem[_t_14 + 1] = _f_20;
          WL_CONT = term_tsk(FID_______Telomare_exec_k155, _t_14);
          WL_IDX = 2;
        }
        r0 = _f_17;
        r1 = _f_21;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_KR) {
      u64 _sp_8 = term_peek(e.mem, _f_0);
      Term _f_24 = e.mem[_sp_8 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_exec_k157;
        WL_PUSHN(1);
      } else {
        u64 _t_17 = task_node(e, FID_______Telomare_exec_k157, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_exec_k157, _t_17);
        WL_IDX = 0;
      }
      r0 = _f_24;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_KL) {
      u64 _sp_9 = term_peek(e.mem, _f_0);
      Term _f_25 = e.mem[_sp_9 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_exec_k158;
        WL_PUSHN(1);
      } else {
        u64 _t_18 = task_node(e, FID_______Telomare_exec_k158, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_exec_k158, _t_18);
        WL_IDX = 0;
      }
      r0 = _f_25;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_Sel) {
      u64 _sp_10 = term_peek(e.mem, _f_0);
      Term _f_26 = e.mem[_sp_10 + 0];
      Term _f_27 = e.mem[_sp_10 + 1];
      u32 _v_1 = 0;
      Term _o_2[1];
      if (spin_23(e, _o_2, _f_26, _d_0) == 0) {
        return 0;
      }
      _v_1 = (u32)_o_2[0];
      r0 = _f_27;
      r1 = _d_0;
      r2 = _v_1;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_Tst) {
      u64 _sp_11 = term_peek(e.mem, _f_0);
      Term _f_28 = e.mem[_sp_11 + 0];
      Term _f_29 = e.mem[_sp_11 + 1];
      _d_0 = term_keep(e, _d_0, 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_29;
        STK(1) = _d_0;
        STK(2) = FID_______Telomare_exec_k159;
        WL_PUSHN(3);
      } else {
        u64 _t_19 = task_node(e, FID_______Telomare_exec_k159, WL_CONT, WL_IDX, 1);
        e.mem[_t_19 + 0] = _f_29;
        e.mem[_t_19 + 1] = _d_0;
        WL_CONT = term_tsk(FID_______Telomare_exec_k159, _t_19);
        WL_IDX = 2;
      }
      r0 = _f_28;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_Alt) {
      u64 _sp_12 = term_peek(e.mem, _f_0);
      Term _f_31 = e.mem[_sp_12 + 0];
      Term _f_32 = e.mem[_sp_12 + 1];
      if (_c_0 == 1) {
        r0 = _f_31;
        r1 = _d_0;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_______Telomare_exec);
      } else {
        r0 = _f_32;
        r1 = _d_0;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Opt) {
      u64 _sp_13 = term_peek(e.mem, _f_0);
      Term _f_33 = e.mem[_sp_13 + 0];
      if (_c_0 == 1) {
        r0 = _f_33;
        r1 = _d_0;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_______Telomare_exec);
      } else {
        r0 = _d_0;
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Opn) {
      u64 _sp_14 = term_peek(e.mem, _f_0);
      Term _f_34 = e.mem[_sp_14 + 0];
      if (_c_0 == 1) {
        r0 = _d_0;
        WL_RETN(1);
      } else {
        r0 = _f_34;
        r1 = _d_0;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_______Telomare_exec);
      }
    } else if (term_aux(_f_0) == CID_______Telomare_Rep) {
      u64 _sp_15 = term_peek(e.mem, _f_0);
      Term _f_35 = e.mem[_sp_15 + 0];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_35;
        STK(1) = FID_______Telomare_exec_k160;
        WL_PUSHN(2);
      } else {
        u64 _t_21 = task_node(e, FID_______Telomare_exec_k160, WL_CONT, WL_IDX, 1);
        e.mem[_t_21 + 0] = _f_35;
        WL_CONT = term_tsk(FID_______Telomare_exec_k160, _t_21);
        WL_IDX = 1;
      }
      r0 = _f_35;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_TwW) {
      u64 _sp_16 = term_peek(e.mem, _f_0);
      Term _f_37 = e.mem[_sp_16 + 0];
      Term _f_38 = e.mem[_sp_16 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_37;
        STK(1) = _f_38;
        STK(2) = FID_______Telomare_exec_k161;
        WL_PUSHN(3);
      } else {
        u64 _t_23 = task_node(e, FID_______Telomare_exec_k161, WL_CONT, WL_IDX, 1);
        e.mem[_t_23 + 0] = _f_37;
        e.mem[_t_23 + 1] = _f_38;
        WL_CONT = term_tsk(FID_______Telomare_exec_k161, _t_23);
        WL_IDX = 2;
      }
      r0 = _f_38;
      r1 = _d_0;
      r2 = 1;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_TwU) {
      u64 _sp_17 = term_peek(e.mem, _f_0);
      Term _f_41 = e.mem[_sp_17 + 0];
      Term _f_42 = e.mem[_sp_17 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_41;
        STK(1) = _f_42;
        STK(2) = FID_______Telomare_exec_k162;
        WL_PUSHN(3);
      } else {
        u64 _t_25 = task_node(e, FID_______Telomare_exec_k162, WL_CONT, WL_IDX, 1);
        e.mem[_t_25 + 0] = _f_41;
        e.mem[_t_25 + 1] = _f_42;
        WL_CONT = term_tsk(FID_______Telomare_exec_k162, _t_25);
        WL_IDX = 2;
      }
      r0 = _f_42;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    } else if (term_aux(_f_0) == CID_______Telomare_TwGW) {
      u64 _sp_18 = term_peek(e.mem, _f_0);
      Term _f_45 = e.mem[_sp_18 + 0];
      Term _f_46 = e.mem[_sp_18 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_45;
        STK(1) = _f_46;
        STK(2) = FID_______Telomare_exec_k163;
        WL_PUSHN(3);
      } else {
        u64 _t_27 = task_node(e, FID_______Telomare_exec_k163, WL_CONT, WL_IDX, 1);
        e.mem[_t_27 + 0] = _f_45;
        e.mem[_t_27 + 1] = _f_46;
        WL_CONT = term_tsk(FID_______Telomare_exec_k163, _t_27);
        WL_IDX = 2;
      }
      r0 = _f_46;
      r1 = _d_0;
      r2 = 1;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    } else {
      u64 _sp_19 = term_peek(e.mem, _f_0);
      Term _f_50 = e.mem[_sp_19 + 0];
      Term _f_51 = e.mem[_sp_19 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_50;
        STK(1) = _f_51;
        STK(2) = FID_______Telomare_exec_k165;
        WL_PUSHN(3);
      } else {
        u64 _t_31 = task_node(e, FID_______Telomare_exec_k165, WL_CONT, WL_IDX, 1);
        e.mem[_t_31 + 0] = _f_50;
        e.mem[_t_31 + 1] = _f_51;
        WL_CONT = term_tsk(FID_______Telomare_exec_k165, _t_31);
        WL_IDX = 2;
      }
      r0 = _f_51;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_______Telomare_exec);
    }
    WL_SPUN
  }}

  WL_CASE(FID_______Telomare_exec_k146)
    WL_POPN(1);
    Term _f_6 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_1 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _f_6;
      e.mem[_t_1 + 1] = _h_0;
      e.mem[_t_1 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_1);
    }
    r0 = _f_6;
    r1 = _h_0;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k147)
    WL_POPN(2);
    Term _f_9 = STK(0);
    Term _d_1 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_1;
      STK(1) = FID_______Telomare_exec_k148;
      WL_PUSHN(2);
    } else {
      u64 _t_3 = task_node(e, FID_______Telomare_exec_k148, WL_CONT, WL_IDX, 1);
      e.mem[_t_3 + 0] = _h_1;
      WL_CONT = term_tsk(FID_______Telomare_exec_k148, _t_3);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_4 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_4 + 0] = _f_9;
      e.mem[_t_4 + 1] = _d_1;
      e.mem[_t_4 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_4);
    }
    r0 = _f_9;
    r1 = _d_1;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k148)
    WL_POPN(1);
    Term _h_3 = STK(0);
    Term _h_2 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_3);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_2);
    r0 = term_ctr(CID__________Spec_Pair, _nd_0);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_exec_k149)
    WL_POPN(1);
    Term _f_12 = STK(0);
    Term _h_4 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_4;
      STK(1) = FID_______Telomare_exec_k150;
      WL_PUSHN(2);
    } else {
      u64 _t_6 = task_node(e, FID_______Telomare_exec_k150, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _h_4;
      WL_CONT = term_tsk(FID_______Telomare_exec_k150, _t_6);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_7 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _f_12;
      e.mem[_t_7 + 1] = term_pak(CID__________Spec_Atom, 0);
      e.mem[_t_7 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_7);
    }
    r0 = _f_12;
    r1 = term_pak(CID__________Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k150)
    WL_POPN(1);
    Term _h_6 = STK(0);
    Term _h_5 = r0;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, _h_6);
    e.mem[_nd_1 + 1] = rfc_seal(e, _h_5);
    r0 = term_ctr(CID__________Spec_Pair, _nd_1);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_exec_k151)
    WL_POPN(2);
    Term _f_15 = STK(0);
    Term _f_16 = STK(1);
    Term _h_7 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_7;
      STK(1) = FID_______Telomare_exec_k152;
      WL_PUSHN(2);
    } else {
      u64 _t_9 = task_node(e, FID_______Telomare_exec_k152, WL_CONT, WL_IDX, 1);
      e.mem[_t_9 + 0] = _h_7;
      WL_CONT = term_tsk(FID_______Telomare_exec_k152, _t_9);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_10 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_10 + 0] = _f_15;
      e.mem[_t_10 + 1] = _f_16;
      e.mem[_t_10 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_10);
    }
    r0 = _f_15;
    r1 = _f_16;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k152)
    WL_POPN(1);
    Term _h_9 = STK(0);
    Term _h_8 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _h_9);
    e.mem[_nd_2 + 1] = rfc_seal(e, _h_8);
    r0 = term_ctr(CID__________Spec_Pair, _nd_2);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_exec_k153)
    WL_POPN(1);
    Term _f_19 = STK(0);
    Term _h_10 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_10;
      STK(1) = FID_______Telomare_exec_k154;
      WL_PUSHN(2);
    } else {
      u64 _t_12 = task_node(e, FID_______Telomare_exec_k154, WL_CONT, WL_IDX, 1);
      e.mem[_t_12 + 0] = _h_10;
      WL_CONT = term_tsk(FID_______Telomare_exec_k154, _t_12);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_13 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = _f_19;
      e.mem[_t_13 + 1] = term_pak(CID__________Spec_Atom, 0);
      e.mem[_t_13 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_13);
    }
    r0 = _f_19;
    r1 = term_pak(CID__________Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k154)
    WL_POPN(1);
    Term _h_12 = STK(0);
    Term _h_11 = r0;
    WL_OPEN
    u64 _nd_3 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_3 + 0] = rfc_seal(e, _h_12);
    e.mem[_nd_3 + 1] = rfc_seal(e, _h_11);
    r0 = term_ctr(CID__________Spec_Pair, _nd_3);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_exec_k155)
    WL_POPN(2);
    Term _f_22 = STK(0);
    Term _f_23 = STK(1);
    Term _h_13 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_13;
      STK(1) = FID_______Telomare_exec_k156;
      WL_PUSHN(2);
    } else {
      u64 _t_15 = task_node(e, FID_______Telomare_exec_k156, WL_CONT, WL_IDX, 1);
      e.mem[_t_15 + 0] = _h_13;
      WL_CONT = term_tsk(FID_______Telomare_exec_k156, _t_15);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_16 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_16 + 0] = _f_22;
      e.mem[_t_16 + 1] = _f_23;
      e.mem[_t_16 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_16);
    }
    r0 = _f_22;
    r1 = _f_23;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k156)
    WL_POPN(1);
    Term _h_15 = STK(0);
    Term _h_14 = r0;
    WL_OPEN
    u64 _nd_4 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_4 + 0] = rfc_seal(e, _h_15);
    e.mem[_nd_4 + 1] = rfc_seal(e, _h_14);
    r0 = term_ctr(CID__________Spec_Pair, _nd_4);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_exec_k157)
    Term _h_16 = r0;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_5 + 0] = rfc_seal(e, _h_16);
    e.mem[_nd_5 + 1] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
    r0 = term_ctr(CID__________Spec_Pair, _nd_5);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_exec_k158)
    Term _h_17 = r0;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_6 + 0] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
    e.mem[_nd_6 + 1] = rfc_seal(e, _h_17);
    r0 = term_ctr(CID__________Spec_Pair, _nd_6);
    WL_RETN(1);
  }}

  WL_CASE(FID_______Telomare_exec_k159)
    WL_POPN(2);
    Term _f_30 = STK(0);
    Term _d_2 = STK(1);
    Term _h_18 = r0;
    WL_OPEN
    u32 _v_2 = 0;
    Term _o_3[1];
    if (spin_24(e, _o_3, _h_18) == 0) {
      return 0;
    }
    _v_2 = (u32)_o_3[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_20 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = _f_30;
      e.mem[_t_20 + 1] = _d_2;
      e.mem[_t_20 + 2] = _v_2;
      return term_tsk(FID_______Telomare_exec, _t_20);
    }
    r0 = _f_30;
    r1 = _d_2;
    r2 = _v_2;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k160)
    WL_POPN(1);
    Term _f_36 = STK(0);
    Term _h_19 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_22 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_22 + 0] = _f_36;
      e.mem[_t_22 + 1] = _h_19;
      e.mem[_t_22 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_22);
    }
    r0 = _f_36;
    r1 = _h_19;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k161)
    WL_POPN(2);
    Term _f_39 = STK(0);
    Term _f_40 = STK(1);
    Term _d1_0 = r0;
    WL_OPEN
    u32 _v_3 = 0;
    Term _o_4[1];
    if (spin_23(e, _o_4, _f_39, _d1_0) == 0) {
      return 0;
    }
    _v_3 = (u32)_o_4[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_24 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_24 + 0] = _f_40;
      e.mem[_t_24 + 1] = _d1_0;
      e.mem[_t_24 + 2] = _v_3;
      return term_tsk(FID_______Telomare_exec, _t_24);
    }
    r0 = _f_40;
    r1 = _d1_0;
    r2 = _v_3;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k162)
    WL_POPN(2);
    Term _f_43 = STK(0);
    Term _f_44 = STK(1);
    Term _d1_1 = r0;
    WL_OPEN
    u32 _v_4 = 0;
    Term _o_5[1];
    if (spin_23(e, _o_5, _f_43, _d1_1) == 0) {
      return 0;
    }
    _v_4 = (u32)_o_5[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_26 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_26 + 0] = _f_44;
      e.mem[_t_26 + 1] = _d1_1;
      e.mem[_t_26 + 2] = _v_4;
      return term_tsk(FID_______Telomare_exec, _t_26);
    }
    r0 = _f_44;
    r1 = _d1_1;
    r2 = _v_4;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k163)
    WL_POPN(2);
    Term _f_47 = STK(0);
    Term _f_48 = STK(1);
    Term _d1_2 = r0;
    WL_OPEN
    _d1_2 = term_keep(e, _d1_2, 1);
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_48;
      STK(1) = _d1_2;
      STK(2) = FID_______Telomare_exec_k164;
      WL_PUSHN(3);
    } else {
      u64 _t_28 = task_node(e, FID_______Telomare_exec_k164, WL_CONT, WL_IDX, 1);
      e.mem[_t_28 + 0] = _f_48;
      e.mem[_t_28 + 1] = _d1_2;
      WL_CONT = term_tsk(FID_______Telomare_exec_k164, _t_28);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_29 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_29 + 0] = _f_47;
      e.mem[_t_29 + 1] = _d1_2;
      e.mem[_t_29 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_29);
    }
    r0 = _f_47;
    r1 = _d1_2;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k164)
    WL_POPN(2);
    Term _f_49 = STK(0);
    Term _d1_3 = STK(1);
    Term _h_20 = r0;
    WL_OPEN
    u32 _v_5 = 0;
    Term _o_6[1];
    if (spin_24(e, _o_6, _h_20) == 0) {
      return 0;
    }
    _v_5 = (u32)_o_6[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_30 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_30 + 0] = _f_49;
      e.mem[_t_30 + 1] = _d1_3;
      e.mem[_t_30 + 2] = _v_5;
      return term_tsk(FID_______Telomare_exec, _t_30);
    }
    r0 = _f_49;
    r1 = _d1_3;
    r2 = _v_5;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k165)
    WL_POPN(2);
    Term _f_52 = STK(0);
    Term _f_53 = STK(1);
    Term _d1_4 = r0;
    WL_OPEN
    _d1_4 = term_keep(e, _d1_4, 1);
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_53;
      STK(1) = _d1_4;
      STK(2) = FID_______Telomare_exec_k166;
      WL_PUSHN(3);
    } else {
      u64 _t_32 = task_node(e, FID_______Telomare_exec_k166, WL_CONT, WL_IDX, 1);
      e.mem[_t_32 + 0] = _f_53;
      e.mem[_t_32 + 1] = _d1_4;
      WL_CONT = term_tsk(FID_______Telomare_exec_k166, _t_32);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_33 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_33 + 0] = _f_52;
      e.mem[_t_33 + 1] = _d1_4;
      e.mem[_t_33 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_33);
    }
    r0 = _f_52;
    r1 = _d1_4;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_exec_k166)
    WL_POPN(2);
    Term _f_54 = STK(0);
    Term _d1_5 = STK(1);
    Term _h_21 = r0;
    WL_OPEN
    u32 _v_6 = 0;
    Term _o_7[1];
    if (spin_24(e, _o_7, _h_21) == 0) {
      return 0;
    }
    _v_6 = (u32)_o_7[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_34 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_34 + 0] = _f_54;
      e.mem[_t_34 + 1] = _d1_5;
      e.mem[_t_34 + 2] = _v_6;
      return term_tsk(FID_______Telomare_exec, _t_34);
    }
    r0 = _f_54;
    r1 = _d1_5;
    r2 = _v_6;
    WL_JMP(FID_______Telomare_exec);
  }}

  WL_CASE(FID_______Telomare_plan)
    Term _c_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_______Telomare_plan_k176;
      WL_PUSHN(1);
    } else {
      u64 _t_0 = task_node(e, FID_______Telomare_plan_k176, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_______Telomare_plan_k176, _t_0);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_weigh)) {
      u64 _t_1 = task_node(e, FID_______Telomare_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _c_0;
      return term_tsk(FID_______Telomare_weigh, _t_1);
    }
    r0 = _c_0;
    WL_JMP(FID_______Telomare_weigh);
  }}

  WL_CASE(FID_______Telomare_plan_k176)
    u32 _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    Term _o_0[1];
    if (spin_35(e, _o_0, _h_0, _h_1) == 0) {
      return 0;
    }
    r0 = _o_0[0];
    WL_RETN(1);
  }}

#if !DEVICE
  WL_CASE(FID_______Telomare_maxw)
    Term _m_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_m_0) == CID_______Telomare_W) {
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
        STK(2) = FID_______Telomare_maxw_k182;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_______Telomare_maxw_k182, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_1;
        e.mem[_t_0 + 1] = _f_3;
        WL_CONT = term_tsk(FID_______Telomare_maxw_k182, _t_0);
        WL_IDX = 2;
      }
      r0 = _f_2;
      _m_0 = r0;
      WL_AGAIN(FID_______Telomare_maxw);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_maxw_k182)
    WL_POPN(2);
    Term _f_4 = STK(0);
    Term _f_5 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_4;
      STK(1) = _h_0;
      STK(2) = FID_______Telomare_maxw_k183;
      WL_PUSHN(3);
    } else {
      u64 _t_1 = task_node(e, FID_______Telomare_maxw_k183, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _f_4;
      e.mem[_t_1 + 1] = _h_0;
      WL_CONT = term_tsk(FID_______Telomare_maxw_k183, _t_1);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_maxw)) {
      u64 _t_2 = task_node(e, FID_______Telomare_maxw, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_5;
      return term_tsk(FID_______Telomare_maxw, _t_2);
    }
    r0 = _f_5;
    WL_JMP(FID_______Telomare_maxw);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_maxw_k183)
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
  WL_CASE(FID_______Telomare_lin)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_______Telomare_Same) {
      r0 = term_ctr(CID_______Telomare_W, STAT_OFF + 3);
      r1 = 0;
      WL_RETN(2);
    } else if (term_aux(_f_0) == CID_______Telomare_Drop) {
      r0 = term_ctr(CID_______Telomare_W, STAT_OFF + 2);
      r1 = 0;
      WL_RETN(2);
    } else if (term_aux(_f_0) == CID_______Telomare_Both) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _f_2 = e.mem[_sp_0 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID_______Telomare_lin_k185;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_______Telomare_lin_k185, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID_______Telomare_lin_k185, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_lin);
    } else if (term_aux(_f_0) == CID_______Telomare_Left) {
      r0 = term_ctr(CID_______Telomare_MN, STAT_OFF + 4);
      r1 = 0;
      WL_RETN(2);
    } else if (term_aux(_f_0) == CID_______Telomare_Right) {
      r0 = term_ctr(CID_______Telomare_MN, STAT_OFF + 7);
      r1 = 0;
      WL_RETN(2);
    } else if (term_aux(_f_0) == CID_______Telomare_Then) {
      u64 _sp_1 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_1 + 0];
      Term _f_5 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_4;
        STK(1) = _f_5;
        STK(2) = FID_______Telomare_lin_k188;
        WL_PUSHN(3);
      } else {
        u64 _t_5 = task_node(e, FID_______Telomare_lin_k188, WL_CONT, WL_IDX, 1);
        e.mem[_t_5 + 0] = _f_4;
        e.mem[_t_5 + 1] = _f_5;
        WL_CONT = term_tsk(FID_______Telomare_lin_k188, _t_5);
        WL_IDX = 2;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_lin);
    } else if (term_aux(_f_0) == CID_______Telomare_If) {
      u64 _sp_7 = term_peek(e.mem, _f_0);
      Term _f_18 = e.mem[_sp_7 + 0];
      Term _f_19 = e.mem[_sp_7 + 1];
      r0 = _f_19;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_lin);
    } else if (term_aux(_f_0) == CID_______Telomare_Br) {
      u64 _sp_8 = term_peek(e.mem, _f_0);
      Term _f_20 = e.mem[_sp_8 + 0];
      Term _f_21 = e.mem[_sp_8 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_21;
        STK(1) = FID_______Telomare_lin_k190;
        WL_PUSHN(2);
      } else {
        u64 _t_14 = task_node(e, FID_______Telomare_lin_k190, WL_CONT, WL_IDX, 1);
        e.mem[_t_14 + 0] = _f_21;
        WL_CONT = term_tsk(FID_______Telomare_lin_k190, _t_14);
        WL_IDX = 1;
      }
      r0 = _f_20;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_lin);
    } else {
      u64 _sp_9 = term_peek(e.mem, _f_0);
      Term _f_23 = e.mem[_sp_9 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_lin_k193;
        WL_PUSHN(1);
      } else {
        u64 _t_19 = task_node(e, FID_______Telomare_lin_k193, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_lin_k193, _t_19);
        WL_IDX = 0;
      }
      r0 = _f_23;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_lin);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lin_k185)
    WL_POPN(1);
    Term _f_3 = STK(0);
    Term _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_0;
      STK(1) = _h_1;
      STK(2) = FID_______Telomare_lin_k186;
      WL_PUSHN(3);
    } else {
      u64 _t_1 = task_node(e, FID_______Telomare_lin_k186, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      e.mem[_t_1 + 1] = _h_1;
      WL_CONT = term_tsk(FID_______Telomare_lin_k186, _t_1);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_lin)) {
      u64 _t_2 = task_node(e, FID_______Telomare_lin, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID_______Telomare_lin, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID_______Telomare_lin);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lin_k186)
    WL_POPN(2);
    Term _h_4 = STK(0);
    Term _h_5 = STK(1);
    Term _h_2 = r0;
    Term _h_3 = r1;
    WL_OPEN
    Term _v_0 = 0;
    _h_4 = term_keep(e, _h_4, 1);
    Term _o_0[1];
    if (spin_25(e, _o_0, _h_4, _h_5) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    Term _v_1 = 0;
    _h_2 = term_keep(e, _h_2, 1);
    Term _o_1[1];
    if (spin_25(e, _o_1, _h_2, _h_3) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    if (seq) {
      WL_ROOM(5);
      STK(0) = _h_4;
      STK(1) = _h_5;
      STK(2) = _h_2;
      STK(3) = _h_3;
      STK(4) = FID_______Telomare_lin_k187;
      WL_PUSHN(5);
    } else {
      u64 _t_3 = task_node(e, FID_______Telomare_lin_k187, WL_CONT, WL_IDX, 1);
      e.mem[_t_3 + 0] = _h_4;
      e.mem[_t_3 + 1] = _h_5;
      e.mem[_t_3 + 2] = _h_2;
      e.mem[_t_3 + 3] = _h_3;
      WL_CONT = term_tsk(FID_______Telomare_lin_k187, _t_3);
      WL_IDX = 4;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_madd)) {
      u64 _t_4 = task_node(e, FID_______Telomare_madd, WL_CONT, WL_IDX, 0);
      e.mem[_t_4 + 0] = _v_0;
      e.mem[_t_4 + 1] = _v_1;
      return term_tsk(FID_______Telomare_madd, _t_4);
    }
    r0 = _v_0;
    r1 = _v_1;
    WL_JMP(FID_______Telomare_madd);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lin_k187)
    WL_POPN(4);
    Term _h_7 = STK(0);
    Term _h_8 = STK(1);
    Term _h_9 = STK(2);
    Term _h_10 = STK(3);
    Term _h_6 = r0;
    WL_OPEN
    Term _v_2 = 0;
    Term _o_2[1];
    if (spin_26(e, _o_2, _h_7, _h_8) == 0) {
      return 0;
    }
    _v_2 = _o_2[0];
    Term _v_3 = 0;
    Term _o_3[1];
    if (spin_26(e, _o_3, _h_9, _h_10) == 0) {
      return 0;
    }
    _v_3 = _o_3[0];
    r0 = _h_6;
    r1 = nat_chk(e, nat_chk(e, _v_2 + _v_3) + 1);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lin_k188)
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
      STK(3) = FID_______Telomare_lin_k189;
      WL_PUSHN(4);
    } else {
      u64 _t_6 = task_node(e, FID_______Telomare_lin_k189, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _f_6;
      e.mem[_t_6 + 1] = _h_11;
      e.mem[_t_6 + 2] = _h_12;
      WL_CONT = term_tsk(FID_______Telomare_lin_k189, _t_6);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_lin)) {
      u64 _t_7 = task_node(e, FID_______Telomare_lin, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _f_7;
      return term_tsk(FID_______Telomare_lin, _t_7);
    }
    r0 = _f_7;
    WL_JMP(FID_______Telomare_lin);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lin_k189)
    WL_POPN(3);
    Term _f_8 = STK(0);
    Term _h_15 = STK(1);
    Term _h_16 = STK(2);
    Term _h_13 = r0;
    Term _h_14 = r1;
    WL_OPEN
    if (term_aux(_f_8) == CID_______Telomare_Same) {
      term_sink(e, _h_15);
      r0 = _h_13;
      r1 = _h_14;
      WL_RETN(2);
    } else if (term_aux(_f_8) == CID_______Telomare_Drop) {
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_lseq)) {
        u64 _t_8 = task_node(e, FID_______Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_8 + 0] = _h_15;
        e.mem[_t_8 + 1] = _h_16;
        e.mem[_t_8 + 2] = _h_13;
        e.mem[_t_8 + 3] = _h_14;
        return term_tsk(FID_______Telomare_lseq, _t_8);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_______Telomare_lseq);
    } else if (term_aux(_f_8) == CID_______Telomare_Both) {
      u64 _sp_2 = term_peek(e.mem, _f_8);
      Term _f_9 = e.mem[_sp_2 + 0];
      Term _f_10 = e.mem[_sp_2 + 1];
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_lseq)) {
        u64 _t_9 = task_node(e, FID_______Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_9 + 0] = _h_15;
        e.mem[_t_9 + 1] = _h_16;
        e.mem[_t_9 + 2] = _h_13;
        e.mem[_t_9 + 3] = _h_14;
        return term_tsk(FID_______Telomare_lseq, _t_9);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_______Telomare_lseq);
    } else if (term_aux(_f_8) == CID_______Telomare_Left) {
      term_sink(e, _h_15);
      Term _v_4 = 0;
      _h_13 = term_keep(e, _h_13, 1);
      Term _o_4[1];
      if (spin_25(e, _o_4, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_4 = _o_4[0];
      u64 _nd_0 = heap_alloc(e, cls_fit(3));
      e.mem[_nd_0 + 0] = rfc_seal(e, 0);
      e.mem[_nd_0 + 1] = rfc_seal(e, _v_4);
      e.mem[_nd_0 + 2] = rfc_seal(e, term_ctr(CID_______Telomare_W, STAT_OFF + 2));
      Term _v_5 = 0;
      Term _o_5[1];
      if (spin_26(e, _o_5, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_5 = _o_5[0];
      r0 = term_ctr(CID_______Telomare_MN, _nd_0);
      r1 = _v_5;
      WL_RETN(2);
    } else if (term_aux(_f_8) == CID_______Telomare_Right) {
      term_sink(e, _h_15);
      Term _v_6 = 0;
      _h_13 = term_keep(e, _h_13, 1);
      Term _o_6[1];
      if (spin_25(e, _o_6, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_6 = _o_6[0];
      u64 _nd_1 = heap_alloc(e, cls_fit(3));
      e.mem[_nd_1 + 0] = rfc_seal(e, 0);
      e.mem[_nd_1 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_W, STAT_OFF + 2));
      e.mem[_nd_1 + 2] = rfc_seal(e, _v_6);
      Term _v_7 = 0;
      Term _o_7[1];
      if (spin_26(e, _o_7, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_7 = _o_7[0];
      r0 = term_ctr(CID_______Telomare_MN, _nd_1);
      r1 = _v_7;
      WL_RETN(2);
    } else if (term_aux(_f_8) == CID_______Telomare_Then) {
      u64 _sp_3 = term_peek(e.mem, _f_8);
      Term _f_11 = e.mem[_sp_3 + 0];
      Term _f_12 = e.mem[_sp_3 + 1];
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_lseq)) {
        u64 _t_10 = task_node(e, FID_______Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_10 + 0] = _h_15;
        e.mem[_t_10 + 1] = _h_16;
        e.mem[_t_10 + 2] = _h_13;
        e.mem[_t_10 + 3] = _h_14;
        return term_tsk(FID_______Telomare_lseq, _t_10);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_______Telomare_lseq);
    } else if (term_aux(_f_8) == CID_______Telomare_If) {
      u64 _sp_4 = term_peek(e.mem, _f_8);
      Term _f_13 = e.mem[_sp_4 + 0];
      Term _f_14 = e.mem[_sp_4 + 1];
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_lseq)) {
        u64 _t_11 = task_node(e, FID_______Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_11 + 0] = _h_15;
        e.mem[_t_11 + 1] = _h_16;
        e.mem[_t_11 + 2] = _h_13;
        e.mem[_t_11 + 3] = _h_14;
        return term_tsk(FID_______Telomare_lseq, _t_11);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_______Telomare_lseq);
    } else if (term_aux(_f_8) == CID_______Telomare_Br) {
      u64 _sp_5 = term_peek(e.mem, _f_8);
      Term _f_15 = e.mem[_sp_5 + 0];
      Term _f_16 = e.mem[_sp_5 + 1];
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_lseq)) {
        u64 _t_12 = task_node(e, FID_______Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_12 + 0] = _h_15;
        e.mem[_t_12 + 1] = _h_16;
        e.mem[_t_12 + 2] = _h_13;
        e.mem[_t_12 + 3] = _h_14;
        return term_tsk(FID_______Telomare_lseq, _t_12);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_______Telomare_lseq);
    } else {
      u64 _sp_6 = term_peek(e.mem, _f_8);
      Term _f_17 = e.mem[_sp_6 + 0];
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_lseq)) {
        u64 _t_13 = task_node(e, FID_______Telomare_lseq, WL_CONT, WL_IDX, 0);
        e.mem[_t_13 + 0] = _h_15;
        e.mem[_t_13 + 1] = _h_16;
        e.mem[_t_13 + 2] = _h_13;
        e.mem[_t_13 + 3] = _h_14;
        return term_tsk(FID_______Telomare_lseq, _t_13);
      }
      r0 = _h_15;
      r1 = _h_16;
      r2 = _h_13;
      r3 = _h_14;
      WL_JMP(FID_______Telomare_lseq);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lin_k190)
    WL_POPN(1);
    Term _f_22 = STK(0);
    Term _h_17 = r0;
    Term _h_18 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_17;
      STK(1) = _h_18;
      STK(2) = FID_______Telomare_lin_k191;
      WL_PUSHN(3);
    } else {
      u64 _t_15 = task_node(e, FID_______Telomare_lin_k191, WL_CONT, WL_IDX, 1);
      e.mem[_t_15 + 0] = _h_17;
      e.mem[_t_15 + 1] = _h_18;
      WL_CONT = term_tsk(FID_______Telomare_lin_k191, _t_15);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_lin)) {
      u64 _t_16 = task_node(e, FID_______Telomare_lin, WL_CONT, WL_IDX, 0);
      e.mem[_t_16 + 0] = _f_22;
      return term_tsk(FID_______Telomare_lin, _t_16);
    }
    r0 = _f_22;
    WL_JMP(FID_______Telomare_lin);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lin_k191)
    WL_POPN(2);
    Term _h_21 = STK(0);
    Term _h_22 = STK(1);
    Term _h_19 = r0;
    Term _h_20 = r1;
    WL_OPEN
    Term _v_8 = 0;
    _h_21 = term_keep(e, _h_21, 1);
    Term _o_8[1];
    if (spin_25(e, _o_8, _h_21, _h_22) == 0) {
      return 0;
    }
    _v_8 = _o_8[0];
    Term _v_9 = 0;
    _h_19 = term_keep(e, _h_19, 1);
    Term _o_9[1];
    if (spin_25(e, _o_9, _h_19, _h_20) == 0) {
      return 0;
    }
    _v_9 = _o_9[0];
    if (seq) {
      WL_ROOM(5);
      STK(0) = _h_21;
      STK(1) = _h_22;
      STK(2) = _h_19;
      STK(3) = _h_20;
      STK(4) = FID_______Telomare_lin_k192;
      WL_PUSHN(5);
    } else {
      u64 _t_17 = task_node(e, FID_______Telomare_lin_k192, WL_CONT, WL_IDX, 1);
      e.mem[_t_17 + 0] = _h_21;
      e.mem[_t_17 + 1] = _h_22;
      e.mem[_t_17 + 2] = _h_19;
      e.mem[_t_17 + 3] = _h_20;
      WL_CONT = term_tsk(FID_______Telomare_lin_k192, _t_17);
      WL_IDX = 4;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_mmax)) {
      u64 _t_18 = task_node(e, FID_______Telomare_mmax, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = _v_8;
      e.mem[_t_18 + 1] = _v_9;
      return term_tsk(FID_______Telomare_mmax, _t_18);
    }
    r0 = _v_8;
    r1 = _v_9;
    WL_JMP(FID_______Telomare_mmax);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lin_k192)
    WL_POPN(4);
    Term _h_24 = STK(0);
    Term _h_25 = STK(1);
    Term _h_26 = STK(2);
    Term _h_27 = STK(3);
    Term _h_23 = r0;
    WL_OPEN
    Term _v_10 = 0;
    Term _o_10[1];
    if (spin_26(e, _o_10, _h_24, _h_25) == 0) {
      return 0;
    }
    _v_10 = _o_10[0];
    Term _v_11 = 0;
    Term _o_11[1];
    if (spin_26(e, _o_11, _h_26, _h_27) == 0) {
      return 0;
    }
    _v_11 = _o_11[0];
    r0 = _h_23;
    r1 = (_v_10 > _v_11 ? _v_10 : _v_11);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_lin_k193)
    Term _a_0 = r0;
    Term _a_1 = r1;
    WL_OPEN
    _a_0 = term_keep(e, _a_0, 1);
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_lseq)) {
      u64 _t_20 = task_node(e, FID_______Telomare_lseq, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = _a_0;
      e.mem[_t_20 + 1] = _a_1;
      e.mem[_t_20 + 2] = _a_0;
      e.mem[_t_20 + 3] = _a_1;
      return term_tsk(FID_______Telomare_lseq, _t_20);
    }
    r0 = _a_0;
    r1 = _a_1;
    r2 = _a_0;
    r3 = _a_1;
    WL_JMP(FID_______Telomare_lseq);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_compile)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_______Telomare_Same) {
      r0 = 0;
      r1 = term_pak(CID_______Telomare_PEnd, 0);
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID_______Telomare_Drop) {
      r0 = 1;
      r1 = 0;
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID_______Telomare_Both) {
      u64 _sp_0 = term_loc(_f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _f_2 = e.mem[_sp_0 + 1];
      heap_free(e, cls_fit(2), _sp_0);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID_______Telomare_compile_k202;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_______Telomare_compile_k202, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID_______Telomare_compile_k202, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_compile);
    } else if (term_aux(_f_0) == CID_______Telomare_Left) {
      r0 = 0;
      r1 = term_ctr(CID_______Telomare_PL, STAT_OFF + 0);
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID_______Telomare_Right) {
      r0 = 0;
      r1 = term_ctr(CID_______Telomare_PR, STAT_OFF + 0);
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID_______Telomare_Then) {
      u64 _sp_1 = term_loc(_f_0);
      Term _f_4 = e.mem[_sp_1 + 0];
      Term _f_5 = e.mem[_sp_1 + 1];
      heap_free(e, cls_fit(2), _sp_1);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_______Telomare_compile_k204;
        WL_PUSHN(2);
      } else {
        u64 _t_3 = task_node(e, FID_______Telomare_compile_k204, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_5;
        WL_CONT = term_tsk(FID_______Telomare_compile_k204, _t_3);
        WL_IDX = 1;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_compile);
    } else if (term_aux(_f_0) == CID_______Telomare_If) {
      u64 _sp_2 = term_loc(_f_0);
      Term _f_7 = e.mem[_sp_2 + 0];
      Term _f_8 = e.mem[_sp_2 + 1];
      heap_free(e, cls_fit(2), _sp_2);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_8;
        STK(1) = FID_______Telomare_compile_k208;
        WL_PUSHN(2);
      } else {
        u64 _t_10 = task_node(e, FID_______Telomare_compile_k208, WL_CONT, WL_IDX, 1);
        e.mem[_t_10 + 0] = _f_8;
        WL_CONT = term_tsk(FID_______Telomare_compile_k208, _t_10);
        WL_IDX = 1;
      }
      r0 = _f_7;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_compile);
    } else if (term_aux(_f_0) == CID_______Telomare_Br) {
      u64 _sp_3 = term_loc(_f_0);
      Term _f_10 = e.mem[_sp_3 + 0];
      Term _f_11 = e.mem[_sp_3 + 1];
      heap_free(e, cls_fit(2), _sp_3);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_11;
        STK(1) = FID_______Telomare_compile_k210;
        WL_PUSHN(2);
      } else {
        u64 _t_16 = task_node(e, FID_______Telomare_compile_k210, WL_CONT, WL_IDX, 1);
        e.mem[_t_16 + 0] = _f_11;
        WL_CONT = term_tsk(FID_______Telomare_compile_k210, _t_16);
        WL_IDX = 1;
      }
      r0 = _f_10;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_compile);
    } else {
      u64 _sp_4 = term_loc(_f_0);
      Term _f_13 = e.mem[_sp_4 + 0];
      heap_free(e, cls_fit(1), _sp_4);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_compile_k212;
        WL_PUSHN(1);
      } else {
        u64 _t_19 = task_node(e, FID_______Telomare_compile_k212, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_compile_k212, _t_19);
        WL_IDX = 0;
      }
      r0 = _f_13;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_compile);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_compile_k202)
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
      STK(3) = FID_______Telomare_compile_k203;
      WL_PUSHN(4);
    } else {
      u64 _t_1 = task_node(e, FID_______Telomare_compile_k203, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      e.mem[_t_1 + 1] = _h_1;
      e.mem[_t_1 + 2] = _h_2;
      WL_CONT = term_tsk(FID_______Telomare_compile_k203, _t_1);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_compile)) {
      u64 _t_2 = task_node(e, FID_______Telomare_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID_______Telomare_compile, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID_______Telomare_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_compile_k203)
    WL_POPN(3);
    u32 _h_6 = STK(0);
    Term _h_7 = STK(1);
    Term _h_8 = STK(2);
    u32 _h_3 = r0;
    Term _h_4 = r1;
    Term _h_5 = r2;
    WL_OPEN
    Term _o_3[3];
    if (spin_39(e, _o_3, _h_6, _h_7, _h_8, _h_3, _h_4, _h_5) == 0) {
      return 0;
    }
    r0 = (u32)_o_3[0];
    r1 = _o_3[1];
    r2 = _o_3[2];
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_compile_k204)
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
      STK(3) = FID_______Telomare_compile_k205;
      WL_PUSHN(4);
    } else {
      u64 _t_4 = task_node(e, FID_______Telomare_compile_k205, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_9;
      e.mem[_t_4 + 1] = _h_10;
      e.mem[_t_4 + 2] = _h_11;
      WL_CONT = term_tsk(FID_______Telomare_compile_k205, _t_4);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_compile)) {
      u64 _t_5 = task_node(e, FID_______Telomare_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      return term_tsk(FID_______Telomare_compile, _t_5);
    }
    r0 = _f_6;
    WL_JMP(FID_______Telomare_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_compile_k205)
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
          STK(0) = FID_______Telomare_compile_k206;
          WL_PUSHN(1);
        } else {
          u64 _t_6 = task_node(e, FID_______Telomare_compile_k206, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_______Telomare_compile_k206, _t_6);
          WL_IDX = 0;
        }
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_cat)) {
          u64 _t_7 = task_node(e, FID_______Telomare_cat, WL_CONT, WL_IDX, 0);
          e.mem[_t_7 + 0] = _h_16;
          e.mem[_t_7 + 1] = _h_13;
          return term_tsk(FID_______Telomare_cat, _t_7);
        }
        r0 = _h_16;
        r1 = _h_13;
        WL_JMP(FID_______Telomare_cat);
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
          STK(1) = FID_______Telomare_compile_k207;
          WL_PUSHN(2);
        } else {
          u64 _t_8 = task_node(e, FID_______Telomare_compile_k207, WL_CONT, WL_IDX, 1);
          e.mem[_t_8 + 0] = _h_14;
          WL_CONT = term_tsk(FID_______Telomare_compile_k207, _t_8);
          WL_IDX = 1;
        }
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_cat)) {
          u64 _t_9 = task_node(e, FID_______Telomare_cat, WL_CONT, WL_IDX, 0);
          e.mem[_t_9 + 0] = _h_16;
          e.mem[_t_9 + 1] = _h_13;
          return term_tsk(FID_______Telomare_cat, _t_9);
        }
        r0 = _h_16;
        r1 = _h_13;
        WL_JMP(FID_______Telomare_cat);
      } else if (_h_12 == 3) {
        u64 _nd_0 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_0 + 0] = rfc_seal(e, _h_13);
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_______Telomare_Opt, _nd_0);
        WL_RETN(3);
      } else if (_h_12 == 4) {
        u64 _nd_1 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_1 + 0] = rfc_seal(e, _h_13);
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_______Telomare_Opn, _nd_1);
        WL_RETN(3);
      } else if (_h_12 == 5) {
        u64 _nd_2 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_2 + 0] = rfc_seal(e, _h_14);
        u64 _nd_3 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_3 + 0] = rfc_seal(e, _h_13);
        e.mem[_nd_3 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_2));
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_______Telomare_Sel, _nd_3);
        WL_RETN(3);
      } else if (_h_12 == 6) {
        u64 _nd_4 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_4 + 0] = rfc_seal(e, _h_14);
        u64 _nd_5 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_5 + 0] = rfc_seal(e, _h_13);
        e.mem[_nd_5 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_4));
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_______Telomare_Sel, _nd_5);
        WL_RETN(3);
      } else if (_h_12 == 7) {
        u64 _nd_6 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_6 + 0] = rfc_seal(e, _h_14);
        u64 _nd_7 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_7 + 0] = rfc_seal(e, _h_13);
        e.mem[_nd_7 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_6));
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_______Telomare_Tst, _nd_7);
        WL_RETN(3);
      } else if (_h_12 == 8) {
        u64 _nd_8 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_8 + 0] = rfc_seal(e, _h_14);
        u64 _nd_9 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_9 + 0] = rfc_seal(e, _h_13);
        e.mem[_nd_9 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_8));
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_______Telomare_Tst, _nd_9);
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
      if (spin_29(e, _o_4, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_4 = _o_4[0];
      u64 _nd_10 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_10 + 0] = rfc_seal(e, term_pak(CID_______Telomare_Zap, 0));
      e.mem[_nd_10 + 1] = rfc_seal(e, _v_4);
      r0 = 9;
      r1 = term_ctr(CID_______Telomare_Seq, _nd_10);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 2) {
      Term _v_5 = 0;
      Term _o_5[1];
      if (spin_29(e, _o_5, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_5 = _o_5[0];
      u64 _nd_11 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_11 + 0] = rfc_seal(e, _h_17);
      e.mem[_nd_11 + 1] = rfc_seal(e, _v_5);
      r0 = 2;
      r1 = _h_16;
      r2 = term_ctr(CID_______Telomare_Seq, _nd_11);
      WL_RETN(3);
    } else if (_h_15 == 3) {
      u64 _nd_12 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_12 + 0] = rfc_seal(e, _h_16);
      Term _v_6 = 0;
      Term _o_6[1];
      if (spin_29(e, _o_6, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_6 = _o_6[0];
      u64 _nd_13 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_13 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_12));
      e.mem[_nd_13 + 1] = rfc_seal(e, _v_6);
      r0 = 9;
      r1 = term_ctr(CID_______Telomare_Seq, _nd_13);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 4) {
      u64 _nd_14 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_14 + 0] = rfc_seal(e, _h_16);
      Term _v_7 = 0;
      Term _o_7[1];
      if (spin_29(e, _o_7, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_7 = _o_7[0];
      u64 _nd_15 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_15 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_14));
      e.mem[_nd_15 + 1] = rfc_seal(e, _v_7);
      r0 = 9;
      r1 = term_ctr(CID_______Telomare_Seq, _nd_15);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 5) {
      u64 _nd_16 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_16 + 0] = rfc_seal(e, _h_17);
      u64 _nd_17 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_17 + 0] = rfc_seal(e, _h_16);
      e.mem[_nd_17 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_16));
      Term _v_8 = 0;
      Term _o_8[1];
      if (spin_29(e, _o_8, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_8 = _o_8[0];
      u64 _nd_18 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_18 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_Sel, _nd_17));
      e.mem[_nd_18 + 1] = rfc_seal(e, _v_8);
      r0 = 9;
      r1 = term_ctr(CID_______Telomare_Seq, _nd_18);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 6) {
      u64 _nd_19 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_19 + 0] = rfc_seal(e, _h_17);
      u64 _nd_20 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_20 + 0] = rfc_seal(e, _h_16);
      e.mem[_nd_20 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_19));
      Term _v_9 = 0;
      Term _o_9[1];
      if (spin_29(e, _o_9, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_9 = _o_9[0];
      u64 _nd_21 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_21 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_Sel, _nd_20));
      e.mem[_nd_21 + 1] = rfc_seal(e, _v_9);
      r0 = 9;
      r1 = term_ctr(CID_______Telomare_Seq, _nd_21);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 7) {
      u64 _nd_22 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_22 + 0] = rfc_seal(e, _h_17);
      u64 _nd_23 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_23 + 0] = rfc_seal(e, _h_16);
      e.mem[_nd_23 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opt, _nd_22));
      Term _v_10 = 0;
      Term _o_10[1];
      if (spin_29(e, _o_10, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_10 = _o_10[0];
      u64 _nd_24 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_24 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_Tst, _nd_23));
      e.mem[_nd_24 + 1] = rfc_seal(e, _v_10);
      r0 = 9;
      r1 = term_ctr(CID_______Telomare_Seq, _nd_24);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 8) {
      u64 _nd_25 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_25 + 0] = rfc_seal(e, _h_17);
      u64 _nd_26 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_26 + 0] = rfc_seal(e, _h_16);
      e.mem[_nd_26 + 1] = rfc_seal(e, term_ctr(CID_______Telomare_Opn, _nd_25));
      Term _v_11 = 0;
      Term _o_11[1];
      if (spin_29(e, _o_11, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_11 = _o_11[0];
      u64 _nd_27 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_27 + 0] = rfc_seal(e, term_ctr(CID_______Telomare_Tst, _nd_26));
      e.mem[_nd_27 + 1] = rfc_seal(e, _v_11);
      r0 = 9;
      r1 = term_ctr(CID_______Telomare_Seq, _nd_27);
      r2 = 0;
      WL_RETN(3);
    } else {
      Term _v_12 = 0;
      Term _o_12[1];
      if (spin_29(e, _o_12, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_12 = _o_12[0];
      u64 _nd_28 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_28 + 0] = rfc_seal(e, _h_16);
      e.mem[_nd_28 + 1] = rfc_seal(e, _v_12);
      r0 = 9;
      r1 = term_ctr(CID_______Telomare_Seq, _nd_28);
      r2 = 0;
      WL_RETN(3);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_compile_k206)
    Term _h_18 = r0;
    WL_OPEN
    r0 = 0;
    r1 = _h_18;
    r2 = 0;
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_compile_k207)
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
  WL_CASE(FID_______Telomare_compile_k208)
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
      STK(3) = FID_______Telomare_compile_k209;
      WL_PUSHN(4);
    } else {
      u64 _t_11 = task_node(e, FID_______Telomare_compile_k209, WL_CONT, WL_IDX, 1);
      e.mem[_t_11 + 0] = _h_21;
      e.mem[_t_11 + 1] = _h_22;
      e.mem[_t_11 + 2] = _h_23;
      WL_CONT = term_tsk(FID_______Telomare_compile_k209, _t_11);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_compile)) {
      u64 _t_12 = task_node(e, FID_______Telomare_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _f_9;
      return term_tsk(FID_______Telomare_compile, _t_12);
    }
    r0 = _f_9;
    WL_JMP(FID_______Telomare_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_compile_k209)
    WL_POPN(3);
    u32 _h_27 = STK(0);
    Term _h_28 = STK(1);
    Term _h_29 = STK(2);
    u32 _h_24 = r0;
    Term _h_25 = r1;
    Term _h_26 = r2;
    WL_OPEN
    Term _o_23[3];
    if (spin_40(e, _o_23, _h_27, _h_28, _h_29, _h_24, _h_25, _h_26) == 0) {
      return 0;
    }
    r0 = (u32)_o_23[0];
    r1 = _o_23[1];
    r2 = _o_23[2];
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_compile_k210)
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
      STK(3) = FID_______Telomare_compile_k211;
      WL_PUSHN(4);
    } else {
      u64 _t_17 = task_node(e, FID_______Telomare_compile_k211, WL_CONT, WL_IDX, 1);
      e.mem[_t_17 + 0] = _h_30;
      e.mem[_t_17 + 1] = _h_31;
      e.mem[_t_17 + 2] = _h_32;
      WL_CONT = term_tsk(FID_______Telomare_compile_k211, _t_17);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_compile)) {
      u64 _t_18 = task_node(e, FID_______Telomare_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = _f_12;
      return term_tsk(FID_______Telomare_compile, _t_18);
    }
    r0 = _f_12;
    WL_JMP(FID_______Telomare_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_compile_k211)
    WL_POPN(3);
    u32 _h_36 = STK(0);
    Term _h_37 = STK(1);
    Term _h_38 = STK(2);
    u32 _h_33 = r0;
    Term _h_34 = r1;
    Term _h_35 = r2;
    WL_OPEN
    Term _o_29[3];
    if (spin_41(e, _o_29, _h_36, _h_37, _h_38, _h_33, _h_34, _h_35) == 0) {
      return 0;
    }
    r0 = (u32)_o_29[0];
    r1 = _o_29[1];
    r2 = _o_29[2];
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_compile_k212)
    u32 _h_39 = r0;
    Term _h_40 = r1;
    Term _h_41 = r2;
    WL_OPEN
    Term _o_31[3];
    if (spin_42(e, _o_31, _h_39, _h_40, _h_41) == 0) {
      return 0;
    }
    r0 = (u32)_o_31[0];
    r1 = _o_31[1];
    r2 = _o_31[2];
    WL_RETN(3);
  }}
#endif

  WL_CASE(FID_______Telomare_pgo)
    Term _c_0 = r0;
    Term _d_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _c_0;
      STK(1) = _d_0;
      STK(2) = FID_______Telomare_pgo_k215;
      WL_PUSHN(3);
    } else {
      u64 _t_0 = task_node(e, FID_______Telomare_pgo_k215, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _c_0;
      e.mem[_t_0 + 1] = _d_0;
      WL_CONT = term_tsk(FID_______Telomare_pgo_k215, _t_0);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_plan)) {
      u64 _t_1 = task_node(e, FID_______Telomare_plan, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _c_0;
      return term_tsk(FID_______Telomare_plan, _t_1);
    }
    r0 = _c_0;
    WL_JMP(FID_______Telomare_plan);
  }}

  WL_CASE(FID_______Telomare_pgo_k215)
    WL_POPN(2);
    Term _c_1 = STK(0);
    Term _d_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _c_1;
      STK(1) = _h_0;
      STK(2) = FID_______Telomare_pgo_k216;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_______Telomare_pgo_k216, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _c_1;
      e.mem[_t_2 + 1] = _h_0;
      WL_CONT = term_tsk(FID_______Telomare_pgo_k216, _t_2);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pexec)) {
      u64 _t_3 = task_node(e, FID_______Telomare_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _c_1;
      e.mem[_t_3 + 1] = _h_0;
      e.mem[_t_3 + 2] = _d_1;
      e.mem[_t_3 + 3] = 0;
      return term_tsk(FID_______Telomare_pexec, _t_3);
    }
    r0 = _c_1;
    r1 = _h_0;
    r2 = _d_1;
    r3 = 0;
    WL_JMP(FID_______Telomare_pexec);
  }}

  WL_CASE(FID_______Telomare_pgo_k216)
    WL_POPN(2);
    Term _c_2 = STK(0);
    Term _h_2 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_36(e, _o_0, _h_1, _c_2) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    Term _o_1[1];
    if (spin_37(e, _o_1, _v_0, _h_2) == 0) {
      return 0;
    }
    r0 = _o_1[0];
    WL_RETN(1);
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
      if (term_aux(_d_0) == CID__________Spec_Atom) {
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
          STK(2) = FID_dig_k218;
          WL_PUSHN(3);
        } else {
          u64 _t_0 = task_node(e, FID_dig_k218, WL_CONT, WL_IDX, 1);
          e.mem[_t_0 + 0] = _p_0;
          e.mem[_t_0 + 1] = _f_1;
          WL_CONT = term_tsk(FID_dig_k218, _t_0);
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
  WL_CASE(FID_dig_k218)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _f_2 = STK(1);
    u32 _x_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _x_0;
      STK(1) = FID_dig_k219;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_dig_k219, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _x_0;
      WL_CONT = term_tsk(FID_dig_k219, _t_1);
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
  WL_CASE(FID_dig_k219)
    WL_POPN(1);
    u32 _x_1 = STK(0);
    u32 _y_0 = r0;
    WL_OPEN
    r0 = U32_BIN(U32_BIN(U32_BIN(_x_1, *, 31ull), +, U32_BIN(_y_0, *, 17ull)), +, 1ull);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cells)
    Term _f_0 = r0;
    Term _n_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_______Telomare_Same) {
      r0 = _n_0;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Drop) {
      r0 = _n_0;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Both) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _f_2 = e.mem[_sp_0 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_2;
        STK(1) = _n_0;
        STK(2) = FID_______Telomare_cells_k222;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_______Telomare_cells_k222, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        e.mem[_t_0 + 1] = _n_0;
        WL_CONT = term_tsk(FID_______Telomare_cells_k222, _t_0);
        WL_IDX = 2;
      }
      r0 = _f_1;
      r1 = _n_0;
      _f_0 = r0;
      _n_0 = r1;
      WL_AGAIN(FID_______Telomare_cells);
    } else if (term_aux(_f_0) == CID_______Telomare_Left) {
      r0 = _n_0;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Right) {
      r0 = _n_0;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Then) {
      u64 _sp_1 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_1 + 0];
      Term _f_5 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(4);
        STK(0) = _f_4;
        STK(1) = _f_5;
        STK(2) = _n_0;
        STK(3) = FID_______Telomare_cells_k224;
        WL_PUSHN(4);
      } else {
        u64 _t_3 = task_node(e, FID_______Telomare_cells_k224, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_4;
        e.mem[_t_3 + 1] = _f_5;
        e.mem[_t_3 + 2] = _n_0;
        WL_CONT = term_tsk(FID_______Telomare_cells_k224, _t_3);
        WL_IDX = 3;
      }
      r0 = _f_4;
      r1 = _n_0;
      _f_0 = r0;
      _n_0 = r1;
      WL_AGAIN(FID_______Telomare_cells);
    } else if (term_aux(_f_0) == CID_______Telomare_If) {
      u64 _sp_2 = term_peek(e.mem, _f_0);
      Term _f_9 = e.mem[_sp_2 + 0];
      Term _f_10 = e.mem[_sp_2 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_10;
        STK(1) = _n_0;
        STK(2) = FID_______Telomare_cells_k227;
        WL_PUSHN(3);
      } else {
        u64 _t_8 = task_node(e, FID_______Telomare_cells_k227, WL_CONT, WL_IDX, 1);
        e.mem[_t_8 + 0] = _f_10;
        e.mem[_t_8 + 1] = _n_0;
        WL_CONT = term_tsk(FID_______Telomare_cells_k227, _t_8);
        WL_IDX = 2;
      }
      r0 = _f_9;
      r1 = _n_0;
      _f_0 = r0;
      _n_0 = r1;
      WL_AGAIN(FID_______Telomare_cells);
    } else if (term_aux(_f_0) == CID_______Telomare_Br) {
      u64 _sp_3 = term_peek(e.mem, _f_0);
      Term _f_12 = e.mem[_sp_3 + 0];
      Term _f_13 = e.mem[_sp_3 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_13;
        STK(1) = _n_0;
        STK(2) = FID_______Telomare_cells_k229;
        WL_PUSHN(3);
      } else {
        u64 _t_11 = task_node(e, FID_______Telomare_cells_k229, WL_CONT, WL_IDX, 1);
        e.mem[_t_11 + 0] = _f_13;
        e.mem[_t_11 + 1] = _n_0;
        WL_CONT = term_tsk(FID_______Telomare_cells_k229, _t_11);
        WL_IDX = 2;
      }
      r0 = _f_12;
      r1 = _n_0;
      _f_0 = r0;
      _n_0 = r1;
      WL_AGAIN(FID_______Telomare_cells);
    } else {
      u64 _sp_4 = term_peek(e.mem, _f_0);
      Term _f_15 = e.mem[_sp_4 + 0];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_15;
        STK(1) = _n_0;
        STK(2) = FID_______Telomare_cells_k231;
        WL_PUSHN(3);
      } else {
        u64 _t_14 = task_node(e, FID_______Telomare_cells_k231, WL_CONT, WL_IDX, 1);
        e.mem[_t_14 + 0] = _f_15;
        e.mem[_t_14 + 1] = _n_0;
        WL_CONT = term_tsk(FID_______Telomare_cells_k231, _t_14);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_grow)) {
        u64 _t_15 = task_node(e, FID_______Telomare_grow, WL_CONT, WL_IDX, 0);
        e.mem[_t_15 + 0] = _f_15;
        e.mem[_t_15 + 1] = _n_0;
        return term_tsk(FID_______Telomare_grow, _t_15);
      }
      r0 = _f_15;
      r1 = _n_0;
      WL_JMP(FID_______Telomare_grow);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cells_k222)
    WL_POPN(2);
    Term _f_3 = STK(0);
    Term _n_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_______Telomare_cells_k223;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_______Telomare_cells_k223, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_______Telomare_cells_k223, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_cells)) {
      u64 _t_2 = task_node(e, FID_______Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      e.mem[_t_2 + 1] = _n_1;
      return term_tsk(FID_______Telomare_cells, _t_2);
    }
    r0 = _f_3;
    r1 = _n_1;
    WL_JMP(FID_______Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cells_k223)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_2 + _h_1) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cells_k224)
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
      STK(2) = FID_______Telomare_cells_k225;
      WL_PUSHN(3);
    } else {
      u64 _t_4 = task_node(e, FID_______Telomare_cells_k225, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _f_7;
      e.mem[_t_4 + 1] = _h_3;
      WL_CONT = term_tsk(FID_______Telomare_cells_k225, _t_4);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_grow)) {
      u64 _t_5 = task_node(e, FID_______Telomare_grow, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      e.mem[_t_5 + 1] = _n_2;
      return term_tsk(FID_______Telomare_grow, _t_5);
    }
    r0 = _f_6;
    r1 = _n_2;
    WL_JMP(FID_______Telomare_grow);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cells_k225)
    WL_POPN(2);
    Term _f_8 = STK(0);
    Term _h_5 = STK(1);
    Term _h_4 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_5;
      STK(1) = FID_______Telomare_cells_k226;
      WL_PUSHN(2);
    } else {
      u64 _t_6 = task_node(e, FID_______Telomare_cells_k226, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _h_5;
      WL_CONT = term_tsk(FID_______Telomare_cells_k226, _t_6);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_cells)) {
      u64 _t_7 = task_node(e, FID_______Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _f_8;
      e.mem[_t_7 + 1] = _h_4;
      return term_tsk(FID_______Telomare_cells, _t_7);
    }
    r0 = _f_8;
    r1 = _h_4;
    WL_JMP(FID_______Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cells_k226)
    WL_POPN(1);
    Term _h_7 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    r0 = (_h_7 > _h_6 ? _h_7 : _h_6);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cells_k227)
    WL_POPN(2);
    Term _f_11 = STK(0);
    Term _n_3 = STK(1);
    Term _h_8 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _n_3;
      STK(1) = _h_8;
      STK(2) = FID_______Telomare_cells_k228;
      WL_PUSHN(3);
    } else {
      u64 _t_9 = task_node(e, FID_______Telomare_cells_k228, WL_CONT, WL_IDX, 1);
      e.mem[_t_9 + 0] = _n_3;
      e.mem[_t_9 + 1] = _h_8;
      WL_CONT = term_tsk(FID_______Telomare_cells_k228, _t_9);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_cells)) {
      u64 _t_10 = task_node(e, FID_______Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_10 + 0] = _f_11;
      e.mem[_t_10 + 1] = _n_3;
      return term_tsk(FID_______Telomare_cells, _t_10);
    }
    r0 = _f_11;
    r1 = _n_3;
    WL_JMP(FID_______Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cells_k228)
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
  WL_CASE(FID_______Telomare_cells_k229)
    WL_POPN(2);
    Term _f_14 = STK(0);
    Term _n_5 = STK(1);
    Term _h_11 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_11;
      STK(1) = FID_______Telomare_cells_k230;
      WL_PUSHN(2);
    } else {
      u64 _t_12 = task_node(e, FID_______Telomare_cells_k230, WL_CONT, WL_IDX, 1);
      e.mem[_t_12 + 0] = _h_11;
      WL_CONT = term_tsk(FID_______Telomare_cells_k230, _t_12);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_cells)) {
      u64 _t_13 = task_node(e, FID_______Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = _f_14;
      e.mem[_t_13 + 1] = _n_5;
      return term_tsk(FID_______Telomare_cells, _t_13);
    }
    r0 = _f_14;
    r1 = _n_5;
    WL_JMP(FID_______Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cells_k230)
    WL_POPN(1);
    Term _h_13 = STK(0);
    Term _h_12 = r0;
    WL_OPEN
    r0 = (_h_13 > _h_12 ? _h_13 : _h_12);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_cells_k231)
    WL_POPN(2);
    Term _f_16 = STK(0);
    Term _n_6 = STK(1);
    Term _h_14 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_cells)) {
      u64 _t_16 = task_node(e, FID_______Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_16 + 0] = _f_16;
      e.mem[_t_16 + 1] = (_n_6 > _h_14 ? _n_6 : _h_14);
      return term_tsk(FID_______Telomare_cells, _t_16);
    }
    r0 = _f_16;
    r1 = (_n_6 > _h_14 ? _n_6 : _h_14);
    WL_JMP(FID_______Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_grow)
    Term _f_0 = r0;
    Term _n_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _n_0;
      STK(1) = FID_______Telomare_grow_k233;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_______Telomare_grow_k233, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _n_0;
      WL_CONT = term_tsk(FID_______Telomare_grow_k233, _t_0);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_lin)) {
      u64 _t_1 = task_node(e, FID_______Telomare_lin, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _f_0;
      return term_tsk(FID_______Telomare_lin, _t_1);
    }
    r0 = _f_0;
    WL_JMP(FID_______Telomare_lin);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_grow_k233)
    WL_POPN(1);
    Term _n_1 = STK(0);
    Term _l_0 = r0;
    Term _l_1 = r1;
    WL_OPEN
    Term _v_0 = 0;
    _l_0 = term_keep(e, _l_0, 1);
    Term _o_0[1];
    if (spin_25(e, _o_0, _l_0, _l_1) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    if (seq) {
      WL_ROOM(4);
      STK(0) = _n_1;
      STK(1) = _l_0;
      STK(2) = _l_1;
      STK(3) = FID_______Telomare_grow_k234;
      WL_PUSHN(4);
    } else {
      u64 _t_2 = task_node(e, FID_______Telomare_grow_k234, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _n_1;
      e.mem[_t_2 + 1] = _l_0;
      e.mem[_t_2 + 2] = _l_1;
      WL_CONT = term_tsk(FID_______Telomare_grow_k234, _t_2);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_maxw)) {
      u64 _t_3 = task_node(e, FID_______Telomare_maxw, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _v_0;
      return term_tsk(FID_______Telomare_maxw, _t_3);
    }
    r0 = _v_0;
    WL_JMP(FID_______Telomare_maxw);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_grow_k234)
    WL_POPN(3);
    Term _n_2 = STK(0);
    Term _l_2 = STK(1);
    Term _l_3 = STK(2);
    Term _h_0 = r0;
    WL_OPEN
    Term _v_1 = 0;
    Term _o_1[1];
    if (spin_26(e, _o_1, _l_2, _l_3) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    r0 = nat_chk(e, nat_mul(e, _n_2, _h_0) + _v_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_steps)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_______Telomare_Same) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Drop) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Both) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _f_2 = e.mem[_sp_0 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID_______Telomare_steps_k236;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_______Telomare_steps_k236, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID_______Telomare_steps_k236, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_steps);
    } else if (term_aux(_f_0) == CID_______Telomare_Left) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Right) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Then) {
      u64 _sp_1 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_1 + 0];
      Term _f_5 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_______Telomare_steps_k238;
        WL_PUSHN(2);
      } else {
        u64 _t_3 = task_node(e, FID_______Telomare_steps_k238, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_5;
        WL_CONT = term_tsk(FID_______Telomare_steps_k238, _t_3);
        WL_IDX = 1;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_steps);
    } else if (term_aux(_f_0) == CID_______Telomare_If) {
      u64 _sp_2 = term_peek(e.mem, _f_0);
      Term _f_7 = e.mem[_sp_2 + 0];
      Term _f_8 = e.mem[_sp_2 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_8;
        STK(1) = FID_______Telomare_steps_k240;
        WL_PUSHN(2);
      } else {
        u64 _t_6 = task_node(e, FID_______Telomare_steps_k240, WL_CONT, WL_IDX, 1);
        e.mem[_t_6 + 0] = _f_8;
        WL_CONT = term_tsk(FID_______Telomare_steps_k240, _t_6);
        WL_IDX = 1;
      }
      r0 = _f_7;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_steps);
    } else if (term_aux(_f_0) == CID_______Telomare_Br) {
      u64 _sp_3 = term_peek(e.mem, _f_0);
      Term _f_10 = e.mem[_sp_3 + 0];
      Term _f_11 = e.mem[_sp_3 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_11;
        STK(1) = FID_______Telomare_steps_k242;
        WL_PUSHN(2);
      } else {
        u64 _t_9 = task_node(e, FID_______Telomare_steps_k242, WL_CONT, WL_IDX, 1);
        e.mem[_t_9 + 0] = _f_11;
        WL_CONT = term_tsk(FID_______Telomare_steps_k242, _t_9);
        WL_IDX = 1;
      }
      r0 = _f_10;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_steps);
    } else {
      u64 _sp_4 = term_peek(e.mem, _f_0);
      Term _f_13 = e.mem[_sp_4 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_steps_k244;
        WL_PUSHN(1);
      } else {
        u64 _t_12 = task_node(e, FID_______Telomare_steps_k244, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_steps_k244, _t_12);
        WL_IDX = 0;
      }
      r0 = _f_13;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_steps);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_steps_k236)
    WL_POPN(1);
    Term _f_3 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_______Telomare_steps_k237;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_______Telomare_steps_k237, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_______Telomare_steps_k237, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_steps)) {
      u64 _t_2 = task_node(e, FID_______Telomare_steps, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID_______Telomare_steps, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID_______Telomare_steps);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_steps_k237)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_2 + _h_1) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_steps_k238)
    WL_POPN(1);
    Term _f_6 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_3;
      STK(1) = FID_______Telomare_steps_k239;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID_______Telomare_steps_k239, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_3;
      WL_CONT = term_tsk(FID_______Telomare_steps_k239, _t_4);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_steps)) {
      u64 _t_5 = task_node(e, FID_______Telomare_steps, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      return term_tsk(FID_______Telomare_steps, _t_5);
    }
    r0 = _f_6;
    WL_JMP(FID_______Telomare_steps);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_steps_k239)
    WL_POPN(1);
    Term _h_5 = STK(0);
    Term _h_4 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_5 + _h_4) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_steps_k240)
    WL_POPN(1);
    Term _f_9 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_6;
      STK(1) = FID_______Telomare_steps_k241;
      WL_PUSHN(2);
    } else {
      u64 _t_7 = task_node(e, FID_______Telomare_steps_k241, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _h_6;
      WL_CONT = term_tsk(FID_______Telomare_steps_k241, _t_7);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_steps)) {
      u64 _t_8 = task_node(e, FID_______Telomare_steps, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_9;
      return term_tsk(FID_______Telomare_steps, _t_8);
    }
    r0 = _f_9;
    WL_JMP(FID_______Telomare_steps);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_steps_k241)
    WL_POPN(1);
    Term _h_8 = STK(0);
    Term _h_7 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_8 + _h_7) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_steps_k242)
    WL_POPN(1);
    Term _f_12 = STK(0);
    Term _h_9 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_9;
      STK(1) = FID_______Telomare_steps_k243;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_______Telomare_steps_k243, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _h_9;
      WL_CONT = term_tsk(FID_______Telomare_steps_k243, _t_10);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_steps)) {
      u64 _t_11 = task_node(e, FID_______Telomare_steps, WL_CONT, WL_IDX, 0);
      e.mem[_t_11 + 0] = _f_12;
      return term_tsk(FID_______Telomare_steps, _t_11);
    }
    r0 = _f_12;
    WL_JMP(FID_______Telomare_steps);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_steps_k243)
    WL_POPN(1);
    Term _h_11 = STK(0);
    Term _h_10 = r0;
    WL_OPEN
    r0 = (_h_11 > _h_10 ? _h_11 : _h_10);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_steps_k244)
    Term _s_0 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _s_0 + _s_0) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_forms)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_______Telomare_Same) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Drop) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Both) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _f_2 = e.mem[_sp_0 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID_______Telomare_forms_k246;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_______Telomare_forms_k246, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID_______Telomare_forms_k246, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_forms);
    } else if (term_aux(_f_0) == CID_______Telomare_Left) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Right) {
      r0 = 1ull;
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Telomare_Then) {
      u64 _sp_1 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_1 + 0];
      Term _f_5 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_______Telomare_forms_k248;
        WL_PUSHN(2);
      } else {
        u64 _t_3 = task_node(e, FID_______Telomare_forms_k248, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_5;
        WL_CONT = term_tsk(FID_______Telomare_forms_k248, _t_3);
        WL_IDX = 1;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_forms);
    } else if (term_aux(_f_0) == CID_______Telomare_If) {
      u64 _sp_2 = term_peek(e.mem, _f_0);
      Term _f_7 = e.mem[_sp_2 + 0];
      Term _f_8 = e.mem[_sp_2 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_8;
        STK(1) = FID_______Telomare_forms_k250;
        WL_PUSHN(2);
      } else {
        u64 _t_6 = task_node(e, FID_______Telomare_forms_k250, WL_CONT, WL_IDX, 1);
        e.mem[_t_6 + 0] = _f_8;
        WL_CONT = term_tsk(FID_______Telomare_forms_k250, _t_6);
        WL_IDX = 1;
      }
      r0 = _f_7;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_forms);
    } else if (term_aux(_f_0) == CID_______Telomare_Br) {
      u64 _sp_3 = term_peek(e.mem, _f_0);
      Term _f_10 = e.mem[_sp_3 + 0];
      Term _f_11 = e.mem[_sp_3 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_11;
        STK(1) = FID_______Telomare_forms_k252;
        WL_PUSHN(2);
      } else {
        u64 _t_9 = task_node(e, FID_______Telomare_forms_k252, WL_CONT, WL_IDX, 1);
        e.mem[_t_9 + 0] = _f_11;
        WL_CONT = term_tsk(FID_______Telomare_forms_k252, _t_9);
        WL_IDX = 1;
      }
      r0 = _f_10;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_forms);
    } else {
      u64 _sp_4 = term_peek(e.mem, _f_0);
      Term _f_13 = e.mem[_sp_4 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_forms_k254;
        WL_PUSHN(1);
      } else {
        u64 _t_12 = task_node(e, FID_______Telomare_forms_k254, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_forms_k254, _t_12);
        WL_IDX = 0;
      }
      r0 = _f_13;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_forms);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_forms_k246)
    WL_POPN(1);
    Term _f_3 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_______Telomare_forms_k247;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_______Telomare_forms_k247, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_______Telomare_forms_k247, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_forms)) {
      u64 _t_2 = task_node(e, FID_______Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID_______Telomare_forms, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID_______Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_forms_k247)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_2 + _h_1) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_forms_k248)
    WL_POPN(1);
    Term _f_6 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_3;
      STK(1) = FID_______Telomare_forms_k249;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID_______Telomare_forms_k249, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_3;
      WL_CONT = term_tsk(FID_______Telomare_forms_k249, _t_4);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_forms)) {
      u64 _t_5 = task_node(e, FID_______Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      return term_tsk(FID_______Telomare_forms, _t_5);
    }
    r0 = _f_6;
    WL_JMP(FID_______Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_forms_k249)
    WL_POPN(1);
    Term _h_5 = STK(0);
    Term _h_4 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_5 + _h_4) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_forms_k250)
    WL_POPN(1);
    Term _f_9 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_6;
      STK(1) = FID_______Telomare_forms_k251;
      WL_PUSHN(2);
    } else {
      u64 _t_7 = task_node(e, FID_______Telomare_forms_k251, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _h_6;
      WL_CONT = term_tsk(FID_______Telomare_forms_k251, _t_7);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_forms)) {
      u64 _t_8 = task_node(e, FID_______Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_9;
      return term_tsk(FID_______Telomare_forms, _t_8);
    }
    r0 = _f_9;
    WL_JMP(FID_______Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_forms_k251)
    WL_POPN(1);
    Term _h_8 = STK(0);
    Term _h_7 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_8 + _h_7) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_forms_k252)
    WL_POPN(1);
    Term _f_12 = STK(0);
    Term _h_9 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_9;
      STK(1) = FID_______Telomare_forms_k253;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_______Telomare_forms_k253, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _h_9;
      WL_CONT = term_tsk(FID_______Telomare_forms_k253, _t_10);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_forms)) {
      u64 _t_11 = task_node(e, FID_______Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_11 + 0] = _f_12;
      return term_tsk(FID_______Telomare_forms, _t_11);
    }
    r0 = _f_12;
    WL_JMP(FID_______Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_forms_k253)
    WL_POPN(1);
    Term _h_11 = STK(0);
    Term _h_10 = r0;
    WL_OPEN
    r0 = nat_chk(e, nat_chk(e, _h_11 + _h_10) + 1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_forms_k254)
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
        STK(0) = FID_String_length_k259;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_String_length_k259, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_String_length_k259, _t_0);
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
  WL_CASE(FID_String_length_k259)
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
        e.mem[_nd_0 + 0] = U32_BIN(48ull, +, ((u32)(_a_1) == 0 ? _n_0 : U32_BIN(_n_0, -, U32_QUO((u32)(_n_0), (u32)(_a_1)) * _a_1)));
        e.mem[_nd_0 + 1] = _acc_0;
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
  WL_CASE(FID_______Telomare_one)
    Term _p_0 = r0;
    Term _d_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _d_0;
      STK(1) = FID_______Telomare_one_k266;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_______Telomare_one_k266, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _d_0;
      WL_CONT = term_tsk(FID_______Telomare_one_k266, _t_0);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_compile)) {
      u64 _t_1 = task_node(e, FID_______Telomare_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _p_0;
      return term_tsk(FID_______Telomare_compile, _t_1);
    }
    r0 = _p_0;
    WL_JMP(FID_______Telomare_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_one_k266)
    WL_POPN(1);
    Term _d_1 = STK(0);
    u32 _h_0 = r0;
    Term _h_1 = r1;
    Term _h_2 = r2;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_29(e, _o_0, _h_0, _h_1, _h_2) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    if (seq) {
      WL_ROOM(2);
      STK(0) = _v_0;
      STK(1) = FID_______Telomare_one_k267;
      WL_PUSHN(2);
    } else {
      u64 _t_2 = task_node(e, FID_______Telomare_one_k267, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _v_0;
      WL_CONT = term_tsk(FID_______Telomare_one_k267, _t_2);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_exec)) {
      u64 _t_3 = task_node(e, FID_______Telomare_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _v_0;
      e.mem[_t_3 + 1] = _d_1;
      e.mem[_t_3 + 2] = 0;
      return term_tsk(FID_______Telomare_exec, _t_3);
    }
    r0 = _v_0;
    r1 = _d_1;
    r2 = 0;
    WL_JMP(FID_______Telomare_exec);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_one_k267)
    WL_POPN(1);
    Term _v_1 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    Term _o_1[1];
    if (spin_36(e, _o_1, _h_3, _v_1) == 0) {
      return 0;
    }
    r0 = _o_1[0];
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show)
    Term _r_0 = r0;
    WL_OPEN
    u32 _v_0 = 0;
    Term _o_0[1];
    if (spin_47(e, _o_0, _r_0, 0ull) == 0) {
      return 0;
    }
    _v_0 = (u32)_o_0[0];
    if (seq) {
      WL_ROOM(2);
      STK(0) = _r_0;
      STK(1) = FID_show_k271;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_show_k271, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _r_0;
      WL_CONT = term_tsk(FID_show_k271, _t_0);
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
  WL_CASE(FID_show_k271)
    WL_POPN(1);
    Term _r_1 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    u32 _v_1 = 0;
    Term _o_1[1];
    if (spin_48(e, _o_1, _r_1, 0ull) == 0) {
      return 0;
    }
    _v_1 = (u32)_o_1[0];
    if (seq) {
      WL_ROOM(3);
      STK(0) = _r_1;
      STK(1) = _h_0;
      STK(2) = FID_show_k272;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_show_k272, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _r_1;
      e.mem[_t_2 + 1] = _h_0;
      WL_CONT = term_tsk(FID_show_k272, _t_2);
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
  WL_CASE(FID_show_k272)
    WL_POPN(2);
    Term _r_2 = STK(0);
    Term _h_2 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_2;
      STK(1) = _h_1;
      STK(2) = FID_show_k273;
      WL_PUSHN(3);
    } else {
      u64 _t_4 = task_node(e, FID_show_k273, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_2;
      e.mem[_t_4 + 1] = _h_1;
      WL_CONT = term_tsk(FID_show_k273, _t_4);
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
  WL_CASE(FID_show_k273)
    WL_POPN(2);
    Term _h_4 = STK(0);
    Term _h_5 = STK(1);
    u32 _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_4;
      STK(1) = _h_5;
      STK(2) = FID_show_k274;
      WL_PUSHN(3);
    } else {
      u64 _t_6 = task_node(e, FID_show_k274, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _h_4;
      e.mem[_t_6 + 1] = _h_5;
      WL_CONT = term_tsk(FID_show_k274, _t_6);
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
  WL_CASE(FID_show_k274)
    WL_POPN(2);
    Term _h_7 = STK(0);
    Term _h_8 = STK(1);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_7;
      STK(1) = _h_8;
      STK(2) = FID_show_k275;
      WL_PUSHN(3);
    } else {
      u64 _t_8 = task_node(e, FID_show_k275, WL_CONT, WL_IDX, 1);
      e.mem[_t_8 + 0] = _h_7;
      e.mem[_t_8 + 1] = _h_8;
      WL_CONT = term_tsk(FID_show_k275, _t_8);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_9 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_9 + 0] = term_ctr(CID_SCon, STAT_OFF + 10);
      e.mem[_t_9 + 1] = _h_6;
      return term_tsk(FID_String_append, _t_9);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 10);
    r1 = _h_6;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show_k275)
    WL_POPN(2);
    Term _h_10 = STK(0);
    Term _h_11 = STK(1);
    Term _h_9 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_10;
      STK(1) = FID_show_k276;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_show_k276, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _h_10;
      WL_CONT = term_tsk(FID_show_k276, _t_10);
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
  WL_CASE(FID_show_k276)
    WL_POPN(1);
    Term _h_13 = STK(0);
    Term _h_12 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_13;
      STK(1) = FID_show_k277;
      WL_PUSHN(2);
    } else {
      u64 _t_12 = task_node(e, FID_show_k277, WL_CONT, WL_IDX, 1);
      e.mem[_t_12 + 0] = _h_13;
      WL_CONT = term_tsk(FID_show_k277, _t_12);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_13 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = term_ctr(CID_SCon, STAT_OFF + 10);
      e.mem[_t_13 + 1] = _h_12;
      return term_tsk(FID_String_append, _t_13);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 10);
    r1 = _h_12;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show_k277)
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
  WL_CASE(FID_______Telomare_space)
    Term _p_0 = r0;
    Term _n_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _p_0;
      STK(1) = _n_0;
      STK(2) = FID_______Telomare_space_k280;
      WL_PUSHN(3);
    } else {
      u64 _t_0 = task_node(e, FID_______Telomare_space_k280, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _p_0;
      e.mem[_t_0 + 1] = _n_0;
      WL_CONT = term_tsk(FID_______Telomare_space_k280, _t_0);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_forms)) {
      u64 _t_1 = task_node(e, FID_______Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _p_0;
      return term_tsk(FID_______Telomare_forms, _t_1);
    }
    r0 = _p_0;
    WL_JMP(FID_______Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_space_k280)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _n_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _p_1;
      STK(1) = _h_0;
      STK(2) = FID_______Telomare_space_k281;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_______Telomare_space_k281, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _p_1;
      e.mem[_t_2 + 1] = _h_0;
      WL_CONT = term_tsk(FID_______Telomare_space_k281, _t_2);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_cells)) {
      u64 _t_3 = task_node(e, FID_______Telomare_cells, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _p_1;
      e.mem[_t_3 + 1] = _n_1;
      return term_tsk(FID_______Telomare_cells, _t_3);
    }
    r0 = _p_1;
    r1 = _n_1;
    WL_JMP(FID_______Telomare_cells);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_space_k281)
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
  WL_CASE(FID_______Telomare_time)
    Term _p_0 = r0;
    Term _n_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _p_0;
      STK(1) = _n_0;
      STK(2) = FID_______Telomare_time_k283;
      WL_PUSHN(3);
    } else {
      u64 _t_0 = task_node(e, FID_______Telomare_time_k283, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _p_0;
      e.mem[_t_0 + 1] = _n_0;
      WL_CONT = term_tsk(FID_______Telomare_time_k283, _t_0);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_forms)) {
      u64 _t_1 = task_node(e, FID_______Telomare_forms, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _p_0;
      return term_tsk(FID_______Telomare_forms, _t_1);
    }
    r0 = _p_0;
    WL_JMP(FID_______Telomare_forms);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_time_k283)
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
      STK(3) = FID_______Telomare_time_k284;
      WL_PUSHN(4);
    } else {
      u64 _t_2 = task_node(e, FID_______Telomare_time_k284, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _p_1;
      e.mem[_t_2 + 1] = _n_1;
      e.mem[_t_2 + 2] = _h_0;
      WL_CONT = term_tsk(FID_______Telomare_time_k284, _t_2);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_steps)) {
      u64 _t_3 = task_node(e, FID_______Telomare_steps, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _p_1;
      return term_tsk(FID_______Telomare_steps, _t_3);
    }
    r0 = _p_1;
    WL_JMP(FID_______Telomare_steps);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_time_k284)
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
      STK(3) = FID_______Telomare_time_k285;
      WL_PUSHN(4);
    } else {
      u64 _t_4 = task_node(e, FID_______Telomare_time_k285, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _n_2;
      e.mem[_t_4 + 1] = _h_2;
      e.mem[_t_4 + 2] = _h_1;
      WL_CONT = term_tsk(FID_______Telomare_time_k285, _t_4);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_grow)) {
      u64 _t_5 = task_node(e, FID_______Telomare_grow, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _p_2;
      e.mem[_t_5 + 1] = _n_2;
      return term_tsk(FID_______Telomare_grow, _t_5);
    }
    r0 = _p_2;
    r1 = _n_2;
    WL_JMP(FID_______Telomare_grow);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_time_k285)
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
  WL_CASE(FID__________Spec_size)
    Term _d_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_d_0) == CID__________Spec_Atom) {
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
        STK(1) = FID__________Spec_size_k287;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID__________Spec_size_k287, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_1;
        WL_CONT = term_tsk(FID__________Spec_size_k287, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_0;
      _d_0 = r0;
      WL_AGAIN(FID__________Spec_size);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID__________Spec_size_k287)
    WL_POPN(1);
    Term _f_2 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID__________Spec_size_k288;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID__________Spec_size_k288, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID__________Spec_size_k288, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID__________Spec_size)) {
      u64 _t_2 = task_node(e, FID__________Spec_size, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_2;
      return term_tsk(FID__________Spec_size, _t_2);
    }
    r0 = _f_2;
    WL_JMP(FID__________Spec_size);
  }}
#endif

#if !DEVICE
  WL_CASE(FID__________Spec_size_k288)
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
      STK(1) = FID_Nat_read_fits_k290;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_Nat_read_fits_k290, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _s_0;
      WL_CONT = term_tsk(FID_Nat_read_fits_k290, _t_0);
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
  WL_CASE(FID_Nat_read_fits_k290)
    WL_POPN(1);
    Term _s_1 = STK(0);
    Term _n_0 = r0;
    WL_OPEN
    u32 _v_0 = 0;
    u32 _v_1 = 0;
    Term _o_1[1];
    if (spin_49(e, _o_1, _n_0, 15ull) == 0) {
      return 0;
    }
    _v_1 = (u32)_o_1[0];
    u32 _v_2 = 0;
    Term _o_4[1];
    if (spin_50(e, _o_4, _s_1, term_ctr(CID_SCon, STAT_OFF + 56)) == 0) {
      return 0;
    }
    _v_2 = (u32)_o_4[0];
    Term _o_5[1];
    if (spin_51(e, _o_5, _v_1, _v_2) == 0) {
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
      e.mem[_nd_0 + 0] = _dq_0;
      e.mem[_nd_0 + 1] = _acc_0;
      r0 = term_ctr(CID_SCon, _nd_0);
      WL_RETN(1);
    } else {
      Term _p_0 = (_dq_1 - 1);
      u64 _nd_1 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_1 + 0] = _dq_0;
      e.mem[_nd_1 + 1] = _acc_0;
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
  WL_CASE(FID_______Telomare_of)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID__________Spec_Same) {
      r0 = term_pak(CID_______Telomare_Same, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID__________Spec_Drop) {
      r0 = term_pak(CID_______Telomare_Drop, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID__________Spec_Both) {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _f_0, 2, _fb_0);
      Term _f_1 = _fb_0[0];
      Term _f_2 = _fb_0[1];
      spare_free(e, cls_fit(2), _sp_0);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID_______Telomare_of_k297;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_______Telomare_of_k297, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID_______Telomare_of_k297, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_of);
    } else if (term_aux(_f_0) == CID__________Spec_Left) {
      r0 = term_pak(CID_______Telomare_Left, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID__________Spec_Right) {
      r0 = term_pak(CID_______Telomare_Right, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID__________Spec_Then) {
      Term _fb_1[2];
      u64 _sp_1 = ctr_take(e, _f_0, 2, _fb_1);
      Term _f_4 = _fb_1[0];
      Term _f_5 = _fb_1[1];
      spare_free(e, cls_fit(2), _sp_1);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_______Telomare_of_k299;
        WL_PUSHN(2);
      } else {
        u64 _t_3 = task_node(e, FID_______Telomare_of_k299, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_5;
        WL_CONT = term_tsk(FID_______Telomare_of_k299, _t_3);
        WL_IDX = 1;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_of);
    } else if (term_aux(_f_0) == CID__________Spec_If) {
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
        STK(2) = FID_______Telomare_of_k301;
        WL_PUSHN(3);
      } else {
        u64 _t_6 = task_node(e, FID_______Telomare_of_k301, WL_CONT, WL_IDX, 1);
        e.mem[_t_6 + 0] = _f_8;
        e.mem[_t_6 + 1] = _f_9;
        WL_CONT = term_tsk(FID_______Telomare_of_k301, _t_6);
        WL_IDX = 2;
      }
      r0 = _f_7;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_of);
    } else {
      Term _fb_3[1];
      u64 _sp_3 = ctr_take(e, _f_0, 1, _fb_3);
      Term _f_13 = _fb_3[0];
      spare_free(e, cls_fit(1), _sp_3);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_______Telomare_of_k304;
        WL_PUSHN(1);
      } else {
        u64 _t_11 = task_node(e, FID_______Telomare_of_k304, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_______Telomare_of_k304, _t_11);
        WL_IDX = 0;
      }
      r0 = _f_13;
      _f_0 = r0;
      WL_AGAIN(FID_______Telomare_of);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_of_k297)
    WL_POPN(1);
    Term _f_3 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_______Telomare_of_k298;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_______Telomare_of_k298, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_______Telomare_of_k298, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_of)) {
      u64 _t_2 = task_node(e, FID_______Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID_______Telomare_of, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID_______Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_of_k298)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = _h_2;
    e.mem[_nd_0 + 1] = _h_1;
    r0 = term_ctr(CID_______Telomare_Both, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_of_k299)
    WL_POPN(1);
    Term _f_6 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_3;
      STK(1) = FID_______Telomare_of_k300;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID_______Telomare_of_k300, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_3;
      WL_CONT = term_tsk(FID_______Telomare_of_k300, _t_4);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_of)) {
      u64 _t_5 = task_node(e, FID_______Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      return term_tsk(FID_______Telomare_of, _t_5);
    }
    r0 = _f_6;
    WL_JMP(FID_______Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_of_k300)
    WL_POPN(1);
    Term _h_5 = STK(0);
    Term _h_4 = r0;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = _h_5;
    e.mem[_nd_1 + 1] = _h_4;
    r0 = term_ctr(CID_______Telomare_Then, _nd_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_of_k301)
    WL_POPN(2);
    Term _f_10 = STK(0);
    Term _f_11 = STK(1);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_11;
      STK(1) = _h_6;
      STK(2) = FID_______Telomare_of_k302;
      WL_PUSHN(3);
    } else {
      u64 _t_7 = task_node(e, FID_______Telomare_of_k302, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _f_11;
      e.mem[_t_7 + 1] = _h_6;
      WL_CONT = term_tsk(FID_______Telomare_of_k302, _t_7);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_of)) {
      u64 _t_8 = task_node(e, FID_______Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_10;
      return term_tsk(FID_______Telomare_of, _t_8);
    }
    r0 = _f_10;
    WL_JMP(FID_______Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_of_k302)
    WL_POPN(2);
    Term _f_12 = STK(0);
    Term _h_8 = STK(1);
    Term _h_7 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_8;
      STK(1) = _h_7;
      STK(2) = FID_______Telomare_of_k303;
      WL_PUSHN(3);
    } else {
      u64 _t_9 = task_node(e, FID_______Telomare_of_k303, WL_CONT, WL_IDX, 1);
      e.mem[_t_9 + 0] = _h_8;
      e.mem[_t_9 + 1] = _h_7;
      WL_CONT = term_tsk(FID_______Telomare_of_k303, _t_9);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_of)) {
      u64 _t_10 = task_node(e, FID_______Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_10 + 0] = _f_12;
      return term_tsk(FID_______Telomare_of, _t_10);
    }
    r0 = _f_12;
    WL_JMP(FID_______Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_of_k303)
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
    e.mem[_nd_3 + 1] = term_ctr(CID_______Telomare_Br, _nd_2);
    r0 = term_ctr(CID_______Telomare_If, _nd_3);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_______Telomare_of_k304)
    Term _h_12 = r0;
    WL_OPEN
    u64 _nd_4 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_4 + 0] = _h_12;
    r0 = term_ctr(CID_______Telomare_Twice, _nd_4);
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
                        STK(1) = FID_exec_k306;
                        WL_PUSHN(2);
                      } else {
                        u64 _t_0 = task_node(e, FID_exec_k306, WL_CONT, WL_IDX, 1);
                        e.mem[_t_0 + 0] = _d_0;
                        WL_CONT = term_tsk(FID_exec_k306, _t_0);
                        WL_IDX = 1;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_compile)) {
                        u64 _t_1 = task_node(e, FID_______Telomare_compile, WL_CONT, WL_IDX, 0);
                        e.mem[_t_1 + 0] = _p_0;
                        return term_tsk(FID_______Telomare_compile, _t_1);
                      }
                      r0 = _p_0;
                      WL_JMP(FID_______Telomare_compile);
                    } else {
                      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
                        u64 _t_3 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
                        e.mem[_t_3 + 0] = _p_0;
                        e.mem[_t_3 + 1] = _d_0;
                        return term_tsk(FID_______Telomare_one, _t_3);
                      }
                      r0 = _p_0;
                      r1 = _d_0;
                      WL_JMP(FID_______Telomare_one);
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
                    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
                      u64 _t_4 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
                      e.mem[_t_4 + 0] = _p_0;
                      e.mem[_t_4 + 1] = _d_0;
                      return term_tsk(FID_______Telomare_one, _t_4);
                    }
                    r0 = _p_0;
                    r1 = _d_0;
                    WL_JMP(FID_______Telomare_one);
                  }
                } else {
                  if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
                    u64 _t_5 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
                    e.mem[_t_5 + 0] = _p_0;
                    e.mem[_t_5 + 1] = _d_0;
                    return term_tsk(FID_______Telomare_one, _t_5);
                  }
                  r0 = _p_0;
                  r1 = _d_0;
                  WL_JMP(FID_______Telomare_one);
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
                if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
                  u64 _t_6 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
                  e.mem[_t_6 + 0] = _p_0;
                  e.mem[_t_6 + 1] = _d_0;
                  return term_tsk(FID_______Telomare_one, _t_6);
                }
                r0 = _p_0;
                r1 = _d_0;
                WL_JMP(FID_______Telomare_one);
              }
            } else {
              if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
                u64 _t_7 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
                e.mem[_t_7 + 0] = _p_0;
                e.mem[_t_7 + 1] = _d_0;
                return term_tsk(FID_______Telomare_one, _t_7);
              }
              r0 = _p_0;
              r1 = _d_0;
              WL_JMP(FID_______Telomare_one);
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
            if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
              u64 _t_8 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
              e.mem[_t_8 + 0] = _p_0;
              e.mem[_t_8 + 1] = _d_0;
              return term_tsk(FID_______Telomare_one, _t_8);
            }
            r0 = _p_0;
            r1 = _d_0;
            WL_JMP(FID_______Telomare_one);
          }
        } else {
          if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
            u64 _t_9 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
            e.mem[_t_9 + 0] = _p_0;
            e.mem[_t_9 + 1] = _d_0;
            return term_tsk(FID_______Telomare_one, _t_9);
          }
          r0 = _p_0;
          r1 = _d_0;
          WL_JMP(FID_______Telomare_one);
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
                    STK(1) = FID_exec_k307;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_10 = task_node(e, FID_exec_k307, WL_CONT, WL_IDX, 1);
                    e.mem[_t_10 + 0] = _d_0;
                    WL_CONT = term_tsk(FID_exec_k307, _t_10);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_______Telomare_compile)) {
                    u64 _t_11 = task_node(e, FID_______Telomare_compile, WL_CONT, WL_IDX, 0);
                    e.mem[_t_11 + 0] = _p_0;
                    return term_tsk(FID_______Telomare_compile, _t_11);
                  }
                  r0 = _p_0;
                  WL_JMP(FID_______Telomare_compile);
                } else {
                  if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
                    u64 _t_13 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
                    e.mem[_t_13 + 0] = _p_0;
                    e.mem[_t_13 + 1] = _d_0;
                    return term_tsk(FID_______Telomare_one, _t_13);
                  }
                  r0 = _p_0;
                  r1 = _d_0;
                  WL_JMP(FID_______Telomare_one);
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
                if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
                  u64 _t_14 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
                  e.mem[_t_14 + 0] = _p_0;
                  e.mem[_t_14 + 1] = _d_0;
                  return term_tsk(FID_______Telomare_one, _t_14);
                }
                r0 = _p_0;
                r1 = _d_0;
                WL_JMP(FID_______Telomare_one);
              }
            } else {
              if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
                u64 _t_15 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
                e.mem[_t_15 + 0] = _p_0;
                e.mem[_t_15 + 1] = _d_0;
                return term_tsk(FID_______Telomare_one, _t_15);
              }
              r0 = _p_0;
              r1 = _d_0;
              WL_JMP(FID_______Telomare_one);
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
            if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
              u64 _t_16 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
              e.mem[_t_16 + 0] = _p_0;
              e.mem[_t_16 + 1] = _d_0;
              return term_tsk(FID_______Telomare_one, _t_16);
            }
            r0 = _p_0;
            r1 = _d_0;
            WL_JMP(FID_______Telomare_one);
          }
        } else {
          if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
            u64 _t_17 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
            e.mem[_t_17 + 0] = _p_0;
            e.mem[_t_17 + 1] = _d_0;
            return term_tsk(FID_______Telomare_one, _t_17);
          }
          r0 = _p_0;
          r1 = _d_0;
          WL_JMP(FID_______Telomare_one);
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
        if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
          u64 _t_18 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
          e.mem[_t_18 + 0] = _p_0;
          e.mem[_t_18 + 1] = _d_0;
          return term_tsk(FID_______Telomare_one, _t_18);
        }
        r0 = _p_0;
        r1 = _d_0;
        WL_JMP(FID_______Telomare_one);
      }
    } else {
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_one)) {
        u64 _t_19 = task_node(e, FID_______Telomare_one, WL_CONT, WL_IDX, 0);
        e.mem[_t_19 + 0] = _p_0;
        e.mem[_t_19 + 1] = _d_0;
        return term_tsk(FID_______Telomare_one, _t_19);
      }
      r0 = _p_0;
      r1 = _d_0;
      WL_JMP(FID_______Telomare_one);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_exec_k306)
    WL_POPN(1);
    Term _d_1 = STK(0);
    u32 _h_0 = r0;
    Term _h_1 = r1;
    Term _h_2 = r2;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_29(e, _o_0, _h_0, _h_1, _h_2) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_pgo)) {
      u64 _t_2 = task_node(e, FID_______Telomare_pgo, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _v_0;
      e.mem[_t_2 + 1] = _d_1;
      return term_tsk(FID_______Telomare_pgo, _t_2);
    }
    r0 = _v_0;
    r1 = _d_1;
    WL_JMP(FID_______Telomare_pgo);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_exec_k307)
    WL_POPN(1);
    Term _d_2 = STK(0);
    u32 _h_3 = r0;
    Term _h_4 = r1;
    Term _h_5 = r2;
    WL_OPEN
    Term _v_1 = 0;
    Term _o_1[1];
    if (spin_29(e, _o_1, _h_3, _h_4, _h_5) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    if (!seq) {
      u64 _t_12 = task_node(e, FID_______Telomare_pgo, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _v_1;
      e.mem[_t_12 + 1] = _d_2;
      return term_tsk(FID_______Telomare_pgo, _t_12);
    }
    r0 = _v_1;
    r1 = _d_2;
    WL_JMP(FID_______Telomare_pgo);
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
      if (spin_52(e, _o_0, _m_0, term_pak(CID__________Spec_Atom, 0)) == 0) {
        return 0;
      }
      _v_0 = _o_0[0];
      u64 _nd_1 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_1 + 0] = rfc_seal(e, _v_0);
      e.mem[_nd_1 + 1] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
      r0 = term_ctr(CID__________Spec_Pair, _nd_1);
      WL_RETN(1);
    } else {
      Term _p_1 = (_k_0 - 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _p_1;
        STK(1) = _m_0;
        STK(2) = FID_fullc_k310;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_fullc_k310, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_1;
        e.mem[_t_0 + 1] = _m_0;
        WL_CONT = term_tsk(FID_fullc_k310, _t_0);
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
  WL_CASE(FID_fullc_k310)
    WL_POPN(2);
    Term _p_2 = STK(0);
    Term _m_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_fullc_k311;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_fullc_k311, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_fullc_k311, _t_1);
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
  WL_CASE(FID_fullc_k311)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _h_2);
    e.mem[_nd_2 + 1] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID__________Spec_Pair, _nd_2);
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
        STK(2) = FID_dupt_k313;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_dupt_k313, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_0;
        e.mem[_t_0 + 1] = _w_0;
        WL_CONT = term_tsk(FID_dupt_k313, _t_0);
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
  WL_CASE(FID_dupt_k313)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _w_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_dupt_k314;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_dupt_k314, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_dupt_k314, _t_1);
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
  WL_CASE(FID_dupt_k314)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_2);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID__________Spec_Both, _nd_0);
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
        STK(2) = FID_full_k317;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_full_k317, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_0;
        e.mem[_t_0 + 1] = _leaf_0;
        WL_CONT = term_tsk(FID_full_k317, _t_0);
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
  WL_CASE(FID_full_k317)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _leaf_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_full_k318;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_full_k318, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_full_k318, _t_1);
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
  WL_CASE(FID_full_k318)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_2);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID__________Spec_Pair, _nd_0);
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
        STK(2) = FID_mapt_k321;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_mapt_k321, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_0;
        e.mem[_t_0 + 1] = _w_0;
        WL_CONT = term_tsk(FID_mapt_k321, _t_0);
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
  WL_CASE(FID_mapt_k321)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _w_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_mapt_k322;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_mapt_k322, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_mapt_k322, _t_1);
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
  WL_CASE(FID_mapt_k322)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, term_pak(CID__________Spec_Left, 0));
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_2);
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, term_pak(CID__________Spec_Right, 0));
    e.mem[_nd_1 + 1] = rfc_seal(e, _h_1);
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, term_ctr(CID__________Spec_Then, _nd_0));
    e.mem[_nd_2 + 1] = rfc_seal(e, term_ctr(CID__________Spec_Then, _nd_1));
    r0 = term_ctr(CID__________Spec_Both, _nd_2);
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
        STK(0) = FID_tw_k325;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_tw_k325, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_tw_k325, _t_0);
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
  WL_CASE(FID_tw_k325)
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_0);
    r0 = term_ctr(CID__________Spec_Twice, _nd_0);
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
    r0 = term_clo(FID_timed_c327, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c327)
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
      e.mem[_t_20 + 1] = term_clo(FID_timed_c328, _nd_1);
      e.mem[_t_20 + 2] = _x_0;
      return term_tsk(FID_IO_bind, _t_20);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_timed_c328, _nd_1);
    r2 = _x_0;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c328)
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
      STK(3) = FID_timed_k329;
      WL_PUSHN(4);
    } else {
      u64 _t_0 = task_node(e, FID_timed_k329, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _chip_2;
      e.mem[_t_0 + 1] = _j_5;
      e.mem[_t_0 + 2] = _x_1;
      WL_CONT = term_tsk(FID_timed_k329, _t_0);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_of)) {
      u64 _t_1 = task_node(e, FID_______Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _j_4;
      return term_tsk(FID_______Telomare_of, _t_1);
    }
    r0 = _j_4;
    WL_JMP(FID_______Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k329)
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
      STK(2) = FID_timed_k330;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_timed_k330, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _chip_3;
      e.mem[_t_2 + 1] = _x_2;
      WL_CONT = term_tsk(FID_timed_k330, _t_2);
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
  WL_CASE(FID_timed_k330)
    WL_POPN(2);
    Term _chip_4 = STK(0);
    Term _x_3 = STK(1);
    Term _r_0 = r0;
    WL_OPEN
    term_sink(e, _chip_4);
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = _x_3;
    e.mem[_nd_2 + 1] = _r_0;
    r0 = term_clo(FID_timed_c331, _nd_2);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c331)
    Term _x_5 = r0;
    Term _r_1 = r1;
    Term _x_4 = r2;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_53(e, _o_0, _r_1) == 0) {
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
      e.mem[_t_19 + 1] = term_clo(FID_timed_c332, _nd_4);
      e.mem[_t_19 + 2] = _x_4;
      return term_tsk(FID_IO_bind, _t_19);
    }
    r0 = term_clo(FID_IO_print_err, _nd_3);
    r1 = term_clo(FID_timed_c332, _nd_4);
    r2 = _x_4;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c332)
    Term _x_7 = r0;
    Term _r_3 = r1;
    Term _x_6 = r2;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_5 + 0] = _x_7;
    e.mem[_nd_5 + 1] = _r_3;
    r0 = term_clo(FID_timed_c333, _nd_5);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c333)
    Term _x_9 = r0;
    Term _r_4 = r1;
    Term _x_8 = r2;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_6 + 0] = _x_9;
    e.mem[_nd_6 + 1] = _r_4;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_18 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_18 + 1] = term_clo(FID_timed_c334, _nd_6);
      e.mem[_t_18 + 2] = _x_8;
      return term_tsk(FID_IO_bind, _t_18);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_timed_c334, _nd_6);
    r2 = _x_8;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c334)
    Term _x_11 = r0;
    Term _r_5 = r1;
    Term _x_10 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _x_11;
      STK(1) = _x_10;
      STK(2) = FID_timed_k335;
      WL_PUSHN(3);
    } else {
      u64 _t_4 = task_node(e, FID_timed_k335, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _x_11;
      e.mem[_t_4 + 1] = _x_10;
      WL_CONT = term_tsk(FID_timed_k335, _t_4);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_show)) {
      u64 _t_5 = task_node(e, FID_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _r_5;
      return term_tsk(FID_show, _t_5);
    }
    r0 = _r_5;
    WL_JMP(FID_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k335)
    WL_POPN(2);
    Term _x_12 = STK(0);
    Term _x_13 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_7 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_7 + 0] = _x_12;
    e.mem[_nd_7 + 1] = _x_13;
    e.mem[_nd_7 + 2] = _h_0;
    r0 = term_clo(FID_timed_c336, _nd_7);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c336)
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
      e.mem[_t_17 + 1] = term_clo(FID_timed_c337, _nd_9);
      e.mem[_t_17 + 2] = _x_14;
      return term_tsk(FID_IO_bind, _t_17);
    }
    r0 = term_clo(FID_IO_print, _nd_8);
    r1 = term_clo(FID_timed_c337, _nd_9);
    r2 = _x_14;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c337)
    Term _x_18 = r0;
    Term _x_19 = r1;
    Term _x_17 = r2;
    WL_OPEN
    u64 _nd_10 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_10 + 0] = _x_18;
    e.mem[_nd_10 + 1] = _x_19;
    r0 = term_clo(FID_timed_c338, _nd_10);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c338)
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
      e.mem[_t_16 + 1] = term_clo(FID_timed_c339, _nd_11);
      e.mem[_t_16 + 2] = _x_20;
      return term_tsk(FID_IO_bind, _t_16);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_timed_c339, _nd_11);
    r2 = _x_20;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_c339)
    Term _x_24 = r0;
    Term _x_25 = r1;
    Term _x_23 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _x_25;
      STK(1) = _x_23;
      STK(2) = FID_timed_k340;
      WL_PUSHN(3);
    } else {
      u64 _t_6 = task_node(e, FID_timed_k340, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _x_25;
      e.mem[_t_6 + 1] = _x_23;
      WL_CONT = term_tsk(FID_timed_k340, _t_6);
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
  WL_CASE(FID_timed_k340)
    WL_POPN(2);
    Term _x_26 = STK(0);
    Term _x_27 = STK(1);
    Term _h_2 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_2;
      STK(1) = FID_timed_k341;
      WL_PUSHN(2);
    } else {
      u64 _t_8 = task_node(e, FID_timed_k341, WL_CONT, WL_IDX, 1);
      e.mem[_t_8 + 0] = _h_2;
      WL_CONT = term_tsk(FID_timed_k341, _t_8);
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
  WL_CASE(FID_timed_k341)
    WL_POPN(1);
    Term _h_4 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_4;
      STK(1) = FID_timed_k342;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_timed_k342, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _h_4;
      WL_CONT = term_tsk(FID_timed_k342, _t_10);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_11 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_11 + 0] = term_ctr(CID_SCon, STAT_OFF + 79);
      e.mem[_t_11 + 1] = _h_3;
      return term_tsk(FID_String_append, _t_11);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 79);
    r1 = _h_3;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k342)
    WL_POPN(1);
    Term _h_6 = STK(0);
    Term _h_5 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_timed_k343;
      WL_PUSHN(1);
    } else {
      u64 _t_12 = task_node(e, FID_timed_k343, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_timed_k343, _t_12);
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
  WL_CASE(FID_timed_k343)
    Term _h_7 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_timed_k344;
      WL_PUSHN(1);
    } else {
      u64 _t_14 = task_node(e, FID_timed_k344, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_timed_k344, _t_14);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_15 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_15 + 0] = term_ctr(CID_SCon, STAT_OFF + 83);
      e.mem[_t_15 + 1] = _h_7;
      return term_tsk(FID_String_append, _t_15);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 83);
    r1 = _h_7;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_timed_k344)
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
      e.mem[_nd_0 + 0] = _f_0;
      e.mem[_nd_0 + 1] = _f_1;
      Term _o_0[1];
      if (spin_54(e, _o_0, term_ctr(CID_SCon, _nd_0)) == 0) {
        return 0;
      }
      _v_0 = _o_0[0];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _v_0;
        STK(1) = FID_Nat_read_k359;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_Nat_read_k359, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _v_0;
        WL_CONT = term_tsk(FID_Nat_read_k359, _t_0);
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
  WL_CASE(FID_Nat_read_k359)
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
      r0 = term_ctr(CID_SCon, STAT_OFF + 58);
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
        STK(1) = FID_String_append_k364;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_String_append_k364, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_0;
        WL_CONT = term_tsk(FID_String_append_k364, _t_0);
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
  WL_CASE(FID_String_append_k364)
    WL_POPN(1);
    u32 _f_2 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = _f_2;
    e.mem[_nd_0 + 1] = _h_0;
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
      u64 _sp_0 = term_loc(_js_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      u64 _sp_1 = term_loc(_f_0);
      Term _f_2 = e.mem[_sp_1 + 0];
      Term _f_3 = e.mem[_sp_1 + 1];
      heap_free(e, cls_fit(2), _sp_1);
      heap_free(e, cls_fit(2), _sp_0);
      if (seq) {
        WL_ROOM(5);
        STK(0) = _chip_0;
        STK(1) = _f_3;
        STK(2) = _f_1;
        STK(3) = _acc_0;
        STK(4) = FID_run_all_k366;
        WL_PUSHN(5);
      } else {
        u64 _t_0 = task_node(e, FID_run_all_k366, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _chip_0;
        e.mem[_t_0 + 1] = _f_3;
        e.mem[_t_0 + 2] = _f_1;
        e.mem[_t_0 + 3] = _acc_0;
        WL_CONT = term_tsk(FID_run_all_k366, _t_0);
        WL_IDX = 4;
      }
      if (!DEVICE && !seq && fid_nofk(FID_______Telomare_of)) {
        u64 _t_1 = task_node(e, FID_______Telomare_of, WL_CONT, WL_IDX, 0);
        e.mem[_t_1 + 0] = _f_2;
        return term_tsk(FID_______Telomare_of, _t_1);
      }
      r0 = _f_2;
      WL_JMP(FID_______Telomare_of);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_run_all_k366)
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
      STK(3) = FID_run_all_k367;
      WL_PUSHN(4);
    } else {
      u64 _t_2 = task_node(e, FID_run_all_k367, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _chip_1;
      e.mem[_t_2 + 1] = _f_5;
      e.mem[_t_2 + 2] = _acc_1;
      WL_CONT = term_tsk(FID_run_all_k367, _t_2);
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
  WL_CASE(FID_run_all_k367)
    WL_POPN(3);
    Term _chip_2 = STK(0);
    Term _f_6 = STK(1);
    u32 _acc_2 = STK(2);
    Term _h_1 = r0;
    WL_OPEN
    u32 _v_0 = 0;
    Term _o_0[1];
    if (spin_47(e, _o_0, _h_1, 0ull) == 0) {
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
                STK(0) = FID_job_k369;
                WL_PUSHN(1);
              } else {
                u64 _t_0 = task_node(e, FID_job_k369, WL_CONT, WL_IDX, 1);
                WL_CONT = term_tsk(FID_job_k369, _t_0);
                WL_IDX = 0;
              }
              if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                u64 _t_1 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                e.mem[_t_1 + 0] = _k_0;
                e.mem[_t_1 + 1] = term_ctr(CID__________Spec_Both, STAT_OFF + 69);
                return term_tsk(FID_tw, _t_1);
              }
              r0 = _k_0;
              r1 = term_ctr(CID__________Spec_Both, STAT_OFF + 69);
              WL_JMP(FID_tw);
            } else {
              r0 = term_pak(CID__________Spec_Same, 0);
              r1 = term_pak(CID__________Spec_Atom, 0);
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
            r0 = term_pak(CID__________Spec_Same, 0);
            r1 = term_pak(CID__________Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID__________Spec_Same, 0);
          r1 = term_pak(CID__________Spec_Atom, 0);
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
                    STK(1) = FID_job_k370;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_2 = task_node(e, FID_job_k370, WL_CONT, WL_IDX, 1);
                    e.mem[_t_2 + 0] = _k_0;
                    WL_CONT = term_tsk(FID_job_k370, _t_2);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_3 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_3 + 0] = _m_0;
                    e.mem[_t_3 + 1] = term_ctr(CID__________Spec_If, STAT_OFF + 66);
                    return term_tsk(FID_tw, _t_3);
                  }
                  r0 = _m_0;
                  r1 = term_ctr(CID__________Spec_If, STAT_OFF + 66);
                  WL_JMP(FID_tw);
                } else {
                  r0 = term_pak(CID__________Spec_Same, 0);
                  r1 = term_pak(CID__________Spec_Atom, 0);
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
                r0 = term_pak(CID__________Spec_Same, 0);
                r1 = term_pak(CID__________Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID__________Spec_Same, 0);
              r1 = term_pak(CID__________Spec_Atom, 0);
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
            r0 = term_pak(CID__________Spec_Same, 0);
            r1 = term_pak(CID__________Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID__________Spec_Same, 0);
          r1 = term_pak(CID__________Spec_Atom, 0);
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
                    STK(1) = FID_job_k373;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_8 = task_node(e, FID_job_k373, WL_CONT, WL_IDX, 1);
                    e.mem[_t_8 + 0] = _m_0;
                    WL_CONT = term_tsk(FID_job_k373, _t_8);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_9 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_9 + 0] = _k_0;
                    e.mem[_t_9 + 1] = term_ctr(CID__________Spec_If, STAT_OFF + 66);
                    return term_tsk(FID_tw, _t_9);
                  }
                  r0 = _k_0;
                  r1 = term_ctr(CID__________Spec_If, STAT_OFF + 66);
                  WL_JMP(FID_tw);
                } else {
                  r0 = term_pak(CID__________Spec_Same, 0);
                  r1 = term_pak(CID__________Spec_Atom, 0);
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
                r0 = term_pak(CID__________Spec_Same, 0);
                r1 = term_pak(CID__________Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID__________Spec_Same, 0);
              r1 = term_pak(CID__________Spec_Atom, 0);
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
            r0 = term_pak(CID__________Spec_Same, 0);
            r1 = term_pak(CID__________Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID__________Spec_Same, 0);
          r1 = term_pak(CID__________Spec_Atom, 0);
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
        r0 = term_pak(CID__________Spec_Same, 0);
        r1 = term_pak(CID__________Spec_Atom, 0);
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
                        STK(1) = FID_job_k374;
                        WL_PUSHN(2);
                      } else {
                        u64 _t_10 = task_node(e, FID_job_k374, WL_CONT, WL_IDX, 1);
                        e.mem[_t_10 + 0] = _m_0;
                        WL_CONT = term_tsk(FID_job_k374, _t_10);
                        WL_IDX = 1;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                        u64 _t_11 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                        e.mem[_t_11 + 0] = _k_0;
                        e.mem[_t_11 + 1] = term_ctr(CID__________Spec_If, STAT_OFF + 111);
                        return term_tsk(FID_tw, _t_11);
                      }
                      r0 = _k_0;
                      r1 = term_ctr(CID__________Spec_If, STAT_OFF + 111);
                      WL_JMP(FID_tw);
                    } else {
                      r0 = term_pak(CID__________Spec_Same, 0);
                      r1 = term_pak(CID__________Spec_Atom, 0);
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
                    r0 = term_pak(CID__________Spec_Same, 0);
                    r1 = term_pak(CID__________Spec_Atom, 0);
                    WL_RETN(2);
                  }
                } else {
                  r0 = term_pak(CID__________Spec_Same, 0);
                  r1 = term_pak(CID__________Spec_Atom, 0);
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
                r0 = term_pak(CID__________Spec_Same, 0);
                r1 = term_pak(CID__________Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID__________Spec_Same, 0);
              r1 = term_pak(CID__________Spec_Atom, 0);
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
            r0 = term_pak(CID__________Spec_Same, 0);
            r1 = term_pak(CID__________Spec_Atom, 0);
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
                    STK(1) = FID_job_k375;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_12 = task_node(e, FID_job_k375, WL_CONT, WL_IDX, 1);
                    e.mem[_t_12 + 0] = _k_0;
                    WL_CONT = term_tsk(FID_job_k375, _t_12);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_13 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_13 + 0] = _m_0;
                    e.mem[_t_13 + 1] = term_ctr(CID__________Spec_If, STAT_OFF + 66);
                    return term_tsk(FID_tw, _t_13);
                  }
                  r0 = _m_0;
                  r1 = term_ctr(CID__________Spec_If, STAT_OFF + 66);
                  WL_JMP(FID_tw);
                } else {
                  r0 = term_pak(CID__________Spec_Same, 0);
                  r1 = term_pak(CID__________Spec_Atom, 0);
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
                r0 = term_pak(CID__________Spec_Same, 0);
                r1 = term_pak(CID__________Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID__________Spec_Same, 0);
              r1 = term_pak(CID__________Spec_Atom, 0);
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
            r0 = term_pak(CID__________Spec_Same, 0);
            r1 = term_pak(CID__________Spec_Atom, 0);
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
                    STK(0) = FID_job_k377;
                    WL_PUSHN(1);
                  } else {
                    u64 _t_16 = task_node(e, FID_job_k377, WL_CONT, WL_IDX, 1);
                    WL_CONT = term_tsk(FID_job_k377, _t_16);
                    WL_IDX = 0;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_17 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_17 + 0] = _k_0;
                    e.mem[_t_17 + 1] = term_ctr(CID__________Spec_Both, STAT_OFF + 114);
                    return term_tsk(FID_tw, _t_17);
                  }
                  r0 = _k_0;
                  r1 = term_ctr(CID__________Spec_Both, STAT_OFF + 114);
                  WL_JMP(FID_tw);
                } else {
                  r0 = term_pak(CID__________Spec_Same, 0);
                  r1 = term_pak(CID__________Spec_Atom, 0);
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
                r0 = term_pak(CID__________Spec_Same, 0);
                r1 = term_pak(CID__________Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID__________Spec_Same, 0);
              r1 = term_pak(CID__________Spec_Atom, 0);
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
            r0 = term_pak(CID__________Spec_Same, 0);
            r1 = term_pak(CID__________Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID__________Spec_Same, 0);
          r1 = term_pak(CID__________Spec_Atom, 0);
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
                        STK(2) = FID_job_k378;
                        WL_PUSHN(3);
                      } else {
                        u64 _t_18 = task_node(e, FID_job_k378, WL_CONT, WL_IDX, 1);
                        e.mem[_t_18 + 0] = _k_0;
                        e.mem[_t_18 + 1] = _m_0;
                        WL_CONT = term_tsk(FID_job_k378, _t_18);
                        WL_IDX = 2;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                        u64 _t_19 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                        e.mem[_t_19 + 0] = 20ull;
                        e.mem[_t_19 + 1] = term_ctr(CID__________Spec_If, STAT_OFF + 66);
                        return term_tsk(FID_tw, _t_19);
                      }
                      r0 = 20ull;
                      r1 = term_ctr(CID__________Spec_If, STAT_OFF + 66);
                      WL_JMP(FID_tw);
                    } else {
                      r0 = term_pak(CID__________Spec_Same, 0);
                      r1 = term_pak(CID__________Spec_Atom, 0);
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
                    r0 = term_pak(CID__________Spec_Same, 0);
                    r1 = term_pak(CID__________Spec_Atom, 0);
                    WL_RETN(2);
                  }
                } else {
                  r0 = term_pak(CID__________Spec_Same, 0);
                  r1 = term_pak(CID__________Spec_Atom, 0);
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
                r0 = term_pak(CID__________Spec_Same, 0);
                r1 = term_pak(CID__________Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID__________Spec_Same, 0);
              r1 = term_pak(CID__________Spec_Atom, 0);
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
            r0 = term_pak(CID__________Spec_Same, 0);
            r1 = term_pak(CID__________Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID__________Spec_Same, 0);
          r1 = term_pak(CID__________Spec_Atom, 0);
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
                        STK(1) = FID_job_k381;
                        WL_PUSHN(2);
                      } else {
                        u64 _t_24 = task_node(e, FID_job_k381, WL_CONT, WL_IDX, 1);
                        e.mem[_t_24 + 0] = _k_0;
                        WL_CONT = term_tsk(FID_job_k381, _t_24);
                        WL_IDX = 1;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                        u64 _t_25 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                        e.mem[_t_25 + 0] = _m_0;
                        e.mem[_t_25 + 1] = term_ctr(CID__________Spec_If, STAT_OFF + 66);
                        return term_tsk(FID_tw, _t_25);
                      }
                      r0 = _m_0;
                      r1 = term_ctr(CID__________Spec_If, STAT_OFF + 66);
                      WL_JMP(FID_tw);
                    } else {
                      r0 = term_pak(CID__________Spec_Same, 0);
                      r1 = term_pak(CID__________Spec_Atom, 0);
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
                    r0 = term_pak(CID__________Spec_Same, 0);
                    r1 = term_pak(CID__________Spec_Atom, 0);
                    WL_RETN(2);
                  }
                } else {
                  r0 = term_pak(CID__________Spec_Same, 0);
                  r1 = term_pak(CID__________Spec_Atom, 0);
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
                r0 = term_pak(CID__________Spec_Same, 0);
                r1 = term_pak(CID__________Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID__________Spec_Same, 0);
              r1 = term_pak(CID__________Spec_Atom, 0);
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
            r0 = term_pak(CID__________Spec_Same, 0);
            r1 = term_pak(CID__________Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID__________Spec_Same, 0);
          r1 = term_pak(CID__________Spec_Atom, 0);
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
                        STK(1) = FID_job_k384;
                        WL_PUSHN(2);
                      } else {
                        u64 _t_30 = task_node(e, FID_job_k384, WL_CONT, WL_IDX, 1);
                        e.mem[_t_30 + 0] = _m_0;
                        WL_CONT = term_tsk(FID_job_k384, _t_30);
                        WL_IDX = 1;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                        u64 _t_31 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                        e.mem[_t_31 + 0] = _k_0;
                        e.mem[_t_31 + 1] = term_ctr(CID__________Spec_If, STAT_OFF + 118);
                        return term_tsk(FID_tw, _t_31);
                      }
                      r0 = _k_0;
                      r1 = term_ctr(CID__________Spec_If, STAT_OFF + 118);
                      WL_JMP(FID_tw);
                    } else {
                      r0 = term_pak(CID__________Spec_Same, 0);
                      r1 = term_pak(CID__________Spec_Atom, 0);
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
                    r0 = term_pak(CID__________Spec_Same, 0);
                    r1 = term_pak(CID__________Spec_Atom, 0);
                    WL_RETN(2);
                  }
                } else {
                  r0 = term_pak(CID__________Spec_Same, 0);
                  r1 = term_pak(CID__________Spec_Atom, 0);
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
                r0 = term_pak(CID__________Spec_Same, 0);
                r1 = term_pak(CID__________Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              r0 = term_pak(CID__________Spec_Same, 0);
              r1 = term_pak(CID__________Spec_Atom, 0);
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
            r0 = term_pak(CID__________Spec_Same, 0);
            r1 = term_pak(CID__________Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          r0 = term_pak(CID__________Spec_Same, 0);
          r1 = term_pak(CID__________Spec_Atom, 0);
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
        r0 = term_pak(CID__________Spec_Same, 0);
        r1 = term_pak(CID__________Spec_Atom, 0);
        WL_RETN(2);
      }
    } else {
      r0 = term_pak(CID__________Spec_Same, 0);
      r1 = term_pak(CID__________Spec_Atom, 0);
      WL_RETN(2);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k369)
    Term _h_0 = r0;
    WL_OPEN
    r0 = _h_0;
    r1 = term_pak(CID__________Spec_Atom, 0);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k370)
    WL_POPN(1);
    Term _k_1 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _k_1;
      STK(1) = FID_job_k371;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID_job_k371, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _k_1;
      WL_CONT = term_tsk(FID_job_k371, _t_4);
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
  WL_CASE(FID_job_k371)
    WL_POPN(1);
    Term _k_2 = STK(0);
    Term _h_2 = r0;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_52(e, _o_0, ((u64)1000ull), term_pak(CID__________Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _v_0);
    e.mem[_nd_0 + 1] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_2;
      STK(1) = FID_job_k372;
      WL_PUSHN(2);
    } else {
      u64 _t_6 = task_node(e, FID_job_k372, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _h_2;
      WL_CONT = term_tsk(FID_job_k372, _t_6);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_full)) {
      u64 _t_7 = task_node(e, FID_full, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _k_2;
      e.mem[_t_7 + 1] = term_ctr(CID__________Spec_Pair, _nd_0);
      return term_tsk(FID_full, _t_7);
    }
    r0 = _k_2;
    r1 = term_ctr(CID__________Spec_Pair, _nd_0);
    WL_JMP(FID_full);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k372)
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
  WL_CASE(FID_job_k373)
    WL_POPN(1);
    Term _m_1 = STK(0);
    Term _h_5 = r0;
    WL_OPEN
    Term _v_1 = 0;
    Term _o_1[1];
    if (spin_52(e, _o_1, _m_1, term_pak(CID__________Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, _v_1);
    e.mem[_nd_1 + 1] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
    r0 = _h_5;
    r1 = term_ctr(CID__________Spec_Pair, _nd_1);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k374)
    WL_POPN(1);
    Term _m_2 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    Term _v_2 = 0;
    Term _o_2[1];
    if (spin_52(e, _o_2, _m_2, term_pak(CID__________Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_2 = _o_2[0];
    r0 = _h_6;
    r1 = _v_2;
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k375)
    WL_POPN(1);
    Term _k_3 = STK(0);
    Term _h_7 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_job_k376;
      WL_PUSHN(1);
    } else {
      u64 _t_14 = task_node(e, FID_job_k376, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_job_k376, _t_14);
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
  WL_CASE(FID_job_k376)
    Term _h_8 = r0;
    WL_OPEN
    Term _v_3 = 0;
    Term _o_3[1];
    if (spin_52(e, _o_3, ((u64)1000ull), term_pak(CID__________Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_3 = _o_3[0];
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _v_3);
    e.mem[_nd_2 + 1] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
    r0 = _h_8;
    r1 = term_ctr(CID__________Spec_Pair, _nd_2);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k377)
    Term _h_9 = r0;
    WL_OPEN
    r0 = _h_9;
    r1 = term_pak(CID__________Spec_Atom, 0);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k378)
    WL_POPN(2);
    Term _k_4 = STK(0);
    Term _m_3 = STK(1);
    Term _h_10 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _k_4;
      STK(1) = _m_3;
      STK(2) = FID_job_k379;
      WL_PUSHN(3);
    } else {
      u64 _t_20 = task_node(e, FID_job_k379, WL_CONT, WL_IDX, 1);
      e.mem[_t_20 + 0] = _k_4;
      e.mem[_t_20 + 1] = _m_3;
      WL_CONT = term_tsk(FID_job_k379, _t_20);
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
  WL_CASE(FID_job_k379)
    WL_POPN(2);
    Term _k_5 = STK(0);
    Term _m_4 = STK(1);
    Term _h_11 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_11;
      STK(1) = FID_job_k380;
      WL_PUSHN(2);
    } else {
      u64 _t_22 = task_node(e, FID_job_k380, WL_CONT, WL_IDX, 1);
      e.mem[_t_22 + 0] = _h_11;
      WL_CONT = term_tsk(FID_job_k380, _t_22);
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
  WL_CASE(FID_job_k380)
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
  WL_CASE(FID_job_k381)
    WL_POPN(1);
    Term _k_6 = STK(0);
    Term _h_14 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _k_6;
      STK(1) = FID_job_k382;
      WL_PUSHN(2);
    } else {
      u64 _t_26 = task_node(e, FID_job_k382, WL_CONT, WL_IDX, 1);
      e.mem[_t_26 + 0] = _k_6;
      WL_CONT = term_tsk(FID_job_k382, _t_26);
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
  WL_CASE(FID_job_k382)
    WL_POPN(1);
    Term _k_7 = STK(0);
    Term _h_15 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_15;
      STK(1) = FID_job_k383;
      WL_PUSHN(2);
    } else {
      u64 _t_28 = task_node(e, FID_job_k383, WL_CONT, WL_IDX, 1);
      e.mem[_t_28 + 0] = _h_15;
      WL_CONT = term_tsk(FID_job_k383, _t_28);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_full)) {
      u64 _t_29 = task_node(e, FID_full, WL_CONT, WL_IDX, 0);
      e.mem[_t_29 + 0] = _k_7;
      e.mem[_t_29 + 1] = term_pak(CID__________Spec_Atom, 0);
      return term_tsk(FID_full, _t_29);
    }
    r0 = _k_7;
    r1 = term_pak(CID__________Spec_Atom, 0);
    WL_JMP(FID_full);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k383)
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
  WL_CASE(FID_job_k384)
    WL_POPN(1);
    Term _m_5 = STK(0);
    Term _h_18 = r0;
    WL_OPEN
    Term _v_4 = 0;
    Term _o_4[1];
    if (spin_52(e, _o_4, _m_5, term_pak(CID__________Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_4 = _o_4[0];
    u64 _nd_3 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_3 + 0] = rfc_seal(e, _v_4);
    e.mem[_nd_3 + 1] = rfc_seal(e, term_pak(CID__________Spec_Atom, 0));
    r0 = _h_18;
    r1 = term_ctr(CID__________Spec_Pair, _nd_3);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_nat)
    Term _s_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_nat_k399;
      WL_PUSHN(1);
    } else {
      u64 _t_0 = task_node(e, FID_nat_k399, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_nat_k399, _t_0);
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
  WL_CASE(FID_nat_k399)
    u32 _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    Term _o_0[1];
    if (spin_55(e, _o_0, _h_0, _h_1, 0) == 0) {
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
        STK(4) = FID_jobs_k401;
        WL_PUSHN(5);
      } else {
        u64 _t_0 = task_node(e, FID_jobs_k401, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_0;
        e.mem[_t_0 + 1] = _name_0;
        e.mem[_t_0 + 2] = _k_0;
        e.mem[_t_0 + 3] = _m_0;
        WL_CONT = term_tsk(FID_jobs_k401, _t_0);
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
  WL_CASE(FID_jobs_k401)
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
      STK(2) = FID_jobs_k402;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_jobs_k402, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _h_0;
      e.mem[_t_2 + 1] = _h_1;
      WL_CONT = term_tsk(FID_jobs_k402, _t_2);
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
  WL_CASE(FID_jobs_k402)
    WL_POPN(2);
    Term _h_3 = STK(0);
    Term _h_4 = STK(1);
    Term _h_2 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = _h_3;
    e.mem[_nd_0 + 1] = _h_4;
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = term_ctr(CID_Job, _nd_0);
    e.mem[_nd_1 + 1] = _h_2;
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
      e.mem[_t_3 + 1] = term_clo(FID_IO_bind_c447, _nd_0);
      return term_tsk(FID_Clo_apply, _t_3);
    }
    r0 = _m_0;
    r1 = term_clo(FID_IO_bind_c447, _nd_0);
    WL_JMP(FID_Clo_apply);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_IO_bind_c447)
    Term _f_1 = r0;
    Term _k_1 = r1;
    Term _x_0 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _k_1;
      STK(1) = FID_IO_bind_k448;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_IO_bind_k448, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _k_1;
      WL_CONT = term_tsk(FID_IO_bind_k448, _t_0);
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
  WL_CASE(FID_IO_bind_k448)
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
    r0 = term_clo(FID_main_c450, 0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c450)
    Term _x_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_62 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_62 + 0] = term_clo(FID_IO_args, 0);
      e.mem[_t_62 + 1] = term_clo(FID_main_c451, 0);
      e.mem[_t_62 + 2] = _x_0;
      return term_tsk(FID_IO_bind, _t_62);
    }
    r0 = term_clo(FID_IO_args, 0);
    r1 = term_clo(FID_main_c451, 0);
    r2 = _x_0;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c451)
    Term _x_1 = r0;
    WL_OPEN
    if (term_aux(_x_1) == CID_Con) {
      u64 _sp_0 = term_loc(_x_1);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      term_sink(e, _f_0);
      if (term_aux(_f_1) == CID_Con) {
        u64 _sp_1 = term_loc(_f_1);
        Term _f_2 = e.mem[_sp_1 + 0];
        Term _f_3 = e.mem[_sp_1 + 1];
        if (term_aux(_f_3) == CID_Con) {
          u64 _sp_2 = term_loc(_f_3);
          Term _f_4 = e.mem[_sp_2 + 0];
          Term _f_5 = e.mem[_sp_2 + 1];
          if (term_aux(_f_5) == CID_Con) {
            u64 _sp_3 = term_loc(_f_5);
            Term _f_6 = e.mem[_sp_3 + 0];
            Term _f_7 = e.mem[_sp_3 + 1];
            if (term_aux(_f_7) == CID_Con) {
              u64 _sp_4 = term_loc(_f_7);
              Term _f_8 = e.mem[_sp_4 + 0];
              Term _f_9 = e.mem[_sp_4 + 1];
              if (term_aux(_f_9) == CID_Con) {
                u64 _sp_5 = term_loc(_f_9);
                Term _f_10 = e.mem[_sp_5 + 0];
                Term _f_11 = e.mem[_sp_5 + 1];
                term_sink(e, _f_11);
                heap_free(e, cls_fit(2), _sp_5);
                heap_free(e, cls_fit(2), _sp_4);
                heap_free(e, cls_fit(2), _sp_3);
                heap_free(e, cls_fit(2), _sp_2);
                heap_free(e, cls_fit(2), _sp_1);
                heap_free(e, cls_fit(2), _sp_0);
                if (seq) {
                  WL_ROOM(5);
                  STK(0) = _f_2;
                  STK(1) = _f_4;
                  STK(2) = _f_6;
                  STK(3) = _f_8;
                  STK(4) = FID_main_k452;
                  WL_PUSHN(5);
                } else {
                  u64 _t_0 = task_node(e, FID_main_k452, WL_CONT, WL_IDX, 1);
                  e.mem[_t_0 + 0] = _f_2;
                  e.mem[_t_0 + 1] = _f_4;
                  e.mem[_t_0 + 2] = _f_6;
                  e.mem[_t_0 + 3] = _f_8;
                  WL_CONT = term_tsk(FID_main_k452, _t_0);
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
                heap_free(e, cls_fit(2), _sp_4);
                heap_free(e, cls_fit(2), _sp_3);
                heap_free(e, cls_fit(2), _sp_2);
                heap_free(e, cls_fit(2), _sp_1);
                heap_free(e, cls_fit(2), _sp_0);
                if (seq) {
                  WL_ROOM(4);
                  STK(0) = _f_2;
                  STK(1) = _f_4;
                  STK(2) = _f_8;
                  STK(3) = FID_main_k467;
                  WL_PUSHN(4);
                } else {
                  u64 _t_21 = task_node(e, FID_main_k467, WL_CONT, WL_IDX, 1);
                  e.mem[_t_21 + 0] = _f_2;
                  e.mem[_t_21 + 1] = _f_4;
                  e.mem[_t_21 + 2] = _f_8;
                  WL_CONT = term_tsk(FID_main_k467, _t_21);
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
              u64 _nd_39 = heap_alloc(e, cls_fit(1));
              e.mem[_nd_39 + 0] = term_ctr(CID_SCon, STAT_OFF + 281);
              heap_free(e, cls_fit(2), _sp_3);
              heap_free(e, cls_fit(2), _sp_2);
              heap_free(e, cls_fit(2), _sp_1);
              heap_free(e, cls_fit(2), _sp_0);
              r0 = term_clo(FID_IO_print, _nd_39);
              WL_RETN(1);
            }
          } else {
            term_sink(e, _f_2);
            term_sink(e, _f_4);
            term_sink(e, _f_5);
            u64 _nd_40 = heap_alloc(e, cls_fit(1));
            e.mem[_nd_40 + 0] = term_ctr(CID_SCon, STAT_OFF + 281);
            heap_free(e, cls_fit(2), _sp_2);
            heap_free(e, cls_fit(2), _sp_1);
            heap_free(e, cls_fit(2), _sp_0);
            r0 = term_clo(FID_IO_print, _nd_40);
            WL_RETN(1);
          }
        } else {
          term_sink(e, _f_2);
          term_sink(e, _f_3);
          u64 _nd_41 = heap_alloc(e, cls_fit(1));
          e.mem[_nd_41 + 0] = term_ctr(CID_SCon, STAT_OFF + 281);
          heap_free(e, cls_fit(2), _sp_1);
          heap_free(e, cls_fit(2), _sp_0);
          r0 = term_clo(FID_IO_print, _nd_41);
          WL_RETN(1);
        }
      } else {
        term_sink(e, _f_1);
        u64 _nd_42 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_42 + 0] = term_ctr(CID_SCon, STAT_OFF + 281);
        heap_free(e, cls_fit(2), _sp_0);
        r0 = term_clo(FID_IO_print, _nd_42);
        WL_RETN(1);
      }
    } else {
      term_sink(e, _x_1);
      u64 _nd_43 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_43 + 0] = term_ctr(CID_SCon, STAT_OFF + 281);
      r0 = term_clo(FID_IO_print, _nd_43);
      WL_RETN(1);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k452)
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
      STK(4) = FID_main_k453;
      WL_PUSHN(5);
    } else {
      u64 _t_2 = task_node(e, FID_main_k453, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _f_12;
      e.mem[_t_2 + 1] = _f_13;
      e.mem[_t_2 + 2] = _f_15;
      e.mem[_t_2 + 3] = _h_0;
      WL_CONT = term_tsk(FID_main_k453, _t_2);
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
  WL_CASE(FID_main_k453)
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
      STK(4) = FID_main_k454;
      WL_PUSHN(5);
    } else {
      u64 _t_4 = task_node(e, FID_main_k454, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _f_16;
      e.mem[_t_4 + 1] = _f_17;
      e.mem[_t_4 + 2] = _h_2;
      e.mem[_t_4 + 3] = _h_1;
      WL_CONT = term_tsk(FID_main_k454, _t_4);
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
  WL_CASE(FID_main_k454)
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
      STK(1) = FID_main_k455;
      WL_PUSHN(2);
    } else {
      u64 _t_6 = task_node(e, FID_main_k455, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _f_19;
      WL_CONT = term_tsk(FID_main_k455, _t_6);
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
  WL_CASE(FID_main_k455)
    WL_POPN(1);
    Term _f_21 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = _f_21;
    e.mem[_nd_0 + 1] = _h_6;
    r0 = term_clo(FID_main_c456, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c456)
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
      e.mem[_t_20 + 1] = term_clo(FID_main_c457, _nd_1);
      e.mem[_t_20 + 2] = _x_2;
      return term_tsk(FID_IO_bind, _t_20);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_main_c457, _nd_1);
    r2 = _x_2;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c457)
    Term _f_23 = r0;
    Term _h_8 = r1;
    Term _x_3 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _x_3;
      STK(1) = FID_main_k458;
      WL_PUSHN(2);
    } else {
      u64 _t_8 = task_node(e, FID_main_k458, WL_CONT, WL_IDX, 1);
      e.mem[_t_8 + 0] = _x_3;
      WL_CONT = term_tsk(FID_main_k458, _t_8);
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
  WL_CASE(FID_main_k458)
    WL_POPN(1);
    Term _x_4 = STK(0);
    u32 _s_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _x_4;
      STK(1) = FID_main_k459;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_main_k459, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _x_4;
      WL_CONT = term_tsk(FID_main_k459, _t_10);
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
  WL_CASE(FID_main_k459)
    WL_POPN(1);
    Term _x_5 = STK(0);
    Term _h_9 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _x_5;
      STK(1) = FID_main_k460;
      WL_PUSHN(2);
    } else {
      u64 _t_12 = task_node(e, FID_main_k460, WL_CONT, WL_IDX, 1);
      e.mem[_t_12 + 0] = _x_5;
      WL_CONT = term_tsk(FID_main_k460, _t_12);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_13 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = term_ctr(CID_SCon, STAT_OFF + 125);
      e.mem[_t_13 + 1] = _h_9;
      return term_tsk(FID_String_append, _t_13);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 125);
    r1 = _h_9;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k460)
    WL_POPN(1);
    Term _x_6 = STK(0);
    Term _h_10 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = _x_6;
    e.mem[_nd_2 + 1] = _h_10;
    r0 = term_clo(FID_main_c461, _nd_2);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c461)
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
      e.mem[_t_19 + 1] = term_clo(FID_main_c462, _nd_4);
      e.mem[_t_19 + 2] = _x_7;
      return term_tsk(FID_IO_bind, _t_19);
    }
    r0 = term_clo(FID_IO_print_err, _nd_3);
    r1 = term_clo(FID_main_c462, _nd_4);
    r2 = _x_7;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c462)
    Term _x_10 = r0;
    Term _x_9 = r1;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_5 + 0] = _x_10;
    r0 = term_clo(FID_main_c463, _nd_5);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c463)
    Term _x_12 = r0;
    Term _x_11 = r1;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_6 + 0] = _x_12;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_18 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_18 + 1] = term_clo(FID_main_c464, _nd_6);
      e.mem[_t_18 + 2] = _x_11;
      return term_tsk(FID_IO_bind, _t_18);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_main_c464, _nd_6);
    r2 = _x_11;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c464)
    Term _x_14 = r0;
    Term _x_13 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k465;
      WL_PUSHN(1);
    } else {
      u64 _t_14 = task_node(e, FID_main_k465, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k465, _t_14);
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
  WL_CASE(FID_main_k465)
    Term _h_12 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k466;
      WL_PUSHN(1);
    } else {
      u64 _t_16 = task_node(e, FID_main_k466, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k466, _t_16);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_17 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_17 + 0] = term_ctr(CID_SCon, STAT_OFF + 137);
      e.mem[_t_17 + 1] = _h_12;
      return term_tsk(FID_String_append, _t_17);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 137);
    r1 = _h_12;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k466)
    Term _h_13 = r0;
    WL_OPEN
    u64 _nd_7 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_7 + 0] = _h_13;
    r0 = term_clo(FID_IO_print, _nd_7);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k467)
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
      STK(3) = FID_main_k468;
      WL_PUSHN(4);
    } else {
      u64 _t_23 = task_node(e, FID_main_k468, WL_CONT, WL_IDX, 1);
      e.mem[_t_23 + 0] = _f_24;
      e.mem[_t_23 + 1] = _f_25;
      e.mem[_t_23 + 2] = _h_14;
      WL_CONT = term_tsk(FID_main_k468, _t_23);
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
  WL_CASE(FID_main_k468)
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
      STK(2) = FID_main_k469;
      WL_PUSHN(3);
    } else {
      u64 _t_25 = task_node(e, FID_main_k469, WL_CONT, WL_IDX, 1);
      e.mem[_t_25 + 0] = _f_27;
      e.mem[_t_25 + 1] = _f_28;
      WL_CONT = term_tsk(FID_main_k469, _t_25);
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
  WL_CASE(FID_main_k469)
    WL_POPN(2);
    Term _f_29 = STK(0);
    Term _f_30 = STK(1);
    Term _h_17 = r0;
    Term _h_18 = r1;
    WL_OPEN
    term_sink(e, _f_30);
    if (term_aux(_f_29) == CID_SCon) {
      Term _fb_0[2];
      u64 _sp_6 = ctr_take(e, _f_29, 2, _fb_0);
      u32 _f_31 = _fb_0[0];
      Term _f_32 = _fb_0[1];
      if (_f_31 == 98) {
        if (term_aux(_f_32) == CID_SCon) {
          Term _fb_1[2];
          u64 _sp_7 = ctr_take(e, _f_32, 2, _fb_1);
          u32 _f_33 = _fb_1[0];
          Term _f_34 = _fb_1[1];
          if (_f_33 == 111) {
            if (term_aux(_f_34) == CID_SCon) {
              Term _fb_2[2];
              u64 _sp_8 = ctr_take(e, _f_34, 2, _fb_2);
              u32 _f_35 = _fb_2[0];
              Term _f_36 = _fb_2[1];
              if (_f_35 == 117) {
                if (term_aux(_f_36) == CID_SCon) {
                  Term _fb_3[2];
                  u64 _sp_9 = ctr_take(e, _f_36, 2, _fb_3);
                  u32 _f_37 = _fb_3[0];
                  Term _f_38 = _fb_3[1];
                  if (_f_37 == 110) {
                    if (term_aux(_f_38) == CID_SCon) {
                      Term _fb_4[2];
                      u64 _sp_10 = ctr_take(e, _f_38, 2, _fb_4);
                      u32 _f_39 = _fb_4[0];
                      Term _f_40 = _fb_4[1];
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
                            STK(1) = FID_main_k470;
                            WL_PUSHN(2);
                          } else {
                            u64 _t_27 = task_node(e, FID_main_k470, WL_CONT, WL_IDX, 1);
                            e.mem[_t_27 + 0] = _h_18;
                            WL_CONT = term_tsk(FID_main_k470, _t_27);
                            WL_IDX = 1;
                          }
                          if (!DEVICE && !seq && fid_nofk(FID_______Telomare_of)) {
                            u64 _t_28 = task_node(e, FID_______Telomare_of, WL_CONT, WL_IDX, 0);
                            e.mem[_t_28 + 0] = _h_17;
                            return term_tsk(FID_______Telomare_of, _t_28);
                          }
                          r0 = _h_17;
                          WL_JMP(FID_______Telomare_of);
                        } else {
                          u64 _nd_9 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
                          e.mem[_nd_9 + 0] = 100ull;
                          e.mem[_nd_9 + 1] = _f_40;
                          u64 _nd_10 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                          e.mem[_nd_10 + 0] = 110ull;
                          e.mem[_nd_10 + 1] = term_ctr(CID_SCon, _nd_9);
                          u64 _nd_11 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                          e.mem[_nd_11 + 0] = 117ull;
                          e.mem[_nd_11 + 1] = term_ctr(CID_SCon, _nd_10);
                          u64 _nd_12 = _sp_9 >= HEAP_OFF ? _sp_9 : heap_alloc(e, cls_fit(2));
                          e.mem[_nd_12 + 0] = 111ull;
                          e.mem[_nd_12 + 1] = term_ctr(CID_SCon, _nd_11);
                          u64 _nd_13 = _sp_10 >= HEAP_OFF ? _sp_10 : heap_alloc(e, cls_fit(2));
                          e.mem[_nd_13 + 0] = 98ull;
                          e.mem[_nd_13 + 1] = term_ctr(CID_SCon, _nd_12);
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
                        u32 _286_0 = ((_f_39 >> 0) & 1);
                        u32 _287_0 = ((_f_39 >> 1) & 1);
                        u32 _287_1 = ((_f_39 >> 2) & 1);
                        u32 _287_2 = ((_f_39 >> 3) & 1);
                        u32 _287_3 = ((_f_39 >> 4) & 1);
                        u32 _287_4 = ((_f_39 >> 5) & 1);
                        u32 _287_5 = ((_f_39 >> 6) & 1);
                        u32 _287_6 = ((_f_39 >> 7) & 1);
                        u32 _287_7 = ((_f_39 >> 8) & 1);
                        u32 _287_8 = ((_f_39 >> 9) & 1);
                        u32 _287_9 = ((_f_39 >> 10) & 1);
                        u32 _287_10 = ((_f_39 >> 11) & 1);
                        u32 _287_11 = ((_f_39 >> 12) & 1);
                        u32 _287_12 = ((_f_39 >> 13) & 1);
                        u32 _287_13 = ((_f_39 >> 14) & 1);
                        u32 _287_14 = ((_f_39 >> 15) & 1);
                        u32 _287_15 = ((_f_39 >> 16) & 1);
                        u32 _287_16 = ((_f_39 >> 17) & 1);
                        u32 _287_17 = ((_f_39 >> 18) & 1);
                        u32 _287_18 = ((_f_39 >> 19) & 1);
                        u32 _287_19 = ((_f_39 >> 20) & 1);
                        u32 _287_20 = ((_f_39 >> 21) & 1);
                        u32 _287_21 = ((_f_39 >> 22) & 1);
                        u32 _287_22 = ((_f_39 >> 23) & 1);
                        u32 _287_23 = ((_f_39 >> 24) & 1);
                        u32 _287_24 = ((_f_39 >> 25) & 1);
                        u32 _287_25 = ((_f_39 >> 26) & 1);
                        u32 _287_26 = ((_f_39 >> 27) & 1);
                        u32 _287_27 = ((_f_39 >> 28) & 1);
                        u32 _287_28 = ((_f_39 >> 29) & 1);
                        u32 _287_29 = ((_f_39 >> 30) & 1);
                        u32 _287_30 = ((_f_39 >> 31) & 1);
                        u64 _nd_14 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
                        e.mem[_nd_14 + 0] = (((u64)_286_0 << 0) | ((u64)_287_0 << 1) | ((u64)_287_1 << 2) | ((u64)_287_2 << 3) | ((u64)_287_3 << 4) | ((u64)_287_4 << 5) | ((u64)_287_5 << 6) | ((u64)_287_6 << 7) | ((u64)_287_7 << 8) | ((u64)_287_8 << 9) | ((u64)_287_9 << 10) | ((u64)_287_10 << 11) | ((u64)_287_11 << 12) | ((u64)_287_12 << 13) | ((u64)_287_13 << 14) | ((u64)_287_14 << 15) | ((u64)_287_15 << 16) | ((u64)_287_16 << 17) | ((u64)_287_17 << 18) | ((u64)_287_18 << 19) | ((u64)_287_19 << 20) | ((u64)_287_20 << 21) | ((u64)_287_21 << 22) | ((u64)_287_22 << 23) | ((u64)_287_23 << 24) | ((u64)_287_24 << 25) | ((u64)_287_25 << 26) | ((u64)_287_26 << 27) | ((u64)_287_27 << 28) | ((u64)_287_28 << 29) | ((u64)_287_29 << 30) | ((u64)_287_30 << 31));
                        e.mem[_nd_14 + 1] = _f_40;
                        u64 _nd_15 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                        e.mem[_nd_15 + 0] = 110ull;
                        e.mem[_nd_15 + 1] = term_ctr(CID_SCon, _nd_14);
                        u64 _nd_16 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                        e.mem[_nd_16 + 0] = 117ull;
                        e.mem[_nd_16 + 1] = term_ctr(CID_SCon, _nd_15);
                        u64 _nd_17 = _sp_9 >= HEAP_OFF ? _sp_9 : heap_alloc(e, cls_fit(2));
                        e.mem[_nd_17 + 0] = 111ull;
                        e.mem[_nd_17 + 1] = term_ctr(CID_SCon, _nd_16);
                        u64 _nd_18 = _sp_10 >= HEAP_OFF ? _sp_10 : heap_alloc(e, cls_fit(2));
                        e.mem[_nd_18 + 0] = 98ull;
                        e.mem[_nd_18 + 1] = term_ctr(CID_SCon, _nd_17);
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
                      e.mem[_nd_19 + 0] = 110ull;
                      e.mem[_nd_19 + 1] = _f_38;
                      u64 _nd_20 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                      e.mem[_nd_20 + 0] = 117ull;
                      e.mem[_nd_20 + 1] = term_ctr(CID_SCon, _nd_19);
                      u64 _nd_21 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                      e.mem[_nd_21 + 0] = 111ull;
                      e.mem[_nd_21 + 1] = term_ctr(CID_SCon, _nd_20);
                      u64 _nd_22 = _sp_9 >= HEAP_OFF ? _sp_9 : heap_alloc(e, cls_fit(2));
                      e.mem[_nd_22 + 0] = 98ull;
                      e.mem[_nd_22 + 1] = term_ctr(CID_SCon, _nd_21);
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
                    u32 _218_0 = ((_f_37 >> 0) & 1);
                    u32 _219_0 = ((_f_37 >> 1) & 1);
                    u32 _219_1 = ((_f_37 >> 2) & 1);
                    u32 _219_2 = ((_f_37 >> 3) & 1);
                    u32 _219_3 = ((_f_37 >> 4) & 1);
                    u32 _219_4 = ((_f_37 >> 5) & 1);
                    u32 _219_5 = ((_f_37 >> 6) & 1);
                    u32 _219_6 = ((_f_37 >> 7) & 1);
                    u32 _219_7 = ((_f_37 >> 8) & 1);
                    u32 _219_8 = ((_f_37 >> 9) & 1);
                    u32 _219_9 = ((_f_37 >> 10) & 1);
                    u32 _219_10 = ((_f_37 >> 11) & 1);
                    u32 _219_11 = ((_f_37 >> 12) & 1);
                    u32 _219_12 = ((_f_37 >> 13) & 1);
                    u32 _219_13 = ((_f_37 >> 14) & 1);
                    u32 _219_14 = ((_f_37 >> 15) & 1);
                    u32 _219_15 = ((_f_37 >> 16) & 1);
                    u32 _219_16 = ((_f_37 >> 17) & 1);
                    u32 _219_17 = ((_f_37 >> 18) & 1);
                    u32 _219_18 = ((_f_37 >> 19) & 1);
                    u32 _219_19 = ((_f_37 >> 20) & 1);
                    u32 _219_20 = ((_f_37 >> 21) & 1);
                    u32 _219_21 = ((_f_37 >> 22) & 1);
                    u32 _219_22 = ((_f_37 >> 23) & 1);
                    u32 _219_23 = ((_f_37 >> 24) & 1);
                    u32 _219_24 = ((_f_37 >> 25) & 1);
                    u32 _219_25 = ((_f_37 >> 26) & 1);
                    u32 _219_26 = ((_f_37 >> 27) & 1);
                    u32 _219_27 = ((_f_37 >> 28) & 1);
                    u32 _219_28 = ((_f_37 >> 29) & 1);
                    u32 _219_29 = ((_f_37 >> 30) & 1);
                    u32 _219_30 = ((_f_37 >> 31) & 1);
                    u64 _nd_23 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
                    e.mem[_nd_23 + 0] = (((u64)_218_0 << 0) | ((u64)_219_0 << 1) | ((u64)_219_1 << 2) | ((u64)_219_2 << 3) | ((u64)_219_3 << 4) | ((u64)_219_4 << 5) | ((u64)_219_5 << 6) | ((u64)_219_6 << 7) | ((u64)_219_7 << 8) | ((u64)_219_8 << 9) | ((u64)_219_9 << 10) | ((u64)_219_10 << 11) | ((u64)_219_11 << 12) | ((u64)_219_12 << 13) | ((u64)_219_13 << 14) | ((u64)_219_14 << 15) | ((u64)_219_15 << 16) | ((u64)_219_16 << 17) | ((u64)_219_17 << 18) | ((u64)_219_18 << 19) | ((u64)_219_19 << 20) | ((u64)_219_20 << 21) | ((u64)_219_21 << 22) | ((u64)_219_22 << 23) | ((u64)_219_23 << 24) | ((u64)_219_24 << 25) | ((u64)_219_25 << 26) | ((u64)_219_26 << 27) | ((u64)_219_27 << 28) | ((u64)_219_28 << 29) | ((u64)_219_29 << 30) | ((u64)_219_30 << 31));
                    e.mem[_nd_23 + 1] = _f_38;
                    u64 _nd_24 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                    e.mem[_nd_24 + 0] = 117ull;
                    e.mem[_nd_24 + 1] = term_ctr(CID_SCon, _nd_23);
                    u64 _nd_25 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                    e.mem[_nd_25 + 0] = 111ull;
                    e.mem[_nd_25 + 1] = term_ctr(CID_SCon, _nd_24);
                    u64 _nd_26 = _sp_9 >= HEAP_OFF ? _sp_9 : heap_alloc(e, cls_fit(2));
                    e.mem[_nd_26 + 0] = 98ull;
                    e.mem[_nd_26 + 1] = term_ctr(CID_SCon, _nd_25);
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
                  e.mem[_nd_27 + 0] = 117ull;
                  e.mem[_nd_27 + 1] = _f_36;
                  u64 _nd_28 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                  e.mem[_nd_28 + 0] = 111ull;
                  e.mem[_nd_28 + 1] = term_ctr(CID_SCon, _nd_27);
                  u64 _nd_29 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                  e.mem[_nd_29 + 0] = 98ull;
                  e.mem[_nd_29 + 1] = term_ctr(CID_SCon, _nd_28);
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
                u32 _150_0 = ((_f_35 >> 0) & 1);
                u32 _151_0 = ((_f_35 >> 1) & 1);
                u32 _151_1 = ((_f_35 >> 2) & 1);
                u32 _151_2 = ((_f_35 >> 3) & 1);
                u32 _151_3 = ((_f_35 >> 4) & 1);
                u32 _151_4 = ((_f_35 >> 5) & 1);
                u32 _151_5 = ((_f_35 >> 6) & 1);
                u32 _151_6 = ((_f_35 >> 7) & 1);
                u32 _151_7 = ((_f_35 >> 8) & 1);
                u32 _151_8 = ((_f_35 >> 9) & 1);
                u32 _151_9 = ((_f_35 >> 10) & 1);
                u32 _151_10 = ((_f_35 >> 11) & 1);
                u32 _151_11 = ((_f_35 >> 12) & 1);
                u32 _151_12 = ((_f_35 >> 13) & 1);
                u32 _151_13 = ((_f_35 >> 14) & 1);
                u32 _151_14 = ((_f_35 >> 15) & 1);
                u32 _151_15 = ((_f_35 >> 16) & 1);
                u32 _151_16 = ((_f_35 >> 17) & 1);
                u32 _151_17 = ((_f_35 >> 18) & 1);
                u32 _151_18 = ((_f_35 >> 19) & 1);
                u32 _151_19 = ((_f_35 >> 20) & 1);
                u32 _151_20 = ((_f_35 >> 21) & 1);
                u32 _151_21 = ((_f_35 >> 22) & 1);
                u32 _151_22 = ((_f_35 >> 23) & 1);
                u32 _151_23 = ((_f_35 >> 24) & 1);
                u32 _151_24 = ((_f_35 >> 25) & 1);
                u32 _151_25 = ((_f_35 >> 26) & 1);
                u32 _151_26 = ((_f_35 >> 27) & 1);
                u32 _151_27 = ((_f_35 >> 28) & 1);
                u32 _151_28 = ((_f_35 >> 29) & 1);
                u32 _151_29 = ((_f_35 >> 30) & 1);
                u32 _151_30 = ((_f_35 >> 31) & 1);
                u64 _nd_30 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
                e.mem[_nd_30 + 0] = (((u64)_150_0 << 0) | ((u64)_151_0 << 1) | ((u64)_151_1 << 2) | ((u64)_151_2 << 3) | ((u64)_151_3 << 4) | ((u64)_151_4 << 5) | ((u64)_151_5 << 6) | ((u64)_151_6 << 7) | ((u64)_151_7 << 8) | ((u64)_151_8 << 9) | ((u64)_151_9 << 10) | ((u64)_151_10 << 11) | ((u64)_151_11 << 12) | ((u64)_151_12 << 13) | ((u64)_151_13 << 14) | ((u64)_151_14 << 15) | ((u64)_151_15 << 16) | ((u64)_151_16 << 17) | ((u64)_151_17 << 18) | ((u64)_151_18 << 19) | ((u64)_151_19 << 20) | ((u64)_151_20 << 21) | ((u64)_151_21 << 22) | ((u64)_151_22 << 23) | ((u64)_151_23 << 24) | ((u64)_151_24 << 25) | ((u64)_151_25 << 26) | ((u64)_151_26 << 27) | ((u64)_151_27 << 28) | ((u64)_151_28 << 29) | ((u64)_151_29 << 30) | ((u64)_151_30 << 31));
                e.mem[_nd_30 + 1] = _f_36;
                u64 _nd_31 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
                e.mem[_nd_31 + 0] = 111ull;
                e.mem[_nd_31 + 1] = term_ctr(CID_SCon, _nd_30);
                u64 _nd_32 = _sp_8 >= HEAP_OFF ? _sp_8 : heap_alloc(e, cls_fit(2));
                e.mem[_nd_32 + 0] = 98ull;
                e.mem[_nd_32 + 1] = term_ctr(CID_SCon, _nd_31);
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
              e.mem[_nd_33 + 0] = 111ull;
              e.mem[_nd_33 + 1] = _f_34;
              u64 _nd_34 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
              e.mem[_nd_34 + 0] = 98ull;
              e.mem[_nd_34 + 1] = term_ctr(CID_SCon, _nd_33);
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
            u32 _82_0 = ((_f_33 >> 0) & 1);
            u32 _83_0 = ((_f_33 >> 1) & 1);
            u32 _83_1 = ((_f_33 >> 2) & 1);
            u32 _83_2 = ((_f_33 >> 3) & 1);
            u32 _83_3 = ((_f_33 >> 4) & 1);
            u32 _83_4 = ((_f_33 >> 5) & 1);
            u32 _83_5 = ((_f_33 >> 6) & 1);
            u32 _83_6 = ((_f_33 >> 7) & 1);
            u32 _83_7 = ((_f_33 >> 8) & 1);
            u32 _83_8 = ((_f_33 >> 9) & 1);
            u32 _83_9 = ((_f_33 >> 10) & 1);
            u32 _83_10 = ((_f_33 >> 11) & 1);
            u32 _83_11 = ((_f_33 >> 12) & 1);
            u32 _83_12 = ((_f_33 >> 13) & 1);
            u32 _83_13 = ((_f_33 >> 14) & 1);
            u32 _83_14 = ((_f_33 >> 15) & 1);
            u32 _83_15 = ((_f_33 >> 16) & 1);
            u32 _83_16 = ((_f_33 >> 17) & 1);
            u32 _83_17 = ((_f_33 >> 18) & 1);
            u32 _83_18 = ((_f_33 >> 19) & 1);
            u32 _83_19 = ((_f_33 >> 20) & 1);
            u32 _83_20 = ((_f_33 >> 21) & 1);
            u32 _83_21 = ((_f_33 >> 22) & 1);
            u32 _83_22 = ((_f_33 >> 23) & 1);
            u32 _83_23 = ((_f_33 >> 24) & 1);
            u32 _83_24 = ((_f_33 >> 25) & 1);
            u32 _83_25 = ((_f_33 >> 26) & 1);
            u32 _83_26 = ((_f_33 >> 27) & 1);
            u32 _83_27 = ((_f_33 >> 28) & 1);
            u32 _83_28 = ((_f_33 >> 29) & 1);
            u32 _83_29 = ((_f_33 >> 30) & 1);
            u32 _83_30 = ((_f_33 >> 31) & 1);
            u64 _nd_35 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
            e.mem[_nd_35 + 0] = (((u64)_82_0 << 0) | ((u64)_83_0 << 1) | ((u64)_83_1 << 2) | ((u64)_83_2 << 3) | ((u64)_83_3 << 4) | ((u64)_83_4 << 5) | ((u64)_83_5 << 6) | ((u64)_83_6 << 7) | ((u64)_83_7 << 8) | ((u64)_83_8 << 9) | ((u64)_83_9 << 10) | ((u64)_83_10 << 11) | ((u64)_83_11 << 12) | ((u64)_83_12 << 13) | ((u64)_83_13 << 14) | ((u64)_83_14 << 15) | ((u64)_83_15 << 16) | ((u64)_83_16 << 17) | ((u64)_83_17 << 18) | ((u64)_83_18 << 19) | ((u64)_83_19 << 20) | ((u64)_83_20 << 21) | ((u64)_83_21 << 22) | ((u64)_83_22 << 23) | ((u64)_83_23 << 24) | ((u64)_83_24 << 25) | ((u64)_83_25 << 26) | ((u64)_83_26 << 27) | ((u64)_83_27 << 28) | ((u64)_83_28 << 29) | ((u64)_83_29 << 30) | ((u64)_83_30 << 31));
            e.mem[_nd_35 + 1] = _f_34;
            u64 _nd_36 = _sp_7 >= HEAP_OFF ? _sp_7 : heap_alloc(e, cls_fit(2));
            e.mem[_nd_36 + 0] = 98ull;
            e.mem[_nd_36 + 1] = term_ctr(CID_SCon, _nd_35);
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
          e.mem[_nd_37 + 0] = 98ull;
          e.mem[_nd_37 + 1] = _f_32;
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
      } else {
        u32 _14_0 = ((_f_31 >> 0) & 1);
        u32 _15_0 = ((_f_31 >> 1) & 1);
        u32 _15_1 = ((_f_31 >> 2) & 1);
        u32 _15_2 = ((_f_31 >> 3) & 1);
        u32 _15_3 = ((_f_31 >> 4) & 1);
        u32 _15_4 = ((_f_31 >> 5) & 1);
        u32 _15_5 = ((_f_31 >> 6) & 1);
        u32 _15_6 = ((_f_31 >> 7) & 1);
        u32 _15_7 = ((_f_31 >> 8) & 1);
        u32 _15_8 = ((_f_31 >> 9) & 1);
        u32 _15_9 = ((_f_31 >> 10) & 1);
        u32 _15_10 = ((_f_31 >> 11) & 1);
        u32 _15_11 = ((_f_31 >> 12) & 1);
        u32 _15_12 = ((_f_31 >> 13) & 1);
        u32 _15_13 = ((_f_31 >> 14) & 1);
        u32 _15_14 = ((_f_31 >> 15) & 1);
        u32 _15_15 = ((_f_31 >> 16) & 1);
        u32 _15_16 = ((_f_31 >> 17) & 1);
        u32 _15_17 = ((_f_31 >> 18) & 1);
        u32 _15_18 = ((_f_31 >> 19) & 1);
        u32 _15_19 = ((_f_31 >> 20) & 1);
        u32 _15_20 = ((_f_31 >> 21) & 1);
        u32 _15_21 = ((_f_31 >> 22) & 1);
        u32 _15_22 = ((_f_31 >> 23) & 1);
        u32 _15_23 = ((_f_31 >> 24) & 1);
        u32 _15_24 = ((_f_31 >> 25) & 1);
        u32 _15_25 = ((_f_31 >> 26) & 1);
        u32 _15_26 = ((_f_31 >> 27) & 1);
        u32 _15_27 = ((_f_31 >> 28) & 1);
        u32 _15_28 = ((_f_31 >> 29) & 1);
        u32 _15_29 = ((_f_31 >> 30) & 1);
        u32 _15_30 = ((_f_31 >> 31) & 1);
        u64 _nd_38 = _sp_6 >= HEAP_OFF ? _sp_6 : heap_alloc(e, cls_fit(2));
        e.mem[_nd_38 + 0] = (((u64)_14_0 << 0) | ((u64)_15_0 << 1) | ((u64)_15_1 << 2) | ((u64)_15_2 << 3) | ((u64)_15_3 << 4) | ((u64)_15_4 << 5) | ((u64)_15_5 << 6) | ((u64)_15_6 << 7) | ((u64)_15_7 << 8) | ((u64)_15_8 << 9) | ((u64)_15_9 << 10) | ((u64)_15_10 << 11) | ((u64)_15_11 << 12) | ((u64)_15_12 << 13) | ((u64)_15_13 << 14) | ((u64)_15_14 << 15) | ((u64)_15_15 << 16) | ((u64)_15_16 << 17) | ((u64)_15_17 << 18) | ((u64)_15_18 << 19) | ((u64)_15_19 << 20) | ((u64)_15_20 << 21) | ((u64)_15_21 << 22) | ((u64)_15_22 << 23) | ((u64)_15_23 << 24) | ((u64)_15_24 << 25) | ((u64)_15_25 << 26) | ((u64)_15_26 << 27) | ((u64)_15_27 << 28) | ((u64)_15_28 << 29) | ((u64)_15_29 << 30) | ((u64)_15_30 << 31));
        e.mem[_nd_38 + 1] = _f_32;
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
      }
    } else {
      if (!DEVICE && !seq && fid_nofk(FID_timed)) {
        u64 _t_61 = task_node(e, FID_timed, WL_CONT, WL_IDX, 0);
        e.mem[_t_61 + 0] = _f_29;
        e.mem[_t_61 + 1] = _h_17;
        e.mem[_t_61 + 2] = _h_18;
        return term_tsk(FID_timed, _t_61);
      }
      r0 = _f_29;
      r1 = _h_17;
      r2 = _h_18;
      WL_JMP(FID_timed);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k470)
    WL_POPN(1);
    Term _h_19 = STK(0);
    Term _p_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _p_0;
      STK(1) = FID_main_k471;
      WL_PUSHN(2);
    } else {
      u64 _t_29 = task_node(e, FID_main_k471, WL_CONT, WL_IDX, 1);
      e.mem[_t_29 + 0] = _p_0;
      WL_CONT = term_tsk(FID_main_k471, _t_29);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID__________Spec_size)) {
      u64 _t_30 = task_node(e, FID__________Spec_size, WL_CONT, WL_IDX, 0);
      e.mem[_t_30 + 0] = _h_19;
      return term_tsk(FID__________Spec_size, _t_30);
    }
    r0 = _h_19;
    WL_JMP(FID__________Spec_size);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k471)
    WL_POPN(1);
    Term _p_1 = STK(0);
    Term _n_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _p_1;
      STK(1) = _n_0;
      STK(2) = FID_main_k472;
      WL_PUSHN(3);
    } else {
      u64 _t_31 = task_node(e, FID_main_k472, WL_CONT, WL_IDX, 1);
      e.mem[_t_31 + 0] = _p_1;
      e.mem[_t_31 + 1] = _n_0;
      WL_CONT = term_tsk(FID_main_k472, _t_31);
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
  WL_CASE(FID_main_k472)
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
      STK(3) = FID_main_k473;
      WL_PUSHN(4);
    } else {
      u64 _t_33 = task_node(e, FID_main_k473, WL_CONT, WL_IDX, 1);
      e.mem[_t_33 + 0] = _p_2;
      e.mem[_t_33 + 1] = _n_1;
      e.mem[_t_33 + 2] = _h_20;
      WL_CONT = term_tsk(FID_main_k473, _t_33);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_time)) {
      u64 _t_34 = task_node(e, FID_______Telomare_time, WL_CONT, WL_IDX, 0);
      e.mem[_t_34 + 0] = _p_2;
      e.mem[_t_34 + 1] = _n_1;
      return term_tsk(FID_______Telomare_time, _t_34);
    }
    r0 = _p_2;
    r1 = _n_1;
    WL_JMP(FID_______Telomare_time);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k473)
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
      STK(3) = FID_main_k474;
      WL_PUSHN(4);
    } else {
      u64 _t_35 = task_node(e, FID_main_k474, WL_CONT, WL_IDX, 1);
      e.mem[_t_35 + 0] = _p_3;
      e.mem[_t_35 + 1] = _n_2;
      e.mem[_t_35 + 2] = _h_22;
      WL_CONT = term_tsk(FID_main_k474, _t_35);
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
  WL_CASE(FID_main_k474)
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
      STK(2) = FID_main_k475;
      WL_PUSHN(3);
    } else {
      u64 _t_37 = task_node(e, FID_main_k475, WL_CONT, WL_IDX, 1);
      e.mem[_t_37 + 0] = _h_24;
      e.mem[_t_37 + 1] = _h_23;
      WL_CONT = term_tsk(FID_main_k475, _t_37);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_______Telomare_space)) {
      u64 _t_38 = task_node(e, FID_______Telomare_space, WL_CONT, WL_IDX, 0);
      e.mem[_t_38 + 0] = _p_4;
      e.mem[_t_38 + 1] = _n_3;
      return term_tsk(FID_______Telomare_space, _t_38);
    }
    r0 = _p_4;
    r1 = _n_3;
    WL_JMP(FID_______Telomare_space);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k475)
    WL_POPN(2);
    Term _h_26 = STK(0);
    Term _h_27 = STK(1);
    Term _h_25 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_26;
      STK(1) = _h_27;
      STK(2) = FID_main_k476;
      WL_PUSHN(3);
    } else {
      u64 _t_39 = task_node(e, FID_main_k476, WL_CONT, WL_IDX, 1);
      e.mem[_t_39 + 0] = _h_26;
      e.mem[_t_39 + 1] = _h_27;
      WL_CONT = term_tsk(FID_main_k476, _t_39);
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
  WL_CASE(FID_main_k476)
    WL_POPN(2);
    Term _h_29 = STK(0);
    Term _h_30 = STK(1);
    Term _h_28 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_29;
      STK(1) = _h_30;
      STK(2) = FID_main_k477;
      WL_PUSHN(3);
    } else {
      u64 _t_41 = task_node(e, FID_main_k477, WL_CONT, WL_IDX, 1);
      e.mem[_t_41 + 0] = _h_29;
      e.mem[_t_41 + 1] = _h_30;
      WL_CONT = term_tsk(FID_main_k477, _t_41);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_42 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_42 + 0] = term_ctr(CID_SCon, STAT_OFF + 95);
      e.mem[_t_42 + 1] = _h_28;
      return term_tsk(FID_String_append, _t_42);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 95);
    r1 = _h_28;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k477)
    WL_POPN(2);
    Term _h_32 = STK(0);
    Term _h_33 = STK(1);
    Term _h_31 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_32;
      STK(1) = FID_main_k478;
      WL_PUSHN(2);
    } else {
      u64 _t_43 = task_node(e, FID_main_k478, WL_CONT, WL_IDX, 1);
      e.mem[_t_43 + 0] = _h_32;
      WL_CONT = term_tsk(FID_main_k478, _t_43);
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
  WL_CASE(FID_main_k478)
    WL_POPN(1);
    Term _h_35 = STK(0);
    Term _h_34 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_35;
      STK(1) = FID_main_k479;
      WL_PUSHN(2);
    } else {
      u64 _t_45 = task_node(e, FID_main_k479, WL_CONT, WL_IDX, 1);
      e.mem[_t_45 + 0] = _h_35;
      WL_CONT = term_tsk(FID_main_k479, _t_45);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_46 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_46 + 0] = term_ctr(CID_SCon, STAT_OFF + 103);
      e.mem[_t_46 + 1] = _h_34;
      return term_tsk(FID_String_append, _t_46);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 103);
    r1 = _h_34;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k479)
    WL_POPN(1);
    Term _h_37 = STK(0);
    Term _h_36 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k480;
      WL_PUSHN(1);
    } else {
      u64 _t_47 = task_node(e, FID_main_k480, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k480, _t_47);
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
  WL_CASE(FID_main_k480)
    Term _h_38 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k481;
      WL_PUSHN(1);
    } else {
      u64 _t_49 = task_node(e, FID_main_k481, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k481, _t_49);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_50 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_50 + 0] = term_ctr(CID_SCon, STAT_OFF + 109);
      e.mem[_t_50 + 1] = _h_38;
      return term_tsk(FID_String_append, _t_50);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 109);
    r1 = _h_38;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k481)
    Term _h_39 = r0;
    WL_OPEN
    u64 _nd_8 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_8 + 0] = _h_39;
    r0 = term_clo(FID_IO_print, _nd_8);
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
